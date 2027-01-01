(* One compile: what the caller asks, and what the admission (P1) says of the file.  Every stage reads it. *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_options

type t = {
  machine : Sysc_machine.t;
  spec_text : string; (* the authored contracts; not read under `derive-contracts` *)
  machine_inputs : string list (* the machine file's `spec inputs.<contract>` blocks *);
  maintain : bool; (* background maintenance *)
  opts : string list;
      (* Keep the intermediate programs for `--dump` and `--lean-syscalls`.  Off by default: on a large code (LP24's
       representative helpers) each stage's program is millions of operations, and all of them alive exhaust memory. *)
  keep_ir : bool;
      (* The checkers of the final listing; off only for the mutation controls, which plant a fault in the listing and
       run them themselves. *)
  listing_checks : bool;
  budgets : (string * string * int) list;
  routed : (string * string) list (* the round helpers that keep their routes, and why (`local-rounds`) *);
  extra : int array (* admission control: what C6 found an earlier plan over, held back *);
  derive : bool; (* `derive-contracts` *)
  one_basis : bool;
  declarations : System_contracts.declaration list;
  adm : Sysc_admit.admitted;
  code : Code.block;
  f : Qec_ast.qec_file; (* the admitted file *)
  families : Qec_families.t option (* a multi-code file: each block of family F is |F's code| qubits *);
  data_width : idx; (* the program's data register, in qubits *)
  background_measure : idx; (* the measure qubits of its maintained blocks *)
  derived_room : int option (* `derive-contracts`: the check ancillas a round holds at once *);
}

let make ~routed ~(extra : int array) ~maintain ~keep_ir ~opts ~listing_checks ~budgets ~machine_inputs
    ~(machine : Sysc_machine.t) ~(spec_text : string) (input : Qec_ast.qec_file) : t =
  (* The one-basis model (`check_bases: 1 total` in the machine's `spec inputs.maintenance`, CainXu2026 F22): a CSS
     code's X checks and Z checks become the check phases `x` and `z`, whose rounds alternate on one set of measure
     qubits; the maintenance contract states it (`check_bases`) and the VM charges the larger basis. *)
  let one_basis = machine.Sysc_machine.check_bases = Some 1 in
  let input =
    if not one_basis then input
    else { input with Qec_ast.codes = List.map Code.with_basis_phases input.Qec_ast.codes }
  in
  (* `derive-contracts`: every printed contract is derived, and the schedule is a function of
     the machine, the parameter point and the options only: no authored contract is read
     ([spec_text] is ignored), a packed call reserves its callee's derived profile, and a
     user's [budgets] are requirements checked on the derived contracts after scheduling *)
  let derive = List.mem "derive-contracts" opts in
  (* `region-qubits` (with `derive-contracts`): `qubits` per summarised region instead of per
     called instance (Sysc_qubits): a compatibility rule for a VM that measures a callee once
     for a whole loop of calls *)
  if List.mem "region-qubits" opts && not derive then
    refuse "`region-qubits` selects the footprint rule of the derived `qubits`: it needs `derive-contracts`";
  if derive && !Parameter_point.point = None then
    refuse
      "`derive-contracts` prints bounds over the instances called at one parameter point: give the point \
       (--point)";
  if budgets <> [] && not derive then
    refuse "budgets are requirements on derived contracts: they need `derive-contracts`";
  List.iter
    (fun o ->
      match value_of "round-room" o with
      | Some k when match int_of_string_opt k with Some k -> k < 1 | None -> true ->
          refuse "`%s`: a round holds at least one check ancilla (round-room=K, K >= 1)" o
      | _ -> ())
    opts;
  if List.exists (fun o -> room_cap_of o <> None) opts && not derive then
    refuse "`round-room=K` caps the derived round room: it needs `derive-contracts`";
  let declarations = if derive then [] else System_contracts.parse spec_text in
  let adm = timed "P1 admit" (fun () -> Sysc_admit.admit input) in
  let code = adm.Sysc_admit.code in
  let f =
    match !Parameter_point.point with
    | Some point -> Record_parities.normalize ~point adm.Sysc_admit.file
    | None -> adm.Sysc_admit.file
  in
  let families = adm.Sysc_admit.families in
  (* the program's data register, in qubits: every data family's blocks times its code's size *)
  let data_width =
    match families with
    | None -> fold (Mul (adm.Sysc_admit.data_blocks, Lit code.Code.n))
    | Some fs -> Qec_families.physical_width fs
  in
  (* The measure qubits of the data register under background maintenance (F50): every data
     block is maintained for the whole program, and the VM charges each its code's check
     qubits beside its data qubits.  They are part of what the machine must hold before any
     ancilla is requested, in a single-code file and in a multi-family one alike. *)
  let background_measure : idx =
    if not maintain then Lit 0
    else
      match families with
      | None -> fold (Mul (adm.Sysc_admit.data_blocks, Lit (Code.measure_count ~one_basis code)))
      | Some fs ->
          List.fold_left
            (fun acc (fm : Qec_families.family) ->
              fold
                (Add
                   (acc, Mul (fm.Qec_families.count, Lit (Code.measure_count ~one_basis fm.Qec_families.code)))))
            (Lit 0) (Qec_families.data fs)
  in
  (* `derive-contracts`: the check ancillas a round holds at once.  Without the option it is
     the round helper's authored qubit limit; with it, what the machine has beside the qubits
     the VM charges before any ancilla is requested at the point: the data register and, under
     background maintenance of a single code, its blocks' measure qubits.  At least one. *)
  let derived_room : int option =
    if not derive then None
    else
      let at x =
        match List.assoc_opt x (Option.get !Parameter_point.point) with
        | Some v -> v
        | None -> (
            match List.assoc_opt x adm.Sysc_admit.file.Qec_ast.witness with
            | Some v -> v
            | None -> raise Not_found)
      in
      match try Some (Gexpr.idx_eval at (fold data_width)) with _ -> None with
      | None -> None
      | Some dw ->
          let measure =
            if maintain && families = None then dw / code.Code.n * Code.measure_count ~one_basis code else 0
          in
          (* the derivation cannot see the ancillas a caller holds when it calls a round (the
           round is compiled before its callers): `round-room=K` caps the room for a program
           that needs the room left to its callers *)
          let cap = least room_cap_of opts in
          Some (max 1 (min cap (machine.Sysc_machine.qubits - dw - measure)))
  in
  {
    machine;
    spec_text;
    machine_inputs;
    maintain;
    opts;
    keep_ir;
    listing_checks;
    budgets;
    routed;
    extra;
    derive;
    one_basis;
    declarations;
    adm;
    code;
    f;
    families;
    data_width;
    background_measure;
    derived_room;
  }

let has (job : t) (option : string) : bool = List.mem option job.opts

(* the block size of a compiler helper: its own code's (multi-code), else the file's *)
let helper_n (job : t) name =
  if Expand_env.is_round_helper name then (Expand_env.helper_code job.code name).Code.n
  else (Expand_env.tagged_code job.code name).Code.n

(* the checks one round of a round helper measures: every check, or its phase's *)
let helper_per (job : t) name = List.length (Expand_env.helper_checks job.code name)

(* a contact round's cat qubits (`contact-rounds`), ancilla[kbase, kbase + k) *)
let contacts_of name =
  match Hashtbl.find_opt Expand_env.contact_variants name with Some (_, cs) -> List.length cs | None -> 0

(* the qubits a compiler helper uses, its block and its own: None for a word walk and for an authored gadget *)
let helper_qubits (job : t) name : int option =
  if Expand_env.is_walk name then None
  else if Expand_windows.is_window_unit name then Expand_windows.window_unit_qubits name
  else if Expand_env.is_round_helper name then
    Some (helper_n job name + helper_per job name + contacts_of name)
  else if Expand_env.is_derived_helper name then
    Some (helper_n job name + 1 + Option.value ~default:0 (Hashtbl.find_opt Expand_ladders.fan_widths name))
  else None

(* The codes whose blocks background maintenance covers (a multi-code file: its data families'
   codes in order, then the encoded-ancilla code), and the round helpers their contracts are
   derived from. *)
let maintained_codes ({ families; code; _ } : t) : Code.block list =
  match families with
  | None -> [ code ]
  | Some fs ->
      let codes =
        List.fold_left
          (fun acc (fm : Qec_families.family) ->
            if List.exists (fun (c : Code.block) -> c.Code.name = fm.Qec_families.code.Code.name) acc then acc
            else acc @ [ fm.Qec_families.code ])
          [] (Qec_families.data fs)
      in
      if List.exists (fun (c : Code.block) -> c.Code.name = code.Code.name) codes then codes
      else codes @ [ code ]

(* a helper's code tag: a multi-code file's (Expand_env.code_tag, which P2 sets up; here from
   the families, so that the names are right before P2 too) *)
let maintenance_rounds (job : t) (c : Code.block) : string list =
  let tag = if job.families = None then None else Some c.Code.name in
  match c.Code.phases with
  | [] -> [ Expand_env.round_helper_name ?code:tag ~port:false None ]
  | phases ->
      List.map
        (fun (ph : Code.phase) -> Expand_env.round_helper_name ?code:tag ~port:false (Some ph.Code.pname))
        phases

(* the instances the maintenance contracts call: their round helpers, at zero arguments *)
let maintenance_roots (job : t) : string list =
  if job.maintain then List.concat_map (maintenance_rounds job) (maintained_codes job) else []

let declaration (job : t) name = List.find_opt (fun d -> d.System_contracts.name = name) job.declarations

(* An authored resource_interface bounds the private qubits a call holds at once
   (`private_qubits`, checked by the VM against the call's peak less its borrows). *)
let interface_private (job : t) name =
  match declaration job name with
  | Some { System_contracts.interface = Some line; _ } ->
      let key = "private_qubits:" in
      let rec find i =
        if i + String.length key > String.length line then None
        else if String.sub line i (String.length key) = key then
          let rest =
            String.trim (String.sub line (i + String.length key) (String.length line - i - String.length key))
          in
          match String.split_on_char ' ' rest with
          | v :: "total;" :: _ | v :: "total" :: _ | v :: "total}" :: _ -> int_of_string_opt v
          | _ -> None
        else find (i + 1)
      in
      find 0
  | _ -> None

let cap_private (job : t) name b =
  match (interface_private job name, b) with
  | Some p, Some b -> Some (min p b)
  | Some p, None -> Some p
  | None, b -> b

(* `derive-contracts`: an authored gadget schedules against the machine's own qubits and
   capacities (a compiler helper and the program as always) *)
let unlimited (job : t) name =
  job.derive && name <> "program" && not (Expand_env.is_local_helper name || Expand_env.is_walk name)

let contract_qubits (job : t) name =
  match declaration job name with
  | Some d -> List.assoc_opt "qubits" d.System_contracts.fields
  | None -> if unlimited job name then Some job.machine.Sysc_machine.qubits else None

(* the qubits an authored contract leaves beside the block of the helper it names *)
let contract_room (job : t) name = Option.map (fun q -> q - helper_n job name) (contract_qubits job name)

(* the check ancillas a round may hold at once *)
let round_room (job : t) name = if job.derive then job.derived_room else contract_room job name

(* an extent at the instance's own values *)
let eval (job : t) (e : idx) : int option =
  match fold (subst_idx (List.map (fun (k, v) -> (k, Lit v)) job.f.Qec_ast.witness) e) with
  | Lit v -> Some v
  | _ -> None

(* the same, else at the parameter point *)
let eval_at_point (job : t) (e : idx) : int option =
  match (eval job e, !Parameter_point.point) with
  | Some v, _ -> Some v
  | None, Some pt -> Parameter_point.value pt e
  | None, None -> None

(* a scheduling context with nothing scheduled *)
let schedule_context ({ machine; _ } : t) : Service_demand.ctx =
  let batch_limit =
    match
      Ancilla_prepare.capacity ~qubits_per_us:machine.Sysc_machine.ancilla_bw
        ~latency_ns:machine.Sysc_machine.reset_ns
    with
    | Ok n when n >= 1 -> n
    | Ok _ -> refuse "the ancilla bandwidth cannot prepare one qubit per reset"
    | Error m -> refuse "%s" m
  in
  {
    Service_demand.m = machine;
    spans = Hashtbl.create 16;
    formals = Hashtbl.create 16;
    batch_limit;
    helper = false;
    counter = 0;
  }
