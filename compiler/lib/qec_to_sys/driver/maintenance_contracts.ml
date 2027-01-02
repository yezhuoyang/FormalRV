(* P3: every data block, and every logical-ancilla block while it is live, is maintained in the background.  Its load
   is the round helper's own: the block's n qubits, |S| measure qubits, the helper's peak services, one decoder, the
   round span.  Nothing here is authored; it is derived from the compiled helper. *)

open Gexpr
open Sysc_ir

(** What the VM charges for one maintained block of a code: the base contract's load and every phase's. *)
type load = {
  code_name : string;
  block_qubits : int;
  services : int array;
  measure_qubits : int;
  data_blocks : idx option; (* the code's data blocks, in a file of several codes *)
}

type t = {
  texts : string list;
  loads : load list; (* per maintained code *)
  units : (unit_ * (Sys_ast.prog * idx)) list (* the round helpers compiled only for a contract *);
  checks : int; (* C2's checks of them *)
}

(* the round helpers compiled for the contracts so far *)
type compiled = { mutable helpers : (unit_ * (Sys_ast.prog * idx)) list; mutable checked : int }

(* A round helper the program never calls, compiled only for a maintenance contract: the
   same passes as an emitted one (C2, P4, C4, P5, P6), but not emitted.  Handed straight to
   P6, the P2 helper's unplaced `Def`s would refuse every background compile that calls no
   `surfaceRound` ("an unplaced statement reached scheduling"). *)
(* `derive-contracts`: a maintenance contract names its round (`round_body`), which the VM
   measures; so a round helper compiled only for the contract is emitted, with its spec. *)
let round_span ({ derive; code; _ } : Compile_job.t) ~keep ~alone ctx (boxes : Instance_boxes.t)
    (compiled : compiled) scheduled name : idx =
  let compile () =
    let r : Lone_helper.scheduled = alone ctx name in
    compiled.checked <- compiled.checked + r.Lone_helper.checks;
    r
  in
  match List.find_opt (fun (u, _) -> u.uname = name) scheduled with
  | Some (_, (_, sp)) -> sp
  | None when not derive -> (compile ()).Lone_helper.span
  | None -> (
      match List.find_opt (fun ((x : unit_), _) -> x.uname = name) compiled.helpers with
      | Some (_, (_, sp)) -> sp
      | None ->
          let formals = (Round_helpers.round_helper_named code name).uformals in
          let env =
            List.map (fun f -> (f, Sysc_box.point 0)) formals
            @ List.map (fun (k, v) -> (k, Sysc_box.point v)) (Option.get !Parameter_point.point)
          in
          Hashtbl.replace boxes.Instance_boxes.rounds name env;
          Derived_contract.box_env := env;
          let { Lone_helper.helper = u; body; span = sp; _ } = compile () in
          keep "K6 (the scheduler keeps the operations)" (fun () ->
              Kept_schedule.k6 ~recursive:(Hashtbl.mem Sysc_alloc.recursions) u.uname u.ubody body);
          compiled.helpers <- compiled.helpers @ [ ({ u with ubody = Skip }, (body, sp)) ];
          sp)

(* The contracts of the blocks of code [c]: `spec <stem>` and one `spec <stem>.<phase>` per
   phase but the base one.  [lead] opens every resource block, [trail] closes the base one. *)
let of_code ({ machine; derive; one_basis; _ } : Compile_job.t) ctx ~load ?blocks (c : Code.block)
    ~(stem : string) ~(lead : string) ~(trail : string) =
  let tag = Expand_env.code_tag c in
  let noted = ref (Array.make 6 0, 0) in
  let note ~per (d : int array) =
    noted := (Array.mapi (fun i x -> x + d.(i)) (fst !noted), snd !noted + per)
  in
  (* the contract's round, as a call the VM measures *)
  let round_body helper =
    if not derive then ""
    else
      Printf.sprintf "\n  round_body %s(%s)" helper
        (String.concat ", " (List.map (fun _ -> "0") (Table_lists.find ctx.Service_demand.formals helper)))
  in
  (* The syndrome history a decoder keeps for one maintained block, when the machine
     declares its window: |S| bits per round, S the checks of `spec maintenance` (a phased
     code: its period-1 phase's).  Only `spec maintenance` carries it: the VM refuses the
     field on any other spec, so the history of the other phases, and of every code of a
     multi-code file, is not declared (an open item of the classical-memory model). *)
  let buffer ~name per =
    match machine.Sysc_machine.decoder_window_rounds with
    | Some _ when name <> "maintenance" -> ""
    | Some w ->
        if per > 0 && w > max_int / per then
          refuse "spec %s: buffer_bits = measure_qubits %d x decoder_window_rounds %d overflows" name per w;
        Printf.sprintf ", buffer_bits: %d bits" (per * w)
    | None -> ""
  in
  (* The storage cadence (the VM's idle cadence, Zhou2025 F30): `spec maintenance` of one code without phases
     carries the machine file's `idle_period`, a model input restated in its `spec inputs.maintenance`. *)
  let idle ~name =
    match machine.Sysc_machine.idle_period with
    | Some p when name = "maintenance" -> Printf.sprintf ", idle_period: %d ns" p
    | _ -> ""
  in
  (* the one-basis model: the base contract states that its rounds and its phase's alternate on one set of measure
     qubits *)
  let basis_rounds =
    match c.Code.phases with
    | [ px; pz ] -> one_basis && (px.Code.pname, pz.Code.pname) = Code.basis_phase_names
    | _ -> false
  in
  let bases ~name = if basis_rounds && name = stem then ", check_bases: 1 total" else "" in
  (* `derive-contracts`: the round's routing, declared when the round body has any (the VM
     measures the body's and charges the declared value per maintained block) *)
  let routing (d : int array) =
    if derive && d.(4) > 0 then Printf.sprintf ", qubit_routing_bandwidth: %d qubits/us" d.(4) else ""
  in
  let contract name ~per ~peaks ~round =
    (* the decoders the block holds: 1 by default (a model input no checker verifies);
       with `derive-decoders`, the least count that keeps up, and its batch (F44) *)
    let batch =
      if !Service_demand.derive_decoders then
        Printf.sprintf ", decode_batch_rounds: %d total"
          (snd (Service_demand.maintenance_decoding machine ~checks:per ~round))
      else ""
    in
    (* the same numbers `reserve-maintenance` reserves *)
    let d = Service_demand.maintenance_services machine ~checks:per ~round peaks in
    note ~per d;
    let batch = routing d ^ batch in
    Printf.sprintf
      "spec %s:\n\
      \  resource { %sblock_qubits: %d total, measure_qubits: %d total, gates: %d total, decoders: %d total, \
       classical_data_bandwidth: %d bits/us, ancilla_bandwidth: %d qubits/us, round: %d ns%s%s%s }"
      name lead c.Code.n per d.(0) d.(2) d.(3) d.(5) round batch
      (buffer ~name per ^ idle ~name ^ bases ~name)
      trail
  in
  let texts =
    match c.Code.phases with
    | [] ->
        let helper = Expand_env.round_helper_name ?code:tag ~port:false None in
        let per, peaks, round = load helper in
        [ contract stem ~per ~peaks ~round ^ round_body helper ]
    | phases when machine.Sysc_machine.idle_period <> None && stem = "maintenance" ->
        ignore phases;
        refuse
          "the machine declares idle_period (spec inputs.maintenance), which is for one code without phases; \
           `%s` has phases"
          c.Code.name
    | phases ->
        (* A phased code (YOKED_COLD_STORAGE_PROPOSAL.md, P3): `spec maintenance` is the first
         period-1 phase, charged every round, so the all-checks helper is never charged.
         Every other phase has its own `spec maintenance.<phase>`, charged once every
         `period` rounds of the first phase; its rates are its own helper's, over that
         helper's own round. *)
        let every_round = List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases in
        let base =
          match every_round with
          | Some ph -> ph
          | None ->
              refuse
                "background maintenance of the phased code `%s` needs a phase of period 1 (its declared \
                 periods: %s)"
                c.Code.name
                (String.concat ", "
                   (List.map (fun (ph : Code.phase) -> ph.Code.pname ^ " every " ^ pp ph.Code.period) phases))
        in
        let helper (ph : Code.phase) =
          Expand_env.round_helper_name ?code:tag ~port:false (Some ph.Code.pname)
        in
        let per, peaks, round = load (helper base) in
        (contract stem ~per ~peaks ~round ^ round_body (helper base))
        :: List.filter_map
             (fun (ph : Code.phase) ->
               if ph == base then None
               else
                 let per, peaks, r = load (helper ph) in
                 (* a phase's load as its contract states it: the machine's numbers with the one
              decoder the phase line prints; under `derive-contracts` the decoders that keep up
              with its syndrome, |phase| bits once a period, and their batch (the VM recomputes
              them from the batch: job(b) <= k x b x period) *)
                 let d = Service_demand.maintenance_services machine ~checks:per ~round:r peaks in
                 (* the one-basis model: the phase's round follows the base's, so its period is the full syndrome *)
                 let period =
                   if basis_rounds then Lit (round + r) else fold (Mul (ph.Code.period, Lit round))
                 in
                 let decoders, batch =
                   match period with
                   | Lit p when derive && per > 0 ->
                       let k, b = Service_demand.maintenance_decoding machine ~checks:per ~round:p in
                       (k, Printf.sprintf ", decode_batch_rounds: %d total" b)
                   | _ -> (1, "")
                 in
                 d.(2) <- decoders;
                 note ~per d;
                 Some
                   (Printf.sprintf
                      "spec %s.%s:\n\
                      \  resource { %smeasure_qubits: %d total, gates: %d total, decoders: %d total, \
                       classical_data_bandwidth: %d bits/us, ancilla_bandwidth: %d qubits/us, round: %d ns, \
                       period: %s ns, syndrome_bits: %d total%s }"
                      stem ph.Code.pname lead per
                      (max 1 peaks.(0))
                      decoders
                      (max (Sysc_machine.rate per r) peaks.(3))
                      (max 1 peaks.(5))
                      r (pp period) per
                      (routing d ^ batch ^ buffer ~name:(stem ^ "." ^ ph.Code.pname) per)
                   ^ round_body (helper ph)))
             phases
  in
  let services, measure_qubits = !noted in
  (texts, { code_name = c.Code.name; block_qubits = c.Code.n; services; measure_qubits; data_blocks = blocks })

let derive ({ maintain; families; code; machine; _ } as job : Compile_job.t) ~keep ~alone ctx boxes scheduled
    : t =
  let compiled = { helpers = []; checked = 0 } and loads = ref [] in
  let texts =
    Stage_trace.timed "P3 maintenance contract" @@ fun () ->
    if not maintain then []
    else
      (* The load of one round of a round helper, from its compiled body: its checks, its
       peak services, its span. *)
      let load name =
        let span = round_span job ~keep ~alone ctx boxes compiled scheduled name in
        let peaks =
          match Hashtbl.find_opt Service_load.last_peaks name with
          | Some p -> p
          | None -> Sysc_machine.zero_services ()
        in
        let round =
          match fold span with Lit v -> v | e -> refuse "maintenance round `%s` is not a literal" (pp e)
        in
        (Compile_job.helper_per job name, peaks, round)
      in
      let contracts_of ?blocks c ~stem ~lead ~trail =
        let texts, load = of_code job ctx ~load ?blocks c ~stem ~lead ~trail in
        loads := !loads @ [ load ];
        texts
      in
      match families with
      | None -> contracts_of code ~stem:"maintenance" ~lead:"" ~trail:""
      | Some _ when machine.Sysc_machine.idle_period <> None ->
          refuse
            "the machine declares idle_period (spec inputs.maintenance), which is for one code; this file \
             has several"
      | Some fs ->
          (* A multi-code file (P2-sys): one set of contracts per code, `spec maintenance@<Code>` and
           `spec maintenance@<Code>.<phase>`, each opening with `blocks`, the data blocks of that
           code (the sum of its families' extents).  The data register is the families in
           declaration order, family F's blocks |F's code| qubits each (Qec_families.base).  The
           code of the LogicalAncilla family closes its base contract with `logical_ancilla: 1`:
           every live encoded-ancilla patch is a block of it.  The codes are the data families'
           in order, then the encoded-ancilla code when no data family has it (`blocks: 0`). *)
          let data = Qec_families.data fs in
          let codes = Compile_job.maintained_codes job in
          List.concat_map
            (fun (c : Code.block) ->
              let blocks =
                List.fold_left
                  (fun sum (fm : Qec_families.family) ->
                    if fm.Qec_families.code.Code.name = c.Code.name then
                      fold (Add (sum, fm.Qec_families.count))
                    else sum)
                  (Lit 0) data
              in
              contracts_of ~blocks c ~stem:("maintenance@" ^ c.Code.name)
                ~lead:(Printf.sprintf "blocks: %s total, " (pp blocks))
                ~trail:(if c.Code.name = code.Code.name then ", logical_ancilla: 1 total" else ""))
            codes
  in
  { texts; loads = !loads; units = compiled.helpers; checks = compiled.checked }
