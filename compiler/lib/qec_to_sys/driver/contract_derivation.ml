(* `derive-contracts`: the printed contracts.  Nothing here is read by a scheduling decision. *)

open Gexpr
open Sysc_ir
open Stage_trace
open Compile_output
open Gadget_qubits

let fields =
  [|
    ("gates", "total");
    ("factories", "total");
    ("decoders", "total");
    ("classical_data_bandwidth", "bits/us");
    ("qubit_routing_bandwidth", "qubits/us");
    ("ancilla_bandwidth", "qubits/us");
  |]

let spec_text (name, vs) =
  let v k = List.assoc k vs in
  Printf.sprintf "spec %s:\n  resource { qubits: %d total, runtime: %d ns, %s%s }" name (v "qubits")
    (v "runtime")
    (Printf.sprintf "service_window: %d .. %d ns, " (v "window_lo") (v "window_hi"))
    (String.concat ", "
       (Array.to_list (Array.map (fun (k, unit_name) -> Printf.sprintf "%s: %d %s" k (v k) unit_name) fields)))

(* `--maintenance explicit`: the round call the listing's idle rounds are, by which the VM
   checks that the program holds rounds on its data register; a program compiled explicit
   that calls no round on the data register declares `none` *)
let explicit_round (job : Compile_job.t) ctx boxes : string =
  if not !Expand_maintenance.explicit_maintenance then "none"
  else
    match
      List.find_opt (Instance_boxes.reached boxes)
        (List.concat_map (Compile_job.maintenance_rounds job) (Compile_job.maintained_codes job))
    with
    | Some helper ->
        Printf.sprintf "explicit %s(%s)" helper
          (String.concat ", "
             (List.map
                (fun _ -> "0")
                (Option.value ~default:[] (Hashtbl.find_opt ctx.Service_demand.formals helper))))
    | None -> "none"

(* the fields of the printed maintenance contracts that no body verifies: the VM requires
   each restated in `spec inputs.<contract>` of the machine file *)
let required_inputs (maintenance : string list) : string list =
  let parsed =
    List.filter_map
      (fun text ->
        match String.split_on_char '\n' text with
        | head :: body :: _ when String.length head > 6 && String.sub head 0 5 = "spec " ->
            let name = String.sub head 5 (String.length head - 6) in
            let body = String.trim body in
            let inner = String.sub body 11 (String.length body - 13) in
            let fields =
              List.filter_map
                (fun f ->
                  match String.index_opt f ':' with
                  | Some i -> Some (String.trim (String.sub f 0 i), String.trim f)
                  | None -> None)
                (String.split_on_char ',' inner)
            in
            Some (name, fields)
        | _ -> None)
      maintenance
  in
  let per_code =
    List.length
      (List.filter
         (fun (name, _) ->
           String.length name > 12 && String.sub name 0 12 = "maintenance@" && not (String.contains name '.'))
         parsed)
  in
  List.filter_map
    (fun (name, fields) ->
      let input k =
        k = "logical_ancilla" || k = "period" || k = "idle_period"
        || (k = "decoders" && not (List.mem_assoc "decode_batch_rounds" fields))
        || (k = "blocks" && per_code > 1)
      in
      match List.filter (fun (k, _) -> input k) fields with
      | [] -> None
      | l ->
          Some
            (Printf.sprintf "spec inputs.%s:\n  resource { %s }" name (String.concat ", " (List.map snd l))))
    parsed

(* a budget is a requirement on what was derived; it is not read before this line *)
let check_budgets budgets ~c_program ~c_gadgets : unit =
  List.iter
    (fun (name, field, limit) ->
      let vs =
        if name = "program" then c_program
        else
          match List.assoc_opt name c_gadgets with
          | Some vs -> vs
          | None -> refuse "budget: `%s` has no derived contract (no gadget of that name is reached)" name
      in
      match List.assoc_opt field vs with
      | Some v when v > limit ->
          refuse "budget: the derived %s %d of `%s` is above the budget %d" field v name limit
      | Some _ -> ()
      | None -> refuse "budget: `%s` has no derived field `%s`" name field)
    budgets

(* `derive-contracts` (C1.4-C1.8): one block of literals per gadget a counted call reaches, each
   value a bound over the instances called at the point, read from the tables P6 filled:
   the span over the unit's instance box, the printed peaks (callees at their own printed
   peaks), the busy window, and the borrowed and live qubits.  A maintained patch is charged by
   the VM to the frame that holds it (the load and the measure qubits of the patch code's
   maintenance contract, per block), so both are added for the most patch blocks held at once.
   Nothing here is read by a scheduling decision. *)
let derive
    ({ machine; maintain; code; data_width; derived_room; budgets; machine_inputs; _ } as job : Compile_job.t)
    (boxes : Instance_boxes.t) ctx ~(scheduled : (unit_ * (Sys_ast.prog * idx)) list)
    ~maintenance:
      ({ Maintenance_contracts.texts; loads; units = maintenance_units; _ } : Maintenance_contracts.t)
    ~(gadgets : Sys_ast.gadget list) ~(program : unit_) ~(body : Sys_ast.prog) :
    Sys_ast.spec_layout * contract_summary =
  (* the listing's tables are final here: a sum met again is not evaluated again *)
  Sysc_box.with_sums @@ fun () ->
  let bx = Option.get boxes.Instance_boxes.boxes in
  let cap = Sysc_machine.capacity machine in
  let fallback = ref [] and at_machine = ref [] and over_cap = ref [] in
  let patch_load =
    if not maintain then None else List.find_opt (fun (c, _, _, _, _) -> c = code.Code.name) loads
  in
  let patch_blocks name =
    match patch_load with
    | None -> Some 0
    | Some (_, bn, _, _, _) ->
        Option.map
          (fun q -> (q + bn - 1) / bn)
          (Option.join (Hashtbl.find_opt Footprints.printed_patch_peaks name))
  in
  (* the program's own arguments: those that the compiler adds, `rv_…`, say nothing to its author *)
  let box_text name =
    String.concat ", "
      (List.map
         (fun (k, i) -> k ^ " in " ^ Sysc_box.pretty i)
         (List.filter
            (fun (k, _) -> not (List.mem_assoc k bx.Sysc_box.params || String.starts_with ~prefix:"rv_" k))
            (Instance_boxes.env boxes name)))
  in
  let runtime_of name envs span =
    match Sysc_box.upper_over envs (fold span) with
    | Some v -> v
    | None ->
        refuse
          "the running time of `%s` has no bound at the given sizes: it is `%s` ns%s; give a value to every \
           size in it"
          name
          (pp (fold span))
          (match box_text name with "" -> "" | arguments -> ", called with (" ^ arguments ^ ")")
  in
  (* the six printed peaks: P6's, plus the maintenance load of the patches held *)
  let services name =
    let printed =
      Option.value ~default:(Sysc_machine.zero_services ())
        (Hashtbl.find_opt Derived_contract.printed_services name)
    in
    let fb =
      List.filter
        (fun (i, _) -> i < 6)
        (Option.value ~default:[] (Hashtbl.find_opt Derived_contract.printed_fallbacks name))
    in
    List.iter (fun (i, what) -> fallback := (name, fst fields.(i), what) :: !fallback) fb;
    let blocks = patch_blocks name in
    let v =
      Array.init 6 (fun i ->
          if List.exists (fun (j, _) -> j = i) fb then cap.(i)
          else
            match (patch_load, blocks) with
            | None, _ -> printed.(i)
            (* `patch-loads`: the sweep reads one trip of a loop, so it is printed only where the sum of the peak and
           the patches' load does not fit the machine; a sweep too low for overlapping trips is a refused listing *)
            | Some _, _ when Hashtbl.mem Service_load.patches_in_printed name -> (
                (* P6 decided it (`Service_load.patch_extra`), so that callers charged what is printed here *)
                printed.(i)
                + match Hashtbl.find_opt Service_load.patch_extra name with Some e -> e.(i) | None -> 0)
            | Some (_, _, load, _, _), Some b -> printed.(i) + (b * load.(i))
            | Some (_, _, load, _, _), None ->
                if load.(i) = 0 then printed.(i)
                else (
                  fallback := (name, fst fields.(i), "maintained patches of no literal size") :: !fallback;
                  cap.(i)))
    in
    (* a gadget contract above the machine is refused, as an authored one is; the program has no
       service contract: its peaks go to the root pre-check, and the VM decides *)
    if name <> program.uname then
      Array.iteri
        (fun i x ->
          if x > cap.(i) then
            over_cap :=
              Printf.sprintf "`%s` holds %s %d at once, above the machine's %d" name
                (fst fields.(i))
                x cap.(i)
              :: !over_cap)
        v;
    v
  in
  (* `qubits`: the listing's live peak and the lent sites of the footprint (Sysc_qubits) *)
  let at e = Sysc_box.upper bx.Sysc_box.params (fold e) in
  let data = at data_width in
  let helper = Compile_job.helper_qubits job and region = Compile_job.has job "region-qubits" in
  let qb =
    timed "C1 qubits" (fun () ->
        qubits_contracts ~region ~machine
          ~patch:(Option.map (fun (_, bn, _, per, _) -> (bn, per)) patch_load)
          ~params:bx.Sysc_box.params
          ~roots:(List.map (fun ((u : unit_), _) -> u.uname) maintenance_units)
          ~footprint:(fun name -> Option.join (Hashtbl.find_opt Footprints.contract_footprints name))
          ~data_register:data ~helper gadgets body)
  in
  let gadget_values (u : unit_) (span : idx) : (string * int) list =
    let name = u.uname in
    let envs = Instance_boxes.envs boxes name in
    let runtime = runtime_of name envs span in
    let sv = services name in
    let lo, hi =
      match Hashtbl.find_opt Derived_contract.printed_windows name with
      | Some (lo, (_ :: _ as ends)) when patch_blocks name <> None ->
          (* at each instance: the latest end of a busy item, within that instance's span *)
          let hi =
            List.fold_left
              (fun acc e1 ->
                let at e = Sysc_box.upper e1 (fold e) in
                let latest =
                  List.fold_left
                    (fun acc e -> match (acc, at e) with Some a, Some b -> Some (max a b) | _ -> None)
                    (Some 0) ends
                in
                let h =
                  match (latest, at span) with
                  | Some h, Some r -> min h r
                  | Some h, None -> h
                  | None, Some r -> r
                  | None, None -> runtime
                in
                max acc (min h runtime))
              0 envs
          in
          (min lo hi, hi)
      | _ -> (0, runtime)
    in
    let qubits =
      match (List.assoc_opt name qb.q_gadgets, helper name) with
      | Some (q, None, _), _ -> q
      | Some (q, Some why, _), _ ->
          at_machine := (name, why) :: !at_machine;
          q
      | None, Some h -> h
      | None, None ->
          at_machine := (name, "the listing holds no call of it") :: !at_machine;
          machine.Sysc_machine.qubits
    in
    [ ("qubits", qubits); ("runtime", runtime); ("window_lo", lo); ("window_hi", hi) ]
    @ Array.to_list (Array.mapi (fun i x -> (fst fields.(i), x)) sv)
  in
  let reached = Instance_boxes.reached boxes in
  let emitted = List.filter (fun ((u : unit_), _) -> not u.uprogram) (maintenance_units @ scheduled) in
  let c_gadgets =
    List.filter_map
      (fun ((u : unit_), (_, span)) -> if reached u.uname then Some (u.uname, gadget_values u span) else None)
      emitted
  in
  let c_unreached =
    List.filter_map (fun ((u : unit_), _) -> if reached u.uname then None else Some u.uname) emitted
  in
  (* the program: the data register, its blocks' measure qubits, the live ancillas on top *)
  let pname = program.uname in
  let prog_span =
    match List.find_opt (fun ((u : unit_), _) -> u.uprogram) scheduled with
    | Some (_, (_, sp)) -> sp
    | None -> Lit 0
  in
  let prog_runtime = runtime_of "program" [ bx.Sysc_box.params ] prog_span in
  let block_counts =
    List.map
      (fun (c, bn, load, per, blocks) ->
        ( c,
          load,
          per,
          match blocks with Some b -> at b | None -> Option.map (fun d -> (d + bn - 1) / bn) data ))
      loads
  in
  let maintained =
    List.fold_left
      (fun acc (_, _, per, blocks) ->
        match (acc, blocks) with Some a, Some b -> Some (a + (b * per)) | _ -> None)
      (Some 0) block_counts
  in
  let prog_qubits =
    match (data, maintained, qb.q_program_live) with
    | Some d, Some m, Ok l -> d + m + l
    | _, _, Error why ->
        at_machine := ("program", why) :: !at_machine;
        machine.Sysc_machine.qubits
    | _ ->
        at_machine := ("program", "the data register does not evaluate at the point") :: !at_machine;
        machine.Sysc_machine.qubits
  in
  (* `factory-supply`: the factories' workspace for the whole run, and one latency of warm-up *)
  let _, supply_qubits, supply_warmup =
    if !Sysc_machine.factory_supply then Machine_text.supply_load machine else ([||], 0, 0)
  in
  let prog_qubits = prog_qubits + supply_qubits and prog_runtime = prog_runtime + supply_warmup in
  (* every gadget contract above the machine, at once (each service of each gadget) *)
  (match List.rev !over_cap with [] -> () | l -> refuse "`derive-contracts`: %s" (String.concat "; " l));
  (* the self-check: no gadget is printed above every gadget that calls it *)
  (match
     Sysc_qubits.check ~called:qb.q_called ~from_program:qb.q_from_program
       (List.map (fun (name, vs) -> (name, List.assoc "qubits" vs)) c_gadgets)
   with
  | [] -> ()
  | l ->
      refuse "`derive-contracts`: a gadget's qubits are above its callers': %s"
        (String.concat "; "
           (List.map
              (fun (caller, cq, callee, q) -> Printf.sprintf "`%s` %d, called by `%s` %d" callee q caller cq)
              l)));
  let c_program = [ ("qubits", prog_qubits); ("runtime", prog_runtime) ] in
  (* the root: the program's services plus the background maintenance of its data blocks,
     against the machine.  Two figures bound the program's part from above: the listing's
     (each call at its callee's printed contract over its whole printed window, read by
     Sysc_qubits.root_peaks) and the scheduler's (its own sweep, plus the load of the most
     patch blocks held).  Neither is what the VM measures: a contract is the largest peak
     over a gadget's instances and is held over the whole window, and the VM adds the bodies'
     real profiles.  So the root figure is an upper bound, reported with what it is made of,
     and the VM decides.

     It is exact in one case: the program's part is 0.  The root is then the background
     maintenance alone, blocks x the declared load per block, which is what the VM charges
     for the whole run; only then is a root above the machine refused here. *)
  let psv = services pname in
  let listed =
    root_services ~machine ~params:bx.Sysc_box.params
      ~callee:(fun name ->
        Option.map
          (fun vs ->
            ( Array.map (fun (k, _) -> List.assoc k vs) fields,
              List.assoc "window_lo" vs,
              List.assoc "window_hi" vs ))
          (List.assoc_opt name c_gadgets))
      gadgets body
  in
  let c_root =
    Array.to_list
      (Array.mapi
         (fun i x ->
           let background =
             List.fold_left
               (fun acc (_, (load : int array), _, blocks) ->
                 match (acc, blocks) with Some a, Some b -> Some (a + (b * load.(i))) | _ -> None)
               (Some 0) block_counts
           in
           let own, basis =
             match listed with
             | Ok (peaks, units) when peaks.(i) <= x ->
                 ( peaks.(i),
                   match units.(i) with
                   | [] -> "the listing's calls"
                   | l ->
                       String.concat ", "
                         (List.map (fun u -> if u = "program" then "its own operations" else "`" ^ u ^ "`") l)
                       ^ " at the printed contracts, each over its whole window" )
             | _ -> (x, "the scheduler's peak of the program, its callees at their printed peaks")
           in
           match background with
           | None -> (fst fields.(i), -1, cap.(i), false, "the background maintenance does not evaluate")
           | Some b ->
               if own = 0 && b > cap.(i) then
                 refuse
                   "`derive-contracts`: the program holds %s %d at once, above the machine's %d: %d of the \
                    background maintenance"
                   (fst fields.(i))
                   b cap.(i) b;
               ( fst fields.(i),
                 own + b,
                 cap.(i),
                 own = 0,
                 if own = 0 then "the background maintenance alone"
                 else
                   Printf.sprintf "%d of %s%s" own basis
                     (if b > 0 then Printf.sprintf ", %d of the background maintenance" b else "") ))
         psv)
  in
  check_budgets budgets ~c_program ~c_gadgets;
  let layout =
    {
      Sys_ast.machine_input =
        Machine_text.machine_block machine @ Machine_text.machine_specs machine @ machine_inputs
        (* the maintenance mode, declared: `background` comes with the maintenance contracts;
       with `explicit` or `none` the VM demands no contract and verifies that it charges none *);
      before = [ ("maintenance " ^ if maintain then "background" else explicit_round job ctx boxes) ] @ texts;
      gadget_spec = List.map (fun (name, vs) -> (name, spec_text (name, vs))) c_gadgets;
      program_spec =
        [
          Printf.sprintf "spec program:\n  resource { qubits: %d total, runtime: %d ns }" prog_qubits
            prog_runtime;
        ];
    }
  in
  ( layout,
    {
      c_gadgets;
      c_program;
      c_unreached;
      c_fallback = List.sort_uniq compare !fallback;
      c_at_machine = List.sort_uniq compare !at_machine;
      c_qubits_rule = (if region then "per summarised region (`region-qubits`)" else "per called instance");
      c_per_instance = qb.q_per_instance;
      c_round_room = derived_room;
      c_required_inputs = (if maintain then required_inputs texts else []);
      c_budgets = List.length budgets;
      c_root;
    } )
