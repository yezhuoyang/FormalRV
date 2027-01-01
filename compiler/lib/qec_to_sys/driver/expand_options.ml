(* The options P2 reads, the premises and the shares of background maintenance, set before the expansion. *)

open Sysc_ir
open Compile_options
open Compile_job

(* `premise=NAME` (docs/design/PREMISE_LAYER.md): a paper's undemonstrated construction lowered to the
   machine file's `spec premise.NAME`; a figure that uses one is conditional on it *)
(* `premise=NAME@CODE`: only the constructions whose blocks are all of code CODE, a code of the program *)
(* `premise=NAME:GADGET` (the `call` kind): each call of GADGET or of a copy of it is the declared premise *)
let premises ({ opts; machine; f = input; _ } : t) =
  Expand_premise.premise_codes := [];
  Expand_premise.premise_calls :=
    List.filter_map
      (fun o ->
        match value_of "premise" o with
        | Some k when String.contains k ':' ->
            let i = String.index k ':' in
            let name = String.sub k 0 i and g = String.sub k (i + 1) (String.length k - i - 1) in
            if name = "" || g = "" then refuse "`premise=%s`: the call kind is `premise=NAME:GADGET`" k;
            if List.mem name Expand_premise.premise_kinds then
              refuse "`premise=%s`: `%s` names a lowering of its own; a call premise needs a name of its own"
                k name;
            let n = String.length g in
            if
              not
                (List.exists
                   (fun (x : Qec_ast.gadget) ->
                     let x = x.Qec_ast.gname in
                     x = g || (String.length x > n + 2 && String.sub x 0 (n + 2) = g ^ "__"))
                   input.Qec_ast.gadgets)
            then refuse "`premise=%s`: the program has no gadget `%s`, nor a copy of it (`%s__…`)" k g g;
            ignore (Sysc_machine.premise machine name);
            Some (name, g)
        | _ -> None)
      opts;
  Expand_premise.premises :=
    List.filter_map
      (fun o ->
        match value_of "premise" o with
        | None -> None
        | Some k when String.contains k ':' -> Some (String.sub k 0 (String.index k ':'))
        | Some k ->
            let k =
              match String.index_opt k '@' with
              | None -> k
              | Some i ->
                  let name = String.sub k 0 i and c = String.sub k (i + 1) (String.length k - i - 1) in
                  let codes = List.map (fun (b : Code.block) -> b.Code.name) input.Qec_ast.codes in
                  if not (List.mem c codes) then
                    refuse "`premise=%s@%s`: `%s` is not a code of the program (its codes: %s)" name c c
                      (String.concat ", " codes);
                  Expand_premise.premise_codes := (name, c) :: !Expand_premise.premise_codes;
                  name
            in
            if not (List.mem k Expand_premise.premise_kinds) then
              refuse "`premise=%s`: no lowering is named `%s` (known: %s)" k k
                (String.concat ", " Expand_premise.premise_kinds);
            ignore (Sysc_machine.premise machine k);
            Some k)
      opts

(* `maintenance-routing=K`, `maintenance-classical=K`: every maintenance round helper is routed
   (P4) and scheduled (P6) within K qubits/us of routing, K bits/us of classical data, before
   any of them is compiled: the reserve, the program's calls and the contracts of P3 read the
   same helper.  A round of all its checks at once is bursty (its measurements' bits in one
   measurement time); a share spreads it, and the block is charged at most the share. *)
let maintenance_shares ({ opts; maintain; _ } as job : t) =
  Hashtbl.reset Service_load.background_caps;
  let routing_share = least maintenance_routing_of opts
  and classical_share = least maintenance_classical_of opts in
  if routing_share < max_int || classical_share < max_int then begin
    if not maintain then
      refuse
        "`maintenance-routing=K` and `maintenance-classical=K` cap the rounds of background maintenance: \
         they need it";
    let cap = Array.make 5 max_int in
    cap.(3) <- classical_share;
    cap.(4) <- routing_share;
    List.iter
      (fun name -> Hashtbl.replace Service_load.background_caps name cap)
      (List.concat_map (maintenance_rounds job) (maintained_codes job))
  end

(* The factories: a supply is declared by the machine, and every stage must read it the same way. *)
let factories ({ opts; machine; _ } : t) =
  (* `factory-holds` is read by P2 (the request check), P6 and C6: set before all of them *)
  Sysc_machine.factory_holds := List.mem "factory-holds" opts;
  Sysc_machine.factory_supply := List.mem "factory-supply" opts;
  (* the VM reads a contract's supply whatever the options: a listing must be compiled the same way *)
  if (not !Sysc_machine.factory_supply) && Machine_text.supply_contracts machine <> [] then
    refuse "the machine's factory contracts declare `output_period`: compile with `factory-supply`";
  List.iter
    (fun c ->
      let field = Sysc_machine.factory_field c in
      if field "output_period" < field "latency" then
        refuse
          "a factory contract's `output_period` %d ns is below its `latency` %d ns: a factory makes one \
           state per latency at best; declare more factories"
          (field "output_period") (field "latency"))
    (Machine_text.supply_contracts machine);
  if !Sysc_machine.factory_supply && List.mem "late-requests" opts then
    refuse "`factory-supply` and `late-requests` do not go together: a supply request has no latency to move"

let set ({ opts; code; routed; machine; _ } as job : t) =
  Hashtbl.reset Sys_ast.listing_tables;
  (* a synthesized rotation walks its certified word, so its tables are known: the listing states
     those that the point leaves out *)
  if !Parameter_point.point <> None then
    List.iter
      (fun (name, entries) ->
        if not (List.mem_assoc name !Parameter_point.point_texts) then Sys_ast.register_table name entries)
      (Rotation_synthesis.tables ());
  Sys_ast.certificates := [];
  Expand_checks.colour_rounds := List.mem "colour-rounds" opts;
  Expand_checks.route_rounds := List.mem "route-rounds" opts;
  Window_slots.layered_windows := List.mem "layered-windows" opts;
  Table_numbers.enabled := List.mem "table-numbers" opts;
  Service_demand.stream_decodes := List.mem "stream-decodes" opts;
  Service_demand.stream_records := List.mem "stream-records" opts;
  Data_register.div_blocks := List.mem "div-blocks" opts;
  Unit_facts.site_blocks := List.mem "site-blocks" opts;
  Expand_checks.round_major := List.mem "round-major" opts || List.mem "seam-rounds" opts;
  Expand_checks.layered_rounds := List.mem "layered-rounds" opts;
  Expand_checks.transversal_layers := List.mem "transversal-layers" opts;
  Expand_checks.reset_once := List.mem "reset-once" opts;
  Expand_checks.merge_prep := List.mem "merge-prep" opts;
  Expand_checks.seam_rounds := List.mem "seam-rounds" opts;
  premises job;
  Expand_checks.seam_layer := List.mem "seam-layer" opts;
  Expand_checks.literal_members := List.mem "literal-members" opts;
  Expand_checks.cat_labels := List.mem "cat-labels" opts;
  Expand_env.contact_rounds := List.mem "contact-rounds" opts;
  Address_separation.kbase_apart := List.mem "contact-rounds" opts;
  Gexpr.keep_wide_powers := List.mem "seam-layer" opts || List.mem "wide-powers" opts;
  Expand_checks.clone_requires := List.mem "clone-requires" opts;
  Expand_checks.heavy_route := List.mem "heavy-route" opts;
  Expand_checks.local_rounds := List.mem "local-rounds" opts;
  Expand_checks.local_rounds_code := if !Expand_checks.local_rounds then Some code else None;
  Expand_checks.routed_helpers := List.map fst routed;
  maintenance_shares job;
  Expand_checks.route_capacity := Sysc_syscall.route_limit machine;
  (Expand_checks.round_room := fun name -> cap_private job name (round_room job name));
  Expand_checks.parallel_decode := List.mem "parallel-decode" opts;
  Expand_checks.independent_decodes := List.mem "independent-decodes" opts;
  Expand_checks.cell_decode := List.mem "cell-decode" opts;
  Expand_checks.cat_checks := List.mem "cat-checks" opts;
  Lattice_templates.lattice_surgery := List.mem "lattice-surgery" opts;
  Expand_env.defer_frames := List.mem "defer-frames" opts;
  Expand_ladders.frame_widths := List.mem "frame-widths" opts;
  Expand_extractor.extractors := List.mem "extractors" opts;
  Service_load.early_readouts := List.mem "early-readouts" opts;
  Expand_ladders.fan_ladders := List.mem "fan-ladders" opts;
  Expand_ladders.fan_literals := List.mem "fan-literals" opts;
  factories job;
  Expand_ladders.fan_cap := min 256 machine.Sysc_machine.max_parallel_gates;
  Hashtbl.reset Expand_ladders.fan_widths;
  Hashtbl.reset Expand_checks.independent_binders;
  Address_separation.reset_apart ();
  Hashtbl.reset Expand_checks.family_binders;
  Expand_checks.family_conditions := [];
  Expand_checks.families_proved := 0
