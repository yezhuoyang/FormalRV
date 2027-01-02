(* The `qubits` and the service peaks of the derived contracts, read from the listing. *)

open Gexpr

(* `derive-contracts`: the `qubits` of every gadget a listing calls (Sysc_qubits).  A bound above
   the machine's qubits says nothing a caller can use: the machine's value is printed for it,
   as for a unit with no bound, and the reason is kept for the report.  [helper]: the bound a
   compiler helper has by its construction. *)
type qubits_contracts = {
  q_gadgets :
    (string * (int * string option * Sysc_qubits.bound)) list (* printed, why the machine's, parts *);
  q_program_live : (int, string) result;
  q_called : (string * string) list;
  q_from_program : string list;
      (* under the region rule: gadget, printed, the per-instance value, where they differ *)
  q_per_instance : (string * int * int) list;
}

(* how long an operation of a listing lasts on the machine *)
let op_hold (m : Sysc_machine.t) (o : Sys_ast.op) : idx option =
  match o.Sys_ast.kind with
  | Sys_ast.Gate1q _ -> Some (Lit m.Sysc_machine.gate1q_ns)
  | Sys_ast.Gate2q _ -> Some (Lit m.Sysc_machine.gate2q_ns)
  | Sys_ast.Measure _ -> Some (Lit m.Sysc_machine.measure_ns)
  | Sys_ast.Route -> Some (Lit m.Sysc_machine.route_ns)
  | Sys_ast.RequestAncilla _ -> Some (Lit m.Sysc_machine.reset_ns)
  | Sys_ast.ReleaseAncilla _ -> Some (Lit 0)
  (* `factory-supply`: the VM ends a request's frame no earlier than its slot window [t, t + output_period), so a
     trip's extent, and with it how many trips of a loop overlap, runs to the window's end *)
  | Sys_ast.RequestMagic k ->
      let hold = Sysc_machine.magic_hold m k in
      Some (Lit (match Sysc_machine.slot_ns m k with Some p -> max p hold | None -> hold))
  | Sys_ast.DecodeSyndrome _ -> Some (Sysc_machine.decode_latency_idx m (Operation_durations.decode_bits o))
  | Sys_ast.DecodeSyndromeInput (_, input) ->
      Some (fold (Add (Sysc_machine.decode_latency_idx m (Operation_durations.decode_bits o), input)))
  | Sys_ast.DecodeSyndromeStreamed _ -> Some (Operation_durations.on_machine m o)
  | Sys_ast.PauliFrameUpdate | Sys_ast.PauliFrameTable | Sys_ast.ParityRecord _ ->
      Some (Lit m.Sysc_machine.frame_ns)
  (* a premise lasts its declared latency (docs/design/PREMISE_LAYER.md) *)
  | Sys_ast.Premise n -> Some (Lit (Premise_decl.field (Sysc_machine.premise m n) "latency"))
  | _ -> None

(* a premise's declared workspace, which the VM charges over its latency *)
let premise_workspace (m : Sysc_machine.t) (n : string) : int =
  match List.find_opt (fun (p : Premise_decl.t) -> p.Premise_decl.name = n) m.Sysc_machine.premises with
  | Some p -> Premise_decl.field p "workspace_qubits"
  | None -> 0

let rec qubits_contracts ?(region = false) ~(machine : Sysc_machine.t) ~(patch : (int * int) option)
    ~(params : Sysc_box.env) ~(roots : string list) ~(footprint : string -> Footprints.fp list option)
    ~(data_register : int option) ~(helper : string -> int option) (gadgets : Sys_ast.gadget list)
    (program : Sys_ast.prog) : qubits_contracts =
  let machine_qubits = machine.Sysc_machine.qubits in
  let c =
    Qubit_scopes.make ~region ~premise_workspace:(premise_workspace machine) ~params ~patch
      ~hold:(op_hold machine) gadgets
  in
  let d = Sysc_qubits.derive c ~roots ~footprint ~fixed:helper ~data_register gadgets program in
  {
    q_gadgets =
      List.map
        (fun (name, (b : Sysc_qubits.bound)) ->
          let value, why =
            match b.Sysc_qubits.qubits with Ok a -> (a, None) | Error m -> (machine_qubits, Some m)
          in
          ( name,
            if value > machine_qubits then
              ( machine_qubits,
                Some
                  (Printf.sprintf "the derived bound %d is above the machine's %d qubits" value machine_qubits),
                b )
            else (value, why, b) ))
        d.Sysc_qubits.bounds;
    q_program_live = d.Sysc_qubits.program_live;
    q_called = d.Sysc_qubits.called;
    q_from_program = d.Sysc_qubits.from_program;
    q_per_instance = [];
  }
  |> fun r ->
  if not region then r
  else begin
    let one =
      qubits_contracts ~region:false ~machine ~patch ~params ~roots ~footprint ~data_register ~helper gadgets
        program
    in
    {
      r with
      q_per_instance =
        List.filter_map
          (fun (name, (v, _, _)) ->
            match List.assoc_opt name one.q_gadgets with
            | Some (w, _, _) when w <> v -> Some (name, v, w)
            | _ -> None)
          r.q_gadgets;
    }
  end

(* `derive-contracts`: the program's service peaks as the VM charges them, read from the listing
   (Sysc_qubits.root_peaks): each call at its callee's printed services over its printed window,
   an operation of the program at its own load. *)
let root_services ~(machine : Sysc_machine.t) ~(params : Sysc_box.env)
    ~(callee : string -> (int array * int * int) option) (gadgets : Sys_ast.gadget list)
    (program : Sys_ast.prog) : (int array * string list array, string) result =
  let own at ~(guard : Sys_ast.rec_band list) (o : Sys_ast.op) =
    let load = Sysc_machine.zero_services () in
    let patch = List.exists (fun (st : Sys_ast.site) -> st.Sys_ast.spauli <> None) o.Sys_ast.sites in
    match o.Sys_ast.kind with
    | Sys_ast.PauliFrameUpdate | Sys_ast.PauliFrameTable ->
        let bits =
          List.fold_left
            (fun acc (b : Sys_ast.rec_band) ->
              match (acc, at (fold b.Sys_ast.rlen)) with Some a, Some n -> Some (a + n) | _ -> None)
            (Some 0) (guard @ o.Sys_ast.reads)
        in
        Option.map
          (fun b ->
            if b > 0 then load.(3) <- Sysc_machine.rate b machine.Sysc_machine.frame_ns;
            (load, machine.Sysc_machine.frame_ns))
          bits
    | Sys_ast.ReleaseAncilla _ when not patch -> Some (load, 0)
    | _ -> None
  in
  Sysc_qubits.root_peaks
    (Qubit_scopes.make ~params ~patch:None ~hold:(op_hold machine) gadgets)
    ~services:6 ~callee ~own program
