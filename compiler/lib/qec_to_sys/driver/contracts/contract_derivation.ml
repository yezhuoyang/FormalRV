(* `derive-contracts` (C1.4-C1.8): the printed contracts, one block of literals per gadget that a counted call reaches
   ([Gadget_contract]), and the program's own ([Program_contract]).  Nothing here is read by a scheduling decision. *)

open Gexpr
open Sysc_ir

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
          (String.concat ", " (List.map (fun _ -> "0") (Table_lists.find ctx.Service_demand.formals helper)))
    | None -> "none"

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

(* every gadget contract above the machine, at once (each service of each gadget) *)
let check_capacity (values : Gadget_contract.t) : unit =
  match List.rev values.over_capacity with
  | [] -> ()
  | l -> refuse "`derive-contracts`: %s" (String.concat "; " l)

(* the self-check: no gadget is printed above every gadget that calls it *)
let check_callers (values : Gadget_contract.t) c_gadgets : unit =
  match
    Sysc_qubits.check ~called:values.qubits.q_called ~from_program:values.qubits.q_from_program
      (List.map (fun (name, vs) -> (name, List.assoc "qubits" vs)) c_gadgets)
  with
  | [] -> ()
  | l ->
      refuse "`derive-contracts`: a gadget's qubits are above its callers': %s"
        (String.concat "; "
           (List.map
              (fun (caller, cq, callee, q) -> Printf.sprintf "`%s` %d, called by `%s` %d" callee q caller cq)
              l))

let layout (job : Compile_job.t) boxes ctx ~texts ~c_gadgets ~qubits ~runtime : Sys_ast.spec_layout =
  let { Compile_job.machine; maintain; machine_inputs; _ } = job in
  {
    machine_input = Machine_text.machine_block machine @ Machine_text.machine_specs machine @ machine_inputs;
    (* the maintenance mode, declared: `background` comes with the maintenance contracts;
       with `explicit` or `none` the VM demands no contract and verifies that it charges none *)
    before = ("maintenance " ^ if maintain then "background" else explicit_round job ctx boxes) :: texts;
    gadget_spec = List.map (fun (name, vs) -> (name, Contract_text.gadget name vs)) c_gadgets;
    program_spec = [ Contract_text.program ~qubits ~runtime ];
  }

let derive ({ machine; maintain; derived_room; budgets; _ } as job : Compile_job.t) (boxes : Instance_boxes.t)
    ctx ~(scheduled : (unit_ * (Sys_ast.prog * idx)) list) ~(maintenance : Maintenance_contracts.t)
    ~(gadgets : Sys_ast.gadget list) ~(program : unit_) ~(body : Sys_ast.prog) :
    Sys_ast.spec_layout * Compile_output.contract_summary =
  (* the listing's tables are final here: a sum met again is not evaluated again *)
  Sysc_box.with_sums @@ fun () ->
  let values = Gadget_contract.make job boxes maintenance gadgets body in
  let called, unreached =
    maintenance.units @ scheduled
    |> List.filter (fun ((u : unit_), _) -> not u.uprogram)
    |> List.partition (fun ((u : unit_), _) -> Instance_boxes.reached boxes u.uname)
  in
  let c_gadgets =
    List.map (fun ((u : unit_), (_, span)) -> (u.uname, Gadget_contract.values values u.uname span)) called
  in
  let maintained = Program_contract.maintained_blocks values maintenance.loads in
  let runtime = Program_contract.runtime values scheduled in
  let qubits = Program_contract.qubits values maintained in
  (* `factory-supply`: the factories' workspace for the whole run, and one latency of warm-up *)
  let _, supply_qubits, warm_up =
    if !Sysc_machine.factory_supply then Machine_text.supply_load machine else ([||], 0, 0)
  in
  let qubits = qubits + supply_qubits and runtime = runtime + warm_up in
  check_capacity values;
  check_callers values c_gadgets;
  let c_program = [ ("qubits", qubits); ("runtime", runtime) ] in
  let c_root =
    Program_contract.root values maintained ~program:program.uname ~contracts:c_gadgets gadgets body
  in
  check_budgets budgets ~c_program ~c_gadgets;
  ( layout job boxes ctx ~texts:maintenance.texts ~c_gadgets ~qubits ~runtime,
    {
      Compile_output.c_gadgets;
      c_program;
      c_unreached = List.map (fun ((u : unit_), _) -> u.uname) unreached;
      c_fallback = List.sort_uniq compare values.fallback;
      c_at_machine = List.sort_uniq compare values.at_machine;
      c_qubits_rule =
        (if Compile_job.has job "region-qubits" then "per summarised region (`region-qubits`)"
         else "per called instance");
      c_per_instance = values.qubits.q_per_instance;
      c_round_room = derived_room;
      c_required_inputs = (if maintain then Contract_text.required_inputs maintenance.texts else []);
      c_budgets = List.length budgets;
      c_root;
    } )
