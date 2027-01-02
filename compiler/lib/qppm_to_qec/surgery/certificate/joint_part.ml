(* The slots of a window over several blocks as one part on one code: the blocks side by side, the parts' ancilla
   slot after slot and then the bridge qubits, every row with its indices moved. Lp_surgery.certify reads the
   obligations of the whole window from it. *)

open Qec_ast
module Products = Measured_products

(* Where a slot's data qubits, ancilla qubits, logical labels, new checks and stabilizers start. *)
type offsets = { data : int; ancilla : int; label : int; check : int; stabilizer : int }
type slot = { code : Code.block; part : surgery_part; at : offsets }

let is_new = function PrNew _ -> true | _ -> false

(* The slots in order, and the offsets after the last one. *)
let place (codes : Code.block array) (window : Lp_port_window.t) : slot list * offsets =
  let parts = Array.make (Array.length codes) None in
  List.iter
    (function
      | SrSlot (first, past, name) ->
          for i = first to past - 1 do
            parts.(i) <- List.find_opt (fun (p : surgery_part) -> p.pname = name) window.parts
          done
      | _ -> ())
    window.system.srows;
  let parts =
    Array.map (function Some p -> p | None -> Products.refuse "joint: a slot without a part") parts
  in
  let add at (code, (part : surgery_part)) =
    let after =
      {
        data = at.data + code.Code.n;
        ancilla = at.ancilla + part.pancilla;
        label = at.label + code.Code.k;
        check = at.check + List.length (List.filter is_new part.prows);
        stabilizer = at.stabilizer + List.length code.Code.stabs;
      }
    in
    (after, { code; part; at })
  in
  let none = { data = 0; ancilla = 0; label = 0; check = 0; stabilizer = 0 } in
  let ends, slots = List.fold_left_map add none (Array.to_list (Array.combine codes parts)) in
  (slots, ends)

let joint_code (slots : slot list) (ends : offsets) : Code.block =
  let all rows =
    let moved slot (o : Code.oper) =
      { o with Code.sites = List.map (fun (q, p) -> (q + slot.at.data, p)) o.Code.sites }
    in
    List.concat_map (fun slot -> List.map (moved slot) (rows slot.code)) slots
  in
  {
    Code.name = "joint";
    n = ends.data;
    k = ends.label;
    d = (List.hd slots).code.Code.d;
    stabs = all (fun c -> c.Code.stabs);
    log_x = all (fun c -> c.Code.log_x);
    log_z = all (fun c -> c.Code.log_z);
    phases = [];
    tgates = [];
  }

(* The bridge qubits on each new check, by slot and check. *)
let bridges_on (system : surgery_system) : (int * int, int list) Hashtbl.t =
  let on = Hashtbl.create 64 in
  let add bridge check =
    Hashtbl.replace on check (bridge :: Option.value ~default:[] (Hashtbl.find_opt on check))
  in
  List.iter (function SrBridge (bridge, checks) -> List.iter (add bridge) checks | _ -> ()) system.srows;
  on

(* The rows of the joint part, by kind: the slots' new checks with their bridge qubits, deformed checks and flux
   rows, the system's flux rows, and the products. *)
let joint_rows (slots : slot list) (ends : offsets) (system : surgery_system) : part_row list =
  let bridge b = ends.ancilla + b in
  let move by = List.map (( + ) by) in
  let on = bridges_on system in
  let over_slots f = List.concat (List.mapi f slots) in
  let news i slot =
    List.mapi
      (fun check -> function
        | PrNew (negative, data, ancilla) ->
            let bridges = Option.value ~default:[] (Hashtbl.find_opt on (i, check)) in
            PrNew
              ( negative,
                Option.map (fun (letter, q) -> (letter, q + slot.at.data)) data,
                List.sort compare (move slot.at.ancilla ancilla @ List.map bridge bridges) )
        | row -> row)
      (List.filter is_new slot.part.prows)
  and deformed _ slot =
    List.filter_map
      (function
        | PrDeform (check, qubit) -> Some (PrDeform (check + slot.at.stabilizer, qubit + slot.at.ancilla))
        | _ -> None)
      slot.part.prows
  and flux _ slot =
    List.filter_map
      (function PrFlux qubits -> Some (PrFlux (move slot.at.ancilla qubits)) | _ -> None)
      slot.part.prows
  in
  let system_flux = function
    | SrFlux (slot, ancilla, bridges) ->
        let at = (List.nth slots slot).at in
        Some (PrFlux (List.sort compare (move at.ancilla ancilla @ List.map bridge bridges)))
    | _ -> None
  in
  let given product (operators, checks) (slot, given) =
    let { part; at; _ } = List.nth slots slot in
    match
      List.find_map
        (function PrGives (g, _, operator, checks, _) when g = given -> Some (operator, checks) | _ -> None)
        part.prows
    with
    | Some (operator, of_slot) ->
        ( operators @ List.map (fun (letter, label) -> (letter, label + at.label)) operator,
          checks @ move at.check of_slot )
    | None -> Products.refuse "joint: product %d names an undeclared gives" product
  in
  let product = function
    | SrProduct (j, factors) ->
        let operator, checks = List.fold_left (given j) ([], []) factors in
        Some (PrGives (j, false, operator, checks, []))
    | _ -> None
  in
  over_slots news @ over_slots deformed @ over_slots flux
  @ List.filter_map system_flux system.srows
  @ List.filter_map product system.srows

let of_window (codes : Code.block array) (window : Lp_port_window.t) : Code.block * surgery_part =
  let slots, ends = place codes window in
  let system = window.system in
  let ancilla = ends.ancilla + system.sbridges in
  ( joint_code slots ends,
    {
      pname = system.sname;
      pcode = "joint";
      psites = 0;
      pancilla = ancilla;
      pcokernel = 0;
      prows = (PrInit (0, ancilla) :: joint_rows slots ends system) @ [ PrRead (0, ancilla) ];
      pfamily = None;
    } )
