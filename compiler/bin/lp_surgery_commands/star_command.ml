(* `lp_surgery star`: a window over several blocks, each product a factor on block 0 times a factor on its own
   further block. *)
open Qec_ast

let count holds list = List.length (List.filter holds list)

(* the part bound to each slot of the system *)
let parts_of_slots (star : Lp_merged_codes.star) =
  let part name = List.find (fun (p : surgery_part) -> p.pname = name) star.parts in
  List.concat_map
    (function SrSlot (first, past, name) -> List.init (past - first) (fun _ -> part name) | _ -> [])
    star.ssystem.srows

(* the checks of the merged code: each slot's stabilizers and new rows, and the system's flux rows *)
let merged_rows (code : Code.block) (star : Lp_merged_codes.star) =
  let new_row = function PrNew _ | PrFlux _ -> true | _ -> false in
  List.fold_left
    (fun total (p : surgery_part) -> total + List.length code.stabs + count new_row p.prows)
    (count (function SrFlux _ -> true | _ -> false) star.ssystem.srows)
    (parts_of_slots star)

let run (request : Surgery_request.t) =
  let code = request.code in
  let labels = Surgery_request.labels request in
  let products = Surgery_products.of_star request in
  let name = Option.value ~default:"LPS" (Surgery_request.option request "--part") in
  let star =
    Lp_merged_codes.build_star ~kc:labels ~port_kc:labels ~name
      ~layers:(Surgery_request.integer request "--layers" ~default:1)
      ~copies:(Surgery_request.integer request "--copies" ~default:1)
      code code products
  in
  let blocks = List.length products + 1 in
  let admission = Surgery_request.admit_system request star.parts star.ssystem in
  let joint_code, joint_part = Lp_surgery.joint (Array.make blocks code) star in
  let report = Lp_surgery.certify ~blocks ~d:request.distance request.canonical joint_code joint_part in
  let rows = merged_rows code star in
  let ancilla =
    List.fold_left (fun total (p : surgery_part) -> total + p.pancilla) star.bridges (parts_of_slots star)
  in
  let figures =
    Printf.sprintf
      "\"products\": %d, \"also_measured\": %d, \"slots\": %d, \"bridge_qubits\": %d, \"window_ancilla\": \
       %d, \"rows_per_round\": %d"
      (List.length products) (List.length star.sextra) blocks star.bridges ancilla rows
  in
  Surgery_report.print ~name ~code ~admission ~figures report;
  let save path =
    let product j ((data, label), (port, port_label)) = [ (0, data, label); (j + 1, port, port_label) ] in
    (* the declared rows the slots' own windows measure come after the products, each on its slot's block *)
    let also (slot, (letter, label)) = [ (slot, letter, label) ] in
    Surgery_window_program.save path ~code
      ~declarations:
        ((SSym request.symmetry :: List.map (fun p -> SPart p) star.parts) @ [ SSystem star.ssystem ])
      {
        code = code.name;
        blocks;
        system = star.ssystem.sname;
        products = Surgery_window_program.products (List.mapi product products @ List.map also star.sextra);
        measures = star.ssystem.smeasures;
        ancilla;
        rows;
        rounds = Surgery_request.integer request "--rounds" ~default:request.distance;
      }
  in
  Option.iter save (Surgery_request.option request "-o");
  Surgery_report.accepts ~admission report
