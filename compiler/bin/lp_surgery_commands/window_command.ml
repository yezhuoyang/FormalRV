(* `lp_surgery window`: a window on one block. *)

let run (request : Surgery_request.t) =
  let code = request.code in
  let labels = Surgery_request.labels request in
  let products = Surgery_products.of_window request in
  let name = Option.value ~default:"LPW" (Surgery_request.option request "--part") in
  let window =
    Lp_block_window.build ~kc:labels ~name
      ~layers:(Surgery_request.integer request "--layers" ~default:1)
      ~copies:(Surgery_request.integer request "--copies" ~default:1)
      code products
  in
  let admission = Surgery_request.admit_part request window.part in
  let report = Lp_surgery.certify ~d:request.distance request.canonical code window.part in
  let rows = List.length code.stabs + report.vertex_checks + report.flux_checks in
  let figures =
    Printf.sprintf
      "\"products\": %d, \"also_measured\": %d, \"skeleton\": {\"vertices\": %d, \"core_edges\": %d, \
       \"augmentation_edges\": %d}, \"rows_per_round\": %d"
      (List.length products) (List.length window.extra) window.vertices window.core window.aug rows
  in
  Surgery_report.print ~name ~code ~admission ~figures report;
  let save path =
    let on_the_block = List.map (fun (letter, label) -> (0, letter, label)) in
    Surgery_window_program.save path ~code
      ~declarations:Qec_ast.[ SSym request.symmetry; SPart window.part; SSystem window.system ]
      {
        code = code.name;
        blocks = 1;
        system = window.system.sname;
        products = Surgery_window_program.products (List.map on_the_block (products @ window.extra));
        measures = window.system.smeasures;
        ancilla = window.part.pancilla;
        rows;
        rounds = Surgery_request.integer request "--rounds" ~default:request.distance;
      }
  in
  Option.iter save (Surgery_request.option request "-o");
  Surgery_report.accepts ~admission report
