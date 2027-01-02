(* What the surgery certificate reads from a part (`Part_layers`, `Part_faces`), on parts written out by hand: two
   vertices on data qubits 0 and 1, an edge between them, and the copy of all three one layer up. Each way such a
   part can fail to be a thickening. *)
open Formalrv_compile
open Qec_ast

let failures = ref 0

let check what ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n" what)

let on_data qubit ancilla = PrNew (false, Some (Qppm_ast.Z, qubit), ancilla)
let copy ancilla = PrNew (false, None, ancilla)

(* ancilla: the edge 0, the vertical qubits 1 and 2, the edge 3 one layer up *)
let checks = [ on_data 0 [ 0; 1 ]; on_data 1 [ 0; 2 ]; copy [ 1; 3 ]; copy [ 2; 3 ] ]
let face = [ 0; 1; 2; 3 ]

let read ?(ancilla = 4) checks flux_rows =
  let part =
    {
      pname = "P";
      pcode = "C";
      psites = 0;
      pancilla = ancilla;
      pcokernel = 0;
      prows = checks;
      pfamily = None;
    }
  in
  let layers = Part_layers.of_part part in
  (layers, Part_faces.of_rows layers flux_rows)

let thickens (layers, faces) = Part_faces.thickens faces layers

let whole () =
  let ((layers, faces) as part) = read checks [ face ] in
  check "two layers of two vertices" (layers.layers = 2 && layers.vertices = [ 0; 1 ] && layers.complete);
  check "a copy is above its vertex" (layers.layer = [| 0; 0; 1; 1 |] && layers.vertex = [| 0; 1; 0; 1 |]);
  check "the edges of each layer"
    (layers.edges = [ 0; 3 ]
    && Part_layers.edges_of_layer layers 1 = [ 3 ]
    && Part_layers.ends layers 3 = [ 0; 1 ]);
  check "a face joins an edge to its copy" (Hashtbl.find_opt faces.copy_above 0 = Some 3);
  check "a thickening" (thickens part);
  let parallel = [ on_data 0 [ 0; 1; 4 ]; on_data 1 [ 0; 2; 4 ]; copy [ 1; 3; 5 ]; copy [ 2; 3; 5 ] ] in
  let ((_, faces) as part) = read ~ancilla:6 parallel [ face; [ 1; 2; 4; 5 ]; [ 0; 4 ]; [ 3; 5 ] ] in
  check "parallel edges: a cycle in each layer" (thickens part && List.length faces.cycles = 2)

let broken () =
  let fails what part = check what (not (thickens part)) in
  fails "a vertex with two copies in one layer"
    (read ~ancilla:5
       [ on_data 0 [ 0; 1; 4 ]; on_data 1 [ 0; 2 ]; copy [ 1; 3 ]; copy [ 2; 3 ]; copy [ 4 ] ]
       [ face ]);
  fails "a check that no vertical qubit reaches" (read (checks @ [ copy [] ]) [ face ]);
  fails "a part without data" (read [ copy [ 0 ]; copy [ 0 ] ] []);
  fails "an edge with no face" (read checks []);
  fails "two faces on an edge" (read checks [ face; face ]);
  fails "a face without one of its vertical qubits" (read checks [ [ 0; 1; 3 ] ]);
  fails "a flux row of three edges" (read ~ancilla:5 checks [ face; [ 0; 3; 4 ] ])

let () =
  whole ();
  broken ();
  if !failures > 0 then exit 1;
  print_endline "ok   the layers and faces of a surgery part"
