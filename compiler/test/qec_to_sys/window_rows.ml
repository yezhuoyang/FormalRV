(* The rows and the frames of surgery windows, on small random parts: a check circuit measures its check, sign included;
   the rows that a slot measures are those that the certificate of the surgery checks, with the bridges; a run of slots
   is one loop only where the slots have one part; and a window that does not fit its system is refused. *)

open Formalrv_compile
open Gexpr
open Sysc_ir
module Algebra = Surgery_algebra

let failed = ref 0

let ok what holds =
  if not holds then begin
    incr failed;
    print_endline ("FAIL " ^ what)
  end

let refused what words f =
  match f () with
  | _ -> ok (what ^ ": accepted") false
  | exception Sysc_ir.Refused why -> ok (what ^ ": " ^ why) (Test_support.contains why words)

let code = Code.rotated_surface 3

let env =
  let machine =
    Sysc_machine.of_text
      "machine { qubits: 100000000 total, decoders: 640 total, factories: 8 total, classical_data_bandwidth: \
       10000000 bits/us, qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, \
       max_parallel_gates: 1000000 total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 20000 ns, magic_state_latency_ns: 135000 ns, \
       pauli_frame_update_ns: 25 ns, decoder_window_rounds: 8 total }\n"
  in
  Expand_env.of_unit ~code ~machine ~data_family:"LogicData" ~families:None ~qec_gadgets:[] ~unshifted:true
    ~program:true ~reserved:[] "program"
    [ Qec_ast.FFam (code.name, Lit 3, "LogicData") ]

let state = Random.State.make [| 20270103 |]
let below n = Random.State.int state n
let any l = List.nth l (below (List.length l))
let some_of n = List.filter (fun _ -> below 3 = 0) (List.init n Fun.id)

(* 1. The circuit of a check *)

let measures_its_check () =
  let letters = match below 3 with 0 -> [ Code.PZ ] | 1 -> [ Code.PX ] | _ -> Code.[ PX; PY; PZ ] in
  let check : Code.oper =
    {
      negative = below 2 = 0;
      sites = (0, any letters) :: List.map (fun q -> (q + 1, any letters)) (some_of 5);
    }
  in
  let outcome = BQ (Syn, Lit 0, Lit 1) in
  let circuit = Check_circuit.of_check ~anc:(QG ("c", Lit 0)) ~dq:(fun q -> QD (Lit q)) ~out:outcome check in
  let open Fragment_simulation in
  let sim =
    simulate ~key:raw_key ~is_data:(String.starts_with ~prefix:"d:") (unroll [] (Check_circuit.whole circuit))
  in
  let sites = List.map (fun (q, letter) -> (raw_key [] (QD (Lit q)), letter)) check.sites in
  match against ~what:"check" sim sites check.negative (Hashtbl.find sim.outs (bkey [] outcome)) with
  | () -> true
  | exception Mismatch _ -> false

(* 2. The rows of a slot *)

let part ?(rows = []) name ancilla : Qec_ast.surgery_part =
  let all = Qec_ast.[ PrInit (0, ancilla); PrRead (0, ancilla) ] in
  {
    pname = name;
    pcode = code.name;
    psites = 0;
    pancilla = ancilla;
    pcokernel = 0;
    prows = all @ rows;
    pfamily = None;
  }

let system ?(bridges = 0) rows : Qec_ast.surgery_system =
  { sname = "S"; smeasures = 1; sbridges = bridges; srows = rows; sfamily = None }

let declare parts system =
  Window_slots.file_surgery := Qec_ast.SSystem system :: List.map (fun p -> Qec_ast.SPart p) parts;
  Hashtbl.reset Window_slots.deformed_checks

let random_part () =
  let ancilla = 1 + below 6 in
  let site () = if below 3 = 0 then None else Some (any Qppm_ast.[ X; Y; Z ], below code.n) in
  let news = List.init (1 + below 4) (fun _ -> Qec_ast.PrNew (below 2 = 0, site (), some_of ancilla)) in
  let deform check = List.map (fun k -> Qec_ast.PrDeform (check, k)) (some_of ancilla) in
  let deforms = List.concat_map deform (some_of (List.length code.stabs)) in
  (part ~rows:(news @ deforms @ [ PrFlux (some_of ancilla) ]) "P" ancilla, List.length news)

let rows_of_the_certificate () =
  let part, news = random_part () in
  let bridged = List.init 3 (fun b -> (b, some_of news)) in
  let bridge (b, checks) = Qec_ast.SrBridge (b, List.map (fun i -> (0, i)) checks) in
  declare [ part ] (system ~bridges:3 (SrSlot (0, 1, "P") :: List.map bridge bridged));
  let w = Window_parts.bind env ~wname:"W" ~system:"S" ~slots:1 in
  let bridges = Slot_bridges.number w 0 in
  let rows = Slot_rows.of_slot env ~wname:"W" w 0 code bridges in
  let certified = Part_rows.read [ code ] part in
  let inside, outside =
    Array.split
      (Array.map
         (fun (row : Code.oper) ->
           let inside, outside = List.partition (fun (q, _) -> q < certified.width) row.sites in
           (Algebra.of_oper certified.width { row with sites = inside }, outside))
         rows.news)
  in
  let deformed = Array.mapi (fun i _ -> Part_rows.deformed_string certified i) certified.base in
  let flux = Algebra.mk certified.width in
  List.iter
    (function
      | Qec_ast.PrFlux ancs -> List.iter (fun k -> Algebra.add_letter flux (code.n + k) Code.PZ) ancs
      | _ -> ())
    part.prows;
  let bridges_of sites =
    List.sort compare (List.map (fun (q, _) -> bridges.sites.(q - certified.width)) sites)
  and on_check i = List.filter_map (fun (b, checks) -> if List.mem i checks then Some b else None) bridged in
  Array.for_all2 Algebra.equal (Array.map (Algebra.of_oper certified.width) rows.base) deformed
  && Array.for_all2 Algebra.equal inside (Array.append certified.new_strings [| flux |])
  && Array.for_all (List.for_all (fun (_, letter) -> letter = Code.PX)) outside
  && List.for_all (fun i -> bridges_of outside.(i) = on_check i) (List.init news Fun.id)

(* 3. The frame rows of three slots in a row: one loop for one part, slot by slot for two *)

let factor ?select ?(logical = 0) letter patch : Qec_ast.lfactor =
  {
    Qec_ast.lfam = "LogicData";
    patch = Lit patch;
    logical = Lit logical;
    lkind = letter;
    bound_depth = 0;
    lsel = select;
  }

let frame_loops names =
  let frames name letter bits =
    part ~rows:[ PrNew (false, None, [ 0 ]); PrBy ([ (letter, 0) ], bits) ] name 2
  in
  let slot i name = Qec_ast.SrSlot (i, i + 1, name) in
  declare [ frames "P" X [ 0 ]; frames "Q" Z [ 1 ] ] (system (List.mapi slot names));
  Hashtbl.reset Window_slots.windows;
  let band length : Qec_ast.band = { lo = Lit 0; hi = Lit length } in
  let blocks = List.mapi (fun i _ -> ("LogicData", Lit i)) names and ancilla = band (2 * List.length names) in
  ignore (Expand_stmt.expand_stmt env (Alloc (APhys, ancilla)));
  ignore
    (Open_windows.open_window env ~sys:"S" ~wname:"W"
       ~products:[ [ factor Z 0 ] ]
       ~blocks ~sanc:ancilla ~sout:(band 1));
  let w = Window_slots.find_window env "W" in
  let loops n = function For _ -> n + 1 | _ -> n in
  List.fold_left (fold_prog loops) 0 (Split_windows.part_frames env w ancilla)

(* 4. What does not fit *)

let refusals () =
  let bind ?bridges ?(slots = 1) rows () =
    declare [ part "P" 1 ] (system ?bridges rows);
    Window_parts.bind env ~wname:"W" ~system:"S" ~slots
  in
  let slot = Qec_ast.SrSlot (0, 1, "P") in
  refused "a bridge that is not declared" "bridge 2 outside 2" (bind ~bridges:2 [ slot; SrBridge (2, []) ]);
  refused "a slot bound twice" "bound twice" (bind [ slot; slot ]);
  refused "a slot without a part" "slot 1 has no part" (bind ~slots:2 [ slot ]);
  refused "a part that is not declared" "part `Q` is not declared" (bind [ SrSlot (0, 1, "Q") ]);
  let record = Qec_ast.SelBits (CRec, { lo = Lit 4; hi = Lit 5 }, 0) and cell = Qec_ast.SelSrc (C, Lit 2) in
  let read products () = Product_selectors.read env ~wname:"W" products in
  let under ?select patch = [ factor ?select Z patch; factor ?select Z (patch + 1) ] in
  refused "a product without a selector" "beside products under none"
    (read [ under ~select:record 0; under 2 ]);
  refused "two kinds of selectors" "beside products under source cells"
    (read [ under ~select:record 0; under ~select:cell 2 ]);
  refused "two selectors in one product" "under different selectors"
    (read [ [ factor ~select:record Z 0; factor Z 1 ] ]);
  ok "no selector" (read [ under 0; under 2 ] () = None);
  ok "cells of one register"
    (read [ under ~select:cell 0; under ~select:cell 2 ] ()
    = Some { source = Some C; of_product = [ Lit 2; Lit 2 ] })

let () =
  let each n f = List.for_all Fun.id (List.init n (fun _ -> f ())) in
  ok "the circuit of a check measures it" (each 300 measures_its_check);
  ok "a slot measures the rows of the certificate" (each 500 rows_of_the_certificate);
  ok "slots of one part: one loop" (frame_loops [ "P"; "P"; "P" ] = 1);
  ok "slots of two parts: no loop" (frame_loops [ "P"; "Q"; "P" ] = 0);
  refusals ();
  if !failed > 0 then exit 1;
  print_endline "window rows: 300 check circuits, 500 parts, runs of slots, refusals"
