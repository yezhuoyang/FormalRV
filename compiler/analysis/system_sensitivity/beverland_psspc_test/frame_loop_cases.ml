(* `frame-loops`: a frame carried from trip to trip and past the join of two branches. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  (* frame-loops: a loop whose body leaves a Clifford C of order m carries C^k into trip k, as a choice on k mod m;
     each trip's read is the read of the written-out loop (frame-unroll, the exact reference) *)
  let reads p =
    List.filter_map
      (function MeasP (fs, c) -> Some (List.map (fun (f : pfactor) -> f.kind) fs, c) | _ -> None)
      (Measurement_lowering.flatten_items p)
  in
  let rec arms = function Ite (_, a, b) -> a :: arms b | a -> [ a ] in
  let loop_body extra = seq_all ([ MeasP ([ factor X 0 ], { creg = C; cidx = Var "fi" }) ] @ extra) in
  let check_loop name extra m =
    let body = loop_body extra in
    let concrete = seq_all [ ForRange ("fi", Lit 0, Lit 5, body); Meas (Lit 0, Lit 9) ] in
    let out, report = Pbc_frame.apply_generated ~discard_final_quantum:true ~frame_loops:true concrete in
    let reference, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:8 concrete in
    let expected = reads reference in
    (match Passes.flat out with
    | App (ForRange ("fi", _, _, choice), after) | App (App (ForRange ("fi", _, _, choice), after), Nop) ->
        let a = arms choice in
        check (name ^ ": one arm per residue") (List.length a = m);
        let trips = List.init 5 (fun k -> Grid_layers.subst_ast "fi" (Lit k) (List.nth a (k mod m))) in
        check
          (name ^ ": every trip reads what the written-out loop reads, kinds and records")
          (List.concat_map reads trips @ reads after = expected);
        check
          (name ^ ": every trip is the written-out loop's trip, signs included")
          (Measurement_lowering.flatten_items (Passes.flat (seq_all (trips @ [ after ])))
          = Measurement_lowering.flatten_items (Passes.flat reference));
        check
          (name ^ ": the arms execute no quarter")
          (List.for_all (fun x -> Pbc_frame.data_quarters x = 0) a);
        check (name ^ ": reported") (List.assoc_opt "loop frame carried" report.boundaries = Some 1)
    | _ -> check (name ^ ": the loop is a choice on its index") false);
    (* symbolic count: the exit frame is materialized by a choice on n mod m *)
    let symbolic = ForRange ("fi", Lit 0, Var "fn", body) in
    let out, _ = Pbc_frame.apply_generated ~frame_loops:true symbolic in
    match Passes.flat out with
    | App (ForRange ("fi", _, _, choice), exits) ->
        check
          (name ^ ", symbolic n: one arm per residue, and one exit per residue")
          (List.length (arms choice) = m
          && List.length (arms exits) = m
          && Pbc_frame.data_quarters (List.hd (arms exits)) = 0)
    | _ -> check (name ^ ", symbolic n: a loop and its exit choice") false
  in
  check_loop "frame-loops, H each trip (m = 2)" [ hq (Lit 0) ] 2;
  check_loop "frame-loops, H then S each trip (m = 3)" [ hq (Lit 0); sq (Lit 0) ] 3;
  let off, _ =
    Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all [ ForRange ("fi", Lit 0, Lit 5, loop_body [ hq (Lit 0) ]); Meas (Lit 0, Lit 9) ])
  in
  check "frame-loops off: the loop materializes its quarters every trip" (Pbc_frame.data_quarters off > 0);
  (* branch joins *)
  let join = seq_all [ Ite (PNonzero (Var "fg"), hq (Lit 0), seq_all [ hq (Lit 0) ]); Meas (Lit 0, Lit 0) ] in
  let out, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~frame_loops:true join in
  check "frame-loops: two arms that leave H carry it past the join, and the read is X"
    (Passes.flat out
    = Passes.flat
        (seq_all [ Ite (PNonzero (Var "fg"), Nop, Nop); MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 }) ])
    );
  let differ = seq_all [ Ite (PNonzero (Var "fg"), hq (Lit 0), sq (Lit 0)); Meas (Lit 0, Lit 0) ] in
  let out, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~frame_loops:true differ in
  let plain, _ = Pbc_frame.apply_generated ~discard_final_quantum:true differ in
  check "frame-loops: arms that leave different frames each materialize their own"
    (Passes.flat out = Passes.flat plain)
