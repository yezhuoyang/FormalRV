(* `frame-unroll`: a loop of literal bounds written out, so that the frame crosses its trips. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  (* frame-unroll (C-frame): a loop of literal bounds whose body holds quarters is written out, so the
     frame crosses its trips. *)
  let reads = seq_all (List.init 3 (fun k -> Meas (Lit k, Lit k))) in
  let loop = seq_all [ ForRange ("frameI", Lit 0, Lit 3, hq (Var "frameI")); reads ] in
  let kept, report = Pbc_frame.apply_generated ~discard_final_quantum:true loop in
  check "without frame-unroll a loop's quarters stay inside it"
    (report.materialized = 3
    && List.assoc_opt "loop written out" report.boundaries = None
    && Passes.flat kept
       <> Passes.flat (seq_all (List.init 3 (fun k -> MeasP ([ factor X k ], { creg = C; cidx = Lit k })))));
  let out, report = Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:3 loop in
  check "frame-unroll: three trips of H, then Z reads, are three X reads"
    (Passes.flat out
     = Passes.flat (seq_all (List.init 3 (fun k -> MeasP ([ factor X k ], { creg = C; cidx = Lit k }))))
    && report.absorbed = 9 && report.materialized = 0
    && List.assoc_opt "loop written out" report.boundaries = Some 1);
  let out, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:2 loop in
  check "frame-unroll keeps a loop of more trips than its limit" (Passes.flat out = Passes.flat kept);
  let symbolic = seq_all [ ForRange ("frameI", Lit 0, Var "frameN", hq (Var "frameI")); reads ] in
  let out, report = Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:8 symbolic in
  check "frame-unroll keeps a loop of symbolic bounds"
    (List.assoc_opt "loop written out" report.boundaries = None
    && Passes.flat out = Passes.flat (fst (Pbc_frame.apply_generated ~discard_final_quantum:true symbolic)));
  (* a Clifford of finite order on one qubit: two trips of S are Z, four are the identity *)
  let two, report = Pbc_frame.apply_generated ~unroll:4 (ForRange ("frameI", Lit 0, Lit 2, sq (Lit 0))) in
  check "frame-unroll: S over two trips is the Pauli frame Z"
    (Passes.flat two = FrameP [ factor Z 0 ] && report.cancelled = 2);
  let four, report = Pbc_frame.apply_generated ~unroll:4 (ForRange ("frameI", Lit 0, Lit 4, sq (Lit 0))) in
  check "frame-unroll: S over four trips is the identity" (Passes.flat four = Nop && report.cancelled = 4);
  (* each trip's read goes through the quarters of the trips before it: S then an X read is a Y read *)
  let reads_through =
    ForRange
      ( "frameI",
        Lit 0,
        Lit 2,
        seq_all [ sq (Lit 0); MeasP ([ factor X 0 ], { creg = C; cidx = Var "frameI" }) ] )
  in
  let out, _ = Pbc_frame.apply_generated ~discard_final_quantum:true ~unroll:2 reads_through in
  let expected, _ =
    Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all
         [
           sq (Lit 0);
           MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 });
           sq (Lit 0);
           MeasP ([ factor X 0 ], { creg = C; cidx = Lit 1 });
         ])
  in
  check "frame-unroll reads each trip through the earlier trips' quarters, as the written-out program"
    (Passes.flat out = Passes.flat expected
    &&
    match Passes.flat out with
    | App (MeasP ([ { kind = Y; _ } ], _), _) | App (App (_, MeasP ([ { kind = Y; _ } ], _)), _) -> true
    | p ->
        Measurement_lowering.flatten_items p
        |> List.exists (function MeasP ([ { kind = Y; _ } ], _) -> true | _ -> false))
