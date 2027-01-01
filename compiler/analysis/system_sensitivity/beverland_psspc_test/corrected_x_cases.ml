(* A CX onto a wire just measured in X and corrected does nothing, and is left out when nobody reads its records. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  let cx, _, _ = Ppmc.rots_to_ppm_from (Lit 10) (Lit 100) (Ppmc.cx_rots_sym (Lit 0) (Lit 1)) in
  let reset_h, _, _ = Ppmc.rots_to_ppm_from (Lit 13) (Lit 106) (Ppmc.h_rots_sym (Lit 1)) in
  let outcome = { creg = C; cidx = Lit 0 } in
  let read = MeasP ([ factor X 1 ], outcome) in
  let correction = Cond (outcome, seq_all [ FrameP [ factor X 2 ]; FrameP [ factor Z 0; factor Z 1 ] ]) in
  let corrected = seq_all [ read; correction; cx; reset_h ] in
  let dropped, _ = Pbc_frame.apply_generated corrected in
  check "corrected X eigenstate removes only the following generated CX"
    (Pbc_frame.data_quarters dropped = 3
    && Passes.flat dropped = Passes.flat (seq_all [ read; correction; reset_h ]));
  let keeps label body =
    check label (Frame_idioms.corrected_x_cx ~distinct:[] ~bounds:[] ~outside:[] body = None)
  in
  keeps "missing X-read correction retains the CX"
    (seq_all [ read; Cond (outcome, FrameP [ factor Z 0 ]); cx; reset_h ]);
  keeps "an intervening target operation retains the CX"
    (seq_all [ read; Cond (outcome, seq_all [ FrameP [ factor X 1 ]; FrameP [ factor Z 1 ] ]); cx; reset_h ]);
  keeps "selected target correction retains the CX"
    (seq_all [ read; Cond (outcome, FrameP [ { (factor Z 1) with sel = Some outcome } ]); cx; reset_h ]);
  keeps "selected factors in a CX capsule retain the CX"
    (seq_all
       [
         read; correction; Stream_windows.map_stmt (fun f -> { f with sel = Some outcome }) Fun.id cx; reset_h;
       ]);
  keeps "aliased private CX outcomes retain the CX"
    (seq_all [ read; correction; Qppm_ast.map_exprs (function Lit 101 -> Lit 100 | e -> e) cx; reset_h ]);
  let observer = Cond ({ creg = M; cidx = Lit 100 }, FrameP [ factor Z 2 ]) in
  keeps "an observed private CX outcome retains its producer"
    (seq_all [ read; correction; cx; observer; reset_h ]);
  check "an enclosing continuation cannot observe an eliminated CX record"
    (Frame_idioms.corrected_x_cx ~distinct:[] ~bounds:[] ~outside:[ observer ] corrected = None);
  let nested = seq_all [ Ite (PNonzero (Var "active"), corrected, Nop); observer ] in
  let nested, _ = Pbc_frame.apply_generated nested in
  check "outer continuations reach the actual nested-region privacy guard" (Pbc_frame.data_quarters nested = 6);
  List.iter
    (fun loop ->
      let body = loop (Ite (PIsZero (Var "trip"), corrected, observer)) in
      let body, _ = Pbc_frame.apply_generated body in
      check "a different loop trip may observe the private CX records" (Pbc_frame.data_quarters body = 6))
    [
      (fun b -> ForRange ("trip", Lit 0, Lit 2, b));
      (fun b -> ForRangeH ("trip", Lit 0, Lit 2, b));
      (fun b -> ForRangeDown ("trip", Lit 2, b));
    ];
  let symbolic =
    Qppm_ast.map_exprs (function Lit 0 -> Var "control" | Lit 1 -> Var "target" | e -> e) corrected
  in
  keeps "unresolved corrected-X control/target alias retains the CX" symbolic;
  (* Compare complete coherent columns, including a spectator entangled with
     the measured qubit, through the existing source instrument engine. *)
  let source_reset keep_cx =
    let open Prog in
    Jones_toffoli.seq
      [
        CH (Lit 2);
        CCXg (Lit 2, Lit 1);
        CH (Lit 0);
        CH (Lit 1);
        CMeasure (Lit 1, Lit 0);
        CH (Lit 1);
        CCif (Lit 0, Jones_toffoli.seq [ CX_ (Lit 2); CRz (Lit 0, Lit 0); CRz (Lit 1, Lit 0) ]);
        (if keep_cx then CCXg (Lit 0, Lit 1) else CSkip);
        CH (Lit 1);
      ]
  in
  for input = 0 to 7 do
    for outcome = 0 to 1 do
      let before = Source_branch.branch ~qubits:3 ~input ~outcome (source_reset true)
      and after = Source_branch.branch ~qubits:3 ~input ~outcome (source_reset false) in
      check "corrected-X CX removal preserves each coherent branch and final reset"
        (Array.for_all Fun.id
           (Array.mapi (fun i amplitude -> Complex.norm (Complex.sub amplitude after.(i)) < 1e-10) before))
    done
  done
