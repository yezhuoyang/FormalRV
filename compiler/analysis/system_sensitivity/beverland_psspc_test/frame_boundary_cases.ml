(* Where a frame stops: calls, selected factors and adaptive operations. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  let opposite = quarter [ factor Z 0 ] in
  let guard = Cond ({ creg = C; cidx = Lit 0 }, opposite.original) in
  let transformed, _ = Pbc_frame.apply_generated guard in
  check "adaptive Clifford is not silently eliminated" (Pbc_frame.data_quarters transformed = 1);
  let call = Call ("callee", [], MapId) in
  let _, r = Pbc_frame.apply_generated (seq_all [ h; call ]) in
  check "calls preserve and report the frame boundary"
    (List.mem_assoc "call boundary" r.boundaries && r.materialized = 3);
  let selected = { (factor X 0) with sel = Some { creg = C; cidx = Lit 0 } } in
  let _, r = Pbc_frame.apply_generated (seq_all [ h; FrameP [ selected ] ]) in
  check "selected factors do not become an uncharged runtime frame" (r.materialized = 3);
  let report = Beverland_psspc.transform { empty_file with prog_body = Some guard } in
  check "strict PSSPC gate refuses an adaptive remainder"
    (match Beverland_psspc.require_eliminated report with Error _ -> true | Ok () -> false)
