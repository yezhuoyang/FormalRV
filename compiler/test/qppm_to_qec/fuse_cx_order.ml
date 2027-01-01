(* `fuse-cx` on a CX whose three quarter rotations stand in the order R(Z_c) R(Z_c X_t) R(X_t)
   (Lower_fuse.match_fused, Fused_two_qubit.match_fused; docs/design/QPPM_TO_QEC_PASSES.md §8.7).

   ppmc writes a CX as R(Z_c X_t) R(Z_c) R(X_t).  After a Toffoli the first of two CNOTs from one
   control has its Z_c rotation first.  The rotations commute, so both orders are the CX:
   - with `fuse-cx-pair` R1 and the chain fuse the second order as they fuse the first, and print
     the same file;
   - the fused file of the second order is the fused file of the first;
   - without `fuse-cx-pair` neither fuses the second order: its three `|Y+>` rotations stay. *)
open Formalrv_compile

let check what b =
  if not b then (
    Printf.printf "FAIL fuse cx order: %s\n" what;
    exit 1)

let has s sub = Prog.contains_sub sub s

(* a quarter rotation about [axis] (the factors as text) through port [a], records [m] and [m + 1] *)
let quarter ?(frame = true) (axis : string) (a : int) (m : int) : string list =
  [
    Printf.sprintf "  prepare |Y+> -> anc[%d]" a;
    Printf.sprintf "  measure %s Z anc[%d] -> m[%d]" axis a m;
    Printf.sprintf "  measure X anc[%d] -> m[%d]" a (m + 1);
    Printf.sprintf "  when m[%d]:" m;
    "    frame " ^ axis;
    Printf.sprintf "  when m[%d]:" (m + 1);
    "    frame " ^ axis;
  ]
  @ if frame then [ "  frame " ^ axis ] else []

let source ~(z_first : bool) : string =
  let zx = quarter ~frame:false "Z q[0] X q[1]" in
  let z = quarter "Z q[0]" and x = quarter "X q[1]" in
  let body = if z_first then z 0 0 @ zx 1 2 @ x 2 4 else zx 0 0 @ z 1 2 @ x 2 4 in
  String.concat "\n" ([ "code surface d=3"; "program[q: 2, c: 1]:" ] @ body @ [ "" ])

let lowered ~(pair : bool) (backend : Qec_lowering.lowering) (text : string) : string =
  let options = [ Optional_passes.fuse_cx; Optional_passes.fuse_cx_pair ] in
  let saved = List.map (fun (o : Optional_passes.t) -> (o, !(o.cell))) options in
  Fun.protect
    ~finally:(fun () -> List.iter (fun ((o : Optional_passes.t), v) -> o.cell := v) saved)
    (fun () ->
      Optional_passes.fuse_cx.cell := true;
      Optional_passes.fuse_cx_pair.cell := pair;
      let surface = Code.resolve ~declared:[] "surface" 3 in
      let r = Qec_lowering.compile_with backend surface (Qppm_parse.parse_file text) in
      check "the source lowers" (r.Rules1.refusals = [] && r.unresolved = []);
      Qec_print.render r.file)

let () =
  let r1 = Qec_lowering.R1 "fuse cx order" in
  let plain = source ~z_first:false and first = source ~z_first:true in
  let fused_plain = lowered ~pair:true Qec_lowering.Chain plain in
  check "the order ppmc writes is fused" (not (has fused_plain "|Y+>"));
  check "the chain prints R1's file on the order ppmc writes" (fused_plain = lowered ~pair:true r1 plain);
  let chain = lowered ~pair:true Qec_lowering.Chain first in
  check "with fuse-cx-pair the chain fuses a CX with its Z quarter first" (not (has chain "|Y+>"));
  check "and prints R1's file" (chain = lowered ~pair:true r1 first);
  check "which is the fused file of the order ppmc writes" (chain = fused_plain);
  let kept = lowered ~pair:false Qec_lowering.Chain first in
  check "without fuse-cx-pair the three rotations stay"
    (has kept "|Y+>" && kept = lowered ~pair:false r1 first);
  print_endline
    "fuse cx order: a CX with its Z quarter first is fused under fuse-cx-pair, by the chain as by R1"
