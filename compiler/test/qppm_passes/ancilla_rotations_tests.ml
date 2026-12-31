(* `ancilla-rotations` (Ancilla_rotations): a synthesised rotation run on an ancilla and teleported onto its wire,
   with the correction cascade, against the rotation on the wire itself, on the state vector.  Random outcomes take
   every branch of the cascade over the seeds. *)
open Formalrv_compile
open Qppm_ast
open Qppm_statevector
module C = Complex

let checked = ref 0

let check name ok =
  if not ok then (
    Printf.printf "FAIL %s\n" name;
    exit 1)
  else incr checked

let t = Printf.sprintf

let same_ray a b =
  let dot = Array.fold_left C.add C.zero (Array.map2 (fun x y -> C.mul (C.conj x) y) a b) in
  abs_float (C.norm dot -. 1.) < 1e-7

let header = "arrays tSynth, synthAnc, synthBits\n\n"

let rot sign k x =
  t "ppmrot(%spi/2^(%s)) Z q[%s] with tSynth[%s] magic states anc[0,synthAnc[%s]) c[0,synthBits[%s])" sign k x
    k k k

(* runs [f]'s body from seeded inputs on q[0, n) and records c[0, 9); the state on q[0, n) *)
let state ?(n = 1) (f : qppm_file) seed rseed =
  let st = create seed in
  let inputs = List.init n (fun i -> (Q, i)) in
  seed_inputs st inputs;
  for r = 0 to 8 do
    Hashtbl.replace st.records (C, r) (Hashtbl.hash (rseed, r) land 1 = 1)
  done;
  run st f ~tables:(fun _ _ -> 0) [] (Option.get f.prog_body);
  (reduced st inputs, st)

let agree ?(n = 1) name src =
  let f = Qppm_parse.parse_file src in
  let out, count = Ancilla_rotations.apply f in
  check (name ^ ": rewritten") (count > 0);
  let couplings = ref 0 in
  for seed = 1 to 24 do
    let a, _ = state ~n f seed seed and b, st = state ~n out (seed + 1000) seed in
    couplings := !couplings + st.merges;
    check (t "%s: the teleported rotation is the rotation (seed %d)" name seed) (same_ray a b)
  done;
  (out, count, !couplings)

let () =
  Ancilla_rotations.levels := 6;
  (* one rotation of each depth, both signs, unguarded *)
  List.iter
    (fun sign ->
      List.iter
        (fun k ->
          let src = t "%sprogram[q: 1, c: 9]:\n  %s\n" header (rot sign (string_of_int k) "0") in
          let out, _, merges = agree (t "depth %d%s" k sign) src in
          check (t "depth %d: wire count" k) (out.prog_qubits <> None);
          if k >= 3 then check (t "depth %d: the cascade ran more than once over the seeds" k) (merges > 24))
        [ 1; 2; 3; 4; 5 ])
    [ "-"; "" ];
  (* a rotation by pi is a global phase *)
  ignore (agree "depth 0" (t "%sprogram[q: 1, c: 9]:\n  %s\n" header (rot "-" "0" "0")));
  (* a semiclassical readout row: rotations guarded by earlier outcomes, depths d + 1 *)
  let row =
    t "%sprogram[q: 1, c: 9]:\n  for 1 <= d < 5:\n    when c[8-d]:\n      %s\n" header (rot "-" "d+1" "0")
  in
  let out, count, _ = agree "readout row" row in
  check "the row's rotation site is rewritten once" (count = 1);
  (* two data wires, rotations interleaved with frames *)
  let two =
    t "%sprogram[q: 2, c: 9]:\n  %s\n  frame X q[1]\n  %s\n  when c[3]:\n    frame Z q[0]\n  %s\n" header
      (rot "-" "3" "0") (rot "" "4" "1") (rot "-" "5" "0")
  in
  ignore (agree ~n:2 "two wires" two);
  (* no word is left on the data wire: every rotation of the rewritten program is on an added wire *)
  let rec rots = function
    | PpmRot { paxis; _ } -> List.map (fun (f : pfactor) -> f.qubit) paxis
    | App (a, b) | Ite (_, a, b) -> rots a @ rots b
    | ForRange (_, _, _, b)
    | ForRangeH (_, _, _, b)
    | ForRangeDown (_, _, b)
    | Cond (_, b)
    | CondNot (_, b)
    | Embed (_, b) ->
        rots b
    | _ -> []
  in
  check "the body has no rotation left" (rots (Option.get out.prog_body) = []);
  check "the words name the gadget's ancilla wire"
    (List.for_all
       (fun (g : gadget) -> List.for_all (fun q -> not (Phase_grid.same_expr q (Gexpr.Lit 0))) (rots g.gbody))
       out.gadgets);
  (* other shapes are left as they are: a two-factor axis, scratch that is not the source's *)
  let other =
    t
      "%sprogram[q: 2, c: 9]:\n\
      \  ppmrot(-pi/2^3) Z q[0] Z q[1] with tSynth[3] magic states anc[0,synthAnc[3]) c[0,synthBits[3])\n"
      header
  in
  check "a two-factor axis: left" (snd (Ancilla_rotations.apply (Qppm_parse.parse_file other)) = 0);
  let scratch =
    t
      "%sprogram[q: 1, c: 9]:\n\
      \  ppmrot(-pi/2^3) Z q[0] with tSynth[3] magic states anc[2,synthAnc[3]) c[0,synthBits[3])\n"
      header
  in
  check "other scratch: left" (snd (Ancilla_rotations.apply (Qppm_parse.parse_file scratch)) = 0);
  (* a wrong cascade disagrees: the corrections at the first level's angle, not twice it *)
  let f = Qppm_parse.parse_file (t "%sprogram[q: 1, c: 9]:\n  %s\n" header (rot "-" "4" "0")) in
  let wrong =
    Str.global_replace (Str.regexp_string "pi/2^(k-j)") "pi/2^(k)" (Ancilla_rotations.templates ())
  in
  let broken = { (fst (Ancilla_rotations.apply f)) with gadgets = (Qppm_parse.parse_file wrong).gadgets } in
  let differs = ref false in
  for seed = 1 to 24 do
    let a, _ = state f seed seed and b, _ = state broken (seed + 1000) seed in
    if not (same_ray a b) then differs := true
  done;
  check "a correction at the wrong angle disagrees" !differs;
  Printf.printf "ancilla rotations: %d checks\n" !checked
