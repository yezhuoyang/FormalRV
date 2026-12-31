(* `wires-in-range`: the rewritten program touches the same wires in the same order, and a wire stays inside the
   register on every trip of its loops, also on one that its conditions exclude. *)
open Formalrv_expr
open Formalrv_syntax
open Formalrv_qppm_passes
open Gexpr
open Qppm_ast

(* the wires that each statement names, in the order in which the statements run; [every_arm]: an `if` runs both *)
let wires ~every_arm (file : qppm_file) : int list list =
  let seen = ref [] in
  let rec run env shift p =
    let value = Index_range.value env in
    let trips v lo hi b = List.iter (fun n -> run ((v, n) :: env) shift b) (List.init (max 0 (hi - lo)) (fun k -> lo + k)) in
    match p with
    | App (a, b) -> run env shift a; run env shift b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> trips v (value lo) (value hi) b
    | ForRangeDown (v, hi, b) -> trips v 0 (value hi) b
    | Ite (c, a, b) ->
        let holds = Wires_in_range.holds env c in
        if holds || every_arm then run env shift a;
        if (not holds) || every_arm then run env shift b
    | Cond (_, b) | CondNot (_, b) -> run env shift b
    | Embed (e, b) -> run env (shift + value e) b
    | Call (name, args, at) ->
        let g = Option.get (find_gadget file name) in
        let shift = shift + (match at with MapId -> 0 | MapShift e -> value e) in
        run (List.map2 (fun v e -> (v, value e)) g.gparams args) shift g.gbody
    | MeasP (axis, _) | FrameP axis | FrameC axis | PpmRot { paxis = axis; _ } ->
        seen := List.filter_map (fun f -> if f.reg = Q then Some (shift + value f.qubit) else None) axis :: !seen
    | Nop | ParityC _ | Meas _ | PrepMagic _ | Gate _ | Rot _ -> () in
  run [] 0 (Option.get file.prog_body);
  List.rev !seen

let width file = match Option.map fold file.prog_qubits with Some (Lit n) -> n | _ -> failwith "the width is a number"

let check (name, wanted, text) =
  let file = Qppm_parse.parse_file ("code surface d=3\n\n" ^ text) in
  let written, rewritten = Wires_in_range.apply file in
  let expect what ok = if not ok then failwith (name ^ ": " ^ what) in
  expect (Printf.sprintf "%d wires rewritten, not %d" rewritten wanted) (rewritten = wanted);
  expect "the wires are not the same" (wires ~every_arm:false file = wires ~every_arm:false written);
  if wanted > 0 then begin
    let outside = List.exists (List.exists (fun w -> w >= width file)) in
    expect "every wire was inside already" (outside (wires ~every_arm:true file));
    expect "a wire is outside on a trip that does not run" (not (outside (wires ~every_arm:true written)))
  end

(* name, how many wires are rewritten, the program *)
let programs =
  [ ( "a comparison", 1
    , "program[q: 4]:\n  for 0 <= i < 4:\n    if 3-i != 0:\n      frame X q[i]\n      frame X q[i+1]\n" )
  ; ( "a parity", 1, "program[q: 4]:\n  for 0 <= i < 4:\n    if i mod 2 = 0:\n      frame Z q[i+1]\n" )
  ; ( "a bit", 1, "program[q: 5]:\n  for 0 <= i < 4:\n    if (6 >> i) % 2 = 1:\n      frame X q[2·i]\n" )
  ; ( "the other arm", 1, "program[q: 4]:\n  for 0 <= i < 4:\n    if 3-i = 0:\n      frame X q[i]\n    else:\n      frame X q[i+1]\n" )
  ; ( "two variables", 1
    , "program[q: 5]:\n  for 0 <= i < 5:\n    for 0 <= j < 5:\n      if 4-(i+j) != 0:\n        frame X q[i+j+1]\n" )
  ; ( "a formal", 1
    , "gadget step(a):\n  if 3-a != 0:\n    frame X q[a+1]\n\nprogram[q: 8]:\n  for 0 <= i < 4:\n    step(i) @ shift(4)\n" )
  ; ( "a trip that no condition allows", 1, "program[q: 2]:\n  for 0 <= i < 2:\n    if 0 != 0:\n      frame X q[i+7]\n" )
  ; ( "a wire inside on every trip", 0, "program[q: 5]:\n  for 0 <= i < 4:\n    if 3-i != 0:\n      frame X q[i+1]\n" )
  ; ( "a gadget that calls itself", 0
    , "gadget down(n):\n  if n != 0:\n    frame X q[n]\n    down(n-1) @ id()\n\nprogram[q: 4]:\n  down(3) @ id()\n" ) ]

let () =
  List.iter check programs;
  (* a triangle: the wire is inside by the limits of the inner loop, which differ from trip to trip *)
  let triangle = Qppm_parse.parse_file "program[q: 5]:\n  for 0 <= i < 5:\n    for 0 <= j < 4-i:\n      frame X q[i+j+1]\n" in
  let written, rewritten = Wires_in_range.apply triangle in
  assert (rewritten = 1 && wires ~every_arm:false triangle = wires ~every_arm:false written);
  Printf.printf "wires-in-range: %d programs keep their wires\n" (List.length programs + 1)
