(* The passes on loops and wires, `loops-from-zero`, `wires-in-range` and `written-out`: the rewritten program has the
   same statements in the same order, and the form that the pass is for. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

let wires ~every_arm file = List.map Statements.wires (Statements.run ~every_arm file)

let width file =
  match Option.map fold file.prog_qubits with Some (Lit n) -> n | _ -> failwith "the width is a number"

let check (name, wanted, text) =
  let file = Qppm_parse.parse_file ("code surface d=3\n\n" ^ text) in
  let written, rewritten = Wires_in_range.apply file in
  let expect what ok = if not ok then failwith (name ^ ": " ^ what) in
  expect (Printf.sprintf "%d indices rewritten, not %d" rewritten wanted) (rewritten = wanted);
  expect "the statements are not the same" (Statements.run file = Statements.run written);
  if wanted > 0 then begin
    let outside = List.exists (List.exists (fun w -> w >= width file)) in
    expect "every wire was inside already" (outside (wires ~every_arm:true file));
    expect "a wire is outside on a trip that does not run" (not (outside (wires ~every_arm:true written)))
  end

(* name, how many wires are rewritten, the program *)
let programs =
  [
    ( "a comparison",
      1,
      "program[q: 4]:\n  for 0 <= i < 4:\n    if 3-i != 0:\n      frame X q[i]\n      frame X q[i+1]\n" );
    ("a parity", 1, "program[q: 4]:\n  for 0 <= i < 4:\n    if i mod 2 = 0:\n      frame Z q[i+1]\n");
    ("a bit", 1, "program[q: 5]:\n  for 0 <= i < 4:\n    if (6 >> i) % 2 = 1:\n      frame X q[2·i]\n");
    ( "the other arm",
      1,
      "program[q: 4]:\n\
      \  for 0 <= i < 4:\n\
      \    if 3-i = 0:\n\
      \      frame X q[i]\n\
      \    else:\n\
      \      frame X q[i+1]\n" );
    ( "two variables",
      1,
      "program[q: 5]:\n\
      \  for 0 <= i < 5:\n\
      \    for 0 <= j < 5:\n\
      \      if 4-(i+j) != 0:\n\
      \        frame X q[i+j+1]\n" );
    ( "a formal",
      1,
      "gadget step(a):\n\
      \  if 3-a != 0:\n\
      \    frame X q[a+1]\n\n\
       program[q: 8]:\n\
      \  for 0 <= i < 4:\n\
      \    step(i) @ shift(4)\n" );
    ( "a trip that no condition allows",
      1,
      "program[q: 2]:\n  for 0 <= i < 2:\n    if 0 != 0:\n      frame X q[i+7]\n" );
    ( "a wire inside on every trip",
      0,
      "program[q: 5]:\n  for 0 <= i < 4:\n    if 3-i != 0:\n      frame X q[i+1]\n" );
    ( "a gadget that calls itself",
      0,
      "gadget down(n):\n\
      \  if n != 0:\n\
      \    frame X q[n]\n\
      \    down(n-1) @ id()\n\n\
       program[q: 4]:\n\
      \  down(3) @ id()\n" );
  ]

(* the same for indices that no trip puts below zero, though the least and the greatest value of the variables do *)
let differences =
  [
    ("one step", 1, "program[q: 5]:\n  for 0 <= i < 5:\n    for 0 <= j < i:\n      frame X q[i-1-j]\n");
    ("two steps", 1, "program[q: 9]:\n  for 0 <= i < 3:\n    for 0 <= j < i:\n      frame X q[4·i-4·j-3]\n");
    ( "an argument and a placement",
      2,
      "gadget at(a):\n\
      \  frame X q[a]\n\n\
       program[q: 5]:\n\
      \  for 0 <= i < 3:\n\
      \    for 0 <= j < i:\n\
      \      at(i-1-j) @ shift(i-j)\n" );
    ("a record", 1, "program[q: 1]:\n  for 0 <= i < 3:\n    for 0 <= j < i:\n      measure Z q[0] -> m[i-j]\n");
    ("zero below the limit", 0, "program[q: 5]:\n  for 0 <= i < 5:\n    frame X q[i-2]\n");
  ]

let check_difference (name, wanted, text) =
  let file = Qppm_parse.parse_file ("code surface d=3\n\n" ^ text) in
  let written, rewritten = Wires_in_range.apply file in
  if rewritten <> wanted then
    failwith (Printf.sprintf "%s: %d indices rewritten, not %d" name rewritten wanted);
  if Statements.run file <> Statements.run written then failwith (name ^ ": the statements are not the same");
  if snd (Wires_in_range.apply written) <> 0 then failwith (name ^ ": an index can still be below zero")

(* a loop that starts at another index or counts down: the same statements, and every loop counts up from zero *)
let loops =
  [
    "program[q: 5]:\n  for 0 <= i < 5:\n    for i <= j < 5:\n      frame X q[j]\n";
    "program[q: 5]:\n  for 5 > i >= 0:\n    for i > j >= 0:\n      frame X q[j] Z q[i]\n";
    "program[q: 5]:\n\
    \  for 0 <= i < 5:\n\
    \    for i <= i < 4 headfirst:\n\
    \      frame X q[(if i < 2 then 1 else i)]\n";
    "gadget row(i):\n\
    \  for i <= j < 4:\n\
    \    frame X q[j]\n\n\
     program[q: 5]:\n\
    \  for 4 > i >= 0:\n\
    \    row(i) @ shift(1)\n";
  ]

let rec starts_at_zero = function
  | ForRangeDown _ -> false
  | ForRange (_, lo, _, b) | ForRangeH (_, lo, _, b) -> lo = Lit 0 && starts_at_zero b
  | App (a, b) | Ite (_, a, b) -> starts_at_zero a && starts_at_zero b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> starts_at_zero b
  | _ -> true

let check_loops text =
  let file = Qppm_parse.parse_file ("code surface d=3\n\n" ^ text) in
  let written, _ = Loops_from_zero.apply file and trips = Option.get (Written_out.apply file) in
  let bodies (f : qppm_file) = Option.get f.prog_body :: List.map (fun g -> g.gbody) f.gadgets in
  let expect what ok = if not ok then failwith (what ^ ":\n" ^ text) in
  expect "loops-from-zero: other statements" (Statements.run file = Statements.run written);
  expect "loops-from-zero: a loop starts elsewhere" (List.for_all starts_at_zero (bodies written));
  expect "written-out: other statements" (Statements.run file = Statements.run trips);
  let c = census_file trips in
  expect "written-out: a loop is left" (c.c_for + c.c_forh + c.c_fordown + c.c_ite = 0)

(* what `written-out` leaves as it is: too long, or a size that is not known *)
let kept =
  [
    "program[q: 5]:\n  for 0 <= i < 5000:\n    frame X q[0]\n";
    "params n\n\nprogram[q: n]:\n  for 0 <= i < n:\n    frame X q[i]\n";
  ]

let () =
  List.iter check_difference differences;
  List.iter check_loops loops;
  List.iter
    (fun text -> assert (Written_out.apply (Qppm_parse.parse_file ("code surface d=3\n" ^ text)) = None))
    kept;
  List.iter check programs;
  (* a triangle: the wire is inside by the limits of the inner loop, which differ from trip to trip *)
  let triangle =
    Qppm_parse.parse_file "program[q: 5]:\n  for 0 <= i < 5:\n    for 0 <= j < 4-i:\n      frame X q[i+j+1]\n"
  in
  let written, rewritten = Wires_in_range.apply triangle in
  assert (rewritten = 1 && Statements.run triangle = Statements.run written);
  Printf.printf "%d programs keep their statements\n"
    (List.length programs + List.length differences + List.length loops + 1)
