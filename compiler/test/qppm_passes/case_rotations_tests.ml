(* `case-rotations` (Case_rotations): a readout row's guarded rotations as one rotation per bit, an arm of a case
   over the last m outcomes, on the state vector: equal to the row truncated at m, equal to the row when m covers
   it, and within the truncation bound of the row otherwise. *)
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

let row d_end =
  t
    "arrays tSynth, synthAnc, synthBits\n\n\
     program[q: 1, c: 9]:\n\
    \  for 1 <= d < %d:\n\
    \    when c[8-d]:\n\
    \      ppmrot(-pi/2^(d+1)) Z q[0] with tSynth[d+1] magic states anc[0,synthAnc[d+1]) c[0,synthBits[d+1])\n"
    d_end

let state (f : qppm_file) records =
  let st = create 7 in
  seed_inputs st [ (Q, 0) ];
  List.iteri (fun r b -> Hashtbl.replace st.records (C, r) b) records;
  run st f ~tables:(fun _ _ -> 0) [] (Option.get f.prog_body);
  reduced st [ (Q, 0) ]

(* every value of c[0, 8) *)
let all_records = List.init 256 (fun v -> List.init 9 (fun r -> r < 8 && v land (1 lsl r) <> 0))

(* the distance between two states up to a global phase: min over phases of the norm, from their overlap *)
let distance a b =
  let dot = Array.fold_left C.add C.zero (Array.map2 (fun x y -> C.mul (C.conj x) y) a b) in
  sqrt (max 0. (2. -. (2. *. C.norm dot)))

let () =
  List.iter
    (fun (d_end, m) ->
      Case_rotations.keep := m;
      let f = Qppm_parse.parse_file (row d_end) in
      let out, n = Case_rotations.apply f in
      check (t "D=%d m=%d: rewritten" d_end m) (n = 1);
      let truncated = Qppm_parse.parse_file (row (min d_end (m + 1))) in
      List.iter
        (fun records ->
          let a = state f records and b = state out records and c = state truncated records in
          check (t "D=%d m=%d: the arm is the truncated row" d_end m) (close b c);
          if m + 1 >= d_end then check (t "D=%d m=%d: m covers the row, equal" d_end m) (close a b);
          check
            (t "D=%d m=%d: within the bound" d_end m)
            (distance a b <= Case_rotations.bound ~m d_end +. 1e-6))
        all_records;
      (* the truncation is real when a dropped record is set *)
      if m + 1 < d_end then begin
        let deep = List.init 9 (fun r -> r = 8 - (m + 1)) in
        check
          (t "D=%d m=%d: a dropped rotation is dropped" d_end m)
          (not (close (state f deep) (state out deep)))
      end)
    [ (4, 3); (6, 3); (6, 5); (7, 2); (5, 8) ];
  (* the bound: pi/2^(m+1) at most *)
  check "bound below pi/2^(m+1)" (Case_rotations.bound ~m:3 40 < Float.pi /. 16.);
  check "nothing dropped, no bound" (Case_rotations.bound ~m:8 6 = 0.);
  (* another shape is left as it is *)
  Case_rotations.keep := 3;
  let other =
    Qppm_parse.parse_file
      "arrays tSynth, synthAnc, synthBits\n\n\
       program[q: 1, c: 9]:\n\
      \  for 1 <= d < 4:\n\
      \    when c[8-d]:\n\
      \      ppmrot(-pi/2^(d+2)) Z q[0] with tSynth[d+1] magic states anc[0,synthAnc[d+1]) c[0,synthBits[d+1])\n"
  in
  check "an angle that is not the row's: left" (snd (Case_rotations.apply other) = 0);
  Case_rotations.keep := 8;
  Printf.printf "case rotations: %d checks\n" !checked
