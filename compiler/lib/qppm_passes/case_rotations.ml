(* `case-rotations` (.qppm -> .qppm, optional): a semiclassical readout's guarded rotations become one rotation per
   bit, chosen by a case over the last m earlier outcomes (Beverland2022 F09; Zhou2025 F08 has the same row).

     for 1 <= d < D: when c[E - d]: ppmrot(-pi/2^(d+1)) Z q[x] with tSynth[d+1] ...
       becomes
     a case over the values of c[E - 1], ..., c[E - m] (records with d >= D read as 0): the arm for a value v is the
     rotation by -sum over the set records d of pi/2^(d+1), the angle the outcomes set at run time

   The rotations with d > m are dropped: the approximate inverse Fourier transform.  A dropped row costs at most
   sum over m < d < D of pi/2^(d+1) < pi/2^(m+1) in operator norm per bit (|exp(i phi) - 1| <= |phi|), which joins
   the synthesis budget beside the words' own errors; `bound` reports it.  The case is a decision tree of
   `when`/`when !` on the m records, so exactly one arm runs.

   What the static schedule prices: an arm is written as the certified words of its set records, the only
   certified words there are (`Clifford_t_words`, the angles pi/2^e).  One word per arm needs words for the angles
   pi·o/2^e, o odd, with their certificates; and pricing the case at its longest arm needs the listing to read
   complementary guards as a case.  Until both, the rewrite keeps the row's meaning up to the truncation and its
   cost: the dropped rotations are what it saves.  `keep` is m (8).  Reusable for any readout row of this shape;
   `Gradient_readout.site` is the match.  Test: compiler/test/qppm_passes/case_rotations_tests.ml, on the state vector. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.case_rotations.cell)
let keep = ref 8

(* the certified word of ppmrot(-pi/2^(d+1)) Z q[x], as the source writes it *)
let word x d =
  let k = Lit (d + 1) in
  PpmRot
    {
      pneg = true;
      paxis = [ { reg = Q; kind = Z; qubit = x; sel = None } ];
      pexp = k;
      pmagic = Arr ("tSynth", k);
      anc_lo = Lit 0;
      anc_hi = Arr ("synthAnc", k);
      c_lo = Lit 0;
      c_hi = Arr ("synthBits", k);
    }

(* the case over c[E - j], j = 1..m: level j exists when j < D; the arm of a value is its set records' words *)
let case_tree ~m x hi e =
  let rec node j set =
    if j > m then seq_all (List.rev_map (word x) set)
    else
      let s = { creg = C; cidx = Sub (e, Lit j) } in
      Ite
        ( PNonzero (Sub (hi, Lit j)),
          App (Cond (s, node (j + 1) (j :: set)), CondNot (s, node (j + 1) set)),
          seq_all (List.rev_map (word x) set) )
  in
  node 1 []

(* the operator-norm error a dropped row of depth bound D can add, at most: sum over m < d < D of pi/2^(d+1) *)
let bound ~m (d_hi : int) : float =
  let total = ref 0. in
  for d = m + 1 to d_hi - 1 do
    total := !total +. (Float.pi /. (2. ** float_of_int (d + 1)))
  done;
  !total

let apply (f : qppm_file) : qppm_file * int =
  let m = !keep in
  let count = ref 0 in
  let rec go p =
    match Gradient_readout.site p with
    | Some (x, hi, e) ->
        incr count;
        case_tree ~m x hi e
    | None -> (
        match p with
        | App (a, b) -> App (go a, go b)
        | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
        | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, go b)
        | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, go b)
        | Ite (c, a, b) -> Ite (c, go a, go b)
        | Cond (s, b) -> Cond (s, go b)
        | CondNot (s, b) -> CondNot (s, go b)
        | Embed (e, b) -> Embed (e, go b)
        | x -> x)
  in
  let gadgets = List.map (fun (x : gadget) -> { x with gbody = go x.gbody }) f.gadgets in
  let body = Option.map go f.prog_body in
  if !count = 0 then (f, 0) else ({ f with gadgets; prog_body = body }, !count)
