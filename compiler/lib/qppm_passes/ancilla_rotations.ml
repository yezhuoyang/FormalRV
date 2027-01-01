(* `ancilla-rotations` (.qppm -> .qppm, optional): a synthesised Z rotation is delegated to an ancilla and teleported
   onto its wire (Beverland2022 F12, rotations synthesised on ancillas, in parallel).

     ppmrot(±pi/2^k) Z q[x] with tSynth[k] magic states anc[0,synthAnc[k]) c[0,synthBits[k])
       becomes
     rvAncRotN|P(x, k, a + k, a + L + 1)

   The rotation exp(∓i(pi/2^k)Z) is synthesised on a fresh ancilla w made |+>, by the source's own word, and w is
   coupled to x by one Z⊗Z measurement r and an X readout s of w.  The word never touches x.  On r = 0 the rotation
   is on x; on r = 1 its inverse is, and the correction is the same rotation at twice the angle, pi/2^(k-1): the
   same step again, one level shallower, on a wire of its own.  At pi/2 the correction is a Pauli Z, a frame.  s is
   a frame Z on x either way.  So a rotation of depth k takes at most k - 1 couplings and words; each further level
   runs with probability 1/2, and a static schedule that takes every guard prices them all.  Each ancilla is
   measured in Z and reset after its coupling, so every added wire ends at |0>.  The levels are a loop, not a
   recursion: a retained recursion must cost the same at every rank, and a word's cost depends on its depth.  A
   level runs on the record of the one before it; a level that does not run sets its record to 0 by a Z readout of
   its wire at |0>, so a record left by an earlier rotation is never read.

   Each rotation of depth k gets its first ancilla q[a + k], its own wire and records, so the words of a row of
   rotations of different depths, guarded by different records, are independent of each other and of x until their
   coupling; the deeper levels share q[a + L + 1 + j].  The synthesised words keep the source's scratch ancillas and
   records (anc[0, ...), c[0, ...)), which still order them; giving each word its own scratch is what running them
   all at once would also need.  The pass adds 2L + 2 wires above the program's register, L = `levels` (32, the
   depth of `Rotation_synthesis`), and uses records m[4(L + 1)k, 4(L + 1)(k + 1)) for a rotation of depth k.  Test: compiler/test/qppm_passes/ancilla_rotations_tests.ml, on the
   state vector. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.ancilla_rotations.cell)
let levels = ref 32
let top_name neg = if neg then "rvAncRotTopN" else "rvAncRotTopP"
let same = Phase_grid.same_expr

(* `ppmrot(±pi/2^k) Z q[x] with tSynth[k] magic states anc[0,synthAnc[k]) c[0,synthBits[k])`, as (neg, x, k) *)
let site = function
  | PpmRot
      {
        pneg;
        paxis = [ { reg = Q; kind = Z; qubit; sel = None } ];
        pexp;
        pmagic = Arr ("tSynth", k1);
        anc_lo = Lit 0;
        anc_hi = Arr ("synthAnc", k2);
        c_lo = Lit 0;
        c_hi = Arr ("synthBits", k3);
      }
    when same pexp k1 && same pexp k2 && same pexp k3 ->
      Some (pneg, qubit, pexp)
  | _ -> None

(* one level: make |+> on w, its word at depth k, couple to x (outcome m[rb+1]), read w in X, reset w *)
let level ~neg ~indent ~k ~w ~rb =
  let t = Printf.sprintf in
  let i = String.make indent ' ' in
  let sign = if neg then "-" else "" in
  String.concat ""
    [
      t "%smeasure X q[%s] -> m[%s]\n%swhen m[%s]:\n%s  frame Z q[%s]\n" i w rb i rb i w;
      t "%sppmrot(%spi/2^(%s)) Z q[%s] with tSynth[%s] magic states anc[0,synthAnc[%s]) c[0,synthBits[%s])\n"
        i sign k w k k k;
      t
        "%smeasure Z q[x] Z q[%s] -> m[%s+1]\n\
         %smeasure X q[%s] -> m[%s+2]\n\
         %swhen m[%s+2]:\n\
         %s  frame Z q[x]\n"
        i w rb i w rb i rb i;
      t "%smeasure Z q[%s] -> m[%s+3]\n%swhen m[%s+3]:\n%s  frame X q[%s]\n" i w rb i rb i w;
    ]

(* A rotation of depth k keeps its records at m[B + 4j, B + 4j + 4), B = 4(L + 1)k, for its level j: the first on
   w, then for 1 <= j < k - 1 the level at depth k - j on e + j, run when the level before it gave the inverse
   (m[B + 4j - 3]).  A level that does not run sets its outcome to 0 by reading its wire, at |0>, in Z, so a record
   left by an earlier rotation is never read.  At the end a Pauli Z when the last level gave the inverse.  A
   rotation by pi/2 is a frame, by pi nothing. *)
let template neg =
  let t = Printf.sprintf in
  let b = t "%d·k" (4 * (!levels + 1)) in
  String.concat ""
    [
      t "gadget %s(x, k, w, e):\n  if k-1 != 0:\n" (top_name neg);
      level ~neg ~indent:4 ~k:"k" ~w:"w" ~rb:b;
      "    for 1 <= j < k-1:\n";
      t "      when m[%s+4·j-3]:\n" b;
      level ~neg ~indent:8 ~k:"k-j" ~w:"e+j" ~rb:(t "%s+4·j" b);
      t "      when !m[%s+4·j-3]:\n        measure Z q[e+j] -> m[%s+4·j+1]\n" b b;
      t "    when m[%s+4·k-7]:\n      frame Z q[x]\n" b;
      "  else:\n    if k != 0:\n      frame Z q[x]\n\n";
    ]

let templates () = "arrays tSynth, synthAnc, synthBits\n\n" ^ template true ^ template false

let apply (f : qppm_file) : qppm_file * int =
  match (f.prog_qubits, f.prog_body) with
  | Some width, Some body ->
      let count = ref 0 in
      let rec go p =
        match site p with
        | Some (neg, x, k) ->
            incr count;
            Call (top_name neg, [ x; k; Add (width, k); Add (width, Lit (!levels + 1)) ], MapId)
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
      let body = go body in
      if !count = 0 then (f, 0)
      else
        let added = (Qppm_parse.parse_file (templates ())).gadgets in
        ( {
            f with
            gadgets = added @ gadgets;
            prog_qubits = Some (Add (width, Lit ((2 * !levels) + 2)));
            prog_body = Some body;
          },
          !count )
  | _ -> (f, 0)
