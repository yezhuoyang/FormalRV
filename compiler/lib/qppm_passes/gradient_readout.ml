(* `gradient-readout` (.qppm -> .qppm, optional): a semiclassical readout's guarded rotations become one addition onto
   a phase gradient, its angle set by the earlier outcomes at run time (B22 F09, Z25 F08; the kickback Gidney2025
   writes by hand, G25 F13).

     for 1 <= d < D: when c[E - d]: ppmrot(-pi/2^(d+1)) Z q[x] with tSynth[d+1] ...
       becomes
     for 1 <= d < G: if d < D: when c[E - d]: CX(q[x], load[G - 1 - d]) ; relocAdder(G, grad, load) ; the same CNOTs

   (the row is written from 0, for d = e + 1, the form of a family the listing's record check tiles).

   The gradient |P> = sum k exp(2 pi i k / 2^G) |k> on wires grad[0, G) is made once, at the program's start, by G
   rotations.  Adding a value a to it gives |P> a phase exp(-2 pi i a / 2^G), so the load's bit G - 1 - d, set when
   x = 1, gives x = 1 the relative phase exp(-i pi / 2^d) that the rotation gives; and it gives only that, since |P>
   comes back unchanged.  The rotation of a global phase apart, then, for each outcome, as a record guard is a
   classical choice.  Rotations past depth G are dropped, as `Rotation_synthesis` drops those past its depth 32, the
   source's `truncEps`.  With `record-fanout` each row of CNOTs is one product.

   The pass adds G + G + 1 data wires above the program's register (the gradient, the load, the carry; the adder's
   own form) and needs the program's own `relocAdder`; without one the file is left as it is.  Test:
   compiler/test/qec_to_sys/record_fanout.ml, on the state vector. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.gradient_readout.cell)

(* The gradient's bits.  Rotation_synthesis.max_depth, so the same depths are kept. *)
let bits = ref 32
let prep_name = "rvGradientPrep"
let step_name = "rvGradientStep"
let load_name = "rvGradientLoad"
let same = Phase_grid.same_expr

(* The site: `for 1 <= d < D: when c[E - d]: ppmrot(-pi/2^(d+1)) Z q[x] ...`, as (x, D, E). *)
let site = function
  | ForRange
      ( d,
        Lit 1,
        hi,
        Cond
          ( { creg = C; cidx },
            PpmRot
              {
                pneg = true;
                paxis = [ { reg = Q; kind = Z; qubit; sel = None } ];
                pexp;
                pmagic = Arr ("tSynth", _);
                _;
              } ) ) ->
      let e = Stream_accesses.subst_g [ (d, Lit 0) ] cidx in
      if
        same pexp (Add (Var d, Lit 1))
        && same cidx (Sub (e, Var d))
        && (not (Grid_layers.mentions d qubit))
        && (not (Grid_layers.mentions d hi))
        && not (Grid_layers.mentions d e)
      then Some (qubit, hi, e)
      else None
  | _ -> None

let cnot x t i =
  let at k = Printf.sprintf "3·%s+%d" i k and rec_ k = Printf.sprintf "6·%s+%d" i k in
  let quarter k r factors =
    Printf.sprintf
      "        prepare |Y+> -> anc[%s]\n\
      \        measure %s Z anc[%s] -> m[%s]\n\
      \        measure X anc[%s] -> m[%s]\n\
      \        when m[%s]:\n\
      \          frame %s\n\
      \        when m[%s]:\n\
      \          frame %s\n"
      (at k) factors (at k) (rec_ r) (at k)
      (rec_ (r + 1))
      (rec_ r) factors
      (rec_ (r + 1))
      factors
  in
  let z = Printf.sprintf "Z q[%s]" x and tx = Printf.sprintf "X q[%s]" t in
  quarter 0 0 (z ^ " " ^ tx)
  ^ quarter 1 2 z ^ "        frame " ^ z ^ "\n" ^ quarter 2 4 tx ^ "        frame " ^ tx ^ "\n"

let templates g =
  let t = Printf.sprintf in
  String.concat ""
    [
      "arrays tSynth, synthAnc, synthBits\n\n";
      t
        "gadget %s(gb):\n\
        \  for 0 <= i < %d:\n\
        \    measure X q[gb+i] -> m[i]\n\
        \    when m[i]:\n\
        \      frame Z q[gb+i]\n"
        prep_name g;
      t
        "  for 0 <= i < %d:\n\
        \    ppmrot(pi/2^(%d-i)) Z q[gb+i] with tSynth[%d-i] magic states anc[0,synthAnc[%d-i]) \
         c[0,synthBits[%d-i])\n"
        (g - 1) g g g g;
      t "  frame Z q[gb+%d]\n\n" (g - 1);
      t
        "gadget %s(x, D, E, gb):\n\
        \  for 0 <= e < %d:\n\
        \    if (if e+1 < D then 1 else 0) != 0:\n\
        \      when c[E-(e+1)]:\n"
        load_name (g - 1);
      cnot "x" (t "gb+%d-e" ((2 * g) - 2)) "e";
      t
        "\n\
         gadget %s(x, D, E, gb):\n\
        \  %s(x, D, E, gb) @ id()\n\
        \  relocAdder(%d, gb, gb+%d) @ id()\n\
        \  %s(x, D, E, gb) @ id()\n"
        step_name load_name g g load_name;
    ]

let apply (f : qppm_file) : qppm_file * int =
  let g = !bits in
  let has name = List.exists (fun (x : gadget) -> String.equal x.gname name) f.gadgets in
  match (f.prog_qubits, f.prog_body) with
  | Some width, Some body when has "relocAdder" ->
      let count = ref 0 in
      let rec go p =
        match site p with
        | Some (x, hi, e) ->
            incr count;
            Call (step_name, [ x; hi; e; width ], MapId)
        | None -> (
            match p with
            | App (a, b) -> App (go a, go b)
            | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
            | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, go b)
            | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, go b)
            | Ite (c, a, b) -> Ite (c, go a, go b)
            | Cond (s, b) -> Cond (s, go b)
            | CondNot (s, b) -> CondNot (s, go b)
            | x -> x)
      in
      let gadgets = List.map (fun (x : gadget) -> { x with gbody = go x.gbody }) f.gadgets in
      let body = go body in
      if !count = 0 then (f, 0)
      else
        let added = (Qppm_parse.parse_file (templates g)).gadgets in
        ( {
            f with
            gadgets = added @ gadgets;
            prog_qubits = Some (Add (width, Lit ((2 * g) + 1)));
            prog_body = Some (App (Call (prep_name, [ width ], MapId), body));
          },
          !count )
  | _ -> (f, 0)
