(* L3 — desugaring, QPPM → QPPM core.  docs/design/QPPM_TO_QEC_PASSES.md §3.1.

     meas q c               ⟶  measP [Z q[q]] → c[c]                  [D-Meas]
     forH x∈[a,b) s         ⟶  for x∈[a,b) s                         [D-ForH]
     call g(ē) @ shift(e)   ⟶  embed e (call g(ē) @ id)              [D-Place]

   Every other constructor is a congruence.  Each rule preserves `Instrument.eval` exactly
   (Lean: `FormalRV/Compile/Passes/Desugar.lean`).  A literal `if` is not folded here: R1
   folds it during lowering, and the unselected arm still contributes source write effects
   to an enclosing loop's entry, so erasing it early would change what loop entry forgets. *)

open Qppm_ast

let rec desugar (p : ast) : ast =
  match p with
  | Meas (q, c) ->
      (* D-Meas *)
      MeasP ([ { reg = Q; kind = Z; qubit = q; sel = None } ], { creg = C; cidx = c })
  | ForRangeH (v, lo, hi, b) -> ForRange (v, lo, hi, desugar b) (* D-ForH *)
  | Call (g, args, MapShift e) -> Embed (e, Call (g, args, MapId)) (* D-Place *)
  | p -> map_bodies desugar p

let gadget (g : gadget) : gadget = { g with gbody = desugar g.gbody }
