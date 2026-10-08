(* L3 — desugaring, QPPM → QPPM core.  docs/design/QPPM_TO_QEC_PASSES.md §3.1.

     meas q c               ⟶  measP [Z q[q]] → c[c]                  [D-Meas]
     forH x∈[a,b) s         ⟶  for x∈[a,b) s                         [D-ForH]
     call g(ē) @ shift(e)   ⟶  embed e (call g(ē) @ id)              [D-Place]

   Every other constructor is a congruence.  Each rule preserves `Instrument.eval` exactly
   (Lean: `FormalRV/Compile/Passes/Desugar.lean`).  A literal `if` is NOT folded here: R1
   folds it during lowering, and the unselected arm still contributes source write effects
   to an enclosing loop's entry, so erasing it early would change what loop entry forgets. *)

open Qppm_ast

let rec desugar (p : ast) : ast =
  match p with
  | Meas (q, c) ->                                                        (* D-Meas *)
      MeasP ([ { reg = Q; kind = Z; qubit = q; sel = None } ], { creg = C; cidx = c })
  | ForRangeH (v, lo, hi, b) -> ForRange (v, lo, hi, desugar b)           (* D-ForH *)
  | Call (g, args, MapShift e) -> Embed (e, Call (g, args, MapId))        (* D-Place *)
  | Nop | Call (_, _, MapId) | MeasP _ | ParityC _ | PrepMagic _ | PpmRot _
  | FrameP _ | FrameC _ | Gate _ | Rot _ -> p
  | App (a, b) -> App (desugar a, desugar b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, desugar b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, desugar b)
  | Ite (c, a, b) -> Ite (c, desugar a, desugar b)
  | Cond (s, b) -> Cond (s, desugar b)
  | CondNot (s, b) -> CondNot (s, desugar b)
  | Embed (e, b) -> Embed (e, desugar b)

(** The core fragment: no `meas`, no `forH`, no placed call. *)
let rec is_core (p : ast) : bool =
  match p with
  | Meas _ | ForRangeH _ | Call (_, _, MapShift _) -> false
  | Nop | Call _ | MeasP _ | ParityC _ | PrepMagic _ | PpmRot _
  | FrameP _ | FrameC _ | Gate _ | Rot _ -> true
  | App (a, b) | Ite (_, a, b) -> is_core a && is_core b
  | ForRange (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> is_core b

let gadget (g : gadget) : gadget = { g with gbody = desugar g.gbody }
