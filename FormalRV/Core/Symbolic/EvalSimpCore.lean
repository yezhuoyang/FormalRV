import FormalRV.Core.Symbolic.EvalSimp
import FormalRV.Core.Symbolic.NExpr

/-!
# Shared import for the `nexpr_eval` simp set

This module declares nothing of its own: it is the import that both expression layers share for the
`nexpr_eval` attribute, bringing in `EvalSimp` (which registers it) and `NExpr` (which imports nothing and
stays a kernel-reducible leaf). The layers tag their equation lemmas where they state them
(`QParam/GateLang.lean`, `QParamQEC/IdxExpr.lean`), and the set is exactly those lemmas: the carrier's own
`NExpr.eval_idx` is kept out because it fires before the layer's `find?`-shaped `eval_idx` and leaves
`tableOf` goals open, and the usual companions (`List.find?_cons`, `Option.getD_some`, `Nat.zero_add`, …)
are kept out so that `simp only [nexpr_eval]` rewrites no further than the explicit lemma lists it stands for.
-/
