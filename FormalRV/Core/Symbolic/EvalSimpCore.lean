/-
  FormalRV.Core.Symbolic.EvalSimpCore — the import both layers share for the `nexpr_eval` set.

  `NExpr.lean` imports nothing and stays that way (a kernel-reducible leaf); the two layers tag
  their equation lemmas where they state them (`QParam/GateLang.lean`, `QParamQEC/IdxExpr.lean`)
  and import this module for the attribute.

  ★ The set is EXACTLY the two layers' 24 equation lemmas, nothing else: a `simp only` naming
  `nexpr_eval` means precisely what one naming the twelve `GExpr.eval_…` equations meant, so the
  tree-wide collapse of those lists (`collapse_simpset.py`) changed no proof's behaviour.
  ⚠ Measured: the carrier's own `NExpr.eval_idx` (stated in the `tableOf` shape, generic over the
  environment) must NOT be in the set — it fires before the layer's `find?`-shaped `eval_idx` and
  leaves `tableOf [] "tSynth" 4 = 0` open (`SystemBounds/LeafPPM.lean:323`).  The companions
  every evaluation lists next to it (`List.find?_cons`, `Option.getD_some`, `Nat.zero_add`, …) are
  deliberately NOT in the set either: adding them would rewrite further than the original lists
  did in the 1,600 proofs that did not name them.
-/
import FormalRV.Core.Symbolic.EvalSimp
import FormalRV.Core.Symbolic.NExpr
