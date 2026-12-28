import FormalRV.QParamSpec.Core.Normalise
import FormalRV.Verifier.ProofGate

/-!
# Why placement maps cannot remove the band side conditions

Give a gadget its ancillas inside its own width (`andChain` over `2n-2` wires, with ancillas at
local wires `n … 2n-3`) and place them with the two-band map `band`, `i ↦ i + [i ≥ n]·(anc − n)`.
The side conditions `hsep` and `hdim` would disappear if `normE` folded every placed wire back to
the wire of the frozen circuit in `FormalRV/QParamSpec/Oracles.lean`. This module shows that it does
not.

* §1: the band test folds at local wire `0`, but not at `1`, at `n` or at a loop index, because `n`
  is a parameter. A normaliser that assumed `i < n` would assume the band discipline that the map
  should establish.
* §2: a shift of one band is a translation, which `normE` folds (`0+0 ↦ 0`, `b+0 ↦ b`), so named
  bands are better than the two-band map.
* §3: with named bands the second control of `andChain` is `anc + (j-1)`, while the frozen circuit
  has `(anc + j) - 1`. They agree for `j ≥ 1` and differ at `j = 0`, so no sound normaliser
  identifies them.

The side conditions therefore stay, unless the circuits use band-relative arithmetic or the
statement is weakened to equality on the range of the loop.
-/

namespace FormalRV.QParamSpec.Core.PlacementLimit

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core

private def V (s : String) : GExpr := .var s
private def L (n : Nat) : GExpr := .lit n

/-- The flat two-band placement: `i ↦ i + [i ≥ n]·(anc − n)`. -/
def band (i : GExpr) : GExpr :=
  .add i (.mul (.sub (.sub i (.sub (V "n") (L 1))) (.sub i (V "n"))) (.sub (V "anc") (V "n")))

/-! ### §1. The normaliser folds the band test at `0` and nowhere else -/

/-- At local wire `0` it folds. -/
theorem band_folds_at_zero : normE (band (L 0)) = L 0 := rfl

/-- At local wire `1` it does not.  `n` is a parameter, so `1 - (n-1)` is not closed and the
    indicator survives.  The frozen circuit has the bare wire `1`. -/
theorem band_does_not_fold_at_one :
    normE (band (L 1))
      = .add (L 1) (.mul (.sub (.sub (L 1) (.sub (V "n") (L 1))) (.sub (L 1) (V "n")))
                         (.sub (V "anc") (V "n"))) := rfl

/-- …nor at the first ancilla `n`, where the frozen circuit has `anc`. -/
theorem band_does_not_fold_at_the_ancilla :
    (normE (band (V "n")) == V "anc") = false := rfl

/-- …nor at a symbolic loop index, which is every wire in `andChain`'s body. -/
theorem band_does_not_fold_at_a_loop_index :
    (normE (band (.add (V "n") (V "j"))) == .add (V "anc") (V "j")) = false := rfl

/-! ### §2. A per-band shift does normalise -/

/-- `shift(0)` applied at local wire `0` folds to `0`. -/
theorem per_band_shift_folds : normE (.add (L 0) (L 0)) = L 0 := rfl

/-- …and a non-zero base folds away the unit too. -/
theorem per_band_shift_folds_general : normE (.add (V "anc") (L 0)) = V "anc" := rfl

/-! ### §3. Band-relative and frozen arithmetic differ over ℕ -/

/-- The band-relative second control of `andChain`. -/
def bandRel : GExpr := .add (V "anc") (.sub (V "j") (L 1))
/-- What the frozen circuit writes (`exerciseGadgets` in `FormalRV/QParamSpec/Oracles.lean`). -/
def frozenRel : GExpr := .sub (.add (V "anc") (V "j")) (L 1)

/-- They are different functions.  At `j = 0`, `anc = 5`: `5` against `4`.  ℕ truncation, in
    the frozen circuit's own wire arithmetic — so no sound normaliser may identify them. -/
theorem bandRel_ne_frozenRel_at_zero :
    bandRel.eval [("anc", 5), ("j", 0)] [] = 5
      ∧ frozenRel.eval [("anc", 5), ("j", 0)] [] = 4 := ⟨rfl, rfl⟩

/-- They agree at `j = 1`, `2` and `3`, inside the range of the loop, where both give `anc + j -
1`. -/
theorem bandRel_agrees_off_zero :
    (bandRel.eval [("anc", 5), ("j", 1)] [] = frozenRel.eval [("anc", 5), ("j", 1)] [])
      ∧ (bandRel.eval [("anc", 5), ("j", 2)] [] = frozenRel.eval [("anc", 5), ("j", 2)] [])
      ∧ (bandRel.eval [("anc", 5), ("j", 3)] [] = frozenRel.eval [("anc", 5), ("j", 3)] []) :=
  ⟨rfl, rfl, rfl⟩

-- The soundness of the normaliser allows a placed wire to be rewritten without changing what the
-- circuit means. It is checked here and not in `Normalise.lean`, which does not import the
-- verifier.
#verify_clean FormalRV.QParamSpec.Core.normE_eval
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.band_folds_at_zero
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.band_does_not_fold_at_one
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.band_does_not_fold_at_the_ancilla
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.band_does_not_fold_at_a_loop_index
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.per_band_shift_folds
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.per_band_shift_folds_general
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.bandRel_ne_frozenRel_at_zero
#verify_clean FormalRV.QParamSpec.Core.PlacementLimit.bandRel_agrees_off_zero

end FormalRV.QParamSpec.Core.PlacementLimit
