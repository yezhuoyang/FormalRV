import FormalRV.QParamSpec.Core.Normalise
import FormalRV.Verifier.ProofGate

/-!
# Why placement maps cannot remove the band side conditions

This module shows by compiled facts that giving a gadget its ancillas inside its own width and placing
them with an `@map` does not remove the `hsep` and `hdim` side conditions. The normaliser folds the band
test at `0` and nowhere else (`band_folds_at_zero`, `band_does_not_fold_at_one`), a per-band shift does
normalise (`per_band_shift_folds_general`), and band-relative and frozen arithmetic differ over the
natural numbers (`bandRel_ne_frozenRel_at_zero`) while agreeing away from zero
(`bandRel_agrees_off_zero`).

## The proposal under test (the brief)

Give a gadget its ancillas inside its own declared width (`andChain` over `2n-2` wires, ancillas at
local wires `n … 2n-3`) and let the caller place them with `@map`. `MapExpr.gen` takes an arbitrary
`GExpr` and subtraction on ℕ truncates, so the flat two-band map `band`, `i ↦ i + [i ≥ n]·(anc − n)`
with `[i ≥ n] = (i − (n−1)) − (i − n)`, is a closed form; the hope is that the normaliser `normE`
(which changes no value, `normE_eval`) folds every placed wire back to the frozen circuit's wire. The
brief rejected named bands, on the ground that substituting `#i ↦ b+i` at a literal gives `b+0`, not
`b`.

## Findings

* §1: `[i ≥ n]` folds only when both `i` and `n` are literals, and in a parametric program `n` never
  is. Deciding the band test is a case analysis on a symbolic comparison and `GExpr` has no
  conditional, so no normaliser fixes it; one that "knew" `i < n` would assume the very band
  discipline the map is meant to establish.
* §2: a per-band shift is a plain translation, which `normE` folds (`0+0 ↦ 0`, `b+0 ↦ b`), and a
  translation is what `place_toBaseCom` in `EmbedIsAMap.lean` needs (`MapTranslatesBy`). Named bands
  are therefore better than the flat two-band map, not equivalent to it.
* §3: under named bands `andChain`'s second control is `anc + (j-1)`, while the frozen circuit in
  `FormalRV/QParamSpec/Oracles.lean` writes `(anc + j) - 1`. They agree only on the loop's range
  `j ≥ 1`, and `normE` deliberately has no `a-b+b = a` rule because that law is false in ℕ. So the
  statement that the elaborated gadget is syntactically the frozen program term cannot survive the
  port.

## Consequence

The `hsep`/`hdim` side conditions are removable only by (a) changing the frozen circuits to
band-relative arithmetic, a semantic change at `j = 0` in circuits shared with the Shor, GE2021 and
Gidney columns; (b) weakening the exact-port statement from syntactic equality to equality on the
loop range, a real theorem rather than `rfl`, with the acceptance theorems reproved as semantic
statements; or (c) keeping the side conditions. Adding a normaliser is not among them.
-/

namespace FormalRV.QParamSpec.Core.PlacementLimit

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core

private def V (s : String) : GExpr := .var s
private def L (n : Nat) : GExpr := .lit n

/-- The flat two-band placement the brief proposes: `i ↦ i + [i ≥ n]·(anc − n)`. -/
def band (i : GExpr) : GExpr :=
  .add i (.mul (.sub (.sub i (.sub (V "n") (L 1))) (.sub i (V "n"))) (.sub (V "anc") (V "n")))

/-! ### §1. The normaliser folds the band test at `0` and nowhere else -/

/-- At local wire `0` it does fold — which is why the idea looks like it works. -/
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

/-! ### §2. A per-band shift does normalise — the brief's objection to named bands is refuted -/

/-- `shift(0)` applied at local wire `0` folds to `0`; this is the `b+0` the brief said would
    block named bands. -/
theorem per_band_shift_folds : normE (.add (L 0) (L 0)) = L 0 := rfl

/-- …and a non-zero base folds away the unit too. -/
theorem per_band_shift_folds_general : normE (.add (V "anc") (L 0)) = V "anc" := rfl

/-! ### §3. The deciding fact — band-relative and frozen arithmetic differ over ℕ -/

/-- The band-relative second control of `andChain`. -/
def bandRel : GExpr := .add (V "anc") (.sub (V "j") (L 1))
/-- What the frozen circuit writes (`exerciseGadgets` in `FormalRV/QParamSpec/Oracles.lean`). -/
def frozenRel : GExpr := .sub (.add (V "anc") (V "j")) (L 1)

/-- They are different functions.  At `j = 0`, `anc = 5`: `5` against `4`.  ℕ truncation, in
    the frozen circuit's own wire arithmetic — so no sound normaliser may identify them. -/
theorem bandRel_ne_frozenRel_at_zero :
    bandRel.eval [("anc", 5), ("j", 0)] [] = 5
      ∧ frozenRel.eval [("anc", 5), ("j", 0)] [] = 4 := ⟨rfl, rfl⟩

/-- …and they do agree on the loop's actual range, which is why the port is tempting and why the
    obstruction is easy to miss: at `j = 1 … 3` both give `anc + j - 1`. -/
theorem bandRel_agrees_off_zero :
    (bandRel.eval [("anc", 5), ("j", 1)] [] = frozenRel.eval [("anc", 5), ("j", 1)] [])
      ∧ (bandRel.eval [("anc", 5), ("j", 2)] [] = frozenRel.eval [("anc", 5), ("j", 2)] [])
      ∧ (bandRel.eval [("anc", 5), ("j", 3)] [] = frozenRel.eval [("anc", 5), ("j", 3)] []) :=
  ⟨rfl, rfl, rfl⟩

-- The normaliser's soundness is the load-bearing fact for any placement work: it licenses
-- rewriting a placed wire without changing what the circuit means.  Gated here rather than in
-- `Syntax.lean`, which is a base module and does not import the verifier.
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
