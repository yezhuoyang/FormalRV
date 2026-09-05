/-
  FormalRV.QParamSpec.Core.PlacementLimit — ⚠⚠⚠ WHY THE `@map` PLACEMENT PORT CANNOT REMOVE THE 68 SIDE
  CONDITIONS, MEASURED.  Three compiled facts, and the third is the one that decides it.

  THE PLAN UNDER TEST (`.refactor/SYNTAX_PROPOSAL_2026-08-15.md` §1/§2, and the standing brief):
  give a gadget its ancillas INSIDE its own declared width — `gadget andChain[q: 2n-2](n)` with
  ancillas at local wires `n … 2n-3` — and let the caller place them with `@map`.  Then
  `hsep : m + 2 < anc` and `hdim : off + anc + m < dim` "stop existing.  That is the 62."
  (Measured today: 33 in `FormalRV.Examples.Grover.Mcz.lean` + 35 in `GroverIterate.lean` = 68.)

  THE RECORDED BLOCKER, AND WHY IT IS THE WRONG DIAGNOSIS.  The brief says the two-band map EXISTS
  (`MapExpr.gen` takes an arbitrary `GExpr`, ℕ-`sub` truncates, so `i ↦ i + [i ≥ n]·(anc − n)` with
  `[i ≥ n] = (i − (n−1)) − (i − n)` is a closed form), that `inlineS` substitutes WITHOUT
  normalising, and therefore that **"THE FIX IS A NORMALISER … not a new `MapExpr` constructor, and
  not named bands."**

  `FormalRV.QParamSpec.Core.normE` (`Syntax.lean` §7b) is that normaliser, with `normE_eval` proving it changes
  no value.  It is not enough, and §1 below is the counterexample.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §1  A NORMALISER CANNOT DECIDE THE BAND TEST, BECAUSE THE WIDTH IS A PARAMETER
  ══════════════════════════════════════════════════════════════════════════════════════════════
  `[i ≥ n]` folds only when BOTH `i` and `n` are literals.  In a parametric program `n` never is.
  So the indicator survives at every index except `0`, and the placed wire is
  `1+(1-(n-1)-(1-n))·(anc-n)` where the frozen circuit has `1`.
  ⇒ This is not a folding problem.  It is a CASE ANALYSIS on a symbolic comparison — `GExpr` has no
  conditional, and the elaborator cannot branch on `i < n` at a symbolic `n`.  No normaliser fixes
  it, and building one that "knows" `i < n` would be assuming the very band discipline the map is
  supposed to establish.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §2  PER-BAND SHIFTS DO NORMALISE — so the brief's warning against NAMED BANDS is REFUTED
  ══════════════════════════════════════════════════════════════════════════════════════════════
  The brief says named bands "hit the SAME wall: subst of `#i ↦ b+i` at a literal gives `b+0`, not
  `b`".  That wall is exactly what `normE` removes (`0+0 ↦ 0`, `b+0 ↦ b`).  So named bands are
  BETTER than the flat two-band map, not equivalent to it: each band's map is a plain translation,
  which is also what `EmbedIsAMap.place_toBaseCom` needs (`MapTranslatesBy`).

  ══════════════════════════════════════════════════════════════════════════════════════════════
  §3  ⚠⚠ AND THEY STILL CANNOT PORT EXACTLY — ℕ TRUNCATION IN THE FROZEN CIRCUIT'S OWN ARITHMETIC
  ══════════════════════════════════════════════════════════════════════════════════════════════
  Under named bands, `andChain`'s second control is band-relative: ancilla slot `j-1`, i.e.
  `anc + (j-1)`.  The frozen circuit writes `(anc + j) - 1` (`FormalRV/QParamSpec/Oracles.lean:56`).
  These are DIFFERENT FUNCTIONS over ℕ — at `j = 0` they are `anc` and `anc-1` — and §3 below
  exhibits the split at `anc = 5`.  They agree only on the loop's actual range `j ≥ 1`.

  ⇒ No sound normaliser can identify them (`normE` deliberately has no `a-b+b = a` rule; that law
  is FALSE in ℕ, which is the same trap `affineOf` refuses `sub` for).
  ⇒ **PORTS-EXACTLY — `elabCirc … = .ok FormalRV.QParamSpec.Programs.<p>` — CANNOT SURVIVE THE PORT.**

  ══════════════════════════════════════════════════════════════════════════════════════════════
  WHAT THIS LEAVES, HONESTLY
  ══════════════════════════════════════════════════════════════════════════════════════════════
  The 68 side conditions are removable only by paying one of:
    (a) CHANGE THE FROZEN CIRCUITS to band-relative arithmetic (`anc + (j-1)`).  They are shared
        with the Shor / GE2021 / Gidney columns, and the change alters the circuit AT `j = 0`, so
        it is a semantic change, not a re-spelling;
    (b) WEAKEN PORTS-EXACTLY from syntactic equality to equality ON THE LOOP RANGE — which is a
        real theorem (`∀ j, 1 ≤ j < n-2 → …`) but no longer `rfl`, and every acceptance theorem in
        `Core/Programs2,3` would have to be reproved as a semantic statement;
    (c) KEEP the side conditions.
  ⚠ None of these is "add a normaliser", which is what the brief budgeted.  `normE` is landed and
  sound and is worth having (§2), but it does not buy the 68.
-/
import FormalRV.QParamSpec.Core.Normalise
import FormalRV.Verifier.ProofGate

namespace FormalRV.QParamSpec.Core.PlacementLimit

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core

private def V (s : String) : GExpr := .var s
private def L (n : Nat) : GExpr := .lit n

/-- The flat two-band placement the brief proposes: `i ↦ i + [i ≥ n]·(anc − n)`. -/
def band (i : GExpr) : GExpr :=
  .add i (.mul (.sub (.sub i (.sub (V "n") (L 1))) (.sub i (V "n"))) (.sub (V "anc") (V "n")))

/-! ### §1. The normaliser folds the band test at `0` and NOWHERE ELSE -/

/-- ★ At local wire `0` it does fold — which is why the idea looks like it works. -/
theorem band_folds_at_zero : normE (band (L 0)) = L 0 := rfl

/-- ⚠ At local wire `1` it does NOT.  `n` is a parameter, so `1 - (n-1)` is not closed and the
    indicator survives.  The frozen circuit has the bare wire `1`. -/
theorem band_does_not_fold_at_one :
    normE (band (L 1))
      = .add (L 1) (.mul (.sub (.sub (L 1) (.sub (V "n") (L 1))) (.sub (L 1) (V "n")))
                         (.sub (V "anc") (V "n"))) := rfl

/-- ⚠ …nor at the first ancilla `n`, where the frozen circuit has `anc`. -/
theorem band_does_not_fold_at_the_ancilla :
    (normE (band (V "n")) == V "anc") = false := rfl

/-- ⚠ …nor at a symbolic loop index, which is every wire in `andChain`'s body. -/
theorem band_does_not_fold_at_a_loop_index :
    (normE (band (.add (V "n") (V "j"))) == .add (V "anc") (V "j")) = false := rfl

/-! ### §2. A per-band SHIFT does normalise — the brief's objection to named bands is refuted -/

/-- `shift(0)` applied at local wire `0` folds to `0`; this is the `b+0` the brief said would
    block named bands. -/
theorem per_band_shift_folds : normE (.add (L 0) (L 0)) = L 0 := rfl

/-- …and a non-zero base folds away the unit too. -/
theorem per_band_shift_folds_general : normE (.add (V "anc") (L 0)) = V "anc" := rfl

/-! ### §3. ⚠⚠ THE DECIDING FACT — band-relative and frozen arithmetic DIFFER OVER ℕ -/

/-- The band-relative second control of `andChain`. -/
def bandRel : GExpr := .add (V "anc") (.sub (V "j") (L 1))
/-- What the frozen circuit writes (`FormalRV/QParamSpec/Oracles.lean:56`). -/
def frozenRel : GExpr := .sub (.add (V "anc") (V "j")) (L 1)

/-- ★★★ THEY ARE DIFFERENT FUNCTIONS.  At `j = 0`, `anc = 5`: `5` against `4`.  ℕ truncation, in
    the frozen circuit's own wire arithmetic — so no sound normaliser may identify them. -/
theorem bandRel_ne_frozenRel_at_zero :
    bandRel.eval [("anc", 5), ("j", 0)] [] = 5
      ∧ frozenRel.eval [("anc", 5), ("j", 0)] [] = 4 := ⟨rfl, rfl⟩

/-- …and they DO agree on the loop's actual range, which is why the port is tempting and why the
    obstruction is easy to miss: at `j = 1 … 3` both give `anc + j - 1`. -/
theorem bandRel_agrees_off_zero :
    (bandRel.eval [("anc", 5), ("j", 1)] [] = frozenRel.eval [("anc", 5), ("j", 1)] [])
      ∧ (bandRel.eval [("anc", 5), ("j", 2)] [] = frozenRel.eval [("anc", 5), ("j", 2)] [])
      ∧ (bandRel.eval [("anc", 5), ("j", 3)] [] = frozenRel.eval [("anc", 5), ("j", 3)] []) :=
  ⟨rfl, rfl, rfl⟩

-- ★ The normaliser's soundness is the load-bearing fact for any placement work: it licenses
-- rewriting a placed wire without changing what the circuit means.  Gated HERE rather than in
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
