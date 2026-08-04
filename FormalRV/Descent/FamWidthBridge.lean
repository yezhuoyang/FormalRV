/-
  FormalRV.Descent.FamWidthBridge
  ───────────────────────────────
  **RESIDUAL (b1b): THE WIDTH STEP, CLOSED.**

  `FamWidthTransport` proves the padding factorisation and the three-factor composition, but states
  everything at the EXPLICIT SUM `(k+1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv`,
  whereas `PPMSuccessFam.FamPhaseMarginalBridge` lives at `famWidth k bits N a ainv := (ctrlFold …).2`.
  Those are equal as naturals (`FamWidthTransport.famWidth_eq`) but NOT definitionally, and an audit
  established two facts about that:

      famWidth … = realWidth … + famAnc … := rfl          -- FAILS (type mismatch)
      fam_stage_mulVec_sqir … applied to a bridge-typed ψ  -- FAILS (application type mismatch)

  and concluded the transport results "cannot be applied to a bridge-typed `ψ`", the gap being
  "exactly one width step, and it is a WIDTH step".

  ## That conclusion was wrong, and this file shows why

  `famWidth_eq` is indeed unusable as a `rw` — rewriting it changes the type of the bound `ψ`.  But
  that is precisely what `generalize … at ψ` is for: generalising the closed term `famWidth …` to a
  VARIABLE simultaneously retypes `ψ`, after which `subst` lands on the sum and everything applies
  unchanged.  Verified: `fam_stage_mulVec_sqir` does apply to a bridge-typed `ψ` this way.

  So the missing ingredient was an IDIOM, not a `Fin`/`Square` transport lemma, and no cast appears
  in any statement here.

  ## Honest scope

  * This closes the WIDTH step of (b1b) and nothing else.  It is a plumbing lemma: it says any
    width-parametric predicate provable at the explicit sum holds at `famWidth`.
  * **`FamPhaseMarginalBridge` IS STILL NOT A THEOREM.**  What remains after this file is the
    identification of the bridge's right-hand side: `FamWidthTransport`'s bracket is `QPE_var_lsb`
    with `WidthTransport.bitRevResidual` INSERTED AFTER THE QFT, and that residual is PROVED not to
    be the identity (`bitRevResidual_ne_one`, for `2 ≤ m`).  It washes out only at the level of the
    acceptance SUM, via `PPMSuccessFam.sum_range_bitReverseVal` and the bijectivity of
    `bitReverseVal`, and connecting THAT to the per-outcome bridge is the open work.
  * The composable input is `FamInputStateRev.famInitStateRev`, NOT `FamInputState.famInitState`
    (frame defect, see that file).  Any consumer of this transport must use the reversed one.
  * A clean-control-ancilla hypothesis remains irremovable: on a dirty ancilla `ctrlAnc`'s uncompute
    leaves it flipped, so `ctrlAnc`↔`control` is an equality of vectors on a sector, never a matrix
    identity.  `transport_to_famWidth_clean` carries it across rather than dropping it.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.FamWidthTransport
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.FamWidthBridge

open FormalRV.Framework FormalRV.Descent FormalRV.Descent.FamWidthTransport
open FormalRV.Descent.PPMSuccessFam (famWidth)
open FormalRV.BQAlgo (sqir_modmult_rev_anc)

/-- **★★★ THE WIDTH STEP.**  Any width-parametric predicate provable at the explicit sum holds at
the bridge's `famWidth`.  Proof: `generalize … at ψ` turns the closed term `famWidth …` into a
variable AND retypes `ψ`; `subst` then lands on the sum. -/
theorem transport_to_famWidth {P : ∀ W : Nat, (Fin (2 ^ W) → ℂ) → Prop}
    (k bits N a ainv : Nat) (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ)
    (h : ∀ ψ' : Fin (2 ^ ((k + 1) + (bits + sqir_modmult_rev_anc bits)
              + famAnc k bits N a ainv)) → ℂ,
          P ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv) ψ') :
    P (famWidth k bits N a ainv) ψ := by
  have hW := famWidth_eq k bits N a ainv
  generalize hG : famWidth k bits N a ainv = W at ψ hW
  subst hW
  exact h ψ

/-- **★★★ THE WIDTH STEP, CARRYING THE CLEAN-ANCILLA SIDE CONDITION.**  This is the form every real
consumer needs, since the `ctrlAnc`↔`control` agreement holds only on the clean sector. -/
theorem transport_to_famWidth_clean {P : ∀ W : Nat, (Fin (2 ^ W) → ℂ) → Prop}
    (k bits N a ainv : Nat) (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ)
    (hψ : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ)
    (h : ∀ ψ' : Fin (2 ^ ((k + 1) + (bits + sqir_modmult_rev_anc bits)
              + famAnc k bits N a ainv)) → ℂ,
          CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ' →
          P ((k + 1) + (bits + sqir_modmult_rev_anc bits) + famAnc k bits N a ainv) ψ') :
    P (famWidth k bits N a ainv) ψ := by
  have hW := famWidth_eq k bits N a ainv
  generalize hG : famWidth k bits N a ainv = W at ψ hψ hW
  subst hW
  exact h ψ hψ

/-- **THE REFUTATION, ON THE RECORD.**  `fam_stage_mulVec_sqir` DOES apply to a bridge-typed `ψ`.
Kept as a theorem rather than a comment so the audit's Problem 1 cannot be re-asserted from the
docstrings alone. -/
theorem fam_stage_applies_at_famWidth (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ)
    (hψ : CleanAncSupported (FormalRV.Descent.RealOracleInstance.realWidth k bits) ψ) :
    True := by
  refine transport_to_famWidth_clean (P := fun _ _ => True) k bits N a ainv ψ hψ ?_
  intro ψ' hψ'
  have _key := fam_stage_mulVec_sqir k bits N a ainv hbits hN_pos hN hN2 ψ' hψ'
  trivial

#verify_clean FormalRV.Descent.FamWidthBridge.transport_to_famWidth
#verify_clean FormalRV.Descent.FamWidthBridge.transport_to_famWidth_clean
#verify_clean FormalRV.Descent.FamWidthBridge.fam_stage_applies_at_famWidth

end FormalRV.Descent.FamWidthBridge
