/-
  FormalRV.Shor.WindowedCircuit — WindowedExpAsymReindex: deliverable D (concrete start).  A CONCRETE wire
  permutation that consolidates the two asymmetric exponent blocks into one contiguous control region — the
  first step of the footprint→(control ⊗ data) reindexing the QFT bridge needs.  Reuses the proven-injective
  `blockSwap`; the exponent bits are shown to move to the contiguous slot right after block 1 (carrying `e₂`,
  independent of the accumulator value `v`).  NOT an abstract Prop — a concrete `Nat → Nat` map with proved
  injectivity, bounds-safety, and factorization value.  No sorry / axioms / native_decide.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpTwoBaseAsym
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo

/-- **Concrete exponent-consolidation permutation.**  Swaps the `nE2·wE`-wide slot immediately after the first
    exponent block (`[eBaseDefault+nE1·wE, …)`) with the second exponent block (`[eBase2, …)`), so after
    applying it the two exponent blocks are CONTIGUOUS at `[eBaseDefault, eBaseDefault+(nE1+nE2)·wE)`. -/
def twoBaseAsymConsolidatePerm (wE wM bits numWin nE1 nE2 eBase2 : Nat) : Nat → Nat :=
  blockSwap (eBaseDefault wE wM bits numWin + nE1 * wE) eBase2 (nE2 * wE)

/-- **The consolidation permutation is injective.** -/
theorem twoBaseAsymConsolidatePerm_injective (wE wM bits numWin nE1 nE2 eBase2 : Nat)
    (hgap : eBaseDefault wE wM bits numWin + nE1 * wE + nE2 * wE ≤ eBase2) :
    Function.Injective (twoBaseAsymConsolidatePerm wE wM bits numWin nE1 nE2 eBase2) :=
  blockSwap_injective _ _ _ (by omega)

/-- **The consolidation permutation is bounds-safe** — it maps `[0, dim)` into itself, `dim = eBase2+nE2·wE`. -/
theorem twoBaseAsymConsolidatePerm_lt (wE wM bits numWin nE1 nE2 eBase2 dim : Nat)
    (hgap : eBaseDefault wE wM bits numWin + nE1 * wE + nE2 * wE ≤ eBase2)
    (hdim : eBase2 + nE2 * wE ≤ dim) (p : Nat) (hp : p < dim) :
    twoBaseAsymConsolidatePerm wE wM bits numWin nE1 nE2 eBase2 p < dim := by
  unfold twoBaseAsymConsolidatePerm blockSwap
  split_ifs <;> omega

/-- **Factorization value — the consolidated slot carries `e₂`.**  Applying `twoBaseExpInputOfAsym` at the
    permuted position `perm (eBaseDefault + nE1·wE + i)` (`i < nE2·wE`) reads the SECOND exponent's encoding
    `expMulInputOf … nE2 v e₂ (eBaseDefault + i)` — a control bit depending on `e₂`, not on the accumulator `v`
    beyond the shared reduction.  So under `perm` the exponent bits occupy the contiguous control region. -/
theorem twoBaseExpInputOfAsym_consolidated_e2 (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 i : Nat)
    (hgap : eBaseDefault wE wM bits numWin + nE1 * wE + nE2 * wE ≤ eBase2) (hi : i < nE2 * wE) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
        (twoBaseAsymConsolidatePerm wE wM bits numWin nE1 nE2 eBase2
          (eBaseDefault wE wM bits numWin + nE1 * wE + i))
      = expMulInputOf cuccaroAdder wE wM bits numWin nE2 v e2 (eBaseDefault wE wM bits numWin + i) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have heTop1 : expTopIdx wE wM bits numWin nE1 = eBaseDefault wE wM bits numWin + nE1 * wE := by
    unfold expTopIdx eBaseDefault; omega
  have hperm : twoBaseAsymConsolidatePerm wE wM bits numWin nE1 nE2 eBase2
      (eBaseDefault wE wM bits numWin + nE1 * wE + i) = eBase2 + i := by
    unfold twoBaseAsymConsolidatePerm
    have h := blockSwap_default (eBaseDefault wE wM bits numWin + nE1 * wE) eBase2 (nE2 * wE) i hi
    have he : eBaseDefault wE wM bits numWin + nE1 * wE + i
        = eBaseDefault wE wM bits numWin + nE1 * wE + i := rfl
    rwa [show eBaseDefault wE wM bits numWin + nE1 * wE + i
        = (eBaseDefault wE wM bits numWin + nE1 * wE) + i from by ring] at *
  rw [hperm]
  unfold twoBaseExpInputOfAsym
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1; omega

#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseAsymConsolidatePerm_injective
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseAsymConsolidatePerm_lt
#verify_clean FormalRV.Shor.WindowedCircuit.twoBaseExpInputOfAsym_consolidated_e2

end FormalRV.Shor.WindowedCircuit
