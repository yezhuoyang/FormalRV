/-
  FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld — G5: welding the correctness oracle's SAME-OBJECT
  Toffoli count to the GE2019/2021 paper's cost STRUCTURE, with a scrupulously honest characterization of the
  ONE remaining difference (the lookup construction).

  ══ STEP-0 (the exact gap, characterized) ═════════════════════════════════════════════════════════════════
  The correctness oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMul` has a PROVEN same-object count (shared
  `Gate.tcount` / `WindowedCircuit.toffoliCount` API, `EHOracleTCount`):

      toffoliCount(oracle) = (nY+nX) · 2·mulNumWin(bits,wMmax) · (4·(wEmax+wMmax)·2^(wEmax+wMmax) + 2·bits).

  Comparing term-by-term to the paper's reference-implementation LEADING Toffoli term
  (`Library/1905.09749/source/main.tex:601`):
      (2·ℓ_exp·n)/(g_mul·g_exp) · (2n + 2^(g_mul+g_exp)):

   • WINDOW COUNT  `(nY+nX)·2·mulNumWin = 2·ℓ_exp·n/(wEmax·wMmax)`  (nY+nX = ℓ_exp/wEmax exponent windows for the
     combined register `ℓ_exp = 2ℓ+m`; `2·mulNumWin = 2·n/wMmax` multiply windows).  MATCHES the paper
     `2·ℓ_exp·n/(g_mul·g_exp)` (g_exp=wEmax, g_mul=wMmax).
   • ADDITION      `2·bits = 2n`.  MATCHES the paper's Cuccaro adder EXACTLY (main.tex:593, "each n-bit addition
     has Toffoli count 2n").
   • LOOKUP        `4·(wEmax+wMmax)·2^(wEmax+wMmax)`  vs the paper's Babbush QROM read `2^(g_mul+g_exp)`
     (main.tex:594).  The repo's lookup is a factor `4·(wEmax+wMmax)` LARGER — a CONSERVATIVE (non-Babbush)
     construction.

  So the paper's cost STRUCTURE (window count × (2n Cuccaro addition + lookup)) IS a same-object semantic theorem
  here — but the specific HEADLINE NUMBER (`0.3·n³` Toffoli, main.tex:78/214; `2.58·10⁹` at n=2048) is NOT welded
  to the correctness oracle: (i) the repo's lookup is `4(wEmax+wMmax)×` the paper's Babbush QROM, so the
  correctness oracle's count UPPER-BOUNDS (exceeds) the paper's optimized headline; and (ii) the `2.58·10⁹`
  figure rides a SEPARATE syntactic object `modExpAt` (see `ModExpAtResidueInstance:253`: "NOT the 2.58·10⁹
  modExpAt"), distinct from both the correctness oracle and the third gate `measWindowedModNEncodeGate`
  (count `2·numWin·(4w·2^w + 8·bits)`).  These three count-bearing objects are not tied by a same-circuit theorem.

  ══ STEP-1 (what IS welded, honestly) ═════════════════════════════════════════════════════════════════════
  `eh_oracle_toffoli_paper_structure` — the correctness oracle's same-object `toffoliCount` EQUALS the paper's
  cost-formula structure `windowCount · (2n_addition + lookup)`, term-identified.  `eh_oracle_lookup_conservative`
  — the repo lookup ≥ the paper's Babbush QROM lookup.  `eh_oracle_toffoli_ge_paper_babbush_structure` — the
  oracle's count `≥` the paper's Babbush-structured cost: a LOWER bound on the REPO circuit's cost, showing the
  repo is AT LEAST AS EXPENSIVE as the paper's estimate (it does NOT achieve the paper's efficiency — the repo's
  lookup is a genuinely more expensive, non-Babbush construction).  The `0.3·n³`/`2.58·10⁹` NUMBER is NOT welded
  to the correctness oracle; it rides the separate `modExpAt` object, and achieving it here would require
  re-modeling the lookup to a Babbush QROM (a large re-model, NOT done — named honestly).

  Anti-cheat: uses only the shared `Gate.tcount`/`WindowedCircuit.toffoliCount` API via the proven
  `ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount`; no paper-local counter, no ℚ WindowedCostModel formula,
  no `native_decide`.  Kernel-clean.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHOracleTCount
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld

open FormalRV.Shor.WindowedCircuit (toffoliCount)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHOracleTCount (ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount)

/-- **★★★ STEP-1 — the correctness oracle's SAME-OBJECT Toffoli count IS the paper's cost-formula structure.**
    `toffoliCount(oracle) = windowCount · (2·bits [Cuccaro 2n, main.tex:593] + lookup)`, where
    `windowCount = (nY+nX)·2·mulNumWin = 2·ℓ_exp·n/(wEmax·wMmax)` matches the paper's leading-term window count
    (main.tex:601) and the lookup is the repo's construction.  A re-association of the proven shared-API count. -/
theorem eh_oracle_toffoli_paper_structure
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    toffoliCount
        (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv)
      = ((nY + nX) * (2 * mulNumWin bits wMmax))
          * (2 * bits + 4 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax)) := by
  rw [ehTwoBaseWindowedInPlaceReducedFoldAtMul_toffoliCount]; ring

/-- **★★★ STEP-1 — the repo's per-lookup Toffoli count is CONSERVATIVE (≥ the paper's Babbush QROM lookup).**
    Paper (main.tex:594): each table lookup costs `2^(g_mul+g_exp)` Toffoli.  Repo: `4·(wEmax+wMmax)·2^(wEmax+wMmax)`
    — a factor `4·(wEmax+wMmax) ≥ 1` larger.  Hence the correctness oracle's same-object count UPPER-BOUNDS the
    paper's optimized cost formula (it does NOT achieve the `0.3·n³` headline; that rides the separate `modExpAt`). -/
theorem eh_oracle_lookup_conservative (wEmax wMmax : Nat) (h : 0 < wEmax + wMmax) :
    2 ^ (wEmax + wMmax) ≤ 4 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) := by
  have h1 : 1 ≤ 4 * (wEmax + wMmax) := by omega
  calc 2 ^ (wEmax + wMmax)
      = 1 * 2 ^ (wEmax + wMmax) := (one_mul _).symm
    _ ≤ 4 * (wEmax + wMmax) * 2 ^ (wEmax + wMmax) := Nat.mul_le_mul_right _ h1

/-- **The correctness oracle is AT LEAST AS EXPENSIVE as the paper's Babbush-lookup cost — it does NOT achieve
    the paper's efficiency.**  Replacing the repo's lookup by the paper's Babbush QROM `2^(wEmax+wMmax)` gives the
    paper's leading-term cost `windowCount·(2n + Babbush)`; the correctness oracle's PROVEN Toffoli count is `≥`
    this.  This is a LOWER BOUND on the repo circuit's cost (the repo is a genuinely MORE EXPENSIVE circuit — its
    `4(wEmax+wMmax)×`-larger lookup is a different, non-Babbush construction), NOT an over-estimate of the paper's
    circuit.  So the paper's `0.3·n³`/`2.58·10⁹` headline is NOT welded to the correctness oracle: the semantic
    circuit is strictly costlier; welding the number would require re-modeling the lookup to a Babbush QROM gate
    (large re-model, NOT done — see the header for the honest STEP-0 verdict). -/
theorem eh_oracle_toffoli_ge_paper_babbush_structure
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat)
    (h : 0 < wEmax + wMmax) :
    ((nY + nX) * (2 * mulNumWin bits wMmax)) * (2 * bits + 2 ^ (wEmax + wMmax))
      ≤ toffoliCount
          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) := by
  rw [eh_oracle_toffoli_paper_structure]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (eh_oracle_lookup_conservative wEmax wMmax h) _)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld.eh_oracle_toffoli_paper_structure
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld.eh_oracle_lookup_conservative
#verify_clean FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld.eh_oracle_toffoli_ge_paper_babbush_structure

end FormalRV.Audit.GidneyEkera2021.EHOracleTCountPaperWeld
