/-
  Audit . gidney-2025 . B2 (reduced-table modeling) -- the paper's classically-precomputed
  truncated CRT table `C_{j,k}` (main.tex:396), as a Lean def, tied to R4's exact bracket.

  This starts the B2 residual named in ASSEMBLY_MAP.md (WRAPPING-REGIME VALUE-CORRECTNESS, sec 3):
  the loop4 circuit LOOKS UP the reduced constants

      C_{j,k} = ( [ (u_j << k) mod L mod N ] >> t ) mod (N >> t)          (main.tex eq :396)

  whereas R4 / M2e's `crtFold_value_within_deltaN` reconstructs from the EXACT bracket
  `[u_j << k] = crtBasis p j * 2^k` (`crtFlat`).  Here `u_j = crtBasis p j`, `<< k` = `* 2^k`,
  `>> t` = `/ 2^t`, `mod (N>>t)` = `% (N / 2^t)`, `L = prod p_i`.

  DELIVERED THIS ROUND (light-start, footprint-bounded):
    * `cReduced`   -- the def of `C_{j,k}` (paper-faithful).
    * `cBracket`   -- the exact untruncated bracket `[u_j << k]` (= R4's crtFlat bracket at (j,k)).
    * `cReduced_eq_trunc_of_bracket` -- `cReduced` IS the `>>t mod (N>>t)` image of the
      `mod L mod N`-reduced bracket (a definitional restatement pinning the paper's structure).
    * `cReduced_lt` -- ★ each entry is band-reduced `< N >> t`.  This is the load-bearing fact for
      B1 (the WRAP arrow): the addend truncation is BAKED INTO the table, so the fold's per-step
      `% trunc` matches the paper's per-step `% (N>>t)` with NO on-accumulator `>>t`.
    * `cReduced_nonvacuity` -- a concrete NONZERO, NON-DEGENERATE table entry.

  NOT delivered (the B2 deviation bound `crtFlat -> cReduced <= per-entry Delta_N`, and the B1
  `foldValue = apprAccM` identity) -- see ASSEMBLY_MAP.md sec 3 for the precise remaining lemmas.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only comments.
-/
import FormalRV.Shor.CFS.CRTBasis
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpReducedTable

open scoped BigOperators
open FormalRV.CFS

noncomputable section

/-- The exact (untruncated) CRT bracket `[u_j << k] = crtBasis p j * 2^k` -- the value R4's
    `crtFlat` reconstructs from.  The reduced table `cReduced` is its `mod L mod N >> t mod (N>>t)`
    truncation. -/
def cBracket {s : ℕ} (p : Fin s → ℕ) (j : Fin s) (k : ℕ) : ℕ :=
  crtBasis p j * 2 ^ k

/-- **The paper's classically-precomputed truncated CRT table entry** (main.tex:396):
    `C_{j,k} = ( [ (u_j << k) mod L mod N ] >> t ) mod (N >> t)`, `u_j = crtBasis p j`,
    `L = prod p_i`, `>> t = / 2^t`, `mod (N>>t) = % (N / 2^t)`.  This is the constant the loop4
    circuit LOOKS UP per (prime j, bit k) -- distinct from R4's exact bracket `cBracket`. -/
def cReduced {s : ℕ} (p : Fin s → ℕ) (N t : ℕ) (j : Fin s) (k : ℕ) : ℕ :=
  ((cBracket p j k % (∏ i, p i) % N) / 2 ^ t) % (N / 2 ^ t)

/-- `cReduced` IS the `>>t mod (N>>t)` image of the `mod L mod N`-reduced bracket -- pins the
    paper's `C_{j,k}` structure definitionally (bracket -> mod L -> mod N -> >>t -> mod (N>>t)). -/
theorem cReduced_eq_trunc_of_bracket {s : ℕ} (p : Fin s → ℕ) (N t : ℕ) (j : Fin s) (k : ℕ) :
    cReduced p N t j k = ((cBracket p j k % (∏ i, p i) % N) / 2 ^ t) % (N / 2 ^ t) := rfl

/-- **★ Each table entry is already band-reduced**: `C_{j,k} < N >> t` when `0 < N >> t`.
    THE load-bearing fact for the B1 (WRAP) arrow (ASSEMBLY_MAP sec 3): because every addend
    the loop4 accumulator receives is ALREADY `< trunc = N>>t`, the fold's per-step `% trunc`
    reband matches the paper's per-step `% (N>>t)` accumulation with NO further on-accumulator
    `>>t` truncation -- the addend truncation lives entirely in this table. -/
theorem cReduced_lt {s : ℕ} (p : Fin s → ℕ) (N t : ℕ) (j : Fin s) (k : ℕ)
    (hM : 0 < N / 2 ^ t) : cReduced p N t j k < N / 2 ^ t := by
  unfold cReduced
  exact Nat.mod_lt _ hM

/-- **NON-VACUITY (concrete NONZERO reduced-table constant).**  `p = ![3,5]` (`L = 15`), `N = 7`,
    `t = 0`, `j = 0`, `k = 1`: `crtBasis p 0 = 10`, bracket `= 10*2 = 20`, `20 % 15 % 7 = 5 % 7 = 5`,
    `>>0 = 5`, `% (7/1) = 5`.  NONZERO and `< N>>t = 7` -- a genuine reduced-table entry, NOT a
    trivial-collapse (nonzero basis, nonzero shifted bracket, nonzero after reduction). -/
theorem cReduced_nonvacuity :
    cReduced ![3, 5] 7 0 0 1 = 5
      ∧ (0 : ℕ) < cReduced ![3, 5] 7 0 0 1
      ∧ cReduced ![3, 5] 7 0 0 1 < 7 / 2 ^ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold cReduced cBracket crtBasis; decide)

end

end FormalRV.Audit.Gidney2025.RealModexpReducedTable

#verify_clean FormalRV.Audit.Gidney2025.RealModexpReducedTable.cReduced_eq_trunc_of_bracket
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReducedTable.cReduced_lt
#verify_clean FormalRV.Audit.Gidney2025.RealModexpReducedTable.cReduced_nonvacuity
