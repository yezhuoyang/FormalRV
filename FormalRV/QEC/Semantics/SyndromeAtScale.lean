/-
  FormalRV.QEC.Semantics.SyndromeAtScale
  ─────────────────────────────────────────
  **★★★ THE SYNDROME-EXTRACTION CIRCUIT IMPLEMENTS THE MEMORY, AT EVERY BLOCK COUNT.**

  `CSSCode.syndrome_circuit_implements_code` says that the stabilizer-measurement circuit of a
  well-shaped code yields a genuine stabilizer code — a pairwise-commuting generating set of the
  right width — exactly when the CSS condition holds.  It was proved parametrically and never
  instantiated at the composite memory a Shor register actually uses.

  This module closes that.  `valid` is preserved by `CSSCode.directSum` (`directSum_valid`, which
  already existed), hence by an `m`-fold block sum by induction, so the `m`-block `lp15` memory is
  a valid CSS code at EVERY `m` — and therefore its syndrome-extraction circuit measures exactly
  its stabilizers, at every `m`.  Nothing here evaluates a 315-qubit code.

  With `EncBasisDirectSum` (the basis) and this (the checks), both halves of the memory are
  verified at Shor scale by preservation rather than computation.

  ## ⚠ SCOPE

  This is the CIRCUIT-IMPLEMENTS-THE-CODE statement: the extracted operators are the code's
  stabilizers.  Decoder accuracy, fault tolerance and the `d ≤ 2` limit of `lp15` are untouched —
  see `VanillaShorLP15Corrected`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.EncBasisDirectSum
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.SE

open FormalRV.Framework.PPMOp
open FormalRV.QEC
open FormalRV.QEC.Codes.LP.Basis
open FormalRV.QEC.Semantics.DS

/-! ## §1. ★ VALIDITY IS PRESERVED BY THE BLOCK SUM. -/

/-- The empty code is valid — the base of the induction. -/
theorem replicateSum_zero_valid (c : CSSCode) :
    (CSSCode.replicateSum 0 c).valid = true := by
  show (⟨0, [], []⟩ : CSSCode).valid = true
  decide

/-- **★★ VALIDITY AT EVERY BLOCK COUNT**, by induction on the constructor.  `directSum_valid`
already existed; this is the `m`-fold consequence nobody had taken. -/
theorem replicateSum_valid (c : CSSCode) (h : c.valid = true) :
    ∀ m : Nat, (CSSCode.replicateSum m c).valid = true
  | 0 => replicateSum_zero_valid c
  | m + 1 => CSSCode.directSum_valid c _ h (replicateSum_valid c h m)

/-! ## §2. ★★★ THE SYNDROME CIRCUIT OF THE `m`-BLOCK MEMORY. -/

/-- `lp15` is a valid CSS code. -/
theorem lp15_valid : lp15.valid = true := by decide

/-- **★★ THE `m`-BLOCK MEMORY IS A VALID CSS CODE**, at every `m` — derived, not checked. -/
theorem lpShorCode_valid (m : Nat) : (lpShorCode m).valid = true :=
  replicateSum_valid lp15 lp15_valid m

/-- **★★★ ITS SYNDROME-EXTRACTION CIRCUIT IMPLEMENTS IT.**  The operators the extraction circuit
measures form a genuine stabilizer code of the right width — at every block count, so at the
21-block Shor memory in particular. -/
theorem lpShor_syndrome_circuit_implements_code (m : Nat) :
    StabilizerState.valid (lpShorCode m).toStabilizers (lpShorCode m).n = true := by
  have hv := lpShorCode_valid m
  rw [CSSCode.valid, Bool.and_eq_true] at hv
  exact (CSSCode.syndrome_circuit_implements_code (lpShorCode m) hv.1).mpr hv.2

/-- **★ THE COMPLETE MEMORY OBLIGATION, AT SHOR SCALE.**  Checks and basis, both by preservation:
the code is valid, its extraction circuit implements it, the encoding basis is well formed and
dual, and the two are compatible. -/
theorem shor_memory_verified :
    (lpShorCode 21).valid = true
    ∧ StabilizerState.valid (lpShorCode 21).toStabilizers (lpShorCode 21).n = true
    ∧ (lpShorBasis 21).Wf (21 * 15) (21 * 3)
    ∧ Semantics.Sim.Compat (lpShorCode 21) (lpShorBasis 21) :=
  ⟨lpShorCode_valid 21, lpShor_syndrome_circuit_implements_code 21,
   lpShor_wf 21, lpShor_compat 21⟩

/-! ## §3. ★ NON-VACUITY.

`StabilizerState.valid` on an EMPTY generating set is vacuously `true`, so the theorem above would
say nothing if the composite had no checks.  It has 12 per block. -/

/-- **★ THE EXTRACTION CIRCUIT IS NOT EMPTY**, and grows with the block count. -/
theorem syndrome_circuit_is_not_empty :
    (lpShorCode 1).toStabilizers.length = 12
    ∧ (lpShorCode 2).toStabilizers.length = 24
    ∧ (lpShorCode 0).toStabilizers.length = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★ AND THE CSS CONDITION IS LOAD-BEARING.**  Swapping one block's `H_Z` for a row that
breaks orthogonality makes the extraction circuit fail to be a stabilizer code — so §2 is
reporting a real property, not a tautology of `valid`. -/
def lpBad : CSSCode := ⟨lp15.n, lp15.hx, [List.replicate 15 true]⟩

theorem broken_code_fails_the_circuit :
    lpBad.css_condition = false
    ∧ StabilizerState.valid lpBad.toStabilizers lpBad.n = false := by
  refine ⟨by decide, by decide⟩

/-! ## §4. THE GATE. -/

#verify_clean replicateSum_zero_valid
#verify_clean replicateSum_valid
#verify_clean lp15_valid
#verify_clean lpShorCode_valid
#verify_clean lpShor_syndrome_circuit_implements_code
#verify_clean shor_memory_verified
#verify_clean syndrome_circuit_is_not_empty
#verify_clean broken_code_fails_the_circuit

end FormalRV.QEC.Semantics.SE
