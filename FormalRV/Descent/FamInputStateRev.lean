/-
  FormalRV.Descent.FamInputStateRev
  ─────────────────────────────────
  **THE FRAME REPAIR FOR RESIDUAL (b3).**

  `FamInputState.famInitState` is built from the repo's genuine
  `SQIRPort.Shor_initial_state (k+1) bits (sqir_modmult_rev_anc bits)` and discharges both of the
  bridge's input hypotheses (`nrm2 = 1`, clean-ancilla support).  But an audit found it is the
  **frame-wrong representative** for composing with `FamWidthTransport`, whose right-hand side
  applies the narrow SQIR stage to the `revPerm`-TRANSPORTED narrow block.  Measured at the toy
  tuple `(k = 1, bits = 2)`, where `realWidth = 21`:

      famInitState support index   = 2 ^ 17 = 131072
      bitReverseVal 21 (2 ^ 17)    = 8
      so the narrow SQIR operator receives a vector supported at 8, NOT at 2 ^ 17.

  In the LSB/`applyMat` frame index `8` is "wire 3 set" — the last DATA wire, the correct `|1⟩` —
  whereas `2 ^ 17` is "wire 17 set", a MULTIPLIER-ANCILLA wire.  So the bridge's LHS at
  `famInitState` runs the compiled program on a basis state with a multiplier ancilla set and the
  data register at zero, giving positive reason to expect
  `PPMSuccessFam.FamPhaseMarginalBridge … (famInitState …)` to be **FALSE**.

  This file supplies the composable representative — `shorInitRevFrame`, the bit-reversal of
  `FamInputState.shorInitReal` — and re-proves the two input hypotheses for it.  The repair is free:
  bit reversal is a BIJECTION of the index set, so it permutes the amplitude multiset and the norm
  is unchanged (`sum_comp_revFin`).

  ## Honest scope

  * This fixes the FRAME.  It does NOT prove the bridge.  Residual (b1b) is still open in its
    plumbing sense — every `FamWidthTransport` statement lives at `realWidth + famAnc`, which is not
    definitionally `famWidth`, so it still cannot be applied to a bridge-typed `ψ` (see that file's
    corrected header).  Until that width transport lands, nothing here can be composed with it
    either.
  * ⚠ I have NOT proved that `FamPhaseMarginalBridge` holds at `famInitStateRev`, nor that it fails
    at `famInitState`.  The claim here is narrower and exactly this: `famInitStateRev` is the
    representative whose `revPerm`-transported narrow block is the SQIR initial state, so it is the
    one that CAN compose; `famInitState` is not.
  * `revFin`/`bitReverseVal` are the repo's own (`DictionaryLeg.lean:116`), and
    `revFin_involutive` is what makes the reversal a bijection — reused, not reproved.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide`.
-/
import FormalRV.Descent.FamInputState
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.FamInputStateRev

open FormalRV.Framework FormalRV.Descent FormalRV.Descent.FamInputState
open FormalRV.Descent.PPMSuccessFam (famWidth realWidth_le_famWidth)
open FormalRV.Descent.Dictionary (revFin revFin_involutive)
open FormalRV.Descent.PPMBorn (nrm2)

/-! ## §1. Bit reversal is a bijection, so it is norm-free. -/

/-- **Summing along bit reversal is invariant.**  `revFin` is an involution
(`DictionaryLeg.revFin_involutive`), hence a permutation of `Fin (2^n)`. -/
theorem sum_comp_revFin {M : Type*} [AddCommMonoid M] (n : Nat) (F : Fin (2 ^ n) → M) :
    ∑ i, F (revFin n i) = ∑ i, F i :=
  Fintype.sum_equiv
    (Function.Involutive.toPerm (revFin n) (revFin_involutive n)) _ _ (fun _ => rfl)

/-! ## §2. The composable representative. -/

/-- **THE FRAME-CORRECT SQIR INITIAL STATE.**  `shorInitReal` read in the LSB/`applyMat` frame.
This is the vector whose `revPerm`-transported narrow block is `Shor_initial_state`, i.e. the one
that composes with `FamWidthTransport`'s right-hand side. -/
noncomputable def shorInitRevFrame (k bits : Nat) :
    Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) → ℂ :=
  fun i => shorInitReal k bits (revFin (FormalRV.Descent.RealOracleInstance.realWidth k bits) i)

/-- **THE FRAME REPAIR IS FREE.**  Reversal permutes the amplitude multiset. -/
theorem sum_normSq_shorInitRevFrame (k bits : Nat) :
    ∑ i, Complex.normSq (shorInitRevFrame k bits i)
      = ∑ i, Complex.normSq (shorInitReal k bits i) :=
  sum_comp_revFin _ (fun i => Complex.normSq (shorInitReal k bits i))

/-- …hence it is still a unit vector, by `FamInputState.nrm2_shorInitReal`. -/
theorem sum_normSq_shorInitRevFrame_eq_one (k bits : Nat) (hbits : 1 ≤ bits) :
    ∑ i, Complex.normSq (shorInitRevFrame k bits i) = 1 := by
  rw [sum_normSq_shorInitRevFrame]
  exact nrm2_shorInitReal k bits hbits

/-! ## §3. Padded to the bridge's register. -/

/-- The padded amplitude: the frame-correct SQIR state on the low index block, `0` on the `ctrlAnc`
ancilla block.  Same shape as `FamInputState.famInitAt`, frame-corrected narrow part. -/
noncomputable def famInitAtRev (k bits v : Nat) : ℂ :=
  if h : v < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits
  then shorInitRevFrame k bits ⟨v, h⟩ else 0

theorem famInitAtRev_of_lt (k bits v : Nat)
    (h : v < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) :
    famInitAtRev k bits v = shorInitRevFrame k bits ⟨v, h⟩ := dif_pos h

theorem famInitAtRev_of_ge (k bits v : Nat)
    (h : ¬ v < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits) :
    famInitAtRev k bits v = 0 := dif_neg h

/-- **THE COMPOSABLE INPUT STATE**, at the bridge's own register width. -/
noncomputable def famInitStateRev (k bits N a ainv : Nat) :
    Fin (2 ^ famWidth k bits N a ainv) → ℂ :=
  fun y => famInitAtRev k bits (y : Nat)

/-! ## §4. Both input hypotheses, re-proved for the frame-correct state. -/

/-- **★★★ THE UNIT-NORM HYPOTHESIS, for the frame-correct state.**  Same proof shape as
`FamInputState.nrm2_famInitState`; the only new ingredient is §2's bijection. -/
theorem nrm2_famInitStateRev (k bits N a ainv : Nat) (hbits : 1 ≤ bits) :
    nrm2 (famInitStateRev k bits N a ainv) = 1 := by
  have hle : (2 : Nat) ^ FormalRV.Descent.RealOracleInstance.realWidth k bits
      ≤ 2 ^ famWidth k bits N a ainv :=
    Nat.pow_le_pow_right (by norm_num) (realWidth_le_famWidth k bits N a ainv)
  have hsub : Finset.range (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits)
      ⊆ Finset.range (2 ^ famWidth k bits N a ainv) :=
    fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hle)
  calc nrm2 (famInitStateRev k bits N a ainv)
      = ∑ v ∈ Finset.range (2 ^ famWidth k bits N a ainv),
          Complex.normSq (famInitAtRev k bits v) :=
        Fin.sum_univ_eq_sum_range (fun v => Complex.normSq (famInitAtRev k bits v)) _
    _ = ∑ v ∈ Finset.range (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits),
          Complex.normSq (famInitAtRev k bits v) :=
        (Finset.sum_subset hsub (fun x _ hx => by
          rw [famInitAtRev_of_ge k bits x (by simpa only [Finset.mem_range] using hx)]
          simp)).symm
    _ = ∑ i : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits),
          Complex.normSq (famInitAtRev k bits (i : Nat)) :=
        (Fin.sum_univ_eq_sum_range (fun v => Complex.normSq (famInitAtRev k bits v)) _).symm
    _ = ∑ i : Fin (2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits),
          Complex.normSq (shorInitRevFrame k bits i) :=
        Finset.sum_congr rfl (fun i _ => by
          rw [famInitAtRev_of_lt k bits (i : Nat) i.isLt])
    _ = 1 := sum_normSq_shorInitRevFrame_eq_one k bits hbits

/-- **★★★ THE CLEAN-ANCILLA HYPOTHESIS, for the frame-correct state.**  Identical argument to
`FamInputState.famInitState_clean`: the support lies strictly inside the low block, so every bit at
or above `realWidth` is zero. -/
theorem famInitStateRev_clean (k bits N a ainv : Nat)
    (y : Fin (2 ^ famWidth k bits N a ainv)) (hy : famInitStateRev k bits N a ainv y ≠ 0) :
    ∀ q, FormalRV.Descent.RealOracleInstance.realWidth k bits ≤ q →
      (y : Nat).testBit q = false := by
  intro q hq
  by_cases hbit : (y : Nat).testBit q
  · exfalso
    apply hy
    have hge : ¬ (y : Nat) < 2 ^ FormalRV.Descent.RealOracleInstance.realWidth k bits := by
      intro hlt
      have := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hq))
      rw [this] at hbit
      exact Bool.noConfusion hbit
    exact famInitAtRev_of_ge k bits _ hge
  · simpa using hbit

#verify_clean FormalRV.Descent.FamInputStateRev.sum_comp_revFin
#verify_clean FormalRV.Descent.FamInputStateRev.sum_normSq_shorInitRevFrame
#verify_clean FormalRV.Descent.FamInputStateRev.sum_normSq_shorInitRevFrame_eq_one
#verify_clean FormalRV.Descent.FamInputStateRev.famInitAtRev_of_lt
#verify_clean FormalRV.Descent.FamInputStateRev.famInitAtRev_of_ge
#verify_clean FormalRV.Descent.FamInputStateRev.nrm2_famInitStateRev
#verify_clean FormalRV.Descent.FamInputStateRev.famInitStateRev_clean

end FormalRV.Descent.FamInputStateRev
