/-
  FormalRV.Audit.GidneyEkera2021.EHMulStep — Deliverables C + D (this round): the MULTIPLICATIVE
  in-place step, and the PRECISE BLOCKER for the addressed (coherent) modexp oracle.

  ★ THE PIVOT (round 25 refuted the additive fold).  The GE2021 modexp oracle carries a MULTIPLICATIVE
  residue `R (k+1) e = (R k e · a_k) % N`, `a_k = (gSchedule k)^(window wE e k)`, and (Deliverable E,
  `ExpWindowPassReduced.mulResidue_eq_modpow`) `R numExpWin e = g^e % N`.  Its one-window step is
  `acc ↦ (acc · a_k) % N` (in place).

  ★ Deliverable C — IDENTIFY the syntactic in-place multiplicative step.  `InPlaceMulDataAt.inPlaceMulDataAt
  w bits N numWin c cinv` is a REAL reversible in-place modular multiply: on an `encodeDataZeroAnc` data
  band carrying `x < N`, its `Gate.applyNat` action leaves the band carrying `(c · x) % N`, scratch clean,
  well-typed (`InPlaceMulDataAt.inPlaceMulDataAt_apply`), for a CLASSICAL multiplier `c` with inverse
  `cinv` (`c·cinv ≡ 1`).  `inPlaceMulDataAt_realizes_mulStep` below instantiates `c := a_k` and shows the
  band realises EXACTLY the `mulResidue` step `x ↦ (x · a_k) % N` — the actual `Gate`, not a shadow state.

  ★ Deliverable D — the PRECISE BLOCKER (theorem-shaped).  The two ingredients the modexp oracle needs are
  each present but NOT combined in any single syntactic gate:
    (i)  `ExpWindowPassReduced.ehWindowPassReduced` reads the exponent window k COHERENTLY as address bits
         (`expWindowStepOf` copies the exponent register into the lookup address) — but its branch action is
         an ADD `r ↦ (r + a_k·y) % N` (out-of-place lookup-add), NOT a multiply
         (`ehWindowPassReduced_on_cosetBandState_R`; round-25 `additive_ne_multiplicative_witness` shows
         `1+∑ ≠ ∏`).
    (ii) `inPlaceMulDataAt` (here) is an in-place MULTIPLY `x ↦ (c·x)%N` — but `c` is a CLASSICAL PARAMETER;
         the gate's footprint has NO exponent register, so `c` is NOT selected by any exponent window.
  The MISSING primitive is an ADDRESSED (control/QROM) in-place modular multiply: one gate that reads the
  exponent window as address bits to select the multiplier `a_k` AND multiplies the accumulator in place by
  it.  That gate does not yet exist in the repository — building it (QROM-load the multiplier addressed by
  the exponent window; controlled in-place multiply by the loaded value; uncompute the load) is the next
  synthesis step.  Everything downstream (the residue arithmetic `mulResidue_eq_modpow`, the per-branch
  off-bad `DataRelabelAgreeOff_R`, the summed transfer `…_summed_good_transfer_R`) is already in place to
  consume it once the addressed step lands.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.InPlaceMulDataAt
import FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulStep

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedArith (window)
open FormalRV.Audit.GidneyEkera2021.InPlaceMulDataAt
  (DataMulReady inPlaceMulDataAt inPlaceMulDataAt_apply Dmul)

/-- **★★ Deliverable C — the syntactic in-place MULTIPLICATIVE step realises the `mulResidue` step.**
    With the classical per-window multiplier `a_k = (gSchedule k)^(window w e k) % N` (and its inverse
    `cinv`), the ACTUAL gate `inPlaceMulDataAt … a_k cinv`, on an `encodeDataZeroAnc` band carrying the
    residue `r < N`, leaves the band carrying `(r · a_k) % N` — exactly one step of the multiplicative
    recurrence `ExpWindowPassReduced.mulResidue` (Deliverable E).  Well-typed, so `uc_eval`-liftable.
    ⚠ `a_k` is a CLASSICAL argument here (see the file header / Deliverable D blocker). -/
theorem inPlaceMulDataAt_realizes_mulStep
    (w bits N numWin k e r cinv anc : Nat) (gSchedule : ℕ → ℕ) (f : Nat → Bool)
    (hw : 0 < w) (hbits : 0 < bits) (hbw : numWin * w = bits)
    (hN_pos : 0 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hr : r < N)
    (hcinv : cinv < N)
    (hinv : (gSchedule k) ^ window w e k % N * cinv % N = 1)
    (hf : DataMulReady w bits anc r f) :
    (∀ j, j < bits →
        Gate.applyNat
            (inPlaceMulDataAt w bits N numWin ((gSchedule k) ^ window w e k % N) cinv) f j
          = encodeDataZeroAnc bits anc ((r * (gSchedule k) ^ window w e k) % N) j)
      ∧ Gate.WellTyped (Dmul w bits)
          (inPlaceMulDataAt w bits N numWin ((gSchedule k) ^ window w e k % N) cinv) := by
  have hap := inPlaceMulDataAt_apply w bits N numWin ((gSchedule k) ^ window w e k % N) cinv anc r f
    hw hbits hbw hN_pos hN2 hr hcinv hinv hf
  have harith : (gSchedule k) ^ window w e k % N * r % N
      = r * (gSchedule k) ^ window w e k % N := by
    rw [Nat.mul_comm ((gSchedule k) ^ window w e k % N) r, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  exact ⟨fun j hj => by rw [hap.1 j hj, harith], hap.2.2.2.2⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulStep.inPlaceMulDataAt_realizes_mulStep

end FormalRV.Audit.GidneyEkera2021.EHMulStep
