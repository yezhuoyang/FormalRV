/-
  FormalRV.Shor.GidneyControlledStepCoherence — the REAL one-step coherence reduction for the
  controlled windowed step `cGcStep = lookup ; controlled-adder ; lookup`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  This is a Gidney-based fill-in for QianXu/CainXu's under-specified controlled multiplier (NOT a
  paper-faithful reconstruction; conservative two-lookup accounting).  The point: `cGcStep` off-diagonal
  coherence (`PhasePerfectPreserving`) REDUCES to a `PhasePerfectPreserving` obligation for the measured
  controlled Gidney adder ALONE — PROVIDED the two input branches agree on the lookup's control/address/
  AND-ancilla wires (`h_ctrl`/`h_aIdx`/`h_cIdx`).  Under that agreement the two Babbush lookups are
  discharged by `MeasuredBabbushCoherence.unaryQROMPos_MeasCompatible_of_ctrl_addr_cidx_agree` (their
  measured AND-ancillas fire with root-control ∧ address; the second Bennett lookup survives because the
  adder's `frame_ge` preserves those wires) plus `phasePerfect_of_MeasCompatible`.

  ⚠ **SCOPE OF THE LOOKUP-AGREEMENT HYPOTHESES (do NOT assume they hold for the routed-QPE prefix).**
  `h_ctrl`/`h_aIdx`/`h_cIdx` require the two branches to agree on `gcCtrl`, `gcAIdxAt` (the address =
  window of the y/WORK register) and `gcCAnc`.  This holds when the branches differ ONLY in the local
  control (the CNOT-conjugated routed-stage case).  It is EXPECTED to fail for the general routed/QPE
  prefix pairs — the work register the address reads is entangled with the phase register (each
  `control i` welds a phase bit to a work-register multiply — that entanglement IS the phase kickback),
  so distinct-phase branches SHOULD carry different work/ADDRESS values, and it is FORMALLY proved that
  ANY such address-differing pair makes the lookup NOT `MeasCompatible`
  (`MeasuredBabbushCoherence.unaryQROMPos_not_MeasCompatible_of_addr_differ`).  ⚠ That the actual QPE
  prefix supplies such pairs is an OPEN structural bridge (not yet formalized).  Regardless, the honest
  route for address-differing branches is the phase-perfect
  `MeasuredStageCoherence.measANDUncompute_outer` / `MeasuredBabbushPhys.unaryQROMPosPhys_outer_on_clean`,
  exactly like the adder.  So this theorem is a genuine LOCAL reduction, NOT a proof that the lookup
  coherence is closed for full Shor.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyControlledStep
import FormalRV.Shor.MeasuredBabbushCoherence
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledStepCoherence

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.EGateToUnitaryBridge
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyCheapControlledModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushCoherence
open FormalRV.Shor.MeasuredStageCoherence

/-- The Babbush lookup subgadget of `cGcStep` (both G1 and the Bennett G3 are this identical gate). -/
def cGcStepLookup (w bits a N numWin j : Nat) : EGate :=
  unaryQROMPos (gcAIdxAt w bits j) (gcCAnc w bits numWin) (srcA_idx (cGcLocalCtrl w bits numWin))
    (bits + 1) (biasedTableValue a N bits w j) w (gcCtrl w bits numWin) 0

/-- The measured controlled Gidney adder subgadget of `cGcStep`. -/
def cGcStepAdder (w bits N numWin : Nat) : EGate :=
  cGidneyModAddRegMeasured bits N (cGcLocalCtrl w bits numWin)

/-- `cGcStep = (lookup ; adder) ; lookup` — pure defeq unfolding. -/
theorem cGcStep_eq_lookup_adder_lookup (w bits a N numWin j : Nat) :
    cGcStep w bits a N numWin j
      = EGate.seq (EGate.seq (cGcStepLookup w bits a N numWin j) (cGcStepAdder w bits N numWin))
          (cGcStepLookup w bits a N numWin j) := rfl

/-- **★ THE cGcStep LOOKUP IS MeasCompatible FROM CTRL/ADDRESS/ANCILLA AGREEMENT ★** — instantiates the
    generic Babbush theorem at the concrete `cGcStep` maps; disjointness discharged by `omega`. -/
theorem cGcStepLookup_MeasCompatible (w n a N numWin j : Nat) (hw : 0 < w) (hj : j < numWin)
    (f₁ f₂ : Nat → Bool)
    (h_ctrl : f₁ (gcCtrl w (n + 1) numWin) = f₂ (gcCtrl w (n + 1) numWin))
    (h_aIdx : ∀ i, i < w → f₁ (gcAIdxAt w (n + 1) j i) = f₂ (gcAIdxAt w (n + 1) j i))
    (h_cIdx : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = f₂ (gcCAnc w (n + 1) numWin i)) :
    MeasCompatible (cGcStepLookup w (n + 1) a N numWin j) f₁ f₂ := by
  unfold cGcStepLookup
  have hjw : j * w + w ≤ numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
      _ ≤ numWin * w := Nat.mul_le_mul_right w hj
  have hc_inj : ∀ i i', gcCAnc w (n + 1) numWin i = gcCAnc w (n + 1) numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  exact unaryQROMPos_MeasCompatible_of_ctrl_addr_cidx_agree
    (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin) (srcA_idx (cGcLocalCtrl w (n + 1) numWin))
    (n + 1 + 1) (biasedTableValue a N (n + 1) w j) hc_inj
    w (gcCtrl w (n + 1) numWin) 0 f₁ f₂
    (by intro i i' hi; simp only [gcAIdxAt, gcCAnc]; omega)
    (by intro i jj hi hjj; simp only [gcCAnc, srcA_idx, cGcLocalCtrl, gcCtrl]; omega)
    (by intro i jj hi hjj; simp only [gcAIdxAt, srcA_idx, cGcLocalCtrl, gcCtrl]; omega)
    (by intro i hi; simp only [gcCtrl, gcCAnc]; omega)
    (by intro jj hjj; simp only [gcCtrl, srcA_idx, cGcLocalCtrl]; omega)
    h_ctrl h_aIdx h_cIdx

/-- **★ THE REAL cGcStep COHERENCE REDUCTION ★** — `PhasePerfectPreserving` of one `cGcStep` follows
    from `PhasePerfectPreserving` of the measured controlled Gidney adder ALONE (`h_adder`), on the
    post-first-lookup branches, PROVIDED the two input branches agree on the lookup's control/address/
    AND-ancilla wires (`h_ctrl`/`h_aIdx`/`h_cIdx`).  Under that PROVISO both lookups are discharged via
    the Babbush `MeasCompatible` theorem and the ONLY coherence residual is the adder; `hwtL` is routine
    well-typedness (NOT a coherence obligation).  ⚠ The proviso holds when the branches differ only in the
    local control; it is EXPECTED to fail for general routed/QPE prefix pairs (any pair carrying different
    work/ADDRESS values makes the lookup NOT MeasCompatible — formal — needing `measANDUncompute_outer`
    instead), but whether the actual QPE prefix supplies such pairs is an OPEN structural bridge (not yet
    formalized; see the module docstring).  So this is a genuine LOCAL reduction, NOT a proof that the
    lookup coherence is closed for full Shor. -/
theorem cGcStep_phasePerfect_of_adder_phasePerfect (w n a N numWin j dim : Nat)
    (hw : 0 < w) (hj : j < numWin) (f₁ f₂ : Nat → Bool)
    (hwtL : EGate.WellTypedAt dim (cGcStepLookup w (n + 1) a N numWin j))
    (h_ctrl : f₁ (gcCtrl w (n + 1) numWin) = f₂ (gcCtrl w (n + 1) numWin))
    (h_aIdx : ∀ i, i < w → f₁ (gcAIdxAt w (n + 1) j i) = f₂ (gcAIdxAt w (n + 1) j i))
    (h_cIdx : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = f₂ (gcCAnc w (n + 1) numWin i))
    (h_adder : PhasePerfectPreserving dim (cGcStepAdder w (n + 1) N numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)) :
    PhasePerfectPreserving dim (cGcStep w (n + 1) a N numWin j) f₁ f₂ := by
  rw [cGcStep_eq_lookup_adder_lookup]
  -- shared disjointness data (as in `cGcStepLookup_MeasCompatible`)
  have hjw : j * w + w ≤ numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
      _ ≤ numWin * w := Nat.mul_le_mul_right w hj
  have hc_inj : ∀ i i', gcCAnc w (n + 1) numWin i = gcCAnc w (n + 1) numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  -- the FIRST lookup is phase-perfect on `f₁, f₂`
  have ppL1 : PhasePerfectPreserving dim (cGcStepLookup w (n + 1) a N numWin j) f₁ f₂ :=
    phasePerfect_of_MeasCompatible dim _ hwtL f₁ f₂
      (cGcStepLookup_MeasCompatible w n a N numWin j hw hj f₁ f₂ h_ctrl h_aIdx h_cIdx)
  -- adder frame threshold, at each lookup wire
  have hthr_ctrl : adder_n_qubits (n + 2) + 1 ≤ gcCtrl w (n + 1) numWin := by
    simp only [gcCtrl, gcYBase, adder_n_qubits]; omega
  have hthr_aidx : ∀ i, adder_n_qubits (n + 2) + 1 ≤ gcAIdxAt w (n + 1) j i := fun i => by
    simp only [gcAIdxAt, gcYBase, adder_n_qubits]; omega
  have hthr_canc : ∀ i, adder_n_qubits (n + 2) + 1 ≤ gcCAnc w (n + 1) numWin i := fun i => by
    simp only [gcCAnc, gcYBase, adder_n_qubits]; omega
  -- lookup frame side-conditions (same omega discharges)
  have hctrl_pos : ∀ jj, jj < n + 1 + 1 →
      gcCtrl w (n + 1) numWin ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) jj := by
    intro jj hjj; simp only [gcCtrl, srcA_idx, cGcLocalCtrl]; omega
  have hctrl_cidx : ∀ i, i < w →
      gcCtrl w (n + 1) numWin ≠ gcCAnc w (n + 1) numWin i := by
    intro i hi; simp only [gcCtrl, gcCAnc]; omega
  have haidx_pos : ∀ i jj, i < w → jj < n + 1 + 1 →
      gcAIdxAt w (n + 1) j i ≠ srcA_idx (cGcLocalCtrl w (n + 1) numWin) jj := by
    intro i jj hi hjj; simp only [gcAIdxAt, srcA_idx, cGcLocalCtrl, gcCtrl]; omega
  have haidx_cidx : ∀ i i', i < w →
      gcAIdxAt w (n + 1) j i ≠ gcCAnc w (n + 1) numWin i' := by
    intro i i' hi; simp only [gcAIdxAt, gcCAnc]; omega
  -- the SECOND (Bennett) lookup is phase-perfect on the POST-adder branches; we show the branches
  -- still agree on the lookup's ctrl / address / AND-ancilla wires (ancillas both re-cleared to false)
  have post_ctrl :
      EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁) (gcCtrl w (n + 1) numWin)
        = EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂) (gcCtrl w (n + 1) numWin) := by
    simp only [cGcStepAdder, cGcStepLookup]
    rw [cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcCtrl w (n + 1) numWin) hthr_ctrl,
        cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcCtrl w (n + 1) numWin) hthr_ctrl,
        unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f₁
          (gcCtrl w (n + 1) numWin) hctrl_pos hctrl_cidx,
        unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f₂
          (gcCtrl w (n + 1) numWin) hctrl_pos hctrl_cidx]
    exact h_ctrl
  have post_aIdx : ∀ i, i < w →
      EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁) (gcAIdxAt w (n + 1) j i)
        = EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂) (gcAIdxAt w (n + 1) j i) := by
    intro i hi
    simp only [cGcStepAdder, cGcStepLookup]
    rw [cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcAIdxAt w (n + 1) j i) (hthr_aidx i),
        cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcAIdxAt w (n + 1) j i) (hthr_aidx i),
        unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f₁
          (gcAIdxAt w (n + 1) j i)
          (fun jj hjj => haidx_pos i jj hi hjj) (fun i' hi' => haidx_cidx i i' hi),
        unaryQROMPos_frame (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) w (gcCtrl w (n + 1) numWin) 0 f₂
          (gcAIdxAt w (n + 1) j i)
          (fun jj hjj => haidx_pos i jj hi hjj) (fun i' hi' => haidx_cidx i i' hi)]
    exact h_aIdx i hi
  have post_cIdx : ∀ i, i < w →
      EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁) (gcCAnc w (n + 1) numWin i)
        = EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
          (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂) (gcCAnc w (n + 1) numWin i) := by
    intro i hi
    simp only [cGcStepAdder, cGcStepLookup]
    rw [cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcCAnc w (n + 1) numWin i) (hthr_canc i),
        cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcCAnc w (n + 1) numWin i) (hthr_canc i),
        unaryQROMPos_anc_cleared (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) hc_inj w (gcCtrl w (n + 1) numWin) 0 f₁ i hi,
        unaryQROMPos_anc_cleared (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
          (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1)
          (biasedTableValue a N (n + 1) w j) hc_inj w (gcCtrl w (n + 1) numWin) 0 f₂ i hi]
  have ppL2 : PhasePerfectPreserving dim (cGcStepLookup w (n + 1) a N numWin j)
      (EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))
      (EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)) :=
    phasePerfect_of_MeasCompatible dim _ hwtL _ _
      (cGcStepLookup_MeasCompatible w n a N numWin j hw hj _ _ post_ctrl post_aIdx post_cIdx)
  exact PhasePerfectPreserving_seq dim
    (EGate.seq (cGcStepLookup w (n + 1) a N numWin j) (cGcStepAdder w (n + 1) N numWin))
    (cGcStepLookup w (n + 1) a N numWin j) f₁ f₂
    (PhasePerfectPreserving_seq dim (cGcStepLookup w (n + 1) a N numWin j)
      (cGcStepAdder w (n + 1) N numWin) f₁ f₂ ppL1 h_adder)
    ppL2

end FormalRV.Shor.GidneyControlledStepCoherence

#verify_clean FormalRV.Shor.GidneyControlledStepCoherence.cGcStep_eq_lookup_adder_lookup
#verify_clean FormalRV.Shor.GidneyControlledStepCoherence.cGcStepLookup_MeasCompatible
#verify_clean FormalRV.Shor.GidneyControlledStepCoherence.cGcStep_phasePerfect_of_adder_phasePerfect
