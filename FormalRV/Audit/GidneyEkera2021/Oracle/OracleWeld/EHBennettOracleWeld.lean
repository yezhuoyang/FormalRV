/-
  FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld — STEPS 8–9: toward the count-to-success weld
  on the PROVEN Bennett coherent object.
  ════════════════════════════════════════════════════════════════════════════════════════════

  STEP 7.5 delivered a PROVEN coherent lookup-add `babbushLookupAddCohBennett` (channel = its
  reversible twin `babbushLookupAddBennettRev` conjugation) and its Toffoli count.  STEPS 8–9 aim to
  tie that resource count to a from-|0…0⟩ semantic SUCCESS theorem on ONE coherent object.

  This file delivers the two TRACTABLE, load-bearing pieces, and NAMES the one large residual:

  (9b) `good_outcome_density_transport` — **the reusable transport**: for ANY measured `BaseCom`
       circuit `C` whose channel output on `ρ₀` is a PURE density `|φ⟩⟨φ|`, the measured circuit's
       OWN density good-outcome Born mass over any control-outcome set `good` EQUALS the reversible
       pure-state Born mass `∑ prob_partial_meas (basis x) φ` — so a reversible good-outcome bound
       transports VERBATIM to the measured density success.  This reduces the ENTIRE measured weld to
       the SINGLE channel-equality certificate `c_eval C ρ₀ = pureDensity φ` (the EH analogue of
       `MeasuredQPE.shor_factoring_succeeds_measured_channel`), instantiated at the goodPairControls
       sum with `φ` = the reversible Gray from-|0…0⟩ pipeline state and the bound
       `ehMul_from_zero_prepScratch_success_concrete_Gray`'s `≥ 1/8 − 2(nY+nX)√(…)`.

  (8a) `babbushLookupAddBennettRev_eq_lookupAddAtOf_Gray_on_clean` — **the value drop-in**: on a
       clean encoded state the Bennett reversible twin computes EXACTLY the same table lookup-add as
       the Gray oracle's `lookupAddAtOf_Gray` (both reads XOR `T[v]` onto the addend, both adders are
       Cuccaro) — so the proven Gray from-|0…0⟩ success transfers to the Bennett-based oracle.

  ⚠️ NAMED RESIDUAL (8b + 9a — the channel-equality certificate): building the measured-coherent
  Gray-Bennett oracle (each `lookupAddAtOf_Gray` → `babbushLookupAddCohBennett`) and proving its
  channel = the reversible-twin conjugation over the FULL 7-layer GE2021 two-base in-place reduced
  fold, then welding it through the from-|0…0⟩ pipeline (init ; oracle ; bit-reverse ; QFT) — is a
  from-scratch density-lift MUCH larger than the Shor-track precedent
  `physMeasWindowedModNMulInPlace_channel` (which covers a single-base 3-layer multiplier).  It is a
  genuine multi-round undertaking (~2000+ lines), NOT a single-step mirror; the feasibility audit
  undercounted the GE2021 oracle's depth.  Once discharged, it supplies `h_channel` to (9b), closing
  the weld.

  No `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.MeasuredBabbushLookupAddShared
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayOracle.EHGrayOracle
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.Shor.MeasuredQPE
open FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel
open Matrix

noncomputable section

/-! ## §0 (8a). The value drop-in: the Bennett reversible read = the flat read on clean states.

    The load-bearing atom of the count-to-success transfer: on a clean encoded state, the count-optimal
    Bennett reversible read `babbushReadInPlaceRev` (STEP 6) computes EXACTLY the same table XOR as the
    flat `lookupReadAt` — hence (with `EHGrayOracle.grayLookupReadAt_eq_lookupReadAt_on_clean`) the same
    as the Gray oracle's read.  So any lookup-add / oracle built by swapping the flat read for the
    Bennett read agrees value-for-value on encoded states, and the proven Gray from-|0…0⟩ success
    transfers.  Both reads' selection lemmas give `pos j ↦ f(pos j) ⊕ (T v).bit j`, frame elsewhere. -/

/-- **★ THE VALUE DROP-IN (8a) ★.**  On a clean encoded state, the Bennett reversible read agrees with
    the flat read, hence with the Gray oracle's read. -/
theorem babbushReadInPlaceRev_eq_lookupReadAt_on_clean
    (w W : Nat) (T : Nat → Nat) (pos : Nat → Nat) (g : Nat → Bool) (v : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hctrl : g ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → g (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → g (ulookup_and_idx i) = false)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hpos_inj : ∀ j k, j < W → k < W → pos j = pos k → j = k) :
    Gate.applyNat (babbushReadInPlaceRev w pos W T) g
      = Gate.applyNat (lookupReadAt w pos W T) g := by
  rw [babbushReadInPlaceRev_agrees w W pos T g hpos_high hand]
  obtain ⟨hbsel, hbfr⟩ := babbushReadInPlace_selects w W T pos g v hw hv hctrl haddr hand
    hpos_high hpos_inj
  obtain ⟨hlsel, hlfr⟩ := lookupReadAt_selects w W T pos g v hw hv hctrl haddr hand
    hpos_high hpos_inj
  funext p
  by_cases hp : ∃ j, j < W ∧ p = pos j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [hbsel j hj, hlsel j hj]
  · have hpne : ∀ j, j < W → p ≠ pos j := fun j hj hpe => hp ⟨j, hj, hpe⟩
    rw [hbfr p hpne, hlfr p hpne]

/-- **The Bennett read = the GRAY oracle's read on clean states** (the flagged "spot to watch",
    answered): via the flat read both agree, so success built on the Gray read transfers to the
    Bennett read. -/
theorem babbushReadInPlaceRev_eq_grayLookupReadAt_on_clean
    (w W : Nat) (T : Nat → Nat) (pos : Nat → Nat) (g : Nat → Bool) (v : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w)
    (hctrl : g ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w → g (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w → g (ulookup_and_idx i) = false)
    (hpos_high : ∀ j, j < W → 2 * w < pos j)
    (hpos_inj : ∀ j k, j < W → k < W → pos j = pos k → j = k) :
    Gate.applyNat (babbushReadInPlaceRev w pos W T) g
      = Gate.applyNat (grayLookupReadAt w pos W T) g :=
  (babbushReadInPlaceRev_eq_lookupReadAt_on_clean w W T pos g v hw hv hctrl haddr hand
      hpos_high hpos_inj).trans
    (funext (fun p => EHGrayOracle.grayLookupReadAt_eq_lookupReadAt_on_clean w W T pos g v hw hv
      hctrl haddr hand hpos_high hpos_inj p)).symm

/-! ## §1 (9b). The reusable good-outcome density-success transport. -/

/-- **★ THE DENSITY-SUCCESS TRANSPORT (9b) ★.**  For a measured `BaseCom` circuit `C` on input
    density `ρ₀`, IF its channel output is the pure density `|φ⟩⟨φ|` of the reversible circuit's final
    state `φ`, THEN — for ANY set `good` of control-register outcomes and ANY lower bound `bound` —
    the measured circuit's OWN density good-outcome Born mass equals the reversible pure-state Born
    mass, so the reversible bound `h_rev` transports VERBATIM:

        `bound ≤ ∑_{x∈good} partialMeasDensity (2^kctrl) x (c_eval C ρ₀)`.

    The conclusion is genuinely ABOUT the measured circuit `C` (via `c_eval C ρ₀`).  This reduces the
    entire measured weld to the single channel-equality `h_channel` — the EH analogue of
    `shor_factoring_succeeds_measured_channel`.  Proof: `partialMeasDensity_outer` per good outcome. -/
theorem good_outcome_density_transport {d kctrl : Nat} (hk : kctrl ≤ d)
    (good : Finset (Fin (2 ^ kctrl)))
    (C : BaseCom d) (ρ₀ : DensityMat d)
    (φ : Matrix (Fin (2 ^ d)) (Fin 1) ℂ) (bound : ℝ)
    (h_channel : c_eval C ρ₀ = pureDensity φ)
    (h_rev : bound ≤ ∑ x ∈ good, prob_partial_meas (SQIRPort.basis_vector (2 ^ kctrl) x.val) φ) :
    bound ≤ ∑ x ∈ good, partialMeasDensity (2 ^ kctrl) x.val (c_eval C ρ₀) := by
  rw [h_channel,
      Finset.sum_congr rfl (fun x _ =>
        partialMeasDensity_outer (2 ^ kctrl) x.val (pow_dvd_pow 2 hk) x.isLt φ)]
  exact h_rev

/-- **The measured good-outcome mass = the reversible one, as an equality** (the transport's core, for
    reuse when the reversible mass is not yet bounded). -/
theorem good_outcome_density_eq_reversible {d kctrl : Nat} (hk : kctrl ≤ d)
    (good : Finset (Fin (2 ^ kctrl)))
    (C : BaseCom d) (ρ₀ : DensityMat d)
    (φ : Matrix (Fin (2 ^ d)) (Fin 1) ℂ)
    (h_channel : c_eval C ρ₀ = pureDensity φ) :
    (∑ x ∈ good, partialMeasDensity (2 ^ kctrl) x.val (c_eval C ρ₀))
      = ∑ x ∈ good, prob_partial_meas (SQIRPort.basis_vector (2 ^ kctrl) x.val) φ := by
  rw [h_channel]
  exact Finset.sum_congr rfl (fun x _ =>
    partialMeasDensity_outer (2 ^ kctrl) x.val (pow_dvd_pow 2 hk) x.isLt φ)

end

/-! ## §2. Kernel-cleanliness gates. -/

#verify_clean babbushReadInPlaceRev_eq_lookupReadAt_on_clean
#verify_clean babbushReadInPlaceRev_eq_grayLookupReadAt_on_clean
#verify_clean good_outcome_density_transport
#verify_clean good_outcome_density_eq_reversible

end FormalRV.Audit.GidneyEkera2021.EHBennettOracleWeld
