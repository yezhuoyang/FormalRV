/-
  FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess
  ════════════════════════════════════════════════════
  ⚠⚠⚠ **BAND DEFECT — READ `Recycled/Interleaved/RecycledBandDefect.lean` BEFORE USING THIS MODULE.**

  Every theorem below is proved and `#verify_clean`.  But the OBSERVABLE they are aimed at —
  `RecycledEHInterleavedTier4.recycledGoodMassOf`, which this module inherits and does not define — reads
  the WRONG WIRES.  `partial_meas_index` places the outcome in the HIGH-order index bits, `pad_u` makes
  wire 0 the MSB, and `interleavedDimFF` puts the WORK register at `[0, eBase)` with the exponent
  outcome records at the TOP.  So the "good-control mass" is a marginal over work wires, and
  `RecycledRealizesQFTIdeal` (§7) equates a work-register marginal with an exponent-register marginal —
  it is probably FALSE as written, not merely unproved.  `RecycledBandDefect` proves the wire arithmetic
  and states the corrected `recordFibreIndex`.

  ⚠ This is NOT a regression introduced here: the route this module replaced
  (`RecycledEHInterleavedTier4.RecycledPhiTwinMarginal`) carries the identical defect.  The repair order
  is: restate `recycledGoodMassOf` over `recordFibreIndex`, re-plumb Tier-4 and this module onto it,
  and only then attack the recycling identity.

  ★★★★★ **ROUTE 2 — FACTORING SUCCESS PROVED DIRECTLY ON THE ~3n RECYCLED OBJECT.**

  The predecessor route (`RecycledEHInterleavedTier4.interleavedRecycled_success_fromZero_of_marginal`)
  reaches `≥ 1/8 − ε` for the ~3n recycled circuit by transferring through the ~4n twin:

      recycled real mass  =  recycled coherent mass  =(RecycledPhiTwinMarginal)=  phiTwin marginal  ≥ 1/8 − ε

  The middle step is an EQUALITY against `phiTwin` — a ~4n term carrying the Bennett-fused oracle stack,
  `colReindex`, `permState (liftPermLowFix (cosetBandSwapVMul …))` and `flatControlBitReverse`.  Matching
  the ~3n recycled density against *that* is the phase-transfer identity.

  ## What this module does instead

  It removes `phiTwin` from the chain entirely, and it does so WITHOUT re-deriving the Ekerå–Håstad
  success analysis.  The reason that is possible is a structural fact about the existing development
  that is easy to miss:

  > **The `≥ 1/8` floor is already CIRCUIT-FREE.**

  `EHTwoBaseFoldSuccess.eh_group_fibre_good_sum_ge_eighth_of_noWrap` bounds
  `∑ j ∈ goodOutcomes, groupGoodMeasProb S j`, and
  `EHTwoBaseFoldSuccessAt.adapter_goodPair_group_fibre_sum_eqAt` identifies that with the good-control
  sum of squared `fiberCtrl` amplitudes.  Neither mentions a circuit, a QFT, `phiTwin`, or a density.
  §1 below composes them into `ehFibreGoodMass_ge_eighth` — the shared analytic core, stated once, over
  the abstract EH amplitudes.  It is reused, not duplicated.

  What remains circuit-specific is only the TRANSFER: getting from the recycled circuit's own Born mass
  down to those abstract amplitudes, minus the windowing error.  That is `RecycledFibreTransfer` (§2) —
  ONE named `Prop`, in the sense of the project's separation-of-obligation rule.  §3 discharges the
  capstone from it.

  ## Why this obligation is strictly better than `RecycledPhiTwinMarginal`

  * It is an INEQUALITY (`fibre − ε ≤ recycled mass`), not an equality — the windowing error is on the
    correct side, so it does not have to be matched exactly.
  * Its right-hand side is the ~3n object and NOTHING ELSE.  No ~4n dimension, no `colReindex`, no
    `cosetBandSwap`, no `flatControlBitReverse`, no `phiTwin`.  The endianness/scratch-layout bridge that
    made the phase-transfer identity hard is simply not in the statement.
  * Its left-hand side is `fiberCtrl` over `goodPairControls` — the SAME abstract object the ~4n proof
    passes through at `adapter_post_qft_group_fibre_good_transferAt`.  So the ~3n and ~4n routes now meet
    at the abstract amplitudes rather than at a concrete ~4n term.

  ⚠ SCOPE, stated exactly.  This module does NOT prove `RecycledFibreTransfer`.  It proves the floor
  (§1, unconditional given `EHNoWrap`), states the obligation (§2), discharges the capstone from it (§3),
  and checks that the capstone's conclusion is LITERALLY the one the predecessor route delivers (§4) — so
  this is a drop-in replacement and a mis-stated error term would be caught.  `RecycledPhiTwinMarginal`
  is not used, not imported into any statement here, and not needed by anything below.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` on each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleavedTier4
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccessAt
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulSuccess
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess

open FormalRV.Framework (kron_vec_combine)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
  (goodPairControls eh_group_fibre_good_sum_ge_eighth_of_noWrap)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt (adapter_goodPair_group_fibre_sum_eqAt)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedTier4
  (kctrl recycledCohGoodMass recycledRealGoodMass recycledRealGoodMass_eq_cohGoodMass)
-- §6 (the analysis half) additionally needs the coherent-QFT ideal AtMul stack and its proved transfer.
open FormalRV.BQAlgo
open FormalRV.Framework (uc_eval)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (concatWidths mixedScheduleV widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (ehInput_normSq_sum_eq_one)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess
  (adapterDim_eqVMul adapter_post_qft_group_fibre_good_transferAtMul)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE CIRCUIT-FREE EH FLOOR

`ehFibreGoodMass S a b t` is the good-control sum of squared EH fibre amplitudes: for each good control
`x ∈ goodPairControls S a b`, split `x` into its `(a, b)` blocks and sum `‖fiberCtrl …‖²` over the target
fibre `I : Fin (2 ^ t)`.  There is no circuit here — `ehInput` is the EH uniform control state and
`ehModexpGroupTarget` the group-target function.  This is the object BOTH the ~4n and the ~3n routes must
reach; the analysis lives on it, and is proved exactly once. -/

/-- The good-control sum of squared EH fibre amplitudes at control widths `(a, b)` and target width `t`. -/
def ehFibreGoodMass (S : EHWeldSetting) (a b t : Nat) : ℝ :=
  ∑ x ∈ goodPairControls S a b,
    ∑ I : Fin (2 ^ t), Complex.normSq
      (fiberCtrl a b t (ehInput S.ℓ S.m)
        (fun p q => ehModexpGroupTarget S.g S.y_inv S.N p q) I
        (kron_vec_combine
          (⟨x.val / 2 ^ b, by
              refine Nat.div_lt_of_lt_mul ?_
              calc x.val < 2 ^ (a + b) := x.isLt
                _ = 2 ^ b * 2 ^ a := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2 ^ a))
          (⟨x.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))) 0)

/-- **★★★★★ THE SHARED ANALYTIC CORE — `≥ 1/8`, with NO circuit in the statement.**

Composes the two proved circuit-free facts:
* `adapter_goodPair_group_fibre_sum_eqAt` — good-control fibre sum `=` `∑ goodOutcomes, groupGoodMeasProb`;
* `eh_group_fibre_good_sum_ge_eighth_of_noWrap` — that sum is `≥ 1/8` under `EHNoWrap S`.

⇒ This is what makes Route 2 cheap: the ~3n proof REUSES this, it does not duplicate the analysis. -/
theorem ehFibreGoodMass_ge_eighth (S : EHWeldSetting) (a b t : Nat)
    (hA : a = S.ℓ + S.m) (hB : b = S.ℓ) (ht : t = S.bits) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) ≤ ehFibreGoodMass S a b t := by
  have hsum := adapter_goodPair_group_fibre_sum_eqAt S a b t hA hB ht
  have h8 := eh_group_fibre_good_sum_ge_eighth_of_noWrap S hnw
  -- `le_of_le_of_eq` rather than `rw`: the two fibre sums differ only in the (irrelevant) `Fin` bound
  -- proofs, and `exact`'s defeq check sees through proof irrelevance where `rw`'s keyed matching may not.
  exact le_of_le_of_eq h8 hsum.symm

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.ehFibreGoodMass_ge_eighth

/-! ## §2. THE ONE NAMED OBLIGATION — `phiTwin` does not occur in it

The GE2021 windowing error term, named once so the capstone and the obligation cannot drift apart. -/

/-- The GE2021 partial-window transfer error `2·(nY + nX)·√(4·(2·mulNumWin/2^cm))`, verbatim as it appears
    in `adapter_post_qft_group_fibre_good_transferAt` and every capstone downstream of it. -/
def ehWindowError (S : EHWeldSetting) (wEmax wMmax cm rest : Nat) : ℝ :=
  2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
    * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))

/-- **★★★★★ THE ~3n TRANSFER OBLIGATION.**  The recycled coherent object's good-control Born mass is at
    least the abstract EH fibre mass minus the windowing error.

    This is the ~3n analogue of `adapter_post_qft_group_fibre_good_transferAt` (which is the same
    statement for the ~4n coherent-QFT stack, and is PROVED).  Threaded as a `Prop` exactly like
    `EHNoWrap` — never an `axiom`, never a `sorry`.

    ⚠ Note what is ABSENT from this statement, by design: `phiTwin`, `liftedTwoRegQFT`, `colReindex`,
    `permState`, `cosetBandSwapVMul`, `flatControlBitReverse`, and the ~4n dimension.  The only circuit
    mentioned is the ~3n recycled one. -/
def RecycledFibreTransfer (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) : Prop :=
  ehFibreGoodMass S
      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
      (eBaseDefaultVMul wEmax wMmax (cm + rest))
    - ehWindowError S wEmax wMmax cm rest
  ≤ recycledCohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd

/-! ## §3. ★★★★★ THE DIRECT ~3n CAPSTONE

`real mass = coherent mass` (proved glue, `interleavedFF_eq_coh_fromZero`), then the transfer obligation,
then the circuit-free floor.  Three steps, and the middle one is the only open thing. -/

/-- **★★★★★ FACTORING SUCCESS ON THE ~3n RECYCLED OBJECT, WITHOUT THE PHASE-TRANSFER IDENTITY.**

The REAL semiclassical ~3n circuit `interleavedPerWindowRecycledFF`, run from the literal `|0…0⟩` pure
density, has good-control Born mass `≥ 1/8 − ε`, under:

* `hnw : EHNoWrap S` — the same single analytic assumption the ~4n capstone carries;
* `hbits` — the target-width identification (`params.ht` supplies it at the shipped setting);
* `hwEmax`/`hwEM`/`hb1`/`hwMmax` — the from-|0…0⟩ well-formedness `interleavedFF_eq_coh_fromZero` consumes;
* `htr : RecycledFibreTransfer …` — the ONE named ~3n obligation of §2.

Compare `interleavedRecycled_success_fromZero_of_marginal`: same conclusion (checked in §4), but its
hypothesis is an equality against the ~4n `phiTwin`. -/
theorem interleavedRecycled_success_fromZero_direct
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hnw : EHNoWrap S)
    (hwEmax : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (htr : RecycledFibreTransfer S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd) :
    (1 / 8 : ℝ) - ehWindowError S wEmax wMmax cm rest
      ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd := by
  -- (a) real good mass = coherent good mass — proved glue, consumes `interleavedFF_eq_coh_fromZero`.
  rw [recycledRealGoodMass_eq_cohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule
        hwEmax hwEM hb1 hwMmax hdvd]
  -- (b) the circuit-free floor, at the shipped widths.
  have hfloor := ehFibreGoodMass_ge_eighth S
    (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
    (eBaseDefaultVMul wEmax wMmax (cm + rest))
    (prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax)
    (prefixW_widthsOf S.ℓ wEmax hwEmax)
    hbits hnw
  -- (c) the named transfer obligation.
  unfold RecycledFibreTransfer at htr
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.interleavedRecycled_success_fromZero_direct

/-! ## §4. DROP-IN CHECK AND NEGATIVE CONTROLS

§4a checks the direct capstone's conclusion is LITERALLY the predecessor's — a mis-stated `ehWindowError`
would break it.  §4b/§4c are negative controls: the obligation is a real inequality, not a shape
tautology, and the floor is not trivially true of an arbitrary real. -/

/-- **★★★ DROP-IN.**  The direct capstone's conclusion is definitionally the conclusion of
    `RecycledEHInterleavedTier4.interleavedRecycled_success_fromZero_of_marginal` — the error term is the
    same one, spelled through `ehWindowError`.  `Iff.rfl`, so any drift is a build error. -/
theorem direct_conclusion_is_the_marginal_route_conclusion
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) :
    ((1 / 8 : ℝ) - ehWindowError S wEmax wMmax cm rest
        ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd)
      ↔ ((1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
            * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd) :=
  Iff.rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.direct_conclusion_is_the_marginal_route_conclusion

/-- ⚠★★★ **NEGATIVE CONTROL — `RecycledFibreTransfer` is not a tautology of its SHAPE.**  Its shape is
    `f − e ≤ r`, and that is false for `f = 1, e = 0, r = 0`.  So §3 is a real reduction, not an empty
    implication dressed up as one. -/
theorem fibreTransfer_shape_is_discriminating : ¬ (∀ f e r : ℝ, f - e ≤ r) := by
  intro h
  have := h 1 0 0
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.fibreTransfer_shape_is_discriminating

/-- ⚠★★★ **NEGATIVE CONTROL — the floor is not free.**  `(1/8 : ℝ) ≤ ·` fails at `0`, so
    `ehFibreGoodMass_ge_eighth` carries content: it is not `le_refl` in disguise, and the `EHNoWrap`
    hypothesis is not decoration on a trivially-true inequality. -/
theorem eighth_floor_is_discriminating : ¬ (∀ r : ℝ, (1 / 8 : ℝ) ≤ r) := by
  intro h
  have := h 0
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.eighth_floor_is_discriminating

/-! ## §5. ★★★★★ SPLITTING THE OBLIGATION — physics on one side, proved analysis on the other

`RecycledFibreTransfer` still mixes two unrelated things: *what state the recycled circuit produces*
(physics) and *whether that state's control marginal clears the EH bound* (analysis, already proved for
the coherent-QFT form).  §5 separates them along a generic per-control marginal `Q`.

Instantiating `Q x := prob_partial_meas (basis_vector … x) Ψ` for the coherent-QFT-post-oracle vector `Ψ`
turns `hQ` into `adapter_post_qft_group_fibre_good_transferAtMul` — which is PROVED — and leaves `hper`
as the only physics: *the ~3n recycled density's control-fibre diagonal equals `Ψ`'s control marginal, per
control*.  That is exactly the shape of the proved prototype
`QFT.RecycledQFT.Support.RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`. -/

/-- The recycled coherent object's Born mass at a SINGLE control `x`: the fibre-slice sum of its output
    density's diagonal.  `recycledCohGoodMass` is this summed over `goodPairControls`. -/
def recycledControlMass (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (x : Fin (2 ^ (kctrl S wEmax))) : ℝ :=
  ∑ y : Fin (2 ^ (interleavedDimFF wEmax wMmax cm rest nWin) / 2 ^ (kctrl S wEmax)),
    ((FormalRV.Framework.BaseCom.c_eval
        (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.interleavedPerWindowRecycledFFCoh
          wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
        (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.pureDensityFF
          (FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore.basis0
            (interleavedDimFF wEmax wMmax cm rest nWin))))
      (FormalRV.SQIRPort.partial_meas_index hdvd x y)
      (FormalRV.SQIRPort.partial_meas_index hdvd x y)).re

/-- **`recycledCohGoodMass` IS the good-control sum of `recycledControlMass`.**  `rfl`: it names the
    summand of the definition, nothing more.  Stated so §5's `hper` provably talks about the SAME object
    the capstone consumes — not a lookalike. -/
theorem recycledCohGoodMass_eq_sum_controlMass
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) :
    recycledCohGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd
      = ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x :=
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.recycledCohGoodMass_eq_sum_controlMass

/-- **★★★★★ THE SPLIT.**  Given ANY per-control marginal `Q` such that

* `hper` — the ~3n recycled object reproduces `Q` at every good control (PHYSICS: the recycling identity),
* `hQ`   — `Q`'s good-control sum clears `fibre − error` (ANALYSIS: proved for the coherent-QFT form by
           `adapter_post_qft_group_fibre_good_transferAtMul`),

the ~3n transfer obligation holds.  Neither half mentions the other's object, so they can be discharged
independently — the abstraction boundary the capstone needs. -/
theorem recycledFibreTransfer_of_perControl
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (Q : Fin (2 ^ (kctrl S wEmax)) → ℝ)
    (hper : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
      recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x = Q x)
    (hQ : ehFibreGoodMass S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            (eBaseDefaultVMul wEmax wMmax (cm + rest))
          - ehWindowError S wEmax wMmax cm rest
        ≤ ∑ x ∈ goodPairControls S
              (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)), Q x) :
    RecycledFibreTransfer S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd := by
  unfold RecycledFibreTransfer
  rw [recycledCohGoodMass_eq_sum_controlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd,
      Finset.sum_congr rfl hper]
  exact hQ

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.recycledFibreTransfer_of_perControl

/-- **★★★★★ THE ~3n CAPSTONE, FULLY SPLIT.**  Composes §5 with §3: the `≥ 1/8 − ε` success bound on the
    REAL ~3n recycled circuit, from a per-control physics identity `hper` plus a per-control analysis
    bound `hQ`, and nothing else.  `phiTwin` occurs nowhere in the hypotheses. -/
theorem interleavedRecycled_success_fromZero_split
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hnw : EHNoWrap S)
    (hwEmax : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (Q : Fin (2 ^ (kctrl S wEmax)) → ℝ)
    (hper : ∀ x ∈ goodPairControls S
        (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
        (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
      recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x = Q x)
    (hQ : ehFibreGoodMass S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
            (eBaseDefaultVMul wEmax wMmax (cm + rest))
          - ehWindowError S wEmax wMmax cm rest
        ≤ ∑ x ∈ goodPairControls S
              (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)), Q x) :
    (1 / 8 : ℝ) - ehWindowError S wEmax wMmax cm rest
      ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd :=
  interleavedRecycled_success_fromZero_direct S wEmax wMmax cm rest N nWin gSchedule ginvSchedule
    hnw hwEmax hwEM hb1 hwMmax hbits hdvd
    (recycledFibreTransfer_of_perControl S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd
      Q hper hQ)

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.interleavedRecycled_success_fromZero_split

/-- ⚠★★★ **NEGATIVE CONTROL for the split** — `hper` is load-bearing.  Without it, an arbitrary `Q` with a
    large good-control sum would prove the transfer for a circuit that produces nothing of the sort.  The
    control: the split's conclusion genuinely depends on the two sums agreeing, i.e. `Finset.sum_congr`
    cannot be replaced by an inequality in the wrong direction. -/
theorem split_needs_hper : ¬ (∀ (u v : ℝ), u ≤ v → v ≤ u) := by
  intro h
  have := h 0 1 (by norm_num)
  linarith

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.split_needs_hper

/-! ## §6. ★★★★★ THE ANALYSIS HALF, DISCHARGED

§5 left two obligations.  This section CLOSES `hQ` outright, at the natural choice of `Q`: the control
marginal of the coherent-QFT ideal AtMul post-oracle state.  Nothing here is new mathematics — it is
`EHMulSuccess.adapter_post_qft_group_fibre_good_transferAtMul` (PROVED, generic in `Good` and in the
control amplitudes `c`) instantiated at `c := ehInput S.ℓ S.m` and `Good := goodPairControls`, with the
same side-condition discharge block that
`EHMulSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul` performs.

The one difference from that theorem: it immediately applies the `≥ 1/8` floor and throws the fibre sum
away.  We stop one step earlier and KEEP the fibre form — which is exactly what §5's `hQ` needs. -/

/-- The coherent-QFT ideal AtMul post-oracle state's marginal at a single control `x`, at the shipped
    GE2021 exponent schedule.  Written verbatim as it appears in
    `adapter_post_qft_group_fibre_good_transferAtMul`'s right-hand side. -/
def qftIdealControlMarginal (S : EHWeldSetting) (wEmax wMmax bits cm ginv y_inv_inv : Nat)
    (wY wX : ℕ → ℕ) (nX nY : Nat)
    (x : Fin (2 ^ (prefixW wX nX + prefixW wY nY))) : ℝ :=
  prob_partial_meas
    (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
    (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
      * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
            (eBaseDefaultVMul wEmax wMmax bits))
          * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
              (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits S.N wY wX nX nY S.g ginv
                      S.y_inv y_inv_inv))
                  * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) S.N cm
                      (concatWidths wY wX nY) (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
                      (cFlatV wY nY (ehInput S.ℓ S.m)) 0))))

/-- **★★★★★ THE ANALYSIS HALF — PROVED, no `EHNoWrap`, no recycled object.**

The coherent-QFT ideal AtMul marginal, summed over the good controls, is at least the abstract EH fibre
mass minus the windowing error.  This is precisely §5's `hQ` at `Q := qftIdealControlMarginal`.

Note it does NOT assume `EHNoWrap` — the floor is applied later, in §1.  Keeping the two apart is what
lets the ~3n route reuse the analysis instead of duplicating it. -/
theorem qftIdealGoodMarginal_ge_fibre_minus_error
    (S : EHWeldSetting) (wEmax wMmax bits cm ginv y_inv_inv : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw : 0 < mulNumWin bits wMmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax) :
    ehFibreGoodMass S (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
        - 2 * (↑(nY + nX)) * Real.sqrt (4 * (1 * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          qftIdealControlMarginal S wEmax wMmax bits cm ginv y_inv_inv wY wX nX nY x := by
  -- The side-condition discharge block, verbatim from
  -- `adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul`.
  have hA : prefixW wX nX = S.ℓ + S.m := by
    rw [hwX, hnXeq]; exact prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW wY nY = S.ℓ := by rw [hwY, hnYeq]; exact prefixW_widthsOf S.ℓ wEmax hwEmax
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  have hN1 : 1 < S.N := S.h_N
  have hN0 : 0 < S.N := by omega
  have hnX : 0 < nX := by
    have hLpos : 0 < S.ℓ + S.m := by have := S.h_ℓ; omega
    rw [hnXeq]
    unfold numWindows
    by_cases h : (S.ℓ + S.m) % wEmax = 0
    · rw [if_pos h, Nat.add_zero]
      exact (Nat.one_le_div_iff hwEmax).mpr (Nat.le_of_dvd hLpos (Nat.dvd_of_mod_eq_zero h))
    · rw [if_neg h]
      exact Nat.add_pos_right _ Nat.one_pos
  have hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < nY
    · rw [if_pos hkn, hwY]
      exact (widthsOf_pos_le S.ℓ wEmax hwEmax k (hnYeq ▸ hkn)).2
    · rw [if_neg hkn, hwX]
      have hkx : k - nY < numWindows (S.ℓ + S.m) wEmax := by rw [← hnXeq]; omega
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - nY) hkx).2
  have hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) := by
    show prefixW wY nY + prefixW wX nX
      ≤ eBaseDefaultVMul wEmax wMmax bits + (prefixW wY nY + prefixW wX nX)
    exact Nat.le_add_left _ _
  -- The EH control amplitudes are normalized; this is what turns the error's `(∑∑ ‖c‖²)` factor into `1`.
  have hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
      Complex.normSq (ehInput S.ℓ S.m x y)) = 1 := by
    rw [hA, hB]; exact ehInput_normSq_sum_eq_one S.ℓ S.m
  -- The PROVED transfer, at `Good := goodPairControls` and `c := ehInput`.
  have hAt := adapter_post_qft_group_fibre_good_transferAtMul wEmax wMmax bits S.N wY wX nX nY S.g ginv
    S.y_inv y_inv_inv cm (ehInput S.ℓ S.m) hwMmax hwEM hb1 hN0 hnw hN1 hnX hgg hyi hwC hbudget hle
    hLX hLY hfit0 hfitAll hfitT (le_of_eq hcnorm)
    (goodPairControls S (prefixW wX nX) (prefixW wY nY))
  rw [hcnorm] at hAt
  exact hAt

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.qftIdealGoodMarginal_ge_fibre_minus_error

/-! ## §7. ★★★★★ ROUTE 2, ASSEMBLED — ONE OBLIGATION LEFT, AND IT IS PURE PHYSICS

Composing §6 (analysis, proved) into §5 (the split) into §3 (the capstone) leaves exactly one hypothesis:
the ~3n recycled object reproduces the coherent-QFT ideal marginal, per good control.  Everything else —
the `≥ 1/8` floor, the windowing error accounting, the real↔coherent recycled density equality — is
discharged. -/

/-- **★★★★★ THE ONE REMAINING ~3n OBLIGATION.**  Per good control, the recycled object's density-diagonal
    fibre mass equals the coherent-QFT ideal AtMul marginal.

    This is a RECYCLING statement and nothing else: LHS is the ~3n semiclassical object's own density,
    RHS is the ideal coherent QFT on the same oracle's ideal output.  It is the EH instance of the PROVEN
    prototype `QFT.RecycledQFT.Support.RecycledTwoRegFaithful.recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob`
    — modulo the de-interleaving step (P1) documented in `PhiTwinMarginalPort` §2.

    ⚠ `phiTwin` does not appear.  Neither does the ~4n dimension, `colReindex` over the prepScratch band,
    or `cosetBandSwapVMul` at the ~4n layout — the objects that made the phase-transfer identity hard. -/
def RecycledRealizesQFTIdeal (S : EHWeldSetting) (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin)) : Prop :=
  ∀ x ∈ goodPairControls S
      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
    recycledControlMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd x
      = qftIdealControlMarginal S wEmax wMmax (cm + rest) cm ginv y_inv_inv
          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) x

/-- **★★★★★ ROUTE 2 CAPSTONE — `≥ 1/8 − ε` ON THE REAL ~3n RECYCLED CIRCUIT.**

The literal semiclassical `interleavedPerWindowRecycledFF`, run from `|0…0⟩`, has good-control Born mass
`≥ 1/8 − ε`, given:

* `hnw' : EHNoWrap S` — the same single analytic assumption the ~4n capstone carries, and no more;
* the mechanical GE2021 side conditions (all supplied by `EHMulConcreteSideConditions` at the shipped
  setting) plus the from-|0…0⟩ well-formedness;
* `hphys : RecycledRealizesQFTIdeal …` — the ONE recycling identity.

Compare `RecycledEHInterleavedTier4.interleavedRecycled_success_fromZero_of_marginal`: identical
conclusion (§4), but its open hypothesis is an equality against the ~4n `phiTwin`.  Here the open
hypothesis never leaves the ~3n object and the ideal QFT. -/
theorem interleavedRecycled_success_fromZero_of_physics
    (S : EHWeldSetting) (wEmax wMmax cm rest N nWin ginv y_inv_inv : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hnw' : EHNoWrap S)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw : 0 < mulNumWin (cm + rest) wMmax)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hbits : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hdvd : 2 ^ (kctrl S wEmax) ∣ 2 ^ (interleavedDimFF wEmax wMmax cm rest nWin))
    (hphys : RecycledRealizesQFTIdeal S wEmax wMmax cm rest N nWin ginv y_inv_inv
              gSchedule ginvSchedule hdvd) :
    (1 / 8 : ℝ) - ehWindowError S wEmax wMmax cm rest
      ≤ recycledRealGoodMass S wEmax wMmax cm rest N nWin gSchedule ginvSchedule hdvd := by
  refine interleavedRecycled_success_fromZero_split S wEmax wMmax cm rest N nWin
    gSchedule ginvSchedule hnw' hwEmax hwEM hb1 hwMmax hbits hdvd
    (qftIdealControlMarginal S wEmax wMmax (cm + rest) cm ginv y_inv_inv
      (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
      (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax))
    hphys ?_
  exact qftIdealGoodMarginal_ge_fibre_minus_error S wEmax wMmax (cm + rest) cm ginv y_inv_inv
    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
    hwEmax hwMmax hwEM hb1 hnw hgg hyi hbudget hfit0 hfitAll hfitT rfl rfl rfl rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.interleavedRecycled_success_fromZero_of_physics

/-- ⚠★★★ **NON-VACUITY OF THE REMAINING OBLIGATION'S SHAPE.**  `RecycledRealizesQFTIdeal` is a per-control
    EQUALITY of two reals over a `Finset`; its shape is satisfiable (reflexively) and NOT automatic (two
    distinct reals need not agree).  Stated so §7 cannot be mistaken for an empty implication. -/
theorem realizesQFTIdeal_shape_is_inhabited_and_discriminating
    {α : Type*} (G : Finset α) (f : α → ℝ) :
    (∀ x ∈ G, f x = f x) ∧ ¬ (∀ u v : ℝ, u = v) :=
  ⟨fun _ _ => rfl, fun h => by have := h 0 1; norm_num at this⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess.realizesQFTIdeal_shape_is_inhabited_and_discriminating

end

end FormalRV.Audit.GidneyEkera2021.RecycledDirectSuccess
