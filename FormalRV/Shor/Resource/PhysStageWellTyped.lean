/-
  FormalRV.Shor.Resource.PhysStageWellTyped — the OUTER-LAYER down-payment on the per-stage
  well-typedness `BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  This DOWN-PAYMENT closes the OUTER routing/shift layer of the per-stage well-typedness,
  STRUCTURALLY reducing

      `BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)`

  to the SINGLE remaining obligation

      `BaseComWellTyped (cGcMulEncodeGateControlledLocalPhys
          ((n+1) + cGcPhysAnc w (n+1)) w n a ainv N numWin ((n+1) + cGcAnc w (n+1)))`

  the DEEP physical base modular-multiplier, at the SHIFTED base width.  The routed stage is

      `routedStageAtPhys = embedU CX ; shiftCom m (cGcMulEncodeGateControlledLocalPhys …) ; embedU CX`

  so its well-typedness splits into three `useq` conjuncts:
    • the two routing-CX `embedU` leaves — CLOSED here (`Gate.WellTyped_toUCom` on the copied
      `hCXwt`, whose bounds come from `hjm : j < m` and `hcLC : cGcLocalCtrl … < …`, EXACTLY the
      bounds `GidneyRoutedStagePhys` already worked out);
    • the middle `shiftedEncodeMulPhys m … = shiftCom m (base)` — its well-typedness is REDUCED
      to that of the base circuit by the reusable SHARED lemma
      `FormalRV.Resource.baseComWellTyped_shiftCom` (built on `wellTyped_shiftUCom`), which now
      lives in the paper-agnostic Resource layer (`FormalRV.Resource.ShiftWellTyped`) — NOT here.

  WHAT REMAINS — THE DOCUMENTED BOTTLENECK.  The DEEP base-multiplier well-typedness
  `BaseComWellTyped (cGcMulEncodeGateControlledLocalPhys …)` — its measured Babbush lookups,
  `flagComparePhaseU` comparator, and measured adder (the physical measured-gadget stack) —
  remains the ~2–5 day bottleneck (the SAME wall as the per-stage RESOURCE sum), and is NOT closed
  here.  This file bottoms the OUTER layer out at precisely that single obligation.

  The REUSABLE wire-shift well-typedness transport `wellTyped_shiftUCom` /
  `baseComWellTyped_shiftCom` (the shiftCom well-typedness the framework was missing) has been
  RELOCATED to `FormalRV.Resource.ShiftWellTyped` (shared, cross-paper); the shift DEFS themselves
  live in `FormalRV.Core.ShiftBaseComCore`.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean` —
  axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Shor.GidneyRoutedStagePhys
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Resource.ShiftWellTyped
import FormalRV.Shor.Resource.PhysBaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.BQAlgo.MultiplierInstances
open FormalRV.Resource
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledInPlace
open FormalRV.Shor.GidneyControlledEncodePhys
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyRoutedStage
open FormalRV.Shor.GidneyRoutedStagePhys
open FormalRV.Shor.ShiftBaseCom

/-! ## §1. THE OUTER ROUTING/SHIFT LAYER OF THE PER-STAGE WELL-TYPEDNESS.

    The REUSABLE wire-shift well-typedness transport `wellTyped_shiftUCom` /
    `baseComWellTyped_shiftCom` now lives in the SHARED Resource layer
    (`FormalRV.Resource.ShiftWellTyped`, imported above); `open FormalRV.Resource` makes
    `baseComWellTyped_shiftCom` available unqualified here.

    `routedStageAtPhys = embedU CX ; shiftCom m (cGcMulEncodeGateControlledLocalPhys …) ; embedU CX`.
    The two routing-CX leaves are well-typed via `Gate.WellTyped_toUCom` on the copied `hCXwt`
    (bounds from `hjm` + `hcLC`, EXACTLY as in `GidneyRoutedStagePhys`); the middle shifted base
    multiplier is well-typed via §2 applied to the base-multiplier hypothesis `hbase`. -/

/-- **★ OUTER-LAYER REDUCTION OF THE ROUTED-STAGE WELL-TYPEDNESS.**  The physical routed stage
    `routedStageAtPhys m j w n a ainv N numWin` is well-typed at the physical width
    `m + ((n+1) + cGcPhysAnc w (n+1))` provided ONLY the DEEP base modular-multiplier
    `cGcMulEncodeGateControlledLocalPhys …` is well-typed (at the shifted base width
    `(n+1) + cGcPhysAnc w (n+1)`).  The outer routing CNOTs (`j < m`, local control inside the
    physical band) and the `+m` shift of the base circuit are discharged here; the base multiplier
    is the single remaining obligation `hbase`. -/
theorem baseComWellTyped_routedStageAtPhys_of_base
    (m j w n a ainv N numWin : Nat) (hjm : j < m) (hbw : numWin * w = n + 1)
    (hbase : BaseComWellTyped
      (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
        w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))) :
    BaseComWellTyped (routedStageAtPhys m j w n a ainv N numWin) := by
  -- the routing CX is well-typed at the physical width (COPIED from GidneyRoutedStagePhys)
  have hcLC : cGcLocalCtrl w (n + 1) numWin < (n + 1) + cGcPhysAnc w (n + 1) := by
    simp only [cGcLocalCtrl, gcCtrl, gcYBase, adder_n_qubits, cGcPhysAnc, cGcPhysScratch,
      cGcAnc, hbw]
    omega
  have hCXwt : Gate.WellTyped (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) :=
    ⟨by omega, by omega, by omega⟩
  -- the two routing-CX leaves are well-typed unitaries via Gate.WellTyped_toUCom
  have hCXcom : BaseComWellTyped
      (Com.embedU (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
        (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))) :=
    Gate.WellTyped_toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)) hCXwt
  -- the middle shifted base multiplier is well-typed via `FormalRV.Resource.baseComWellTyped_shiftCom`
  -- (the SHARED wire-shift transport, imported from `FormalRV.Resource.ShiftWellTyped`) applied to `hbase`
  have hshift : BaseComWellTyped (shiftedEncodeMulPhys m w n a ainv N numWin) :=
    baseComWellTyped_shiftCom m
      (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
        w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1))) hbase
  -- assemble the `useq` conjuncts
  exact ⟨hCXcom, hshift, hCXcom⟩

/-! The Cain/Xu-SPECIFIC instantiation `baseComWellTyped_cainxuStage_of_base` (unfolding
    `cainxuGidneyRoutedStageAtPhys` to `routedStageAtPhys` and applying the generic reduction above)
    lives in the AUDIT layer (`Audit/CainXu2026/PhysResourceVectorHeadline.lean`) — this Shor/Resource
    file stays paper-agnostic and does NOT import `Audit.*` (clean layering: Audit depends on Shor,
    not the reverse). -/

/-! ## §2. THE RESOURCE ANALOGUE OF THE OUTER-LAYER STAGE REDUCTION (paper-agnostic).

    The exact mirror of §1's well-typedness reduction, at the RESOURCE-VECTOR level.  The routed
    stage `routedStageAtPhys = embedU CX ; shiftCom m (base) ; embedU CX` has resource vector

        `uRVec (CX-leaf)  +  ({ comRVec (base) with ambientWidth := m + dim' }  +  uRVec (CX-leaf))`

    — the base-multiplier's `comRVec` (re-widened to the physical ambient by `shiftCom`) plus two
    routing-CX leaves (each `{ cnot := 1, gates := 1, else 0 }`).  `comRVec_useq`/`comRVec_embedU`
    unfold the `useq` skeleton; `comRVec_shiftCom` re-widens the middle base circuit.  This is the
    resource analogue of `baseComWellTyped_routedStageAtPhys_of_base` — the routed stage's resource
    vector reduces to the base multiplier + 2 routing CNOTs. -/

/-- **★ RESOURCE-VECTOR REDUCTION OF THE ROUTED STAGE.**  The physical routed stage's consolidated
    resource vector reduces to the base modular-multiplier's `comRVec` (re-widened to the ambient
    `m + ((n+1) + cGcPhysAnc w (n+1))` by the `shiftCom` relabel) plus TWO routing-CX leaves.  The
    two `uRVec (Gate.toUCom … (Gate.CX …))` terms are the routing/un-routing CNOTs; the middle
    `{ comRVec (base) with ambientWidth := … }` is the shifted base multiplier.  The `+`-association
    matches `comRVec_useq`'s (`leaf + (middle + leaf)`).  This is the RESOURCE analogue of the
    well-typedness reduction `baseComWellTyped_routedStageAtPhys_of_base`. -/
theorem comRVec_routedStageAtPhys_reduction (m j w n a ainv N numWin : Nat) :
    comRVec (routedStageAtPhys m j w n a ainv N numWin)
      = uRVec (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
            (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))
        + ({ comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
                w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))
              with ambientWidth := m + ((n + 1) + cGcPhysAnc w (n + 1)) }
          + uRVec (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
              (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))) := by
  show comRVec (Com.useq (Com.embedU (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
      (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin))))
    (Com.useq (shiftCom m (cGcMulEncodeGateControlledLocalPhys
        ((n + 1) + cGcPhysAnc w (n + 1)) w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1))))
      (Com.embedU (Gate.toUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))
        (Gate.CX j (m + cGcLocalCtrl w (n + 1) numWin)))))) = _
  -- unfold the two `useq` joins, the two routing-CX leaves, and re-widen the base via `comRVec_shiftCom`
  simp only [comRVec_useq, comRVec_embedU, comRVec_shiftCom]

/-! ## §2b. FIELD PROJECTIONS of the routed-stage resource vector.

    Each coordinate extracted so the routing overhead is explicit: the routing CXs contribute
    `t = s = h = x = idc = oneQ = 0` and `cnot = gates = 1` EACH (via `uRVec_toUCom_CX`), while the
    `shiftCom` relabel (via `comRVec_shiftCom`) preserves every time field of the base multiplier and
    only re-records the width.  So each field is `<routing overhead const> + (base multiplier).<field>`
    — the base-multiplier fields staying symbolic is the documented deep wall. -/

/-- **Stage T-field** — routing CXs carry `t = 0`, so `stage.t = (base multiplier).t`. -/
theorem comRVec_routedStageAtPhys_reduction_t (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).t
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).t := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_t, uRVec_toUCom_CX]
  omega

/-- **Stage S-field** — routing CXs carry `s = 0`, so `stage.s = (base multiplier).s`. -/
theorem comRVec_routedStageAtPhys_reduction_s (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).s
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).s := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_s, uRVec_toUCom_CX]
  omega

/-- **Stage H-field** — routing CXs carry `h = 0`, so `stage.h = (base multiplier).h`. -/
theorem comRVec_routedStageAtPhys_reduction_h (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).h
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).h := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_h, uRVec_toUCom_CX]
  omega

/-- **Stage X-field** — routing CXs carry `x = 0`, so `stage.x = (base multiplier).x`. -/
theorem comRVec_routedStageAtPhys_reduction_x (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).x
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).x := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_x, uRVec_toUCom_CX]
  omega

/-- **Stage IDC-field** — routing CXs carry `idc = 0`, so `stage.idc = (base multiplier).idc`. -/
theorem comRVec_routedStageAtPhys_reduction_idc (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).idc
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).idc := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_idc, uRVec_toUCom_CX]
  omega

/-- **Stage MEAS-field** — the two routing CXs are unitary leaves (`meas = 0`), so all measurements
    come from the base multiplier: `stage.meas = (base multiplier).meas`. -/
theorem comRVec_routedStageAtPhys_reduction_meas (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).meas
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).meas := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_meas, uRVec_toUCom_CX]
  omega

/-- **Stage CNOT-field** — TWO routing CNOTs (`uRVec_toUCom_CX` gives `cnot = 1` each), so
    `stage.cnot = 2 + (base multiplier).cnot`.  The `2` is the explicit routing overhead. -/
theorem comRVec_routedStageAtPhys_reduction_cnot (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).cnot
      = 2 + (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).cnot := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_cnot, uRVec_toUCom_CX]
  omega

/-- **Stage ONE-Q-field** — routing CXs carry `oneQ = 0`, so `stage.oneQ = (base multiplier).oneQ`. -/
theorem comRVec_routedStageAtPhys_reduction_oneQ (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).oneQ
      = (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).oneQ := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_oneQ, uRVec_toUCom_CX]
  omega

/-- **Stage GATES-field** — TWO routing CX gates (`uRVec_toUCom_CX` gives `gates = 1` each), so
    `stage.gates = 2 + (base multiplier).gates`.  The `2` is the explicit routing overhead. -/
theorem comRVec_routedStageAtPhys_reduction_gates (m j w n a ainv N numWin : Nat) :
    (comRVec (routedStageAtPhys m j w n a ainv N numWin)).gates
      = 2 + (comRVec (cGcMulEncodeGateControlledLocalPhys ((n + 1) + cGcPhysAnc w (n + 1))
          w n a ainv N numWin ((n + 1) + cGcAnc w (n + 1)))).gates := by
  rw [comRVec_routedStageAtPhys_reduction]
  simp only [RVec.add_gates, uRVec_toUCom_CX]
  omega

end FormalRV.Shor.Resource

-- ✅ ★ OUTER-LAYER reduction: routed-stage well-typedness ⇐ base-multiplier well-typedness:
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_routedStageAtPhys_of_base
-- ✅ ★ RESOURCE analogue: routed-stage resource vector reduces to base multiplier + 2 routing CNOTs:
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction
-- ✅ field projections (routing overhead explicit; base-multiplier fields symbolic — the deep wall):
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_t
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_s
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_h
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_x
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_idc
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_meas
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_cnot
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_oneQ
#verify_clean FormalRV.Shor.Resource.comRVec_routedStageAtPhys_reduction_gates
