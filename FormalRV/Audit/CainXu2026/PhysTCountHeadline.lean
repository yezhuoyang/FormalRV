/-
  FormalRV.Audit.CainXu2026.PhysTCountHeadline — the FAITHFUL literal-T count of the EXACT
  final physical Shor circuit, tied to the SAME named object as the semantic capstone.
  ════════════════════════════════════════════════════════════════════════════════════════════

  This file is INSTANTIATION-ONLY (resource-infrastructure rule): it defines no new count.  It
  applies the SHARED faithful density-IR T-counter `FormalRV.Resource.comTGateCount` (leaf =
  `Framework.tGateCount`, the literal `U_T`/`U_TDAG` node count — every physical CCX charged at 7 T
  via the verified bridge `tGateCount (Gate.toUCom g) = Gate.tcount g`) and the Shor-layer reduction
  `FormalRV.Shor.Resource.comTGateCount_measuredQPE_eq_stages_plus_qft`, to the EXACT circuit carried
  by the semantic capstone `cainxu_gidney_routed_phys_named_measuredQPE`:

      measuredQPE_var_lsb_from_stageAt m ((n+1)+cGcPhysAnc w (n+1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)

  WHAT IS PROVED (both `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):

    • `comTGateCount_cainxu_final_physical_shor` — the faithful T-count of the named physical circuit
      equals `(∑_{j<m} comTGateCount (stage j)) + tGateCount (QFTinv m)`.  The QFT term is RETAINED,
      NOT dropped: unlike a Toffoli/app3 count, the inverse QFT contains genuine `Rz(±π/4)` = literal
      `U_T`/`U_TDAG` rotations, so this summand is nonzero and honestly charged.

    • `comTGateCount_cainxu_final_physical_shor_prepared` — the SAME faithful count for the circuit
      PREFIXED BY its actual preparation wrapper `shorInitPrep` (a Clifford X-column that produces
      `Shor_initial_state` from |0…0⟩, see `FormalRV.Shor.Resource.uc_eval_shorInitPrep`): the prep
      adds 0 T (init-to-|1⟩ is Clifford), so the total is unchanged.  This is the "final semantic
      circuit PLUS its preparation wrapper has that cost" statement.

  ────────────────────────────────────────────────────────────────────────────────────────────
  HONEST SCOPE (what this is and is NOT).

    • It is a FAITHFUL counter + an EXACT-CIRCUIT reduction, NOT a single closed-form integer.  Each
      per-stage summand `comTGateCount (cainxuGidneyRoutedStageAtPhys … j)` is left SYMBOLIC; closing
      it to an integer requires opening the recursive Babbush/Cuccaro/measured-adder builders of one
      stage (incl. flagComparePhaseU's comparator Toffolis) and is a genuine open continuation.

    • The count is FAITHFUL-FOR-LITERAL-T: `tGateCount` recognizes the literal `U_T = R 0 0 (π/4)` /
      `U_TDAG` nodes (which is exactly what the CCX 7-T decomposition and the QFT ±π/4 rotations emit);
      a gadget writing π/4 via a numerically-equal-but-non-syntactic angle would be undercounted — a
      documented soundness boundary, not a bug.

    • `comTGateCount (Com.meas …)` sums BOTH continuation branches — a STATIC program-size count.  An
      EXECUTED single-branch runtime metric is a DIFFERENT quantity and is genuinely BLOCKED for this
      circuit (the measured-uncompute branches are cost-ASYMMETRIC: outcome-1 = fixup, outcome-0 =
      cskip); it is NOT claimed here.  For the literal-T count the sum is exact only because both
      branches are Clifford (0 T) here, not because of any physical balance.

    • The widths `cGcPhysAnc`/`cGcPhysScratch` are Gidney PHYSICAL fill-ins, explicitly NOT
      QianXu/CainXu paper-resource-faithful; this headline is a Gidney-based fill-in count, labelled
      as such — it counts the concrete physical `BaseCom` we actually built and proved correct.
-/
import FormalRV.Shor.Resource.PhysBaseComTCount
import FormalRV.Shor.Resource.ShorInitPrepTCount
import FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysWiring
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.Resource

/-- **★★ THE FAITHFUL LITERAL-T COUNT OF THE EXACT FINAL PHYSICAL SHOR CIRCUIT.** The `comTGateCount`
    of the SAME named circuit carried by `cainxu_gidney_routed_phys_named_measuredQPE` equals the
    per-stage faithful T-sum PLUS the retained inverse-QFT rotation-T term (`npar_H` prefix = 0 T).
    Native `BaseCom` count — never via `EGate.toffoli`; not vacuous (each physical CCX = 7 T). -/
theorem comTGateCount_cainxu_final_physical_shor (w n numWin N a m : Nat) :
    comTGateCount (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        (cainxuGidneyRoutedStageAtPhys w n numWin N a m))
      = (∑ j ∈ Finset.range m,
          comTGateCount (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
        + FormalRV.Framework.tGateCount
            (BaseUCom.QFTinv m
              : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))) :=
  comTGateCount_measuredQPE_eq_stages_plus_qft m _ _

/-- **★★ THE SAME COUNT WITH THE PREPARATION WRAPPER.** Prefixing the physical circuit by its actual
    prep column `shorInitPrep` (which produces `Shor_initial_state` from |0…0⟩ and is Clifford, 0 T)
    leaves the faithful T-count unchanged — the reviewer's "final circuit + preparation wrapper" cost. -/
theorem comTGateCount_cainxu_final_physical_shor_prepared (w n numWin N a m : Nat) :
    comTGateCount (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))
      = (∑ j ∈ Finset.range m,
          comTGateCount (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
        + FormalRV.Framework.tGateCount
            (BaseUCom.QFTinv m
              : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))) := by
  rw [comTGateCount_prepended]
  exact comTGateCount_cainxu_final_physical_shor w n numWin N a m

#verify_clean FormalRV.Audit.CainXu2026.comTGateCount_cainxu_final_physical_shor
#verify_clean FormalRV.Audit.CainXu2026.comTGateCount_cainxu_final_physical_shor_prepared

end FormalRV.Audit.CainXu2026
