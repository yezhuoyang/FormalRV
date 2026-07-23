/-
  FormalRV.Shor.Resource.PhysBaseComTCount — the Shor-layer reduction of the shared
  faithful `BaseCom` literal-T count (`FormalRV.Resource.comTGateCount`) to the
  per-stage sum, TIED TO THE MEASURED-QPE CIRCUIT SHAPE.
  ════════════════════════════════════════════════════════════════════════════════════════════

  WHAT THIS ADDS.  `FormalRV.Resource.BaseComTCount` supplies the SHARED, paper-agnostic,
  faithful literal-T counter `comTGateCount : BaseCom dim → Nat` (leaf =
  `FormalRV.Framework.tGateCount`, the honest count of `U_T`/`U_TDAG` = `±π/4` `Rz` nodes),
  together with the generic fold laws `comTGateCount_foldl_useq_acc` and
  `sum_map_range_eq_finset_sum`.  This file is the SHOR-LAYER instantiation that reduces that
  shared count on the NAMED measured-QPE circuit skeleton
    `MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m anc stageAt`
  to `(∑_{j<m} per-stage T) + (QFTinv literal-T)`, and proves the `+m` wire relabel `shiftCom`
  is charge-0.  It is the literal-T analogue of `FormalRV.Shor.ComToffoliCount`'s §3/§5/§6
  (Toffoli/`app3`) reduction, obtained by swapping the leaf counter `ucomToffoli → tGateCount`
  and `comToffoli → comTGateCount` and REUSING File A's two generic fold laws (never re-proved).

  THE HONEST DECOMPOSITION (and where it differs from the Toffoli count).
    `comTGateCount (measuredQPE_var_lsb_from_stageAt m anc stageAt)`
      = `tGateCount (npar_H m)` + `(∑_{j<m} comTGateCount (stageAt j))` + `tGateCount (QFTinv m)`.
    The measured-QPE skeleton is `embedU (npar_H m) ; controlledPowersMeasAt … ; embedU (QFTinv m)`.

  HONEST SOUNDNESS BOUNDARY.
  (a) `npar_H` VANISHES, `QFTinv` DOES NOT.  The Hadamard prefix `npar_H m` is a column of
      `app1 U_H` nodes (`U_H = R (π/2) 0 π`), which is syntactically neither `U_T = R 0 0 (π/4)`
      nor `U_TDAG = R 0 0 (-(π/4))` — so `tGateCount (npar_H m) = 0` (Clifford prefix, genuinely
      0 T).  ⚠ BUT UNLIKE THE TOFFOLI COUNT, the inverse-QFT layer `QFTinv m` carries genuine
      `Rz(±π/4)` = LITERAL `U_T`/`U_TDAG` rotations in its controlled-phase ladder, so its
      literal-T count is NONZERO in general.  We therefore RETAIN the `tGateCount (QFTinv m)`
      term verbatim (theorems (5)/(6) below) — we do NOT simplify it away.  (Contrast
      `ComToffoliCount.comToffoli_measuredQPE_eq_stage_sum`, where BOTH wrappers are `app3`-free
      so BOTH drop to 0.)
  (b) `shiftCom` CHARGE-0 IS A COMPILE-TIME WIRE RELABEL, NOT A PHYSICAL SWAP.  `shiftCom m` (and
      `shiftUCom m`) only relabel wire indices (`app1 u q → app1 u (m+q)`, `meas q → meas (m+q)`,
      …), an embedding onto the high `dim` wires that is the IDENTITY on the new `m` wires — no
      gate is added.  So charging it 0 T is honest.  It is NOT a physical SWAP network (which
      WOULD carry a nonzero gate cost); no routing/relabel-as-SWAP cost is claimed here.
  (c) `comTGateCount_meas = sum of BOTH branches` IS A STATIC PROGRAM-SIZE COUNT.  A measurement
      node's two continuation branches are BOTH counted (File A's `comTGateCount_meas`).  This is
      the static literal-T size of the PROGRAM TEXT; an EXECUTED single-branch runtime cost is a
      different (and for a measured circuit, generally cost-ASYMMETRIC) metric and is NOT claimed
      here — this file counts program size, not a per-shot executed trace.

  GENERIC / PAPER-AGNOSTIC.  Nothing here mentions a concrete paper stage; a paper-audit file
  instantiates `stageAt` at its concrete measured stage (as `ComToffoliCount.lean` instantiates
  its Toffoli reduction on the final physical Shor stage).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean` —
  axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Resource.BaseComTCount
import FormalRV.Shor.ShiftBaseCom
import FormalRV.Shor.MeasuredQPECircuit
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo
open FormalRV.Resource

/-! ## §1. Shift-invariance of the literal-T count.

    The physical stage runs the base-0 sub-circuit at wire offset `+m` via `ShiftBaseCom.shiftCom`.
    `shiftUCom` / `shiftCom` only relabel wire indices (`app1 u q → app1 u (m+q)`, etc.), preserving
    the constructor structure AND the gate `u` at each node exactly.  Since `tGateCount` on an
    `app1 u _` node depends ONLY on `u` (not the wire), the literal-T count is invariant. -/

/-- `tGateCount` is invariant under the `+m` wire relabel `shiftUCom` (structure- and
    gate-preserving; the app1/app2/app3 cases are `rfl` because `tGateCount` ignores wire
    indices — even simpler than the app3-counting `ucomToffoli`). -/
theorem tGateCount_shiftUCom (m : Nat) {dim : Nat} (u : BaseUCom dim) :
    FormalRV.Framework.tGateCount (ShiftBaseCom.shiftUCom m u)
      = FormalRV.Framework.tGateCount u := by
  induction u with
  | seq a b iha ihb =>
      show FormalRV.Framework.tGateCount
            (UCom.seq (ShiftBaseCom.shiftUCom m a) (ShiftBaseCom.shiftUCom m b))
             = FormalRV.Framework.tGateCount (UCom.seq a b)
      show FormalRV.Framework.tGateCount (ShiftBaseCom.shiftUCom m a)
            + FormalRV.Framework.tGateCount (ShiftBaseCom.shiftUCom m b)
             = FormalRV.Framework.tGateCount a + FormalRV.Framework.tGateCount b
      rw [iha, ihb]
  | app1 u q => rfl
  | app2 u a b => rfl
  | app3 u a b c => rfl

/-- **★ Shift-invariance of the `BaseCom` literal-T count.** The `+m` wire shift `shiftCom` only
    relabels wire indices (an embedding onto the high `dim` wires, IDENTITY on the new `m` wires),
    so `comTGateCount (shiftCom m C) = comTGateCount C`.  This is the honest (5) layout-relabel =
    charge-0 result: `shiftCom` is a COMPILE-TIME WIRE RELABEL, NOT a physical SWAP network, so no
    gate is added and charging it 0 literal-T is faithful. -/
theorem comTGateCount_shiftCom (m : Nat) {dim : Nat} (C : BaseCom dim) :
    comTGateCount (ShiftBaseCom.shiftCom m C) = comTGateCount C := by
  induction C with
  | cskip => rfl
  | embedU u =>
      show comTGateCount (Com.embedU (ShiftBaseCom.shiftUCom m u)) = comTGateCount (Com.embedU u)
      rw [comTGateCount_embedU, comTGateCount_embedU, tGateCount_shiftUCom]
  | useq a b iha ihb =>
      show comTGateCount (Com.useq (ShiftBaseCom.shiftCom m a) (ShiftBaseCom.shiftCom m b))
             = comTGateCount (Com.useq a b)
      rw [comTGateCount_useq, comTGateCount_useq, iha, ihb]
  | meas q a b iha ihb =>
      show comTGateCount
            (Com.meas (m + q) (ShiftBaseCom.shiftCom m a) (ShiftBaseCom.shiftCom m b))
             = comTGateCount (Com.meas q a b)
      rw [comTGateCount_meas, comTGateCount_meas, iha, ihb]

/-! ## §2. The Hadamard prefix `npar_H` is literal-T-free (but NOT the QFT — see the docstring).

    `npar_H m` is a column of Hadamards (`app1 U_H`), and `U_H = R (π/2) 0 π` is syntactically
    distinct from `U_T = R 0 0 (π/4)` and `U_TDAG = R 0 0 (-(π/4))` on the FIRST angle
    (`π/2 ≠ 0`), so each `app1 U_H` node scores 0.  The inverse-QFT layer `QFTinv m` is NOT
    included here: it carries genuine `Rz(±π/4)` = literal `U_T`/`U_TDAG` rotations, hence a
    NONZERO literal-T count that is RETAINED downstream. -/

/-- `U_H = R (π/2) 0 π ≠ U_T = R 0 0 (π/4)` — distinguished by the FIRST angle (`π/2 ≠ 0`).
    A 2-line copy of the `U_H_ne_U_T` pattern from `Core/GidneyAND.lean`. -/
theorem U_H_ne_U_T : (U_H : BaseUnitary 1) ≠ U_T := by
  rw [U_H, U_T]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

/-- `U_H = R (π/2) 0 π ≠ U_TDAG = R 0 0 (-(π/4))` — distinguished by the FIRST angle (`π/2 ≠ 0`). -/
theorem U_H_ne_U_TDAG : (U_H : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_H, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

/-- **The Hadamard column `npar_H m` has literal-T count `0`.** Each `app1 U_H` node fires the
    `if u = U_T ∨ u = U_TDAG` guard on `U_H`, which is `false` by `U_H_ne_U_T`/`U_H_ne_U_TDAG`.
    (Copies `ComToffoliCount.ucomToffoli_npar_H`'s induction, discharging the app1 leaf via the
    distinctness facts instead of `rfl`.) -/
theorem tGateCount_npar_H_eq_zero (dim m : Nat) :
    FormalRV.Framework.tGateCount (BaseUCom.npar_H m : BaseUCom dim) = 0 := by
  induction m with
  | zero =>
      simp only [BaseUCom.npar_H_zero, BaseUCom.SKIP, BaseUCom.ID, tGateCount,
        U_I_ne_U_T, U_I_ne_U_TDAG, or_self, if_false]
  | succ m ih =>
      rw [BaseUCom.npar_H_succ]
      show FormalRV.Framework.tGateCount (BaseUCom.npar_H m : BaseUCom dim)
            + FormalRV.Framework.tGateCount (BaseUCom.H m : BaseUCom dim) = 0
      rw [ih]
      simp only [BaseUCom.H, tGateCount, U_H_ne_U_T, U_H_ne_U_TDAG, or_self, if_false]

/-! ## §3. The controlled-power measured ladder folds to a per-stage sum.

    Reuses File A's generic fold laws `comTGateCount_foldl_useq_acc` and
    `sum_map_range_eq_finset_sum` (NOT re-proved here). -/

/-- **The controlled-power measured ladder folds to the per-stage literal-T sum.** Copies
    `ComToffoliCount.comToffoli_controlledPowersMeasAt`, using File A's foldl law +
    `sum_map_range`. -/
theorem comTGateCount_controlledPowersMeasAt (m anc : Nat) (stageAt : Nat → BaseCom (m + anc)) :
    comTGateCount (MeasuredQPECircuit.controlledPowersMeasAt m anc stageAt)
      = ∑ j ∈ Finset.range m, comTGateCount (stageAt j) := by
  unfold MeasuredQPECircuit.controlledPowersMeasAt
  rw [comTGateCount_foldl_useq_acc, comTGateCount_cskip, Nat.zero_add,
      sum_map_range_eq_finset_sum]

/-! ## §4. THE MEASURED-QPE TOP-LEVEL LITERAL-T REDUCTION. -/

/-- **★ HONEST full decomposition of the named measured-QPE circuit's literal-T count.** Unfolds
    `measuredQPE_var_lsb_from_stageAt = useq (embedU npar_H) (useq controlledPowers (embedU QFTinv))`
    and folds the ladder.  ⚠ The `tGateCount (QFTinv m)` term is RETAINED (NOT simplified to 0):
    unlike the Toffoli count, the inverse QFT contains genuine `Rz(±π/4)` = literal `U_T`/`U_TDAG`
    rotations, so this term is NONZERO. -/
theorem comTGateCount_measuredQPE_from_stageAt (m anc : Nat)
    (stageAt : Nat → BaseCom (m + anc)) :
    comTGateCount (MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m anc stageAt)
      = FormalRV.Framework.tGateCount (BaseUCom.npar_H m : BaseUCom (m + anc))
        + (∑ j ∈ Finset.range m, comTGateCount (stageAt j))
        + FormalRV.Framework.tGateCount (BaseUCom.QFTinv m : BaseUCom (m + anc)) := by
  unfold MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt
  rw [comTGateCount_useq, comTGateCount_useq, comTGateCount_embedU, comTGateCount_embedU,
      comTGateCount_controlledPowersMeasAt]
  omega

/-- **★ THE MEASURED-QPE LITERAL-T COUNT = PER-STAGE SUM + QFTinv literal-T.** From the full
    decomposition with the Clifford Hadamard prefix `tGateCount (npar_H m) = 0` substituted.
    `npar_H` is the ONLY prefix term that vanishes; the `tGateCount (QFTinv m)` term is RETAINED
    because the inverse QFT carries genuine literal `U_T`/`U_TDAG` (`Rz(±π/4)`) rotations. -/
theorem comTGateCount_measuredQPE_eq_stages_plus_qft (m anc : Nat)
    (stageAt : Nat → BaseCom (m + anc)) :
    comTGateCount (MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m anc stageAt)
      = (∑ j ∈ Finset.range m, comTGateCount (stageAt j))
        + FormalRV.Framework.tGateCount (BaseUCom.QFTinv m : BaseUCom (m + anc)) := by
  rw [comTGateCount_measuredQPE_from_stageAt, tGateCount_npar_H_eq_zero, Nat.zero_add]

/-! ## §5. Verifier gate — the headline count lemmas are axiom-clean. -/

#verify_clean FormalRV.Shor.Resource.comTGateCount_shiftCom
#verify_clean FormalRV.Shor.Resource.tGateCount_npar_H_eq_zero
#verify_clean FormalRV.Shor.Resource.comTGateCount_controlledPowersMeasAt
#verify_clean FormalRV.Shor.Resource.comTGateCount_measuredQPE_from_stageAt
#verify_clean FormalRV.Shor.Resource.comTGateCount_measuredQPE_eq_stages_plus_qft

end FormalRV.Shor.Resource
