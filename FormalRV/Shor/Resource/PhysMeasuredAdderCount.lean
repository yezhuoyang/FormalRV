/-
  FormalRV.Shor.Resource.PhysMeasuredAdderCount
  ─────────────────────────────────────────────
  STRUCTURAL ALL-FIELD RESOURCE VECTOR of the measured Gidney adder core
  `gidneyAdderMeasuredPhys` (`MeasuredAdderCarryPhys`).  This turns every symbolic
  `(comRVec (gidneyAdderMeasuredPhys dim n)).F` summand appearing in the Cain/Xu
  physical-core ledger into an EXPLICIT closed formula in `n`, over the SHARED
  resource counters only: `FormalRV.Resource.comRVec` / `uRVec_toUCom` /
  `Resource.count{Toffoli,CNOT,X,I}` on the `Gate` IR.  No `EGate.tcount`, no
  private counters, no per-metric fudge.

  ── WHAT IS COUNTED ─────────────────────────────────────────────────────────────
  `gidneyAdderMeasuredPhys dim n =`
      `Com.embedU (Gate.toUCom dim (Gate.seq (gidney_adder_forward_faithful_full n)`
      `                                      (gidney_final_cx_cascade n)))`
    `; gidneyMeasFullReversePhys dim n`
  The PREFIX is the unitary `forward ; final_cx` embedded as one `Com.embedU`, so
  its `comRVec` is `uRVec (Gate.toUCom dim prefix)` — the full `uRVec_toUCom`
  Gate→RVec bridge substituting the prefix's Gate-level counts.  The SUFFIX is the
  phase-perfect measured reverse sweep, each carry `mz` realised by
  `measANDNUncompute` (pure Clifford, `.t = 0`, `.meas = 1`), plus its surrounding
  CX gates.

  ── THE HEADLINE (at width `n+2`, matching the physical adder's headline) ────────
  `comRVec (gidneyAdderMeasuredPhys dim (n + 2))` =
      t     = 7·(n+2)          (‼ ALL the T comes from the `n+2` forward Toffolis)
      s     = 0
      h     = 5·(n+2)          (= 2·(n+2) forward + 3·(n+2) measANDN fixups)
      x     = 3·(n+2)          (= 3 per measANDN fixup, `n+2` steps)
      idc   = 1                (the single `Gate.I` base of `final_cx_cascade`)
      cnot  = 14·n + 22
      oneQ  = 15·n + 31
      gates = 29·n + 53
      meas  = n+2              (one `Com.meas` per reverse step)
      ambientWidth = dim.

  Cross-check: `.t = 7·countToffoli(forward) = 7·(n+2)` matches the existing
  `tcount_gidney_adder_forward_faithful_full` (`tcount = 7·(n+2)`), but the
  `Resource.count*` here are proved DIRECTLY (no `EGate.tcount` imported into the
  count).  The wf identity `t+s+h+x+idc = oneQ` holds with equality
  (`7(n+2)+0+5(n+2)+3(n+2)+1 = 15n+31 = oneQ`).

  No `sorry`, no `admit`, no `axiom`, no `native_decide`, no `unsafe`.  Every
  headline is gated with `#verify_clean` (axioms ⊆ {propext, Classical.choice,
  Quot.sound}).
-/
import FormalRV.Shor.MeasuredAdderCarryPhys
import FormalRV.Shor.Resource.PhysLeafCounts
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Shor.Resource.PhysMeasuredAdderCount

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.Resource.PhysLeafCounts
open FormalRV.Shor.MeasuredAdderCarryPhys

/-! ## §1. GATE-LEVEL `Resource.count*` of the `forward ; final_cx` prefix.

    All by induction over the exact gate recursions
    (`RippleCarryAdderDef`): the propagation cascade `first ; interior…`, the
    faithful full forward `propagation ; last`, and the `final_cx` CX cascade.
    We prove `countToffoli` / `countCNOT` / `countX` / `countI` directly on the
    `Gate` IR (NO `EGate.tcount`). -/

/-! ### §1a. Propagation cascade `gidney_adder_forward_with_propagation`.
    first bit = 1 CCX + 2 CX; each interior bit = 1 CCX + 3 CX.
    ⇒ countToffoli = n, countCNOT = 3n−1 (for n ≥ 1), countX = 0, countI = 0. -/

theorem countToffoli_prop (n : Nat) :
    countToffoli (gidney_adder_forward_with_propagation n) = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      cases m with
      | zero => rfl
      | succ k =>
          show countToffoli (Gate.seq (gidney_adder_forward_with_propagation (k + 1))
                (gidney_adder_bit_step_faithful_interior (k + 1))) = k + 2
          rw [countToffoli_seq, ih]
          rfl

theorem countCNOT_prop (n : Nat) :
    countCNOT (gidney_adder_forward_with_propagation (n + 1)) = 3 * (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show countCNOT (Gate.seq (gidney_adder_forward_with_propagation (k + 1))
            (gidney_adder_bit_step_faithful_interior (k + 1))) = 3 * (k + 2) - 1
      rw [countCNOT_seq, ih]
      rfl

theorem countX_prop (n : Nat) :
    countX (gidney_adder_forward_with_propagation n) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      cases m with
      | zero => rfl
      | succ k =>
          show countX (Gate.seq (gidney_adder_forward_with_propagation (k + 1))
                (gidney_adder_bit_step_faithful_interior (k + 1))) = 0
          rw [countX_seq, ih]
          rfl

theorem countI_prop (n : Nat) :
    countI (gidney_adder_forward_with_propagation (n + 1)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show countI (Gate.seq (gidney_adder_forward_with_propagation (k + 1))
            (gidney_adder_bit_step_faithful_interior (k + 1))) = 0
      rw [countI_seq, ih]
      rfl

/-! ### §1b. Faithful full forward `gidney_adder_forward_faithful_full (n+2)` =
    `propagation (n+1) ; last (n+1)` (last bit = 1 CCX + 1 chain CX).
    ⇒ countToffoli = n+2, countCNOT = 3(n+2)−3 = 3n+3, countX = 0, countI = 0. -/

theorem countToffoli_forward (n : Nat) :
    countToffoli (gidney_adder_forward_faithful_full (n + 2)) = n + 2 := by
  show countToffoli (Gate.seq (gidney_adder_forward_with_propagation (n + 1))
        (gidney_adder_bit_step_faithful_last (n + 1))) = n + 2
  rw [countToffoli_seq, countToffoli_prop]
  rfl

theorem countCNOT_forward (n : Nat) :
    countCNOT (gidney_adder_forward_faithful_full (n + 2)) = 3 * n + 3 := by
  show countCNOT (Gate.seq (gidney_adder_forward_with_propagation (n + 1))
        (gidney_adder_bit_step_faithful_last (n + 1))) = 3 * n + 3
  rw [countCNOT_seq, countCNOT_prop]
  show 3 * (n + 1) - 1 + 1 = 3 * n + 3
  omega

theorem countX_forward (n : Nat) :
    countX (gidney_adder_forward_faithful_full (n + 2)) = 0 := by
  show countX (Gate.seq (gidney_adder_forward_with_propagation (n + 1))
        (gidney_adder_bit_step_faithful_last (n + 1))) = 0
  rw [countX_seq, countX_prop]
  rfl

theorem countI_forward (n : Nat) :
    countI (gidney_adder_forward_faithful_full (n + 2)) = 0 := by
  show countI (Gate.seq (gidney_adder_forward_with_propagation (n + 1))
        (gidney_adder_bit_step_faithful_last (n + 1))) = 0
  rw [countI_seq, countI_prop]
  rfl

/-! ### §1c. Final-CX cascade `gidney_final_cx_cascade n` = `n` CX (base `Gate.I`).
    ⇒ countToffoli = 0, countCNOT = n, countX = 0, countI = 1. -/

theorem countToffoli_finalcx (n : Nat) :
    countToffoli (gidney_final_cx_cascade n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show countToffoli (Gate.seq (gidney_final_cx_cascade k)
            (Gate.CX (read_idx k) (target_idx k))) = 0
      rw [countToffoli_seq, ih]; rfl

theorem countCNOT_finalcx (n : Nat) :
    countCNOT (gidney_final_cx_cascade n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show countCNOT (Gate.seq (gidney_final_cx_cascade k)
            (Gate.CX (read_idx k) (target_idx k))) = k + 1
      rw [countCNOT_seq, ih]; rfl

theorem countX_finalcx (n : Nat) :
    countX (gidney_final_cx_cascade n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show countX (Gate.seq (gidney_final_cx_cascade k)
            (Gate.CX (read_idx k) (target_idx k))) = 0
      rw [countX_seq, ih]; rfl

theorem countI_finalcx (n : Nat) :
    countI (gidney_final_cx_cascade n) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show countI (Gate.seq (gidney_final_cx_cascade k)
            (Gate.CX (read_idx k) (target_idx k))) = 1
      rw [countI_seq, ih]; rfl

/-! ### §1d. The `forward ; final_cx` PREFIX Gate — `Gate.seq forward finalcx`.
    countToffoli = n+2, countCNOT = (3n+3) + (n+2) = 4n+5, countX = 0, countI = 1. -/

/-- The prefix gate: `forward (n+2) ; final_cx (n+2)` — the unitary embedded as the
    single `Com.embedU` at the head of `gidneyAdderMeasuredPhys dim (n+2)`. -/
def prefixGate (n : Nat) : Gate :=
  Gate.seq (gidney_adder_forward_faithful_full (n + 2)) (gidney_final_cx_cascade (n + 2))

theorem countToffoli_prefixGate (n : Nat) :
    countToffoli (prefixGate n) = n + 2 := by
  rw [prefixGate, countToffoli_seq, countToffoli_forward, countToffoli_finalcx]

theorem countCNOT_prefixGate (n : Nat) :
    countCNOT (prefixGate n) = 4 * n + 5 := by
  rw [prefixGate, countCNOT_seq, countCNOT_forward, countCNOT_finalcx]
  omega

theorem countX_prefixGate (n : Nat) :
    countX (prefixGate n) = 0 := by
  rw [prefixGate, countX_seq, countX_forward, countX_finalcx]

theorem countI_prefixGate (n : Nat) :
    countI (prefixGate n) = 1 := by
  rw [prefixGate, countI_seq, countI_forward, countI_finalcx]

/-! ## §2. `comRVec` of the prefix `Com.embedU (Gate.toUCom dim (prefixGate n))`,
    via `comRVec_embedU` + `uRVec_toUCom`, substituting §1d's Gate counts. -/

/-- **The prefix resource vector (CLOSED).**  `comRVec (embedU (toUCom dim (prefixGate n)))`
    is the `uRVec_toUCom` image of the prefix Gate counts:
    t = 7(n+2), h = 2(n+2), x = 0, idc = 1, cnot = 6(n+2)+(4n+5) = 10n+17,
    oneQ = 9(n+2)+1 = 9n+19, gates = 15(n+2)+1+(4n+5) = 19n+36. -/
theorem comRVec_prefix (dim n : Nat) :
    comRVec (Com.embedU (Gate.toUCom dim (prefixGate n)))
      = { t := 7 * (n + 2), s := 0, h := 2 * (n + 2), x := 0, idc := 1,
          cnot := 10 * n + 17, oneQ := 9 * n + 19, gates := 19 * n + 36,
          meas := 0, ambientWidth := dim } := by
  rw [comRVec_embedU, uRVec_toUCom, countToffoli_prefixGate, countCNOT_prefixGate,
      countX_prefixGate, countI_prefixGate]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> (dsimp only; omega)

/-! ## §3. The three physical reverse-step `comRVec` records (CLOSED literals).

    Each is `k · CX (embedU) ; measANDNUncompute`.  `measANDNUncompute` (from
    `PhysLeafCounts`) = {t 0, s 0, h 3, x 3, idc 0, cnot 1, oneQ 6, gates 7, meas 1}.
    First = 2·CX + measANDN; Interior = 3·CX + measANDN; Last = 1·CX + measANDN. -/

/-- **First reverse step** = 2 CX + measANDN: cnot = 3, gates = 9, meas = 1. -/
theorem comRVec_gidneyMeasFirstReversePhys (dim : Nat) :
    comRVec (gidneyMeasFirstReversePhys dim)
      = { t := 0, s := 0, h := 3, x := 3, idc := 0, cnot := 3, oneQ := 6,
          gates := 9, meas := 1, ambientWidth := dim } := by
  unfold gidneyMeasFirstReversePhys
  simp only [comRVec_useq, comRVec_embedU_CX, comRVec_measANDNUncompute]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp

/-- **Interior reverse step** = 3 CX + measANDN: cnot = 4, gates = 10, meas = 1. -/
theorem comRVec_gidneyMeasInteriorReversePhys (dim i : Nat) :
    comRVec (gidneyMeasInteriorReversePhys dim i)
      = { t := 0, s := 0, h := 3, x := 3, idc := 0, cnot := 4, oneQ := 6,
          gates := 10, meas := 1, ambientWidth := dim } := by
  unfold gidneyMeasInteriorReversePhys
  simp only [comRVec_useq, comRVec_embedU_CX, comRVec_measANDNUncompute]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp

/-- **Last reverse step** = 1 CX + measANDN: cnot = 2, gates = 8, meas = 1. -/
theorem comRVec_gidneyMeasLastReversePhys (dim i : Nat) :
    comRVec (gidneyMeasLastReversePhys dim i)
      = { t := 0, s := 0, h := 3, x := 3, idc := 0, cnot := 2, oneQ := 6,
          gates := 8, meas := 1, ambientWidth := dim } := by
  unfold gidneyMeasLastReversePhys
  simp only [comRVec_useq, comRVec_embedU_CX, comRVec_measANDNUncompute]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp

/-- The identity base leaf of the reverse cascades (`embedU (toUCom dim I)`):
    idc = 1, oneQ = 1, gates = 1, everything else 0. -/
theorem comRVec_revBase (dim : Nat) :
    comRVec (Com.embedU (Gate.toUCom dim Gate.I))
      = { t := 0, s := 0, h := 0, x := 0, idc := 1, cnot := 0, oneQ := 1,
          gates := 1, meas := 0, ambientWidth := dim } := by
  rw [comRVec_embedU, uRVec_toUCom]
  rfl

/-! ## §4. The measured reverse SWEEP records — closed field formulas by induction.

    `gidneyMeasPropReversePhys dim m` (m ≥ 1) = 1 first step + (m−1) interior steps.
    `gidneyMeasFullReversePhys dim (n+2)` = 1 last step + prop(n+1). -/

/-- **Propagation-reverse sweep (CLOSED, `m ≥ 1`).**  The length-`m` physical
    propagation-reverse cascade = 1 first step + (m−1) interior steps:
    h = 3m, x = 3m, cnot = 4m−1, oneQ = 6m, gates = 10m−1, meas = m
    (t = s = idc = 0). -/
theorem comRVec_gidneyMeasPropReversePhys (dim m : Nat) :
    comRVec (gidneyMeasPropReversePhys dim (m + 1))
      = { t := 0, s := 0, h := 3 * (m + 1), x := 3 * (m + 1), idc := 0,
          cnot := 4 * (m + 1) - 1, oneQ := 6 * (m + 1),
          gates := 10 * (m + 1) - 1, meas := m + 1, ambientWidth := dim } := by
  induction m with
  | zero =>
      show comRVec (gidneyMeasFirstReversePhys dim) = _
      rw [comRVec_gidneyMeasFirstReversePhys]
  | succ k ih =>
      show comRVec (Com.useq (gidneyMeasInteriorReversePhys dim (k + 1))
            (gidneyMeasPropReversePhys dim (k + 1))) = _
      rw [comRVec_useq, comRVec_gidneyMeasInteriorReversePhys, ih]
      rw [RVec.ext_iff']
      refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [RVec.add_h, RVec.add_x, RVec.add_cnot, RVec.add_oneQ,
          RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth, Nat.max_self] <;> omega

/-- **Full-reverse sweep (CLOSED, width `n+2`).**  `gidneyMeasFullReversePhys dim (n+2)`
    = 1 last step + prop(n+1):
    h = 3(n+2), x = 3(n+2), cnot = 4(n+2)−3 = 4n+5, oneQ = 6(n+2),
    gates = 10(n+2)−3 = 10n+17, meas = n+2 (t = s = idc = 0). -/
theorem comRVec_gidneyMeasFullReversePhys (dim n : Nat) :
    comRVec (gidneyMeasFullReversePhys dim (n + 2))
      = { t := 0, s := 0, h := 3 * (n + 2), x := 3 * (n + 2), idc := 0,
          cnot := 4 * n + 5, oneQ := 6 * (n + 2), gates := 10 * n + 17,
          meas := n + 2, ambientWidth := dim } := by
  show comRVec (Com.useq (gidneyMeasLastReversePhys dim (n + 1))
        (gidneyMeasPropReversePhys dim (n + 1))) = _
  rw [comRVec_useq, comRVec_gidneyMeasLastReversePhys,
      comRVec_gidneyMeasPropReversePhys]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RVec.add_h, RVec.add_x, RVec.add_cnot, RVec.add_oneQ,
      RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth, Nat.max_self] <;> omega

/-! ## §5. ★ THE ALL-FIELD HEADLINE — `comRVec (gidneyAdderMeasuredPhys dim (n+2))`.

    prefix + fullReverse, field by field. -/

/-- **★ THE ALL-FIELD RESOURCE VECTOR of the physical measured Gidney adder (CLOSED).**
    `comRVec (gidneyAdderMeasuredPhys dim (n+2))` = prefix + full-reverse sweep:

        t     = 7·(n+2)        (all T from the `n+2` forward Toffolis)
        s     = 0
        h     = 5·(n+2)        (2·(n+2) forward + 3·(n+2) measANDN fixups)
        x     = 3·(n+2)        (3 per measANDN, `n+2` steps)
        idc   = 1              (the single `Gate.I` base of `final_cx`)
        cnot  = 14·n + 22
        oneQ  = 15·n + 31
        gates = 29·n + 53
        meas  = n + 2          (one `Com.meas` per reverse step)
        ambientWidth = dim. -/
theorem comRVec_gidneyAdderMeasuredPhys (dim n : Nat) :
    comRVec (gidneyAdderMeasuredPhys dim (n + 2))
      = { t := 7 * (n + 2), s := 0, h := 5 * (n + 2), x := 3 * (n + 2), idc := 1,
          cnot := 14 * n + 22, oneQ := 15 * n + 31, gates := 29 * n + 53,
          meas := n + 2, ambientWidth := dim } := by
  unfold gidneyAdderMeasuredPhys
  rw [comRVec_useq,
      show Gate.seq (gidney_adder_forward_faithful_full (n + 2)) (gidney_final_cx_cascade (n + 2))
        = prefixGate n from rfl,
      comRVec_prefix, comRVec_gidneyMeasFullReversePhys]
  rw [RVec.ext_iff']
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RVec.add_t, RVec.add_h, RVec.add_x, RVec.add_idc, RVec.add_cnot,
      RVec.add_oneQ, RVec.add_gates, RVec.add_meas, RVec.add_ambientWidth,
      Nat.max_self] <;> omega

/-! ## §6. Per-field corollaries — each `.F` as its closed formula in `n`. -/

theorem comRVec_gidneyAdderMeasuredPhys_t (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).t = 7 * (n + 2) := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_s (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).s = 0 := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_h (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).h = 5 * (n + 2) := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_x (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).x = 3 * (n + 2) := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_idc (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).idc = 1 := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_cnot (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).cnot = 14 * n + 22 := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_oneQ (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).oneQ = 15 * n + 31 := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_gates (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).gates = 29 * n + 53 := by
  rw [comRVec_gidneyAdderMeasuredPhys]

theorem comRVec_gidneyAdderMeasuredPhys_meas (dim n : Nat) :
    (comRVec (gidneyAdderMeasuredPhys dim (n + 2))).meas = n + 2 := by
  rw [comRVec_gidneyAdderMeasuredPhys]

end FormalRV.Shor.Resource.PhysMeasuredAdderCount

/-! ## §7. `#verify_clean` gates — every headline is axiom-clean. -/

-- ★ THE ALL-FIELD RECORD:
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys
-- Per-field corollaries:
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_t
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_s
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_h
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_x
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_idc
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_cnot
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_oneQ
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_gates
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyAdderMeasuredPhys_meas
-- Prefix + sweep + step records:
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_prefix
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyMeasFullReversePhys
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyMeasPropReversePhys
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyMeasFirstReversePhys
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyMeasInteriorReversePhys
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.comRVec_gidneyMeasLastReversePhys
-- Gate-level prefix counts:
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.countToffoli_prefixGate
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.countCNOT_prefixGate
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.countX_prefixGate
#verify_clean FormalRV.Shor.Resource.PhysMeasuredAdderCount.countI_prefixGate
