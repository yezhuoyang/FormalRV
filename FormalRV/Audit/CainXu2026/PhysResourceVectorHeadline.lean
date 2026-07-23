/-
  FormalRV.Audit.CainXu2026.PhysResourceVectorHeadline — the consolidated MULTI-METRIC resource
  vector of the EXACT final physical Shor circuit (+ its prep wrapper), tied to the SAME named
  object as the semantic capstone.  INSTANTIATION-ONLY (resource-infrastructure rule): defines no
  new counter — it applies the SHARED `FormalRV.Resource.comRVec` vector (t / s / h / x / idc / cnot /
  oneQ / gates / meas / ambientWidth, one fold, `AddCommMonoid`, `HasResourceCount` instance) and the Shor-layer
  reduction `FormalRV.Shor.Resource.comRVec_measuredQPE_from_stageAt`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  HEADLINES (both `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):

    • `comRVec_cainxu_final_physical_shor_reduction` — the full resource VECTOR of the SAME named
      circuit carried by `cainxu_gidney_routed_phys_named_measuredQPE` decomposes as
        `uRVec (npar_H m)  +  (∑_{j<m} comRVec (stage j))  +  uRVec (QFTinv m)`
      — the H-prefix vector (CLOSED: m Hadamards, 0 T), the per-stage sum (SYMBOLIC — the open
      continuation), and the inverse-QFT vector (`.oneQ`/`.cnot`/`.gates` CLOSED via IQFTCount, its
      literal-T/H/Rz split a documented refinement).  Named `_reduction` because the per-stage
      summand is symbolic.

    • `comRVec_cainxu_final_physical_shor_prepared_reduction` — the SAME vector for the circuit
      PREFIXED by its real preparation wrapper `shorInitPrep` (the `uRVec (shorInitPrep …)` term is
      CLOSED: exactly 1 X, 1 gate, 0 T, 0 CNOT — init-to-|1⟩ is Clifford, matching "init free").
      This is the reviewer's "final circuit + preparation wrapper" resource statement.

    • Field projections — extract single metrics from the vector reduction.  UNPREPARED:
      `_reduction_t` (T-field = ∑ per-stage T + QFTinv literal-T; npar_H contributes 0 T).
      PREPARED (`uRVec(prep) + (uRVec(npar_H) + ∑stages + uRVec(QFTinv))`) — now that the
      QFTinv leaf coordinates are all CLOSED (`FormalRV.Resource.uRVec_QFTinv_{x,h,s,t,cnot}`),
      EVERY leaf is substituted and ONLY the `∑ stages` term remains symbolic:
        – `_prepared_reduction_x` : `.x` = `1 + (∑ per-stage X)` (prep 1, npar_H 0, QFTinv 0);
        – `_prepared_reduction_h` : `.h` = `2·m + (∑ per-stage H)` (npar_H m + QFTinv m; prep 0);
        – `_prepared_reduction_s` : `.s` = `(∑ per-stage S)` (all three leaves 0);
        – `_prepared_reduction_t` : `.t` = `(∑ per-stage T) + 3·(m − 1)` (QFTinv literal-T
          `3·(m−1)`; prep/npar_H 0 T);
        – `_prepared_reduction_cnot` : `.cnot` = `(∑ per-stage CNOT) + (3·⌊m/2⌋ + m·(m−1))`
          (the CLOSED QFTinv CNOT; prep/npar_H 0 CNOT).
      These show the vector genuinely carries every metric coherently, each closed to the
      per-stage sum plus an explicit integer QFTinv/prep contribution.

    • PHYSICAL-COMPILED headlines (identities erased via `comEraseId`):
        – `_prepared_physical_compiled` : `comRVec (comEraseId (prep ;; CIRCUIT)) = (exact reduction).physical`;
        – PHYSICAL FIELD PROJECTIONS of the compiled (identity-erased) circuit — the
          PHYSICALLY-EMITTED field counts, `comRVec_cainxu_compiled_{t,h,x,s,cnot,idc,oneQ,gates,
          meas,ambientWidth,otherOneQ}`.
          Since `physical` PRESERVES `t/s/h/x/cnot/meas/ambientWidth`, the emitted `t/h/x/s/cnot`
          match the raw prepared projections EXACTLY (all closed except the `∑ stages` term):
          `_t = (∑stages).t + 3·(m−1)`, `_h = 2·m + (∑stages).h`, `_x = 1 + (∑stages).x`,
          `_s = (∑stages).s`, `_cnot = (∑stages).cnot + (3·⌊m/2⌋ + m·(m−1))`.  `_meas = (∑stages).meas`
          (all unitary leaves carry 0 measurements) and `_ambientWidth = dim = m + ((n+1) +
          cGcPhysAnc w (n+1))` (FULLY CLOSED, via `comRVec_width`).  The IDENTITY-SENSITIVE fields
          are recomputed: `_idc = 0` (identities ERASED); `_oneQ` and `_gates` are now NORMALIZED
          with every closed leaf substituted — `_oneQ = (1 + (m+1) + (∑stages).oneQ + (3·(m(m−1)/2)+
          m+2)) − (3 + (∑stages).idc)` and `_gates = (1 + (m+1) + (∑stages).gates + ((3·(m(m−1)/2)+
          m+2)+(3·⌊m/2⌋+m·(m−1)))) − (3 + (∑stages).idc)` (closed leaf idc's `0(prep)+1(npar_H)+
          2(QFTinv) = 3`; only the per-stage `.oneQ`/`.gates`/`.idc` symbolic).  `_otherOneQ =
          oneQ − (t+s+h+x)` (compiled `idc = 0`), a form closed-except-∑stages.
        – `comSupportWidth_cainxu_compiled_le` : the compiled circuit's touched support width is
          `≤ dim`, CONDITIONAL on the reduced per-stage `∀ j < m, BaseComWellTyped (STAGE j)`
          (framework skeleton discharged via `cainxu_prepared_BaseComWellTyped_of_stages`).
        – `_prepared_physical_gates` : the physically-emitted gate count `comPhysicalGates (…)`,
          now given the NONTRIVIAL closed-except-stages form `RED.gates − (3 + (∑stages).idc)`.
        – `comSupportWidth_cainxu_prepared` : the physical support width is `≤ dim`, CONDITIONAL
          on `BaseComWellTyped PREPARED` (same undischarged obligation as the semantic tie).
        – `cainxu_prepared_compiled_c_eval` : the identity-erased circuit has the SAME density
          semantics as the welded circuit, UNDER the hypothesis `BaseComWellTyped` (whose discharge
          for the concrete physical circuit is the one remaining obligation — stated, not proven).

  ────────────────────────────────────────────────────────────────────────────────────────────
  HONEST SCOPE (unchanged from the T-count headline, now multi-metric):
    • FRAMEWORK + EXACT-CIRCUIT REDUCTION, NOT a single integer vector: the per-stage summand
      `comRVec (cainxuGidneyRoutedStageAtPhys … j)` is SYMBOLIC; closing it to integers needs opening
      the recursive Babbush/Cuccaro/measured-adder builders (open continuation).
    • QFT: `.oneQ`/`.cnot`/`.gates` are CLOSED honest structural counts; the literal-T vs H vs
      arbitrary-Rz split of the QFT one-qubit gates is a documented refinement, NOT assumed away.
    • `meas` field = STATIC program-size (sum of both branches); the DISTINCT worst-case metric is
      `comRVecComponentwiseUpper`; an EXECUTED single-branch runtime is BLOCKED (branches cost-asymmetric).
    • `ambientWidth` is EXPLICIT in the vector (`= m + ((n+1)+cGcPhysAnc w (n+1))`); `shiftCom` is charged 0
      as a compile-time relabel (not a physical SWAP).
    • `cGcPhysAnc`/`cGcPhysScratch` are Gidney PHYSICAL fill-ins, NOT QianXu/CainXu paper-resource-
      faithful — this counts the concrete physical `BaseCom` we proved correct, labelled as such.
-/
import FormalRV.Shor.Resource.PhysBaseComResourceVector
import FormalRV.Shor.Resource.PhysStageWellTyped
import FormalRV.Shor.Resource.PhysBaseMulDecomp
import FormalRV.Shor.Resource.PhysMulNDecomp
import FormalRV.Audit.CainXu2026.GidneyRoutedStagePhysWiring
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom  -- `c_eval` (density semantics) for the compiled-semantics tie
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.Resource

/-- **★★ THE FULL RESOURCE VECTOR OF THE EXACT FINAL PHYSICAL SHOR CIRCUIT.** The consolidated
    multi-metric `comRVec` of the SAME named circuit carried by the semantic capstone decomposes
    into the (closed) H-prefix vector + the (symbolic) per-stage sum + the inverse-QFT vector. -/
theorem comRVec_cainxu_final_physical_shor_reduction (w n numWin N a m : Nat) :
    comRVec (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        (cainxuGidneyRoutedStageAtPhys w n numWin N a m))
      = uRVec (BaseUCom.npar_H m
            : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        + (∑ j ∈ Finset.range m,
            comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
        + uRVec (BaseUCom.QFTinv m
            : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))) :=
  comRVec_measuredQPE_from_stageAt m _ _

/-- **★★ THE FULL RESOURCE VECTOR WITH THE PREPARATION WRAPPER.** Prefixing by the real prep column
    `shorInitPrep` (exactly 1 X, 0 T, 0 CNOT) adds the closed `uRVec (shorInitPrep …)` term — the
    reviewer's "final circuit + preparation wrapper" resource statement. -/
theorem comRVec_cainxu_final_physical_shor_prepared_reduction (w n numWin N a m : Nat) :
    comRVec (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))
      = uRVec (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
        + (uRVec (BaseUCom.npar_H m
              : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          + (∑ j ∈ Finset.range m,
              comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
          + uRVec (BaseUCom.QFTinv m
              : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))) := by
  rw [comRVec_prepended, comRVec_cainxu_final_physical_shor_reduction]

/-- **The T-field projection** — the literal-T count of the exact circuit = (∑ per-stage T) +
    QFTinv literal-T; `npar_H` contributes 0 T.  Consistent with the standalone `comTGateCount`
    headline, now recovered as one coordinate of the consolidated vector. -/
theorem comRVec_cainxu_final_physical_shor_reduction_t (w n numWin N a m : Nat) :
    (comRVec (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        (cainxuGidneyRoutedStageAtPhys w n numWin N a m))).t
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).t
        + FormalRV.Framework.tGateCount (BaseUCom.QFTinv m
            : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))) := by
  rw [comRVec_cainxu_final_physical_shor_reduction]
  simp only [RVec.add_t, uRVec]
  -- (npar_H).t = 0  and  (QFTinv-leaf).t = tGateCount (QFTinv m)
  rw [tGateCount_npar_H_eq_zero]
  omega

/-! ## §2. FIELD PROJECTIONS of the PREPARED reduction.

    Each coordinate of the prepared vector `uRVec(prep) + (uRVec(npar_H) + ∑stages +
    uRVec(QFTinv))` extracted separately.  ALL THREE leaves are now FULLY CLOSED: the prep
    leaf (one X: `x=1`, else 0), the `npar_H` leaf (`h=m`, else 0 except `idc=1`), and — via
    `FormalRV.Resource.uRVec_QFTinv_{x,h,s,t,cnot}` — the QFTinv leaf (`x=0`, `h=m`, `s=0`,
    `t=3·(m−1)`, `cnot=3·⌊m/2⌋ + m·(m−1)`).  Consequently each projection below closes to the
    per-stage sum plus an EXPLICIT integer; only `∑ stages` stays symbolic. -/

/-- **The X-field of the prepared circuit** — CLOSED to `1 + (∑ per-stage X)`.  The `1` is
    the prep X (`uRVec_shorInitPrep`); `npar_H` carries `0` X (`uRVec_npar_H`) and the QFTinv
    leaf carries `0` X (`uRVec_QFTinv_x`).  Only the per-stage sum stays symbolic. -/
theorem comRVec_cainxu_prepared_reduction_x (w n numWin N a m : Nat) :
    (comRVec (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))).x
      = 1 + (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).x := by
  rw [comRVec_cainxu_final_physical_shor_prepared_reduction]
  simp only [RVec.add_x, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_x]
  omega

/-- **The Hadamard-field of the prepared circuit** — CLOSED to `2·m + (∑ per-stage H)`.  The
    `m` Hadamards from `npar_H` plus the `m` from the QFTinv leaf (`uRVec_QFTinv_h`) give the
    `2·m`; prep carries `0` H.  Only the per-stage sum stays symbolic. -/
theorem comRVec_cainxu_prepared_reduction_h (w n numWin N a m : Nat) :
    (comRVec (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))).h
      = 2 * m + (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).h := by
  rw [comRVec_cainxu_final_physical_shor_prepared_reduction]
  simp only [RVec.add_h, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_h]
  omega

/-- **The CNOT-field of the prepared circuit** — prep and `npar_H` carry `0` CNOT, so the
    total is the per-stage CNOT sum plus the FULLY CLOSED QFTinv CNOT count
    `3·⌊m/2⌋ + m·(m−1)` (`uRVec_QFTinv_cnot`). -/
theorem comRVec_cainxu_prepared_reduction_cnot (w n numWin N a m : Nat) :
    (comRVec (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))).cnot
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).cnot
        + (3 * (m / 2) + m * (m - 1)) := by
  rw [comRVec_cainxu_final_physical_shor_prepared_reduction]
  simp only [RVec.add_cnot, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_cnot]
  omega

/-- **The S-field of the prepared circuit** — CLOSED to `(∑ per-stage S)`.  All three leaves
    carry `0` S: prep (`uRVec_shorInitPrep`), `npar_H` (`uRVec_npar_H`), and the QFTinv leaf
    (`uRVec_QFTinv_s`).  Only the per-stage sum stays symbolic. -/
theorem comRVec_cainxu_prepared_reduction_s (w n numWin N a m : Nat) :
    (comRVec (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))).s
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).s := by
  rw [comRVec_cainxu_final_physical_shor_prepared_reduction]
  simp only [RVec.add_s, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_s]
  omega

/-- **The T-field of the prepared circuit** (prepared analogue of `_reduction_t`) — CLOSED to
    `(∑ per-stage T) + 3·(m − 1)`.  Prep and `npar_H` carry `0` T; the QFTinv literal-T is the
    now-closed `3·(m − 1)` (`uRVec_QFTinv_t`).  Only the per-stage sum stays symbolic. -/
theorem comRVec_cainxu_prepared_reduction_t (w n numWin N a m : Nat) :
    (comRVec (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))).t
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).t
        + 3 * (m - 1) := by
  rw [comRVec_cainxu_final_physical_shor_prepared_reduction]
  simp only [RVec.add_t, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_t]
  omega

/-! ## §3. THE PHYSICAL-COMPILED HEADLINE (identities erased). -/

/-- **★★ THE RESOURCE VECTOR OF THE IDENTITY-ERASED (COMPILED) PREPARED CIRCUIT.**  The
    identity-erasing compiler pass `comEraseId` drops every structural identity node; its
    resource vector is EXACTLY the `.physical` projection of the exact prepared reduction
    (identities zeroed, subtracted off `oneQ`/`gates`).  This is the reviewer's task-1
    headline: the physically-compiled prepared circuit's inventory. -/
theorem comRVec_cainxu_prepared_physical_compiled (w n numWin N a m : Nat) :
    comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
      = (uRVec (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
          + (uRVec (BaseUCom.npar_H m
                : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
            + (∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
            + uRVec (BaseUCom.QFTinv m
                : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))))).physical := by
  rw [comRVec_comEraseId_eq_physical, comRVec_cainxu_final_physical_shor_prepared_reduction]

/-! ## §3b. PHYSICAL FIELD PROJECTIONS of the COMPILED (identity-erased) circuit.

    Every field of `comRVec (comEraseId PREPARED) = RED.physical`.  `physical` PRESERVES
    `t/s/h/x/cnot/meas/ambientWidth`, so those emitted counts equal the raw prepared
    projections VERBATIM (each closed except `∑ stages`).  The identity-sensitive fields are
    recomputed against the closed leaf idc's `0(prep) + 1(npar_H) + 2(QFTinv) = 3` (only the
    per-stage `.idc` stays symbolic): `idc ↦ 0`, `oneQ ↦ RED.oneQ − (3 + (∑stages).idc)`,
    `gates ↦ RED.gates − (3 + (∑stages).idc)`.  Proof pattern:
    `rw [comRVec_cainxu_prepared_physical_compiled]; simp only [physical/add/leaf simps]; omega`. -/

/-- **Compiled T-field** — physical preserves T, so the emitted literal-T count equals the raw
    `_prepared_reduction_t`: `(∑ per-stage T) + 3·(m − 1)`.  Only `∑ stages` symbolic. -/
theorem comRVec_cainxu_compiled_t (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).t
        + 3 * (m - 1) := by
  rw [comRVec_cainxu_prepared_physical_compiled]
  simp only [RVec.physical_t, RVec.add_t, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_t]
  omega

/-- **Compiled H-field** — physical preserves H: `2·m + (∑ per-stage H)`. -/
theorem comRVec_cainxu_compiled_h (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
      = 2 * m + (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).h := by
  rw [comRVec_cainxu_prepared_physical_compiled]
  simp only [RVec.physical_h, RVec.add_h, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_h]
  omega

/-- **Compiled X-field** — physical preserves X: `1 + (∑ per-stage X)`. -/
theorem comRVec_cainxu_compiled_x (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
      = 1 + (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).x := by
  rw [comRVec_cainxu_prepared_physical_compiled]
  simp only [RVec.physical_x, RVec.add_x, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_x]
  omega

/-- **Compiled S-field** — physical preserves S: `(∑ per-stage S)`. -/
theorem comRVec_cainxu_compiled_s (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).s := by
  rw [comRVec_cainxu_prepared_physical_compiled]
  simp only [RVec.physical_s, RVec.add_s, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_s]
  omega

/-- **Compiled CNOT-field** — physical preserves CNOT: `(∑ per-stage CNOT) + (3·⌊m/2⌋ + m·(m−1))`. -/
theorem comRVec_cainxu_compiled_cnot (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).cnot
        + (3 * (m / 2) + m * (m - 1)) := by
  rw [comRVec_cainxu_prepared_physical_compiled]
  simp only [RVec.physical_cnot, RVec.add_cnot, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_cnot]
  omega

/-- **Compiled IDC-field = 0** — the identity-erasing pass ERASES every structural identity, so
    the physical inventory carries no identity nodes. -/
theorem comRVec_cainxu_compiled_idc (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).idc = 0 := by
  rw [comRVec_cainxu_prepared_physical_compiled, RVec.physical_idc]

/-- **Compiled one-qubit total (NORMALIZED to closed leaves)** — the emitted one-qubit gate total,
    with EVERY closed leaf `oneQ` substituted: prep `1` (`uRVec_shorInitPrep`), `npar_H` `m+1`
    (`uRVec_npar_H`), QFTinv `3·(m(m−1)/2)+m+2` (`uRVec_QFTinv_oneQ`); minus the erased identity count
    `3 + (∑ per-stage idc)` (closed leaf idc's `0(prep)+1(npar_H)+2(QFTinv)=3`).  ONLY the per-stage
    `.oneQ`/`.idc` stay symbolic. -/
theorem comRVec_cainxu_compiled_oneQ (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
      = (1 + (m + 1) + (∑ j ∈ Finset.range m,
              comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).oneQ
            + (3 * (m * (m - 1) / 2) + m + 2))
        - (3 + (∑ j ∈ Finset.range m,
            comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).idc) := by
  rw [comRVec_cainxu_prepared_physical_compiled, RVec.physical_oneQ]
  simp only [RVec.add_oneQ, RVec.add_idc, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_idc,
    uRVec_QFTinv_oneQ]
  omega

/-- **Compiled gate total (NORMALIZED to closed leaves)** — the physically-emitted grand total,
    with EVERY closed leaf `gates` substituted: prep `1` (`uRVec_shorInitPrep`), `npar_H` `m+1`
    (`uRVec_npar_H`), QFTinv `(3·(m(m−1)/2)+m+2)+(3·⌊m/2⌋+m·(m−1))` (`uRVec_QFTinv_gates`); minus the
    erased identity count `3 + (∑ per-stage idc)`.  Only the per-stage `.gates`/`.idc` stay symbolic. -/
theorem comRVec_cainxu_compiled_gates (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
      = (1 + (m + 1) + (∑ j ∈ Finset.range m,
              comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).gates
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
        - (3 + (∑ j ∈ Finset.range m,
            comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).idc) := by
  rw [comRVec_cainxu_prepared_physical_compiled, RVec.physical_gates]
  simp only [RVec.add_gates, RVec.add_idc, uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_idc,
    uRVec_QFTinv_gates]
  omega

/-- **Compiled MEAS-field** — `physical` PRESERVES `meas`, and every unitary leaf (prep, `npar_H`,
    QFTinv) carries `0` measurements (`uRVec … .meas = 0`); the ONLY measurements are the per-stage
    measured gadgets, so the compiled circuit's static measurement count equals `(∑ per-stage meas)`.
    Only the per-stage sum stays symbolic. -/
theorem comRVec_cainxu_compiled_meas (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
      = (∑ j ∈ Finset.range m,
          comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).meas := by
  rw [comRVec_cainxu_prepared_physical_compiled]
  have hq : (uRVec (BaseUCom.QFTinv m
      : BaseUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))).meas = 0 :=
    rfl
  simp only [RVec.physical_meas, RVec.add_meas, uRVec_shorInitPrep, uRVec_npar_H, hq]
  omega

/-- **Compiled AMBIENT-WIDTH** — the recorded ambient register width of the compiled circuit is
    EXACTLY the ambient dimension `dim = m + ((n+1) + cGcPhysAnc w (n+1))`.  Direct from
    `FormalRV.Shor.Resource.comRVec_width` (the `comRVec` of ANY `BaseCom dim` records width `dim`),
    applied to the compiled `BaseCom dim` object — no leaf-`Nat.max` fold needed.  FULLY CLOSED. -/
theorem comRVec_cainxu_compiled_ambientWidth (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).ambientWidth
      = m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) :=
  FormalRV.Shor.Resource.comRVec_width _

/-- **Compiled arbitrary-rotation residual (`otherOneQ`)** — the one-qubit gates NOT recognized as
    Clifford/T `{t,s,h,x,idc}`.  For the compiled (identity-erased) circuit `idc = 0`, so
    `otherOneQ = oneQ − (t + s + h + x)`.  Substituting every closed leaf (`oneQ`/`t`/`s`/`h`/`x` as
    in the compiled projections above) leaves a form CLOSED except for the per-stage sums. -/
theorem comRVec_cainxu_compiled_otherOneQ (w n numWin N a m : Nat) :
    RVec.otherOneQ (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))))
      = ((1 + (m + 1) + (∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).oneQ
              + (3 * (m * (m - 1) / 2) + m + 2))
          - (3 + (∑ j ∈ Finset.range m,
              comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).idc))
        - ((((∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).t + 3 * (m - 1))
            + (∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).s)
          + (2 * m + (∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).h)
          + (1 + (∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).x)) := by
  unfold RVec.otherOneQ
  rw [comRVec_cainxu_prepared_physical_compiled]
  simp only [RVec.physical_oneQ, RVec.physical_t, RVec.physical_s, RVec.physical_h, RVec.physical_x,
    RVec.physical_idc, RVec.add_oneQ, RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x, RVec.add_idc,
    uRVec_shorInitPrep, uRVec_npar_H, uRVec_QFTinv_oneQ, uRVec_QFTinv_t, uRVec_QFTinv_s,
    uRVec_QFTinv_h, uRVec_QFTinv_x, uRVec_QFTinv_idc]
  omega

/-- **★ THE PHYSICALLY-EMITTED GATE COUNT of the prepared circuit** (NORMALIZED to closed leaves) —
    the physically-emitted gate count `comPhysicalGates PREPARED`, with every closed leaf `gates`
    substituted (prep `1`, `npar_H` `m+1`, QFTinv `(3·(m(m−1)/2)+m+2)+(3·⌊m/2⌋+m·(m−1))`), minus the
    erased identity count `3 + (∑ per-stage idc)`.  Only the per-stage `.gates`/`.idc` stay symbolic. -/
theorem comRVec_cainxu_prepared_physical_gates (w n numWin N a m : Nat) :
    comPhysicalGates (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))
      = (1 + (m + 1) + (∑ j ∈ Finset.range m,
              comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).gates
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
        - (3 + (∑ j ∈ Finset.range m,
            comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).idc) := by
  rw [show comPhysicalGates _ = (comRVec (comEraseId _)).gates from
        (comRawGates_comEraseId _).symm]
  exact comRVec_cainxu_compiled_gates w n numWin N a m

/-! ## §3b½. FRAMEWORK `BaseComWellTyped` REDUCTION — from opaque whole-circuit to per-stage.

    The two capstones below (`comSupportWidth_cainxu_prepared`, `cainxu_prepared_compiled_c_eval`)
    previously carried the OPAQUE whole-circuit hypothesis `BaseComWellTyped PREPARED`.  The
    following reduction DISCHARGES the framework part of that obligation (the prep-X, the H-prefix,
    the QFTinv-suffix, and the structural `useq`/`meas` fold), so the two capstones can instead take
    the REDUCED per-stage hypothesis `∀ j < m, BaseComWellTyped (STAGE j)` — the same granularity as
    the per-stage resource sum (`comRVec_measuredQPE_from_stageAt`).  ONLY the per-stage
    `BaseComWellTyped (STAGE j)` remains open (the documented 2–5 day continuation, same bottleneck
    as the per-stage resource count — the physical measured gadget stack has no precedent `BaseCom`
    well-typedness proof). -/

/-- **★ (Deliverable 5) FRAMEWORK `BaseComWellTyped` of the PREPARED Cain/Xu physical circuit,
    reduced to the per-stage hypothesis.**  `PREPARED = embedU (shorInitPrep …) ; CIRCUIT`.  The prep
    column `shorInitPrep m (n+1) … = BaseUCom.X (m + (n+1) − 1)` is well-typed since its wire
    `m + (n+1) − 1 < m + ((n+1) + cGcPhysAnc …)` (omega); the measured-QPE `CIRCUIT` is well-typed by
    the framework reduction `baseComWellTyped_measuredQPE` (its dim `= m + ((n+1) + cGcPhysAnc …) > 0`)
    fed the per-stage hypothesis.  Nothing here opens a stage — the whole framework skeleton is
    discharged, leaving exactly `hstages`. -/
theorem cainxu_prepared_BaseComWellTyped_of_stages (w n numWin N a m : Nat)
    (hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)) :
    BaseComWellTyped (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))) := by
  refine ⟨?_, ?_⟩
  · -- prep column `shorInitPrep = BaseUCom.X (m + (n+1) − 1)` — well-typed: its wire < ambient dim.
    show UCom.WellTyped (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
      (shorInitPrep m (n + 1) (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
    exact BaseUCom.X_well_typed (m + (n + 1) - 1) (by omega)
  · -- the measured-QPE CIRCUIT — via the framework reduction fed the per-stage hypothesis.
    exact FormalRV.Shor.Resource.baseComWellTyped_measuredQPE
      (cainxuGidneyRoutedStageAtPhys w n numWin N a m) (by omega) hstages

/-- **★★ OUTER-LAYER REDUCTION OF THE CAIN/XU PHYSICAL STAGE WELL-TYPEDNESS.**  The Cain/Xu physical
    routed stage is well-typed provided ONLY the DEEP base modular-multiplier is well-typed.  Unfolds
    `cainxuGidneyRoutedStageAtPhys` to `routedStageAtPhys …` and applies the generic outer-layer
    reduction `baseComWellTyped_routedStageAtPhys_of_base` (Shor/Resource, paper-agnostic).  The base
    multiplier `hbase` is the SINGLE remaining per-stage obligation (the DEEP measured-gadget stack). -/
theorem baseComWellTyped_cainxuStage_of_base
    (w n numWin N a m j : Nat) (hjm : j < m) (hbw : numWin * w = n + 1)
    (hbase : BaseComWellTyped
      (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n (cainxuRoutedPower N a m j) (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))) :
    BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j) := by
  show BaseComWellTyped
    (FormalRV.Shor.GidneyRoutedStagePhys.routedStageAtPhys m j w n (cainxuRoutedPower N a m j)
      (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin)
  exact baseComWellTyped_routedStageAtPhys_of_base m j w n
    (cainxuRoutedPower N a m j) (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin hjm hbw hbase

/-! ## §3b¾. RESOURCE ANALOGUE OF THE CAIN/XU STAGE WELL-TYPEDNESS REDUCTION.

    The RESOURCE-VECTOR mirror of `baseComWellTyped_cainxuStage_of_base` above.  Where that lemma
    reduced the Cain/Xu physical stage's WELL-TYPEDNESS to the DEEP base modular-multiplier's, this
    reduces the stage's consolidated RESOURCE VECTOR to the base multiplier's `comRVec` (re-widened
    by the `shiftCom` relabel) plus TWO routing-CX leaves — the resource "single remaining object"
    story now holds for RESOURCE too, not just WT.  The base-multiplier fields are the sole remaining
    symbolic part (the documented deep wall).  Unfolds `cainxuGidneyRoutedStageAtPhys` to
    `routedStageAtPhys …` and applies the generic `comRVec_routedStageAtPhys_reduction`. -/

/-- **★★ RESOURCE-VECTOR REDUCTION OF THE CAIN/XU PHYSICAL STAGE.**  `comRVec (STAGE j)` reduces to
    the DEEP base modular-multiplier `BASEMUL j`'s resource vector (re-widened to the physical ambient
    `m + ((n+1) + cGcPhysAnc w (n+1))` by the `shiftCom` relabel) plus TWO routing-CX leaves.  The
    resource analogue of `baseComWellTyped_cainxuStage_of_base`. -/
theorem comRVec_cainxuStage_reduction (w n numWin N a m j : Nat) :
    comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)
      = uRVec (Gate.toUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
            (Gate.CX j (m + FormalRV.Shor.GidneyControlledStep.cGcLocalCtrl w (n + 1) numWin)))
        + ({ comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                w n (cainxuRoutedPower N a m j)
                (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))
              with ambientWidth := m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) }
          + uRVec (Gate.toUCom (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))
              (Gate.CX j (m + FormalRV.Shor.GidneyControlledStep.cGcLocalCtrl w (n + 1) numWin)))) := by
  show comRVec (FormalRV.Shor.GidneyRoutedStagePhys.routedStageAtPhys m j w n
      (cainxuRoutedPower N a m j)
      (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
      N numWin) = _
  exact comRVec_routedStageAtPhys_reduction m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-! ### FIELD PROJECTIONS of the Cain/Xu stage (routing overhead explicit; base-multiplier symbolic).

    Each coordinate: the routing CXs contribute `t=s=h=x=idc=oneQ=0` and `cnot=gates=1` EACH; the
    `shiftCom` relabel preserves every base-multiplier time field.  So each stage field is
    `<routing overhead const> + (BASEMUL j).<field>` — the base-multiplier fields being the sole
    remaining symbolic part (the documented deep wall).  Each just projects
    `comRVec_cainxuStage_reduction` at the corresponding generic field projection. -/

/-- **Cain/Xu stage T-field** — routing CXs carry `t=0`: `stage.t = (BASEMUL j).t`. -/
theorem comRVec_cainxuStage_reduction_t (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).t
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).t :=
  comRVec_routedStageAtPhys_reduction_t m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage S-field** — routing CXs carry `s=0`: `stage.s = (BASEMUL j).s`. -/
theorem comRVec_cainxuStage_reduction_s (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).s
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).s :=
  comRVec_routedStageAtPhys_reduction_s m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage H-field** — routing CXs carry `h=0`: `stage.h = (BASEMUL j).h`. -/
theorem comRVec_cainxuStage_reduction_h (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).h
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).h :=
  comRVec_routedStageAtPhys_reduction_h m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage X-field** — routing CXs carry `x=0`: `stage.x = (BASEMUL j).x`. -/
theorem comRVec_cainxuStage_reduction_x (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).x
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).x :=
  comRVec_routedStageAtPhys_reduction_x m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage IDC-field** — routing CXs carry `idc=0`: `stage.idc = (BASEMUL j).idc`. -/
theorem comRVec_cainxuStage_reduction_idc (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).idc
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).idc :=
  comRVec_routedStageAtPhys_reduction_idc m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage MEAS-field** — routing CXs are unitary leaves (`meas=0`): `stage.meas =
    (BASEMUL j).meas` (all measurements come from the deep base multiplier). -/
theorem comRVec_cainxuStage_reduction_meas (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).meas
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).meas :=
  comRVec_routedStageAtPhys_reduction_meas m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage ONE-Q-field** — routing CXs carry `oneQ=0`: `stage.oneQ = (BASEMUL j).oneQ`. -/
theorem comRVec_cainxuStage_reduction_oneQ (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).oneQ
      = (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).oneQ :=
  comRVec_routedStageAtPhys_reduction_oneQ m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage CNOT-field** — TWO routing CNOTs: `stage.cnot = 2 + (BASEMUL j).cnot`.  The `2`
    is the explicit routing overhead (the two `Gate.CX j (m + cGcLocalCtrl …)` leaves). -/
theorem comRVec_cainxuStage_reduction_cnot (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).cnot
      = 2 + (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).cnot :=
  comRVec_routedStageAtPhys_reduction_cnot m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-- **Cain/Xu stage GATES-field** — TWO routing CX gates: `stage.gates = 2 + (BASEMUL j).gates`. -/
theorem comRVec_cainxuStage_reduction_gates (w n numWin N a m j : Nat) :
    (comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).gates
      = 2 + (comRVec (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))).gates :=
  comRVec_routedStageAtPhys_reduction_gates m j w n (cainxuRoutedPower N a m j)
    (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j))) N numWin

/-! ## §3c. SUPPORT-WIDTH HEADLINE (conditional on the REDUCED per-stage well-typedness). -/

/-- **Physical support width ≤ ambient dim** — the wires actually touched by the prepared
    physical circuit never exceed the ambient register `m + ((n+1) + cGcPhysAnc w (n+1))`.
    CONDITIONAL now on the REDUCED per-stage hypothesis `∀ j < m, BaseComWellTyped (STAGE j)`
    (the framework part discharged via `cainxu_prepared_BaseComWellTyped_of_stages`), which is the
    same granularity as the per-stage resource sum — NOT an opaque whole-circuit assumption. -/
theorem comSupportWidth_cainxu_prepared (w n numWin N a m : Nat)
    (hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)) :
    comSupportWidth (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))
      ≤ m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) :=
  comSupportWidth_le_ambient_of_wellTyped _
    (cainxu_prepared_BaseComWellTyped_of_stages w n numWin N a m hstages)

/-- **Compiled support-width ≤ ambient dim** (conditional on the REDUCED per-stage well-typedness) —
    the wires actually touched by the identity-erased COMPILED circuit `comEraseId PREPARED` never
    exceed the ambient register `dim = m + ((n+1) + cGcPhysAnc w (n+1))`.  Via
    `FormalRV.Resource.comSupportWidth_comEraseId_le_ambient` on the compiled circuit, fed the
    whole-circuit well-typedness `cainxu_prepared_BaseComWellTyped_of_stages` (framework skeleton
    discharged; only the per-stage `BaseComWellTyped (STAGE j)` remains open). -/
theorem comSupportWidth_cainxu_compiled_le (w n numWin N a m : Nat)
    (hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)) :
    comSupportWidth (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
      ≤ m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) :=
  comSupportWidth_comEraseId_le_ambient _
    (cainxu_prepared_BaseComWellTyped_of_stages w n numWin N a m hstages)

/-- **★ SEMANTIC TIE — the compiled (identity-free) prepared circuit has the SAME density
    semantics as the welded circuit**, under the REDUCED per-stage well-typedness hypothesis
    `∀ j < m, BaseComWellTyped (STAGE j)`.  Combined with the semantic factoring capstone, the
    physically compiled circuit still factors `N`.  The framework part of the whole-circuit
    `BaseComWellTyped` (prep-X, H-prefix, QFTinv-suffix, useq/meas fold) is DISCHARGED internally
    via `cainxu_prepared_BaseComWellTyped_of_stages`.

    ⚠ REMAINING OBLIGATION: only the per-stage `BaseComWellTyped (STAGE j)` (a well-typedness proof
    over the full Babbush/Cuccaro/measured-adder wiring of ONE physical stage) is undischarged — the
    documented 2–5 day continuation, the SAME granularity as the per-stage resource count, NOT an
    opaque whole-circuit assumption. -/
theorem cainxu_prepared_compiled_c_eval (w n numWin N a m : Nat)
    (hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
    (ρ : DensityMat (m + ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)))) :
    c_eval (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))) ρ
      = c_eval (Com.useq
          (Com.embedU (shorInitPrep m (n + 1)
            (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
          (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))) ρ :=
  comEraseId_c_eval_of_wellTyped _
    (cainxu_prepared_BaseComWellTyped_of_stages w n numWin N a m hstages) ρ

#verify_clean FormalRV.Audit.CainXu2026.cainxu_prepared_BaseComWellTyped_of_stages
#verify_clean FormalRV.Audit.CainXu2026.baseComWellTyped_cainxuStage_of_base
-- ✅ ★★ RESOURCE analogue of the Cain/Xu stage WT reduction: stage resource vector ⇐ base multiplier
--    + 2 routing CNOTs (the "single remaining object" story now holds for RESOURCE, not just WT):
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_t
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_s
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_h
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_x
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_idc
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_meas
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_oneQ
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_cnot
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxuStage_reduction_gates
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_final_physical_shor_reduction
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_final_physical_shor_prepared_reduction
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_final_physical_shor_reduction_t
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_prepared_reduction_x
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_prepared_reduction_h
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_prepared_reduction_cnot
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_prepared_reduction_s
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_prepared_reduction_t
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_prepared_physical_compiled
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_t
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_h
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_x
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_s
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_cnot
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_idc
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_oneQ
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_gates
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_meas
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_ambientWidth
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_otherOneQ
#verify_clean FormalRV.Audit.CainXu2026.comSupportWidth_cainxu_compiled_le
/-! ## §4. ★★★ ROUND-7 — NESTED-WINDOW RESOURCE FIELD THEOREMS.

    The headline resource story for the COMPILED (identity-erased) circuit `comEraseId PREPARED`,
    with every per-field RHS now expressed as NESTED WINDOW SUMS `∑ j (∑ i pass1 + ∑ i pass2)` over
    the per-window measured core `mulNWindow` — NOT the opaque `∑ (comRVec (STAGE j)).<field>`.

    Each is a CHAIN through the existing per-level reductions:
      compiled_<F>  (compiled = physical of RED; closed except `∑ stages`)
      → `RVec.sum_<F>`             (`(∑ j STAGE).F = ∑ j STAGE.F`)
      → `comRVec_cainxuStage_reduction_<F>`  (`STAGE.F = routing + (BASEMUL j).F`)
      → `comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_<F>`  (`BASEMUL.F = adapters + pass1.F + pass2.F`)
      → `comRVec_cGcMulNPhys_<F>`  (`pass.F = base-identity + ∑ i (mulNWindow i).F`).
    The per-stage closed leaves (routing / adapters `7·(n+1)` etc. / base-identity `0`/`1`) are pulled
    out of `∑ j` via `Finset.sum_add_distrib` + `Finset.sum_const` and collapsed with `omega`.

    RAW vs PHYSICAL.  These are the COMPILED circuit `comEraseId PREPARED`, so identities are ERASED:
    `comRVec_cainxu_compiled_idc = 0`.  Consequently the base-identity leaf that `cGcMulNPhys` carries
    RAW (`+1` on `idc/oneQ/gates` — the structurally-present `Gate.I` node) is NOT emitted here; the
    physical `oneQ`/`gates` already have those identities SUBTRACTED OFF (see `comRVec_cainxu_compiled_
    oneQ`/`_gates`, whose closed leaf idc `3` is subtracted).  The RAW `comRVec PREPARED` would instead
    carry those base-identity leaves (idc > 0).  For `t/x/cnot/h/s/meas` `physical` is the identity, so
    raw and physical agree exactly; only the identity-sensitive fields differ. -/

/-- **★★★ NESTED-WINDOW T-field.**  The compiled literal-T count as a NESTED window sum: closed
    overhead `3·(m−1) + m·(7·(n+1))` (QFTinv literal-T + `m` copies of the per-stage adapter T
    `7·(n+1)`; routing CXs and the base-identity leaf are T-free) plus `∑ j (∑ i pass1.t + ∑ i pass2.t)`
    over the per-window measured cores `mulNWindow`.  RAW = PHYSICAL for T (`physical` preserves T). -/
theorem comRVec_cainxu_compiled_t_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
      = 3 * (m - 1) + m * (7 * (n + 1))
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t)) := by
  rw [comRVec_cainxu_compiled_t, RVec.sum_t]
  rw [Finset.sum_congr rfl (fun j _ => by
    rw [comRVec_cainxuStage_reduction_t, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_t,
        comRVec_cGcMulNPhys_t, comRVec_cGcMulNPhys_t, Nat.zero_add, Nat.zero_add])]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★★★ NESTED-WINDOW H-field.**  Closed overhead `2·m + m·(2·(n+1))` (npar_H + QFTinv `2·m`; `m`
    copies of the per-stage adapter H `2·(n+1)` — the `cGcSwap` Fredkins; routing/base-identity H-free)
    plus the nested per-window sum.  RAW = PHYSICAL for H. -/
theorem comRVec_cainxu_compiled_h_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
      = 2 * m + m * (2 * (n + 1))
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).h)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).h)) := by
  rw [comRVec_cainxu_compiled_h, RVec.sum_h]
  rw [Finset.sum_congr rfl (fun j _ => by
    rw [comRVec_cainxuStage_reduction_h, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_h,
        comRVec_cGcMulNPhys_h, comRVec_cGcMulNPhys_h, Nat.zero_add, Nat.zero_add])]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★★★ NESTED-WINDOW X-field.**  Closed overhead `1 + m·2` (prep X `1`; `m` copies of the
    per-stage adapter X `2`; routing/base-identity X-free) plus the nested per-window sum.
    RAW = PHYSICAL for X. -/
theorem comRVec_cainxu_compiled_x_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
      = 1 + m * 2
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).x)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).x)) := by
  rw [comRVec_cainxu_compiled_x, RVec.sum_x]
  rw [Finset.sum_congr rfl (fun j _ => by
    rw [comRVec_cainxuStage_reduction_x, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_x,
        comRVec_cGcMulNPhys_x, comRVec_cGcMulNPhys_x])]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★★★ NESTED-WINDOW CNOT-field.**  Closed overhead `(3·⌊m/2⌋ + m·(m−1)) + m·2 + m·(14·(n+1))`
    (QFTinv CNOT + `m` copies of the TWO routing CNOTs `2` + `m` copies of the per-stage adapter CNOT
    `14·(n+1)`; base-identity CNOT-free) plus the nested per-window sum.  RAW = PHYSICAL for CNOT. -/
theorem comRVec_cainxu_compiled_cnot_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
      = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot)) := by
  rw [comRVec_cainxu_compiled_cnot, RVec.sum_cnot]
  rw [Finset.sum_congr rfl (fun j _ => by
    rw [comRVec_cainxuStage_reduction_cnot, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_cnot,
        comRVec_cGcMulNPhys_cnot, comRVec_cGcMulNPhys_cnot, Nat.zero_add, Nat.zero_add])]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, smul_eq_mul, smul_eq_mul]
  ring

/-- **★★★ NESTED-WINDOW S-field.**  ALL leaves S-free (prep/npar_H/QFTinv/routing/adapters/base-id),
    so the closed overhead is `0` and the count is EXACTLY the nested per-window sum.
    RAW = PHYSICAL for S. -/
theorem comRVec_cainxu_compiled_s_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
      = ∑ j ∈ Finset.range m,
          ((∑ i ∈ Finset.range numWin,
              (comRVec (FormalRV.Shor.Resource.mulNWindow
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                w n (cainxuRoutedPower N a m j) N numWin
                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).s)
            + (∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n
                  (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                  N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).s)) := by
  rw [comRVec_cainxu_compiled_s, RVec.sum_s]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [comRVec_cainxuStage_reduction_s, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_s,
      comRVec_cGcMulNPhys_s, comRVec_cGcMulNPhys_s, Nat.zero_add]

/-- **★★★ NESTED-WINDOW MEAS-field.**  All unitary leaves (prep/npar_H/QFTinv/routing/adapters/
    base-id) are measurement-free, so the closed overhead is `0` and the static measurement count is
    EXACTLY the nested per-window sum (the measured Babbush/comparator cores).  `physical` preserves
    `meas` (RAW = PHYSICAL). -/
theorem comRVec_cainxu_compiled_meas_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
      = ∑ j ∈ Finset.range m,
          ((∑ i ∈ Finset.range numWin,
              (comRVec (FormalRV.Shor.Resource.mulNWindow
                ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                w n (cainxuRoutedPower N a m j) N numWin
                ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).meas)
            + (∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n
                  (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                  N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).meas)) := by
  rw [comRVec_cainxu_compiled_meas, RVec.sum_meas]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [comRVec_cainxuStage_reduction_meas, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_meas,
      comRVec_cGcMulNPhys_meas, comRVec_cGcMulNPhys_meas, Nat.zero_add, Nat.zero_add, Nat.zero_add]

/-! ### §4b. The IDENTITY-SENSITIVE fields `idc`, `oneQ`, `gates`.

    The per-stage `.oneQ` and `.idc` sums (needed for the Nat-subtracted `oneQ`/`gates` compiled
    projections) reduce to `m·<const> + ∑ j (window-sum pass1 + window-sum pass2)` via the two helper
    lemmas below.  Then the compiled `oneQ`/`gates` field theorems rewrite BOTH sums into nested
    window form and keep the honest Nat subtraction of the erased-identity count. -/

/-- Per-stage `.oneQ` sum as a nested window sum: `m·(9·(n+1)+11) + ∑ j (∑ i pass1.oneQ + ∑ i pass2.oneQ)`.
    (`9·(n+1)+9` adapter one-qubit slots + `1+1` base-identity leaf of the two passes, per stage.) -/
private theorem sum_stages_oneQ_windows (w n numWin N a m : Nat) :
    (∑ j ∈ Finset.range m,
        comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).oneQ
      = m * (9 * (n + 1) + 11)
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).oneQ)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).oneQ)) := by
  rw [RVec.sum_oneQ]
  rw [Finset.sum_congr rfl (fun j _ => by
    rw [comRVec_cainxuStage_reduction_oneQ, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_oneQ,
        comRVec_cGcMulNPhys_oneQ, comRVec_cGcMulNPhys_oneQ])]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- Per-stage `.idc` sum as a nested window sum: `m·9 + ∑ j (∑ i pass1.idc + ∑ i pass2.idc)`.
    (`7` adapter identity leaves + `1+1` base-identity leaf of the two passes, per stage.) -/
private theorem sum_stages_idc_windows (w n numWin N a m : Nat) :
    (∑ j ∈ Finset.range m,
        comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).idc
      = m * 9
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)) := by
  rw [RVec.sum_idc]
  rw [Finset.sum_congr rfl (fun j _ => by
    rw [comRVec_cainxuStage_reduction_idc, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_idc,
        comRVec_cGcMulNPhys_idc, comRVec_cGcMulNPhys_idc])]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **★★★ NESTED-WINDOW IDC-field = 0.**  The identity-erasing compiler pass ERASES every structural
    identity node, so the compiled circuit's physical identity count is `0` — there is NO nested window
    sum (the window base-identity leaves are erased).  RAW `comRVec PREPARED` would instead carry the
    per-window base-identity leaves (raw `idc > 0`); see `sum_stages_idc_windows` for the raw sum. -/
theorem comRVec_cainxu_compiled_idc_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).idc = 0 :=
  comRVec_cainxu_compiled_idc w n numWin N a m

/-- **★★★ NESTED-WINDOW ONE-Q-field.**  The physically-emitted one-qubit total as a NESTED window sum,
    with the erased-identity count SUBTRACTED (compiled `idc = 0`): the positive part carries the
    closed leaves (prep `1`, npar_H `m+1`, QFTinv `3·(m(m−1)/2)+m+2`, per-stage adapter+base-id one-qubit
    `m·(9·(n+1)+11)`) plus `∑ j (∑ i pass1.oneQ + ∑ i pass2.oneQ)`; the subtracted part is the closed
    leaf idc `3` plus the per-stage `m·9 + ∑ j (∑ i pass1.idc + ∑ i pass2.idc)` — the RAW base-identity
    leaves the compiled pass erases.  RAW `comRVec PREPARED` would carry those idc leaves (idc > 0);
    the COMPILED circuit subtracts them here. -/
theorem comRVec_cainxu_compiled_oneQ_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
      = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (comRVec (FormalRV.Shor.Resource.mulNWindow
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).oneQ)
                  + (∑ i ∈ Finset.range numWin,
                      (comRVec (FormalRV.Shor.Resource.mulNWindow
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).oneQ)))
          + (3 * (m * (m - 1) / 2) + m + 2))
        - (3 + (m * 9
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (comRVec (FormalRV.Shor.Resource.mulNWindow
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)
                  + (∑ i ∈ Finset.range numWin,
                      (comRVec (FormalRV.Shor.Resource.mulNWindow
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)))) := by
  rw [comRVec_cainxu_compiled_oneQ, sum_stages_oneQ_windows, sum_stages_idc_windows]

/-- **★★★ NESTED-WINDOW GATES-field.**  The physically-emitted grand total gate count as a NESTED
    window sum, with the erased-identity count SUBTRACTED (compiled `idc = 0`): the positive part
    carries the closed leaves (prep `1`, npar_H `m+1`, QFTinv `(3·(m(m−1)/2)+m+2)+(3·⌊m/2⌋+m·(m−1))`,
    per-stage routing+adapter+base-id gates `m·(2 + (23·(n+1)+9) + 2) = m·(23·(n+1)+13)`) plus
    `∑ j (∑ i pass1.gates + ∑ i pass2.gates)`; the subtracted part is the closed leaf idc `3` plus the
    per-stage `m·9 + ∑ j (∑ i pass1.idc + ∑ i pass2.idc)`.  RAW `comRVec PREPARED` would carry the
    base-identity gate leaves (idc > 0); the COMPILED circuit subtracts them here. -/
theorem comRVec_cainxu_compiled_gates_windows (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
      = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (comRVec (FormalRV.Shor.Resource.mulNWindow
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates)
                  + (∑ i ∈ Finset.range numWin,
                      (comRVec (FormalRV.Shor.Resource.mulNWindow
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates)))
          + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
        - (3 + (m * 9
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (comRVec (FormalRV.Shor.Resource.mulNWindow
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)
                  + (∑ i ∈ Finset.range numWin,
                      (comRVec (FormalRV.Shor.Resource.mulNWindow
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)))) := by
  have hg : (∑ j ∈ Finset.range m,
        comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)).gates
      = m * (23 * (n + 1) + 13)
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (comRVec (FormalRV.Shor.Resource.mulNWindow
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin
                  ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates)
              + (∑ i ∈ Finset.range numWin,
                  (comRVec (FormalRV.Shor.Resource.mulNWindow
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates)) := by
    rw [RVec.sum_gates]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [comRVec_cainxuStage_reduction_gates, comRVec_cGcMulEncodeGateControlledLocalPhys_decomp_gates,
          comRVec_cGcMulNPhys_gates, comRVec_cGcMulNPhys_gates])]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [comRVec_cainxu_compiled_gates, sum_stages_idc_windows, hg]

-- ✅ ★★★ ROUND-7 — NESTED-WINDOW resource field theorems: each compiled (identity-erased) field
--    expressed as `<closed overhead in m,w,n> + ∑ j (∑ i pass1.F + ∑ i pass2.F)` over the per-window
--    measured cores `mulNWindow`, NOT the opaque `∑ (comRVec (STAGE j)).F`.  RAW = PHYSICAL for
--    t/x/cnot/h/s/meas (`physical` is the identity there); `idc = 0` (identities erased); `oneQ`/`gates`
--    subtract the erased base-identity leaves (RAW would carry idc > 0):
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_t_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_h_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_x_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_cnot_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_s_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_meas_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_idc_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_oneQ_windows
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_gates_windows

/-! ## §5. ★★★ ROUND-8 — GADGET-LEVEL RESOURCE FIELD THEOREMS.

    The FINEST-granularity resource story for the COMPILED (identity-erased) circuit `comEraseId
    PREPARED`: the SAME closed-overhead + nested per-`j`/per-window shape as §4, but with each
    per-window measured core `(comRVec (mulNWindow … i)).F` OPENED ONE STRUCTURAL LAYER FURTHER
    (`mulNWindow_eq`, `lookup ; adder ; lookup`) into the TWO deepest measured gadgets

      • `mulNLookup` = `cGcStepLookupPhys` — the Babbush unary-iteration QROM lookup (fires TWICE,
        hence the `2·` coefficient);
      • `mulNAdder`  = `cGidneyModAddRegMeasuredPhysWithResiduals` — the measured Gidney modular
        adder (NO pass-power `a` dependence).

    Each is a ONE-STEP rewrite of the corresponding §4 `_windows` theorem through the per-window
    decomposition `FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_<F>` (`= 2·(lookup).F +
    (adder).F`), applied uniformly under both `∑ i` binders.  So every field's RHS now bottoms out
    at the TWO per-window measured gadgets `mulNLookup` + `mulNAdder`, NOT `mulNWindow` — whose
    per-gadget `comRVec` (together with their WT in `PhysPreparedCapstone`) are the SOLE remaining
    obligations. -/

/-- **★★★ GADGET-LEVEL T-field.**  The §4 nested-window T count with each `(mulNWindow i).t` opened
    to `2·(mulNLookup i).t + (mulNAdder i).t`.  Closed overhead `3·(m−1) + m·(7·(n+1))` unchanged. -/
theorem comRVec_cainxu_compiled_t_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
      = 3 * (m - 1) + m * (7 * (n + 1))
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n (cainxuRoutedPower N a m j) N numWin i)).t
                  + (comRVec (FormalRV.Shor.Resource.mulNAdder
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t))
              + (∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n
                      (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                      N numWin i)).t
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t))) := by
  rw [comRVec_cainxu_compiled_t_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_t]

/-- **★★★ GADGET-LEVEL H-field.**  §4 nested-window H with each `(mulNWindow i).h` opened to
    `2·(mulNLookup i).h + (mulNAdder i).h`.  Closed overhead `2·m + m·(2·(n+1))` unchanged. -/
theorem comRVec_cainxu_compiled_h_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).h
      = 2 * m + m * (2 * (n + 1))
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n (cainxuRoutedPower N a m j) N numWin i)).h
                  + (comRVec (FormalRV.Shor.Resource.mulNAdder
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).h))
              + (∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n
                      (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                      N numWin i)).h
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).h))) := by
  rw [comRVec_cainxu_compiled_h_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_h]

/-- **★★★ GADGET-LEVEL X-field.**  §4 nested-window X with each `(mulNWindow i).x` opened to
    `2·(mulNLookup i).x + (mulNAdder i).x`.  Closed overhead `1 + m·2` unchanged. -/
theorem comRVec_cainxu_compiled_x_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).x
      = 1 + m * 2
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n (cainxuRoutedPower N a m j) N numWin i)).x
                  + (comRVec (FormalRV.Shor.Resource.mulNAdder
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).x))
              + (∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n
                      (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                      N numWin i)).x
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).x))) := by
  rw [comRVec_cainxu_compiled_x_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_x]

/-- **★★★ GADGET-LEVEL CNOT-field.**  §4 nested-window CNOT with each `(mulNWindow i).cnot` opened to
    `2·(mulNLookup i).cnot + (mulNAdder i).cnot`.  Closed overhead
    `(3·⌊m/2⌋ + m·(m−1)) + m·2 + m·(14·(n+1))` unchanged. -/
theorem comRVec_cainxu_compiled_cnot_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
      = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
        + ∑ j ∈ Finset.range m,
            ((∑ i ∈ Finset.range numWin,
                (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n (cainxuRoutedPower N a m j) N numWin i)).cnot
                  + (comRVec (FormalRV.Shor.Resource.mulNAdder
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot))
              + (∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n
                      (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                      N numWin i)).cnot
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot))) := by
  rw [comRVec_cainxu_compiled_cnot_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_cnot]

/-- **★★★ GADGET-LEVEL S-field.**  §4 nested-window S with each `(mulNWindow i).s` opened to
    `2·(mulNLookup i).s + (mulNAdder i).s`.  Closed overhead `0` (all leaves S-free). -/
theorem comRVec_cainxu_compiled_s_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).s
      = ∑ j ∈ Finset.range m,
          ((∑ i ∈ Finset.range numWin,
              (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin i)).s
                + (comRVec (FormalRV.Shor.Resource.mulNAdder
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n N numWin
                    ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).s))
            + (∑ i ∈ Finset.range numWin,
                (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin i)).s
                  + (comRVec (FormalRV.Shor.Resource.mulNAdder
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).s))) := by
  rw [comRVec_cainxu_compiled_s_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_s]

/-- **★★★ GADGET-LEVEL MEAS-field.**  §4 nested-window MEAS with each `(mulNWindow i).meas` opened to
    `2·(mulNLookup i).meas + (mulNAdder i).meas`.  Closed overhead `0` (all unitary leaves
    measurement-free); the measurements are the TWO measured Babbush lookups + the measured adder. -/
theorem comRVec_cainxu_compiled_meas_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).meas
      = ∑ j ∈ Finset.range m,
          ((∑ i ∈ Finset.range numWin,
              (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                  ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                  w n (cainxuRoutedPower N a m j) N numWin i)).meas
                + (comRVec (FormalRV.Shor.Resource.mulNAdder
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n N numWin
                    ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).meas))
            + (∑ i ∈ Finset.range numWin,
                (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                    ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                    w n
                    (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                    N numWin i)).meas
                  + (comRVec (FormalRV.Shor.Resource.mulNAdder
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n N numWin
                      ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).meas))) := by
  rw [comRVec_cainxu_compiled_meas_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_meas]

/-- **★★★ GADGET-LEVEL GATES-field.**  §4 nested-window GATES with each `(mulNWindow i).gates` opened
    to `2·(mulNLookup i).gates + (mulNAdder i).gates`, in BOTH the positive nested-window sum AND the
    subtracted erased-identity `idc` sums.  The closed overhead + the honest Nat subtraction of the
    erased base-identity count are UNCHANGED. -/
theorem comRVec_cainxu_compiled_gates_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
      = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n (cainxuRoutedPower N a m j) N numWin i)).gates
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates))
                  + (∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n
                          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                          N numWin i)).gates
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates))))
          + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
        - (3 + (m * 9
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n (cainxuRoutedPower N a m j) N numWin i)).idc
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc))
                  + (∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n
                          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                          N numWin i)).idc
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc))))) := by
  rw [comRVec_cainxu_compiled_gates_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_gates,
    FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_idc]

/-- **★★★ GADGET-LEVEL ONE-Q-field.**  §4 nested-window ONE-Q with each `(mulNWindow i).oneQ` opened
    to `2·(mulNLookup i).oneQ + (mulNAdder i).oneQ`, in BOTH the positive nested-window sum AND the
    subtracted erased-identity `idc` sums.  The closed overhead + the honest Nat subtraction of the
    erased base-identity count are UNCHANGED. -/
theorem comRVec_cainxu_compiled_oneQ_gadgets (w n numWin N a m : Nat) :
    (comRVec (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1)
          (FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))))
        (FormalRV.Shor.MeasuredQPECircuit.measuredQPE_var_lsb_from_stageAt m
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).oneQ
      = (1 + (m + 1) + (m * (9 * (n + 1) + 11)
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n (cainxuRoutedPower N a m j) N numWin i)).oneQ
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).oneQ))
                  + (∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n
                          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                          N numWin i)).oneQ
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).oneQ))))
          + (3 * (m * (m - 1) / 2) + m + 2))
        - (3 + (m * 9
            + ∑ j ∈ Finset.range m,
                ((∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n (cainxuRoutedPower N a m j) N numWin i)).idc
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc))
                  + (∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n
                          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                          N numWin i)).idc
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc))))) := by
  rw [comRVec_cainxu_compiled_oneQ_windows]
  simp only [FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_oneQ,
    FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_idc]

-- ✅ ★★★ ROUND-8 — GADGET-LEVEL resource field theorems: each compiled (identity-erased) field's
--    per-window measured core `(mulNWindow i).F` OPENED one structural layer further to the TWO deepest
--    measured gadgets `2·(mulNLookup i).F + (mulNAdder i).F` (Babbush lookup fires twice + measured
--    Gidney adder), via `comRVec_mulNWindow_decomp_<F>`.  Every field's RHS now bottoms out at the two
--    per-window measured gadgets, NOT `mulNWindow`; their per-gadget `comRVec` is the SOLE remaining
--    obligation.  For `oneQ`/`gates` BOTH the positive sum AND the subtracted `idc` sum are opened:
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_t_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_h_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_x_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_cnot_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_s_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_meas_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_gates_gadgets
#verify_clean FormalRV.Audit.CainXu2026.comRVec_cainxu_compiled_oneQ_gadgets

end FormalRV.Audit.CainXu2026
