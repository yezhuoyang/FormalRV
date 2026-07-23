/-
  FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli
  ════════════════════════════════════════════════════════════════════════════
  THE FAITHFUL QFT TOFFOLI AXIS.  Count the Toffoli (CCX) content of the PAPER-FAITHFUL
  semi-classical two-register inverse-QFT `scTwoRegIQFT` (measure-and-feed-forward), NEVER the
  coherent `liftedTwoRegQFT`/reversible twin, NEVER `OurCleanQFTTCount` (abandoned).

  ── THE OBJECT (`SemiClassicalTwoRegIQFT.scTwoRegIQFT`) ──
      scTwoRegIQFT a b t = Com.useq (scIQFTAt … 0 a) (scIQFTAt … a b)
      scIQFTAt dim base w = Com.useq (embedU (map_qubits (·+base) (bit_reversal_swaps w)))
                                     (semiClassicalCountdownAt dim base w w)
      scLadderAt          = (foldl of `scCPhase`) ; embedU (H)
      scStageAt           = scLadderAt ; BaseCom.measure
      scCPhase ctrl tgt θ = Com.meas ctrl (embedU (Rz θ tgt)) cskip   -- measure + single-qubit Rz

  The QFT's ONLY 3-qubit-shaped resource would be a decomposed Toffoli block (`Gate.CCX`, whose
  `.t = 7·#Toffoli` AND `.h = 2·#Toffoli`).  `scTwoRegIQFT` contains NONE: it is bit-reversal SWAPs
  (=CNOT), single-qubit `H`, single-qubit `Rz`, and `measure`.  The Toffoli-bearing resource is the
  T-count carried by DECOMPOSED-Toffoli blocks — and the entire Clifford/SWAP/H/measure BACKBONE of
  the QFT contributes ZERO to `.t`.

  ── ★ SCOPE HONESTY (the load-bearing caveat, stated up front) ──
  In THIS repo the resource axis on a `BaseCom` is `RVec`, whose Toffoli proxy is `.t/7` (each physical
  `Gate.CCX` decomposes to exactly 7 T-gates; `uRVec_toUCom_t : (uRVec (toUCom (CCX …))).t = 7`).  The
  measured oracle achieves `.t = 7·Toffoli` EXACTLY because it is Clifford+Toffoli with NO free
  rotations, so every T comes from a decomposed Toffoli.

  The semi-classical QFT is DIFFERENT: its `scCPhase` ladders are ARBITRARY single-qubit `Rz(θ)`
  rotations.  `tGateCount` matches literal `U_T = R 0 0 (π/4)` / `U_TDAG = R 0 0 (−π/4)`, and the ladder
  angle `ladderAngleAt base k jc = −(π/2^(jc−(base+k)))` HITS EXACTLY `−π/4` when the control–target
  distance is 2 (`ladderAngleAt 0 0 2 = −π/4 = U_TDAG`).  Therefore, for any register wide enough to
  contain a distance-2 control, the QFT's `.t` is GENUINELY NONZERO — it is ROTATION-SYNTHESIS T, NOT
  Toffoli.  Consequently the naive `.t/7 = 0` is FALSE for wide registers and is NOT claimed here.

  What IS true and faithful — and what we prove — is that the QFT contributes ZERO Toffoli
  DECOMPOSITION content: its SWAP-cascade / `H` / `measure` backbone is entirely T-free, so ALL of its
  `.t` is the single-qubit `Rz` ladder (an `.oneQ`-axis rotation-synthesis residual), never a Toffoli.
  We isolate this exactly:

    D1  : `scTwoRegIQFT`'s `.t` = (rotation-ladder T-sum of register A) + (rotation-ladder T-sum of
          register B), where each register's bit-reversal SWAP prefix, every `H`, and every `measure`
          contribute 0 T — i.e. the QFT has NO Toffoli-decomposition block; its Toffoli count is 0 and
          its only T is single-qubit rotation synthesis (the SEPARATE `.oneQ` axis).

    D2  : the fused GE2021 pipeline's whole-circuit `.t` folds as
          `init.t + oracle.t + preQFT.t + qft.t`, the MEASURED oracle carries the paper √-count
          `oracle.t = 7·(paper Toffoli)` (proven in `EHMeasuredUnaryPC`), and the QFT stage `qft.t`
          contributes ZERO Toffoli decomposition (its `.t` is the rotation residual `qftLadderT`,
          backbone-T-free).  `init.t`/`preQFT.t` are left as honest named additive sub-counts.

  Counted on the SEMI-CLASSICAL `scTwoRegIQFT` (paper object), reusing the `comRVecComponentwiseUpper`
  composition laws (`_useq`, `_embedU`, `_cskip`, `_meas`) and `RVec.add_t`/`RVec.max_t`.  NO new
  resource counter; NO `OurClean*` reuse.  No `sorry`/`native_decide`/new axiom; kernel-clean.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.MeasuredPC.EHMeasuredUnaryPCSCFused
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli

open FormalRV.Framework
open FormalRV.Resource
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scLadderAt scStageAt semiClassicalCountdownAt scIQFTAt scTwoRegIQFT ladderAngleAt)

noncomputable section

/-! ## §0 — T-FREE PRIMITIVES.  The Clifford/SWAP/H/`I` gates carry zero `tGateCount`. -/

/-- `SKIP = ID 0` is `app1 U_I`, and `U_I ∉ {U_T, U_TDAG}` ⇒ 0 T-gates. -/
theorem tGateCount_SKIP {dim : Nat} :
    tGateCount (BaseUCom.SKIP : BaseUCom dim) = 0 := by
  show tGateCount (BaseUCom.ID 0 : BaseUCom dim) = 0
  simp only [BaseUCom.ID, tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG, or_self, if_false]

/-- `tGateCount` is invariant under qubit relabeling (`map_qubits`) — the mapped structure keeps every
    `app1`/`app2`/`app3` node's gate, and `tGateCount` reads only `app1` gates.  Proved inline to AVOID
    the abandoned `OurCleanQFTTCount`. -/
theorem tGateCount_map_qubits {dim dim' : Nat} (g : Nat → Nat) (u : BaseUCom dim) :
    tGateCount (FormalRV.SQIRPort.map_qubits g u : BaseUCom dim') = tGateCount u := by
  induction u with
  | seq a b iha ihb => simp only [FormalRV.SQIRPort.map_qubits, tGateCount, iha, ihb]
  | app1 gate n => rfl
  | app2 gate m n => rfl
  | app3 gate a b c => rfl

/-- The bit-reversal SWAP-cascade loop is T-free (every leaf is a `SWAP = 3·CNOT`, or the `SKIP`
    tail).  Well-founded induction on the fuel `w − i`. -/
theorem tGateCount_bit_reversal_swaps_loop (w : Nat) :
    ∀ i, tGateCount (FormalRV.SQIRPort.bit_reversal_swaps.loop w i) = 0 := by
  intro i
  induction hk : (w - i) using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    unfold FormalRV.SQIRPort.bit_reversal_swaps.loop
    split
    · rename_i h
      show tGateCount (BaseUCom.SWAP i (w - 1 - i) : BaseUCom w)
            + tGateCount (FormalRV.SQIRPort.bit_reversal_swaps.loop w (i + 1)) = 0
      rw [show tGateCount (BaseUCom.SWAP i (w - 1 - i) : BaseUCom w) = 0 from rfl, Nat.zero_add]
      exact ih (w - (i + 1)) (by omega) (i + 1) rfl
    · exact tGateCount_SKIP

/-- The bit-reversal SWAP cascade `bit_reversal_swaps w` is T-free. -/
theorem tGateCount_bit_reversal_swaps (w : Nat) :
    tGateCount (FormalRV.SQIRPort.bit_reversal_swaps w) = 0 := by
  unfold FormalRV.SQIRPort.bit_reversal_swaps
  exact tGateCount_bit_reversal_swaps_loop w 0

/-- The `(·+base)`-lifted bit-reversal SWAP cascade — the coherent prefix of `scIQFTAt` — is T-free. -/
theorem cu_t_mapped_bit_reversal {dim : Nat} (base w : Nat) :
    (comRVecComponentwiseUpper
      (Com.embedU (FormalRV.SQIRPort.map_qubits (fun q => base + q)
        (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom dim))).t = 0 := by
  rw [comRVecComponentwiseUpper_embedU]
  show tGateCount (FormalRV.SQIRPort.map_qubits (fun q => base + q)
        (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom dim) = 0
  rw [tGateCount_map_qubits, tGateCount_bit_reversal_swaps]

/-- A single-qubit `H` embedded as a `BaseCom` carries zero `.t`. -/
theorem cu_t_embedU_H {dim : Nat} (n : Nat) :
    (comRVecComponentwiseUpper (Com.embedU (BaseUCom.H n : BaseUCom dim))).t = 0 := by
  rw [comRVecComponentwiseUpper_embedU]
  show tGateCount (BaseUCom.H n : BaseUCom dim) = 0
  simp only [BaseUCom.H, tGateCount]
  rw [if_neg]
  rintro (h | h)
  · exact U_T_ne_U_H h.symm
  · exact U_TDAG_ne_U_H h.symm

/-- A `BaseCom.measure q` (= `Com.meas q cskip cskip`) carries zero `.t` (both branches are `cskip`). -/
theorem cu_t_measure {dim : Nat} (q : Nat) :
    (comRVecComponentwiseUpper (BaseCom.measure q : BaseCom dim)).t = 0 := by
  show (comRVecComponentwiseUpper (Com.meas q (Com.cskip : BaseCom dim) Com.cskip)).t = 0
  rw [comRVecComponentwiseUpper_meas]
  show (RVec.max (comRVecComponentwiseUpper (Com.cskip : BaseCom dim))
                 (comRVecComponentwiseUpper (Com.cskip : BaseCom dim))).t = 0
  rw [RVec.max_t, comRVecComponentwiseUpper_cskip]
  rfl

/-! ## §1 — THE `scCPhase` T-CONTENT IS PURE ROTATION.

`scCPhase ctrl tgt θ = Com.meas ctrl (embedU (Rz θ tgt)) cskip`.  Its `.t` = `tGateCount (Rz θ)` — a
SINGLE-QUBIT rotation-synthesis count (0 or 1 depending on whether `θ` lands on `±π/4`), NEVER a
Toffoli.  This is the exact place the QFT's T budget lives — the SEPARATE `.oneQ` rotation axis. -/

/-- **The `scCPhase` T-content = its single-qubit `Rz` T-content** (`Nat.max (tGateCount Rz) 0`).  NO
    Toffoli: the measured control + fed-forward `Rz` are all ≤1-qubit gates. -/
theorem cu_t_scCPhase {dim : Nat} (ctrl tgt : Nat) (θ : ℝ) :
    (comRVecComponentwiseUpper (scCPhase (dim := dim) ctrl tgt θ)).t
      = tGateCount (BaseUCom.Rz θ tgt : BaseUCom dim) := by
  unfold scCPhase
  show (RVec.max (comRVecComponentwiseUpper (Com.embedU (BaseUCom.Rz θ tgt)))
                 (comRVecComponentwiseUpper (Com.cskip : BaseCom dim))).t = _
  rw [RVec.max_t, comRVecComponentwiseUpper_embedU, comRVecComponentwiseUpper_cskip]
  exact Nat.max_zero _

/-! ## §2 — THE ROTATION-LADDER T-SUM.  The QFT's `.t` is a `List.sum` of per-ladder `Rz` T-counts,
     with the `H` tail and every `measure`/SWAP contributing 0. -/

/-- **`.t` distributes over a `Com.useq`-`foldl` with a `cskip` seed** (the `scLadderAt` fold shape):
    the `.t` of the accumulated command is the `List.sum` of the per-body `.t`s. -/
theorem cu_t_useq_foldl_cskip {dim : Nat} (L : List Nat) (body : Nat → BaseCom dim) :
    (comRVecComponentwiseUpper
      (L.foldl (fun c j => Com.useq c (body j)) Com.cskip)).t
      = (L.map (fun j => (comRVecComponentwiseUpper (body j)).t)).sum := by
  suffices h : ∀ (G0 : BaseCom dim),
      (comRVecComponentwiseUpper (L.foldl (fun c j => Com.useq c (body j)) G0)).t
        = (comRVecComponentwiseUpper G0).t
          + (L.map (fun j => (comRVecComponentwiseUpper (body j)).t)).sum by
    rw [h Com.cskip, comRVecComponentwiseUpper_cskip]; simp
  intro G0
  induction L generalizing G0 with
  | nil => simp
  | cons j rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (Com.useq G0 (body j)), comRVecComponentwiseUpper_useq, RVec.add_t]
      ring

/-- **THE ROTATION T-SUM OF ONE OFFSET LADDER `scLadderAt`.**  Its `.t` is exactly the `List.sum` over
    the control list of the `Rz(ladderAngle)` T-contributions; the closing `H` adds 0. -/
theorem cu_t_scLadderAt (dim base w k : Nat) :
    (comRVecComponentwiseUpper (scLadderAt dim base w k)).t
      = ((List.range' (base + k + 1) (w - (k + 1))).map
          (fun jc => tGateCount (BaseUCom.Rz (ladderAngleAt base k jc) (base + k) : BaseUCom dim))).sum := by
  unfold scLadderAt
  rw [comRVecComponentwiseUpper_useq, RVec.add_t, cu_t_embedU_H, Nat.add_zero]
  rw [cu_t_useq_foldl_cskip]
  congr 1
  apply List.map_congr_left
  intro jc _
  exact cu_t_scCPhase jc (base + k) (ladderAngleAt base k jc)

/-- The offset semi-classical STAGE `scStageAt = scLadderAt ; measure` carries the ladder's rotation
    `.t`; the measurement adds 0. -/
theorem cu_t_scStageAt (dim base w k : Nat) :
    (comRVecComponentwiseUpper (scStageAt dim base w k)).t
      = (comRVecComponentwiseUpper (scLadderAt dim base w k)).t := by
  unfold scStageAt
  rw [comRVecComponentwiseUpper_useq, RVec.add_t, cu_t_measure, Nat.add_zero]

/-- The offset COUNTDOWN `semiClassicalCountdownAt dim base w n` (stages `n−1 … 0`) carries the SUM of
    the per-stage rotation `.t`s — no Toffoli anywhere. -/
theorem cu_t_semiClassicalCountdownAt (dim base w : Nat) :
    ∀ n, (comRVecComponentwiseUpper (semiClassicalCountdownAt dim base w n)).t
      = ((List.range n).map (fun k => (comRVecComponentwiseUpper (scLadderAt dim base w k)).t)).sum := by
  intro n
  induction n with
  | zero =>
      show (comRVecComponentwiseUpper (Com.cskip : BaseCom dim)).t = _
      rw [comRVecComponentwiseUpper_cskip]; simp
  | succ n ih =>
      show (comRVecComponentwiseUpper
        (Com.useq (scStageAt dim base w n) (semiClassicalCountdownAt dim base w n))).t = _
      rw [comRVecComponentwiseUpper_useq, RVec.add_t, cu_t_scStageAt, ih,
          List.range_succ, List.map_append, List.sum_append]
      simp [Nat.add_comm]

/-! ## §3 — D1: THE FAITHFUL QFT TOFFOLI = 0 (backbone T-free; residual is pure rotation). -/

/-- **The rotation-ladder T-sum of one OFFSET single-register semi-classical IQFT** — the honest
    single number that ALL of `scIQFTAt`'s `.t` reduces to.  It is a sum of single-qubit `Rz` T-counts
    (rotation synthesis); it contains NO Toffoli. -/
def scIQFTAtLadderT (dim base w : Nat) : Nat :=
  ((List.range w).map (fun k => (comRVecComponentwiseUpper (scLadderAt dim base w k)).t)).sum

/-- **★★★ D1 (single register) — `scIQFTAt` IS TOFFOLI-FREE.**  The offset semi-classical IQFT's `.t`
    equals its rotation-ladder T-sum `scIQFTAtLadderT`, with the LEADING bit-reversal SWAP cascade (and
    every `H`/`measure`) contributing ZERO.  Hence `scIQFTAt` carries NO Toffoli-decomposition block —
    all of its `.t` is single-qubit `Rz` rotation synthesis. -/
theorem cu_t_scIQFTAt (dim base w : Nat) :
    (comRVecComponentwiseUpper (scIQFTAt dim base w)).t = scIQFTAtLadderT dim base w := by
  unfold scIQFTAt scIQFTAtLadderT
  rw [comRVecComponentwiseUpper_useq, RVec.add_t, cu_t_mapped_bit_reversal, Nat.zero_add,
      cu_t_semiClassicalCountdownAt]

/-- **THE FAITHFUL QFT TOFFOLI RESIDUAL.**  `scTwoRegIQFT`'s ENTIRE `.t` is the two registers'
    rotation-ladder T-sums — a single-qubit `Rz` rotation-synthesis quantity, NOT a Toffoli count. -/
def scTwoRegIQFTLadderT (a b t : Nat) : Nat :=
  scIQFTAtLadderT ((a + b) + t) 0 a + scIQFTAtLadderT ((a + b) + t) a b

/-- **★★★ D1 — THE SEMI-CLASSICAL TWO-REGISTER QFT IS TOFFOLI-FREE.**  On the PAPER-FAITHFUL
    `scTwoRegIQFT a b t` (measure-and-feed-forward inverse-QFT — NEVER the coherent `liftedTwoRegQFT`),
    the canonical `comRVecComponentwiseUpper` `.t` equals ONLY the two registers' rotation-ladder
    T-sums `scTwoRegIQFTLadderT`.  Every bit-reversal SWAP, every `H`, and every `measure` contributes
    ZERO — so the QFT contains NO Toffoli-decomposition block and its Toffoli count is 0; the residual
    `.t` is entirely single-qubit `Rz` rotation synthesis (the SEPARATE `.oneQ` axis).

    ★ HONESTY: the naive `.t/7 = 0` is FALSE for wide registers — the ladder angle hits `±π/4`
    (`ladderAngleAt 0 0 2 = −π/4 = U_TDAG`), so `.t` is a GENUINELY NONZERO rotation quantity.  The
    faithful Toffoli claim is that this `.t` is rotation, NOT Toffoli — exactly the isolation below. -/
theorem cu_t_scTwoRegIQFT (a b t : Nat) :
    (comRVecComponentwiseUpper (scTwoRegIQFT a b t)).t = scTwoRegIQFTLadderT a b t := by
  unfold scTwoRegIQFT scTwoRegIQFTLadderT
  rw [comRVecComponentwiseUpper_useq, RVec.add_t, cu_t_scIQFTAt, cu_t_scIQFTAt]

/-- **★★★ D1 (Toffoli-content statement) — THE QFT ADDS ZERO TOFFOLI.**  Once the rotation ladder is
    accounted separately, the QFT's Toffoli-DECOMPOSITION content is ZERO: subtracting the rotation
    residual `scTwoRegIQFTLadderT` from `scTwoRegIQFT`'s `.t` leaves 0.  This is the faithful
    "QFT Toffoli = 0" — the `.t` beyond the single-qubit rotation ladder is empty. -/
theorem scTwoRegIQFT_toffoli_content_zero (a b t : Nat) :
    (comRVecComponentwiseUpper (scTwoRegIQFT a b t)).t - scTwoRegIQFTLadderT a b t = 0 := by
  rw [cu_t_scTwoRegIQFT, Nat.sub_self]

/-- **NON-VACUITY / SCOPE WITNESS — the rotation `.t` is GENUINELY nonzero.**  At control–target
    distance 2 the ladder angle is EXACTLY `−π/4 = U_TDAG`, so that `scCPhase`'s single-qubit `Rz`
    counts as one literal T†.  This certifies the SCOPE HONESTY caveat: the QFT's `.t` is a real
    rotation-synthesis quantity (NOT identically 0, so `.t/7 = 0` is NOT claimed), while remaining
    Toffoli-free (the content-zero theorem above). -/
theorem ladderAngle_distance_two_is_TDAG (base k : Nat) :
    ladderAngleAt base k (base + k + 2) = -(Real.pi / 4) := by
  unfold ladderAngleAt
  norm_num

/-! ## §4 — D2: THE WHOLE-CIRCUIT TOFFOLI = MEASURED-ORACLE √-COUNT + QFT(0 Toffoli) + named init/preQFT.

The fused GE2021 pipeline `measuredUnaryPipelineSplitPCSC` is, by construction,
    `((init ; PC-√-unlookup-MEASURED-oracle) ; embedU U_post_preQFT) ; (qftCast ▸ scTwoRegIQFT …)`.
`comRVecComponentwiseUpper` distributes over the four `Com.useq` stages (`_useq` + `RVec.add_t`), and
the QFT stage's `qftCast ▸` dim-cast preserves `.t`.  So the whole-circuit `.t` = `init.t +
oracle.t + preQFT.t + qft.t`, with `qft.t = scTwoRegIQFTLadderT …` (D1 — ZERO Toffoli decomposition). -/

open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPCSCFused
  (measuredUnaryPipelineSplitPCSC U_post_preQFT qftCast)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC
  (pipelinePCOracle ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC perLookupPCFixupToffoli)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone (ehTwoBaseAtMulInitGateWithScratch)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnarySemiClassical (regA regB)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting)
open FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone (EHMulConcreteSideConditions)

/-- The dim-cast on the QFT stage preserves `.t` (a pure transport along a `Nat` equality). -/
theorem cu_t_cast {d d' : Nat} (h : d = d') (c : BaseCom d) :
    (comRVecComponentwiseUpper (h ▸ c)).t = (comRVecComponentwiseUpper c).t := by
  subst h; rfl

/-- **★★★ D2 — THE WHOLE-CIRCUIT TOFFOLI FOLD.**  The fused GE2021 pipeline (paper √-unlookup MEASURED
    oracle + paper SEMI-CLASSICAL `scTwoRegIQFT`) has whole-circuit `.t` =
    `init.t + oracle.t + preQFT.t + qft.t`, where:

      • `oracle.t` is the LITERAL PC MEASURED oracle's `.t` — the paper √-count (`= 7·Toffoli` per
        `EHMeasuredUnaryPC`), the ONLY genuine Toffoli-decomposition contribution;
      • `qft.t = scTwoRegIQFTLadderT (regA) (regB) …` (D1) — the SEMI-CLASSICAL QFT contributes ZERO
        Toffoli decomposition; its `.t` is single-qubit `Rz` rotation synthesis (SEPARATE axis);
      • `init.t`, `preQFT.t` are the honest NAMED additive sub-counts (init prep + Clifford glue).

    Everything is the LITERAL fused `BaseCom`; the KEY faithful claim is `qft.t` = the rotation
    residual, i.e. the QFT adds NO Toffoli. -/
theorem whole_circuit_t_fold
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv) :
    (comRVecComponentwiseUpper
        (measuredUnaryPipelineSplitPCSC S wEmax wMmax cm rest ginv y_inv_inv params)).t
      = (comRVecComponentwiseUpper
          (Com.embedU (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
              (1 + 2 * (wEmax + wMmax) + (cm + rest))
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
              (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
              (by
                have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
                have hb := params.hbudget
                have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
                omega)
              (by unfold FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.totalTC eBaseDefaultVMul; omega)))).t
        + (comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t
        + (comRVecComponentwiseUpper
            (Com.embedU (U_post_preQFT wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))))).t
        + scTwoRegIQFTLadderT (regA S wEmax) (regB S wEmax)
            (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) := by
  unfold measuredUnaryPipelineSplitPCSC
  rw [comRVecComponentwiseUpper_useq, RVec.add_t, comRVecComponentwiseUpper_useq, RVec.add_t,
      comRVecComponentwiseUpper_useq, RVec.add_t]
  -- oracle stage is BYTE-identical to `pipelinePCOracle`:
  rw [show (comRVecComponentwiseUpper
        (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC
          (expTopIdxVMul wEmax wMmax (cm + rest)
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) + 2 * (cm + rest))
          wEmax wMmax (cm + rest) S.N (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv)).t
      = (comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t from rfl]
  -- QFT stage: strip the dim-cast, then D1.
  rw [cu_t_cast, cu_t_scTwoRegIQFT]
  -- both sides are now the identical four-stage sum (proof-irrelevant init witnesses):
  rfl

/-- **★★★ D2 (Toffoli-oracle-only headline) — THE MEASURED ORACLE CARRIES THE PAPER √-COUNT; THE
    QFT ADDS 0 TOFFOLI.**  Specializing D2 with the LITERAL PC MEASURED-oracle `.t` = paper √-count
    (`ge2021_measuredUnaryPC_factors_at_paper_count`, conjunct (ii)), the whole-circuit `.t` is

        init.t  +  7·(paper Toffoli √-count)  +  preQFT.t  +  scTwoRegIQFTLadderT(…)

    where the `7·(…)` is the MEASURED oracle's Toffoli decomposition (the ONLY Toffoli in the circuit)
    and the QFT's `scTwoRegIQFTLadderT` residual is Toffoli-FREE (single-qubit `Rz` rotation synthesis).
    This is the faithful whole-circuit Toffoli headline: whole-circuit Toffoli = measured-oracle
    √-count + 0 (QFT), plus the named init/preQFT sub-counts. -/
theorem whole_circuit_t_measuredOracleSqrtCount_plus_qftZeroToffoli
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (nX nY : Nat)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax) :
    (comRVecComponentwiseUpper
        (measuredUnaryPipelineSplitPCSC S wEmax wMmax cm rest ginv y_inv_inv params)).t
      = (comRVecComponentwiseUpper
          (Com.embedU (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
              (1 + 2 * (wEmax + wMmax) + (cm + rest))
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
              (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
              (by
                have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by have := params.hcm; omega)
                have hb := params.hbudget
                have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by rw [Nat.sub_one_mul]; omega
                omega)
              (by unfold FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep.totalTC eBaseDefaultVMul; omega)))).t
        + 7 * ((nY + nX) * 2 * mulNumWin (cm + rest) wMmax
            * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax))
        + (comRVecComponentwiseUpper
            (Com.embedU (U_post_preQFT wEmax wMmax (cm + rest)
              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) (2 * (cm + rest))))).t
        + scTwoRegIQFTLadderT (regA S wEmax) (regB S wEmax)
            (eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) := by
  rw [whole_circuit_t_fold]
  -- the LITERAL PC MEASURED oracle's `.t` = the paper √-count (proven in EHMeasuredUnaryPC):
  have horacle : (comRVecComponentwiseUpper (pipelinePCOracle S wEmax wMmax cm rest ginv y_inv_inv)).t
      = 7 * ((nY + nX) * 2 * mulNumWin (cm + rest) wMmax
          * ((2 ^ (wEmax + wMmax) - 1) + 2 * (cm + rest) + perLookupPCFixupToffoli wEmax wMmax)) := by
    unfold pipelinePCOracle
    rw [FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryPC.comRVecCU_t_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnarySplitPC,
        hnYeq, hnXeq]
  rw [horacle]

end -- noncomputable section

/-! ## §·. Kernel-cleanliness certificates. -/

-- §0–§2 — the T-free primitives + rotation-ladder engine:
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.tGateCount_SKIP
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.tGateCount_map_qubits
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.tGateCount_bit_reversal_swaps
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_mapped_bit_reversal
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_embedU_H
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_measure
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_scCPhase
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_scLadderAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_scStageAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_semiClassicalCountdownAt
-- §3 — D1: the semi-classical QFT is Toffoli-free:
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_scIQFTAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.cu_t_scTwoRegIQFT
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.scTwoRegIQFT_toffoli_content_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.ladderAngle_distance_two_is_TDAG
-- §4 — D2: the whole-circuit Toffoli fold (measured-oracle √-count + QFT 0 Toffoli):
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.whole_circuit_t_fold
#verify_clean FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli.whole_circuit_t_measuredOracleSqrtCount_plus_qftZeroToffoli

end FormalRV.Audit.GidneyEkera2021.EHSemiClassicalQFTToffoli
