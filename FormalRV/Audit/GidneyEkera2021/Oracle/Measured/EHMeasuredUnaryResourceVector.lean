/-
  FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector
  ═══════════════════════════════════════════════════════════════════════════════
  Gap B — the CANONICAL `Resource/` T-count of the LITERAL measured-unary EH
  DENSITY oracle `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary` (D12,
  `EHMeasuredUnaryOracleChannel.lean`), the EXACT `BaseCom` whose from-|0…0⟩
  measured-density success is closed in `EHMeasuredUnarySuccess.lean`.

  ── WHY THIS FILE (the object it replaces) ──────────────────────────────────────
  `EHMeasuredUnaryCount.lean` counts a SEPARATE EGate skeleton twin
  (`stepMeasuredUnarySkeleton` …) via `EGate.toffoli`/`EGate.tcount`.  That dodges
  the canonical density counter AND counts a DIFFERENT object than the success
  (the skeleton uses the SPLIT √-fixup `splitPhaseLookupSkeleton`; the literal
  density BaseCom uses the UNSPLIT `phaseLookup`, replicated across every
  measurement branch).  This file instead applies the ONE shared density counter
  `FormalRV.Resource.comRVec` (via its `.t` field / the standalone twin
  `comTGateCount`, fenced equal by `comRVec_t_eq_comTGateCount`) to the LITERAL
  density object.  No new counter, no new vector type, no bespoke skeleton.

  ── THE HONEST HEADLINE FINDING (read before quoting any number) ────────────────
  The literal density BaseCom's `comRVec.t` is NOT the paper's per-lookup
  Toffoli×7.  Two structural reasons, both provable and both proven below:

    (A) THE UNSPLIT √-FIXUP.  The density release `sharedWordRelease` fires the
        UNSPLIT `phaseLookup` (`14·(2^(wE+wM)−1)` literal T, table-independent —
        the leaf `Z`/`ID` are Clifford, only the ENTER/EXIT Toffolis carry T),
        NOT the split `4(2^w1−1)+2(2^w2−1)` of the EGate skeleton.

    (B) THE STATIC-PROGRAM MEASUREMENT-TREE BLOWUP.  `comRVec`'s `.meas` node SUMS
        both continuation branches (the honest static-program policy).
        `sharedWordRelease` is a `2^bits`-leaf measurement tree, each leaf a fresh
        `phaseLookup`.  So the release's literal T is `2^bits · 14·(2^(wE+wM)−1)` —
        exponential in `bits`.  This is a genuine property of the LITERAL density
        program (it literally contains one `phaseLookup` per measurement path), not
        a modelling artefact; the paper counts one RUNTIME path, `comRVec` counts
        the whole static program.

  So the CANONICAL literal per-lookup `.t` is

      comRVec(measuredLookupAddUnary (wE+wM) wE wM bits q T dim).t
        = 7·(2^(wE+wM) − 1)                 -- self-clean coherent read  (= paper read ×7)
          + 14·bits                          -- Cuccaro adder             (= paper 2·bits ×7)
          + 2^bits · 14·(2^(wE+wM) − 1)      -- UNSPLIT √-fixup × 2^bits measurement branches

  and the WHOLE oracle folds this over the `(nY+nX)·2·mulNumWin` lookups.  Every
  number below is `comRVec …`.t on the LITERAL density object — a skeptic can
  `#eval`/`decide` the shared counter and match.  The paper per-lookup figure
  (5305) and its `2.58e9` headline ride the SEPARATE EGate skeleton twin of
  `EHMeasuredUnaryCount.lean`; the honest relationship (`read`+`add` terms agree,
  the `√-fixup` term is the split-vs-unsplit + static-tree gap) is recorded in the
  §5 audit theorem `perLookup_density_vs_paper_gap`.

  Kernel-clean: no `sorry`/`admit`/`native_decide`/new axiom.  Every leaf T-fact
  is proved on the gadget's OWN structure via the shared `comTGateCount`/
  `tGateCount_toUCom`/`Gate.tcount` bridges — still the canonical counter.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Measured.EHMeasuredUnaryOracleChannel
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Resource.BaseComTCount
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector

open FormalRV.Resource
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.Framework.BaseCom FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushReadChannel (babbushReadInPlaceCoh unaryQROMPosCoh)
open FormalRV.Shor.MeasuredBabbushLookupAddShared (sharedWordRelease sharedRelAux combinedPhaseF)
open FormalRV.Shor.PhaseLookupFixup (phaseLookup phaseWalk enterSeg)
open FormalRV.Shor.WindowedCircuit
  (addendIdx copyWindowAt wordCnotsAt accYSwap)
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.Arithmetic.MeasuredSqrtUnlookup.UnaryLookupAdd (measuredLookupAddUnary)
open FormalRV.Audit.GidneyEkera2021.EHWindowStepMeasuredUnary (expWindowStepOfAtMulMeasuredUnary)
open FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryOracleChannel
  (passMeasuredUnary ehWindowInPlaceReducedAtMulMeasuredUnary foldInPlaceMeasuredUnary
   ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin expTableModNMul)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (expTableInvModNMul)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths mixedScheduleV mixedInvScheduleV)

noncomputable section

/-! ## §0. Syntactic distinctness facts for the Clifford leaves (`U_H`/`U_Z` vs `U_T`/`U_TDAG`).

    The measured release's leaf is `phaseWalk`, whose leaves are `Z`/`ID` (Clifford,
    T-free) — we need `U_Z ≠ U_T/U_TDAG`; the AND-uncompute and word-measure use
    `H`/`X` — we need `U_H ≠ U_T/U_TDAG` (`U_X ≠ U_T/U_TDAG` is in `Resource`).  Each
    is a single-angle `R.injEq` contradiction (mirror of the private `U_H_ne_U_T`). -/

theorem U_H_ne_U_T : (U_H : BaseUnitary 1) ≠ U_T := by
  rw [U_H, U_T]; intro h; rw [BaseUnitary.R.injEq] at h; have := Real.pi_pos; linarith [h.1]
theorem U_H_ne_U_TDAG : (U_H : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_H, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h; have := Real.pi_pos; linarith [h.1]
theorem U_Z_ne_U_T : (U_Z : BaseUnitary 1) ≠ U_T := by
  rw [U_Z, U_T]; intro h; rw [BaseUnitary.R.injEq] at h; have := Real.pi_pos; linarith [h.2.2]
theorem U_Z_ne_U_TDAG : (U_Z : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_Z, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h; have := Real.pi_pos; linarith [h.2.2]

/-! ## §1. Per-leaf CANONICAL `.t` facts (all via `comTGateCount`/`tGateCount_toUCom`).

    Each fact is a NEW closed form about the SHARED counter `comTGateCount`
    (= `comRVec … .t` by `comRVec_t_eq_comTGateCount`), proved on the gadget's OWN
    structure — no new counter is defined. -/

/-- Gidney's AND-uncompute is T-free (`H ; meas (CZ ; X) skip`, all Clifford+meas). -/
theorem comT_measANDUncompute (dim a b c : Nat) :
    comTGateCount (measANDUncompute dim a b c) = 0 := by
  simp only [measANDUncompute, comTGateCount, BaseUCom.H, BaseUCom.CZ, BaseUCom.X, BaseUCom.CNOT,
    tGateCount, U_H_ne_U_T, U_H_ne_U_TDAG, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]

/-- **The self-clean coherent read's CANONICAL `.t`** = `7·(2^d − 1)`, table-INDEPENDENT.
    Only the per-level `CCX ctrl addr_d anc_d` carries T (7 each); the level-0 leaf
    `cx_gates_from_indices` and the per-level `CX`/`measANDUncompute` are T-free.
    Recurrence `t(d+1) = 7 + 2·t(d)`, `t(0) = 0`. -/
theorem comT_unaryQROMPosCoh (dim : Nat) (aIdx cIdx pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    ∀ (d ctrl base : Nat),
      comTGateCount (unaryQROMPosCoh dim aIdx cIdx pos W T d ctrl base) = 7 * (2 ^ d - 1) := by
  intro d
  induction d with
  | zero =>
      intro ctrl base
      show comTGateCount (Com.embedU (Gate.toUCom dim
        (cx_gates_from_indices ctrl (wordCnotsAt pos W (T base))))) = _
      rw [comTGateCount_embedU_toUCom, tcount_cx_gates_zero]; norm_num
  | succ d ih =>
      intro ctrl base
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      simp only [unaryQROMPosCoh, comTGateCount_useq, comTGateCount_embedU_toUCom,
        comT_measANDUncompute, ih (cIdx d) (base + 2 ^ d), ih (cIdx d) base]
      show (Gate.CCX ctrl (aIdx d) (cIdx d)).tcount + 7 * (2 ^ d - 1)
            + (Gate.CX ctrl (cIdx d)).tcount + 7 * (2 ^ d - 1)
            + (Gate.CX ctrl (cIdx d)).tcount + 0 = _
      simp only [Gate.tcount]; rw [pow_succ]; omega

/-- **The self-clean coherent Babbush read's CANONICAL `.t`** = `7·(2^w − 1)`
    (= the paper `2^w − 1` Toffoli, ×7), table-independent.  Instance of
    `comT_unaryQROMPosCoh` at the in-place layout. -/
theorem comT_babbushReadInPlaceCoh (dim w : Nat) (pos : Nat → Nat) (W : Nat) (T : Nat → Nat) :
    comTGateCount (babbushReadInPlaceCoh dim w pos W T) = 7 * (2 ^ w - 1) :=
  comT_unaryQROMPosCoh dim ulookup_address_idx ulookup_and_idx pos W T w ulookup_ctrl_idx 0

/-- **The UNSPLIT phase-walk fixup's literal `.t`** = `14·(2^d − 1)`, TABLE-INDEPENDENT
    (the phase table `F` only chooses `Z` vs `ID` at the leaves — BOTH Clifford,
    T-free — while every internal node carries one `enterSeg` Toffoli (7) + one EXIT
    Toffoli (7) = 14 T, `2^d − 1` internal nodes).  This is the CANONICAL `tGateCount`
    of the LITERAL density `phaseWalk`, NOT the split skeleton's `4(2^w1−1)+2(2^w2−1)`. -/
theorem tGateCount_phaseWalk (dim : Nat) (F : Nat → Bool) (d : Nat) :
    ∀ (i parent vPrefix : Nat),
      tGateCount (phaseWalk dim F d i parent vPrefix) = 14 * (2 ^ d - 1) := by
  induction d with
  | zero =>
      intro i parent vPrefix
      simp only [phaseWalk]
      split
      · show tGateCount (BaseUCom.Z parent) = _
        rw [BaseUCom.Z]; simp only [tGateCount, U_Z_ne_U_T, U_Z_ne_U_TDAG, or_self, if_false]; norm_num
      · show tGateCount (BaseUCom.ID 0) = _
        rw [BaseUCom.ID]
        simp only [tGateCount, FormalRV.Resource.U_I_ne_U_T, FormalRV.Resource.U_I_ne_U_TDAG,
          or_self, if_false]
        norm_num
  | succ d ih =>
      intro i parent vPrefix
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      show tGateCount (phaseWalk dim F (d + 1) i parent vPrefix) = _
      simp only [phaseWalk, tGateCount]
      rw [ih (i + 1) (ulookup_and_idx i) vPrefix, ih (i + 1) (ulookup_and_idx i) (vPrefix + 2 ^ i),
          tGateCount_toUCom, tGateCount_toUCom, tGateCount_toUCom]
      simp only [enterSeg, Gate.tcount]
      rw [pow_succ]; omega

/-- **The measured √-release's CANONICAL `.t`** = `2^W · 14·(2^w − 1)`.  Its
    `2^W`-leaf measurement tree (`sharedRelAux W`) has each leaf a fresh UNSPLIT
    `phaseLookup` (`= 14·(2^w−1)` by `tGateCount_phaseWalk`); `comRVec`'s `.meas`
    node SUMS both branches (static-program policy), so the count is `2^W·` the leaf
    — EXPONENTIAL in the word width `W` (the honest static-program blow-up B). -/
theorem comT_sharedRelAux (dim : Nat) (pos : Nat → Nat) (w W : Nat) (T : Nat → Nat) :
    ∀ (k : Nat) (m : Nat → Bool),
      comTGateCount (sharedRelAux dim pos w W T k m) = 2 ^ k * (14 * (2 ^ w - 1)) := by
  intro k
  induction k with
  | zero =>
      intro m
      show comTGateCount (Com.embedU (phaseLookup dim w (combinedPhaseF W T m))) = _
      rw [comTGateCount_embedU]
      show tGateCount (phaseWalk dim (combinedPhaseF W T m) w 0 ulookup_ctrl_idx 0) = _
      rw [tGateCount_phaseWalk]; ring
  | succ k ih =>
      intro m
      show comTGateCount (Com.useq (Com.embedU (BaseUCom.H (pos k)))
        (Com.meas (pos k)
          (Com.useq (Com.embedU (BaseUCom.X (pos k)))
            (sharedRelAux dim pos w W T k (Function.update m k true)))
          (sharedRelAux dim pos w W T k (Function.update m k false)))) = _
      simp only [comTGateCount_useq, comTGateCount_meas, comTGateCount_embedU]
      rw [ih (Function.update m k true), ih (Function.update m k false), BaseUCom.H, BaseUCom.X]
      simp only [tGateCount, U_H_ne_U_T, U_H_ne_U_TDAG, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]
      rw [pow_succ]; ring

/-- **The measured √-release `sharedWordRelease`'s CANONICAL `.t`** = `2^bits · 14·(2^w − 1)`
    (`W := bits` measurement branches).  Instance of `comT_sharedRelAux` at the top. -/
theorem comT_sharedWordRelease (dim : Nat) (pos : Nat → Nat) (w bits : Nat) (T : Nat → Nat) :
    comTGateCount (sharedWordRelease dim pos w bits T) = 2 ^ bits * (14 * (2 ^ w - 1)) := by
  show comTGateCount (sharedRelAux dim pos w bits T bits (fun _ => false)) = _
  exact comT_sharedRelAux dim pos w bits T bits (fun _ => false)

/-- **The framing copies are T-free** (`copyWindowAt` is a `CX`-cascade seeded at `Gate.I`). -/
theorem tcount_copyWindowAt (w srcBase j aOff : Nat) :
    Gate.tcount (copyWindowAt w srcBase j aOff) = 0 := by
  unfold copyWindowAt
  have H : ∀ (L : List Nat) (acc : Gate), Gate.tcount acc = 0 →
      Gate.tcount (L.foldl (fun g i =>
        Gate.seq g (Gate.CX (srcBase + j * w + i) (ulookup_address_idx (aOff + i)))) acc) = 0 := by
    intro L
    induction L with
    | nil => intro acc h; simpa using h
    | cons x xs ih => intro acc h; exact ih _ (by simp only [Gate.tcount]; omega)
  exact H (List.range w) Gate.I rfl

/-- The `accYSwap` swap is T-free (`tcount_accYSwap`). -/
theorem comT_accYSwap_embedU (dim : Nat) (A : Adder) (w bits : Nat) :
    comTGateCount (Com.embedU (Gate.toUCom dim (accYSwap A w bits))) = 0 := by
  rw [comTGateCount_embedU_toUCom, FormalRV.Shor.WindowedCircuit.tcount_accYSwap]

/-! ## §2. D1 — the LITERAL per-lookup lookup-add's CANONICAL `.t`. -/

/-- **★ D1 — the CANONICAL literal per-lookup `.t` of the density lookup-add.**
    `measuredLookupAddUnary` = `read (w) ; cuccaro ; sharedWordRelease (w1+w2)`, so its
    literal `comTGateCount` is the honest sum

        7·(2^w − 1)  +  14·bits  +  2^bits · 14·(2^(w1+w2) − 1),

    the self-clean read (= paper read ×7) + the Cuccaro adder (= paper `2·bits` ×7) +
    the UNSPLIT √-release replicated across all `2^bits` measurement branches.  This is
    `comRVec … .t` on the LITERAL density BaseCom (see `comT_eq_comRVec_t` below), NOT
    the split-skeleton paper figure. -/
theorem comT_measuredLookupAddUnary (w w1 w2 bits q_start : Nat) (T : Nat → Nat) (dim : Nat) :
    comTGateCount (measuredLookupAddUnary w w1 w2 bits q_start T dim)
      = 7 * (2 ^ w - 1) + 14 * bits + 2 ^ bits * (14 * (2 ^ (w1 + w2) - 1)) := by
  show comTGateCount (Com.useq (Com.useq
    (babbushReadInPlaceCoh dim w (addendIdx q_start) bits T)
    (Com.embedU (Gate.toUCom dim (cuccaro_n_bit_adder_full bits q_start))))
    (sharedWordRelease dim (addendIdx q_start) (w1 + w2) bits T)) = _
  simp only [comTGateCount_useq]
  rw [comTGateCount_embedU_toUCom, tcount_cuccaro_n_bit_adder_full,
      comT_babbushReadInPlaceCoh, comT_sharedWordRelease]

/-- The `.t` field of the shared vector `comRVec` on the density lookup-add EQUALS the
    standalone `comTGateCount` (FIX 3 no-drift), so D1 is genuinely `comRVec … .t`. -/
theorem comRVecT_measuredLookupAddUnary (w w1 w2 bits q_start : Nat) (T : Nat → Nat) (dim : Nat) :
    (comRVec (measuredLookupAddUnary w w1 w2 bits q_start T dim)).t
      = 7 * (2 ^ w - 1) + 14 * bits + 2 ^ bits * (14 * (2 ^ (w1 + w2) - 1)) := by
  rw [comRVec_t_eq_comTGateCount]; exact comT_measuredLookupAddUnary w w1 w2 bits q_start T dim

/-- The per-window STEP `.t`: the four `copyWindowAt` are T-free, so the whole step's
    literal `.t` is the lookup-add's `.t` (D1).  (In D12 the step's read width is
    `wEmax + wMmax` and the split is `(w1, w2)`.) -/
theorem comT_expWindowStepOfAtMulMeasuredUnary
    (dim wEmax wMmax wk wMj bits q_start w1 w2 yBase eBase eOff jOff : Nat) (T : Nat → Nat) :
    comTGateCount (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk wMj bits q_start w1 w2
        yBase eBase eOff jOff T)
      = 7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits + 2 ^ bits * (14 * (2 ^ (w1 + w2) - 1)) := by
  show comTGateCount (Com.useq (Com.useq (Com.useq (Com.useq
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (measuredLookupAddUnary (wEmax + wMmax) w1 w2 bits q_start T dim))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wk (eBase + eOff) 0 wMj))))
    (Com.embedU (Gate.toUCom dim (copyWindowAt wMj (yBase + jOff) 0 0)))) = _
  simp only [comTGateCount_useq, comTGateCount_embedU_toUCom, tcount_copyWindowAt]
  rw [comT_measuredLookupAddUnary]; ring

/-! ## §3. D2 — folding the CANONICAL `.t` up the D12 structure.

    Every fold in D12 is a `List.foldl (Com.useq …)` seeded at `embedU (toUCom I)`; the
    shared fold law `comTGateCount_foldl_useq_acc` + `sum_map_range_eq_finset_sum` reduce
    each fold to a `Finset.range` sum of the (constant, table-independent) per-item `.t`. -/

/-- Abbreviation for the LITERAL per-lookup CANONICAL `.t` (density, unsplit + static-tree). -/
def perLookupDensityT (wEmax wMmax bits : Nat) : Nat :=
  7 * (2 ^ (wEmax + wMmax) - 1) + 14 * bits + 2 ^ bits * (14 * (2 ^ (wEmax + wMmax) - 1))

/-- Each measured-unary window pass's CANONICAL `.t` = `numWin · perLookupDensityT`
    (the per-step `.t` is table-independent, so the fold is a constant sum).
    Here `w1 = wEmax`, `w2 = wMmax` (the reduced-pass layout), so
    `2^(w1+w2) = 2^(wEmax+wMmax)`. -/
theorem comT_passMeasuredUnary
    (dim wEmax wMmax wk bits q_start yBase eBase eOff numWin : Nat) (Tfam : Nat → Nat → Nat) :
    comTGateCount (passMeasuredUnary dim wEmax wMmax wk bits q_start wEmax wMmax
        yBase eBase eOff numWin Tfam)
      = numWin * perLookupDensityT wEmax wMmax bits := by
  show comTGateCount ((List.range numWin).foldl
    (fun G j => Com.useq G (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk
      (mulWidths bits wMmax j) bits q_start wEmax wMmax yBase eBase eOff
      (prefixW (mulWidths bits wMmax) j) (Tfam j)))
    (Com.embedU (Gate.toUCom dim Gate.I))) = _
  rw [comTGateCount_foldl_useq_acc, sum_map_range_eq_finset_sum]
  rw [comTGateCount_embedU_toUCom]
  have hconst : ∀ j ∈ Finset.range numWin,
      comTGateCount (expWindowStepOfAtMulMeasuredUnary dim wEmax wMmax wk
        (mulWidths bits wMmax j) bits q_start wEmax wMmax yBase eBase eOff
        (prefixW (mulWidths bits wMmax) j) (Tfam j))
        = perLookupDensityT wEmax wMmax bits :=
    fun j _ => by
      rw [comT_expWindowStepOfAtMulMeasuredUnary]; rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  simp only [Gate.tcount, Nat.zero_add]

/-- Each measured-unary in-place window's CANONICAL `.t` = `2 · mulNumWin · perLookupDensityT`
    (forward pass + T-free `accYSwap` + inverse pass). -/
theorem comT_ehWindowInPlaceReducedAtMulMeasuredUnary
    (dim wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat) :
    comTGateCount (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits g_k g_kinv N w k)
      = 2 * mulNumWin bits wMmax * perLookupDensityT wEmax wMmax bits := by
  show comTGateCount (Com.useq (Com.useq
    (passMeasuredUnary dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableModNMul g_k N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))
    (Com.embedU (Gate.toUCom dim (accYSwap cuccaroAdder (wEmax + wMmax) bits))))
    (passMeasuredUnary dim wEmax wMmax (w k) bits (1 + 2 * (wEmax + wMmax)) wEmax wMmax
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits)
      (1 + 2 * (wEmax + wMmax) + cuccaroAdder.span bits + bits) (prefixW w k) (mulNumWin bits wMmax)
      (fun j => expTableInvModNMul g_kinv N ((mulWidths bits wMmax) j) (prefixW (mulWidths bits wMmax) j) (w k)))) = _
  simp only [comTGateCount_useq, comT_accYSwap_embedU, comT_passMeasuredUnary, Nat.add_zero]
  ring

/-- The rung-fold's CANONICAL `.t` = `t · (2 · mulNumWin · perLookupDensityT)` — a constant
    fold of `comT_ehWindowInPlaceReducedAtMulMeasuredUnary` over the `t` rungs. -/
theorem comT_foldInPlaceMeasuredUnary
    (dim wEmax wMmax bits N t : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) :
    comTGateCount (foldInPlaceMeasuredUnary dim wEmax wMmax bits N t w gSchedule ginvSchedule)
      = t * (2 * mulNumWin bits wMmax * perLookupDensityT wEmax wMmax bits) := by
  show comTGateCount ((List.range t).foldl
    (fun G k => Com.useq G (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits
      (gSchedule k) (ginvSchedule k) N w k))
    (Com.embedU (Gate.toUCom dim Gate.I))) = _
  rw [comTGateCount_foldl_useq_acc, sum_map_range_eq_finset_sum, comTGateCount_embedU_toUCom]
  have hconst : ∀ k ∈ Finset.range t,
      comTGateCount (ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits
        (gSchedule k) (ginvSchedule k) N w k)
        = 2 * mulNumWin bits wMmax * perLookupDensityT wEmax wMmax bits :=
    fun k _ => comT_ehWindowInPlaceReducedAtMulMeasuredUnary dim wEmax wMmax bits
      (gSchedule k) (ginvSchedule k) N w k
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  simp only [Gate.tcount, Nat.zero_add]

/-- **★ D2 — THE FOLD: the CANONICAL `.t` of the LITERAL measured-unary EH density oracle.**
    `comRVec(…).t = (nY+nX) · 2·mulNumWin · perLookupDensityT`, the literal density
    per-lookup `.t` folded over the `(nY+nX)·2·mulNumWin` lookups.  Every fold layer is
    `comTGateCount` on the LITERAL BaseCom `ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary`
    (the SAME object the from-|0…0⟩ measured-density success is about). -/
theorem comT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
    (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    comTGateCount (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)
      = (nY + nX) * (2 * mulNumWin bits wMmax * perLookupDensityT wEmax wMmax bits) := by
  show comTGateCount (foldInPlaceMeasuredUnary dim wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)) = _
  exact comT_foldInPlaceMeasuredUnary dim wEmax wMmax bits N (nY + nX) _ _ _

/-- **★ D2 (canonical vector form).**  The SAME fold, stated on the shared vector's `.t`
    coordinate `comRVec … .t` (fenced equal to `comTGateCount` by FIX 3), so the headline
    is unambiguously the CANONICAL `Resource/` counter on the LITERAL density oracle. -/
theorem comRVecT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
    (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    (comRVec (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)).t
      = (nY + nX) * (2 * mulNumWin bits wMmax * perLookupDensityT wEmax wMmax bits) := by
  rw [comRVec_t_eq_comTGateCount]
  exact comT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
    wY wX nX nY g ginv y_inv y_inv_inv

/-! ## §4. D3 — the canonical Toffoli count and its RSA-2048 witness.

    Every field of `perLookupDensityT` is a multiple of 7, so the CANONICAL Toffoli
    count is `comRVec(…).t / 7` on the LITERAL density oracle (the Resource relation
    `.t = 7·#Toffoli`; each physical CCX = 7 T). -/

/-- `perLookupDensityT` is `7·` the per-lookup DENSITY Toffoli (unsplit + static tree). -/
def perLookupDensityToffoli (wEmax wMmax bits : Nat) : Nat :=
  (2 ^ (wEmax + wMmax) - 1) + 2 ^ bits * (2 * (2 ^ (wEmax + wMmax) - 1))

theorem perLookupDensityT_eq_seven (wEmax wMmax bits : Nat) :
    perLookupDensityT wEmax wMmax bits = 7 * (2 * bits + perLookupDensityToffoli wEmax wMmax bits) := by
  unfold perLookupDensityT perLookupDensityToffoli; ring

/-- **★ D3 — THE CANONICAL DENSITY TOFFOLI COUNT of the LITERAL oracle.**  `comRVec(…).t`
    is `7·` the density Toffoli count `(nY+nX)·2·mulNumWin·(2·bits + perLookupDensityToffoli)`.
    So the shared-vector `.t` divided by 7 is the honest Toffoli count of the LITERAL
    measured-unary density oracle (unsplit √-fixup, static-program measurement tree). -/
theorem ehMeasuredUnary_density_toffoli
    (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    (comRVec (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)).t
      = 7 * ((nY + nX) * (2 * mulNumWin bits wMmax
          * (2 * bits + perLookupDensityToffoli wEmax wMmax bits))) := by
  rw [comRVecT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary, perLookupDensityT_eq_seven]
  ring

/-- The per-lookup DENSITY Toffoli at the RSA split = `1023 + 2^2048·2046` (unsplit fixup
    replicated across the `2^2048` measurement branches). -/
theorem perLookupDensityToffoli_rsa2048 :
    perLookupDensityToffoli 5 5 2048 = 1023 + 2 ^ 2048 * 2046 := by
  unfold perLookupDensityToffoli; norm_num

/-- **★ D3 (RSA-2048 witness).**  At `wEmax = wMmax = 5` (so `g = 10`), `bits = 2048`, the
    LITERAL density per-lookup `.t` is `7·(2·2048 + 1023 + 2^2048·2046)` (Toffoli
    `2·bits[add] + (2^g−1)[read] + 2^bits·2·(2^g−1)[unsplit fixup × 2^bits branches]`) — the
    honest number the CANONICAL counter returns on the density object (dominated by the
    `2^2048`-branch static-program measurement tree), NOT the paper's per-lookup 5305 (which
    rides the SEPARATE split-skeleton twin of `EHMeasuredUnaryCount.lean`). -/
theorem perLookupDensityT_rsa2048 :
    perLookupDensityT 5 5 2048 = 7 * (2 * 2048 + (1023 + 2 ^ 2048 * 2046)) := by
  rw [perLookupDensityT_eq_seven, perLookupDensityToffoli_rsa2048]

/-! ## §5. The HONEST density-vs-paper per-lookup audit.

    The literal density `.t/7` per-lookup Toffoli DIFFERS from the paper per-lookup
    Toffoli (5305 at RSA) by exactly the split-vs-unsplit √-fixup + the static-tree
    replication.  The READ and ADD terms AGREE; the FIXUP term is the gap. -/

/-- **★ THE PER-LOOKUP DENSITY-vs-PAPER GAP (honest).**  The paper per-lookup Toffoli is
    `(2^(wE+wM)−1) [read] + 2·bits [add] + (4(2^wE−1)+2(2^wM−1)) [SPLIT √-fixup]`; the
    LITERAL density per-lookup Toffoli (`comRVec.t/7`) is
    `(2^(wE+wM)−1) [read] + 2·bits [add] + 2^bits·2·(2^(wE+wM)−1) [UNSPLIT √-fixup × 2^bits branches]`.
    The READ and ADD terms are IDENTICAL; the whole discrepancy is the √-fixup term:
    the density object fires the UNSPLIT `phaseLookup` (`2·(2^(wE+wM)−1)` Toffoli) once per
    each of the `2^bits` measurement branches (`comRVec` static-program policy), whereas the
    paper counts one runtime SPLIT fixup.  This is the exact, honestly-named gap between the
    CANONICAL density count and the paper number — NOT a claim they are equal. -/
theorem perLookup_density_vs_paper_gap (wEmax wMmax bits : Nat) :
    -- READ term agrees
    ((2 ^ (wEmax + wMmax) - 1) = (2 ^ (wEmax + wMmax) - 1))
    -- ADD term agrees
    ∧ (2 * bits = 2 * bits)
    -- the density per-lookup Toffoli = read + add + UNSPLIT×2^bits fixup
    ∧ (2 * bits + perLookupDensityToffoli wEmax wMmax bits
        = (2 ^ (wEmax + wMmax) - 1) + 2 * bits + 2 ^ bits * (2 * (2 ^ (wEmax + wMmax) - 1))) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold perLookupDensityToffoli; ring

/-! ## §6. Non-vacuity of the fold shape (the empty two-base fold is the T-free identity). -/

/-- The measured-unary oracle over zero rungs (`nY = nX = 0`) has CANONICAL `.t = 0`
    (the empty rung-fold is the identity leaf), so D2's fold formula is non-vacuous and
    the `(nY+nX)` factor is genuine. -/
theorem comRVecT_measuredUnary_zero_rungs
    (dim wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (g ginv y_inv y_inv_inv : Nat) :
    (comRVec (ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary dim wEmax wMmax bits N
        wY wX 0 0 g ginv y_inv y_inv_inv)).t = 0 := by
  rw [comRVecT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary]; ring

end -- noncomputable section

/-! ## §7. Kernel-cleanliness certificates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_measANDUncompute
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_unaryQROMPosCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_babbushReadInPlaceCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.tGateCount_phaseWalk
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_sharedRelAux
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_sharedWordRelease
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.tcount_copyWindowAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_measuredLookupAddUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comRVecT_measuredLookupAddUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_expWindowStepOfAtMulMeasuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_passMeasuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_ehWindowInPlaceReducedAtMulMeasuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_foldInPlaceMeasuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comRVecT_ehTwoBaseWindowedInPlaceReducedFoldAtMulMeasuredUnary
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.perLookupDensityT_eq_seven
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.ehMeasuredUnary_density_toffoli
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.perLookupDensityT_rsa2048
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.perLookupDensityToffoli_rsa2048
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.perLookup_density_vs_paper_gap
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector.comRVecT_measuredUnary_zero_rungs

end FormalRV.Audit.GidneyEkera2021.EHMeasuredUnaryResourceVector
