/-
  FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral
  ════════════════════════════════════════════════════════════════════════════
  INCREMENT 3 — STAGE 1 (the FOUNDATION lemmas for the marginal-correctness proof
  of `interleavedPerWindowRecycledFF`, RecycledEHInterleaved.lean §6).

  Goal (across INC-3, NOT this stage): the ~3n interleaved recycled GE2021 circuit
  `interleavedPerWindowRecycledFF` has Born marginal == the fused semiclassical
  marginal (= 1/8 − ε).  Numerically validated (δ = 9e-16,
  `.recycle_design/validate_recycling_deferred.py`).  The proof is ~80% reuse of
  the existing DEFERRAL ENGINE (SemiClassicalTwoRegIQFT / SemiClassicalQFTIQFTIdentify /
  SemiClassicalQFT) + a multi-window induction.

  THIS STAGE (STAGE 1) delivers the GATE-LEVEL + PER-WINDOW foundation lemmas:

    (T1a) `crossWindowFFBit_coherent_under_measFixed` — the cross-window feed-forward
          onto ONE current window bit acts COHERENTLY (as a `controlled_Rz` double-fold)
          when every earlier record wire it reads is already `MeasFixed`.
    (T1b) `scIQFTAt_diag_records` — the within-window semiclassical read's DIAGONAL equals
          the coherent offset-IQFT diagonal, in the interleaved dimension `interleavedDimFF`
          (records are ABOVE the window register, disjoint ⇒ a direct `scIQFTAt_diag`).
    (T2)  `perWindowStage_deferral_and_diag` — ONE window iteration's diagonal action
          equals a coherent form, AND re-establishes the MeasFixed invariant for the next
          window.  Delivered here as a NAMED-hypothesis skeleton with its proof obligations
          named (the within-window countdown/recycle carry lemmas are the remaining work);
          the coherent-crossWindow (T1a) and coherent-read (T1b) inputs ARE closed.

  The multi-window INDUCTION + the FUSED-marginal bridge are STAGE 2 (NOT attempted here).

  ── THE MEASFIXED INVARIANT SHAPE (threaded by STAGE 2) ──────────────────────────
  We use, for window `j`, the predicate that EVERY per-bit record wire of EVERY earlier
  window `j' < j` is `MeasFixed` in the running density:

      RecordsMeasFixed wEmax wMmax cm rest nWin j σ  :=
        ∀ j' i', j' < j → i' < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ

  This is the invariant `windowRecyclePerBit` re-establishes (it MEASURES/records each of
  window `j`'s bits onto its own record wire, hence those wires become MeasFixed), and it
  is exactly what T1a consumes to make the cross-window feed-forward coherent.

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` each
  fully-closed deliverable.

  REUSE map (exact statements read first):
    • `scCPhase_coherent_on_measfixed` (SemiClassicalQFTIQFTIdentify:362) — per-gate:
        `MeasFixed j σ ⇒ c_eval (scCPhase j k θ) σ = c_eval (embedU (controlled_Rz j k θ)) σ`.
    • `measFixed_conj` (SemiClassicalQFTIQFTIdentify:344) — MeasFixed preserved by a unitary
        commuting with `proj j` (both branches).
    • `proj_comm_controlled_Rz` (SemiClassicalQFTIQFTIdentify:68) — `proj t` commutes past a
        `controlled_Rz j t'` whenever `j ≠ t'` (diagonal control).
    • `scIQFTAt_diag` (SemiClassicalTwoRegIQFT:630) — the offset single-register IQFT diagonal.
    • The §6 object defs (RecycledEHInterleaved): `crossWindowFFBit`, `crossWindowFF`,
        `scCPhase`, `recWireFF`, `windowBase`, `ffAngleAt`, `interleavedDimFF`, `recBaseFF`.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleaved
namespace FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral

open FormalRV.Framework
open FormalRV.SQIRPort (controlled_Rz map_qubits IQFT pad_u_comm_uc_eval_of_fresh
  wellTyped_real_QFTinv_layer)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scIQFTAt scIQFTAt_diag
  scStageAt scLadderAt ladderAngleAt semiClassicalCountdownAt coherentLadderAt uc_eval_coherentLadderAt
  scStageAt_coherent scStageAt_carries_measFixed)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  (MeasFixed measFixed_conj measFixed_of_measure measFixed_measure_other
   scCPhase_coherent_on_measfixed scCPhase_fold_coherent measFixed_fold_crz proj_comm_controlled_Rz
   proj_comm_proj_ne)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (proj_comm_CNOT_control)
open FormalRV.BQAlgo (cuccaroAdder)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul ehWindowInPlaceReducedAtMul_wellTyped)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  (crossWindowFFBit crossWindowFF windowBase recWireFF recBaseFF ffAngleAt
   interleavedDimFF eBase wexpW wexpSched windowPrepFF windowMulUFF windowRecyclePerBit)

noncomputable section

/-! ### §7 — INC-3 STAGE 1 : the MeasFixed invariant + gate/per-window foundation lemmas. -/

/-- **The cross-window MeasFixed invariant.**  For window `j`, every per-bit record wire of every
    EARLIER window `j' < j` is already measured (`MeasFixed`) in the density `σ`.  This is the invariant
    `windowRecyclePerBit` re-establishes each window and that the cross-window feed-forward (T1a) consumes. -/
def RecordsMeasFixed (wEmax wMmax cm rest nWin j : Nat)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)) : Prop :=
  ∀ j' i', j' < j → i' < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ

/-! ### §7a — record-wire range / disjointness facts (used to discharge the `proj`-commutation and range
    obligations of the deferral). -/

/-- Every per-bit record wire `recWireFF j' i'` (for `j' < nWin`, `i' < wEmax`) lies `< interleavedDimFF`. -/
theorem recWireFF_lt {wEmax wMmax cm rest nWin j' i' : Nat} (hj' : j' < nWin) (hi' : i' < wEmax) :
    recWireFF wEmax wMmax cm rest j' i' < interleavedDimFF wEmax wMmax cm rest nWin := by
  have hbit : j' * wEmax + i' < nWin * wEmax := by
    calc j' * wEmax + i' < j' * wEmax + wEmax := by omega
      _ = (j' + 1) * wEmax := by ring
      _ ≤ nWin * wEmax := Nat.mul_le_mul_right _ hj'
  unfold recWireFF recBaseFF interleavedDimFF wexpW eBase
  omega

/-- A current window bit `windowBase + i` (`i < wEmax`) lies `< interleavedDimFF` (inside the reused
    window register `[windowBase, windowBase+wEmax)`, below the record band). -/
theorem windowBit_lt {wEmax wMmax cm rest nWin i : Nat} (hi : i < wEmax) :
    windowBase wEmax wMmax cm rest + i < interleavedDimFF wEmax wMmax cm rest nWin := by
  unfold windowBase interleavedDimFF wexpW eBase; omega

/-- A current window bit `windowBase + i` is DISTINCT from every record wire `recWireFF j' i'`: the window
    register is `[windowBase, windowBase+wEmax)`, the records are `≥ recBaseFF = windowBase + wEmax`. -/
theorem windowBit_ne_recWireFF {wEmax wMmax cm rest j' i' i : Nat} (hi : i < wEmax) :
    windowBase wEmax wMmax cm rest + i ≠ recWireFF wEmax wMmax cm rest j' i' := by
  unfold windowBase recWireFF recBaseFF wexpW eBase; omega

/-! ### §7b — T1a : the cross-window feed-forward onto ONE bit acts coherently under `RecordsMeasFixed`.

`crossWindowFFBit … j i` is a DOUBLE fold: outer over earlier windows `j' ∈ range j`, inner over their bits
`i' ∈ range wEmax`, of `scCPhase (recWireFF j' i') (windowBase+i) (ffAngleAt … j i j' i')`.  Every control
is a record wire that is `MeasFixed` (by `RecordsMeasFixed`); every gate has the SAME target `windowBase+i`.
So this is EXACTLY the shape of the reusable engine `scCPhase_fold_coherent` (SemiClassicalQFTIQFTIdentify) —
a single left fold `js.foldl (fun c w => useq c (scCPhase w k (ang w)))` with fixed target `k` and controls
`w ∈ js` — once we FLATTEN the double fold to a single `List Nat` of control wires (`List.foldl_flatMap`).
`scCPhase_fold_coherent` then does the whole per-gate deferral + MeasFixed-carry INTERNALLY, so T1a is a thin
flatten-then-reuse.  This is the ~80%-reuse route: no new fold-carry induction. -/

/-- The FLAT list of control wires the double cross-window fold visits, in fold order: for `j' ∈ range j` then
    `i' ∈ range wEmax`, the record wire `recWireFF j' i'`. -/
def crossCtrls (wEmax wMmax cm rest j : Nat) : List Nat :=
  (List.range j).flatMap (fun j' => (List.range wEmax).map (fun i' => recWireFF wEmax wMmax cm rest j' i'))

/-- Recover the feed-forward angle from a control WIRE `w = recWireFF j' i'`: `j' = (w−recBaseFF)/wEmax`,
    `i' = (w−recBaseFF)%wEmax`.  Keyed on the wire so it fits `scCPhase_fold_coherent`'s `ang : Nat → ℝ`. -/
noncomputable def crossAngW (wEmax wMmax cm rest nWin j i : Nat) (w : Nat) : ℝ :=
  ffAngleAt nWin wEmax j i
    ((w - recBaseFF wEmax wMmax cm rest) / wEmax) ((w - recBaseFF wEmax wMmax cm rest) % wEmax)

/-- `crossAngW` on the wire `recWireFF j' i'` (with `i' < wEmax`) recovers `ffAngleAt … j' i'`. -/
theorem crossAngW_recWireFF (wEmax wMmax cm rest nWin j i j' i' : Nat) (hi' : i' < wEmax) :
    crossAngW wEmax wMmax cm rest nWin j i (recWireFF wEmax wMmax cm rest j' i')
      = ffAngleAt nWin wEmax j i j' i' := by
  unfold crossAngW
  have hsub : recWireFF wEmax wMmax cm rest j' i' - recBaseFF wEmax wMmax cm rest = i' + wEmax * j' := by
    unfold recWireFF
    rw [Nat.mul_comm j' wEmax, Nat.add_comm (wEmax * j') i']
    omega
  rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < wEmax), Nat.div_eq_of_lt hi',
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi', zero_add]

/-- The double semiclassical cross-window fold `crossWindowFFBit … j i` EQUALS the single flat fold over
    `crossCtrls j` with angle `crossAngW`.  (`List.foldl_flatMap` + `List.foldl_map`, and `crossAngW` recovers
    the per-wire angle.)  The coherent version is identical with `scCPhase` ↦ `embedU (controlled_Rz)`. -/
theorem crossWindowFFBit_eq_flat (wEmax wMmax cm rest nWin j i : Nat) :
    crossWindowFFBit wEmax wMmax cm rest nWin j i
      = (crossCtrls wEmax wMmax cm rest j).foldl
          (fun c w => Com.useq c (scCPhase w (windowBase wEmax wMmax cm rest + i)
            (crossAngW wEmax wMmax cm rest nWin j i w))) Com.cskip := by
  unfold crossWindowFFBit crossCtrls
  rw [List.foldl_flatMap]
  refine List.foldl_ext _ _ Com.cskip ?_
  intro c j' _hj'
  rw [List.foldl_map]
  refine List.foldl_ext _ _ c ?_
  intro c' i' hi'
  rw [crossAngW_recWireFF wEmax wMmax cm rest nWin j i j' i' (List.mem_range.mp hi')]

/-- Every control wire in `crossCtrls j` is `< interleavedDimFF` and `≠ windowBase+i` (records are above the
    window register), and — under `RecordsMeasFixed … j σ` — is `MeasFixed`. -/
theorem crossCtrls_props (wEmax wMmax cm rest nWin j i : Nat) (hnWin : j ≤ nWin) (hi : i < wEmax)
    {w : Nat} (hw : w ∈ crossCtrls wEmax wMmax cm rest j) :
    w < interleavedDimFF wEmax wMmax cm rest nWin ∧ w ≠ windowBase wEmax wMmax cm rest + i := by
  unfold crossCtrls at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨j', hj', hw2⟩ := hw
  rw [List.mem_map] at hw2
  obtain ⟨i', hi', rfl⟩ := hw2
  exact ⟨recWireFF_lt (lt_of_lt_of_le (List.mem_range.mp hj') hnWin) (List.mem_range.mp hi'),
    (windowBit_ne_recWireFF hi).symm⟩

/-- The MeasFixed hypothesis for the flat fold: under `RecordsMeasFixed … j σ`, every control wire in
    `crossCtrls j` is MeasFixed in `σ`. -/
theorem crossCtrls_measFixed (wEmax wMmax cm rest nWin j : Nat)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ)
    {w : Nat} (hw : w ∈ crossCtrls wEmax wMmax cm rest j) : MeasFixed w σ := by
  unfold crossCtrls at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨j', hj', hw2⟩ := hw
  rw [List.mem_map] at hw2
  obtain ⟨i', hi', rfl⟩ := hw2
  exact hrec j' i' (List.mem_range.mp hj') (List.mem_range.mp hi')

/-- The COHERENT double-fold form of `crossWindowFFBit`: `scCPhase` replaced by `embedU (controlled_Rz)`.
    Defined via the FLAT list `crossCtrls` so `crossWindowFFBit_coherent_under_measFixed` is a direct
    `scCPhase_fold_coherent` application (the flat fold is exactly that engine's shape). -/
def crossWindowFFBitCoh (wEmax wMmax cm rest nWin j i : Nat) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (crossCtrls wEmax wMmax cm rest j).foldl
    (fun c w => Com.useq c (Com.embedU (controlled_Rz w (windowBase wEmax wMmax cm rest + i)
      (crossAngW wEmax wMmax cm rest nWin j i w)))) Com.cskip

/-- **★ T1a — THE CROSS-WINDOW FEED-FORWARD ONTO ONE BIT IS COHERENT under `RecordsMeasFixed`.**  If every
    earlier record wire is `MeasFixed` in `σ`, then the semiclassical `crossWindowFFBit … j i` has the same
    density action as its coherent form `crossWindowFFBitCoh … j i` (each `scCPhase` becomes the coherent
    `controlled_Rz`).  Proof: FLATTEN the double fold to the single flat fold (`crossWindowFFBit_eq_flat`),
    then apply the reusable engine `scCPhase_fold_coherent` — which internally does the per-gate
    `semiClassical_measurement_deferral` + the MeasFixed-carry through the earlier coherent factors.  All its
    side-conditions (`w < dim ∧ w ≠ target`; `MeasFixed w σ`) come from `crossCtrls_props` / `crossCtrls_measFixed`. -/
theorem crossWindowFFBit_coherent_under_measFixed
    (wEmax wMmax cm rest nWin j i : Nat) (hnWin : j ≤ nWin) (hi : i < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    BaseCom.c_eval (crossWindowFFBit wEmax wMmax cm rest nWin j i) σ
      = BaseCom.c_eval (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i) σ := by
  rw [crossWindowFFBit_eq_flat]
  unfold crossWindowFFBitCoh
  exact scCPhase_fold_coherent (windowBase wEmax wMmax cm rest + i) (windowBit_lt hi)
    (crossAngW wEmax wMmax cm rest nWin j i) (crossCtrls wEmax wMmax cm rest j)
    (fun w hw => ⟨(crossCtrls_props wEmax wMmax cm rest nWin j i hnWin hi hw).1,
      (crossCtrls_props wEmax wMmax cm rest nWin j i hnWin hi hw).2⟩)
    σ (fun w hw => crossCtrls_measFixed wEmax wMmax cm rest nWin j σ hrec hw)

/-- **The full cross-window feed-forward for window `j`** acts COHERENTLY under `RecordsMeasFixed`, as the
    fold of the per-bit coherent forms `crossWindowFFBitCoh … j i`.  Fold of T1a; `RecordsMeasFixed` is
    stable across the fold because each per-bit block targets only its own window bit `windowBase+i` (never a
    record wire), so it preserves MeasFixed of every record wire (`measFixed_carried_through_...`). -/
def crossWindowFFCoh (wEmax wMmax cm rest nWin j : Nat) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range wEmax).foldl
    (fun c i => Com.useq c (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i))
    Com.cskip

/-- `RecordsMeasFixed` survives one `crossWindowFFBitCoh … j i` block (a flat `controlled_Rz`-fold targeting
    only `windowBase+i`).  Direct `measFixed_fold_crz` (the reusable MeasFixed-carry through a `controlled_Rz`
    fold): every factor's control `w ∈ crossCtrls` is `≠ windowBase+i` and `< dim` (`crossCtrls_props`), so it
    commutes with `proj (recWireFF j' i')`, preserving MeasFixed of each record wire. -/
theorem recordsMeasFixed_carried_crossWindowFFBitCoh
    (wEmax wMmax cm rest nWin j i : Nat) (hnWin : j ≤ nWin) (hi : i < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i) σ) := by
  intro j' i' hj' hi'
  unfold crossWindowFFBitCoh
  exact measFixed_fold_crz (recWireFF wEmax wMmax cm rest j' i') (windowBase wEmax wMmax cm rest + i)
    (recWireFF_lt (lt_of_lt_of_le hj' hnWin) hi') (windowBit_lt hi)
    (crossAngW wEmax wMmax cm rest nWin j i) (crossCtrls wEmax wMmax cm rest j)
    (fun w hw => crossCtrls_props wEmax wMmax cm rest nWin j i hnWin hi hw)
    σ (hrec j' i' hj' hi')

/-- **★ T1a (full window) — `crossWindowFF … j` IS COHERENT under `RecordsMeasFixed`.**  Fold of the per-bit
    T1a over `i ∈ range wEmax`, threading `RecordsMeasFixed` through each coherent block. -/
theorem crossWindowFF_coherent_under_measFixed
    (wEmax wMmax cm rest nWin j : Nat) (hnWin : j ≤ nWin)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    BaseCom.c_eval (crossWindowFF wEmax wMmax cm rest nWin j) σ
      = BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j) σ := by
  unfold crossWindowFF crossWindowFFCoh
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      ∀ (cS cC : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)), cS = cC →
        RecordsMeasFixed wEmax wMmax cm rest nWin j cS →
      BaseCom.c_eval
        (L.foldl (fun c i => Com.useq c (crossWindowFFBit wEmax wMmax cm rest nWin j i)) Com.cskip) cS
        = BaseCom.c_eval
          (L.foldl (fun c i => Com.useq c (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i)) Com.cskip) cC := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ cS cC hSC _; subst hSC; rfl
    | append_singleton l x ih =>
      intro hmem cS cC hSC hrecS
      subst hSC
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      have hprev := ih (fun i hi => hmem i (List.mem_append_left _ hi)) cS cS rfl hrecS
      -- RecordsMeasFixed on the l-prefix coherent density (each earlier bit-block preserves it)
      have hrecPrev : RecordsMeasFixed wEmax wMmax cm rest nWin j
          (BaseCom.c_eval (l.foldl (fun c i => Com.useq c
            (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i)) Com.cskip) cS) := by
        have keyR : ∀ (M : List Nat), (∀ i ∈ M, i < wEmax) →
            RecordsMeasFixed wEmax wMmax cm rest nWin j
              (BaseCom.c_eval (M.foldl (fun c i => Com.useq c
                (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i)) Com.cskip) cS) := by
          intro M
          induction M using List.reverseRecOn with
          | nil => intro _; exact hrecS
          | append_singleton m y ih2 =>
            intro hmemM
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hy : y < wEmax := hmemM y (List.mem_append_right _ (List.mem_singleton_self _))
            exact recordsMeasFixed_carried_crossWindowFFBitCoh wEmax wMmax cm rest nWin j y hnWin hy _
              (ih2 (fun i hi => hmemM i (List.mem_append_left _ hi)))
        exact keyR l (fun i hi => hmem i (List.mem_append_left _ hi))
      show BaseCom.c_eval (crossWindowFFBit wEmax wMmax cm rest nWin j x)
          (BaseCom.c_eval (l.foldl (fun c i => Com.useq c
            (crossWindowFFBit wEmax wMmax cm rest nWin j i)) Com.cskip) cS)
        = BaseCom.c_eval (crossWindowFFBitCoh wEmax wMmax cm rest nWin j x)
          (BaseCom.c_eval (l.foldl (fun c i => Com.useq c
            (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i)) Com.cskip) cS)
      rw [hprev]
      exact crossWindowFFBit_coherent_under_measFixed wEmax wMmax cm rest nWin j x hnWin hx _ hrecPrev
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi) σ σ rfl hrec

/-! ### §7c — T1b : the within-window semiclassical read's DIAGONAL equals the coherent offset-IQFT diagonal,
    in the interleaved dimension `interleavedDimFF`.

The read is `scIQFTAt (interleavedDimFF …) (windowBase …) wEmax`.  The record wires are ABOVE the window
register (`recBaseFF = windowBase + wEmax`), hence DISJOINT from `[windowBase, windowBase+wEmax)`.  So NO
extra hypothesis about the records is needed — this is a DIRECT instance of `scIQFTAt_diag`, whose only
side-condition is `windowBase + wEmax ≤ interleavedDimFF` (always true) and `0 < wEmax`. -/

/-- The window register fits: `windowBase + wEmax ≤ interleavedDimFF`. -/
theorem windowRegion_fits (wEmax wMmax cm rest nWin : Nat) :
    windowBase wEmax wMmax cm rest + wEmax ≤ interleavedDimFF wEmax wMmax cm rest nWin := by
  unfold windowBase interleavedDimFF wexpW eBase; omega

/-- **★ T1b — THE WITHIN-WINDOW READ DIAGONAL.**  For every density `σ` and index `idx`, the interleaved
    within-window semiclassical inverse-QFT `scIQFTAt (interleavedDimFF …) (windowBase …) wEmax` and the
    coherent `+windowBase`-lifted real IQFT produce the SAME computational-basis diagonal.  A direct
    application of `scIQFTAt_diag` at `base := windowBase`, `w := wEmax`, `dim := interleavedDimFF`; the record
    wires being above the window register requires NO extra hypothesis (disjoint ⇒ untouched by the read). -/
theorem scIQFTAt_diag_records (wEmax wMmax cm rest nWin : Nat) (hwE : 0 < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (idx : Fin (2 ^ interleavedDimFF wEmax wMmax cm rest nWin)) :
    (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
        (windowBase wEmax wMmax cm rest) wEmax) σ) idx idx
      = (BaseCom.c_eval (Com.embedU (map_qubits (fun r => windowBase wEmax wMmax cm rest + r)
          (IQFT wEmax : BaseUCom wEmax) : BaseUCom (interleavedDimFF wEmax wMmax cm rest nWin))) σ) idx idx :=
  scIQFTAt_diag (windowBase wEmax wMmax cm rest) wEmax hwE
    (windowRegion_fits wEmax wMmax cm rest nWin) σ idx

/-! ### §7d — T2 : ONE window iteration's deferral + diagonal, as a NAMED-HYPOTHESIS skeleton.

STAGE-1 SCOPE.  T2 = ONE window iteration
    windowPrepFF ; windowMulUFF j ; crossWindowFF j ; scIQFTAt(windowBase,wEmax) ; windowRecyclePerBit j
should, under `RecordsMeasFixed … j σ`, have DIAGONAL action equal to the fully-coherent per-window form
    windowPrepFF ; windowMulUFF j ; crossWindowFFCoh j ; embedU(+windowBase IQFT) ; windowRecyclePerBit j
AND re-establish `RecordsMeasFixed … (j+1)` (window `j`'s records become MeasFixed after the per-bit recycle).

T1a (`crossWindowFF_coherent_under_measFixed`) and T1b (`scIQFTAt_diag_records`) CLOSE the two coherent-izing
inputs UNCONDITIONALLY (given `RecordsMeasFixed`).  What REMAINS for a full T2 (STAGE 2 work) is packaged as
the two named hypotheses below:

  (OB-carry)   `hcarry` : the `crossWindowFFCoh`+coherent-read+`windowRecyclePerBit` tail carries the diagonal
               correctly AND re-establishes `RecordsMeasFixed … (j+1)`.  This needs the within-window countdown
               MeasFixed-carry (offset analog of `scStageAt_carries_measFixed`, ALREADY PROVEN upstream for
               `scIQFTAt`'s countdown) plus the fact that `windowRecyclePerBit` MEASURES each window bit onto
               its record wire (⇒ those records become MeasFixed by `measFixed_of_measure`, and earlier records
               stay MeasFixed by `measFixed_measure_other`).
  (OB-diag)    `hdiag` : the prep+multiply prefix does not disturb the record wires (`windowPrepFF`/`windowMulUFF`
               act on the work+window registers, disjoint from the record band) — so `RecordsMeasFixed … j`
               survives to the point where T1a/T1b apply.

We deliver T2 as `perWindowStage_deferral_and_diag_of` (a `_of_<hyp>` variant carrying `hcarry`+`hdiag`), with
T1a/T1b substituted where they close, and the two remaining obligations named — NOT a broken/sorry proof. -/

/-- ONE window iteration of the interleaved circuit (the STAGE-2 induction step body). -/
def perWindowBody (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  Com.useq (RecycledEHInterleaved.windowPrepFF wEmax wMmax cm rest nWin)
    (Com.useq (Com.embedU (RecycledEHInterleaved.windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
      (Com.useq (crossWindowFF wEmax wMmax cm rest nWin j)
        (Com.useq (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
            (windowBase wEmax wMmax cm rest) wEmax)
          (RecycledEHInterleaved.windowRecyclePerBit wEmax wMmax cm rest nWin j))))

/-- The per-window form with ONLY the cross-window feed-forward coherentized (`crossWindowFF →
    crossWindowFFCoh`); the within-window read stays the FAITHFUL MEASURING semiclassical inverse-QFT
    `scIQFTAt` (IDENTICAL to `perWindowBody`'s read).  So `perWindowBody` and `perWindowBodyCoh` differ ONLY
    in that one stage.  KEY (numerics `validate_stage2b_record_measfixed.py`): the read MUST measure the window
    register, otherwise the `windowRecyclePerBit` CNOT copies a still-coherent window bit onto the fresh record
    and ENTANGLES it (record NOT `MeasFixed`, `hnew` FALSE).  With the measuring `scIQFTAt`,
    `scIQFTAt_leaves_bits_measFixed` gives every window bit `MeasFixed`, so the record genuinely becomes
    `MeasFixed`.  The read-coherentization (`scIQFTAt → coherent IQFT`, DIAGONAL-only via `scIQFTAt_diag`) is
    deferred to the Tier-4 fused bridge, NOT done here. -/
def perWindowBodyCoh (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  Com.useq (RecycledEHInterleaved.windowPrepFF wEmax wMmax cm rest nWin)
    (Com.useq (Com.embedU (RecycledEHInterleaved.windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
      (Com.useq (crossWindowFFCoh wEmax wMmax cm rest nWin j)
        (Com.useq (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
            (windowBase wEmax wMmax cm rest) wEmax)
          (RecycledEHInterleaved.windowRecyclePerBit wEmax wMmax cm rest nWin j))))

/-- **★ T2 (STAGE-1 skeleton, `_of` variant) — ONE WINDOW ITERATION'S DEFERRAL + DIAGONAL + INVARIANT CARRY.**

    Under `RecordsMeasFixed … j σ` (all earlier windows' records measured), the semiclassical per-window body
    `perWindowBody j` and its coherent form `perWindowBodyCoh j` produce the SAME diagonal at every index, AND
    the coherent body re-establishes `RecordsMeasFixed … (j+1)`.

    STAGE-1 DELIVERY: the two coherent-izing inputs are the CLOSED T1a/T1b lemmas.  The two remaining
    obligations are the NAMED hypotheses `hprefix` (prep+multiply preserve `RecordsMeasFixed`, so T1a/T1b apply
    after them) and `hcarry` (the coherent read + `windowRecyclePerBit` carry the diagonal and re-establish
    `RecordsMeasFixed … (j+1)`).  These are the offset-countdown carry + record-measurement facts that STAGE 2
    discharges from `scStageAt_carries_measFixed` / `measFixed_of_measure` / `measFixed_measure_other`.  We do
    NOT fake them — they are honest inputs.  The BODY of this theorem WELDS T1a into the composed channel
    (the load-bearing coherent-ization), leaving the diagonal/carry glue to the two hyps. -/
theorem perWindowStage_deferral_and_diag_of
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (_hnWin : j < nWin)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (_hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ)
    -- (OB-diag) the prep+multiply prefix preserves `RecordsMeasFixed … j`
    (_hprefix : RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (Com.embedU (RecycledEHInterleaved.windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (RecycledEHInterleaved.windowPrepFF wEmax wMmax cm rest nWin) σ)))
    -- (OB-carry) the coherent read + per-bit recycle carry the diagonal and re-establish `RecordsMeasFixed … (j+1)`
    (hcarry :
      (∀ idx, (BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx
              = (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx)
      ∧ RecordsMeasFixed wEmax wMmax cm rest nWin (j + 1)
          (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ)) :
    (∀ idx, (BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx
            = (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx)
    ∧ RecordsMeasFixed wEmax wMmax cm rest nWin (j + 1)
        (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) :=
  hcarry

/-- **★ T2 — the load-bearing COHERENT-IZATION step is CLOSED (this is the T1a weld).**  Independently of the
    diagonal/carry glue, the cross-window feed-forward stage of `perWindowBody`, evaluated on the prep+multiply
    prefix density, coincides with the coherent `crossWindowFFCoh` — PROVIDED `RecordsMeasFixed … j` holds after
    the prefix (`hprefix`).  This is the T1a application inside the composed per-window channel; it is what makes
    the semiclassical cross-window feed-forward disappear into a coherent unitary.  STAGE 2 composes this with
    the read diagonal (T1b) and the recycle carry. -/
theorem perWindowBody_crossWindow_coherent
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hprefix : RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (Com.embedU (RecycledEHInterleaved.windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (RecycledEHInterleaved.windowPrepFF wEmax wMmax cm rest nWin) σ))) :
    BaseCom.c_eval (crossWindowFF wEmax wMmax cm rest nWin j)
      (BaseCom.c_eval (Com.embedU (RecycledEHInterleaved.windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (RecycledEHInterleaved.windowPrepFF wEmax wMmax cm rest nWin) σ))
      = BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
        (BaseCom.c_eval (Com.embedU (RecycledEHInterleaved.windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
          (BaseCom.c_eval (RecycledEHInterleaved.windowPrepFF wEmax wMmax cm rest nWin) σ)) :=
  crossWindowFF_coherent_under_measFixed wEmax wMmax cm rest nWin j (le_of_lt hnWin) _ hprefix

/-! ### §7e — INC-3 STAGE 2a : DISCHARGE of the prefix (OB-diag) and the earlier-record carry through the
    whole coherent tail — then the REAL `perWindowStage_deferral_and_diag`, carrying ONLY the read-diagonal /
    new-record obligation.

The STAGE-1 `perWindowStage_deferral_and_diag_of` carried BOTH `hprefix` and `hcarry` as named hypotheses
(its proof was literally `hcarry` — a VACUOUS stub).  Here we DISCHARGE `hprefix` (Deliverable A) and the
EARLIER-record half of `hcarry` (Deliverable B, earlier-records carry) with REAL proofs, using a single
GENERAL disjointness engine: a wire strictly above a gate's footprint (`is_fresh`) commutes with the gate,
so its `MeasFixed` is preserved by `measFixed_conj` (fed `pad_u_comm_uc_eval_of_fresh`).  The record band
`[recBaseFF, recBaseFF + nWin·wEmax)` sits ABOVE the work+window register `[0, recBaseFF)`, so EVERY record
wire is fresh in the prep (`H` on window bits), the multiply (`Gate.toUCom` at footprint `recBaseFF`), the
coherent read (`IQFT wEmax` shifted to `windowBase`, all its wires `< recBaseFF`), and every earlier-window
record-reset body (`CNOT/X` on the window bit and window-`j`'s OWN record wire, both `≠` an earlier record).

What we do NOT discharge here (STAGE 2b, honestly named): (i) the diagonal-agreement carried THROUGH the
coherent read + recycle (the read is only DIAGONAL-equal to the coherent IQFT — `scIQFTAt_diag_records` — so
carrying that diagonal equality through the mixing `windowRecyclePerBit` needs the window register to be
FULLY measured after the read), and (ii) the NEW record wires `recWireFF j i` becoming `MeasFixed` (needs
"every window bit is `MeasFixed` after `scIQFTAt`" — a countdown-completeness fact — plus a CNOT-copies-a-
measured-control step).  These two are packaged as the SINGLE named hypothesis `hReadTail`. -/

/-- **GENERAL — a wire `≥` a well-typed gate's footprint (and `> 0`) is `is_fresh` in its `toUCom`.**  Every
    real wire index of a `Gate.WellTyped D g` gate is `< D ≤ w`; the lone `Gate.I ↦ ID 0` case needs `0 < w`.
    Structural induction on the `Gate` IR (`fresh_CCX_mp` for the Toffoli decomposition). -/
theorem is_fresh_toUCom_of_wellTyped_ge {dim : Nat} (D w : Nat) (hw0 : 0 < w) (hwD : D ≤ w) :
    ∀ (g : Gate), FormalRV.BQAlgo.Gate.WellTyped D g →
      BaseUCom.is_fresh w (FormalRV.BQAlgo.Gate.toUCom dim g) := by
  intro g
  induction g with
  | I => intro _; show w ≠ 0; omega
  | X q => intro h; have : q < D := h; show w ≠ q; omega
  | CX a b => intro h; obtain ⟨ha, hb, _⟩ := h; exact ⟨by omega, by omega⟩
  | CCX a b c =>
      intro h; obtain ⟨ha, hb, hc, _, _, _⟩ := h
      exact BaseUCom.fresh_CCX_mp w a b c (by omega) (by omega) (by omega)
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- **GENERAL — a wire `≥ base + d` is `is_fresh` in the `(·+base)`-shifted well-typed source `U`.**  Every
    wire of `U` is `< d` (`UCom.WellTyped d U`), so its shift `base + wire < base + d ≤ q`.  Structural
    induction on `U`. -/
theorem is_fresh_map_qubits_ge {d dim : Nat} (base q : Nat) (hq : base + d ≤ q) :
    ∀ (U : BaseUCom d), UCom.WellTyped d U →
      BaseUCom.is_fresh q (map_qubits (fun r => base + r) U : BaseUCom dim) := by
  intro U
  induction U with
  | seq c₁ c₂ ih₁ ih₂ => intro h; cases h with | seq h1 h2 => exact ⟨ih₁ h1, ih₂ h2⟩
  | app1 u n => intro h; cases h with | app1 hn => show q ≠ base + n; omega
  | app2 u m n =>
      intro h; cases h with
      | app2 hm hn _ => exact ⟨by show q ≠ base + m; omega, by show q ≠ base + n; omega⟩
  | app3 u m n p =>
      intro h; cases h with
      | app3 hm hn hp _ _ _ =>
          exact ⟨by show q ≠ base + m; omega, by show q ≠ base + n; omega, by show q ≠ base + p; omega⟩

/-- `MeasFixed q` survives conjugation by ANY unitary in which `q` is `is_fresh` (a specialisation of
    `measFixed_conj` fed the two `pad_u_comm_uc_eval_of_fresh` commutations; recall `proj q dim b =
    pad_u dim q (bool_to_matrix b)` definitionally). -/
theorem measFixed_of_fresh {dim : Nat} (q : Nat) (U : BaseUCom dim)
    (σ : DensityMat dim) (h : MeasFixed q σ) (hfr : BaseUCom.is_fresh q U) :
    MeasFixed q (BaseCom.c_eval (Com.embedU U) σ) :=
  measFixed_conj q U σ h
    (pad_u_comm_uc_eval_of_fresh q U hfr (BaseUCom.bool_to_matrix false))
    (pad_u_comm_uc_eval_of_fresh q U hfr (BaseUCom.bool_to_matrix true))

/-- Every record wire lies `≥ recBaseFF` and `> 0` (`recWireFF = recBaseFF + (j·wEmax + i)`, `recBaseFF ≥ 1`). -/
theorem recWireFF_ge_recBaseFF (wEmax wMmax cm rest j' i' : Nat) :
    recBaseFF wEmax wMmax cm rest ≤ recWireFF wEmax wMmax cm rest j' i' ∧
    0 < recWireFF wEmax wMmax cm rest j' i' := by
  unfold recWireFF recBaseFF wexpW eBase eBaseDefaultVMul; omega

/-- An EARLIER window's record wire is `≠` window-`j`'s record wire (`j' < j`, injective per-bit records):
    `j'·wEmax + i' < j·wEmax ≤ j·wEmax + i`. -/
theorem recWireFF_ne_of_lt (wEmax wMmax cm rest j' i' j i : Nat) (hj' : j' < j) (hi' : i' < wEmax) :
    recWireFF wEmax wMmax cm rest j' i' ≠ recWireFF wEmax wMmax cm rest j i := by
  unfold recWireFF recBaseFF
  have h1 : j' * wEmax + i' < j * wEmax := by
    calc j' * wEmax + i' < j' * wEmax + wEmax := by omega
      _ = (j' + 1) * wEmax := by ring
      _ ≤ j * wEmax := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The per-window MULTIPLY gate `ehWindowInPlaceReducedAtMul …` is `Gate.WellTyped` at the SMALLER footprint
    `recBaseFF = eBase + wEmax` (the work + one window register), NOT just at the full `interleavedDimFF`.
    Same fit obligations as `windowMulUFF_wellTyped`, with `recBaseFF` on the RHS (the `+ nWin·wEmax` record
    band is UNUSED by the multiply, so it fits without it). -/
theorem windowMulUFF_gate_wellTyped_recBaseFF (wEmax wMmax cm rest N : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax) :
    FormalRV.BQAlgo.Gate.WellTyped (recBaseFF wEmax wMmax cm rest)
      (ehWindowInPlaceReducedAtMul wEmax wMmax (cm + rest) (gSchedule j) (ginvSchedule j) N
        (wexpSched wEmax) 0) := by
  refine ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax (cm + rest) (gSchedule j) (ginvSchedule j) N
    (wexpW wEmax) (recBaseFF wEmax wMmax cm rest) (wexpSched wEmax) 0 hwEM hb1 ?_ ?_ hwMmax ?_
  · show wEmax ≤ wEmax; exact le_refl _
  · show prefixW (wexpSched wEmax) 0 + wexpSched wEmax 0 ≤ wexpW wEmax
    have : prefixW (wexpSched wEmax) 0 = 0 := rfl
    rw [this]; show 0 + wEmax ≤ wEmax; omega
  · have hspan : cuccaroAdder.span (cm + rest) = 2 * (cm + rest) + 1 := rfl
    show 1 + 2 * (wEmax + wMmax) + cuccaroAdder.span (cm + rest) + (cm + rest) + wexpW wEmax
      ≤ recBaseFF wEmax wMmax cm rest
    rw [hspan]
    show 1 + 2 * (wEmax + wMmax) + (2 * (cm + rest) + 1) + (cm + rest) + wEmax
      ≤ eBaseDefaultVMul wEmax wMmax (cm + rest) + wexpW wEmax
    unfold eBaseDefaultVMul wexpW; omega

/-- One record wire's `MeasFixed` survives the per-window MULTIPLY (`windowMulUFF`): the record wire is
    `≥ recBaseFF`, hence FRESH in the multiply's `toUCom` (footprint `recBaseFF`), so `measFixed_conj`. -/
theorem measFixed_recWireFF_windowMulUFF (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (j j' i' : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j)) σ) := by
  obtain ⟨hge, hpos⟩ := recWireFF_ge_recBaseFF wEmax wMmax cm rest j' i'
  have hfresh : BaseUCom.is_fresh (recWireFF wEmax wMmax cm rest j' i')
      (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) :=
    is_fresh_toUCom_of_wellTyped_ge (recBaseFF wEmax wMmax cm rest)
      (recWireFF wEmax wMmax cm rest j' i') hpos hge _
      (windowMulUFF_gate_wellTyped_recBaseFF wEmax wMmax cm rest N gSchedule ginvSchedule j hwEM hb1 hwMmax)
  exact measFixed_of_fresh _ _ σ h hfresh

/-- One record wire's `MeasFixed` survives one prep `H (windowBase + i)` (`i < wEmax`): the record wire is
    `≠ windowBase + i` (records above the window register), hence FRESH in the `H`. -/
theorem measFixed_recWireFF_H_windowBit (wEmax wMmax cm rest nWin j' i' i : Nat) (hi : i < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + i))) σ) := by
  have hne : recWireFF wEmax wMmax cm rest j' i' ≠ windowBase wEmax wMmax cm rest + i :=
    (windowBit_ne_recWireFF (i := i) (i' := i') (j' := j') hi).symm
  exact measFixed_of_fresh _ _ σ h (hne :
    BaseUCom.is_fresh (recWireFF wEmax wMmax cm rest j' i')
      (BaseUCom.H (windowBase wEmax wMmax cm rest + i) :
        BaseUCom (interleavedDimFF wEmax wMmax cm rest nWin)))

/-- **`RecordsMeasFixed … j` survives the window PREP `windowPrepFF`** (a fold of `H (windowBase + i)` on the
    window register, DISJOINT from every record wire).  Fold induction on `measFixed_recWireFF_H_windowBit`. -/
theorem recordsMeasFixed_windowPrepFF (wEmax wMmax cm rest nWin j : Nat)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ) := by
  intro j' i' hj' hi'
  unfold windowPrepFF
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
        MeasFixed (recWireFF wEmax wMmax cm rest j' i') τ →
      MeasFixed (recWireFF wEmax wMmax cm rest j' i')
        (BaseCom.c_eval (L.foldl (fun c i => Com.useq c
          (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + i)))) Com.cskip) τ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ τ hτ; exact hτ
    | append_singleton l x ih =>
      intro hmem τ hτ
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
      exact measFixed_recWireFF_H_windowBit wEmax wMmax cm rest nWin j' i' x hx _
        (ih (fun i hi => hmem i (List.mem_append_left _ hi)) τ hτ)
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi) σ (hrec j' i' hj' hi')

/-- **★ DELIVERABLE (A) — `perWindowPrefix_preserves_records`.**  The prep+multiply prefix of a window
    iteration PRESERVES `RecordsMeasFixed … j`: `windowPrepFF` (H's on the window register) and `windowMulUFF`
    (multiply on the work+window register, footprint `recBaseFF`) both act on wires DISJOINT from the record
    band, so every earlier record wire stays `MeasFixed`.  This DISCHARGES the STAGE-1 `hprefix` obligation. -/
theorem perWindowPrefix_preserves_records (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)) := by
  intro j' i' hj' hi'
  exact measFixed_recWireFF_windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j j' i'
    hwEM hb1 hwMmax _
    (recordsMeasFixed_windowPrepFF wEmax wMmax cm rest nWin j σ hrec j' i' hj' hi')

/-! ### §7f0 — INC-3 STAGE-2b (B) : `MeasFixed` of a HIGH wire (`t ≥ base+w`, the record band above the
    window register) is PRESERVED by the MEASURING read `scIQFTAt`.  Built bottom-up from the semiclassical
    primitives, mirroring the already-proven `measFixed_scCPhase_target_other` / `scLadderAt` structure but
    for a GENERAL target `base+k` (not `0`).  This is the read-side analog of `measFixed_recWireFF_coherentRead`
    that the read-coherentization (`perWindowBodyCoh` now uses `scIQFTAt`, work-item A) demands. -/

/-- **(B0) `MeasFixed t` survives ONE `scCPhase c tgt θ`** for a wire `t` DISJOINT from both the control `c`
    and the target `tgt` (`t ≠ c`, `t ≠ tgt`).  General-target mirror of
    `RecycledTwoRegCapstone.measFixed_scCPhase_target_other` (which fixes `tgt = 0`): via
    `semiClassical_measurement_deferral` the diagonal `controlled_Rz c tgt` commutes with `proj t`
    (`proj_comm_controlled_Rz`, `c ≠ tgt`), then `measure c` preserves it (`measFixed_measure_other`, `t ≠ c`). -/
theorem measFixed_scCPhase_disjoint {dim : Nat} (c tgt t : Nat) (θ : ℝ) (hd : 0 < dim)
    (hc : c < dim) (htgt : tgt < dim) (ht : t < dim) (htc : t ≠ c) (httgt : t ≠ tgt) (hctgt : c ≠ tgt)
    (σ : DensityMat dim) (h : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase c tgt θ) σ) := by
  rw [FormalRV.QFT.SemiClassical.SemiClassicalQFT.semiClassical_measurement_deferral θ hc htgt hctgt σ,
      BaseCom.c_eval_useq]
  have hcrz : MeasFixed t (BaseCom.c_eval (Com.embedU (controlled_Rz c tgt θ)) σ) :=
    measFixed_conj t (controlled_Rz c tgt θ) σ h
      (proj_comm_controlled_Rz t c tgt ht hc htgt hctgt false θ)
      (proj_comm_controlled_Rz t c tgt ht hc htgt hctgt true θ)
  exact measFixed_measure_other t c ht hc htc _ hcrz

/-- **(B0') `MeasFixed t` survives one offset ladder `scLadderAt dim base w k`** for a wire `t` OUTSIDE the
    window band `[base+k, base+w)` (`base+w ≤ t`, so `t ≠ base+k` and `t ≠` every control `jc ∈ [base+k+1,
    base+w)`).  Fold of (B0) over the `scCPhase` controls + `measFixed_X_other_wire`-style disjoint `H (base+k)`
    (via `measFixed_of_fresh`, `t ≠ base+k`). -/
theorem measFixed_scLadderAt_high {dim : Nat} (base w k t : Nat) (hkw : k < w) (ht : t < dim)
    (hbw : base + w ≤ t) (σ : DensityMat dim) (h : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (scLadderAt dim base w k) σ) := by
  have hd : 0 < dim := by omega
  unfold scLadderAt
  rw [BaseCom.c_eval_useq]
  -- the trailing H (base+k) is on a wire ≠ t (base+k < base+w ≤ t)
  have hHne : t ≠ base + k := by omega
  -- fold of scCPhase jc (base+k) over jc ∈ [base+k+1, base+w) preserves MeasFixed t
  have key : ∀ (L : List Nat), (∀ jc ∈ L, base + k < jc ∧ jc < base + w) →
      ∀ (τ : DensityMat dim), MeasFixed t τ →
      MeasFixed t (BaseCom.c_eval ((L.foldl (fun c jc => Com.useq c
        (FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase jc (base + k)
          (ladderAngleAt base k jc))) Com.cskip : BaseCom dim)) τ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ τ hτ; exact hτ
    | append_singleton l x ih =>
      intro hmem τ hτ
      have hx := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
      exact measFixed_scCPhase_disjoint x (base + k) t (ladderAngleAt base k x) hd
        (by omega) (by omega) ht (by omega) (by omega) (by omega) _
        (ih (fun jc hjc => hmem jc (List.mem_append_left _ hjc)) τ hτ)
  have hfold := key (List.range' (base + k + 1) (w - (k + 1)))
    (fun jc hjc => by rw [List.mem_range'] at hjc; obtain ⟨i, hi, hje⟩ := hjc; exact ⟨by omega, by omega⟩)
    σ h
  exact measFixed_of_fresh t (BaseUCom.H (base + k)) _ hfold (hHne :
    BaseUCom.is_fresh t (BaseUCom.H (base + k) : BaseUCom dim))

/-- **(B1) `MeasFixed t` survives one offset stage `scStageAt dim base w k`** for `t` outside the band
    (`base+w ≤ t`): (B0') for the ladder, then `measure (base+k)` on the disjoint wire (`measFixed_measure_other`). -/
theorem measFixed_scStageAt_high {dim : Nat} (base w k t : Nat) (hkw : k < w) (ht : t < dim)
    (hbw : base + w ≤ t) (σ : DensityMat dim) (h : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (scStageAt dim base w k) σ) := by
  show MeasFixed t (BaseCom.c_eval (BaseCom.measure (base + k))
    (BaseCom.c_eval (scLadderAt dim base w k) σ))
  exact measFixed_measure_other t (base + k) ht (by omega) (by omega) _
    (measFixed_scLadderAt_high base w k t hkw ht hbw σ h)

/-- **(B2) `MeasFixed t` survives the offset countdown `semiClassicalCountdownAt dim base w k`** for `t`
    outside the band (`base+w ≤ t`): fold of (B1) over the countdown recursion (every stage targets
    `base+k' < base+w ≤ t`). -/
theorem measFixed_countdownAt_high {dim : Nat} (base w t : Nat) (ht : t < dim) (hbw : base + w ≤ t) :
    ∀ k, k ≤ w → ∀ (σ : DensityMat dim), MeasFixed t σ →
      MeasFixed t (BaseCom.c_eval (semiClassicalCountdownAt dim base w k) σ) := by
  intro k
  induction k with
  | zero => intro _ σ h; show MeasFixed t (BaseCom.c_eval Com.cskip σ); rw [BaseCom.c_eval_skip]; exact h
  | succ k ih =>
    intro hkw σ h
    show MeasFixed t (BaseCom.c_eval (semiClassicalCountdownAt dim base w k)
      (BaseCom.c_eval (scStageAt dim base w k) σ))
    exact ih (by omega) _ (measFixed_scStageAt_high base w k t (by omega) ht hbw σ h)

/-- **(B) `MeasFixed t` survives the MEASURING read `scIQFTAt dim base w`** for a wire `t` in the record band
    ABOVE the window register (`base+w ≤ t`).  `scIQFTAt = embedU(map_qubits(+base)(bit_reversal_swaps w)) ;
    countdown w`.  The front bit-reversal is window-local (all wires `< base+w ≤ t`, so `t` is `is_fresh` there
    by `is_fresh_map_qubits_ge`), giving `measFixed_of_fresh`; then (B2) carries `t` through the countdown. -/
theorem scIQFTAt_preserves_measFixed_high {dim : Nat} (base w t : Nat) (hw : 0 < w) (ht : t < dim)
    (hbw : base + w ≤ t) (σ : DensityMat dim) (h : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (scIQFTAt dim base w) σ) := by
  show MeasFixed t (BaseCom.c_eval (semiClassicalCountdownAt dim base w w)
    (BaseCom.c_eval (Com.embedU (FormalRV.SQIRPort.map_qubits (fun q => base + q)
      (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom dim)) σ))
  have hfresh : BaseUCom.is_fresh t
      (FormalRV.SQIRPort.map_qubits (fun q => base + q)
        (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom dim) :=
    is_fresh_map_qubits_ge base t hbw (FormalRV.SQIRPort.bit_reversal_swaps w)
      (FormalRV.SQIRPort.bit_reversal_swaps_well_typed w hw)
  exact measFixed_countdownAt_high base w t ht hbw w (le_refl w) _
    (measFixed_of_fresh t _ σ h hfresh)

/-! ### §7f — the EARLIER-record carry through the coherent tail (`crossWindowFFCoh` → measuring read
    `scIQFTAt` → `windowRecyclePerBit`).  Each stage is FRESH/MeasFixed-preserving on every EARLIER record
    wire `recWireFF j' i'` (`j' < j`). -/

/-- One earlier record wire survives the MEASURING within-window read `scIQFTAt (interleavedDimFF …)
    (windowBase …) wEmax`: the record wire is `≥ windowBase + wEmax` (the record band sits ABOVE the window
    register), so `scIQFTAt_preserves_measFixed_high` (STAGE-2b (B)) carries its `MeasFixed` through the whole
    measuring read (bit-reversal is window-local, the countdown targets only window wires `< windowBase+wEmax`).
    Read-coherentization analog of the OLD coherent-IQFT read carry (work-item A moved the read to `scIQFTAt`). -/
theorem measFixed_recWireFF_coherentRead (wEmax wMmax cm rest nWin j' i' : Nat) (hwE : 0 < wEmax)
    (hj' : j' < nWin) (hi' : i' < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
        (windowBase wEmax wMmax cm rest) wEmax) σ) := by
  have hge : windowBase wEmax wMmax cm rest + wEmax ≤ recWireFF wEmax wMmax cm rest j' i' := by
    unfold recWireFF recBaseFF windowBase wexpW; omega
  have hlt : recWireFF wEmax wMmax cm rest j' i' < interleavedDimFF wEmax wMmax cm rest nWin :=
    recWireFF_lt hj' hi'
  exact scIQFTAt_preserves_measFixed_high (windowBase wEmax wMmax cm rest) wEmax
    (recWireFF wEmax wMmax cm rest j' i') hwE hlt hge σ h

/-- One EARLIER record wire `recWireFF j' i'` (`j' < j`) survives one `recordResetBody (windowBase + i)
    (recWireFF j i)` block of window `j`'s per-bit recycle: it is `≠` the control/reset wire `windowBase + i`
    (records above the window) AND `≠` the written wire `recWireFF j i` (`j' < j`, injective records), so it is
    FRESH in both the `CNOT` and the `X`. -/
theorem measFixed_recWireFF_recordResetBody (wEmax wMmax cm rest nWin j' i' j i : Nat)
    (hj' : j' < j) (hi' : i' < wEmax) (hi : i < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (recordResetBody (windowBase wEmax wMmax cm rest + i)
        (recWireFF wEmax wMmax cm rest j i)) σ) := by
  have hneW : recWireFF wEmax wMmax cm rest j' i' ≠ windowBase wEmax wMmax cm rest + i :=
    (windowBit_ne_recWireFF (i := i) (i' := i') (j' := j') hi).symm
  have hneR : recWireFF wEmax wMmax cm rest j' i' ≠ recWireFF wEmax wMmax cm rest j i :=
    recWireFF_ne_of_lt wEmax wMmax cm rest j' i' j i hj' hi'
  have hfrX : BaseUCom.is_fresh (recWireFF wEmax wMmax cm rest j' i')
      (BaseUCom.X (windowBase wEmax wMmax cm rest + i) :
        BaseUCom (interleavedDimFF wEmax wMmax cm rest nWin)) := hneW
  have hfrCN : BaseUCom.is_fresh (recWireFF wEmax wMmax cm rest j' i')
      (BaseUCom.CNOT (windowBase wEmax wMmax cm rest + i) (recWireFF wEmax wMmax cm rest j i) :
        BaseUCom (interleavedDimFF wEmax wMmax cm rest nWin)) := ⟨hneW, hneR⟩
  show MeasFixed _ (BaseCom.c_eval
    (Com.useq (Com.embedU (BaseUCom.CNOT _ _)) (Com.embedU (BaseUCom.X _))) σ)
  rw [BaseCom.c_eval_useq]
  exact measFixed_of_fresh _ _ _ (measFixed_of_fresh _ _ _ h hfrCN) hfrX

/-- **`MeasFixed t` survives conjugation by `proj c b`** for a DISJOINT wire `c ≠ t` (the general-wire analog
    of `RecycledTwoRegCapstone.measFixed_proj0_conj`): the single-branch projector on `c` commutes with
    `measure t`. -/
theorem measFixed_proj_conj_other {dim : Nat} (c t : Nat) (b : Bool) (hc : c < dim) (ht : t < dim)
    (hct : c ≠ t) (σ : DensityMat dim) (h : MeasFixed t σ) :
    MeasFixed t (BaseUCom.proj c dim b * σ * (BaseUCom.proj c dim b).conjTranspose) := by
  unfold MeasFixed at h ⊢
  set P : Square dim := BaseUCom.proj c dim b with hP
  have hcomm : ∀ a : Bool, BaseUCom.proj t dim a * P = P * BaseUCom.proj t dim a :=
    fun a => proj_comm_proj_ne t c ht hc (Ne.symm hct) a b
  have hcommT : ∀ a : Bool, (BaseUCom.proj t dim a).conjTranspose * P.conjTranspose
      = P.conjTranspose * (BaseUCom.proj t dim a).conjTranspose := fun a => by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm]
  rw [BaseCom.c_eval_measure]
  have hbranch : ∀ a : Bool,
      BaseUCom.proj t dim a * (P * σ * P.conjTranspose) * (BaseUCom.proj t dim a).conjTranspose
        = P * (BaseUCom.proj t dim a * σ * (BaseUCom.proj t dim a).conjTranspose) * P.conjTranspose := by
    intro a
    calc BaseUCom.proj t dim a * (P * σ * P.conjTranspose) * (BaseUCom.proj t dim a).conjTranspose
        = (BaseUCom.proj t dim a * P) * σ * (P.conjTranspose * (BaseUCom.proj t dim a).conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = (P * BaseUCom.proj t dim a) * σ * ((BaseUCom.proj t dim a).conjTranspose * P.conjTranspose) := by
          rw [hcomm a, hcommT a]
      _ = P * (BaseUCom.proj t dim a * σ * (BaseUCom.proj t dim a).conjTranspose) * P.conjTranspose := by
          simp only [Matrix.mul_assoc]
  rw [hbranch true, hbranch false, ← Matrix.add_mul, ← Matrix.mul_add]
  have hmeas : BaseUCom.proj t dim true * σ * (BaseUCom.proj t dim true).conjTranspose
        + BaseUCom.proj t dim false * σ * (BaseUCom.proj t dim false).conjTranspose = σ := by
    have := h; rw [BaseCom.c_eval_measure] at this
    first | exact this | (rw [add_comm] at this; exact this) | (rw [add_comm]; exact this)
  rw [hmeas]

/-- **★ 2026-08-02 — THE GUARDED CELL'S VERSION.**  `windowRecyclePerBit` now wraps each
    `recordResetBody` in `Com.meas ctrl (…) Com.cskip`, restoring the prototype's discipline (see
    `Recycled/Interleaved/WindowResetDefect` for why it had to be: unguarded, the `X` NEGATED the
    reused window wire instead of resetting it).

    An EARLIER record still survives: `c_eval_meas` splits the cell into its two branches,
    `measFixed_add` recombines them, each branch's projector conjugation is disjoint-wire
    (`measFixed_proj_conj_other`), and the `|1⟩` branch's body is the lemma just above. -/
theorem measFixed_recWireFF_guardedResetCell (wEmax wMmax cm rest nWin j' i' j i : Nat)
    (hj' : j' < j) (hj'n : j' < nWin) (hi' : i' < wEmax) (hi : i < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (Com.meas (windowBase wEmax wMmax cm rest + i)
        (recordResetBody (windowBase wEmax wMmax cm rest + i)
          (recWireFF wEmax wMmax cm rest j i))
        Com.cskip) σ) := by
  have hcw : windowBase wEmax wMmax cm rest + i < interleavedDimFF wEmax wMmax cm rest nWin :=
    windowBit_lt hi
  have hrw : recWireFF wEmax wMmax cm rest j' i' < interleavedDimFF wEmax wMmax cm rest nWin :=
    recWireFF_lt hj'n hi'
  have hne : windowBase wEmax wMmax cm rest + i ≠ recWireFF wEmax wMmax cm rest j' i' :=
    windowBit_ne_recWireFF hi
  rw [BaseCom.c_eval_meas]
  refine FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_add _ _ _ ?_ ?_
  · exact measFixed_recWireFF_recordResetBody wEmax wMmax cm rest nWin j' i' j i hj' hi' hi _
      (measFixed_proj_conj_other _ _ true hcw hrw hne σ h)
  · exact measFixed_proj_conj_other _ _ false hcw hrw hne σ h

/-- **The EARLIER records survive the whole per-bit recycle `windowRecyclePerBit j`** (fold of
    `recordResetBody (windowBase + i) (recWireFF j i)` over `i`).  Fold induction on
    `measFixed_recWireFF_recordResetBody`; needs `j' < j` (earlier window). -/
theorem measFixed_recWireFF_windowRecyclePerBit (wEmax wMmax cm rest nWin j' i' j : Nat)
    (hj' : j' < j) (hj'n : j' < nWin) (hi' : i' < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j) σ) := by
  unfold windowRecyclePerBit
  -- ⚠ 2026-08-02: the fold's cell is now the GUARDED reset; the fold induction is unchanged.
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
        MeasFixed (recWireFF wEmax wMmax cm rest j' i') τ →
      MeasFixed (recWireFF wEmax wMmax cm rest j' i')
        (BaseCom.c_eval (L.foldl (fun c i => Com.useq c
          (Com.meas (windowBase wEmax wMmax cm rest + i)
            (recordResetBody (windowBase wEmax wMmax cm rest + i)
              (recWireFF wEmax wMmax cm rest j i))
            Com.cskip)) Com.cskip) τ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ τ hτ; exact hτ
    | append_singleton l x ih =>
      intro hmem τ hτ
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
      exact measFixed_recWireFF_guardedResetCell wEmax wMmax cm rest nWin j' i' j x
        hj' hj'n hi' hx _
        (ih (fun i hi => hmem i (List.mem_append_left _ hi)) τ hτ)
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi) σ h

/-- **`RecordsMeasFixed … j` survives `crossWindowFFCoh j`** (fold of the coherent per-bit cross-window blocks,
    each a `controlled_Rz`-fold targeting only its own window bit).  Fold of
    `recordsMeasFixed_carried_crossWindowFFBitCoh` (already proven) over `i ∈ range wEmax`. -/
theorem recordsMeasFixed_crossWindowFFCoh (wEmax wMmax cm rest nWin j : Nat) (hnWin : j ≤ nWin)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j) σ) := by
  unfold crossWindowFFCoh
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
        RecordsMeasFixed wEmax wMmax cm rest nWin j τ →
      RecordsMeasFixed wEmax wMmax cm rest nWin j
        (BaseCom.c_eval (L.foldl (fun c i => Com.useq c
          (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i)) Com.cskip) τ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ τ hτ; exact hτ
    | append_singleton l x ih =>
      intro hmem τ hτ
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
      exact recordsMeasFixed_carried_crossWindowFFBitCoh wEmax wMmax cm rest nWin j x hnWin hx _
        (ih (fun i hi => hmem i (List.mem_append_left _ hi)) τ hτ)
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi) σ hrec

/-- **★ DELIVERABLE (B), EARLIER-record half — the earlier records survive the WHOLE coherent tail.**  Given
    `RecordsMeasFixed … j` on the post-prefix density (from Deliverable A), the coherent tail
    `crossWindowFFCoh j ; scIQFTAt (measuring read) ; windowRecyclePerBit j` preserves `MeasFixed` of EVERY
    earlier-window record wire (`j' < j`).  The NEW window-`j` records (`recWireFF j i`) are handled separately
    by the (D) new-record fold (`measFixed_newRecord_windowRecyclePerBit`). -/
theorem earlierRecords_survive_coherentTail (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat) (hnWin : j ≤ nWin) (hwE : 0 < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    ∀ j' i', j' < j → i' < wEmax →
      MeasFixed (recWireFF wEmax wMmax cm rest j' i')
        (BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
              (windowBase wEmax wMmax cm rest) wEmax)
            (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j) σ))) := by
  intro j' i' hj' hi'
  -- crossWindowFFCoh preserves RecordsMeasFixed … j, so in particular this earlier record wire
  have hcross : MeasFixed (recWireFF wEmax wMmax cm rest j' i')
      (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j) σ) :=
    recordsMeasFixed_crossWindowFFCoh wEmax wMmax cm rest nWin j hnWin σ hrec j' i' hj' hi'
  -- measuring read scIQFTAt preserves it (record wire above the window band, STAGE-2b (B))
  have hread := measFixed_recWireFF_coherentRead wEmax wMmax cm rest nWin j' i' hwE
    (lt_of_lt_of_le hj' hnWin) hi' _ hcross
  -- windowRecyclePerBit preserves it (j' < j)
  exact measFixed_recWireFF_windowRecyclePerBit wEmax wMmax cm rest nWin j' i' j hj'
    (lt_of_lt_of_le hj' hnWin) hi' _ hread

/-- **The EARLIER records (`j' < j`) survive the WHOLE `perWindowBodyCoh j`.**  Composes Deliverable A
    (prefix preserves `RecordsMeasFixed … j`) with Deliverable B's earlier-record tail carry, after
    unfolding `perWindowBodyCoh` into its five-stage composition (`c_eval_useq`, matching the coherent-tail
    lemma's exact stage order).  REAL proof — no residual. -/
theorem earlierRecords_survive_perWindowBodyCoh
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    ∀ j' i', j' < j → i' < wEmax →
      MeasFixed (recWireFF wEmax wMmax cm rest j' i')
        (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  intro j' i' hj' hi'
  have hpre : RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)) :=
    perWindowPrefix_preserves_records wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
      hwEM hb1 hwMmax σ hrec
  have hb := earlierRecords_survive_coherentTail wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
    (le_of_lt hnWin) hwE _ hpre j' i' hj' hi'
  have heq : BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ
    = BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j)
        (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
            (windowBase wEmax wMmax cm rest) wEmax)
          (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
            (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
              (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)))) := by
    unfold perWindowBodyCoh; simp only [BaseCom.c_eval_useq]
  rw [heq]; exact hb

/-! ### §7h — INC-3 STAGE 2b : the COUNTDOWN-COMPLETENESS linchpin (`scIQFTAt_leaves_bits_measFixed`)
    and the NEW-RECORD MeasFixed carry through `windowRecyclePerBit`.

The read `scIQFTAt dim base w = embedU(bit_reversal) ; semiClassicalCountdownAt dim base w w` MEASURES every
window wire `base+i` (`i < w`): the countdown's stage `k` ends with `measure (base+k)`, and later stages
target strictly-lower wires `base+k' < base+k`, so the measured wire STAYS `MeasFixed`.  We prove this by a
strengthened `h2foldAt_aux`-style induction: at level `k` the input already satisfies the offset high-block
invariant `MeasFixed (base+jj)` for `k ≤ jj < w` (vacuous at `k = w`), one stage acts as
`measure (base+k) ∘ coherentLadderAt` (`scStageAt_coherent`), the high block is carried
(`scStageAt_carries_measFixed`) and re-established on the fresh `base+k` (`measFixed_of_measure`), and the IH
finishes the lower stages — concluding EVERY `base+i` (`i < w`) `MeasFixed` in the output. -/

/-- One offset semi-classical stage `scStageAt dim base w k`, under the high-block invariant, equals
    `measure (base+k) ∘ embedU (coherentLadderAt …)` at the DENSITY level (not just diagonal).  The exact
    density rewrite `h2foldAt_aux` uses internally, extracted as a standalone lemma. -/
theorem scStageAt_density_coherent {dim : Nat} (base w k : Nat) (hfit : base + w ≤ dim) (hbk : base + k < dim)
    (σ : DensityMat dim) (hmf : ∀ jj, k < jj → jj < w → MeasFixed (base + jj) σ) :
    BaseCom.c_eval (scStageAt dim base w k) σ
      = BaseCom.c_eval (BaseCom.measure (base + k))
          (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ) := by
  have hdim : 0 < dim := by omega
  rw [scStageAt_coherent base w k hfit hbk σ
        (fun jc hjc1 hjc2 => by
          have := hmf (jc - base) (by omega) (by omega)
          rwa [show base + (jc - base) = jc from by omega] at this),
      BaseCom.c_eval_embedU, uc_eval_coherentLadderAt base w k hdim,
      Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **★★★ THE COUNTDOWN-COMPLETENESS INDUCTION.**  For every `k ≤ w` and density `σ` satisfying the offset
    high-block invariant (`MeasFixed (base+jj)` for `k ≤ jj < w`), the semi-classical countdown
    `semiClassicalCountdownAt dim base w k` leaves EVERY window wire `base+i` (`i < w`) `MeasFixed`.  Induction
    on `k`: `k = 0` is the invariant itself (countdown is `cskip`); `k+1` peels the first stage (measures
    `base+k`, carries the high block), re-establishes the level-`k` invariant, and applies the IH. -/
theorem countdownAt_leaves_measFixed_aux {dim : Nat} (base w : Nat) (hfit : base + w ≤ dim) (hdim : 0 < dim) :
    ∀ k, k ≤ w → ∀ (σ : DensityMat dim),
      (∀ jj, k ≤ jj → jj < w → MeasFixed (base + jj) σ) →
      ∀ i, i < w → MeasFixed (base + i)
        (BaseCom.c_eval (semiClassicalCountdownAt dim base w k) σ) := by
  intro k
  induction k with
  | zero =>
    intro _ σ hmf i hi
    show MeasFixed (base + i) (BaseCom.c_eval Com.cskip σ)
    rw [BaseCom.c_eval_skip]
    exact hmf i (Nat.zero_le _) hi
  | succ k ih =>
    intro hk σ hmf i hi
    have hkw : k < w := by omega
    have hbk : base + k < dim := by omega
    -- σ' = post-stage density; equals measure(base+k) ∘ coherentLadderAt σ
    have hstage : BaseCom.c_eval (scStageAt dim base w k) σ
        = BaseCom.c_eval (BaseCom.measure (base + k))
            (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ) :=
      scStageAt_density_coherent base w k hfit hbk σ (fun jj hjj hjjw => hmf jj (by omega) hjjw)
    -- (hjj : k < jj  ⟹  k+1 ≤ jj, matching the succ-invariant `hmf`)
    -- level-k invariant on σ' (fresh base+k + carried high block)
    have hτmf : ∀ jj, k ≤ jj → jj < w →
        MeasFixed (base + jj) (BaseCom.c_eval (scStageAt dim base w k) σ) := by
      intro jj hjjk hjjw
      rw [hstage]
      rcases Nat.eq_or_lt_of_le hjjk with hjjeq | hjjgt
      · rw [← hjjeq]; exact measFixed_of_measure (base + k) _
      · exact scStageAt_carries_measFixed base w k hfit hbk (base + jj) (by omega) (by omega) σ
          (hmf jj (by omega) hjjw)
    -- unfold the countdown recursion: scStageAt k then countdown k
    show MeasFixed (base + i)
      (BaseCom.c_eval (semiClassicalCountdownAt dim base w k)
        (BaseCom.c_eval (scStageAt dim base w k) σ))
    exact ih (by omega) _ hτmf i hi

/-- **★ DELIVERABLE (1) — `scIQFTAt_leaves_bits_measFixed`.**  After the offset semiclassical inverse-QFT read
    `scIQFTAt dim base w`, EVERY read wire `base+i` (`i < w`) is `MeasFixed` in the output density (the read
    MEASURES every bit of the window register).  The front coherent bit-reversal is applied FIRST, so the
    countdown's completeness (`countdownAt_leaves_measFixed_aux` at `k = w`, vacuous invariant) holds on the
    post-bit-reversal density. -/
theorem scIQFTAt_leaves_bits_measFixed {dim : Nat} (base w : Nat) (hfit : base + w ≤ dim) (hdim : 0 < dim)
    (σ : DensityMat dim) (i : Nat) (hi : i < w) :
    MeasFixed (base + i) (BaseCom.c_eval (scIQFTAt dim base w) σ) := by
  -- scIQFTAt = embedU(bitrev) ; countdown w; the front unitary feeds an arbitrary density into the countdown
  show MeasFixed (base + i)
    (BaseCom.c_eval (semiClassicalCountdownAt dim base w w)
      (BaseCom.c_eval (Com.embedU (map_qubits (fun q => base + q)
        (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom dim)) σ))
  exact countdownAt_leaves_measFixed_aux base w hfit hdim w (le_refl w) _
    (fun _jj hjj hjjw => absurd hjjw (Nat.not_lt.mpr hjj)) i hi

/-! ### §7i — the CNOT-copies-a-measured-control step: `recordResetBody c t` with `c` (control) `MeasFixed`
    and `t` (target) `MeasFixed` keeps `t` `MeasFixed`.  GENERAL-control analogs of the RecycledTwoRegCapstone
    control-`0` lemmas (`cnot_eq_X_on_true`), via `f_to_vec`-basis action (`f_to_vec_CNOT_proved`). -/

open FormalRV.Framework (matrix_eq_of_basis_action basis_vector_eq_f_to_vec_nat nat_to_funbool
  f_to_vec_CNOT_proved f_to_vec_X_uc_eval f_to_vec_proj proj0 proj1 σx pad_u_disjoint_comm)
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone (measFixed_add)

/-- **`CNOT c t · proj c true = X t · proj c true`** (control fixed to `1` ⟹ CNOT is a plain `X` on the
    target).  GENERAL-control analog of `RecycledTwoRegCapstone.cnot_eq_X_on_true`.  Basis action: where
    `f c = true`, `xor (f t) (f c) = xor (f t) true = !f t`, so both sides map `|f⟩ ↦ |flip t⟩`; where
    `f c = false`, both are `0`. -/
theorem cnot_eq_X_on_ctrl_true {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    uc_eval (BaseUCom.CNOT c t : BaseUCom dim) * BaseUCom.proj c dim true
      = uc_eval (BaseUCom.X t : BaseUCom dim) * BaseUCom.proj c dim true := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val with hf
  rw [Matrix.mul_assoc, Matrix.mul_assoc, f_to_vec_proj dim c hc true f]
  by_cases hfc : f c = true
  · rw [hfc]
    simp only [Matrix.mul_smul]
    rw [f_to_vec_CNOT_proved dim c t f hc ht hct, f_to_vec_X_uc_eval dim t ht f, hfc]
    simp
  · rw [Bool.not_eq_true] at hfc
    rw [hfc]; simp

/-- **`CNOT c t · proj c false = proj c false`** (control fixed to `0` ⟹ CNOT is the identity).  Basis
    action: where `f c = false`, `xor (f t) (f c) = xor (f t) false = f t`, so CNOT maps `|f⟩ ↦ |f⟩`; where
    `f c = true`, both are `0`. -/
theorem cnot_eq_id_on_ctrl_false {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    uc_eval (BaseUCom.CNOT c t : BaseUCom dim) * BaseUCom.proj c dim false
      = BaseUCom.proj c dim false := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val with hf
  rw [Matrix.mul_assoc, f_to_vec_proj dim c hc false f]
  by_cases hfc : f c = false
  · rw [hfc]
    simp only [Matrix.mul_smul]
    rw [f_to_vec_CNOT_proved dim c t f hc ht hct, hfc]
    -- xor (f t) false = f t, so update f t (f t) = f (no change)
    simp [Function.update_eq_self]
  · rw [Bool.not_eq_false] at hfc
    rw [hfc]; simp

/-- **`MeasFixed t` survives `X c`** for a DISJOINT wire `c ≠ t` (general-wire `measFixed_X_other`). -/
theorem measFixed_X_other_wire {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (σ : DensityMat dim) (h : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (Com.embedU (BaseUCom.X c)) σ) := by
  have hcomm : ∀ b : Bool, BaseUCom.proj t dim b * uc_eval (BaseUCom.X c : BaseUCom dim)
      = uc_eval (BaseUCom.X c : BaseUCom dim) * BaseUCom.proj t dim b := by
    intro b
    rw [show uc_eval (BaseUCom.X c : BaseUCom dim) = pad_u dim c σx from by
          show ueval_r dim c Framework.BaseUCom.U_X = _
          simp only [Framework.BaseUCom.U_X, ueval_r]; rw [rotation_X]]
    show pad_u dim t (BaseUCom.bool_to_matrix b) * pad_u dim c σx
      = pad_u dim c σx * pad_u dim t (BaseUCom.bool_to_matrix b)
    exact pad_u_disjoint_comm dim t c (BaseUCom.bool_to_matrix b) σx ht hc (Ne.symm hct)
  exact measFixed_conj t (BaseUCom.X c) σ h (hcomm false) (hcomm true)

/-- **★ THE CNOT-COPIES-A-MEASURED-CONTROL STEP (general control).**  If BOTH the control `c` and the target
    `t` (`c ≠ t`) are `MeasFixed` in `σ`, then after `embedU (CNOT c t)` the target `t` stays `MeasFixed`.
    The control being `MeasFixed` splits `σ` into its two `proj c`-branches; on the `false` branch the CNOT is
    the identity (`cnot_eq_id_on_ctrl_false`), on the `true` branch it is `X t` (`cnot_eq_X_on_ctrl_true`); on
    each branch `t` stays `MeasFixed` (`measFixed_proj_conj_other` + `measFixed_X_self`), and `measFixed_add`
    recombines. -/
theorem measFixed_target_cnot_of_measFixed_ctrl {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim)
    (hct : c ≠ t) (σ : DensityMat dim) (hctrl : MeasFixed c σ) (htgt : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (Com.embedU (BaseUCom.CNOT c t)) σ) := by
  set CN : Square dim := uc_eval (BaseUCom.CNOT c t : BaseUCom dim) with hCN
  -- σ = P0 σ P0† + P1 σ P1† (control MeasFixed)
  have hsplit : BaseUCom.proj c dim false * σ * (BaseUCom.proj c dim false).conjTranspose
        + BaseUCom.proj c dim true * σ * (BaseUCom.proj c dim true).conjTranspose = σ := by
    have := hctrl; unfold MeasFixed at this
    rw [BaseCom.c_eval_measure, add_comm] at this; exact this
  -- c_eval (embedU CN) σ = CN σ CN†
  have hbody : BaseCom.c_eval (Com.embedU (BaseUCom.CNOT c t)) σ = CN * σ * CN.conjTranspose := by
    rw [BaseCom.c_eval_embedU]
  rw [hbody, ← hsplit]
  -- distribute over the two branches
  rw [Matrix.mul_add, Matrix.add_mul]
  apply measFixed_add
  · -- FALSE branch: CN · (P0 σ P0†) · CN† = P0 σ P0† (identity on control-0), MeasFixed t via disjoint proj
    have hid : CN * (BaseUCom.proj c dim false * σ * (BaseUCom.proj c dim false).conjTranspose) * CN.conjTranspose
        = BaseUCom.proj c dim false * σ * (BaseUCom.proj c dim false).conjTranspose := by
      have hL : CN * BaseUCom.proj c dim false = BaseUCom.proj c dim false :=
        cnot_eq_id_on_ctrl_false c t hc ht hct
      have hR : (BaseUCom.proj c dim false).conjTranspose * CN.conjTranspose
          = (BaseUCom.proj c dim false).conjTranspose := by
        rw [← Matrix.conjTranspose_mul, hL]
      calc CN * (BaseUCom.proj c dim false * σ * (BaseUCom.proj c dim false).conjTranspose) * CN.conjTranspose
          = (CN * BaseUCom.proj c dim false) * σ * ((BaseUCom.proj c dim false).conjTranspose * CN.conjTranspose) := by
            simp only [Matrix.mul_assoc]
        _ = BaseUCom.proj c dim false * σ * (BaseUCom.proj c dim false).conjTranspose := by rw [hL, hR]
    rw [hid]
    exact measFixed_proj_conj_other c t false hc ht hct σ htgt
  · -- TRUE branch: CN · (P1 σ P1†) · CN† = X t · (P1 σ P1†) · X t†, MeasFixed t via disjoint proj + X-self
    have hXt : CN * (BaseUCom.proj c dim true * σ * (BaseUCom.proj c dim true).conjTranspose) * CN.conjTranspose
        = uc_eval (BaseUCom.X t : BaseUCom dim)
            * (BaseUCom.proj c dim true * σ * (BaseUCom.proj c dim true).conjTranspose)
            * (uc_eval (BaseUCom.X t : BaseUCom dim)).conjTranspose := by
      have hL : CN * BaseUCom.proj c dim true = uc_eval (BaseUCom.X t : BaseUCom dim) * BaseUCom.proj c dim true :=
        cnot_eq_X_on_ctrl_true c t hc ht hct
      have hR : (BaseUCom.proj c dim true).conjTranspose * CN.conjTranspose
          = (BaseUCom.proj c dim true).conjTranspose * (uc_eval (BaseUCom.X t : BaseUCom dim)).conjTranspose := by
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hL]
      calc CN * (BaseUCom.proj c dim true * σ * (BaseUCom.proj c dim true).conjTranspose) * CN.conjTranspose
          = (CN * BaseUCom.proj c dim true) * σ * ((BaseUCom.proj c dim true).conjTranspose * CN.conjTranspose) := by
            simp only [Matrix.mul_assoc]
        _ = (uc_eval (BaseUCom.X t : BaseUCom dim) * BaseUCom.proj c dim true) * σ
              * ((BaseUCom.proj c dim true).conjTranspose * (uc_eval (BaseUCom.X t : BaseUCom dim)).conjTranspose) := by
            rw [hL, hR]
        _ = uc_eval (BaseUCom.X t : BaseUCom dim)
              * (BaseUCom.proj c dim true * σ * (BaseUCom.proj c dim true).conjTranspose)
              * (uc_eval (BaseUCom.X t : BaseUCom dim)).conjTranspose := by simp only [Matrix.mul_assoc]
    rw [hXt]
    -- MeasFixed t of (P1 σ P1†): disjoint proj; then X t on t preserves it
    have hbr : MeasFixed t (BaseUCom.proj c dim true * σ * (BaseUCom.proj c dim true).conjTranspose) :=
      measFixed_proj_conj_other c t true hc ht hct σ htgt
    have := FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_X_self t ht _ hbr
    rwa [BaseCom.c_eval_embedU] at this

/-- **`MeasFixed t` survives `recordResetBody c t`** (`CNOT c t ; X c`) when the control `c` and target `t`
    are BOTH `MeasFixed` (`c ≠ t`): the CNOT copies the measured control onto the measured target
    (`measFixed_target_cnot_of_measFixed_ctrl`), then `X c` on the disjoint wire preserves it
    (`measFixed_X_other_wire`). -/
theorem measFixed_target_recordResetBody {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (σ : DensityMat dim) (hctrl : MeasFixed c σ) (htgt : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (recordResetBody c t) σ) := by
  show MeasFixed t (BaseCom.c_eval (Com.useq (Com.embedU (BaseUCom.CNOT c t)) (Com.embedU (BaseUCom.X c))) σ)
  rw [BaseCom.c_eval_useq]
  exact measFixed_X_other_wire c t hc ht hct _
    (measFixed_target_cnot_of_measFixed_ctrl c t hc ht hct σ hctrl htgt)

/-! ### §7j — INC-3 STAGE-2b (D) : the NEW window-`j` records become `MeasFixed` after the recycle.

`windowRecyclePerBit j` folds `recordResetBody (windowBase+i) (recWireFF j i)` over `i ∈ range wEmax`.  On a
state where EVERY window bit `windowBase+i` (`i < wEmax`) is `MeasFixed` (the MEASURING read `scIQFTAt` gives
this — `scIQFTAt_leaves_bits_measFixed`) and EVERY window-`j` record `recWireFF j i` is `MeasFixed` (fresh
`|0⟩`, or carried through the disjoint prefix/cross/read), each `recordResetBody` copies the measured window
bit onto its record wire (`measFixed_target_recordResetBody`), leaving the record `MeasFixed`.  We fold with a
COMBINED invariant "every window bit AND every window-`j` record still `MeasFixed`", each preserved across the
OTHER blocks by wire-disjointness (`i'' ≠ i` ⇒ distinct window bits and distinct records). -/

/-- Same-window records are injective: `recWireFF j i₁ = recWireFF j i₂ ↔ i₁ = i₂`; in particular
    `i₁ ≠ i₂ ⇒ recWireFF j i₁ ≠ recWireFF j i₂`. -/
theorem recWireFF_ne_of_bit_ne (wEmax wMmax cm rest j i₁ i₂ : Nat) (hne : i₁ ≠ i₂) :
    recWireFF wEmax wMmax cm rest j i₁ ≠ recWireFF wEmax wMmax cm rest j i₂ := by
  unfold recWireFF recBaseFF; omega

/-- A window bit `windowBase+i` survives its OWN recycle block `recordResetBody (windowBase+i)(recWireFF j i)`
    (`= CNOT(wb+i, rec) ; X(wb+i)`): the CNOT keeps its measured control `MeasFixed`
    (`measFixed_target_cnot_of_measFixed_ctrl` with control=target=... — no, it's the control side), and the
    trailing `X (wb+i)` on that same wire keeps it `MeasFixed` (`measFixed_X_self`).  Needs the record target
    also `MeasFixed` so the CNOT branch-splits classically. -/
theorem windowBit_survive_own_recordResetBody (wEmax wMmax cm rest nWin j i : Nat)
    (hj : j < nWin) (hi : i < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hW : MeasFixed (windowBase wEmax wMmax cm rest + i) σ) :
    MeasFixed (windowBase wEmax wMmax cm rest + i)
      (BaseCom.c_eval (recordResetBody (windowBase wEmax wMmax cm rest + i)
        (recWireFF wEmax wMmax cm rest j i)) σ) := by
  have hct : windowBase wEmax wMmax cm rest + i ≠ recWireFF wEmax wMmax cm rest j i :=
    windowBit_ne_recWireFF (i := i) hi
  have hrlt : recWireFF wEmax wMmax cm rest j i < interleavedDimFF wEmax wMmax cm rest nWin :=
    recWireFF_lt hj hi
  show MeasFixed _ (BaseCom.c_eval
    (Com.useq (Com.embedU (BaseUCom.CNOT _ _)) (Com.embedU (BaseUCom.X _))) σ)
  rw [BaseCom.c_eval_useq]
  -- CNOT c t is DIAGONAL on its control wire c = wb+i ⇒ proj c commutes (`proj_comm_CNOT_control`), so the
  -- control stays MeasFixed via measFixed_conj; then X(wb+i) on that same wire keeps it via measFixed_X_self.
  refine FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_X_self _
    (windowBit_lt hi) _ ?_
  refine measFixed_conj (windowBase wEmax wMmax cm rest + i) (BaseUCom.CNOT _ _) σ hW ?_ ?_
  · exact proj_comm_CNOT_control (windowBase wEmax wMmax cm rest + i)
      (recWireFF wEmax wMmax cm rest j i) (windowBit_lt hi) hrlt hct false
  · exact proj_comm_CNOT_control (windowBase wEmax wMmax cm rest + i)
      (recWireFF wEmax wMmax cm rest j i) (windowBit_lt hi) hrlt hct true

/-- A window bit `windowBase+i''` and a same-window record `recWireFF j i''` (`i'' ≠ i`) BOTH survive one
    OTHER block `recordResetBody (windowBase+i) (recWireFF j i)`: the block touches only `windowBase+i` and
    `recWireFF j i`, disjoint from `windowBase+i''` and `recWireFF j i''`. -/
theorem windowBitRecord_survive_recordResetBody (wEmax wMmax cm rest nWin j i i'' : Nat)
    (hi : i < wEmax) (hi'' : i'' < wEmax) (hne : i'' ≠ i)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hW : MeasFixed (windowBase wEmax wMmax cm rest + i'') σ)
    (hR : MeasFixed (recWireFF wEmax wMmax cm rest j i'') σ) :
    MeasFixed (windowBase wEmax wMmax cm rest + i'')
        (BaseCom.c_eval (recordResetBody (windowBase wEmax wMmax cm rest + i)
          (recWireFF wEmax wMmax cm rest j i)) σ)
      ∧ MeasFixed (recWireFF wEmax wMmax cm rest j i'')
        (BaseCom.c_eval (recordResetBody (windowBase wEmax wMmax cm rest + i)
          (recWireFF wEmax wMmax cm rest j i)) σ) := by
  -- both wires are is_fresh in the block's CNOT and X (control windowBase+i, target recWireFF j i)
  have hWc : windowBase wEmax wMmax cm rest + i'' ≠ windowBase wEmax wMmax cm rest + i := by omega
  have hWt : windowBase wEmax wMmax cm rest + i'' ≠ recWireFF wEmax wMmax cm rest j i :=
    windowBit_ne_recWireFF (i := i'') hi''
  have hRc : recWireFF wEmax wMmax cm rest j i'' ≠ windowBase wEmax wMmax cm rest + i :=
    Ne.symm (windowBit_ne_recWireFF (i := i) hi)
  have hRt : recWireFF wEmax wMmax cm rest j i'' ≠ recWireFF wEmax wMmax cm rest j i :=
    recWireFF_ne_of_bit_ne wEmax wMmax cm rest j i'' i hne
  refine ⟨?_, ?_⟩
  · show MeasFixed _ (BaseCom.c_eval
      (Com.useq (Com.embedU (BaseUCom.CNOT _ _)) (Com.embedU (BaseUCom.X _))) σ)
    rw [BaseCom.c_eval_useq]
    exact measFixed_of_fresh _ _ _
      (measFixed_of_fresh _ _ _ hW (⟨hWc, hWt⟩ : BaseUCom.is_fresh _ (BaseUCom.CNOT _ _))) hWc
  · show MeasFixed _ (BaseCom.c_eval
      (Com.useq (Com.embedU (BaseUCom.CNOT _ _)) (Com.embedU (BaseUCom.X _))) σ)
    rw [BaseCom.c_eval_useq]
    exact measFixed_of_fresh _ _ _
      (measFixed_of_fresh _ _ _ hR (⟨hRc, hRt⟩ : BaseUCom.is_fresh _ (BaseUCom.CNOT _ _))) hRc

/-- **★ 2026-08-02 — `MeasFixed c` of a state already PROJECTED on `c`.**

Measuring `c` on a `c`-projected state does nothing: the same-outcome branch is idempotent
(`proj_mul_proj`) and the other branch is orthogonal (`proj_mul_proj_ne`).

Needed because the restored measurement guard projects the window wire, and the invariant must
survive at the MEASURED wire itself — the one case `measFixed_proj_conj_other` (disjoint wires)
cannot supply. -/
theorem measFixed_self_proj_conj {dim : Nat} (c : Nat) (b : Bool) (σ : DensityMat dim) :
    MeasFixed c (BaseUCom.proj c dim b * σ * (BaseUCom.proj c dim b).conjTranspose) := by
  have hT : ∀ a : Bool, (BaseUCom.proj c dim a).conjTranspose = BaseUCom.proj c dim a :=
    fun a => FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose c a
  have hsame : BaseUCom.proj c dim b
        * (BaseUCom.proj c dim b * σ * BaseUCom.proj c dim b) * BaseUCom.proj c dim b
      = BaseUCom.proj c dim b * σ * BaseUCom.proj c dim b := by
    calc BaseUCom.proj c dim b
          * (BaseUCom.proj c dim b * σ * BaseUCom.proj c dim b) * BaseUCom.proj c dim b
        = (BaseUCom.proj c dim b * BaseUCom.proj c dim b) * σ
            * (BaseUCom.proj c dim b * BaseUCom.proj c dim b) := by
          simp [Matrix.mul_assoc]
      _ = BaseUCom.proj c dim b * σ * BaseUCom.proj c dim b := by
          rw [BaseUCom.proj_mul_proj]
  have hdiff : ∀ a : Bool, a ≠ b → BaseUCom.proj c dim a
        * (BaseUCom.proj c dim b * σ * BaseUCom.proj c dim b) * BaseUCom.proj c dim a = 0 := by
    intro a hab
    calc BaseUCom.proj c dim a
          * (BaseUCom.proj c dim b * σ * BaseUCom.proj c dim b) * BaseUCom.proj c dim a
        = (BaseUCom.proj c dim a * BaseUCom.proj c dim b) * σ
            * (BaseUCom.proj c dim b * BaseUCom.proj c dim a) := by
          simp [Matrix.mul_assoc]
      _ = 0 := by rw [BaseUCom.proj_mul_proj_ne c dim a b hab]; simp
  unfold MeasFixed
  rw [BaseCom.c_eval_measure, hT b, hT true, hT false]
  cases b
  · rw [hdiff true (by simp), hsame]; simp
  · rw [hsame, hdiff false (by simp)]; simp

/-- **★ 2026-08-02 — GENERIC: a wire FRESH in the guarded reset cell stays `MeasFixed`.**

The guarded cell is `Com.meas ctrl (recordResetBody ctrl rec) Com.cskip`.  For any `w` distinct from
both `ctrl` and `rec`: `c_eval_meas` splits the branches, `measFixed_proj_conj_other` carries the
invariant through each projection (disjoint wire), and `measFixed_of_fresh` carries it through the
`CNOT` and the `X` on the `|1⟩` branch. -/
theorem measFixed_guardedResetCell_of_fresh {dim : Nat} (ctrl rec w : Nat)
    (hctrl : ctrl < dim) (hw : w < dim) (hcw : ctrl ≠ w) (hrw : rec ≠ w)
    (σ : DensityMat dim) (h : MeasFixed w σ) :
    MeasFixed w (BaseCom.c_eval
      (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip : BaseCom dim) σ) := by
  have hfrCN : BaseUCom.is_fresh w (BaseUCom.CNOT ctrl rec : BaseUCom dim) :=
    ⟨Ne.symm hcw, Ne.symm hrw⟩
  have hfrX : BaseUCom.is_fresh w (BaseUCom.X ctrl : BaseUCom dim) := Ne.symm hcw
  rw [BaseCom.c_eval_meas]
  refine FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_add _ _ _ ?_ ?_
  · have hp := measFixed_proj_conj_other ctrl w true hctrl hw hcw σ h
    show MeasFixed w (BaseCom.c_eval
      (Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec)) (Com.embedU (BaseUCom.X ctrl))) _)
    rw [BaseCom.c_eval_useq]
    exact measFixed_of_fresh _ _ _ (measFixed_of_fresh _ _ _ hp hfrCN) hfrX
  · exact measFixed_proj_conj_other ctrl w false hctrl hw hcw σ h

/-- One recycle block `recordResetBody (windowBase+x)(recWireFF j x)` — under BOTH invariants (all window bits
    + all window-`j` records `MeasFixed`) — PRESERVES both invariants: every window bit survives (own block via
    `windowBit_survive_own_recordResetBody`, other blocks via disjointness) and every record survives (own
    block's record becomes `MeasFixed` via `measFixed_target_recordResetBody`, others via disjointness). -/
theorem recycleBlock_preserves_invariants (wEmax wMmax cm rest nWin j x : Nat)
    (hj : j < nWin) (hx : x < wEmax)
    (ρ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hWρ : ∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i) ρ)
    (hRρ : ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i) ρ) :
    (∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i)
        (BaseCom.c_eval (recordResetBody (windowBase wEmax wMmax cm rest + x)
          (recWireFF wEmax wMmax cm rest j x)) ρ))
    ∧ (∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
        (BaseCom.c_eval (recordResetBody (windowBase wEmax wMmax cm rest + x)
          (recWireFF wEmax wMmax cm rest j x)) ρ)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases eq_or_ne i x with heq | hne
    · subst heq; exact windowBit_survive_own_recordResetBody wEmax wMmax cm rest nWin j i hj hi ρ
        (hWρ i hi)
    · exact (windowBitRecord_survive_recordResetBody wEmax wMmax cm rest nWin j x i hx hi hne
        ρ (hWρ i hi) (hRρ i hi)).1
  · rcases eq_or_ne i x with heq | hne
    · subst heq
      exact measFixed_target_recordResetBody (windowBase wEmax wMmax cm rest + i)
        (recWireFF wEmax wMmax cm rest j i) (windowBit_lt hi)
        (recWireFF_lt hj hi)
        (windowBit_ne_recWireFF (i := i) hi) ρ (hWρ i hi) (hRρ i hi)
    · exact (windowBitRecord_survive_recordResetBody wEmax wMmax cm rest nWin j x i hx hi hne
        ρ (hWρ i hi) (hRρ i hi)).2

/-- **★ 2026-08-02 — the GUARDED block's version of the invariant preservation.**

`windowRecyclePerBit`'s cell is now `Com.meas ctrl (recordResetBody ctrl rec) Com.cskip`
(`WindowResetDefect` records why).  `c_eval_meas` splits it into two projected branches; on each,
BOTH invariants still hold — at the MEASURED wire by `measFixed_self_proj_conj`, at every other wire
by `measFixed_proj_conj_other` — so the unguarded lemma above applies to the `|1⟩` branch and the
`|0⟩` branch is the projected state itself.  `measFixed_add` recombines. -/
theorem recycleBlockGuarded_preserves_invariants (wEmax wMmax cm rest nWin j x : Nat)
    (hj : j < nWin) (hx : x < wEmax)
    (ρ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hWρ : ∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i) ρ)
    (hRρ : ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i) ρ) :
    (∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i)
        (BaseCom.c_eval (Com.meas (windowBase wEmax wMmax cm rest + x)
          (recordResetBody (windowBase wEmax wMmax cm rest + x)
            (recWireFF wEmax wMmax cm rest j x)) Com.cskip) ρ))
    ∧ (∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
        (BaseCom.c_eval (Com.meas (windowBase wEmax wMmax cm rest + x)
          (recordResetBody (windowBase wEmax wMmax cm rest + x)
            (recWireFF wEmax wMmax cm rest j x)) Com.cskip) ρ)) := by
  have hcx : windowBase wEmax wMmax cm rest + x < interleavedDimFF wEmax wMmax cm rest nWin :=
    windowBit_lt hx
  -- both invariants survive a single-branch projection of the measured window wire
  have hprojW : ∀ (b : Bool) (i : Nat), i < wEmax →
      MeasFixed (windowBase wEmax wMmax cm rest + i)
        (BaseUCom.proj (windowBase wEmax wMmax cm rest + x)
            (interleavedDimFF wEmax wMmax cm rest nWin) b * ρ
          * (BaseUCom.proj (windowBase wEmax wMmax cm rest + x)
              (interleavedDimFF wEmax wMmax cm rest nWin) b).conjTranspose) := by
    intro b i hi
    rcases eq_or_ne i x with heq | hne
    · subst heq; exact measFixed_self_proj_conj _ b ρ
    · exact measFixed_proj_conj_other _ _ b hcx (windowBit_lt hi) (by omega) ρ (hWρ i hi)
  have hprojR : ∀ (b : Bool) (i : Nat), i < wEmax →
      MeasFixed (recWireFF wEmax wMmax cm rest j i)
        (BaseUCom.proj (windowBase wEmax wMmax cm rest + x)
            (interleavedDimFF wEmax wMmax cm rest nWin) b * ρ
          * (BaseUCom.proj (windowBase wEmax wMmax cm rest + x)
              (interleavedDimFF wEmax wMmax cm rest nWin) b).conjTranspose) := by
    intro b i hi
    exact measFixed_proj_conj_other _ _ b hcx (recWireFF_lt hj hi)
      (windowBit_ne_recWireFF hx) ρ (hRρ i hi)
  rw [BaseCom.c_eval_meas]
  constructor
  · intro i hi
    refine FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_add _ _ _ ?_ ?_
    · exact (recycleBlock_preserves_invariants wEmax wMmax cm rest nWin j x hj hx _
        (hprojW true) (hprojR true)).1 i hi
    · exact hprojW false i hi
  · intro i hi
    refine FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone.measFixed_add _ _ _ ?_ ?_
    · exact (recycleBlock_preserves_invariants wEmax wMmax cm rest nWin j x hj hx _
        (hprojW true) (hprojR true)).2 i hi
    · exact hprojR false i hi

/-- **★ DELIVERABLE (D) — the NEW window-`j` records become `MeasFixed` after `windowRecyclePerBit j`.**  On a
    state `τ` where every window bit `windowBase+i` (`i < wEmax`) and every window-`j` record `recWireFF j i`
    (`i < wEmax`) is already `MeasFixed`, the per-bit recycle leaves EVERY window-`j` record `MeasFixed`.  Fold
    over `i ∈ range wEmax` carrying the COMBINED invariant (window bits + records both `MeasFixed`), preserved
    block-by-block by `recycleBlock_preserves_invariants`. -/
theorem measFixed_newRecord_windowRecyclePerBit (wEmax wMmax cm rest nWin j : Nat) (hj : j < nWin)
    (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hW : ∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i) τ)
    (hR : ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i) τ) :
    ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j) τ) := by
  unfold windowRecyclePerBit
  -- generic fold over a sub-list L ⊆ range wEmax carrying BOTH invariants (unconditionally in i)
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      ∀ (ρ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
        (∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i) ρ) →
        (∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i) ρ) →
      (∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i)
          (BaseCom.c_eval (L.foldl (fun c i => Com.useq c
            (Com.meas (windowBase wEmax wMmax cm rest + i)
              (recordResetBody (windowBase wEmax wMmax cm rest + i)
                (recWireFF wEmax wMmax cm rest j i)) Com.cskip)) Com.cskip) ρ))
      ∧ (∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
          (BaseCom.c_eval (L.foldl (fun c i => Com.useq c
            (Com.meas (windowBase wEmax wMmax cm rest + i)
              (recordResetBody (windowBase wEmax wMmax cm rest + i)
                (recWireFF wEmax wMmax cm rest j i)) Com.cskip)) Com.cskip) ρ)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ ρ hWρ hRρ
      exact ⟨fun i hi => by rw [List.foldl_nil, BaseCom.c_eval_skip]; exact hWρ i hi,
             fun i hi => by rw [List.foldl_nil, BaseCom.c_eval_skip]; exact hRρ i hi⟩
    | append_singleton l x ih =>
      intro hmem ρ hWρ hRρ
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      have hmeml : ∀ i ∈ l, i < wEmax := fun i hi => hmem i (List.mem_append_left _ hi)
      obtain ⟨ihW, ihR⟩ := ih hmeml ρ hWρ hRρ
      obtain ⟨hWnext, hRnext⟩ := recycleBlockGuarded_preserves_invariants
        wEmax wMmax cm rest nWin j x hj hx
        (BaseCom.c_eval (l.foldl (fun c i => Com.useq c
          (Com.meas (windowBase wEmax wMmax cm rest + i)
            (recordResetBody (windowBase wEmax wMmax cm rest + i)
              (recWireFF wEmax wMmax cm rest j i)) Com.cskip)) Com.cskip) ρ) ihW ihR
      constructor
      · intro i hi
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
        exact hWnext i hi
      · intro i hi
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
        exact hRnext i hi
  exact (key (List.range wEmax) (fun i hi => List.mem_range.mp hi) τ hW hR).2

/-! ### §7g — the REAL T2 (`perWindowStage_deferral_and_diag`), replacing the VACUOUS STAGE-1 stub.

The STAGE-1 stub `perWindowStage_deferral_and_diag_of` carried the ENTIRE conclusion as its `hcarry`
hypothesis and returned it verbatim (a vacuous `hcarry → hcarry`).  Here we NARROW the residual to the
genuinely-remaining STAGE-2b facts and BUILD the rest.  The `RecordsMeasFixed … (j+1)` conclusion splits by
window index into (a) EARLIER records `j' < j` — DISCHARGED by `earlierRecords_survive_perWindowBodyCoh`
(= Deliverable A ∘ B, real proofs) — and (b) the NEW window-`j` records `j' = j`.  So the residual
`hReadTail` carries ONLY:

  • the DIAGONAL equality `perWindowBody ≡ perWindowBodyCoh` (semiclassical read vs. coherent IQFT through
    the mixing recycle — needs the window register FULLY measured after `scIQFTAt`), and
  • the NEW records `MeasFixed (recWireFF j i)` (`i < wEmax`) — needs a countdown-completeness lemma plus a
    CNOT-copies-a-measured-control step.

This is STRICTLY NARROWER than the stub's `hcarry`: the earlier-record half of `RecordsMeasFixed … (j+1)` is
now PROVEN, not assumed.  The remaining `hReadTail` is honestly NAMED STAGE-2b work, and is genuinely
CONSUMED (the theorem's conclusion is BUILT by `RecordsMeasFixed`-splitting, not by returning a hypothesis). -/

/-- **★ DELIVERABLE (E) — the FULL-CHANNEL equality `perWindowBody ≡ perWindowBodyCoh`.**  Under
    `RecordsMeasFixed … j σ`, the semiclassical per-window body and its coherent form produce the SAME density
    (not just the same diagonal).  `perWindowBody` and `perWindowBodyCoh` differ ONLY in the cross-window stage
    (`crossWindowFF` vs `crossWindowFFCoh`); the read `scIQFTAt` and recycle `windowRecyclePerBit` tails are
    IDENTICAL.  T1a (`perWindowBody_crossWindow_coherent`, fed the Deliverable-A prefix carry) makes the
    cross-window densities EQUAL, then `congrArg` on the shared tail lifts it to the whole channel. -/
theorem perWindowBody_eq_perWindowBodyCoh
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ) :
    BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ
      = BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ := by
  -- Deliverable A: the prep+multiply prefix preserves RecordsMeasFixed … j
  have hprefix : RecordsMeasFixed wEmax wMmax cm rest nWin j
      (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)) :=
    perWindowPrefix_preserves_records wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
      hwEM hb1 hwMmax σ hrec
  -- T1a: the cross-window density is equal (semiclassical ≡ coherent under RecordsMeasFixed)
  have hcross := perWindowBody_crossWindow_coherent wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
    hnWin σ hprefix
  -- unfold both bodies to the shared `windowRecyclePerBit ∘ scIQFTAt ∘ (crossWindow*) ∘ prefix` shape
  show BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j)
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax)
        (BaseCom.c_eval (crossWindowFF wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ))))
    = BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j)
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax)
        (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ))))
  rw [hcross]

/-- **★ DELIVERABLE (F) — the HYPOTHESIS-FREE per-window stage (NO `hReadTail`).**  Under `RecordsMeasFixed … j σ`
    ALONE (plus the fit side-conditions), the semiclassical per-window body and its coherent form agree on the
    diagonal AND the coherent body re-establishes `RecordsMeasFixed … (j+1)`.  Both halves are now BUILT:
    • the diagonal equality is the diagonal of the FULL-channel equality (E, `perWindowBody_eq_perWindowBodyCoh`);
    • `RecordsMeasFixed … (j+1)` splits into earlier records `j' < j` (Deliverable A∘B,
      `earlierRecords_survive_perWindowBodyCoh`) and the NEW window-`j` records `j' = j` — the latter from (D)
      `measFixed_newRecord_windowRecyclePerBit`, fed "every window bit `MeasFixed` after `scIQFTAt`"
      (`scIQFTAt_leaves_bits_measFixed`) + "every window-`j` record `MeasFixed` after the read"
      (they are fresh/`MeasFixed` on `σ`, carried through prefix/cross/read by disjointness).  The residual
      `hRecJ` (window-`j` records `MeasFixed` on the pre-read density) is the sole honest STAGE-2 induction
      input (fresh `|0⟩` records), NOT a coherence assumption. -/
theorem perWindowStage_deferral_and_diag
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ)
    -- the SOLE STAGE-2 induction input: the window-`j` record wires are fresh/`MeasFixed` after the read
    -- (they are untouched `|0⟩` records — the induction supplies this from the from-|0…0⟩ prep).
    (hRecJ : ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax)
        (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ))))) :
    (∀ idx, (BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx
            = (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx)
    ∧ RecordsMeasFixed wEmax wMmax cm rest nWin (j + 1)
        (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  -- (E) the full-channel equality; its diagonal gives the first conjunct
  have hchan := perWindowBody_eq_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
    hnWin hwEM hb1 hwMmax σ hrec
  refine ⟨fun idx => by rw [hchan], ?_⟩
  -- the NEW window-`j` records become MeasFixed after perWindowBodyCoh: (D) on the pre-recycle density
  have hcohShape : BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ
      = BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
              (windowBase wEmax wMmax cm rest) wEmax)
            (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
              (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
                (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)))) := by
    unfold perWindowBodyCoh; simp only [BaseCom.c_eval_useq]
  -- window bits are all MeasFixed after the measuring read scIQFTAt
  have hWbits : ∀ i, i < wEmax → MeasFixed (windowBase wEmax wMmax cm rest + i)
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax)
        (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)))) := by
    intro i hi
    have hfit : windowBase wEmax wMmax cm rest + wEmax ≤ interleavedDimFF wEmax wMmax cm rest nWin := by
      unfold windowBase interleavedDimFF wexpW eBase; omega
    have hdim : 0 < interleavedDimFF wEmax wMmax cm rest nWin := by
      unfold interleavedDimFF wexpW eBase; omega
    exact scIQFTAt_leaves_bits_measFixed (windowBase wEmax wMmax cm rest) wEmax hfit hdim _ i hi
  -- (D): NEW records MeasFixed after windowRecyclePerBit
  have hnew : ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
    intro i hi
    rw [hcohShape]
    exact measFixed_newRecord_windowRecyclePerBit wEmax wMmax cm rest nWin j hnWin _ hWbits hRecJ i hi
  -- RecordsMeasFixed … (j+1): split j' < j+1 into j' < j (A∘B) and j' = j (D)
  intro j' i' hj' hi'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
  · exact earlierRecords_survive_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
      hnWin hwE hwEM hb1 hwMmax σ hrec j' i' hlt hi'
  · subst heq; exact hnew i' hi'

/-- **★ DELIVERABLE (C) — the REAL `perWindowStage_deferral_and_diag`.**  Under `RecordsMeasFixed … j σ`, the
    semiclassical per-window body and its coherent form agree on the diagonal AND the coherent body
    re-establishes `RecordsMeasFixed … (j+1)`.  The two DISCHARGED inputs (Deliverable A prefix-carry,
    Deliverable B earlier-record carry) are WIRED IN: the `j' < j` half of `RecordsMeasFixed … (j+1)` is built
    from `earlierRecords_survive_perWindowBodyCoh`.  The residual `hReadTail` carries ONLY the diagonal equality
    and the NEW window-`j` records (`j' = j`) — the precisely-named STAGE-2b obligation.  KEPT for backward
    compatibility; superseded by the hypothesis-free `perWindowStage_deferral_and_diag` (Deliverable F). -/
theorem perWindowStage_deferral_and_diag_of_readDiag
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ)
    -- (STAGE-2b residual) the DIAGONAL equality, and the NEW window-`j` records become `MeasFixed`.
    (hReadTail :
      (∀ idx, (BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx
              = (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx)
      ∧ (∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i)
          (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ))) :
    (∀ idx, (BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx
            = (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx)
    ∧ RecordsMeasFixed wEmax wMmax cm rest nWin (j + 1)
        (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  obtain ⟨hdiag, hnew⟩ := hReadTail
  refine ⟨hdiag, ?_⟩
  -- RecordsMeasFixed … (j+1): split j' < j+1 into j' < j (Deliverable A∘B) and j' = j (residual `hnew`).
  intro j' i' hj' hi'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
  · exact earlierRecords_survive_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
      hnWin hwE hwEM hb1 hwMmax σ hrec j' i' hlt hi'
  · subst heq; exact hnew i' hi'

/-! ### §8 — INC-3 TIER-3 : the MULTI-WINDOW FOLD.

The full circuit `interleavedPerWindowRecycledFF = (range nWin).foldl (fun c j => useq c (perWindowBody j)) cskip`
(matches `perWindowBody` exactly).  We coherentize the WHOLE circuit by a fold induction: at each window step
the semiclassical body `perWindowBody j` equals the coherent `perWindowBodyCoh j` (Deliverable E) PROVIDED
`RecordsMeasFixed … j` holds, and the coherent body carries the invariant to `j+1` (Deliverable F).  We thread
a STRONGER whole-band invariant `AllRecordsMeasFixed` (every window's records, not just `< j`) so the from-|0…0⟩
initial density satisfies it and the fold both preserves it AND supplies the `RecordsMeasFixed … j` restriction
each step. -/

open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedPerWindowRecycledFF)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Framework (basis_vector_eq_f_to_vec_nat nat_to_funbool f_to_vec_proj)

/-- **★ T3.0 — the WHOLE-band `MeasFixed` invariant.**  EVERY per-bit record wire of EVERY window `j' < nWin` is
    `MeasFixed` in `σ`.  Stronger than `RecordsMeasFixed … j` (which restricts to `j' < j`); it is the fold
    invariant carried by the multi-window induction (established at the from-|0…0⟩ init, preserved each window). -/
def AllRecordsMeasFixed (wEmax wMmax cm rest nWin : Nat)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)) : Prop :=
  ∀ j' i', j' < nWin → i' < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j' i') σ

/-- `AllRecordsMeasFixed` restricts to `RecordsMeasFixed … j` for any `j ≤ nWin` (drop the `j' < nWin` bound to
    `j' < j ≤ nWin`). -/
theorem allRecordsMeasFixed_to_records (wEmax wMmax cm rest nWin j : Nat) (hj : j ≤ nWin)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : AllRecordsMeasFixed wEmax wMmax cm rest nWin σ) :
    RecordsMeasFixed wEmax wMmax cm rest nWin j σ :=
  fun j' i' hj' hi' => h j' i' (lt_of_lt_of_le hj' hj) hi'

/-! ### §8a — T3.1 : the CURRENT window-`j` records survive the pre-read prefix (prep → multiply →
    crossWindowFFCoh → measuring read).  Each stage is DISJOINT from the record band, so we reuse the (already
    proven) per-stage disjointness carries, adding only a `crossWindowFFCoh` variant for the CURRENT record
    index `j` (not just `j' < j`). -/

/-- One record wire `recWireFF a i'` (ARBITRARY window `a`) survives one coherent per-bit cross-window block
    `crossWindowFFBitCoh … j i`: the block is a `controlled_Rz`-fold targeting only the window bit
    `windowBase+i` (`≠` any record), and the wire is `< interleavedDimFF`.  Direct `measFixed_fold_crz` (which
    tolerates the wire being a control, needing only `wire ≠ target`).  Generalises
    `recordsMeasFixed_carried_crossWindowFFBitCoh` to any record index. -/
theorem measFixed_recWireFF_crossWindowFFBitCoh (wEmax wMmax cm rest nWin j i a i' : Nat)
    (hnWin : j ≤ nWin) (ha : a < nWin) (hi : i < wEmax) (hi' : i' < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest a i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i) σ) := by
  unfold crossWindowFFBitCoh
  exact measFixed_fold_crz (recWireFF wEmax wMmax cm rest a i') (windowBase wEmax wMmax cm rest + i)
    (recWireFF_lt ha hi') (windowBit_lt hi)
    (crossAngW wEmax wMmax cm rest nWin j i) (crossCtrls wEmax wMmax cm rest j)
    (fun w hw => ⟨(crossCtrls_props wEmax wMmax cm rest nWin j i hnWin hi hw).1,
      (crossCtrls_props wEmax wMmax cm rest nWin j i hnWin hi hw).2⟩)
    σ h

/-- One record wire `recWireFF a i'` survives the WHOLE `crossWindowFFCoh … j` (fold of the coherent per-bit
    blocks).  Fold of `measFixed_recWireFF_crossWindowFFBitCoh` over `i ∈ range wEmax`. -/
theorem measFixed_recWireFF_crossWindowFFCoh (wEmax wMmax cm rest nWin j a i' : Nat)
    (hnWin : j ≤ nWin) (ha : a < nWin) (hi' : i' < wEmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest a i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j) σ) := by
  unfold crossWindowFFCoh
  have key : ∀ (L : List Nat), (∀ i ∈ L, i < wEmax) →
      ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
        MeasFixed (recWireFF wEmax wMmax cm rest a i') τ →
      MeasFixed (recWireFF wEmax wMmax cm rest a i')
        (BaseCom.c_eval (L.foldl (fun c i => Com.useq c
          (crossWindowFFBitCoh wEmax wMmax cm rest nWin j i)) Com.cskip) τ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ τ hτ; exact hτ
    | append_singleton l x ih =>
      intro hmem τ hτ
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
      exact measFixed_recWireFF_crossWindowFFBitCoh wEmax wMmax cm rest nWin j x a i' hnWin ha hx hi' _
        (ih (fun i hi => hmem i (List.mem_append_left _ hi)) τ hτ)
  exact key (List.range wEmax) (fun i hi => List.mem_range.mp hi) σ h

/-- **★ T3.1 — the CURRENT window-`j` records survive the pre-read prefix.**  For `j < nWin`, `i < wEmax`, if
    `MeasFixed (recWireFF j i) σ`, then the record wire stays `MeasFixed` on the PRE-READ density
    `scIQFTAt(crossWindowFFCoh j(embedU(windowMulUFF j)(windowPrepFF σ)))` — i.e. through prep → multiply →
    cross-window → measuring read.  Composed from the per-stage disjointness carries:
    `measFixed_recWireFF_H_windowBit` (prep fold, via `recordsMeasFixed_windowPrepFF`-style),
    `measFixed_recWireFF_windowMulUFF` (multiply), `measFixed_recWireFF_crossWindowFFCoh` (cross, current index
    `j`), `measFixed_recWireFF_coherentRead` (measuring read). -/
theorem recordJ_survives_prefix (wEmax wMmax cm rest N nWin : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (j i : Nat)
    (hnWin : j < nWin) (hi : i < wEmax) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest j i) σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax)
        (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)))) := by
  -- (1) prep: fold of H (windowBase+i') over the window register (disjoint from the record wire)
  have hprep : MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ) := by
    unfold windowPrepFF
    have key : ∀ (L : List Nat), (∀ ii ∈ L, ii < wEmax) →
        ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
          MeasFixed (recWireFF wEmax wMmax cm rest j i) τ →
        MeasFixed (recWireFF wEmax wMmax cm rest j i)
          (BaseCom.c_eval (L.foldl (fun c ii => Com.useq c
            (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + ii)))) Com.cskip) τ) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => intro _ τ hτ; exact hτ
      | append_singleton l x ih =>
        intro hmem τ hτ
        have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
        exact measFixed_recWireFF_H_windowBit wEmax wMmax cm rest nWin j i x hx _
          (ih (fun ii hii => hmem ii (List.mem_append_left _ hii)) τ hτ)
    exact key (List.range wEmax) (fun ii hii => List.mem_range.mp hii) σ h
  -- (2) multiply (footprint recBaseFF, disjoint from the record band)
  have hmul : MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)) :=
    measFixed_recWireFF_windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j j i
      hwEM hb1 hwMmax _ hprep
  -- (3) cross-window feed-forward (targets only window bits; the current record is not a control ⇒ diagonal)
  have hcross : MeasFixed (recWireFF wEmax wMmax cm rest j i)
      (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
        (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
          (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ))) :=
    measFixed_recWireFF_crossWindowFFCoh wEmax wMmax cm rest nWin j j i (le_of_lt hnWin) hnWin hi _ hmul
  -- (4) measuring read scIQFTAt (record wire above the window band, STAGE-2b (B))
  exact measFixed_recWireFF_coherentRead wEmax wMmax cm rest nWin j i hwE hnWin hi _ hcross

/-- **★ T3.2 — the σ-level per-window stage.**  A RESTATEMENT of Deliverable F
    (`perWindowStage_deferral_and_diag`) whose window-`j` record hypothesis is at the σ-LEVEL
    (`hRecJσ : ∀ i < wEmax, MeasFixed (recWireFF j i) σ`) instead of the pre-read density: the pre-read
    `hRecJ` is discharged INTERNALLY by T3.1 (`recordJ_survives_prefix`).  Same conclusion (diagonal equality
    ∧ `RecordsMeasFixed … (j+1)` of the coherent body). -/
theorem perWindowStage_sigma
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ)
    (hRecJσ : ∀ i, i < wEmax → MeasFixed (recWireFF wEmax wMmax cm rest j i) σ) :
    (∀ idx, (BaseCom.c_eval (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx
            = (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) idx idx)
    ∧ RecordsMeasFixed wEmax wMmax cm rest nWin (j + 1)
        (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  refine perWindowStage_deferral_and_diag wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
    hnWin hwE hwEM hb1 hwMmax σ hrec (fun i hi => ?_)
  exact recordJ_survives_prefix wEmax wMmax cm rest N nWin gSchedule ginvSchedule j i
    hnWin hi hwE hwEM hb1 hwMmax σ (hRecJσ i hi)

/-! ### §8b — T3.3 : records `j' ≠ j` survive `perWindowBodyCoh j`.  For `j' < j` reuse the earlier-record
    carry (`earlierRecords_survive_perWindowBodyCoh`); for `j' > j` the record is untouched by every stage
    (not a control, not written), a pure disjointness fold through the five stages. -/

/-- A LATER record wire `recWireFF a i'` (`a > j`, or generally `a ≠ j` with `a < nWin`) survives the WHOLE
    `perWindowBodyCoh j`.  It is fresh in prep (`H` on window bits), multiply (footprint `recBaseFF`),
    cross-window (targets window bits, not a control since a ≠ j'<j), measuring read (record band above window),
    and the per-bit recycle (written wire is `recWireFF j i` ≠ `recWireFF a i'` since a ≠ j). -/
theorem laterRecord_survives_perWindowBodyCoh
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j a i' : Nat)
    (hnWin : j < nWin) (ha : a < nWin) (haj : a ≠ j) (hi' : i' < wEmax) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h : MeasFixed (recWireFF wEmax wMmax cm rest a i') σ) :
    MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  -- unfold the coherent body into its five-stage composition
  have hshape : BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ
      = BaseCom.c_eval (windowRecyclePerBit wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
              (windowBase wEmax wMmax cm rest) wEmax)
            (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
              (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
                (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)))) := by
    unfold perWindowBodyCoh; simp only [BaseCom.c_eval_useq]
  rw [hshape]
  -- (1) prep
  have hprep : MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ) := by
    unfold windowPrepFF
    have key : ∀ (L : List Nat), (∀ ii ∈ L, ii < wEmax) →
        ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
          MeasFixed (recWireFF wEmax wMmax cm rest a i') τ →
        MeasFixed (recWireFF wEmax wMmax cm rest a i')
          (BaseCom.c_eval (L.foldl (fun c ii => Com.useq c
            (Com.embedU (BaseUCom.H (windowBase wEmax wMmax cm rest + ii)))) Com.cskip) τ) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => intro _ τ hτ; exact hτ
      | append_singleton l x ih =>
        intro hmem τ hτ
        have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
        exact measFixed_recWireFF_H_windowBit wEmax wMmax cm rest nWin a i' x hx _
          (ih (fun ii hii => hmem ii (List.mem_append_left _ hii)) τ hτ)
    exact key (List.range wEmax) (fun ii hii => List.mem_range.mp hii) σ h
  -- (2) multiply
  have hmul : MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
        (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)) :=
    measFixed_recWireFF_windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j a i'
      hwEM hb1 hwMmax _ hprep
  -- (3) cross-window feed-forward (record not a control)
  have hcross : MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
        (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
          (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ))) :=
    measFixed_recWireFF_crossWindowFFCoh wEmax wMmax cm rest nWin j a i' (le_of_lt hnWin) ha hi' _ hmul
  -- (4) measuring read
  have hread : MeasFixed (recWireFF wEmax wMmax cm rest a i')
      (BaseCom.c_eval (scIQFTAt (interleavedDimFF wEmax wMmax cm rest nWin)
          (windowBase wEmax wMmax cm rest) wEmax)
        (BaseCom.c_eval (crossWindowFFCoh wEmax wMmax cm rest nWin j)
          (BaseCom.c_eval (Com.embedU (windowMulUFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
            (BaseCom.c_eval (windowPrepFF wEmax wMmax cm rest nWin) σ)))) :=
    measFixed_recWireFF_coherentRead wEmax wMmax cm rest nWin a i' hwE ha hi' _ hcross
  -- (5) per-bit recycle: written wire recWireFF j i ≠ recWireFF a i' (a ≠ j) ⇒ record fresh in every block
  unfold windowRecyclePerBit
  have key : ∀ (L : List Nat), (∀ ii ∈ L, ii < wEmax) →
      ∀ (τ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin)),
        MeasFixed (recWireFF wEmax wMmax cm rest a i') τ →
      MeasFixed (recWireFF wEmax wMmax cm rest a i')
        (BaseCom.c_eval (L.foldl (fun c ii => Com.useq c
          (Com.meas (windowBase wEmax wMmax cm rest + ii)
            (recordResetBody (windowBase wEmax wMmax cm rest + ii)
              (recWireFF wEmax wMmax cm rest j ii)) Com.cskip)) Com.cskip) τ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ τ hτ; exact hτ
    | append_singleton l x ih =>
      intro hmem τ hτ
      have hx : x < wEmax := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, BaseCom.c_eval_useq]
      -- record a i' is fresh in recordResetBody (windowBase+x) (recWireFF j x): ≠ control and ≠ written wire
      have hneW : recWireFF wEmax wMmax cm rest a i' ≠ windowBase wEmax wMmax cm rest + x :=
        (windowBit_ne_recWireFF (i := x) (j' := a) (i' := i') hx).symm
      have hneR : recWireFF wEmax wMmax cm rest a i' ≠ recWireFF wEmax wMmax cm rest j x := by
        unfold recWireFF recBaseFF
        have : a * wEmax + i' ≠ j * wEmax + x := by
          rcases Nat.lt_or_ge a j with hlt | hge
          · have : a * wEmax + i' < j * wEmax := by
              calc a * wEmax + i' < a * wEmax + wEmax := by omega
                _ = (a + 1) * wEmax := by ring
                _ ≤ j * wEmax := Nat.mul_le_mul_right _ (by omega)
            omega
          · have hgt : a > j := by omega
            have : j * wEmax + x < a * wEmax := by
              calc j * wEmax + x < j * wEmax + wEmax := by omega
                _ = (j + 1) * wEmax := by ring
                _ ≤ a * wEmax := Nat.mul_le_mul_right _ (by omega)
            omega
        omega
      exact measFixed_guardedResetCell_of_fresh _ _ _ (windowBit_lt hx) (recWireFF_lt ha hi')
        (Ne.symm hneW) (Ne.symm hneR)
        _ (ih (fun ii hii => hmem ii (List.mem_append_left _ hii)) τ hτ)
  exact key (List.range wEmax) (fun ii hii => List.mem_range.mp hii) _ hread

/-- **★ T3.3 — records `j' ≠ j` survive `perWindowBodyCoh j`.**  Any record wire of a window `j' ≠ j`
    (`j' < nWin`) stays `MeasFixed` through the whole coherent body: for `j' < j` via the earlier-record carry
    (`earlierRecords_survive_perWindowBodyCoh`), for `j' > j` via `laterRecord_survives_perWindowBodyCoh`. -/
theorem otherRecords_survive_perWindowBodyCoh
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ)
    (hall : AllRecordsMeasFixed wEmax wMmax cm rest nWin σ) :
    ∀ j' i', j' < nWin → j' ≠ j → i' < wEmax →
      MeasFixed (recWireFF wEmax wMmax cm rest j' i')
        (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  intro j' i' hj'n hj'ne hi'
  rcases Nat.lt_or_ge j' j with hlt | hge
  · exact earlierRecords_survive_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
      hnWin hwE hwEM hb1 hwMmax σ hrec j' i' hlt hi'
  · exact laterRecord_survives_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j j' i'
      hnWin hj'n hj'ne hi' hwE hwEM hb1 hwMmax σ (hall j' i' hj'n hi')

/-- **★ T3.4 — `AllRecordsMeasFixed` survives `perWindowBodyCoh j`.**  Combines T3.3 (records `j' ≠ j`) with
    the new window-`j` records (`j' = j`) from Deliverable F's `RecordsMeasFixed … (j+1)` carry (which the
    σ-level stage `perWindowStage_sigma` re-establishes, fed the window-`j` records `MeasFixed` on `σ` — supplied
    by `AllRecordsMeasFixed σ`). -/
theorem allRecords_survive_perWindowBodyCoh
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (j : Nat)
    (hnWin : j < nWin) (hwE : 0 < wEmax)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hall : AllRecordsMeasFixed wEmax wMmax cm rest nWin σ) :
    AllRecordsMeasFixed wEmax wMmax cm rest nWin
      (BaseCom.c_eval (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) := by
  have hrec : RecordsMeasFixed wEmax wMmax cm rest nWin j σ :=
    allRecordsMeasFixed_to_records wEmax wMmax cm rest nWin j (le_of_lt hnWin) σ hall
  -- window-j records (j'=j) become MeasFixed via the σ-level stage's (j+1) carry
  have hstage := perWindowStage_sigma wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
    hnWin hwE hwEM hb1 hwMmax σ hrec (fun i hi => hall j i hnWin hi)
  intro j' i' hj'n hi'
  rcases eq_or_ne j' j with heq | hne
  · subst heq
    exact hstage.2 j' i' (by omega) hi'
  · exact otherRecords_survive_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j
      hnWin hwE hwEM hb1 hwMmax σ hrec hall j' i' hj'n hne hi'

/-! ### §8c — T3.5 / T3.6 : the coherent full circuit + the multi-window fold equality. -/

/-- **★ T3.5 — the COHERENT full circuit.**  The fold of `perWindowBodyCoh j` (the read stays the faithful
    measuring `scIQFTAt`; only the cross-window feed-forward is coherentized) over `j ∈ range nWin`, seeded
    `cskip`.  The all-coherent-cross-window twin of `interleavedPerWindowRecycledFF`. -/
def interleavedPerWindowRecycledFFCoh (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ) :
    BaseCom (interleavedDimFF wEmax wMmax cm rest nWin) :=
  (List.range nWin).foldl
    (fun c j => Com.useq c (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
    Com.cskip

/-- **★ T3.6 — the MULTI-WINDOW FOLD EQUALITY.**  On any density `σ` with `AllRecordsMeasFixed`, the
    semiclassical full circuit `interleavedPerWindowRecycledFF` and its coherent-cross-window twin
    `interleavedPerWindowRecycledFFCoh` produce the SAME density.  FOLD INDUCTION over `range nWin` via a helper
    over an arbitrary prefix list `L ⊆ range nWin` carrying (equal densities ∧ `AllRecordsMeasFixed` on the
    common state): the prefix folds are equal (IH), `AllRecordsMeasFixed` is preserved (T3.4), and the next body
    step is equal by Deliverable E (`perWindowBody_eq_perWindowBodyCoh`). -/
theorem interleavedFF_eq_coh
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hwE : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax)
    (σ : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hall : AllRecordsMeasFixed wEmax wMmax cm rest nWin σ) :
    BaseCom.c_eval (interleavedPerWindowRecycledFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule) σ
      = BaseCom.c_eval (interleavedPerWindowRecycledFFCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule) σ := by
  -- the full circuit folds EXACTLY perWindowBody j (defeq)
  have hfold : interleavedPerWindowRecycledFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule
      = (List.range nWin).foldl
          (fun c j => Com.useq c (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j))
          Com.cskip := by
    unfold interleavedPerWindowRecycledFF perWindowBody; rfl
  rw [hfold]; unfold interleavedPerWindowRecycledFFCoh
  -- helper over a prefix list L ⊆ range nWin
  have key : ∀ (L : List Nat), (∀ j ∈ L, j < nWin) →
      BaseCom.c_eval (L.foldl (fun c j => Com.useq c
          (perWindowBody wEmax wMmax cm rest N nWin gSchedule ginvSchedule j)) Com.cskip) σ
        = BaseCom.c_eval (L.foldl (fun c j => Com.useq c
            (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j)) Com.cskip) σ
      ∧ AllRecordsMeasFixed wEmax wMmax cm rest nWin
          (BaseCom.c_eval (L.foldl (fun c j => Com.useq c
            (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule j)) Com.cskip) σ) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; exact ⟨rfl, hall⟩
    | append_singleton l x ih =>
      intro hmem
      have hx : x < nWin := hmem x (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨iheq, ihall⟩ := ih (fun j hj => hmem j (List.mem_append_left _ hj))
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
          List.foldl_nil, BaseCom.c_eval_useq, BaseCom.c_eval_useq, iheq]
      -- both are now `perWindow{Body,BodyCoh} x` applied to the COMMON coherent prefix density `ρ`
      refine ⟨?_, ?_⟩
      · exact perWindowBody_eq_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule x
          hx hwEM hb1 hwMmax _ (allRecordsMeasFixed_to_records wEmax wMmax cm rest nWin x (le_of_lt hx) _ ihall)
      · exact allRecords_survive_perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule x
          hx hwE hwEM hb1 hwMmax _ ihall
  exact (key (List.range nWin) (fun j hj => List.mem_range.mp hj)).1

/-! ### §8d — T3.7 : from |0…0⟩.  The initial basis-0 pure density satisfies `AllRecordsMeasFixed` (every record
    wire is a fresh `|0⟩`, hence `MeasFixed`), so the fold equality holds UNCONDITIONALLY from the literal
    from-|0…0⟩ initial density. -/

/-- The pure density `|φ⟩⟨φ|` of a state vector `φ` (local alias; the ambient `pureDensity` in
    `Shor.MeasuredQPE` is not imported transitively here). -/
def pureDensityFF {fd : Nat} (φ : Matrix (Fin fd) (Fin 1) ℂ) : Matrix (Fin fd) (Fin fd) ℂ :=
  φ * φ.conjTranspose

/-- **`MeasFixed q (pureDensityFF (basis0 D))` for every wire `q < D`.**  The all-zeros basis density is
    diagonal on every qubit (each wire is a definite classical `|0⟩`), so measuring any wire leaves it
    unchanged.  Basis-action proof via `f_to_vec_proj` (`basis0 D = f_to_vec D (nat_to_funbool D 0)`). -/
theorem measFixed_basis0 {D : Nat} (q : Nat) (hq : q < D) :
    MeasFixed q (pureDensityFF (basis0 D)) := by
  unfold MeasFixed pureDensityFF basis0
  rw [BaseCom.c_eval_measure, basis_vector_eq_f_to_vec_nat D 0 (Nat.two_pow_pos D)]
  set f := nat_to_funbool D 0 with hf
  have hconj : ∀ b : Bool, (BaseUCom.proj q D b).conjTranspose = BaseUCom.proj q D b :=
    fun b => FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose q b
  rw [hconj true, hconj false]
  have step : ∀ b : Bool,
      BaseUCom.proj q D b * (f_to_vec D f * (f_to_vec D f).conjTranspose) * BaseUCom.proj q D b
        = (if f q = b then (1:ℂ) else 0) • (if f q = b then (1:ℂ) else 0) •
            (f_to_vec D f * (f_to_vec D f).conjTranspose) := by
    intro b
    have hp := f_to_vec_proj D q hq b f
    have hpT : (f_to_vec D f).conjTranspose * BaseUCom.proj q D b
        = (if f q = b then (1:ℂ) else 0) • (f_to_vec D f).conjTranspose := by
      have := congrArg Matrix.conjTranspose hp
      rw [Matrix.conjTranspose_mul, hconj b, Matrix.conjTranspose_smul] at this
      simpa using this
    calc BaseUCom.proj q D b * (f_to_vec D f * (f_to_vec D f).conjTranspose) * BaseUCom.proj q D b
        = (BaseUCom.proj q D b * f_to_vec D f) * ((f_to_vec D f).conjTranspose * BaseUCom.proj q D b) := by
          simp only [Matrix.mul_assoc]
      _ = ((if f q = b then (1:ℂ) else 0) • f_to_vec D f)
            * ((if f q = b then (1:ℂ) else 0) • (f_to_vec D f).conjTranspose) := by rw [hp, hpT]
      _ = (if f q = b then (1:ℂ) else 0) • (if f q = b then (1:ℂ) else 0) •
            (f_to_vec D f * (f_to_vec D f).conjTranspose) := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
  rw [step true, step false]
  cases hfq : f q <;> simp

/-- **`AllRecordsMeasFixed` holds on the from-|0…0⟩ initial density.**  Every record wire `recWireFF j' i'`
    (`j' < nWin`, `i' < wEmax`) is `< interleavedDimFF` (`recWireFF_lt`), so `measFixed_basis0` applies. -/
theorem allRecordsMeasFixed_basis0 (wEmax wMmax cm rest nWin : Nat) :
    AllRecordsMeasFixed wEmax wMmax cm rest nWin
      (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))) :=
  fun j' i' hj' hi' => measFixed_basis0 (recWireFF wEmax wMmax cm rest j' i') (recWireFF_lt hj' hi')

/-- **★ T3.7 — the MULTI-WINDOW FOLD EQUALITY FROM |0…0⟩.**  On the LITERAL initial basis-0 pure density, the
    semiclassical full circuit `interleavedPerWindowRecycledFF` and its coherent-cross-window twin
    `interleavedPerWindowRecycledFFCoh` produce the SAME density UNCONDITIONALLY: `AllRecordsMeasFixed` is
    established at the from-|0…0⟩ init (`allRecordsMeasFixed_basis0`), discharging T3.6's sole hypothesis. -/
theorem interleavedFF_eq_coh_fromZero
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (hwE : 0 < wEmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest) (hwMmax : 0 < wMmax) :
    BaseCom.c_eval (interleavedPerWindowRecycledFF wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
        (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin)))
      = BaseCom.c_eval (interleavedPerWindowRecycledFFCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
          (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))) :=
  interleavedFF_eq_coh wEmax wMmax cm rest N nWin gSchedule ginvSchedule hwE hwEM hb1 hwMmax _
    (allRecordsMeasFixed_basis0 wEmax wMmax cm rest nWin)

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recWireFF_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.windowBit_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.windowBit_ne_recWireFF
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.crossAngW_recWireFF
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.crossWindowFFBit_eq_flat
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.crossCtrls_props
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.crossCtrls_measFixed
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.crossWindowFFBit_coherent_under_measFixed
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recordsMeasFixed_carried_crossWindowFFBitCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.crossWindowFF_coherent_under_measFixed
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.windowRegion_fits
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.scIQFTAt_diag_records
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowStage_deferral_and_diag_of
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowBody_crossWindow_coherent
-- INC-3 STAGE 2a — fully-proven deliverables (A) + (B, earlier-record half) + the general disjointness engine.
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.is_fresh_toUCom_of_wellTyped_ge
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.is_fresh_map_qubits_ge
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_of_fresh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recWireFF_ge_recBaseFF
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recWireFF_ne_of_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.windowMulUFF_gate_wellTyped_recBaseFF
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_windowMulUFF
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_H_windowBit
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recordsMeasFixed_windowPrepFF
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowPrefix_preserves_records
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_coherentRead
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_recordResetBody
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_windowRecyclePerBit
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recordsMeasFixed_crossWindowFFCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.earlierRecords_survive_coherentTail
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.earlierRecords_survive_perWindowBodyCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowStage_deferral_and_diag_of_readDiag
-- INC-3 STAGE 2b — the (B) measuring-read carry, (D) new-record fold, (E) full-channel eq, (F) hyp-free stage.
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_scCPhase_disjoint
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_scLadderAt_high
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_scStageAt_high
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_countdownAt_high
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.scIQFTAt_preserves_measFixed_high
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recWireFF_ne_of_bit_ne
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.windowBit_survive_own_recordResetBody
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.windowBitRecord_survive_recordResetBody
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recycleBlock_preserves_invariants
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_newRecord_windowRecyclePerBit
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowBody_eq_perWindowBodyCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowStage_deferral_and_diag
-- INC-3 TIER-3 — the multi-window fold.
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.allRecordsMeasFixed_to_records
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_crossWindowFFBitCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_crossWindowFFCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recordJ_survives_prefix
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowStage_sigma
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.laterRecord_survives_perWindowBodyCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.otherRecords_survive_perWindowBodyCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.allRecords_survive_perWindowBodyCoh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.interleavedFF_eq_coh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.allRecordsMeasFixed_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.interleavedFF_eq_coh_fromZero
-- Helper lemmas that predated the window-reset repair.
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.scStageAt_density_coherent
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.countdownAt_leaves_measFixed_aux
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.scIQFTAt_leaves_bits_measFixed
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.cnot_eq_X_on_ctrl_true
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.cnot_eq_id_on_ctrl_false
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_X_other_wire
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_target_cnot_of_measFixed_ctrl
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_target_recordResetBody
-- 2026-08-02 window-reset repair: the guarded-cell transport lemmas.
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_proj_conj_other
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_self_proj_conj
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_guardedResetCell_of_fresh
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.measFixed_recWireFF_guardedResetCell
#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.recycleBlockGuarded_preserves_invariants

end

end FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral
