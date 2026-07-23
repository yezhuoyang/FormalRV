/-
  FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  ════════════════════════════════════════════════════════════════════════════
  STEP 3-5 of the O3 arc (named open in `SemiClassicalQFTIQFTIdentify.lean` §11): the TWO-REGISTER
  semi-classical inverse-QFT Born-marginal equivalence.  Goal — a semi-classical circuit
  `scTwoReg a b t : BaseCom ((a+b)+t)` whose joint Born marginal on the `(a+b)` control qubits equals
  that of the coherent `liftedTwoRegQFT a b t` (`QFT.TwoRegisterQFT.CircuitMeasurement`), removing the
  coherent multi-control QFT overhead from the closed EH measured-density weld.

  THE KEY SUBTLETY (why it is NOT a 2× compose of the single-register result): `scIQFT` measures its
  register, DECOHERING off-diagonals; the single-register result equates only DIAGONALS.  Register B's
  QFT then MIXES off-diagonals, so one cannot apply the register-A diagonal-equality then the register-B
  one.  Instead we DEFER: register A's measurements commute PAST register B's ENTIRE circuit (disjoint
  wires `0..a-1` vs `a..a+b-1`), reducing the joint circuit to
  `(coherent IQFT_a ; coherent IQFT_b ; measure all a+b)` = `liftedTwoRegQFT` then measure.

  ── ROUND 1 (this file) ──  Grounding + the OFFSET-LAYOUT FOUNDATIONS.  We build the offset-parametrized
  semi-classical stages `scLadderAt / scStageAt / semiClassicalCountdownAt / scIQFTAt base w` for a
  sub-register `[base, base+w)` embedded in a wider `dim`-qubit register, mirroring the single-register
  defs with a `+base` offset, and the OFFSET gate-level disjoint-wire commutations (the load-bearing
  cross-register facts).  These are the primitives steps (2)-(5) fold.

  Everything here reuses the single-register engine's PROVEN pieces (`SemiClassicalQFT`,
  `SemiClassicalQFTIQFTIdentify`) and the framework disjoint-wire commutation `pad_u_disjoint_comm`.
  No `sorry`, no `native_decide`; kernel-clean, `#verify_clean` each lemma.
-/
import FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.QPE.ControlledGates
import FormalRV.QPE.PhaseKickback.ShiftedCascade
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT

open FormalRV.Framework
open FormalRV.SQIRPort (controlled_Rz)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  (MeasFixed scCPhase_fold_coherent c_eval_fold_crz_eq measFixed_conj measFixed_of_measure
   measFixed_measure_other proj_comm_crz_leftfold proj_comm_H_disjoint
   measure_embedU_comm)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal (measure_diag_preserved)

/-! ### §1 — OFFSET gate-level disjoint-wire commutation (the cross-register primitives).

The single-register `proj_comm_*` lemmas of `SemiClassicalQFTIQFTIdentify` commute a computational
projector `proj t` past a LATER ladder on the SAME register (`t ≠ target`, via diagonality of
`controlled_Rz` and disjoint-wire commute of `H target`).  For the two-register lift we additionally need
the CROSS-register facts: a projector on ANY wire `t` in register A commutes past ANY gate on ANY wire in
register B, because the two wires are disjoint.  These are pure `pad_u_disjoint_comm` facts, offset-free
in flavour but stated for arbitrary distinct wires so both the same-register and cross-register uses land.
-/

/-- **`proj t` commutes with `H t'` on a different wire** (already proven single-register as
    `proj_comm_H_disjoint`; re-exported here under the general two-register reading `t`, `t'` arbitrary
    distinct wires — the cross-register `H` commute).  Pure disjoint-wire `pad_u` commutation. -/
theorem proj_comm_H_wire {dim : Nat} (t t' : Nat) (ht : t < dim) (ht' : t' < dim) (htt' : t ≠ t')
    (b : Bool) :
    BaseUCom.proj t dim b * uc_eval (BaseUCom.H t' : BaseUCom dim)
      = uc_eval (BaseUCom.H t' : BaseUCom dim) * BaseUCom.proj t dim b :=
  FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
    t t' ht ht' htt' b

/-- **`proj t` commutes with `controlled_Rz j t'` whenever `t ≠ t'`** — the diagonal-gate commute.
    Re-exported from the single-register `proj_comm_controlled_Rz` (which only needs `j ≠ t'`; the
    projector wire `t` may be the control `j`, the target `t'` — anything but the target-collision).
    Both matrices are diagonal, so commutation is unconditional in `t`; the `j ≠ t'` side-condition is
    the well-typedness of `controlled_Rz` itself. -/
theorem proj_comm_crz_wire {dim : Nat} (t j t' : Nat) (ht : t < dim) (hj : j < dim) (ht' : t' < dim)
    (hjt' : j ≠ t') (b : Bool) (θ : ℝ) :
    BaseUCom.proj t dim b * uc_eval (controlled_Rz j t' θ : BaseUCom dim)
      = uc_eval (controlled_Rz j t' θ : BaseUCom dim) * BaseUCom.proj t dim b :=
  FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_controlled_Rz
    t j t' ht hj ht' hjt' b θ

/-! ### §2 — OFFSET semi-classical stages for a sub-register `[base, base+w)`.

These mirror `SemiClassicalQFTIQFTIdentify.scLadder / scStage / semiClassicalCountdown / scIQFT`, but the
ladder for local target `k` (a sub-register index `< w`) acts on the ABSOLUTE wire `base + k`, with
controls the absolute wires `base + j` for local `j = k+1 … w-1`, and the QFT angles use the LOCAL gap
`j - k`.  `dim` is the ambient width; the sub-register occupies wires `[base, base+w)`.  We keep the
recursion on the LOCAL index so the single-register proofs transfer with a `+base` reindex. -/

/-- The QFT angle for the offset ladder targeting absolute wire `base+k`, driven by an ABSOLUTE control
    wire `jc = base+j`: `-(π / 2^(jc - (base+k)))` — the local gap `jc-(base+k) = j-k`.  Folding over the
    absolute control list `range' (base+k+1) (w-(k+1))` (element `jc`) makes the control the raw fold
    element, aligning with the GENERAL `scCPhase_fold_coherent` / `c_eval_fold_crz_eq` (whose fold uses
    the element directly as control). -/
noncomputable def ladderAngleAt (base k : Nat) (jc : Nat) : ℝ :=
  -(Real.pi / (2 ^ (jc - (base + k)) : ℝ))

/-- One offset semi-classical ladder for local target `k` in the sub-register at `base` (width `w`):
    classically-controlled phases into absolute wire `base+k` from the higher ABSOLUTE wires
    `base+(k+1) … base+(w-1)`, then `H (base+k)`.  Absolute-wire mirror of `scLadder`; the fold ranges
    over the absolute control list so the control is the raw element. -/
noncomputable def scLadderAt (dim base w k : Nat) : BaseCom dim :=
  Com.useq
    ((List.range' (base + k + 1) (w - (k + 1))).foldl
      (fun c jc => Com.useq c (scCPhase jc (base + k) (ladderAngleAt base k jc))) Com.cskip)
    (Com.embedU (BaseUCom.H (base + k)))

/-- One offset semi-classical stage: the offset ladder for local `k`, then measure absolute wire
    `base+k`.  Absolute-wire mirror of `scStage`. -/
noncomputable def scStageAt (dim base w k : Nat) : BaseCom dim :=
  Com.useq (scLadderAt dim base w k) (BaseCom.measure (base + k))

/-- The offset semi-classical phase-ladder countdown: local stages `k = w-1 … 0` on the sub-register at
    `base`.  Absolute-wire mirror of `semiClassicalCountdown`. -/
noncomputable def semiClassicalCountdownAt (dim base w : Nat) : Nat → BaseCom dim
  | 0 => Com.cskip
  | k + 1 => Com.useq (scStageAt dim base w k) (semiClassicalCountdownAt dim base w k)

/-- **The offset faithful semi-classical inverse-QFT** on the sub-register at `base` (width `w`) within a
    `dim`-qubit ambient register: coherent bit-reversal SWAP cascade on the sub-register at the front
    (shifted by `base`), then the offset semi-classical phase-ladder countdown.  Absolute-wire mirror of
    `scIQFT`, embedding the single-register `bit_reversal_swaps w` onto wires `[base, base+w)` via
    `map_qubits (·+base)`. -/
noncomputable def scIQFTAt (dim base w : Nat) : BaseCom dim :=
  Com.useq
    (Com.embedU
      (FormalRV.SQIRPort.map_qubits (fun q => base + q)
        (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom dim))
    (semiClassicalCountdownAt dim base w w)

/-! ### §3 — OFFSET single-stage deferral (the ladder acts coherently under the MeasFixed invariant).

Mirror of `SemiClassicalQFTIQFTIdentify.scLadder_coherent`, but for the offset ladder `scLadderAt`.  We
first name the offset coherent ladder — the `H (base+k)` times the identity-seeded left-multiplying fold
of `controlled_Rz (base+j) (base+k)` over local controls `j ∈ [k+1, w)` — as a bare matrix
`coherentLadderMatAt`.  The reuse is verbatim: `scCPhase_fold_coherent` (the fold's re-measurements are
no-ops under `MeasFixed`) and `c_eval_fold_crz_eq` (the `controlled_Rz` fold's density action is
`M ρ M†`) are GENERAL — they take an arbitrary target wire and control list, so the absolute wires
`base+k`, `{base+j}` land directly. -/

/-- The left-multiplying `controlled_Rz`-fold of the offset ladder for local target `k`: controls the
    ABSOLUTE wires `jc ∈ [base+k+1, base+w)` into `base+k` at the local-gap QFT angles. -/
noncomputable def crzFoldMatAt (dim base w k : Nat) : Square dim :=
  (List.range' (base + k + 1) (w - (k + 1))).foldl
    (fun (M : Square dim) jc =>
      uc_eval (controlled_Rz jc (base + k) (ladderAngleAt base k jc)) * M) 1

/-- **★★ THE OFFSET SINGLE-STAGE (LADDER) DEFERRAL.**  Under the invariant that every higher ABSOLUTE
    wire `jc ∈ (base+k, base+w)` of the sub-register is already measured (`MeasFixed jc σ`), one offset
    semi-classical ladder `scLadderAt dim base w k` acts EXACTLY as the coherent
    `H (base+k) · crzFoldMatAt`.  Reuses the GENERAL `scCPhase_fold_coherent` + `c_eval_fold_crz_eq`
    on the absolute-wire target `base+k` and the absolute control list. -/
theorem scLadderAt_coherent {dim : Nat} (base w k : Nat) (hfit : base + w ≤ dim) (hk : base + k < dim)
    (σ : DensityMat dim)
    (h : ∀ jc, base + k + 1 ≤ jc → jc < base + w → MeasFixed jc σ) :
    BaseCom.c_eval (scLadderAt dim base w k) σ
      = uc_eval (BaseUCom.H (base + k) : BaseUCom dim)
          * (crzFoldMatAt dim base w k * σ * (crzFoldMatAt dim base w k).conjTranspose)
          * (uc_eval (BaseUCom.H (base + k) : BaseUCom dim)).conjTranspose := by
  have hjs : ∀ jc ∈ List.range' (base + k + 1) (w - (k + 1)), jc < dim ∧ jc ≠ (base + k) := by
    intro jc hj; rw [List.mem_range'] at hj; obtain ⟨i, hi, hje⟩ := hj
    exact ⟨by omega, by omega⟩
  have hmf : ∀ jc ∈ List.range' (base + k + 1) (w - (k + 1)), MeasFixed jc σ := by
    intro jc hj; rw [List.mem_range'] at hj; obtain ⟨i, hi, hje⟩ := hj
    exact h jc (by omega) (by omega)
  simp only [scLadderAt, BaseCom.c_eval_useq, crzFoldMatAt]
  rw [scCPhase_fold_coherent (n := dim) (base + k) hk (ladderAngleAt base k)
        (List.range' (base + k + 1) (w - (k + 1))) hjs σ hmf,
      c_eval_fold_crz_eq (n := dim) (base + k) (ladderAngleAt base k)
        (List.range' (base + k + 1) (w - (k + 1))) σ,
      BaseCom.c_eval_embedU]

/-- **★★ THE OFFSET SINGLE-STAGE DEFERRAL (with measurement).**  Under the high-block-measured invariant,
    one offset semi-classical STAGE `scStageAt dim base w k` (offset ladder then measure `base+k`) equals
    the coherent offset ladder (as a `uc_eval (H) · fold` conjugation) then a `measure (base+k)`.  Direct
    from `scLadderAt_coherent`, packaging the ladder's coherent action inside the measure-and-forget
    channel `BaseCom.measure (base+k)`. -/
theorem scStageAt_coherent {dim : Nat} (base w k : Nat) (hfit : base + w ≤ dim) (hk : base + k < dim)
    (σ : DensityMat dim)
    (h : ∀ jc, base + k + 1 ≤ jc → jc < base + w → MeasFixed jc σ) :
    BaseCom.c_eval (scStageAt dim base w k) σ
      = BaseCom.c_eval (BaseCom.measure (base + k))
          (uc_eval (BaseUCom.H (base + k) : BaseUCom dim)
            * (crzFoldMatAt dim base w k * σ * (crzFoldMatAt dim base w k).conjTranspose)
            * (uc_eval (BaseUCom.H (base + k) : BaseUCom dim)).conjTranspose) := by
  show BaseCom.c_eval (BaseCom.measure (base + k)) (BaseCom.c_eval (scLadderAt dim base w k) σ) = _
  rw [scLadderAt_coherent base w k hfit hk σ h]

/-! ### §5 — OFFSET operator-level deferral: `proj t` past the coherent offset ladder.

The load-bearing operator commutation for the offset `h2fold` induction (next round): a computational
projector `proj t dim b` on a wire `t` DISTINCT from the offset ladder's target `base+k` commutes past
the coherent offset ladder `H (base+k) · crzFoldMatAt`.  On the `crzFoldMatAt` factor `t` appears (if at
all) only as a diagonal `controlled_Rz` control (commutes always, `proj_comm_crz_leftfold`); the ladder's
`H (base+k)` is on the different wire `base+k ≠ t` (disjoint commute, `proj_comm_H_disjoint`).  This is
the offset analog of `SemiClassicalQFTIQFTIdentify.proj_comm_ladder`, and covers BOTH the same-register
use (`t = base+t'`, `t' ≠ k`) and the CROSS-register use (`t` in register A, ladder in register B). -/

/-- **★★★ THE LOAD-BEARING OFFSET DEFERRAL LEMMA.**  `proj t dim b` commutes past the coherent offset
    ladder `uc_eval (H (base+k)) · crzFoldMatAt dim base w k`, for any wire `t ≠ base+k` in range.
    Glued from `proj_comm_H_disjoint` (`H` on the disjoint wire `base+k`) and `proj_comm_crz_leftfold`
    (the fold's controls are all `≠ base+k`, so `t` is never a target-collision).  Covers same- and
    cross-register deferral uniformly. -/
theorem proj_comm_crzFold_H_At {dim : Nat} (t base w k : Nat) (hfit : base + w ≤ dim)
    (ht : t < dim) (hk : base + k < dim) (htk : t ≠ base + k) (b : Bool) :
    BaseUCom.proj t dim b
        * (uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * crzFoldMatAt dim base w k)
      = (uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * crzFoldMatAt dim base w k)
        * BaseUCom.proj t dim b := by
  have hjs : ∀ jc ∈ List.range' (base + k + 1) (w - (k + 1)), jc < dim ∧ jc ≠ (base + k) := by
    intro jc hj; rw [List.mem_range'] at hj; obtain ⟨i, hi, hje⟩ := hj
    exact ⟨by omega, by omega⟩
  unfold crzFoldMatAt
  rw [← Matrix.mul_assoc, proj_comm_H_disjoint t (base + k) ht hk htk b, Matrix.mul_assoc,
      proj_comm_crz_leftfold t (base + k) ht hk b (ladderAngleAt base k)
        (List.range' (base + k + 1) (w - (k + 1))) hjs,
      ← Matrix.mul_assoc]

/-! ### §6 — ROUND 2: the OFFSET coherent ladder as an explicit `BaseUCom`, and the OFFSET h2fold.

`measFixed_conj` (and hence carrying the `MeasFixed` invariant through a stage) consumes a `BaseUCom U`
with `uc_eval U = H(base+k) · crzFoldMatAt` together with the two `proj`-commutation hyps in exactly the
`proj * uc_eval U = uc_eval U * proj` shape.  `proj_comm_crzFold_H_At` already provides those hyps for the
bare matrix product `uc_eval (H (base+k)) * crzFoldMatAt`.  So we package the offset coherent ladder as a
`BaseUCom` whose `uc_eval` is EXACTLY that product — matching the c_eval order `scLadderAt = (fold ; H)`, i.e.
`H` applied LAST, so as a matrix `H · crzFold` (NOT `crzFold · H`). -/

/-- The offset coherent ladder body as a `BaseUCom` fold: `controlled_Rz jc (base+k)` over the ABSOLUTE
    controls `jc ∈ [base+k+1, base+w)`, left-multiplying in the same order as `crzFoldMatAt`, seeded with
    `SKIP` (which evaluates to `1` when `dim > 0`).  Mirrors the matrix fold `crzFoldMatAt`. -/
noncomputable def crzFoldUComAt (dim base w k : Nat) : BaseUCom dim :=
  (List.range' (base + k + 1) (w - (k + 1))).foldl
    (fun (U : BaseUCom dim) jc => UCom.seq U (controlled_Rz jc (base + k) (ladderAngleAt base k jc)))
    BaseUCom.SKIP

/-- `uc_eval` of the offset coherent ladder body equals the matrix fold `crzFoldMatAt` (modulo `dim > 0`,
    needed only to evaluate the `SKIP` seed to `1`).  Fold induction: each `UCom.seq U (crz …)` becomes
    `uc_eval (crz …) * uc_eval U` (seq order), matching the left-multiplying matrix fold. -/
theorem uc_eval_crzFoldUComAt {dim : Nat} (base w k : Nat) (hdim : 0 < dim) :
    (uc_eval (crzFoldUComAt dim base w k) : Square dim) = crzFoldMatAt dim base w k := by
  unfold crzFoldUComAt crzFoldMatAt
  have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
    show pad_u dim 0 (rotation 0 0 0) = 1
    rw [rotation_I, pad_u_id hdim]
  induction (List.range' (base + k + 1) (w - (k + 1)))
    using List.reverseRecOn with
  | nil => simp only [List.foldl_nil]; exact hskip
  | append_singleton l x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    show (uc_eval (UCom.seq (l.foldl
            (fun (U : BaseUCom dim) jc => UCom.seq U (controlled_Rz jc (base + k) (ladderAngleAt base k jc)))
            BaseUCom.SKIP) (controlled_Rz x (base + k) (ladderAngleAt base k x))) : Square dim)
        = uc_eval (controlled_Rz x (base + k) (ladderAngleAt base k x))
            * (l.foldl (fun (M : Square dim) jc =>
                uc_eval (controlled_Rz jc (base + k) (ladderAngleAt base k jc)) * M) 1)
    show (uc_eval (controlled_Rz x (base + k) (ladderAngleAt base k x)) : Square dim)
          * uc_eval (l.foldl
              (fun (U : BaseUCom dim) jc => UCom.seq U (controlled_Rz jc (base + k) (ladderAngleAt base k jc)))
              BaseUCom.SKIP)
        = _
    rw [ih]

/-- **★★ THE OFFSET COHERENT LADDER as a `BaseUCom`.**  `coherentLadderAt dim base w k := (crz-fold ; H)`,
    matching the c_eval order of `scLadderAt` — the `controlled_Rz` fold FIRST, then `H (base+k)` LAST.  In
    the matrix `uc_eval`, since seq applies the second component last (leftmost factor), this is
    `uc_eval (H (base+k)) · crzFoldMatAt`. -/
noncomputable def coherentLadderAt (dim base w k : Nat) : BaseUCom dim :=
  UCom.seq (crzFoldUComAt dim base w k) (BaseUCom.H (base + k))

/-- **★★ `uc_eval (coherentLadderAt …) = uc_eval (H (base+k)) · crzFoldMatAt`.**  This is the EXACT matrix
    product that `proj_comm_crzFold_H_At` commutes a projector past — the `H`-LAST order (not `crzFold · H`).
    Feeds `measFixed_conj` its unitary + the two commutation hyps. -/
theorem uc_eval_coherentLadderAt {dim : Nat} (base w k : Nat) (hdim : 0 < dim) :
    (uc_eval (coherentLadderAt dim base w k) : Square dim)
      = uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * crzFoldMatAt dim base w k := by
  show (uc_eval (BaseUCom.H (base + k) : BaseUCom dim)) * uc_eval (crzFoldUComAt dim base w k) = _
  rw [uc_eval_crzFoldUComAt base w k hdim]

/-! ### §7 — the OFFSET `MeasFixed` invariant carry through one stage. -/

/-- **★★★ THE OFFSET INVARIANT CARRY (the load-bearing cross-register property).**  After one offset stage
    `scStageAt dim base w k` (its density action is `measure (base+k) ∘ coherentLadderAt`, by
    `scStageAt_coherent` + `uc_eval_coherentLadderAt`), EVERY wire `t` that is already `MeasFixed` and is
    DISTINCT from the stage target `base+k` STAYS `MeasFixed`.  Crucially `t` is an ARBITRARY wire `< dim`,
    `t ≠ base+k` — NOT restricted to same-register high controls `base+k < t < base+w`.  So the invariant
    genuinely covers CROSS-register measured wires (any `t` in register A while the stage acts in register B),
    which is exactly what the later "defer register A past register B" join consumes.  Two cases: `t = base+k`
    is impossible by `htk`; otherwise `measFixed_conj` (`t` commutes past `coherentLadderAt` via
    `proj_comm_crzFold_H_At`) then `measFixed_measure_other` (the new `measure (base+k)` is on a different
    wire).  We state it for the post-ladder-then-measure density so it slots directly into the h2fold step. -/
theorem scStageAt_carries_measFixed {dim : Nat} (base w k : Nat) (hfit : base + w ≤ dim)
    (hk : base + k < dim) (t : Nat) (ht : t < dim) (htk : t ≠ base + k) (σ : DensityMat dim)
    (hmf : MeasFixed t σ) :
    MeasFixed t (BaseCom.c_eval (BaseCom.measure (base + k))
      (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ)) := by
  have hdim : 0 < dim := by omega
  have huc := uc_eval_coherentLadderAt (dim := dim) base w k hdim
  have hLmf : MeasFixed t (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ) :=
    measFixed_conj t (coherentLadderAt dim base w k) σ hmf
      (by rw [huc]; exact proj_comm_crzFold_H_At t base w k hfit ht hk htk false)
      (by rw [huc]; exact proj_comm_crzFold_H_At t base w k hfit ht hk htk true)
  exact measFixed_measure_other t (base + k) ht hk htk _ hLmf

/-! ### §8 — the OFFSET h2fold: the semi-classical offset countdown ≡ coherent offset countdown, diagonally.

Mirror of `h2fold_aux`/`h2fold` with a `+base` offset.  The coherent side folds `coherentLadderAt` (whose
`uc_eval` is `H · crzFold`, the offset ladder) rather than `inverse_qft_phase_ladder`.  The invariant is on
the OFFSET high block `base+k ≤ jc < base+w` (the sub-register wires not yet measured); it is carried through
each stage by `scStageAt_carries_measFixed` (same-register high controls) and re-established on the freshly
measured `base+k` by `measFixed_of_measure`. -/

/-- The coherent offset countdown: fold of `coherentLadderAt`, mirroring `semiClassicalCountdownAt`. -/
noncomputable def coherentCountdownAt (dim base w : Nat) : Nat → BaseUCom dim
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (coherentLadderAt dim base w k) (coherentCountdownAt dim base w k)

/-- `proj t` commutes past the coherent offset ladder `uc_eval (coherentLadderAt …)`, for any wire
    `t ≠ base+k`.  Direct from `uc_eval_coherentLadderAt` + `proj_comm_crzFold_H_At`. -/
theorem proj_comm_coherentLadderAt {dim : Nat} (t base w k : Nat) (hfit : base + w ≤ dim)
    (ht : t < dim) (hk : base + k < dim) (htk : t ≠ base + k) (b : Bool) :
    BaseUCom.proj t dim b * uc_eval (coherentLadderAt dim base w k : BaseUCom dim)
      = uc_eval (coherentLadderAt dim base w k : BaseUCom dim) * BaseUCom.proj t dim b := by
  rw [uc_eval_coherentLadderAt base w k (by omega)]
  exact proj_comm_crzFold_H_At t base w k hfit ht hk htk b

/-- **★ `proj t` defers past the whole offset countdown of later ladders.**  For the terminal target wire
    `base+kk`, every ladder in `coherentCountdownAt dim base w kk` targets `base+k'` with `k' < kk`, hence
    `base+k' ≠ base+kk`; so `proj (base+kk) dim b` commutes with the entire countdown.  Induction folding
    `proj_comm_coherentLadderAt`.  Offset analog of `proj_comm_countdown`. -/
theorem proj_comm_coherentCountdownAt {dim : Nat} (base w kk : Nat) (hfit : base + w ≤ dim)
    (hkk : base + kk < dim) (b : Bool) :
    ∀ k, k ≤ kk →
      BaseUCom.proj (base + kk) dim b * uc_eval (coherentCountdownAt dim base w k : BaseUCom dim)
        = uc_eval (coherentCountdownAt dim base w k : BaseUCom dim) * BaseUCom.proj (base + kk) dim b := by
  intro k
  induction k with
  | zero =>
    intro _
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    show BaseUCom.proj (base + kk) dim b * uc_eval (BaseUCom.SKIP : BaseUCom dim)
        = uc_eval (BaseUCom.SKIP : BaseUCom dim) * BaseUCom.proj (base + kk) dim b
    rw [hskip, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    intro hk
    show BaseUCom.proj (base + kk) dim b
        * (uc_eval (coherentCountdownAt dim base w k) * uc_eval (coherentLadderAt dim base w k))
      = (uc_eval (coherentCountdownAt dim base w k) * uc_eval (coherentLadderAt dim base w k))
        * BaseUCom.proj (base + kk) dim b
    rw [← Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc,
        proj_comm_coherentLadderAt (base + kk) base w k hfit hkk (by omega) (by omega) b,
        ← Matrix.mul_assoc]

/-- **★ measure `base+k` defers past the whole coherent offset countdown at the density level.**  The
    measurement of the terminal wire `base+k` commutes past `uc_eval (coherentCountdownAt dim base w k)`
    (all later ladders target lower wires `base+k' < base+k`), by `measure_embedU_comm` +
    `proj_comm_coherentCountdownAt`.  Offset analog of `measure_defers_countdown`. -/
theorem measure_defers_countdownAt {dim : Nat} (base w k : Nat) (hfit : base + w ≤ dim)
    (hbk : base + k < dim) (ρ : DensityMat dim) :
    BaseCom.c_eval (Com.useq (BaseCom.measure (base + k))
        (Com.embedU (coherentCountdownAt dim base w k))) ρ
      = BaseCom.c_eval (Com.useq (Com.embedU (coherentCountdownAt dim base w k))
        (BaseCom.measure (base + k))) ρ :=
  measure_embedU_comm (base + k) (coherentCountdownAt dim base w k) ρ
    (proj_comm_coherentCountdownAt base w k hfit hbk false k (le_refl k))
    (proj_comm_coherentCountdownAt base w k hfit hbk true k (le_refl k))

/-- **★★★ THE OFFSET H2-FOLD (invariant-carrying induction).**  For a density `σ` already measured on the
    OFFSET high block (`MeasFixed (base+jj) σ` for `k ≤ jj < w`), the semi-classical offset countdown
    `semiClassicalCountdownAt dim base w k` and the coherent `embedU (coherentCountdownAt dim base w k)`
    produce the SAME computational-basis diagonal.  Mirrors `h2fold_aux` with the `+base` reindex; the
    disjoint-wire arithmetic on offsets is `omega`.  Uses `scStageAt_coherent` (one stage acts coherently),
    `scStageAt_carries_measFixed` (invariant carried past the ladder + the new measure),
    `measFixed_of_measure` (fresh `measure (base+k)` gives `MeasFixed (base+k)`), `measure_defers_countdown`
    (the freed `measure (base+k)` defers past the rest — reusing the SINGLE-register generic tool at the
    absolute wire `base+k`), and `measure_diag_preserved` (the deferred terminal measure preserves the
    diagonal). -/
theorem h2foldAt_aux {dim : Nat} (base w : Nat) (hfit : base + w ≤ dim) (hdim : 0 < dim)
    (idx : Fin (2 ^ dim)) :
    ∀ k, k ≤ w → ∀ (σ : DensityMat dim),
      (∀ jj, k ≤ jj → jj < w → MeasFixed (base + jj) σ) →
      (BaseCom.c_eval (semiClassicalCountdownAt dim base w k) σ) idx idx
        = (BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w k)) σ) idx idx := by
  intro k
  induction k with
  | zero =>
    intro _ σ _
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id hdim]
    show (BaseCom.c_eval Com.cskip σ) idx idx
        = (BaseCom.c_eval (Com.embedU (BaseUCom.SKIP : BaseUCom dim)) σ) idx idx
    simp only [BaseCom.c_eval_skip, BaseCom.c_eval_embedU, hskip, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
  | succ k ih =>
    intro hk σ hmf
    have hkw : k < w := by omega
    have hbk : base + k < dim := by omega
    -- one stage acts coherently under the offset high-block invariant
    have hstage : BaseCom.c_eval (scStageAt dim base w k) σ
        = BaseCom.c_eval (BaseCom.measure (base + k))
            (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ) := by
      rw [scStageAt_coherent base w k hfit hbk σ
            (fun jc hjc1 hjc2 => by
              have := hmf (jc - base) (by omega) (by omega)
              rwa [show base + (jc - base) = jc from by omega] at this),
          BaseCom.c_eval_embedU, uc_eval_coherentLadderAt base w k hdim,
          Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    -- the post-stage density is MeasFixed on the offset high block ≥ base+k
    have hτmf : ∀ jj, k ≤ jj → jj < w →
        MeasFixed (base + jj) (BaseCom.c_eval (BaseCom.measure (base + k))
          (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ)) := by
      intro jj hjjk hjjw
      rcases Nat.eq_or_lt_of_le hjjk with hjjeq | hjjgt
      · rw [← hjjeq]
        exact measFixed_of_measure (base + k) _
      · exact scStageAt_carries_measFixed base w k hfit hbk (base + jj) (by omega) (by omega) σ
          (hmf jj (by omega) hjjw)
    show (BaseCom.c_eval (semiClassicalCountdownAt dim base w k) (BaseCom.c_eval (scStageAt dim base w k) σ)) idx idx
        = (BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w (k + 1))) σ) idx idx
    rw [hstage, ih (by omega) _ hτmf,
        show BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w k))
              (BaseCom.c_eval (BaseCom.measure (base + k))
                (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ))
            = BaseCom.c_eval (BaseCom.measure (base + k))
                (BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w k))
                  (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ))
          from measure_defers_countdownAt base w k hfit hbk _,
        measure_diag_preserved (base + k) hbk _ idx,
        show BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w k))
              (BaseCom.c_eval (Com.embedU (coherentLadderAt dim base w k)) σ)
            = BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w (k + 1))) σ
          from congrFun
            (BaseCom.c_equiv_useq_embedU_embedU (coherentLadderAt dim base w k)
              (coherentCountdownAt dim base w k)) σ]

/-- **★★ THE OFFSET H2-FOLD (top level).**  The full offset semi-classical countdown and the coherent one
    have the SAME diagonal, for ANY input `σ` (the invariant is vacuous at `k = w`). -/
theorem h2foldAt {dim : Nat} (base w : Nat) (hfit : base + w ≤ dim) (hdim : 0 < dim)
    (σ : DensityMat dim) (idx : Fin (2 ^ dim)) :
    (BaseCom.c_eval (semiClassicalCountdownAt dim base w w) σ) idx idx
      = (BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w w)) σ) idx idx :=
  h2foldAt_aux base w hfit hdim idx w (le_refl w) σ
    (fun _jj hjj hjjw => absurd hjjw (Nat.not_lt.mpr hjj))

/-! ### §9 — ROUND 3: the OFFSET reindex of the real countdown (`map_qubits (·+base)`).

The join consumes the coherent object `map_qubits (fun q => base+q) (IQFT w)` (EXACTLY the factor
`twoRegQFT`/`liftedTwoRegQFT` puts at register `[base, base+w)`).  So we must connect the offset-built
`coherentCountdownAt`/offset-bit-reversal to `map_qubits (·+base) (real_QFTinv_layer w)`.  The atomic
reindex facts: `map_qubits (·+base)` recurses into `UCom.seq` and remaps each app-wire `q ↦ base+q`, so on
the gate constructors `controlled_Rz`/`H` (which are `UCom.seq` of `Rz`/`CNOT` app-gates) it is DEFINITIONAL
(`rfl`) that the wires shift by `+base`.  This is the `(·+base)` (NOT `(base+·)`) direction WATCH point:
`open SQIRPort (map_qubits)` remaps `app u n ↦ app u (g n)` with `g = fun q => base + q`, so control `q` and
target `t` become `base+q`, `base+t` — the register is placed at `[base, base+w)` exactly. -/

open FormalRV.SQIRPort (map_qubits IQFT real_QFTinv_layer bit_reversal_swaps inverse_qft_phase_ladder
  iqft_correct IQFT_matrix countdown_zero countdown_succ real_QFTinv_layer_decomp)

/-- **Atomic reindex — `controlled_Rz`.**  `map_qubits (·+base) (controlled_Rz q t θ) = controlled_Rz
    (base+q) (base+t) θ`.  Definitional: `controlled_Rz` is a `UCom.seq` chain of `Rz`/`CNOT` app-gates on
    wires `q`, `t`; `map_qubits (fun r => base+r)` remaps each app-wire by `+base`.  This is the `(·+base)`
    direction — control `q ↦ base+q`, target `t ↦ base+t`, so the gate lands on the sub-register wires. -/
theorem map_qubits_controlled_Rz {dim dim' : Nat} (base q t : Nat) (θ : ℝ) :
    (map_qubits (fun r => base + r) (controlled_Rz q t θ : BaseUCom dim') : BaseUCom dim)
      = (controlled_Rz (base + q) (base + t) θ : BaseUCom dim) := rfl

/-- **Atomic reindex — `H`.**  `map_qubits (·+base) (H t) = H (base+t)`.  Definitional (single app1 gate). -/
theorem map_qubits_H {dim dim' : Nat} (base t : Nat) :
    (map_qubits (fun r => base + r) (BaseUCom.H t : BaseUCom dim') : BaseUCom dim)
      = (BaseUCom.H (base + t) : BaseUCom dim) := rfl

open FormalRV.SQIRPort (ladder_loop_step ladder_loop_base)

/-- Accumulator law for a left-multiplying fold: seeding with `a` factors out on the right.  Local copy of
    `ControlledRzCommute.foldl_leftmul_acc` (that one is `private`). -/
private theorem foldl_leftmul_acc_local {dim : Nat} (g : Nat → Square dim) (l : List Nat) (a : Square dim) :
    l.foldl (fun M k => g k * M) a = (l.foldl (fun M k => g k * M) 1) * a := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, Matrix.one_mul]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (g x * a), ih (g x * 1), Matrix.mul_one, Matrix.mul_assoc]

/-- **★ THE OFFSET LADDER-LOOP REINDEX (fold form).**  The `+base`-lifted inner loop of the real ladder,
    `map_qubits (·+base) (inverse_qft_phase_ladder.loop w k j)`, evaluates to `uc_eval (H (base+k))` times
    the left-multiplying fold of `controlled_Rz jc (base+k) (ladderAngleAt base k jc)` over the ABSOLUTE
    control list `range' (base+j) (w-j)`.  Mirrors `inverse_qft_phase_ladder_loop_uc_eval_fold`, but each
    gate is reindexed by `+base` (`map_qubits_controlled_Rz`/`map_qubits_H`) and the control list is the
    absolute `range' (base+j) …` (`ladderAngleAt base k jc = -(π/2^(jc-(base+k)))` matches the real angle at
    `jc = base+j'`, gap `jc-(base+k) = j'-k`).  Induction on `m = w - j`. -/
theorem map_qubits_ladder_loop_fold {dim : Nat} (base w k : Nat) (hbk : base + k < dim) :
    ∀ (m j : Nat), w - j = m → base + j < dim + 1 → j ≤ w → base + w ≤ dim →
      (uc_eval (map_qubits (fun r => base + r)
          (inverse_qft_phase_ladder.loop w k j : BaseUCom w) : BaseUCom dim) : Square dim)
        = uc_eval (BaseUCom.H (base + k) : BaseUCom dim)
          * ((List.range' (base + j) (w - j)).foldl
              (fun (M : Square dim) jc =>
                uc_eval (controlled_Rz jc (base + k) (ladderAngleAt base k jc) : BaseUCom dim) * M) 1) := by
  intro m
  induction m with
  | zero =>
    intro j hj _ _ _
    have hjw : ¬ j < w := by omega
    rw [ladder_loop_base w k j hjw, map_qubits_H, hj]
    simp only [List.range'_zero, List.foldl_nil, Matrix.mul_one]
  | succ m ih =>
    intro j hj hjd hjw hfit
    have hjltw : j < w := by omega
    have seq_eq : ∀ a b : BaseUCom dim,
        (uc_eval (UCom.seq a b) : Square dim) = uc_eval b * uc_eval a := fun _ _ => rfl
    rw [ladder_loop_step w k j hjltw]
    show (uc_eval (map_qubits (fun r => base + r)
            (UCom.seq (controlled_Rz j k (-(Real.pi / (2 ^ (j - k) : ℝ))))
              (inverse_qft_phase_ladder.loop w k (j + 1))) : BaseUCom dim) : Square dim) = _
    rw [show (map_qubits (fun r => base + r)
            (UCom.seq (controlled_Rz j k (-(Real.pi / (2 ^ (j - k) : ℝ))))
              (inverse_qft_phase_ladder.loop w k (j + 1))) : BaseUCom dim)
          = UCom.seq (map_qubits (fun r => base + r) (controlled_Rz j k (-(Real.pi / (2 ^ (j - k) : ℝ))) : BaseUCom w))
              (map_qubits (fun r => base + r) (inverse_qft_phase_ladder.loop w k (j + 1) : BaseUCom w))
          from rfl,
        seq_eq, ih (j + 1) (by omega) (by omega) (by omega) hfit,
        map_qubits_controlled_Rz,
        show w - j = (w - (j + 1)) + 1 from by omega,
        show base + j = base + j from rfl, List.range'_succ, List.foldl_cons,
        show base + (j + 1) = base + j + 1 from by omega]
    -- angle match: ladderAngleAt base k (base+j) = -(π/2^(j-k)); the base+j control folds in as head
    have hang : ladderAngleAt base k (base + j) = -(Real.pi / (2 ^ (j - k) : ℝ)) := by
      unfold ladderAngleAt; rw [show base + j - (base + k) = j - k from by omega]
    rw [hang]
    conv_rhs => rw [foldl_leftmul_acc_local
      (fun jc => uc_eval (controlled_Rz jc (base + k) (ladderAngleAt base k jc) : BaseUCom dim))
      (List.range' (base + j + 1) (w - (j + 1)))
      (uc_eval (controlled_Rz (base + j) (base + k) (-(Real.pi / (2 ^ (j - k) : ℝ))) : BaseUCom dim) * 1),
      Matrix.mul_one]
    rw [Matrix.mul_assoc]

/-- **★★ THE OFFSET LADDER REINDEX.**  `uc_eval (map_qubits (·+base) (inverse_qft_phase_ladder w k))`
    equals the coherent offset ladder matrix `uc_eval (H (base+k)) · crzFoldMatAt dim base w k` — i.e. it
    equals `uc_eval (coherentLadderAt dim base w k)`.  `inverse_qft_phase_ladder w k` is `loop w k (k+1)`,
    so `map_qubits_ladder_loop_fold` at `j = k+1` gives the fold over `range' (base+k+1) (w-(k+1))`, which is
    exactly `crzFoldMatAt`.  This is the register-placement fact WATCH point (a) turns on. -/
theorem uc_eval_map_qubits_inverse_qft_phase_ladder {dim : Nat} (base w k : Nat) (hkw : k < w)
    (hfit : base + w ≤ dim) :
    (uc_eval (map_qubits (fun r => base + r)
        (inverse_qft_phase_ladder w k : BaseUCom w) : BaseUCom dim) : Square dim)
      = uc_eval (coherentLadderAt dim base w k : BaseUCom dim) := by
  have hbk : base + k < dim := by omega
  rw [uc_eval_coherentLadderAt base w k (by omega)]
  show (uc_eval (map_qubits (fun r => base + r)
      (inverse_qft_phase_ladder.loop w k (k + 1) : BaseUCom w) : BaseUCom dim) : Square dim) = _
  rw [map_qubits_ladder_loop_fold base w k hbk (w - (k + 1)) (k + 1) rfl (by omega) (by omega) hfit]
  rfl

/-- **★★ THE OFFSET COUNTDOWN REINDEX.**  `uc_eval (map_qubits (·+base) (real_QFTinv_layer.countdown w kk))
    = uc_eval (coherentCountdownAt dim base w kk)` for every `kk ≤ w`.  Induction on `kk`: `map_qubits`
    recurses into `UCom.seq` (`countdown_succ`), the head ladder reindexes by
    `uc_eval_map_qubits_inverse_qft_phase_ladder`, and the tail by the IH; the `seq`→matrix order
    (`uc_eval (seq a b) = uc_eval b · uc_eval a`) is shared by both `coherentCountdownAt` and the mapped
    countdown, so the two matrices agree. -/
theorem uc_eval_map_qubits_countdown {dim : Nat} (base w : Nat) (hw : 0 < w) (hfit : base + w ≤ dim) :
    ∀ kk, kk ≤ w →
      (uc_eval (map_qubits (fun r => base + r)
          (real_QFTinv_layer.countdown w kk : BaseUCom w) : BaseUCom dim) : Square dim)
        = uc_eval (coherentCountdownAt dim base w kk : BaseUCom dim) := by
  intro kk
  induction kk with
  | zero =>
    intro _
    rw [countdown_zero]
    have hbd : base < dim := by omega
    show (uc_eval (map_qubits (fun r => base + r) (BaseUCom.SKIP : BaseUCom w) : BaseUCom dim) : Square dim)
        = uc_eval (BaseUCom.SKIP : BaseUCom dim)
    show (pad_u dim (base + 0) (rotation 0 0 0) : Square dim) = pad_u dim 0 (rotation 0 0 0)
    rw [rotation_I, pad_u_id (by omega), pad_u_id (by omega)]
  | succ k ih =>
    intro hk
    have hkw : k < w := by omega
    rw [countdown_succ]
    show (uc_eval (map_qubits (fun r => base + r)
        (UCom.seq (inverse_qft_phase_ladder w k) (real_QFTinv_layer.countdown w k) : BaseUCom w)
          : BaseUCom dim) : Square dim) = _
    show (uc_eval (UCom.seq
          (map_qubits (fun r => base + r) (inverse_qft_phase_ladder w k : BaseUCom w))
          (map_qubits (fun r => base + r) (real_QFTinv_layer.countdown w k : BaseUCom w))
            : BaseUCom dim) : Square dim) = _
    show (uc_eval (map_qubits (fun r => base + r) (real_QFTinv_layer.countdown w k : BaseUCom w) : BaseUCom dim)
        * uc_eval (map_qubits (fun r => base + r) (inverse_qft_phase_ladder w k : BaseUCom w) : BaseUCom dim)
          : Square dim) = _
    rw [ih (by omega), uc_eval_map_qubits_inverse_qft_phase_ladder base w k hkw hfit]
    rfl

/-! ### §10 — ROUND 3: the OFFSET single-register IQFT DIAGONAL (`scIQFTAt_diag`).

The KEY DECOMPOSITION (bit-reversal COHERENTLY at the front), mirrored offset.  `map_qubits (·+base)` of
the real `IQFT w = real_QFTinv_layer w = seq (bit_reversal_swaps w) (countdown w w)` distributes over the
`seq` into `seq (offset bit-reversal) (offset countdown)`.  The offset bit-reversal is EXACTLY the
coherent prefix of `scIQFTAt` (`map_qubits (·+base) (bit_reversal_swaps w)`).  After it, `h2foldAt` equates
the offset semi-classical countdown's DIAGONAL with the coherent `coherentCountdownAt`, and
`uc_eval_map_qubits_countdown` identifies THAT with the `+base`-lifted real countdown — so the offset
semi-classical IQFT and the `+base`-lifted real IQFT agree DIAGONALLY.  This is the reusable single-register
offset diagonal BOTH registers of the join consume. -/

/-- **★ THE `+base`-lifted real IQFT as a matrix product.**  `uc_eval (map_qubits (·+base) (IQFT w))`
    equals the coherent offset countdown matrix left-multiplied by the offset bit-reversal — the exact
    `seq`→matrix order (countdown FIRST as a circuit ⇒ leftmost matrix factor, bit-reversal at the front ⇒
    rightmost).  From `real_QFTinv_layer_decomp` (bitrev;countdown), `map_qubits` over `seq`, and
    `uc_eval_map_qubits_countdown`. -/
theorem uc_eval_map_qubits_IQFT_decomp {dim : Nat} (base w : Nat) (hw : 0 < w) (hfit : base + w ≤ dim) :
    (uc_eval (map_qubits (fun r => base + r) (IQFT w : BaseUCom w) : BaseUCom dim) : Square dim)
      = uc_eval (coherentCountdownAt dim base w w : BaseUCom dim)
        * uc_eval (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w) : BaseUCom dim) := by
  show (uc_eval (map_qubits (fun r => base + r) (real_QFTinv_layer w : BaseUCom w) : BaseUCom dim)
      : Square dim) = _
  rw [real_QFTinv_layer_decomp w]
  show (uc_eval (UCom.seq
        (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w))
        (map_qubits (fun r => base + r) (real_QFTinv_layer.countdown w w : BaseUCom w))
          : BaseUCom dim) : Square dim) = _
  show (uc_eval (map_qubits (fun r => base + r) (real_QFTinv_layer.countdown w w : BaseUCom w) : BaseUCom dim)
      * uc_eval (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w) : BaseUCom dim)
        : Square dim) = _
  rw [uc_eval_map_qubits_countdown base w hw hfit w (le_refl w)]

/-- **★★★ THE OFFSET SINGLE-REGISTER IQFT DIAGONAL (`scIQFTAt_diag`).**  For every input density `σ` and
    index `idx`, the offset semi-classical IQFT `scIQFTAt dim base w` and the coherent `+base`-lifted real
    IQFT `embedU (map_qubits (·+base) (IQFT w))` produce the SAME computational-basis diagonal.  Composes:
    (KEY DECOMPOSITION) the offset bit-reversal at the front, applied coherently to `σ`; then `h2foldAt`
    (the offset semi-classical countdown ≡ coherent `coherentCountdownAt` diagonally on the bitrev'd
    density); then `uc_eval_map_qubits_IQFT_decomp` (the coherent countdown ∘ bitrev IS the `+base`-lifted
    real IQFT).  This is the REUSABLE offset diagonal both registers of the two-register join consume. -/
theorem scIQFTAt_diag {dim : Nat} (base w : Nat) (hw : 0 < w) (hfit : base + w ≤ dim)
    (σ : DensityMat dim) (idx : Fin (2 ^ dim)) :
    (BaseCom.c_eval (scIQFTAt dim base w) σ) idx idx
      = (BaseCom.c_eval (Com.embedU (map_qubits (fun r => base + r) (IQFT w : BaseUCom w) : BaseUCom dim)) σ)
          idx idx := by
  have hdim : 0 < dim := by omega
  -- KEY DECOMPOSITION: the offset bit-reversal is applied coherently at the front of scIQFTAt
  show (BaseCom.c_eval (semiClassicalCountdownAt dim base w w)
        (BaseCom.c_eval (Com.embedU (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w)
          : BaseUCom dim)) σ)) idx idx = _
  rw [h2foldAt base w hfit hdim
        (BaseCom.c_eval (Com.embedU (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w)
          : BaseUCom dim)) σ) idx]
  -- the coherent countdown ∘ bitrev IS the +base-lifted real IQFT (matrix product)
  rw [show BaseCom.c_eval (Com.embedU (coherentCountdownAt dim base w w))
          (BaseCom.c_eval (Com.embedU (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w)
            : BaseUCom dim)) σ)
        = BaseCom.c_eval (Com.embedU (UCom.seq
            (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w) : BaseUCom dim)
            (coherentCountdownAt dim base w w))) σ
        from congrFun
          (BaseCom.c_equiv_useq_embedU_embedU
            (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w) : BaseUCom dim)
            (coherentCountdownAt dim base w w)) σ]
  -- both densities are conjugations by the SAME matrix (the two `uc_eval`s are equal), so agree entrywise
  have hU : (uc_eval (UCom.seq
        (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w) : BaseUCom dim)
        (coherentCountdownAt dim base w w)) : Square dim)
      = uc_eval (map_qubits (fun r => base + r) (IQFT w : BaseUCom w) : BaseUCom dim) := by
    show (uc_eval (coherentCountdownAt dim base w w : BaseUCom dim)
        * uc_eval (map_qubits (fun r => base + r) (bit_reversal_swaps w : BaseUCom w) : BaseUCom dim)
          : Square dim) = _
    rw [uc_eval_map_qubits_IQFT_decomp base w hw hfit]
  simp only [BaseCom.c_eval_embedU, hU]

/-! ### §11 — ROUND 3: SETTING UP THE JOIN (steps 4–5).

The two-register semi-classical IQFT: register A at wires `[0,a)`, register B at wires `[a,a+b)`, both
embedded in the `(a+b)+t` ambient register (target `[a+b, a+b+t)` untouched).  The coherent object it must
diagonally match is `liftedTwoRegQFT a b t = map_qubits id (twoRegQFT a b)`, whose `uc_eval` factors on the
two registers as `IQFT a ⊗ IQFT b` (`uc_eval_twoRegQFT_kron`). -/

/-- **The two-register semi-classical inverse-QFT.**  Register A's offset IQFT on `[0,a)` then register B's
    offset IQFT on `[a,a+b)`, inside the `(a+b)+t` ambient register. -/
noncomputable def scTwoRegIQFT (a b t : Nat) : BaseCom ((a + b) + t) :=
  Com.useq (scIQFTAt ((a + b) + t) 0 a) (scIQFTAt ((a + b) + t) a b)

/-- **THE JOIN, OUTER HALF (register B coherent-ized).**  Applying `scIQFTAt_diag` to the OUTER register-B
    circuit turns it into the coherent `+a`-lifted `IQFT b`, reducing the joint diagonal to
    `c_eval (embedU (map_qubits (·+a) (IQFT b))) (c_eval (scIQFTAt … 0 a) σ)`.  This is SOUND (a diagonal
    equality for ALL inputs, applied at the outermost channel) and is the first half of the join.  What
    REMAINS (the crux, Round 4) is deferring register A's measurements past this H-mixing register-B unitary
    — see `scTwoRegIQFT_join_remaining`. -/
theorem scTwoRegIQFT_outerB_coherent (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (σ : DensityMat ((a + b) + t)) (idx : Fin (2 ^ ((a + b) + t))) :
    (BaseCom.c_eval (scTwoRegIQFT a b t) σ) idx idx
      = (BaseCom.c_eval
          (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t)))
          (BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a) σ)) idx idx := by
  show (BaseCom.c_eval (scIQFTAt ((a + b) + t) a b)
        (BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a) σ)) idx idx = _
  exact scIQFTAt_diag a b hb (by omega) (BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a) σ) idx

/-- **THE REMAINING JOIN OBLIGATION (the crux — Round 4).**  After `scTwoRegIQFT_outerB_coherent`, the
    joint diagonal is `c_eval (embedU U_B) (c_eval (scIQFTAt … 0 a) σ)` with `U_B = map_qubits (·+a) (IQFT b)`
    an H-MIXING coherent unitary on wires `[a,a+b)`.  To finish, register A's `scIQFTAt … 0 a` (which
    MEASURES wires `[0,a)`) must be replaced by its coherent form `embedU (map_qubits id (IQFT a))` UNDER the
    outer `U_B`.  This is NOT a diagonal-compose: `U_B`'s Hadamards mix register-A off-diagonals into the
    diagonal at `idx`, so `scIQFTAt_diag` (a DIAGONAL-only equality) cannot be applied to register A here.
    The SOUND move is a genuine measure-DEFERRAL: register A's measurements (on `[0,a)`) commute past `U_B`
    (on the DISJOINT `[a,a+b)`), so `U_B` can be pushed to act BEFORE register A entirely, after which
    register A's diagonal (`scIQFTAt_diag` at base 0) lands.  This `Prop` NAMES that deferral: `U_B`, as a
    density channel, commutes past the WHOLE register-A semi-classical circuit `scIQFTAt … 0 a`.  Its proof
    (Round 4) requires `proj t` (`t < a`) to commute with `uc_eval U_B` — a DISJOINT-REGION projector-vs-
    circuit commute NOT yet in the repo (register B's IQFT contains CNOTs; only proj-vs-single-qubit-gate
    disjoint commute `proj_comm_H_disjoint` exists — proj-vs-CNOT-disjoint must be built), lifted through
    register A's `embedU`/`measure` fold via the `measure_embedU_comm` engine. -/
def TwoRegDeferralObligation (a b t : Nat) : Prop :=
  ∀ (σ : DensityMat ((a + b) + t)),
    BaseCom.c_eval
        (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t)))
        (BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a) σ)
      = BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a)
          (BaseCom.c_eval
            (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))) σ)

/-- **THE JOIN, MODULO THE NAMED DEFERRAL.**  GIVEN the register-A-past-register-B deferral
    (`TwoRegDeferralObligation`), the two-register semi-classical IQFT `scTwoRegIQFT a b t` has the SAME
    computational-basis diagonal as the coherent `embedU (map_qubits (·+a) (IQFT b)) ; scIQFTAt … 0 a`
    with register A ALSO coherent-ized — i.e. it reduces the join to the register-A diagonal
    (`scIQFTAt_diag` at base 0) after the deferral swap.  This shows the deferral is the ONLY remaining piece:
    once it is discharged, `scIQFTAt_diag a … 0 a` closes the join to a fully coherent two-register IQFT
    diagonal.  Composes `scTwoRegIQFT_outerB_coherent` (register B outer) + the deferral swap + `scIQFTAt_diag`
    (register A). -/
theorem scTwoRegIQFT_join_of_deferral (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (hdefer : TwoRegDeferralObligation a b t)
    (σ : DensityMat ((a + b) + t)) (idx : Fin (2 ^ ((a + b) + t))) :
    (BaseCom.c_eval (scTwoRegIQFT a b t) σ) idx idx
      = (BaseCom.c_eval
          (Com.embedU (map_qubits (fun r => 0 + r) (IQFT a : BaseUCom a) : BaseUCom ((a + b) + t)))
          (BaseCom.c_eval
            (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))) σ))
          idx idx := by
  rw [scTwoRegIQFT_outerB_coherent a b t ha hb σ idx, hdefer σ]
  exact scIQFTAt_diag 0 a ha (by omega)
    (BaseCom.c_eval
      (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))) σ) idx

/-! ### §12 — ROUND 4: DISCHARGING `TwoRegDeferralObligation` (the register-A-past-register-B deferral).

The obligation is the genuine CHANNEL commutation of `U_B := map_qubits (·+a) (IQFT b)` — an H-MIXING
coherent unitary on register B (wires `[a,a+b)`) — past register A's WHOLE semi-classical circuit
`scIQFTAt … 0 a`, whose channel MEASURES wires `[0,a)`.  The load-bearing atomic fact is that a
computational projector `proj t` on ANY wire `t < a` commutes past `uc_eval U_B`, because EVERY gate wire
of `U_B` is `≥ a` (the `map_qubits (·+a)` places all wires in `[a,a+b)`).  We then push `U_B`'s channel past
register A's whole circuit — its `embedU` stages AND its `measure`/`meas` stages — via a structural
`UComm` engine.  Kernel-clean; reuses the framework `pad_u_comm_uc_eval_of_fresh` (the general
disjoint-wire commute, whose `app2` case is `pad_u_pad_ctrl_disjoint_comm` — the GENUINE proj-vs-CNOT
wire-disjoint commute) fed a dim-generic `is_fresh` of the `+a`-shifted register-B circuit. -/

open FormalRV.SQIRPort (map_qubits IQFT pad_u_comm_uc_eval_of_fresh bit_reversal_swaps
  bit_reversal_swaps_well_typed)

/-- **★ DIM-GENERIC SHIFTED FRESHNESS (WATCH POINT (a), structural half).**  Any wire `q < base` is fresh
    in the `+base`-shifted circuit `map_qubits (·+base) c`, at ANY ambient dim (the repo's
    `is_fresh_map_qubits_shift` fixes the ambient dim to `base + anc`; here it is left free, `((a+b)+t)`).
    Structural induction: every gate's wire `n` becomes `base + n ≥ base > q`.  In the `app2` (CNOT) case
    this yields `q ≠ base+m ∧ q ≠ base+n` — GENUINE two-wire disjointness discharged by `q < base`, NOT an
    accidental same-wire identity. -/
theorem is_fresh_map_qubits_add {dim dim' : Nat} (base q : Nat) (hq : q < base)
    (c : BaseUCom dim') :
    BaseUCom.is_fresh q (map_qubits (fun r => base + r) c : BaseUCom dim) := by
  induction c with
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | app1 _ n => show q ≠ base + n; omega
  | app2 _ m n => exact ⟨by show q ≠ base + m; omega, by show q ≠ base + n; omega⟩
  | app3 _ m n p =>
      exact ⟨by show q ≠ base + m; omega, by show q ≠ base + n; omega,
             by show q ≠ base + p; omega⟩

/-- **★★★ THE ATOMIC DISJOINT-REGION COMMUTE (`proj_comm_disjoint_region`, TARGET 1).**  For every wire
    `t < a`, the computational projector `proj t` commutes past the H-mixing register-B unitary
    `uc_eval U_B` with `U_B = map_qubits (·+a) (IQFT b)`.  This is REAL WIRE-DISJOINTNESS: `t < a` and every
    gate wire of `U_B` is `≥ a` (from `map_qubits (·+a)`).  `IQFT b` contains CNOTs (its `bit_reversal_swaps`
    are SWAP = CNOT triples); the CNOT-disjoint base case is discharged by `pad_u_comm_uc_eval_of_fresh`,
    whose `app2` branch is exactly `pad_u_pad_ctrl_disjoint_comm dim t (a+m) (a+n) … (t ≠ a+m) (t ≠ a+n)` —
    the two CNOT-wire disequalities come from `is_fresh_map_qubits_add` via `t < a`.  Since
    `proj t dim b = pad_u dim t (bool_to_matrix b)` definitionally, this is `pad_u_comm_uc_eval_of_fresh`
    applied at `q := t`, `c := U_B`, freshness from `is_fresh_map_qubits_add`. -/
theorem proj_comm_disjoint_region {a b t' : Nat} (t : Nat) (hta : t < a) (b' : Bool) :
    BaseUCom.proj t ((a + b) + t') b'
        * uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
      = uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
        * BaseUCom.proj t ((a + b) + t') b' := by
  show pad_u ((a + b) + t') t (BaseUCom.bool_to_matrix b')
      * uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t')) = _
  exact pad_u_comm_uc_eval_of_fresh t
    (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
    (is_fresh_map_qubits_add a t hta (IQFT b)) (BaseUCom.bool_to_matrix b')

/-! ### §13 — ROUND 4: the general channel-deferral engine.

`UComm V A` is the structural predicate that the fixed matrix `V` (here `uc_eval U_B`) commutes with every
leaf matrix of the density circuit `A`: with `uc_eval u` at each `embedU u`, and with BOTH computational
projectors `proj n b` at each `meas n` node (this is the MEASUREMENT-DEFERRAL condition — the whole point,
WATCH POINT (b)).  `uComm_defers` then proves that the density channel `ρ ↦ V ρ V†` commutes past the WHOLE
channel `c_eval A`, by induction over ALL four `BaseCom` constructors — crucially INCLUDING `meas`, so `V`
genuinely defers past register A's MEASUREMENTS, not merely its unitary stages. -/

/-- The conjugation-move: from `V * P = P * V` (`hVP`), `V (P ρ P†) V† = P (V ρ V†) P†`.  Local copy of the
    `private` `SemiClassicalQFTIQFTIdentify.conj_move`; used at each `embedU`/`meas` leaf. -/
private theorem conj_move_local {N : Nat} (V P ρ : Matrix (Fin N) (Fin N) ℂ) (hVP : V * P = P * V) :
    V * (P * ρ * P.conjTranspose) * V.conjTranspose
      = P * (V * ρ * V.conjTranspose) * P.conjTranspose := by
  have h' : P.conjTranspose * V.conjTranspose = V.conjTranspose * P.conjTranspose := by
    have hcg := congrArg Matrix.conjTranspose hVP
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hcg
  calc V * (P * ρ * P.conjTranspose) * V.conjTranspose
      = (V * P) * ρ * (P.conjTranspose * V.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (P * V) * ρ * (V.conjTranspose * P.conjTranspose) := by rw [hVP, h']
    _ = P * (V * ρ * V.conjTranspose) * P.conjTranspose := by simp only [Matrix.mul_assoc]

/-- The structural "`V` commutes with every leaf of `A`" predicate.  At `embedU u` it demands
    `V * uc_eval u = uc_eval u * V`; at `meas n` it demands `V` commutes with BOTH `proj n false` and
    `proj n true` (the measurement-deferral condition) AND commutes with both branches. -/
def UComm {dim : Nat} (V : Square dim) : BaseCom dim → Prop
  | Com.cskip        => True
  | Com.embedU u     => V * uc_eval u = uc_eval u * V
  | Com.useq c₁ c₂   => UComm V c₁ ∧ UComm V c₂
  | Com.meas n c₁ c₂ =>
      (V * BaseUCom.proj n dim false = BaseUCom.proj n dim false * V)
        ∧ (V * BaseUCom.proj n dim true = BaseUCom.proj n dim true * V)
        ∧ UComm V c₁ ∧ UComm V c₂

/-- **★★★ THE GENERAL CHANNEL DEFERRAL (WATCH POINT (b)).**  If `V` commutes with every leaf of `A`
    (`UComm V A`), the unitary channel `ρ ↦ V ρ V†` commutes past the WHOLE density channel `c_eval A` —
    for ALL four constructors, and in particular past `A`'s MEASUREMENTS (`meas`/`measure` nodes), which
    is exactly what register A's measurement-deferral requires.  Induction on `A`: `embedU`/`meas` leaves
    close by `conj_move_local` (fed the leaf commutation), `useq` by composing the two IHs, `meas` by
    additive linearity through both projected branches. -/
theorem uComm_defers {dim : Nat} (V : Square dim) :
    ∀ (A : BaseCom dim), UComm V A → ∀ (ρ : DensityMat dim),
      V * (BaseCom.c_eval A ρ) * V.conjTranspose
        = BaseCom.c_eval A (V * ρ * V.conjTranspose) := by
  intro A
  induction A with
  | cskip => intro _ ρ; rfl
  | embedU u =>
      intro h ρ
      show V * (uc_eval u * ρ * (uc_eval u).conjTranspose) * V.conjTranspose = _
      exact conj_move_local V (uc_eval u) ρ h
  | useq c₁ c₂ ih₁ ih₂ =>
      intro h ρ
      show V * (BaseCom.c_eval c₂ (BaseCom.c_eval c₁ ρ)) * V.conjTranspose
          = BaseCom.c_eval c₂ (BaseCom.c_eval c₁ (V * ρ * V.conjTranspose))
      rw [ih₂ h.2, ih₁ h.1]
  | meas n c₁ c₂ ih₁ ih₂ =>
      intro h ρ
      obtain ⟨hp0, hp1, hc₁, hc₂⟩ := h
      show V * (BaseCom.c_eval c₁ (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true).conjTranspose)
              + BaseCom.c_eval c₂ (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false).conjTranspose))
            * V.conjTranspose
          = BaseCom.c_eval c₁ (BaseUCom.proj n dim true * (V * ρ * V.conjTranspose)
                * (BaseUCom.proj n dim true).conjTranspose)
            + BaseCom.c_eval c₂ (BaseUCom.proj n dim false * (V * ρ * V.conjTranspose)
                * (BaseUCom.proj n dim false).conjTranspose)
      rw [Matrix.mul_add, Matrix.add_mul, ih₁ hc₁, ih₂ hc₂,
          conj_move_local V (BaseUCom.proj n dim true) ρ hp1,
          conj_move_local V (BaseUCom.proj n dim false) ρ hp0]

/-! ### §14 — ROUND 4: `uc_eval U_B` commutes with register-A's leaves and with a whole register-A
    (well-typed) circuit.

Every register-A leaf sits on a wire `< a`; `U_B`'s every wire is `≥ a`.  The `pad_u`-leaf and
`pad_ctrl`-leaf commutations with `uc_eval U_B` are `pad_u_comm_uc_eval_of_fresh` (the framework
disjoint-wire commute, `app2` = `pad_u_pad_ctrl_disjoint_comm`) fed `is_fresh_map_qubits_add`.  We then lift
to a WHOLE well-typed register-A circuit `map_qubits (·+0) c_a` (needed for the coherent bit-reversal
prefix of `scIQFTAt`, which is a CNOT cascade) by induction on `c_a` carrying `UCom.WellTyped a c_a`. -/

/-- `uc_eval U_B` commutes with a single-qubit register-A `pad_u` leaf (wire `t < a`, any matrix `M`).
    `.symm` of `pad_u_comm_uc_eval_of_fresh`. -/
theorem UB_comm_padA {a b t' : Nat} (t : Nat) (hta : t < a) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
        * pad_u ((a + b) + t') t M
      = pad_u ((a + b) + t') t M
        * uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t')) :=
  (pad_u_comm_uc_eval_of_fresh t
    (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
    (is_fresh_map_qubits_add a t hta (IQFT b)) M).symm

/-- `uc_eval U_B` commutes with a register-A CNOT leaf `pad_ctrl m n σx` (both wires `< a`).  Decompose
    `pad_ctrl m n σx = pad_u m proj0 + pad_u n σx * pad_u m proj1` and commute each `pad_u` factor
    (wires `< a`) with `uc_eval U_B` via `UB_comm_padA`. -/
theorem UB_comm_padctrlA {a b t' : Nat} (m n : Nat) (hm : m < a) (hn : n < a) :
    uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
        * pad_ctrl ((a + b) + t') m n σx
      = pad_ctrl ((a + b) + t') m n σx
        * uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t')) := by
  unfold pad_ctrl
  rw [Matrix.mul_add, Matrix.add_mul, UB_comm_padA m hm proj0,
      ← Matrix.mul_assoc, UB_comm_padA m hm proj1, Matrix.mul_assoc,
      UB_comm_padA n hn σx, ← Matrix.mul_assoc]

/-- **★★ `uc_eval U_B` commutes with a WHOLE well-typed register-A circuit** `map_qubits (·+0) c_a`.  Every
    leaf wire is `0 + w = w < a` (from `UCom.WellTyped a c_a`); commute each with `V` by `UB_comm_padA`
    (`app1`) / `UB_comm_padctrlA` (`app2`).  Consumed for the coherent bit-reversal prefix. -/
theorem UB_comm_regA0 {a b t' : Nat} (c_a : BaseUCom a) (hwt : UCom.WellTyped a c_a) :
    uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
        * uc_eval (map_qubits (fun r => 0 + r) c_a : BaseUCom ((a + b) + t'))
      = uc_eval (map_qubits (fun r => 0 + r) c_a : BaseUCom ((a + b) + t'))
        * uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t')) := by
  induction c_a with
  | seq c₁ c₂ ih₁ ih₂ =>
      cases hwt with
      | seq h₁ h₂ =>
        show uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
              * (uc_eval (map_qubits (fun r => 0 + r) c₂ : BaseUCom ((a + b) + t'))
                * uc_eval (map_qubits (fun r => 0 + r) c₁ : BaseUCom ((a + b) + t')))
            = (uc_eval (map_qubits (fun r => 0 + r) c₂ : BaseUCom ((a + b) + t'))
                * uc_eval (map_qubits (fun r => 0 + r) c₁ : BaseUCom ((a + b) + t')))
              * uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
        rw [← Matrix.mul_assoc, ih₂ h₂, Matrix.mul_assoc, ih₁ h₁, ← Matrix.mul_assoc]
  | app1 u n =>
      cases hwt with
      | app1 hn =>
        cases u with
        | R θ φ lam =>
          show uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
                * pad_u ((a + b) + t') (0 + n) (rotation θ φ lam) = _
          exact UB_comm_padA (0 + n) (by omega) (rotation θ φ lam)
  | app2 u m n =>
      cases hwt with
      | app2 hm hn hmn =>
        cases u
        show uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))
              * pad_ctrl ((a + b) + t') (0 + m) (0 + n) σx = _
        exact UB_comm_padctrlA (0 + m) (0 + n) (by omega) (by omega)
  | app3 u m n p => cases hwt with | app3 _ _ _ _ _ _ => cases u

/-! ### §15 — ROUND 4: `UComm (uc_eval U_B) (scIQFTAt … 0 a)` — descending register A's structure.

`scIQFTAt … 0 a = embedU (bitrev_A) ; semiClassicalCountdownAt … 0 a a`.  Every leaf of register A lies on
a wire `< a` and so commutes with `uc_eval U_B`: the coherent bit-reversal prefix by `UB_comm_regA0`
(well-typed CNOT cascade); each ladder's `H (0+k)` / each `scCPhase`'s `Rz θ (0+k)` (single-qubit
`pad_u` leaves) by `UB_comm_padA`; and the measured wires `0+k`, `jc` (`< a`) by
`proj_comm_disjoint_region`.  We fold `UComm` through the ladder-control fold, the countdown recursion, and
the top `useq`. -/

/-- Local abbreviation for `uc_eval U_B` at ambient dim `(a+b)+t'`. -/
private noncomputable abbrev VB (a b t' : Nat) : Square ((a + b) + t') :=
  uc_eval (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t'))

/-- `UComm (VB …) (scCPhase jc (0+k) θ)` for `jc < a`.  `scCPhase = meas jc (embedU (Rz θ (0+k))) cskip`;
    the measure wire `jc < a` commutes (proj) and the `Rz θ (0+k)` leaf commutes (`pad_u`). -/
theorem uComm_scCPhase {a b t' : Nat} (jc k : Nat) (hjc : jc < a) (hk : k < a) (θ : ℝ) :
    UComm (VB a b t')
      (scCPhase jc (0 + k) θ : BaseCom ((a + b) + t')) := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · exact (proj_comm_disjoint_region jc hjc false).symm
  · exact (proj_comm_disjoint_region jc hjc true).symm
  · show VB a b t' * uc_eval (BaseUCom.Rz θ (0 + k) : BaseUCom ((a + b) + t')) = _
    show VB a b t' * pad_u ((a + b) + t') (0 + k) (rotation 0 0 θ) = _
    exact UB_comm_padA (0 + k) (by omega) (rotation 0 0 θ)

/-- `UComm` is preserved by the left-seeded `useq`-fold over a control list, given each element's `UComm`.
    (`Com.cskip` seed is `UComm`-`True`; each `useq` step conjoins.) -/
theorem uComm_foldl_useq {dim : Nat} (V : Square dim) (g : Nat → BaseCom dim) (l : List Nat)
    (hg : ∀ jc ∈ l, UComm V (g jc)) :
    UComm V (l.foldl (fun c jc => Com.useq c (g jc)) Com.cskip) := by
  have hseed : UComm V (Com.cskip : BaseCom dim) := trivial
  induction l using List.reverseRecOn with
  | nil => simpa using hseed
  | append_singleton l x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨ih (fun jc hjc => hg jc (by simp [hjc])), hg x (by simp)⟩

/-- `UComm (VB …) (scLadderAt … 0 a k)` for `k < a`.  The ladder is `(control fold of scCPhase) ; H (0+k)`;
    controls `jc ∈ [0+k+1, 0+a)` are `< a` (`uComm_scCPhase`), and the final `H (0+k)` is a `pad_u` leaf. -/
theorem uComm_scLadderAt {a b t' : Nat} (k : Nat) (hk : k < a) :
    UComm (VB a b t') (scLadderAt ((a + b) + t') 0 a k : BaseCom ((a + b) + t')) := by
  refine ⟨?_, ?_⟩
  · apply uComm_foldl_useq
    intro jc hjc
    rw [List.mem_range'] at hjc
    obtain ⟨i, hi, hje⟩ := hjc
    exact uComm_scCPhase jc k (by omega) hk (ladderAngleAt 0 k jc)
  · show VB a b t' * uc_eval (BaseUCom.H (0 + k) : BaseUCom ((a + b) + t')) = _
    show VB a b t' * pad_u ((a + b) + t') (0 + k) (rotation (Real.pi / 2) 0 Real.pi) = _
    exact UB_comm_padA (0 + k) (by omega) (rotation (Real.pi / 2) 0 Real.pi)

/-- `UComm (VB …) (scStageAt … 0 a k)` for `k < a`.  Stage = `scLadderAt ; measure (0+k)`; the ladder by
    `uComm_scLadderAt`, and the measured wire `0+k < a` by `proj_comm_disjoint_region`. -/
theorem uComm_scStageAt {a b t' : Nat} (k : Nat) (hk : k < a) :
    UComm (VB a b t') (scStageAt ((a + b) + t') 0 a k : BaseCom ((a + b) + t')) := by
  refine ⟨uComm_scLadderAt k hk, ?_, ?_, trivial, trivial⟩
  · exact (proj_comm_disjoint_region (0 + k) (by omega) false).symm
  · exact (proj_comm_disjoint_region (0 + k) (by omega) true).symm

/-- `UComm (VB …) (semiClassicalCountdownAt … 0 a kk)` for `kk ≤ a`.  Recursion over stages; each stage
    `scStageAt … 0 a k` with `k < kk ≤ a` by `uComm_scStageAt`. -/
theorem uComm_semiClassicalCountdownAt {a b t' : Nat} :
    ∀ kk, kk ≤ a →
      UComm (VB a b t') (semiClassicalCountdownAt ((a + b) + t') 0 a kk : BaseCom ((a + b) + t')) := by
  intro kk
  induction kk with
  | zero => intro _; exact trivial
  | succ k ih =>
    intro hk
    exact ⟨uComm_scStageAt k (by omega), ih (by omega)⟩

/-- **★★★ `UComm (uc_eval U_B) (scIQFTAt … 0 a)`.**  The top `useq`: the coherent bit-reversal prefix
    `embedU (map_qubits (·+0) (bit_reversal_swaps a))` by `UB_comm_regA0` (its source `bit_reversal_swaps a`
    is well-typed — it lives inside `IQFT a`), then the whole countdown by
    `uComm_semiClassicalCountdownAt`.  This is what `uComm_defers` consumes to defer `U_B` past register A. -/
theorem uComm_scIQFTAt_reg0 {a b t' : Nat} (ha : 0 < a)
    (hbrwt : UCom.WellTyped a (FormalRV.SQIRPort.bit_reversal_swaps a)) :
    UComm (VB a b t') (scIQFTAt ((a + b) + t') 0 a : BaseCom ((a + b) + t')) := by
  refine ⟨?_, uComm_semiClassicalCountdownAt a (le_refl a)⟩
  show VB a b t'
      * uc_eval (map_qubits (fun r => 0 + r)
          (FormalRV.SQIRPort.bit_reversal_swaps a : BaseUCom a) : BaseUCom ((a + b) + t')) = _
  exact UB_comm_regA0 (FormalRV.SQIRPort.bit_reversal_swaps a) hbrwt

/-! ### §16 — ROUND 4: DISCHARGING the obligation, and CLOSING the join. -/

/-- **★★★ THE OBLIGATION, DISCHARGED AS A THEOREM (`twoRegDeferral_holds`, TARGET 2).**  The register-B
    coherent unitary channel `embedU U_B` commutes past register A's WHOLE semi-classical circuit
    `scIQFTAt … 0 a` — including register A's MEASUREMENTS — because `U_B` (all wires `≥ a`) commutes with
    every register-A leaf (all wires `< a`).  Direct from `uComm_defers` fed `uComm_scIQFTAt_reg0`; the
    `c_eval (embedU U_B)` on both sides is unfolded to the conjugation `V · V†`.  This is exactly the
    channel-commutation `TwoRegDeferralObligation a b t` demands. -/
theorem twoRegDeferral_holds (a b t : Nat) (ha : 0 < a) : TwoRegDeferralObligation a b t := by
  intro σ
  show VB a b t * (BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a) σ) * (VB a b t).conjTranspose
      = BaseCom.c_eval (scIQFTAt ((a + b) + t) 0 a) (VB a b t * σ * (VB a b t).conjTranspose)
  exact uComm_defers (VB a b t) (scIQFTAt ((a + b) + t) 0 a)
    (uComm_scIQFTAt_reg0 ha (bit_reversal_swaps_well_typed a ha)) σ

/-- **★★★ THE JOIN, CLOSED (TARGET 3).**  With the deferral now a THEOREM, the two-register semi-classical
    IQFT `scTwoRegIQFT a b t` has the SAME computational-basis diagonal as the fully coherent
    `embedU (IQFT_a on [0,a)) ; embedU (IQFT_b on [a,a+b))` — i.e. the coherent two-register IQFT.  Direct
    from `scTwoRegIQFT_join_of_deferral` fed `twoRegDeferral_holds`. -/
theorem scTwoRegIQFT_join (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (σ : DensityMat ((a + b) + t)) (idx : Fin (2 ^ ((a + b) + t))) :
    (BaseCom.c_eval (scTwoRegIQFT a b t) σ) idx idx
      = (BaseCom.c_eval
          (Com.embedU (map_qubits (fun r => 0 + r) (IQFT a : BaseUCom a) : BaseUCom ((a + b) + t)))
          (BaseCom.c_eval
            (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))) σ))
          idx idx :=
  scTwoRegIQFT_join_of_deferral a b t ha hb (twoRegDeferral_holds a b t ha) σ idx

/-! ### §17 — ROUND 4: THE BORN MARGINAL (TARGET 4).

The coherent RHS of `scTwoRegIQFT_join` is `c_eval (embedU U_A) (c_eval (embedU U_B) σ) =
c_eval (embedU (U_B ; U_A)) σ` — a SINGLE coherent unitary `C := UCom.seq U_B U_A` (register B's IQFT then
register A's, on disjoint registers).  So `scTwoRegIQFT`'s diagonal equals the coherent
`embedU C`-diagonal ENTRYWISE (`scTwoRegIQFT_join`).  Summing that entrywise equality over any
partial-measurement fibre gives the Born-marginal equality: the semi-classical circuit's fibre-summed
diagonal Born marginal (on input density `ψψ†`) equals `prob_partial_meas` of the coherent two-register
IQFT run `uc_eval C · ψ` — via `prob_partial_meas_eq_embed_density_diagonal` on the RIGHT side. -/

open FormalRV.SQIRPort (prob_partial_meas partial_meas_index)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)

/-- The coherent register-B-then-register-A unitary `U_B ; U_A` (as a `BaseUCom`) — the genuine coherent
    two-register IQFT the join lands on. -/
noncomputable def coherentTwoRegU (a b t : Nat) : BaseUCom ((a + b) + t) :=
  UCom.seq
    (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))
    (map_qubits (fun r => 0 + r) (IQFT a : BaseUCom a) : BaseUCom ((a + b) + t))

/-- **★★ THE JOIN, AS A SINGLE COHERENT `embedU` DIAGONAL.**  `scTwoRegIQFT a b t`'s diagonal equals the
    coherent `embedU (coherentTwoRegU a b t)` diagonal, entrywise.  `scTwoRegIQFT_join` + folding the two
    `embedU`s into one via `BaseCom.c_equiv_useq_embedU_embedU`. -/
theorem scTwoRegIQFT_join_coherentU (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (σ : DensityMat ((a + b) + t)) (idx : Fin (2 ^ ((a + b) + t))) :
    (BaseCom.c_eval (scTwoRegIQFT a b t) σ) idx idx
      = (BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) σ) idx idx := by
  rw [scTwoRegIQFT_join a b t ha hb σ idx]
  rw [show BaseCom.c_eval
          (Com.embedU (map_qubits (fun r => 0 + r) (IQFT a : BaseUCom a) : BaseUCom ((a + b) + t)))
          (BaseCom.c_eval
            (Com.embedU (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))) σ)
        = BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) σ
      from congrFun
        (BaseCom.c_equiv_useq_embedU_embedU
          (map_qubits (fun r => a + r) (IQFT b : BaseUCom b) : BaseUCom ((a + b) + t))
          (map_qubits (fun r => 0 + r) (IQFT a : BaseUCom a) : BaseUCom ((a + b) + t))) σ]

/-- **The two-register semi-classical IQFT Born-marginal claim.**  There is a semi-classical circuit
    `scTwoReg := scTwoRegIQFT a b t` (register A's offset IQFT on `[0,a)` then register B's on `[a,a+b)`,
    MEASURING both control registers) whose fibre-summed diagonal Born marginal on the `(a+b)` control
    qubits, for the input pure state `ψ`, equals `prob_partial_meas` of the coherent two-register IQFT run
    `uc_eval (coherentTwoRegU a b t) · ψ`.  This removes the coherent multi-control QFT overhead (the
    control register is now measured/fed-forward) with NO change to the control-register Born statistics. -/
def SemiClassicalTwoRegIQFTBornMarginal (a b t : Nat) : Prop :=
  ∃ scTwoReg : BaseCom ((a + b) + t),
    ∀ (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
      (h_s_lt : s < 2 ^ (a + b)) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)),
      (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval scTwoReg (ψ * ψ.conjTranspose))
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)).re)
        = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
            (uc_eval (coherentTwoRegU a b t) * ψ)

/-- **★★★ THE BORN MARGINAL, WITNESSED (`scTwoRegIQFT` is the circuit).**  The fibre-summed diagonal of the
    literal semi-classical `scTwoRegIQFT a b t` equals — entrywise (`scTwoRegIQFT_join_coherentU`), hence
    after summation — the coherent-`embedU` fibre-sum, which `prob_partial_meas_eq_embed_density_diagonal`
    identifies with `prob_partial_meas` of the coherent two-register IQFT run.  So the control-register Born
    marginal of the (measured, feed-forward) semi-classical two-register IQFT matches the coherent one. -/
theorem semiClassicalTwoRegIQFT_bornMarginal_holds (a b t : Nat) (ha : 0 < a) (hb : 0 < b) :
    SemiClassicalTwoRegIQFTBornMarginal a b t := by
  refine ⟨scTwoRegIQFT a b t, ?_⟩
  intro ψ s h_s_lt h_dvd
  rw [show (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (scTwoRegIQFT a b t) (ψ * ψ.conjTranspose))
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)).re)
        = ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval (Com.embedU (coherentTwoRegU a b t)) (ψ * ψ.conjTranspose))
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)).re
      from Finset.sum_congr rfl (fun y _ => by
        rw [scTwoRegIQFT_join_coherentU a b t ha hb (ψ * ψ.conjTranspose)
          (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)])]
  exact (prob_partial_meas_eq_embed_density_diagonal (coherentTwoRegU a b t) ψ s h_s_lt h_dvd).symm

/-! ### §18 — ROUND 5: IDENTIFYING WITH THE REPO'S `liftedTwoRegQFT` (TARGETS 1–2).

The Round-4 Born marginal is stated against the agent-local `coherentTwoRegU a b t := U_B ; U_A` (register B's
offset IQFT then register A's).  The EH weld's QFT stage, however, is the repo's
`QFT.TwoRegisterQFT.liftedTwoRegQFT a b t = map_qubits id (twoRegQFT a b)`, with
`twoRegQFT a b = (map_qubits id (IQFT a)) ; (map_qubits (a+·) (IQFT b))` — i.e. register A's IQFT then register
B's, the OPPOSITE `seq` order, embedded then lifted over the `+t` target by the identity qubit map.

We prove `uc_eval (coherentTwoRegU a b t) = uc_eval (liftedTwoRegQFT a b t)` as a GENUINE matrix equality —
both sides really are `IQFT_a ⊗ IQFT_b ⊗ I_t`.  The identification threads three pieces, and NOTHING else:
  (i)   `map_qubits`-over-`seq` and `map_qubits_comp` (`map_qubits g ∘ map_qubits h = map_qubits (g∘h)`), which
        collapse the `+t` lift of `twoRegQFT` back onto the two register factors `U_A' := map_qubits id (IQFT a)`
        and `U_B := map_qubits (a+·) (IQFT b)` at ambient dim `(a+b)+t`;
  (ii)  `(fun q => q) = (fun r => 0 + r)` (`Nat.zero_add`), reconciling `liftedTwoRegQFT`'s `map_qubits id`
        register-A factor `U_A'` with `coherentTwoRegU`'s `map_qubits (0+·)` factor `U_A`;
  (iii) `UB_comm_regA0` (the ONLY nontrivial input) to perform the `U_A · U_B ↔ U_B · U_A` ORDER SWAP — `U_A`
        (all wires `< a`) commutes with `U_B` (all wires `≥ a`) because the two registers are disjoint.
No cast, no `decide`-over-non-defeq: `uc_eval_seq` turns each `seq` into an honest matrix product and the
commute is the genuine disjoint-register order swap. -/

/-- **`map_qubits` composition** (structural, local re-derivation of `CFS.map_qubits_comp`): remapping by `h`
    then `g` equals remapping by `g ∘ h`.  Dimension indices are phantom, so this is a plain induction on the
    `UCom` term. -/
theorem map_qubits_comp_local {U : Nat → Type} {d0 d1 d2 : Nat} (g h : Nat → Nat)
    (c : FormalRV.Framework.UCom U d0) :
    (map_qubits g (map_qubits h c : FormalRV.Framework.UCom U d1) : FormalRV.Framework.UCom U d2)
      = (map_qubits (fun q => g (h q)) c : FormalRV.Framework.UCom U d2) := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ => simp only [map_qubits, ih₁, ih₂]
  | app1 u n => rfl
  | app2 u m n => rfl
  | app3 u m n p => rfl

/-- **★★ TARGET 1: `coherentTwoRegU a b t` IS the repo's `liftedTwoRegQFT a b t`, as `uc_eval` matrices.**
    Both sides equal `IQFT_a ⊗ IQFT_b ⊗ I_t`.  Proven — NOT asserted: the `+t` lift of `twoRegQFT` collapses
    to the two register factors (`map_qubits`-over-`seq` + `map_qubits_comp_local`), `(0+·) = id` reconciles
    register A, and `UB_comm_regA0` performs the SOLE nontrivial step — the disjoint-register order swap
    `U_A · U_B = U_B · U_A`. -/
theorem coherentTwoRegU_eq_lifted (a b t : Nat) (ha : 0 < a) (hb : 0 < b) :
    uc_eval (coherentTwoRegU a b t)
      = uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t) := by
  -- Names for the two register factors at ambient dim `(a+b)+t`.
  set U_A : BaseUCom ((a + b) + t) :=
    map_qubits (fun r => 0 + r) (IQFT a : BaseUCom a) with hUA
  set U_B : BaseUCom ((a + b) + t) :=
    map_qubits (fun r => a + r) (IQFT b : BaseUCom b) with hUB
  -- LHS: `coherentTwoRegU = U_B ; U_A`, so `uc_eval = U_A_mat · U_B_mat`.
  have hLHS : uc_eval (coherentTwoRegU a b t) = uc_eval U_A * uc_eval U_B := by
    simp only [coherentTwoRegU, uc_eval_seq, hUA, hUB]
  -- RHS: unfold `liftedTwoRegQFT = map_qubits id (twoRegQFT a b)` and `twoRegQFT = (map id (IQFT a)) ; (map (a+·)(IQFT b))`.
  -- `map_qubits id` distributes over the `seq` (definitional), and `map_qubits_comp_local` collapses each
  -- doubly-mapped factor.
  have hRHS : uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t)
      = uc_eval U_B * uc_eval U_A := by
    show uc_eval (map_qubits (fun q => q)
        (FormalRV.QFT.TwoRegisterQFT.twoRegQFT a b) : BaseUCom ((a + b) + t)) = _
    -- `twoRegQFT a b = UCom.seq (map_qubits (fun q => q) (IQFT a)) (map_qubits (fun q => a + q) (IQFT b))`.
    show uc_eval (map_qubits (fun q => q)
          (UCom.seq
            (map_qubits (fun q => q) (IQFT a) : BaseUCom (a + b))
            (map_qubits (fun q => a + q) (IQFT b) : BaseUCom (a + b)))
          : BaseUCom ((a + b) + t)) = _
    -- `map_qubits id (seq c₁ c₂) = seq (map_qubits id c₁) (map_qubits id c₂)`  (definitional on `map_qubits`),
    -- then `uc_eval_seq`.
    show uc_eval
          (UCom.seq
            (map_qubits (fun q => q)
              (map_qubits (fun q => q) (IQFT a) : BaseUCom (a + b)) : BaseUCom ((a + b) + t))
            (map_qubits (fun q => q)
              (map_qubits (fun q => a + q) (IQFT b) : BaseUCom (a + b)) : BaseUCom ((a + b) + t)))
        = _
    rw [uc_eval_seq]
    -- Collapse the two doubly-mapped factors with `map_qubits_comp_local`.
    rw [map_qubits_comp_local (fun q => q) (fun q => q) (IQFT a)]
    rw [map_qubits_comp_local (fun q => q) (fun q => a + q) (IQFT b)]
    -- register B factor is now literally `U_B`; register A factor is `map_qubits (fun q => q) (IQFT a)`.
    -- Reconcile the register-A wire map `(fun q => q)` with `U_A`'s `(fun r => 0 + r)` via `zero_add`.
    have hA_fun : (fun q => (fun q => q) q) = (fun r : Nat => 0 + r) := by
      funext q; exact (Nat.zero_add q).symm
    -- register B: `(fun q => (fun q => a + q) q) = (fun r => a + r)`.
    have hB_fun : (fun q => (fun q => a + q) q) = (fun r : Nat => a + r) := rfl
    -- Now goal is `uc_eval U_B * uc_eval U_A = uc_eval U_B * uc_eval U_A`; `rw` closed it definitionally.
    rw [hA_fun, hB_fun]
  rw [hLHS, hRHS]
  -- The SOLE nontrivial step: the disjoint-register ORDER SWAP `U_A · U_B = U_B · U_A`, via `UB_comm_regA0`
  -- (register A `IQFT a` is well-typed on `a` wires, all `< a`; register B lives on wires `≥ a`).
  exact (UB_comm_regA0 (IQFT a) (FormalRV.SQIRPort.iqft_wellTyped a ha)).symm

/-- **★★ TARGET 2: THE BORN MARGINAL, RESTATED AGAINST THE REPO'S `liftedTwoRegQFT`.**  Identical to
    `SemiClassicalTwoRegIQFTBornMarginal` but with the coherent RHS run being the EXACT object the EH weld
    measures — `uc_eval (liftedTwoRegQFT a b t) · ψ`. -/
def SemiClassicalTwoRegIQFTBornMarginal_lifted (a b t : Nat) : Prop :=
  ∃ scTwoReg : BaseCom ((a + b) + t),
    ∀ (ψ : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) (s : Nat)
      (h_s_lt : s < 2 ^ (a + b)) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)),
      (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((BaseCom.c_eval scTwoReg (ψ * ψ.conjTranspose))
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)
              (partial_meas_index h_dvd ⟨s, h_s_lt⟩ y)).re)
        = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
            (uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t) * ψ)

/-- **★★★ TARGET 2, WITNESSED.**  The literal semi-classical `scTwoRegIQFT a b t`'s fibre-summed diagonal
    Born marginal on the `(a+b)` control qubits equals `prob_partial_meas` of the repo's coherent two-register
    IQFT run `uc_eval (liftedTwoRegQFT a b t) · ψ` — the exact object the closed EH measured-density weld
    measures.  Proven from the Round-4 witness `semiClassicalTwoRegIQFT_bornMarginal_holds` by rewriting the
    coherent run through the matrix identity `coherentTwoRegU_eq_lifted` (SAME `scTwoReg` witness). -/
theorem semiClassicalTwoRegIQFT_bornMarginal_lifted_holds (a b t : Nat) (ha : 0 < a) (hb : 0 < b) :
    SemiClassicalTwoRegIQFTBornMarginal_lifted a b t := by
  obtain ⟨scTwoReg, hwitness⟩ := semiClassicalTwoRegIQFT_bornMarginal_holds a b t ha hb
  refine ⟨scTwoReg, ?_⟩
  intro ψ s h_s_lt h_dvd
  rw [hwitness ψ s h_s_lt h_dvd, coherentTwoRegU_eq_lifted a b t ha hb]

end FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT

/-! ### §4 — Verifier gates -/
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_H_wire
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_crz_wire
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scLadderAt_coherent
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scStageAt_coherent
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_crzFold_H_At
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uc_eval_crzFoldUComAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uc_eval_coherentLadderAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scStageAt_carries_measFixed
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_coherentLadderAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_coherentCountdownAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.measure_defers_countdownAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.h2foldAt_aux
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.h2foldAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_controlled_Rz
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_H
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_ladder_loop_fold
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uc_eval_map_qubits_inverse_qft_phase_ladder
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uc_eval_map_qubits_countdown
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uc_eval_map_qubits_IQFT_decomp
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scIQFTAt_diag
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_outerB_coherent
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_join_of_deferral
-- Round 4: the obligation discharge + closed join.
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.is_fresh_map_qubits_add
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_disjoint_region
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_defers
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.UB_comm_padA
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.UB_comm_padctrlA
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.UB_comm_regA0
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_scCPhase
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_foldl_useq
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_scLadderAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_scStageAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_semiClassicalCountdownAt
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_scIQFTAt_reg0
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.twoRegDeferral_holds
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_join
-- Round 4: the Born marginal (Target 4).
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.scTwoRegIQFT_join_coherentU
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_holds
-- Round 5: identification with the repo's `liftedTwoRegQFT` (Targets 1–2).
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_comp_local
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentTwoRegU_eq_lifted
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds

/-! ### §5 — SLOT-IN NOTE: how Round 5 feeds the closed EH measured-density weld.

The EH measured-density success capstone `ehMul_from_zero_measured_density_success_BennettRev` measures the
control marginal of a coherent two-register IQFT run whose QFT stage is exactly
`uc_eval (map_qubits id (liftedTwoRegQFT a b eB)) · ψ`, with
  a  := prefixW (widthsOf (ℓ + m)) …   (register A width),
  b  := prefixW (widthsOf ℓ) …          (register B width),
  eB := eBaseDefaultVMul …              (the `+t` target/scratch width).
`semiClassicalTwoRegIQFT_bornMarginal_lifted_holds` states the semi-classical (measured, feed-forward)
circuit `scTwoRegIQFT a b eB`'s fibre-summed diagonal Born marginal EQUALS `prob_partial_meas` of
`uc_eval (liftedTwoRegQFT a b eB) · ψ` — the SAME object the weld measures.  So the multi-control coherent
QFT overhead can be dropped for a measured/fed-forward IQFT with NO change to the control-register Born
statistics, and the identity slots in LITERALLY (RHS is `liftedTwoRegQFT`, not the agent-local
`coherentTwoRegU`).  We do NOT re-open/modify the closed weld files — this is the documented connection. -/
#check @FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.semiClassicalTwoRegIQFT_bornMarginal_lifted_holds
#check @FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT
