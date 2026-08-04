/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadPrototypeIdentification
  ══════════════════════════════════════════════════════════════════════
  ★★★★★ **THE MISSING IDENTIFICATION — the frozen read stage IS the prototype's stage, relabelled.**

  `Seam/ReadFrameTransport` proves the frozen `gExpWindowRead` body's channel is a fold of
  `ladderStageRecAt`, and that `ladderStageRecAt` specialises to `recycledLadderStageRec` **at wire 0
  with the prototype's own index set**.  An audit correctly objected that this leaves the real
  question open:

  > "NO theorem relates the transported object to `recycledLadderStageRec` at the frozen program's
  >  parameters" — the target was generalised until it matched the program, rather than the program
  >  being matched to the prototype.

  This module closes that.  The two obstacles were (a) the prototype hard-codes the recycled wire as
  `0` while the program uses `expWire + i`, and (b) the prototype folds over `List.range' (k+1) (w−k−1)`
  while `toBaseCom` emits a `List.range` fold.  Both are now discharged:

    §1  **WIRE RELABELLING.**  `FormalRV.Shor.ShiftBaseCom.shiftCom M` relabels every wire `q ↦ M + q`
        (`ShiftBaseComCore.lean:44-48`).  §1 shows `scCPhase`, `recordResetBody`, the ladder fold and
        hence `ladderStageRecAt` are all EQUIVARIANT under it.
    §2  **INDEX FRAME.**  `ladderStageRecAt_reindex` converts the prototype's `List.range'` fold into
        `toBaseCom`'s `List.range` frame.  ⚠ This is where `ReadFrameTransport.foldl_range'_eq_foldl_range`
        — the R2(a) lemma the audit correctly flagged as PROVED BUT UNUSED — finally does work.
    §3  ★★★★★ **THE IDENTIFICATION.**  `readStageAt_eq_shift_of_prototype`: the frozen program's read
        stage EQUALS `shiftCom M` of `recycledLadderStageRec` at explicit prototype parameters.
    §4  The parameters are not hypothetical — `prototype_parameters_exist` constructs them, under the
        one genuine side condition that the record band sits above the recycled wire.

  ⚠ SCOPE.  This is a SYNTACTIC identity between `BaseCom`s (hence a channel identity).  It does not
  by itself discharge `ReadMatchesPrototype`, which is a statement about BAND MARGINALS of two
  different-dimension objects under a relabelling `σ`; and it does not address R2(b), the stage ORDER
  (program ascending vs prototype countdown).  It removes the specific gap the audit named.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.ReadFrameTransport
import FormalRV.Core.ShiftBaseComCore
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto

open FormalRV.Framework
open FormalRV.Shor.ShiftBaseCom (shiftCom shiftUCom)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody)
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone (recycledLadderStageRec)
open FormalRV.Shor.ProgramAdapters.GE2021SeamReadTransport
  (ladderStageRecAt readStageAt blockBase foldl_range'_eq_foldl_range
   ladderStageRecAt_zero_eq_prototype)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE WIRE RELABELLING IS A CONGRUENCE -/

/-- `scCPhase` shifts wire-wise. -/
theorem shiftCom_scCPhase (M : Nat) {d : Nat} (c t : Nat) (θ : ℝ) :
    shiftCom M (scCPhase (dim := d) c t θ) = scCPhase (M + c) (M + t) θ := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.shiftCom_scCPhase

/-- `recordResetBody` shifts wire-wise — both the control and the record wire. -/
theorem shiftCom_recordResetBody (M : Nat) {d : Nat} (c r : Nat) :
    shiftCom M (recordResetBody (dim := d) c r) = recordResetBody (M + c) (M + r) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.shiftCom_recordResetBody

/-- A `useq` left fold shifts cell-wise. -/
theorem shiftCom_foldl (M : Nat) {d : Nat} (g : Nat → BaseCom d) (l : List Nat) :
    ∀ acc : BaseCom d,
      shiftCom M (l.foldl (fun c j => Com.useq c (g j)) acc)
        = l.foldl (fun c j => Com.useq c (shiftCom M (g j))) (shiftCom M acc) := by
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih => intro acc; exact ih (Com.useq acc (g x))

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.shiftCom_foldl

/-- **★★★★ `ladderStageRecAt` IS EQUIVARIANT UNDER WIRE RELABELLING.**

Shifting every wire by `M` sends the stage at `q` with controls `ctl` and record `rec` to the stage
at `M + q` with controls `M + ctl ·` and record `M + rec`.  The angles are untouched — they are data,
not wires. -/
theorem ladderStageRecAt_shift (M : Nat) {d : Nat} (q : Nat) (js : List Nat) (ctl : Nat → Nat)
    (ang : Nat → ℝ) (rec : Nat) :
    shiftCom M (ladderStageRecAt (dim := d) q js ctl ang rec)
      = ladderStageRecAt (M + q) js (fun j => M + ctl j) ang (M + rec) := by
  show Com.useq (shiftCom M (js.foldl (fun c j => Com.useq c (scCPhase (ctl j) q (ang j)))
          Com.cskip)) _ = _
  rw [shiftCom_foldl]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.ladderStageRecAt_shift

/-! ## §2. THE INDEX FRAME — WHERE R2(a) FINALLY DOES WORK -/

/-- **The prototype's `List.range'` ladder, in `toBaseCom`'s `List.range` frame.**

⚠ A consumer of `ReadFrameTransport.foldl_range'_eq_foldl_range`.  An earlier version of this
docstring said "the first and only consumer"; that was FALSE —
`ReadFrameTransport.recycledLadderFold_range_frame` consumes it too, and predates this module.

⚠⚠ AND THIS CHAIN IS CURRENTLY AN ORPHAN.  `readStageAt_is_shifted_prototype` has NO consumer:
`Seam/ReadComposition` — the module that actually composes toward the Born statistic — does not
import this file.  Proved ≠ load-bearing; recorded so nobody reads §3 as wired-in. -/
theorem ladderStageRecAt_reindex {d : Nat} (q lo n : Nat) (ctl : Nat → Nat) (ang : Nat → ℝ)
    (rec : Nat) :
    ladderStageRecAt (dim := d) q (List.range' lo n) ctl ang rec
      = ladderStageRecAt q (List.range n) (fun j => ctl (lo + j)) (fun j => ang (lo + j)) rec := by
  show Com.useq ((List.range' lo n).foldl _ Com.cskip) _ = _
  rw [foldl_range'_eq_foldl_range
        (fun c j => Com.useq c (scCPhase (ctl j) q (ang j))) Com.cskip lo n]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.ladderStageRecAt_reindex

/-- The prototype's stage, shifted and reindexed — a `List.range` fold at wire `M`. -/
theorem prototype_shifted (M : Nat) {d : Nat} (w k : Nat) (ang : Nat → Nat → ℝ)
    (rec : Nat → Nat) :
    shiftCom M (recycledLadderStageRec (dim := d) w k ang rec)
      = ladderStageRecAt (M + 0) (List.range (w - (k + 1)))
          (fun j => M + rec (k + 1 + j)) (fun j => ang k (k + 1 + j)) (M + rec k) := by
  rw [← ladderStageRecAt_zero_eq_prototype w k ang rec, ladderStageRecAt_shift,
      ladderStageRecAt_reindex]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.prototype_shifted

/-! ## §3. ★★★★★ THE IDENTIFICATION -/

/-- **★★★★★ THE FROZEN READ STAGE IS THE PROTOTYPE'S STAGE, RELABELLED.**

`readStageAt` — the object `ReadFrameTransport.frozenReadBody_c_eval_eq_stageFold` transports the
frozen `gExpWindowRead` body onto — is literally `shiftCom M` applied to
`RecycledLadderCapstone.recycledLadderStageRec`, at the prototype parameters

    w := (m·wExp + i − blockBase) + 1 ,   k := 0 ,   ang := angP ,   rec := recP .

The hypotheses say exactly what the prototype parameters must satisfy: the recycled wire is `M`, the
ladder controls are the program's record wires, the record target is the program's, and the angles
are the program's.  §4 shows such `recP`, `angP` exist. -/
theorem readStageAt_eq_shift_of_prototype (M d off wExp expWire recBase m nA i : Nat)
    (recP : Nat → Nat) (angP : Nat → Nat → ℝ)
    (hM : M = off + (expWire + i))
    (hrec : ∀ j, M + recP (0 + 1 + j) = off + (recBase + (blockBase wExp m nA + j)))
    (hrec0 : M + recP 0 = off + (recBase + m * wExp + i))
    (hang : ∀ j, angP 0 (0 + 1 + j)
      = -(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + j)))) :
    readStageAt (M + d) off wExp expWire recBase m nA i
      = shiftCom M (recycledLadderStageRec (dim := d)
          ((m * wExp + i - blockBase wExp m nA) + 1) 0 angP recP) := by
  subst hM
  rw [prototype_shifted]
  have hlen : (m * wExp + i - blockBase wExp m nA) + 1 - (0 + 1)
      = m * wExp + i - blockBase wExp m nA := by omega
  have hctl : (fun j => off + (expWire + i) + recP (0 + 1 + j))
      = (fun k => off + (recBase + (blockBase wExp m nA + k))) := funext hrec
  have hangeq : (fun j => angP 0 (0 + 1 + j))
      = (fun k => -(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + k)))) := funext hang
  rw [hlen, hctl, hangeq, hrec0]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.readStageAt_eq_shift_of_prototype

/-! ## §4. THE PARAMETERS ARE CONSTRUCTIBLE -/

/-- **★★★★ THE PROTOTYPE PARAMETERS EXIST**, under the one genuine side condition: the record band
    sits at or above the recycled wire `M = off + (expWire + i)`.

That condition is a fact about the frozen program's wire layout (the record band `recBase + …` is
allocated above the exponent band `expWire + …`), stated as a hypothesis rather than assumed. -/
theorem prototype_parameters_exist (M off wExp expWire recBase m nA i : Nat)
    (hM : M = off + (expWire + i))
    (hband : ∀ j, M ≤ off + (recBase + (blockBase wExp m nA + j)))
    (hband0 : M ≤ off + (recBase + m * wExp + i)) :
    ∃ (recP : Nat → Nat) (angP : Nat → Nat → ℝ),
      (∀ j, M + recP (0 + 1 + j) = off + (recBase + (blockBase wExp m nA + j)))
        ∧ M + recP 0 = off + (recBase + m * wExp + i)
        ∧ (∀ j, angP 0 (0 + 1 + j)
            = -(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + j)))) := by
  refine ⟨fun jc => if jc = 0 then (off + (recBase + m * wExp + i)) - M
                    else (off + (recBase + (blockBase wExp m nA + (jc - 1)))) - M,
          fun _ jc => -(Real.pi / (2 : ℝ) ^ (m * wExp + i - (blockBase wExp m nA + (jc - 1)))),
          ?_, ?_, ?_⟩
  · intro j
    dsimp only
    have hne : ¬ (0 + 1 + j = 0) := by omega
    have hsub : 0 + 1 + j - 1 = j := by omega
    rw [if_neg hne, hsub]
    have := hband j
    omega
  · show M + ((off + (recBase + m * wExp + i)) - M) = off + (recBase + m * wExp + i)
    omega
  · intro j
    dsimp only
    have hsub : 0 + 1 + j - 1 = j := by omega
    rw [hsub]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.prototype_parameters_exist

/-- **★★★★★ THE IDENTIFICATION, UNCONDITIONAL ON THE PARAMETERS.**

Combining §3 and §4: given only the wire-layout side condition, the frozen program's read stage IS a
wire-relabelled `recycledLadderStageRec`.  No prototype parameters need to be supplied by the caller. -/
theorem readStageAt_is_shifted_prototype (M d off wExp expWire recBase m nA i : Nat)
    (hM : M = off + (expWire + i))
    (hband : ∀ j, M ≤ off + (recBase + (blockBase wExp m nA + j)))
    (hband0 : M ≤ off + (recBase + m * wExp + i)) :
    ∃ (angP : Nat → Nat → ℝ) (recP : Nat → Nat),
      readStageAt (M + d) off wExp expWire recBase m nA i
        = shiftCom M (recycledLadderStageRec (dim := d)
            ((m * wExp + i - blockBase wExp m nA) + 1) 0 angP recP) := by
  obtain ⟨recP, angP, hrec, hrec0, hang⟩ :=
    prototype_parameters_exist M off wExp expWire recBase m nA i hM hband hband0
  exact ⟨angP, recP,
    readStageAt_eq_shift_of_prototype M d off wExp expWire recBase m nA i recP angP
      hM hrec hrec0 hang⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.readStageAt_is_shifted_prototype

/-- ⚠ **THE SIDE CONDITION IS REAL, NOT DECORATIVE.**  If the record band sat BELOW the recycled
    wire, `M + recP j` could not reach the record wire at all (Nat truncation), so the identification
    would fail.  This exhibits the arithmetic that makes `hband` load-bearing rather than cosmetic. -/
theorem band_condition_is_load_bearing (M X : Nat) (h : ¬ M ≤ X) : M + (X - M) ≠ X := by omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto.band_condition_is_load_bearing

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamReadProto
