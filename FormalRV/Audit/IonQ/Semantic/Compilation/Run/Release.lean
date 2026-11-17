import FormalRV.Descent.Passes.Ground.GroundRun
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Segments

/-!
# Runs made of releases

Most gadgets of the arithmetic measure only to release a wire: a Hadamard, a measurement into a
record, and a correction under the record that reads the record's tag.  Such a run reads two
tape positions a release, is live when every tag is its outcome, and multiplies the coefficient
by `√2/2` a release.  So its description depends on one number, the count `r` of releases.

* `relLive tape p r`, `relOut tape p`: the tapes on which `r` releases from the position `p`
  are live, and their outcomes; `relLive_add`, `seg_relOut_append`: releases one after the
  other, and their records on adjacent wires, are counted together.
* `Rel tape run s r f`: the run is `r` releases and ends in the word `f`; `Rel.bind`: one after
  the other.
* `SRel run s L r B f n`, `SRel.bind`: a run of `r` releases with a sign `(−1)^B`, as the wrap
  addition's; the signs of runs one after the other multiply (`B` is their XOR).
* `seg_absorb`: a register written, records written under it, and the register written again.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder

variable (tape : Nat → Bool)

/-- The tapes on which `r` releases from the position `p` are live: every tag is its outcome. -/
def relLive (p r : Nat) : Prop := ∀ k < r, tape (p + 2 * k + 1) = tape (p + 2 * k)

/-- The outcomes of the releases from the position `p`. -/
def relOut (p : Nat) : Nat → Bool := fun k ↦ tape (p + 2 * k)

/-- Releases one after the other. -/
theorem relLive_add (p r1 r2 : Nat) :
    relLive tape p (r1 + r2) ↔ relLive tape p r1 ∧ relLive tape (p + 2 * r1) r2 := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ h k (by omega), fun k hk ↦ ?_⟩
    have := h (r1 + k) (by omega)
    rw [show p + 2 * (r1 + k) = p + 2 * r1 + 2 * k by omega] at this
    exact this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hk1 : k < r1
    · exact h1 k hk1
    · have := h2 (k - r1) (by omega)
      rw [show p + 2 * r1 + 2 * (k - r1) = p + 2 * k by omega] at this
      exact this

/-- The records of releases one after the other, on adjacent wires. -/
theorem seg_relOut_append (cb r1 r2 p : Nat) (f : Word) :
    seg (cb + r1) r2 (relOut tape (p + 2 * r1)) (seg cb r1 (relOut tape p) f) =
      seg cb (r1 + r2) (relOut tape p) f := by
  funext u
  simp only [seg, relOut]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- A register written, records written under it, and the register written again. -/
theorem seg_absorb {b n cb r : Nat} {a a' o : Nat → Bool} {R : Word}
    (h : cb + r ≤ b ∨ b + n ≤ cb) :
    seg b n a (seg cb r o (seg b n a' R)) = seg b n a (seg cb r o R) := by
  rw [seg_comm h, seg_idem]

/-- **A run of `r` releases** from the state `s`, ending in the word `f`: live when every tag
is its outcome, the coefficient `(√2/2)^r`, two tape positions a release. -/
def Rel (run : WRun) (s : WState) (r : Nat) (f : Word) : Prop :=
  run.Is s (relLive tape s.pos r) ((Real.sqrt 2 / 2 : ℂ) ^ r) f (2 * r)

/-- **Runs of releases one after the other.** -/
theorem Rel.bind {run : WRun} {s : WState} {r1 r2 : Nat} {f1 f2 : Word} {e : WState → WRun}
    (h1 : Rel tape run s r1 f1)
    (h2 : Rel tape (e ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ r1, f1, none, s.pos + 2 * r1⟩)
      ⟨s.coef * (Real.sqrt 2 / 2 : ℂ) ^ r1, f1, none, s.pos + 2 * r1⟩ r2 f2) :
    Rel tape (run.bind e) s (r1 + r2) f2 :=
  (WRun.Is.bind h1 (fun _ ↦ h2)).congr (relLive_add tape s.pos r1 r2).symm
    (fun _ ↦ (pow_add _ _ _).symm) (fun _ ↦ rfl) (by omega)

/-- **A run of `r` releases with a sign**: live on `L`, the coefficient `(√2/2)^r·(−1)^B`, the
word `f`, `n` tape positions.  The gadgets that repair a released carry by a truncated
comparison leave such a sign; `B` is clear when the comparison is the carry. -/
def SRel (run : WRun) (s : WState) (L : Prop) (r : Nat) (B : Bool) (f : Word) (n : Nat) : Prop :=
  run.Is s L ((Real.sqrt 2 / 2 : ℂ) ^ r * sgn B) f n

/-- **Signed runs one after the other**: the counts add, the signs multiply. -/
theorem SRel.bind {run : WRun} {s : WState} {L1 L2 : Prop} {r1 r2 : Nat} {B1 B2 : Bool}
    {f1 f2 : Word} {n1 n2 : Nat} {e : WState → WRun} (h1 : SRel run s L1 r1 B1 f1 n1)
    (h2 : L1 → SRel (e ⟨s.coef * ((Real.sqrt 2 / 2 : ℂ) ^ r1 * sgn B1), f1, none, s.pos + n1⟩)
      ⟨s.coef * ((Real.sqrt 2 / 2 : ℂ) ^ r1 * sgn B1), f1, none, s.pos + n1⟩ L2 r2 B2 f2 n2) :
    SRel (run.bind e) s (L1 ∧ L2) (r1 + r2) (xor B1 B2) f2 (n1 + n2) :=
  (WRun.Is.bind h1 h2).congr Iff.rfl
    (fun _ ↦ by
      rw [pow_add, ← sgn_mul]
      ring)
    (fun _ ↦ rfl) rfl

/-- A run of releases is a signed run with no sign. -/
theorem Rel.srel {run : WRun} {s : WState} {r : Nat} {f : Word} (h : Rel tape run s r f) :
    SRel run s (relLive tape s.pos r) r false f (2 * r) :=
  WRun.Is.congr h Iff.rfl (fun _ ↦ by simp [sgn]) (fun _ ↦ rfl) rfl

#verify_clean relLive_add
#verify_clean SRel.bind
#verify_clean Rel.srel
#verify_clean seg_relOut_append
#verify_clean Rel.bind

end FormalRV.Audit.IonQ.Compilation.Run
