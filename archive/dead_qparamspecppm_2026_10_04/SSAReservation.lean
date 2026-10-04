import FormalRV.QParamSpecPPM.ResourceUsage
import Mathlib.Data.List.Nodup

/-! SSA obligations for the addresses written in actual resolved, scoped PPM syntax.
The namespaces are separate. Reading a classical bit more than once is permitted; preparing
an ancilla or writing an outcome twice is not. Conditional reservations include skipped bodies
and both parameter branches, just as the resource allocator does. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SSAReservation

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang

inductive Register where | anc | m | c
  deriving DecidableEq

def destination (r : Register) : QParamPPMAST → Option GExpr
  | .prepMagic _ a => if r = .anc then some a else none
  | .meas _ c => if r = .c then some c else none
  | .measP _ dst =>
      if (r = .m ∧ dst.reg = .m) ∨ (r = .c ∧ dst.reg = .c) then some dst.idx else none
  | _ => none

/-- This is the emitted VM namespace width, excluding the interpreter's private reset bits. -/
def width (r : Register) : QParamPPMAST → GExpr
  | .app a b | .ite _ a b => .add (width r a) (width r b)
  | .cond _ b | .embed _ b => width r b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      .mul (.sub hi lo) (ToCirc.recordPitch v hi (width r b))
  | .forRangeDown v hi b => .mul hi (ToCirc.recordPitch v hi (width r b))
  | p => .lit (if (destination r p).isSome then 1 else 0)

/-- Dynamic write occurrences from the real instructions, in reserved traversal order. -/
def writes (r : Register) (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → List Nat
  | .app a b | .ite _ a b => writes r env ae a ++ writes r env ae b
  | .cond _ b | .embed _ b => writes r env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env ae - lo.eval env ae)).flatMap
        (fun k ↦ writes r ((v, lo.eval env ae + k) :: env) ae b)
  | .forRangeDown v hi b => (List.range (hi.eval env ae)).reverse.flatMap
      (fun k ↦ writes r ((v, k) :: env) ae b)
  | p => ((destination r p).map (GExpr.eval env ae)).toList

/-- Generated arithmetic checks. Each loop checks its actual per-trip width against the
existing symbolic pitch. No premise asserts the desired global `Nodup` conclusion. -/
def conditions (r : Register) (env : VarEnv) (ae : ArrEnv) (base : Nat) :
    QParamPPMAST → Prop
  | .app a b | .ite _ a b => conditions r env ae base a ∧
      conditions r env ae (base + (width r a).eval env ae) b
  | .cond _ b | .embed _ b => conditions r env ae base b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      let pitch := (ToCirc.recordPitch v hi (width r b)).eval env ae
      ∀ k < hi.eval env ae - lo.eval env ae,
        (width r b).eval ((v, lo.eval env ae + k) :: env) ae ≤ pitch ∧
        conditions r ((v, lo.eval env ae + k) :: env) ae (base + k * pitch) b
  | .forRangeDown v hi b =>
      let pitch := (ToCirc.recordPitch v hi (width r b)).eval env ae
      ∀ k < hi.eval env ae,
        (width r b).eval ((v, k) :: env) ae ≤ pitch ∧
        conditions r ((v, k) :: env) ae (base + k * pitch) b
  | p => ∀ d, destination r p = some d → d.eval env ae = base

def Within (base size : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, base ≤ x ∧ x < base + size

private theorem Within.append {base a b : Nat} {xs ys : List Nat}
    (hx : Within base a xs) (hy : Within (base+a) b ys) :
    Within base (a+b) (xs ++ ys) := by
  refine ⟨List.nodup_append'.mpr ⟨hx.1, hy.1, ?_⟩, ?_⟩
  · intro x hxx hxy
    have hp := hx.2 x hxx
    have hq := hy.2 x hxy
    omega
  · intro x h
    rcases List.mem_append.mp h with h | h
    · have hp := hx.2 x h; omega
    · have hp := hy.2 x h; omega

private theorem Within.weaken {base a b : Nat} {xs : List Nat}
    (h : Within base a xs) (hab : a ≤ b) : Within base b xs :=
  ⟨h.1, fun x hx ↦ ⟨(h.2 x hx).1, (h.2 x hx).2.trans_le (by omega)⟩⟩

private theorem Within.iterations (base pitch n : Nat) (order : List Nat)
    (unique : order.Nodup) (bound : ∀ k ∈ order, k < n) (body : Nat → List Nat)
    (h : ∀ k ∈ order, Within (base + k*pitch) pitch (body k)) :
    Within base (n*pitch) (order.flatMap body) := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun k hk ↦ (h k hk).1, ?_⟩, ?_⟩
  · apply unique.imp_of_mem
    intro i j hi hj hij x hxi hxj
    have hp := (h i hi).2 x hxi
    have hq := (h j hj).2 x hxj
    rcases lt_or_gt_of_ne hij with before | after
    · have hm := Nat.mul_le_mul_right pitch (show i+1 ≤ j by omega)
      nlinarith
    · have hm := Nat.mul_le_mul_right pitch (show j+1 ≤ i by omega)
      nlinarith
  · intro x hx
    obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
    have hp := (h k hk).2 x hx
    have hm := Nat.mul_le_mul_right pitch (show k+1 ≤ n from bound k hk)
    constructor <;> nlinarith

private theorem leaf_sound (r : Register) (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (base : Nat) (h : ∀ d, destination r p = some d → d.eval env ae = base) :
    Within base (if (destination r p).isSome then 1 else 0)
      (((destination r p).map (GExpr.eval env ae)).toList) := by
  cases hd : destination r p with
  | none => simp [Within]
  | some d => simp [Within, h d hd]

/-- Discharge the generated local address equations once to obtain global dynamic SSA and
namespace bounds, for arbitrary nesting and both ascending and descending execution order. -/
theorem conditions_sound (r : Register) (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (base : Nat) (h : conditions r env ae base p) :
    Within base ((width r p).eval env ae) (writes r env ae p) := by
  induction p generalizing env base with
  | app a b iha ihb | ite guard a b iha ihb =>
    exact (iha env base h.1).append (ihb env _ h.2)
  | cond guard b ih | embed off b ih => exact ih env base h
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
    apply Within.iterations base _ _ _ List.nodup_range
      (fun k hk ↦ List.mem_range.mp hk)
    intro k hk
    have hh := h k (List.mem_range.mp hk)
    exact (ih _ _ hh.2).weaken hh.1
  | forRangeDown v hi b ih =>
    apply Within.iterations base _ _ _ (List.nodup_reverse.mpr List.nodup_range)
      (fun k hk ↦ List.mem_range.mp (List.mem_reverse.mp hk))
    intro k hk
    have hh := h k (List.mem_range.mp (List.mem_reverse.mp hk))
    exact (ih _ _ hh.2).weaken hh.1
  | _ => exact leaf_sound r _ env ae base h

/-- A supported body, admitted at origin zero, obeys the VM convention in each namespace.
This checks written identities; definite assignment of reads is an additional obligation. -/
def Verified (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv) : Prop :=
  ResourceUsage.supported p = true ∧ ∀ r, conditions r env ae 0 p

theorem Verified.ssa {p : QParamPPMAST} {env : VarEnv} {ae : ArrEnv}
    (h : Verified p env ae) (r : Register) :
    (writes r env ae p).Nodup ∧ ∀ x ∈ writes r env ae p, x < (width r p).eval env ae := by
  have hs := conditions_sound r p env ae 0 (h.2 r)
  exact ⟨hs.1, fun x hx ↦ by simpa using (hs.2 x hx).2⟩

#verify_clean conditions_sound
#verify_clean Verified.ssa

/-- Compose adjacent reserved intervals, reusing the reservation proof's list invariant. -/
theorem within_append {base a b : Nat} {xs ys : List Nat}
    (hx : Within base a xs) (hy : Within (base+a) b ys) :
    Within base (a+b) (xs ++ ys) := hx.append hy

/-- Increase a reservation without changing its actual writes. -/
theorem within_weaken {base a b : Nat} {xs : List Nat}
    (h : Within base a xs) (hab : a ≤ b) : Within base b xs := h.weaken hab

/-- Disjoint per-iteration reservations work in any duplicate-free traversal order. -/
theorem within_iterations (base pitch n : Nat) (order : List Nat)
    (unique : order.Nodup) (bound : ∀ k ∈ order, k < n) (body : Nat → List Nat)
    (h : ∀ k ∈ order, Within (base+k*pitch) pitch (body k)) :
    Within base (n*pitch) (order.flatMap body) :=
  Within.iterations base pitch n order unique bound body h

#verify_clean within_append
#verify_clean within_weaken
#verify_clean within_iterations

end FormalRV.QParamSpecPPM.SSAReservation
