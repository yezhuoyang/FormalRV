import FormalRV.QParamPPM.ClosedBranchScoping
import FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax

/-! Cut a saved right-associated instruction spine at a retained call. The prefix is checked
by the existing scoper, including its incoming and outgoing maps. Replacing its terminal nop
with a certified suffix does not reallocate the prefix or change its state transitions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedScopeSpine

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls

def plug (xs : List QParamPPMAST) (tail : QParamPPMAST) : QParamPPMAST := xs.foldr .app tail

theorem extend (gs : PPMGadgetEnv) (fuel : Nat) (xs : List QParamPPMAST)
    (base mid last : GExpr) (am middle finalMap : AMap)
    (prefixOut tail tailOut : QParamPPMAST)
    (hp : ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am (plug xs .nop) =
      some (prefixOut,mid,middle))
    (ht : ClosedBranchScoping.inlineAt gs fuel mid middle tail =
      some (tailOut,last,finalMap)) :
    ∃ out, ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am (plug xs tail) =
      some (out,last,finalMap) := by
  induction xs generalizing base am prefixOut with
  | nil =>
      cases fuel with
      | zero => simp [ClosedBranchScoping.inlineAt, plug] at hp
      | succ fuel =>
        have he : (QParamPPMAST.nop,base,am) = (prefixOut,mid,middle) := Option.some.inj hp
        cases he
        exact ⟨tailOut, ht⟩
  | cons x xs ih =>
      rw [List.length_cons, ← Nat.add_assoc, plug, List.foldr_cons,
        ClosedBranchScoping.inlineAt] at hp
      change (do
        let (a, next, map) ← ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am x
        let (b, last, finalMap) ← ClosedBranchScoping.inlineAt gs (fuel+xs.length)
          next map (plug xs .nop)
        pure (.app a b,last,finalMap)) = some (prefixOut,mid,middle) at hp
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
      obtain ⟨⟨a,next,map⟩, ha, ⟨⟨b,last',map'⟩, hb, he⟩⟩ := hp
      cases he
      obtain ⟨out, ho⟩ := ih next map b hb
      refine ⟨.app a out, ?_⟩
      simpa only [List.length_cons, ← Nat.add_assoc, plug, List.foldr_cons] using
        ClosedBranchScoping.app gs (fuel+xs.length) base next last am map finalMap x
          (plug xs tail) a out ha ho

theorem closed_free (e : GExpr) (h : closedE e = true) : e.freeVars [] = [] := by
  induction e with
  | lit n => rfl
  | var v | idx name i | recBand lo hi st => simp [closedE] at h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
    | mod a b iha ihb | pow a b iha ihb =>
      simp only [closedE, Bool.and_eq_true] at h
      simp only [FormalRV.Symbolic.NExpr.freeVars, iha h.1, ihb h.2, List.nil_append]
  | ifLt a b x y iha ihb ihx ihy =>
      simp only [closedE, Bool.and_eq_true] at h
      simp only [FormalRV.Symbolic.NExpr.freeVars, iha h.1.1.1, ihb h.1.1.2, ihx h.1.2, ihy h.2,
        List.nil_append]

theorem add_closed (a b : GExpr) (ha : closedE a = true) (hb : closedE b = true) :
    closedE (addIndex a b) = true := by
  unfold addIndex
  split <;> simp_all [closedE]

theorem mul_closed (a b : GExpr) (ha : closedE a = true) (hb : closedE b = true) :
    closedE (mulIndex a b) = true := by
  unfold mulIndex
  split <;> simp_all [closedE]

def advance (base : GExpr) : Nat → GExpr
  | 0 => base
  | n+1 => ScopedPrimitiveSyntax.next (advance base n)

theorem advance_closed (base : GExpr) (n : Nat) (h : closedE base = true) :
    closedE (advance base n) = true := by
  induction n with
  | zero => exact h
  | succ n ih => exact add_closed _ (.lit 1) ih rfl

theorem advance_eval (base : GExpr) (n : Nat) (env : VarEnv) (ae : ArrEnv) :
    (advance base n).eval env ae = base.eval env ae+n := by
  induction n with
  | zero => simp [advance]
  | succ n ih => simp only [advance, ScopedPrimitiveSyntax.next_eval, ih, Nat.add_assoc]

#verify_clean extend
#verify_clean closed_free
#verify_clean add_closed
#verify_clean mul_closed
#verify_clean advance_closed
#verify_clean advance_eval

end FormalRV.QParamSpecPPM.ClosedScopeSpine
