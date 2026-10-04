import FormalRV.QParamSpecPPM.Allocator.AllocatorStructure
import FormalRV.QParamPPM.Synthesis

/-!
# Exact channel representations through the existing stateful allocator

The record-slot cursor and classical binding map are threaded through sequences. An exact
channel equality accommodates the emitter's removal of `nop` and different sequence
association. It is never an approximation premise. Synthesis and call inlining below are the
existing adapters, with their actual fuel decrement at each structural node.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.AllocatorStructure

/-- Fixed physical regions and the current data placement, using the allocator's expressions. -/
structure Placement where
  ancBase : GExpr
  mBase : GExpr
  measAnc : GExpr
  dataOff : GExpr

/-- The actual allocator's two changing pieces of state. -/
structure Cursor where
  base : GExpr
  cmap : CMap

/-- An exact representation of the allocated command's channel by `C`. No interpreter is
introduced: the witness passes through `allocCircAt`, `toBaseCom`, and `c_eval`. -/
def AllocatedAs (cfg : Placement) (before after : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (p : QParamPPMAST) (C : BaseCom dim) : Prop :=
  ∃ (c : Circ) (actual : BaseCom dim),
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap p =
      some (c, after.base, after.cmap) ∧
    c.toBaseCom aenv dim env 0 = some actual ∧
    ∀ ρ, c_eval actual ρ = c_eval C ρ

/-- Allocating no instruction changes neither the cursor nor the binding map. -/
theorem AllocatedAs.nop (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) : AllocatedAs cfg st st aenv dim env .nop Com.cskip :=
  ⟨.skip, Com.cskip, rfl, rfl, fun _ => rfl⟩

/-- Ordinary sequence passes the first allocation's exact output state to the second. -/
theorem AllocatedAs.app {cfg : Placement} {s₀ s₁ s₂ : Cursor} {aenv : ArrEnv}
    {dim : Nat} {env : VarEnv} {a b : QParamPPMAST} {Ca Cb : BaseCom dim}
    (ha : AllocatedAs cfg s₀ s₁ aenv dim env a Ca)
    (hb : AllocatedAs cfg s₁ s₂ aenv dim env b Cb) :
    AllocatedAs cfg s₀ s₂ aenv dim env (.app a b) (Com.useq Ca Cb) := by
  obtain ⟨ca, A, hallocA, hA, heA⟩ := ha
  obtain ⟨cb, B, hallocB, hB, heB⟩ := hb
  refine ⟨.seq ca cb, Com.useq A B, ?_, ?_, ?_⟩
  · exact alloc_app_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ hallocA hallocB
  · simp only [Circ.toBaseCom, hA, hB]
  · intro ρ
    simp only [c_eval_useq, heA, heB]

/-- A represented `nop` is an identity channel and cannot advance the allocation state. -/
theorem AllocatedAs.nop_inv {cfg : Placement} {before after : Cursor} {aenv : ArrEnv}
    {dim : Nat} {env : VarEnv} {C : BaseCom dim}
    (h : AllocatedAs cfg before after aenv dim env .nop C) :
    before = after ∧ ∀ ρ, c_eval C ρ = ρ := by
  obtain ⟨c, actual, ha, hd, he⟩ := h
  simp only [allocCircAt, Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, hb, hm⟩ := ha
  have hs : before = after := by cases before; cases after; simp_all
  cases hd
  exact ⟨hs, fun ρ => (he ρ).symm⟩

/-- Exact command normalization preserves an allocation representation. -/
theorem AllocatedAs.congr {cfg : Placement} {before after : Cursor} {aenv : ArrEnv}
    {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C D : BaseCom dim}
    (h : AllocatedAs cfg before after aenv dim env p C)
    (heq : ∀ ρ, c_eval D ρ = c_eval C ρ) :
    AllocatedAs cfg before after aenv dim env p D := by
  obtain ⟨c, actual, ha, hd, he⟩ := h
  exact ⟨c, actual, ha, hd, fun ρ => (he ρ).trans (heq ρ).symm⟩

/-- Existing policy realization followed by existing call inlining and stateful allocation.
The gadget environment here has already been resolved by `Synthesis.resolveGadgets`. -/
def Realizes (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (fuel : Nat)
    (cfg : Placement) (before after : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (p : QParamPPMAST) (C : BaseCom dim) : Prop :=
  ∃ resolved, Synthesis.resolve policy p = some resolved ∧
    AllocatedAs cfg before after aenv dim env (inlineCalls genv fuel resolved) C

theorem Realizes.nop (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (fuel : Nat)
    (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) :
    Realizes policy genv fuel cfg st st aenv dim env .nop Com.cskip := by
  refine ⟨.nop, rfl, ?_⟩
  cases fuel <;> exact AllocatedAs.nop cfg st aenv dim env

theorem Realizes.congr {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {fuel : Nat}
    {cfg : Placement} {before after : Cursor} {aenv : ArrEnv} {dim : Nat} {env : VarEnv}
    {p : QParamPPMAST} {C D : BaseCom dim}
    (h : Realizes policy genv fuel cfg before after aenv dim env p C)
    (heq : ∀ ρ, c_eval D ρ = c_eval C ρ) :
    Realizes policy genv fuel cfg before after aenv dim env p D := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, h.congr heq⟩

theorem Realizes.nop_inv {policy : Synthesis.Policy} {genv : PPMGadgetEnv} {fuel : Nat}
    {cfg : Placement} {before after : Cursor} {aenv : ArrEnv} {dim : Nat} {env : VarEnv}
    {C : BaseCom dim} (h : Realizes policy genv fuel cfg before after aenv dim env .nop C) :
    before = after ∧ ∀ ρ, c_eval C ρ = ρ := by
  obtain ⟨r, hr, h⟩ := h
  simp only [Synthesis.resolve, Option.some.injEq] at hr
  subst r
  cases fuel <;> exact h.nop_inv

/-- Inlining the parent consumes one fuel level, exactly as the existing implementation. -/
theorem Realizes.app {policy : Synthesis.Policy} {genv : PPMGadgetEnv} (fuel : Nat)
    {cfg : Placement} {s₀ s₁ s₂ : Cursor} {aenv : ArrEnv} {dim : Nat} {env : VarEnv}
    {a b : QParamPPMAST} {Ca Cb : BaseCom dim}
    (ha : Realizes policy genv fuel.pred cfg s₀ s₁ aenv dim env a Ca)
    (hb : Realizes policy genv fuel.pred cfg s₁ s₂ aenv dim env b Cb) :
    Realizes policy genv fuel cfg s₀ s₂ aenv dim env (.app a b) (Com.useq Ca Cb) := by
  obtain ⟨ra, hra, ha⟩ := ha
  obtain ⟨rb, hrb, hb⟩ := hb
  refine ⟨.app ra rb, ?_, ?_⟩
  · simp only [Synthesis.resolve, hra, hrb]
    rfl
  · cases fuel <;> exact AllocatedAs.app ha hb

/-- Smart sequencing has no parent AST level when either original operand is `nop`. -/
def appSChildFuel (fuel : Nat) (a b : QParamPPMAST) : Nat :=
  if a = .nop ∨ b = .nop then fuel else fuel.pred

/-- The actual smart sequence both threads allocation state and accounts for the AST level
that call inlining really sees. A removed `nop` must not consume inlining fuel. -/
theorem Realizes.appS {policy : Synthesis.Policy} {genv : PPMGadgetEnv} (fuel : Nat)
    {cfg : Placement} {s₀ s₁ s₂ : Cursor} {aenv : ArrEnv} {dim : Nat} {env : VarEnv}
    {a b : QParamPPMAST} {Ca Cb : BaseCom dim}
    (ha : Realizes policy genv (appSChildFuel fuel a b) cfg s₀ s₁ aenv dim env a Ca)
    (hb : Realizes policy genv (appSChildFuel fuel a b) cfg s₁ s₂ aenv dim env b Cb) :
    Realizes policy genv fuel cfg s₀ s₂ aenv dim env (a.appS b) (Com.useq Ca Cb) := by
  by_cases hna : a = .nop
  · subst a
    simp only [appSChildFuel, true_or, ↓reduceIte] at ha hb
    obtain ⟨hs, he⟩ := ha.nop_inv
    subst s₁
    exact hb.congr (fun ρ => by simp only [c_eval_useq, he])
  · by_cases hnb : b = .nop
    · subst b
      simp only [appSChildFuel, or_true, ↓reduceIte] at ha hb
      obtain ⟨hs, he⟩ := hb.nop_inv
      subst s₂
      have hsimp : a.appS .nop = a := by cases a <;> rfl
      rw [hsimp]
      exact ha.congr (fun ρ => by simp only [c_eval_useq, he])
    · simp only [appSChildFuel, hna, hnb, or_self, ↓reduceIte] at ha hb
      have hsimp : a.appS b = .app a b := by
        cases a <;> cases b <;> simp_all [QParamPPMAST.appS]
      rw [hsimp]
      exact Realizes.app fuel ha hb

/-- At fresh top-level state, the representation refers to the public synthesis denotation.
Its actual returned command is a witness, never a freely chosen implementation. -/
theorem Realizes.denote {policy : Synthesis.Policy} {rawGenv genv : PPMGadgetEnv}
    {fuel : Nat} {ab mb ma : GExpr} {after : Cursor} {aenv : ArrEnv}
    {dim : Nat} {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (hg : Synthesis.resolveGadgets policy rawGenv = some genv)
    (h : Realizes policy genv fuel ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after
      aenv dim env p C) :
    ∃ actual : BaseCom dim,
      Synthesis.denote policy rawGenv fuel aenv dim ab mb ma env p = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ := by
  obtain ⟨resolved, hr, c, actual, ha, hd, he⟩ := h
  refine ⟨actual, ?_, he⟩
  unfold Synthesis.denote
  rw [hg, hr]
  change Obligation.ppmDenote genv fuel aenv dim ab mb ma env resolved = some actual
  exact (ppmDenote_some_iff genv fuel aenv dim ab mb ma env resolved actual).mpr
    ⟨c, after.base, after.cmap, ha, hd⟩

#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.AllocatedAs.app
#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.Realizes.app
#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.Realizes.appS
#verify_clean FormalRV.QParamSpecPPM.ContextualAllocation.Realizes.denote

end FormalRV.QParamSpecPPM.ContextualAllocation
