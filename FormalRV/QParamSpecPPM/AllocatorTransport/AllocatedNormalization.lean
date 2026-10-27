import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedSequences
import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm

/-!
# Allocator transport for statement association normalization

This module transports the allocator through the renderer's statement association normalization. The
proof recovers every intermediate cursor and classical binding map from the actual allocator. It covers
straight-line leaves and retained-record conditionals (`cond`, `cond_inv`, `condNot`, `condNot_inv`,
with `controlWire` and `condNotCom`); `runFragment` names the covered fragment and `normApp` is the
normalization result. Loop and placement normalization are outside this fragment because their symbolic
layout needs separate accounting.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatedNormalization

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation

/-- The incoming record map resolves a condition exactly as the existing allocator does. -/
def controlWire (before : Cursor) (c : CSite) : Option GExpr :=
  match c.reg with
  | .c => some c.idx
  | .m => (before.cmap.find? (fun e ↦ e.1 == c.idx)).map Prod.snd

private theorem alloc_cond_eq (cfg : Placement) (before : Cursor) (c : CSite)
    (p : QParamPPMAST) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap
        (.cond c p) =
      (controlWire before c).bind (fun w ↦
        (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap p).map
          (fun r ↦ (Circ.cif w r.1, r.2.1, r.2.2))) := by
  cases c with
  | mk idx reg =>
    cases reg with
    | c => rfl
    | m =>
      simp only [allocCircAt, controlWire]
      cases (before.cmap.find? (fun e ↦ e.1 == idx)).map Prod.snd <;> rfl

/-- Conditional allocation preserves the body's returned cursor and exact record bindings. -/
theorem cond {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {c : CSite} {wire : GExpr} {p : QParamPPMAST} {C : BaseCom dim}
    (hw : controlWire before c = some wire)
    (h : AllocatedAs cfg before after ae dim env p C) :
    AllocatedAs cfg before after ae dim env (.cond c p)
      (Com.meas (wire.eval env ae) C Com.cskip) := by
  obtain ⟨body, actual, ha, hd, he⟩ := h
  refine ⟨.cif wire body, Com.meas (wire.eval env ae) actual Com.cskip, ?_, ?_, ?_⟩
  · rw [alloc_cond_eq, hw]
    simp only [Option.bind_some, ha, Option.map_some]
  · simp only [Circ.toBaseCom, hd]
  · intro ρ
    simp only [c_eval_meas, he]

/-- Inversion reads the actual resolved condition and the actual body's allocator result. -/
theorem cond_inv {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {c : CSite} {p : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg before after ae dim env (.cond c p) C) :
    ∃ (wire : GExpr) (A : BaseCom dim), controlWire before c = some wire ∧
      AllocatedAs cfg before after ae dim env p A ∧
      ∀ ρ, c_eval C ρ = c_eval (Com.meas (wire.eval env ae) A Com.cskip) ρ := by
  obtain ⟨body, actual, ha, hd, he⟩ := h
  rw [alloc_cond_eq] at ha
  cases hw : controlWire before c with
  | none => simp only [hw, Option.bind_none, reduceCtorEq] at ha
  | some wire =>
    simp only [hw, Option.bind_some, Option.map_eq_some_iff] at ha
    obtain ⟨⟨cb, base, cm⟩, hb, heq⟩ := ha
    cases heq
    cases hA : cb.toBaseCom ae dim env 0 with
    | none => simp only [Circ.toBaseCom, hA, reduceCtorEq] at hd
    | some A =>
      simp only [Circ.toBaseCom, hA, Option.some.injEq] at hd
      subst actual
      exact ⟨wire, A, rfl, ⟨cb, A, hb, hA, fun _ ↦ rfl⟩, fun ρ ↦ (he ρ).symm⟩

/-- **The command of a negated guard** on record wire `k`: flip the record, guard the body on it,
flip it back — the allocator's `X w; cif w body; X w`. -/
noncomputable def condNotCom {dim : Nat} (k : Nat) (C : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X k))
    (Com.useq (Com.meas k C Com.cskip) (Com.embedU (BaseUCom.X k)))

/-- The negated guard resolves its record wire as `cond` does and wraps the body in two flips. -/
theorem alloc_condNot_eq (cfg : Placement) (before : Cursor) (c : CSite) (p : QParamPPMAST) :
    allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap
        (.condNot c p) =
      (controlWire before c).bind (fun w ↦
        (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff before.base before.cmap p).map
          (fun r ↦ (Circ.seq (.X w) (Circ.seq (Circ.cif w r.1) (.X w)), r.2.1, r.2.2))) := by
  cases c with
  | mk idx reg =>
    cases reg with
    | c => rfl
    | m =>
      simp only [allocCircAt, controlWire]
      cases (before.cmap.find? (fun e ↦ e.1 == idx)).map Prod.snd <;> rfl

/-- Negated-guard allocation preserves the body's returned cursor and exact record bindings. -/
theorem condNot {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {c : CSite} {wire : GExpr} {p : QParamPPMAST} {C : BaseCom dim}
    (hw : controlWire before c = some wire)
    (h : AllocatedAs cfg before after ae dim env p C) :
    AllocatedAs cfg before after ae dim env (.condNot c p) (condNotCom (wire.eval env ae) C) := by
  obtain ⟨body, actual, ha, hd, he⟩ := h
  refine ⟨.seq (.X wire) (.seq (.cif wire body) (.X wire)),
    condNotCom (wire.eval env ae) actual, ?_, ?_, ?_⟩
  · rw [alloc_condNot_eq, hw]
    simp only [Option.bind_some, ha, Option.map_some]
  · simp only [Circ.toBaseCom, hd, Nat.zero_add, condNotCom]
  · intro ρ
    simp only [condNotCom, c_eval_useq, c_eval_meas, he]

/-- Inversion reads the actual resolved record wire and the actual body's allocator result. -/
theorem condNot_inv {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {c : CSite} {p : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg before after ae dim env (.condNot c p) C) :
    ∃ (wire : GExpr) (A : BaseCom dim), controlWire before c = some wire ∧
      AllocatedAs cfg before after ae dim env p A ∧
      ∀ ρ, c_eval C ρ = c_eval (condNotCom (wire.eval env ae) A) ρ := by
  obtain ⟨body, actual, ha, hd, he⟩ := h
  rw [alloc_condNot_eq] at ha
  cases hw : controlWire before c with
  | none => simp only [hw, Option.bind_none, reduceCtorEq] at ha
  | some wire =>
    simp only [hw, Option.bind_some, Option.map_eq_some_iff] at ha
    obtain ⟨⟨cb, base, cm⟩, hb, heq⟩ := ha
    cases heq
    cases hA : cb.toBaseCom ae dim env 0 with
    | none => simp only [Circ.toBaseCom, hA, reduceCtorEq] at hd
    | some A =>
      simp only [Circ.toBaseCom, hA, Option.some.injEq] at hd
      subst actual
      refine ⟨wire, A, rfl, ⟨cb, A, hb, hA, fun _ ↦ rfl⟩, fun ρ ↦ ?_⟩
      rw [← he ρ]
      simp only [condNotCom, Nat.zero_add]

/-- The bounded run fragment includes all leaves and conditional bodies, but excludes
parameter branches, placement blocks, and loops. Refused leaves still require a real successful
allocation witness; the syntax check never makes a refused command executable. -/
def runFragment : QParamPPMAST → Bool
  | .app a b => runFragment a && runFragment b
  | .cond _ p => runFragment p
  | .embed .. | .ite .. | .forRange .. | .forRangeH .. | .forRangeDown .. => false
  -- REFUSAL: a negated guard has no allocation-inversion lemma (`cond_inv`) yet
  | .condNot .. => false
  | _ => true

/-- Flattening the renderer's straight-line statement association preserves the exact
allocated channel and both final allocator state components. -/
theorem normApp {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim}
    (hp : runFragment p = true) (h : AllocatedAs cfg before after ae dim env p C) :
    AllocatedAs cfg before after ae dim env (DJTransport.normApp p) C := by
  induction p generalizing before after C with
  | app a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨middle, A, B, hA, hB, he⟩ := h.app_inv
    have hA' := iha ha hA
    have hB' := ihb hb hB
    exact (AllocatedAs.seqAll_append (DJTransport.leavesOf a) (DJTransport.leavesOf b)
      hA' hB').congr he
  | cond c p ih =>
    obtain ⟨wire, A, hw, hA, he⟩ := cond_inv h
    exact (cond hw (ih hp hA)).congr he
  | embed | ite | forRange | forRangeH | forRangeDown => cases hp
  | condNot => cases hp
  | _ => exact h

#verify_clean FormalRV.QParamSpecPPM.AllocatedNormalization.cond
#verify_clean FormalRV.QParamSpecPPM.AllocatedNormalization.cond_inv
#verify_clean FormalRV.QParamSpecPPM.AllocatedNormalization.alloc_condNot_eq
#verify_clean FormalRV.QParamSpecPPM.AllocatedNormalization.condNot
#verify_clean FormalRV.QParamSpecPPM.AllocatedNormalization.condNot_inv
#verify_clean FormalRV.QParamSpecPPM.AllocatedNormalization.normApp

end FormalRV.QParamSpecPPM.AllocatedNormalization
