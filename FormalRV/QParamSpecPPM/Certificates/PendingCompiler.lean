import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation
import FormalRV.QParamSpecPPM.Certificates.FlushCertificate
import FormalRV.QParamPPM.PendingDerivation
import FormalRV.QParam.Elab

/-!
# Quantum capsules pinned to the actual pending compiler and stateful target realization

Source meaning uses the existing `QParam.elabAt` and `Circ.toBaseCom`. Target meaning uses
the existing synthesis adapter, inliner, and allocator through `ContextualAllocation`.
This interface threads both allocator state and ideal pending rotations. Sequence and final
flush rules derive their bounds; no completed approximation is assumed at those boundaries.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PendingCompiler

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.StructuralCertificate

/-- A pin to the source's existing elaboration and quantum interpretation, including calls. -/
def SourceAt (gs : GadgetEnv) (fuel : Nat) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (c : Circ) (Cs : BaseCom dim) : Prop :=
  (FormalRV.QParam.elabAt gs aenv fuel env c).toBaseCom aenv dim env off = some Cs

/-- Source elaboration consumes one fuel level at an actual sequence node. -/
theorem SourceAt.seq {gs : GadgetEnv} (fuel : Nat) {aenv : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {a b : Circ} {Ca Cb : BaseCom dim}
    (ha : SourceAt gs fuel.pred aenv dim env off a Ca)
    (hb : SourceAt gs fuel.pred aenv dim env off b Cb) :
    SourceAt gs fuel aenv dim env off (.seq a b) (Com.useq Ca Cb) := by
  cases fuel with
  | zero =>
      change a.toBaseCom aenv dim env off = some Ca at ha
      change b.toBaseCom aenv dim env off = some Cb at hb
      change (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq Ca Cb)
      simp only [Circ.toBaseCom, ha, hb]
  | succ f =>
      change (Circ.instantiate gs aenv f env a).toBaseCom aenv dim env off = some Ca at ha
      change (Circ.instantiate gs aenv f env b).toBaseCom aenv dim env off = some Cb at hb
      change (Circ.seq (Circ.instantiate gs aenv f env a)
        (Circ.instantiate gs aenv f env b)).toBaseCom aenv dim env off = some (Com.useq Ca Cb)
      simp only [Circ.toBaseCom, ha, hb]

/-- One recursive compiler invocation, with actual source, compilation, and target pins. -/
structure Capsule (gs : GadgetEnv) (sfuel : Nat) (policy : Synthesis.Policy)
    (genv : PPMGadgetEnv) (tfuel : Nat) (cfg : Placement) (before after : Cursor)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (pin pout : PendingRun) (c : Circ) (t : QParamPPMAST) (W : List Nat)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop where
  compilation : PendingDerivation pin c t pout
  source : SourceAt gs sfuel aenv dim env off c Cs
  target : Realizes policy genv tfuel cfg before after aenv dim env t Cp
  approximation : PendingBound dim env aenv off W pin pout Cp Cs J ε

/-- A local dictionary law extends the actual pending run and allocates nothing. -/
theorem Capsule.run_leaf {gs : GadgetEnv} {sfuel : Nat} {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} {tfuel : Nat} {cfg : Placement} {st : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}
    (pin : PendingRun) (c : Circ) (rs : List RotSym) (W : List Nat) (Cs : BaseCom dim)
    (hr : Circ.runRots c = some rs) (hs : SourceAt gs sfuel aenv dim env off c Cs)
    (hd : ∀ ρ, idealRotations dim env aenv off rs ρ = c_eval Cs ρ) :
    Capsule gs sfuel policy genv tfuel cfg st st aenv dim env off pin (pin.push c rs)
      c .nop W Com.cskip Cs id 0 where
  compilation := PendingDerivation.complete c pin .nop (pin.push c rs)
    (RunDictionary.Certificate.compile_leaf pin c rs hr)
  source := hs
  target := Realizes.nop policy genv tfuel cfg st aenv dim env
  approximation := PendingApproximation.push pin c rs Cs hd

/-- Source and target fuel follow their own syntax: source `seq` always costs one level;
target `appS` costs one only if an `app` node survives. Both resource-state components thread. -/
theorem Capsule.seq {gs : GadgetEnv} (sfuel : Nat) {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} (tfuel : Nat) {cfg : Placement} {s₀ s₁ s₂ : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}
    {p₀ p₁ p₂ : PendingRun} {a b : Circ} {ta tb : QParamPPMAST}
    {W W₁ W₂ : List Nat} {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim}
    {J₁ J₂ : DensityMat dim → DensityMat dim} {ε₁ ε₂ K₁ L₂ : ℝ}
    (ha : Capsule gs sfuel.pred policy genv (appSChildFuel tfuel ta tb) cfg s₀ s₁
      aenv dim env off p₀ p₁ a ta W₁ Cp₁ Cs₁ J₁ ε₁)
    (hb : Capsule gs sfuel.pred policy genv (appSChildFuel tfuel ta tb) cfg s₁ s₂
      aenv dim env off p₁ p₂ b tb W₂ Cp₂ Cs₂ J₂ ε₂)
    (hc : SeqConditions W W₁ W₂ Cp₁ Cs₂ J₁ J₂ ε₂ K₁ L₂) :
    Capsule gs sfuel policy genv tfuel cfg s₀ s₂ aenv dim env off p₀ p₂
      (.seq a b) (ta.appS tb) W (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂)
      (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁) where
  compilation := .seq ha.compilation hb.compilation
  source := SourceAt.seq sfuel ha.source hb.source
  target := Realizes.appS tfuel ha.target hb.target
  approximation := PendingApproximation.seq ha.approximation hb.approximation hc.commutes
    hc.initial hc.preserves hc.error_nonneg hc.ideal_amp_nonneg hc.target_bound hc.ideal_lipschitz

/-- A gadget boundary after the actual compiler's final flush. There is no residual data frame. -/
structure Closed (gs : GadgetEnv) (sfuel : Nat) (policy : Synthesis.Policy)
    (genv : PPMGadgetEnv) (tfuel : Nat) (cfg : Placement) (before after : Cursor)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (site : GExpr)
    (c : Circ) (t : QParamPPMAST) (W : List Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop where
  compilation : ∃ tp pend, PendingDerivation (.emptyAt site) c tp pend ∧
    t = tp.appS pend.flush
  source : SourceAt gs sfuel aenv dim env off c Cs
  target : Realizes policy genv tfuel cfg before after aenv dim env t Cp
  approximation : ApproxLowersUpToJunkOn W Cp Cs J ε

/-- Close a compiled body using only its single-rotation flush certificates and boundary
conditions. This is the point at which its pending rotations incur synthesis error. -/
theorem Capsule.close {gs : GadgetEnv} {sfuel : Nat} {policy : Synthesis.Policy}
    {genv : PPMGadgetEnv} (tfuel : Nat) {cfg : Placement} {s₀ s₁ s₂ : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat} {site : GExpr}
    {pend : PendingRun} {c : Circ} {t : QParamPPMAST} {W W₁ W₂ : List Nat}
    {Cp Cf Cs : BaseCom dim} {J Jf : DensityMat dim → DensityMat dim} {ε εf K L : ℝ}
    (hp : Capsule gs sfuel policy genv (appSChildFuel tfuel t pend.flush) cfg s₀ s₁
      aenv dim env off (.emptyAt site) pend c t W₁ Cp Cs J ε)
    (ht : Realizes policy genv (appSChildFuel tfuel t pend.flush) cfg s₁ s₂
      aenv dim env pend.flush Cf)
    (hf : FlushCertificate.Certificate dim env aenv off
      (RotMerge.mergeCliffords pend.distinct pend.rots) W₂ Cf Jf εf)
    (Good : List PFactorS → Prop) (hg : RotMergeSoundness.GoodRun Good pend.rots)
    (hx : RotMergeSoundness.AxesCommute pend.distinct Good dim env aenv off)
    (hc : SeqConditions W W₁ W₂ Cp Com.cskip J Jf εf K L) :
    Closed gs sfuel policy genv tfuel cfg s₀ s₂ aenv dim env off site c
      (t.appS pend.flush) W (Com.useq Cp Cf) Cs (Jf ∘ J) (L * ε + εf * K) where
  compilation := ⟨t, pend, hp.compilation, rfl⟩
  source := hp.source
  target := Realizes.appS tfuel hp.target ht
  approximation := by
    have hflush := FlushCertificate.pending_flush pend hf Good hg hx
    have h := PendingApproximation.seq hp.approximation hflush hc.commutes hc.initial
      hc.preserves hc.error_nonneg hc.ideal_amp_nonneg hc.target_bound hc.ideal_lipschitz
    have hh := PendingApproximation.empty_iff.mp h
    simpa only [ApproxLowersUpToJunkOn, c_eval_useq, c_eval] using! hh

/-- A closed top-level capsule yields successful actual compilation and interpretation, with
its already-constructed bound. Source calls are interpreted through the existing elaborator. -/
theorem Closed.correct {gs : GadgetEnv} {sfuel : Nat} {policy : Synthesis.Policy}
    {rawGenv genv : PPMGadgetEnv} {tfuel : Nat} {ab mb ma : GExpr} {after : Cursor}
    {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {c : Circ} {t : QParamPPMAST}
    {W : List Nat} {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (hg : Synthesis.resolveGadgets policy rawGenv = some genv)
    (h : Closed gs sfuel policy genv tfuel ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after
      aenv dim env 0 (.lit 0) c t W Cp Cs J ε) :
    Circ.toQParamPPMAST c = some t ∧
      (FormalRV.QParam.elabAt gs aenv sfuel env c).toBaseCom aenv dim env 0 = some Cs ∧
      ∃ actual : BaseCom dim,
        Synthesis.denote policy rawGenv tfuel aenv dim ab mb ma env t = some actual ∧
        ApproxLowersUpToJunkOn W actual Cs J ε := by
  obtain ⟨tp, pend, hp, heq⟩ := h.compilation
  obtain ⟨actual, ht, he⟩ := h.target.denote hg
  refine ⟨(toQParamPPMAST_iff_derivation c t).mpr ⟨tp, pend, hp, heq⟩,
    h.source, actual, ht, ?_⟩
  intro ρ hρ
  rw [he]
  exact h.approximation ρ hρ

#verify_clean FormalRV.QParamSpecPPM.PendingCompiler.Capsule.run_leaf
#verify_clean FormalRV.QParamSpecPPM.PendingCompiler.Capsule.seq
#verify_clean FormalRV.QParamSpecPPM.PendingCompiler.Capsule.close
#verify_clean FormalRV.QParamSpecPPM.PendingCompiler.Closed.correct

end FormalRV.QParamSpecPPM.PendingCompiler
