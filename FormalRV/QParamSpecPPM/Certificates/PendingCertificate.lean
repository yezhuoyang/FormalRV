import FormalRV.QParamSpecPPM.Certificates.PendingCompiler
import FormalRV.QParamSpecPPM.Certificates.ExactLoop
import FormalRV.QParamSpecPPM.Certificates.PendingExact

/-!
# Local certificates for the actual pending compiler, including every structural case

This is a proof tree, not another compiler or interpreter. Its graph is the existing
`PendingDerivation`; its quantum induction reuses `PendingBound`, `FlushCertificate`, and
the existing loop rule. No constructor accepts the approximation of a composed parent.
Calls have closed callee proof subtrees. Exact source and target execution pins, checked
separately against the existing elaborator and allocator, link these model commands to
the program being certified. In particular a call name alone does not certify substitution.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PendingCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.StructuralApproximation
open FormalRV.QParamSpecPPM.StructuralCertificate
open scoped Matrix.Norms.L2Operator

/-- The three boundaries of the actual compiler: open residual, final flush, and the
structural command following a barrier's incoming flush. -/
inductive Stage where
  | pending (pin pout : PendingRun)
  | closed (site : GExpr) (pend : PendingRun)
  | body (pin : PendingRun) (next : GExpr)

/-- A syntax-only statement about the production compiler. Closed output includes the
final flush; body output excludes the incoming flush. -/
def Graph (stage : Stage) (c : Circ) (t : QParamPPMAST) : Prop :=
  match stage with
  | .pending pin pout => PendingDerivation pin c t pout
  | .closed site pend =>
      ∃ tp, PendingDerivation (.emptyAt site) c tp pend ∧ t = tp.appS pend.flush
  | .body pin next => PendingDerivation pin c (pin.flush.appS t) (.emptyAt next)

/-- Package only local rotation proofs and the actual merger's algebraic side conditions. -/
def Flush (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (p : PendingRun)
    (W : List Nat) (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop :=
  ∃ Good : List PFactorS → Prop,
    FlushCertificate.Certificate dim env aenv off
      (RotMerge.mergeCliffords p.distinct p.rots) W Cp J ε ∧
    RotMergeSoundness.GoodRun Good p.rots ∧
    RotMergeSoundness.AxesCommute p.distinct Good dim env aenv off

theorem Flush.sound {dim env aenv off p W Cp J ε}
    (h : Flush dim env aenv off p W Cp J ε) :
    PendingBound dim env aenv off W p (.emptyAt p.flushAt.2) Cp Com.cskip J ε := by
  obtain ⟨Good, hf, hg, hx⟩ := h
  exact FlushCertificate.pending_flush p hf Good hg hx

/-- Meaning of a certificate's command models, using only existing quantum semantics. -/
noncomputable def Bound (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (stage : Stage) (W : List Nat) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop :=
  match stage with
  | .pending pin pout => PendingBound dim env aenv off W pin pout Cp Cs J ε
  | .closed .. | .body .. => ApproxLowersUpToJunkOn W Cp Cs J ε

theorem Bound.congr {dim env aenv off stage W Cp Cs Cq Ct J ε}
    (h : Bound dim env aenv off stage W Cp Cs J ε)
    (hp : ∀ ρ, c_eval Cq ρ = c_eval Cp ρ)
    (hs : ∀ ρ, c_eval Ct ρ = c_eval Cs ρ) :
    Bound dim env aenv off stage W Cq Ct J ε := by
  cases stage <;> intro ρ hρ <;> simpa only [hp, hs] using! h ρ hρ

/-- A locally generated proof tree. The only numerical error premises are at individual
rotations or measurements; sequence, loops, branches, and calls derive their bounds.
Zero-trip loops retain an unconditional body compilation pin, since the compiler still
compiles the body and performs its counting pass even when no iteration executes. -/
inductive Certificate (dim : Nat) (aenv : ArrEnv) : Stage → VarEnv → Nat →
    Circ → QParamPPMAST → List Nat → BaseCom dim → BaseCom dim →
      (DensityMat dim → DensityMat dim) → ℝ → Prop where
  | congr {stage env off c t W Cp Cs Cq Ct J ε}
      (h : Certificate dim aenv stage env off c t W Cp Cs J ε)
      (hp : ∀ ρ, c_eval Cq ρ = c_eval Cp ρ)
      (hs : ∀ ρ, c_eval Ct ρ = c_eval Cs ρ) :
      Certificate dim aenv stage env off c t W Cq Ct J ε
  | run {env off pin c rs W Cs}
      (hr : Circ.runRots c = some rs)
      (hd : ∀ ρ, idealRotations dim env aenv off rs ρ = c_eval Cs ρ) :
      Certificate dim aenv (.pending pin (pin.push c rs)) env off c .nop W
        Com.cskip Cs id 0
  | run_close {env off site c rs ds W Cp Cs J}
      (source : RunDictionary.Certificate dim env aenv off c rs ds Cs)
      (target : Flush dim env aenv off ⟨rs, ds, site⟩ W Cp J 0) :
      Certificate dim aenv (.closed site ⟨rs, ds, site⟩) env off c
        (PendingRun.flush ⟨rs, ds, site⟩) W Cp Cs J 0
  | seq {env off p₀ p₁ p₂ a b ta tb W W₁ W₂ Cp₁ Cp₂ Cs₁ Cs₂ J₁ J₂ ε₁ ε₂ K₁ L₂}
      (ha : Certificate dim aenv (.pending p₀ p₁) env off a ta W₁ Cp₁ Cs₁ J₁ ε₁)
      (hb : Certificate dim aenv (.pending p₁ p₂) env off b tb W₂ Cp₂ Cs₂ J₂ ε₂)
      (hc : SeqConditions W W₁ W₂ Cp₁ Cs₂ J₁ J₂ ε₂ K₁ L₂) :
      Certificate dim aenv (.pending p₀ p₂) env off (.seq a b) (ta.appS tb) W
        (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁)
  | enter {env off pin next c t W Wf Wb Cf Cp Cs Jf J εf ε K L}
      (hb : Certificate dim aenv (.body pin next) env off c t Wb Cp Cs J ε)
      (hf : Flush dim env aenv off pin Wf Cf Jf εf)
      (hc : SeqConditions W Wf Wb Cf Cs Jf J ε K L) :
      Certificate dim aenv (.pending pin (.emptyAt next)) env off c (pin.flush.appS t) W
        (Com.useq Cf Cp) Cs (J ∘ Jf) (L * εf + ε * K)
  | seq_exact {env off p₀ p₁ p₂ a b ta tb W W₁ W₂ Cp₁ Cp₂ Cs₁ Cs₂ J₁ J₂}
      (ha : Certificate dim aenv (.pending p₀ p₁) env off a ta W₁ Cp₁ Cs₁ J₁ 0)
      (hb : Certificate dim aenv (.pending p₁ p₂) env off b tb W₂ Cp₂ Cs₂ J₂ 0)
      (hc : ExactSeqConditions W W₁ W₂ Cp₁ Cs₂ J₁) :
      Certificate dim aenv (.pending p₀ p₂) env off (.seq a b) (ta.appS tb) W
        (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) 0
  | enter_exact {env off pin next c t W Wf Wb Cf Cp Cs Jf J}
      (hb : Certificate dim aenv (.body pin next) env off c t Wb Cp Cs J 0)
      (hf : Flush dim env aenv off pin Wf Cf Jf 0)
      (hc : ExactSeqConditions W Wf Wb Cf Cs Jf) :
      Certificate dim aenv (.pending pin (.emptyAt next)) env off c (pin.flush.appS t) W
        (Com.useq Cf Cp) Cs (J ∘ Jf) 0
  | enter_empty {env off site next c t W Cp Cs J ε}
      (hb : Certificate dim aenv (.body (.emptyAt site) next) env off c t W Cp Cs J ε) :
      Certificate dim aenv (.pending (.emptyAt site) (.emptyAt next)) env off
        c ((PendingRun.emptyAt site).flush.appS t) W Cp Cs J ε
  | close {env off site pend c t W W₁ W₂ Cp Cf Cs J Jf ε εf K L}
      (hp : Certificate dim aenv (.pending (.emptyAt site) pend) env off c t W₁ Cp Cs J ε)
      (hf : Flush dim env aenv off pend W₂ Cf Jf εf)
      (hc : SeqConditions W W₁ W₂ Cp Com.cskip J Jf εf K L) :
      Certificate dim aenv (.closed site pend) env off c (t.appS pend.flush) W
        (Com.useq Cp Cf) Cs (Jf ∘ J) (L * ε + εf * K)
  | close_empty {env off site next c t W Cp Cs J ε}
      (hp : Certificate dim aenv (.pending (.emptyAt site) (.emptyAt next))
        env off c t W Cp Cs J ε) :
      Certificate dim aenv (.closed site (.emptyAt next)) env off
        c (t.appS (PendingRun.emptyAt next).flush) W Cp Cs J ε
  | close_exact {env off site pend c t W W₁ W₂ Cp Cf Cs J Jf}
      (hp : Certificate dim aenv (.pending (.emptyAt site) pend) env off c t W₁ Cp Cs J 0)
      (hf : Flush dim env aenv off pend W₂ Cf Jf 0)
      (hc : ExactSeqConditions W W₁ W₂ Cp Com.cskip J) :
      Certificate dim aenv (.closed site pend) env off c (t.appS pend.flush) W
        (Com.useq Cp Cf) Cs (Jf ∘ J) 0
  | measure {env off pin W Cp Cs J ε} (q r : GExpr)
      (hl : ApproxLowersUpToJunkOn W Cp Cs J ε) :
      Certificate dim aenv (.body pin pin.flushAt.2) env off
        (.measure q r) (.meas q r) W Cp Cs J ε
  | call {env off pin childEnv childOff site pend body target W Cp Cs J ε}
      (name : String) (args : List GExpr) (place : MapExpr)
      (child : Certificate dim aenv (.closed site pend) childEnv childOff
        body target W Cp Cs J ε) :
      Certificate dim aenv (.body pin pin.flushAt.2) env off
        (.call name args place) (.call name args place) W Cp Cs J ε
  | embed {env off pin pend body t W Cp Cs J ε} (shift : GExpr)
      (child : Certificate dim aenv (.closed pin.flushAt.2 pend)
        env (off + shift.eval env aenv) body t W Cp Cs J ε) :
      Certificate dim aenv (.body pin pend.flushAt.2) env off
        (.embed shift body) (.embed shift t) W Cp Cs J ε
  | cif {env off pin pend body t W Wb Cp Cs J ε K} (r : GExpr)
      (child : Certificate dim aenv (.closed pin.flushAt.2 pend)
        env off body t Wb Cp Cs J ε)
      (hc : CifConditions (r.eval env aenv) W Wb J ε K) :
      Certificate dim aenv (.body pin pend.flushAt.2) env off
        (.cif r body) (.cond r t) W
        (Com.meas (r.eval env aenv) Cp Com.cskip)
        (Com.meas (r.eval env aenv) Cs Com.cskip) J (ε * K)
  | ite {env off pin px py a b ta tb W Cpt Cpf Cst Csf Jt Jf εt εf} (guard : GPred)
      (ht : Certificate dim aenv (.closed pin.flushAt.2 px) env off a ta W Cpt Cst Jt εt)
      (hf : Certificate dim aenv (.closed pin.flushAt.2 py) env off b tb W Cpf Csf Jf εf) :
      Certificate dim aenv (.body pin (.add px.flushAt.2 (.sub py.flushAt.2 pin.flushAt.2)))
        env off (.ite guard a b) (.ite guard ta tb) W
        (if guard.eval env aenv then Cpt else Cpf)
        (if guard.eval env aenv then Cst else Csf)
        (if guard.eval env aenv then Jt else Jf) (if guard.eval env aenv then εt else εf)
  | forRange {env off pin p₀ pend body t₀ t pitch} (v : String) (lo hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
      (count : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v lo pin.flushAt.2 pitch = true)
      (shape : Graph (.closed (.add pin.flushAt.2
        (.mul (loopOrdinal v lo) pitch)) pend) body t)
      (child : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
        Certificate dim aenv (.closed (.add pin.flushAt.2
          (.mul (loopOrdinal v lo) pitch)) pend)
          ((v, lo.eval env aenv + k) :: env) off body t (W k) (F k) (S k) (Jf k) (ε k))
      (hc : LoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
        F S Jf W ε L K W0) :
      Certificate dim aenv (.body pin (.add pin.flushAt.2
        (.mul (.sub hi lo) pitch))) env off
        (.forRange v lo hi body) (.forRange v lo hi t) W0
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Com.useq acc (F k)) Com.cskip)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Com.useq acc (S k)) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id)
        (errorFoldL ε L K (List.range (hi.eval env aenv - lo.eval env aenv)) 0 1)
  | forRange_exact {env off pin p₀ pend body t₀ t pitch} (v : String) (lo hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (W0 : List Nat)
      (count : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v lo pin.flushAt.2 pitch = true)
      (shape : Graph (.closed (.add pin.flushAt.2
        (.mul (loopOrdinal v lo) pitch)) pend) body t)
      (child : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
        Certificate dim aenv (.closed (.add pin.flushAt.2
          (.mul (loopOrdinal v lo) pitch)) pend)
          ((v, lo.eval env aenv + k) :: env) off body t (W k) (F k) (S k) (Jf k) 0)
      (hc : ExactLoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
        F S Jf W W0) :
      Certificate dim aenv (.body pin (.add pin.flushAt.2
        (.mul (.sub hi lo) pitch))) env off
        (.forRange v lo hi body) (.forRange v lo hi t) W0
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Com.useq acc (F k)) Com.cskip)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Com.useq acc (S k)) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id) 0
  | forRangeH {env off pin p₀ pend body t₀ t pitch} (v : String) (lo hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
      (count : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v lo pin.flushAt.2 pitch = true)
      (shape : Graph (.closed (.add pin.flushAt.2
        (.mul (loopOrdinal v lo) pitch)) pend) body t)
      (child : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
        Certificate dim aenv (.closed (.add pin.flushAt.2
          (.mul (loopOrdinal v lo) pitch)) pend)
          ((v, lo.eval env aenv + k) :: env) off body t (W k) (F k) (S k) (Jf k) (ε k))
      (hc : LoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
        F S Jf W ε L K W0) :
      Certificate dim aenv (.body pin (.add pin.flushAt.2
        (.mul (.sub hi lo) pitch))) env off
        (.forRangeH v lo hi body) (.forRangeH v lo hi t) W0
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Com.useq (F k) acc) Com.cskip)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Com.useq (S k) acc) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id)
        (errorFoldL ε L K (List.range (hi.eval env aenv - lo.eval env aenv)) 0 1)
  | forRangeDown {env off pin p₀ pend body t₀ t pitch} (v : String) (hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
      (count : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v (.lit 0) pin.flushAt.2 pitch = true)
      (shape : Graph (.closed (.add pin.flushAt.2
        (.mul (.var v) pitch)) pend) body t)
      (child : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
        Certificate dim aenv (.closed (.add pin.flushAt.2
          (.mul (.var v) pitch)) pend)
          ((v, k) :: env) off body t (W k) (F k) (S k) (Jf k) (ε k))
      (hc : LoopConditions (List.range (hi.eval env aenv)).reverse F S Jf W ε L K W0) :
      Certificate dim aenv (.body pin (.add pin.flushAt.2
        (.mul hi pitch))) env off
        (.forRangeDown v hi body) (.forRangeDown v hi t) W0
        ((List.range (hi.eval env aenv)).reverse.foldl
          (fun acc k => Com.useq acc (F k)) Com.cskip)
        ((List.range (hi.eval env aenv)).reverse.foldl
          (fun acc k => Com.useq acc (S k)) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv)).reverse id)
        (errorFoldL ε L K (List.range (hi.eval env aenv)).reverse 0 1)
  | forRangeH_exact {env off pin p₀ pend body t₀ t pitch} (v : String) (lo hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (W0 : List Nat)
      (count : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v lo pin.flushAt.2 pitch = true)
      (shape : Graph (.closed (.add pin.flushAt.2
        (.mul (loopOrdinal v lo) pitch)) pend) body t)
      (child : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
        Certificate dim aenv (.closed (.add pin.flushAt.2
          (.mul (loopOrdinal v lo) pitch)) pend)
          ((v, lo.eval env aenv + k) :: env) off body t (W k) (F k) (S k) (Jf k) 0)
      (hc : ExactLoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
        F S Jf W W0) :
      Certificate dim aenv (.body pin (.add pin.flushAt.2
        (.mul (.sub hi lo) pitch))) env off
        (.forRangeH v lo hi body) (.forRangeH v lo hi t) W0
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Com.useq (F k) acc) Com.cskip)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Com.useq (S k) acc) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id) 0
  | forRangeDown_exact {env off pin p₀ pend body t₀ t pitch} (v : String) (hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (W0 : List Nat)
      (count : PendingDerivation (.emptyAt (.lit 0)) body t₀ p₀)
      (footprint : loopFootprint v hi p₀.flushAt.2 = some pitch)
      (layout : loopLayoutOK v (.lit 0) pin.flushAt.2 pitch = true)
      (shape : Graph (.closed (.add pin.flushAt.2
        (.mul (.var v) pitch)) pend) body t)
      (child : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
        Certificate dim aenv (.closed (.add pin.flushAt.2
          (.mul (.var v) pitch)) pend)
          ((v, k) :: env) off body t (W k) (F k) (S k) (Jf k) 0)
      (hc : ExactLoopConditions (List.range (hi.eval env aenv)).reverse F S Jf W W0) :
      Certificate dim aenv (.body pin (.add pin.flushAt.2
        (.mul hi pitch))) env off
        (.forRangeDown v hi body) (.forRangeDown v hi t) W0
        ((List.range (hi.eval env aenv)).reverse.foldl
          (fun acc k => Com.useq acc (F k)) Com.cskip)
        ((List.range (hi.eval env aenv)).reverse.foldl
          (fun acc k => Com.useq acc (S k)) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv)).reverse id) 0

/-- Every certificate describes the actual compiler, including its two loop passes. -/
theorem Certificate.graph {dim aenv stage env off c t W Cp Cs J ε}
    (h : Certificate dim aenv stage env off c t W Cp Cs J ε) : Graph stage c t := by
  induction h with
  | congr _ _ _ ih => exact ih
  | run hr _ =>
      exact PendingDerivation.complete _ _ _ _ (RunDictionary.Certificate.compile_leaf _ _ _ hr)
  | @run_close env off site c rs ds W Cp Cs J hs ht =>
      refine ⟨.nop, ?_, rfl⟩
      apply PendingDerivation.complete
      simpa only [PendingRun.emptyAt, List.nil_append] using! hs.compile (.emptyAt site)
  | seq _ _ _ ha hb => exact .seq ha hb
  | seq_exact _ _ _ ha hb => exact .seq ha hb
  | enter _ _ _ hb => exact hb
  | enter_exact _ _ _ hb => exact hb
  | enter_empty _ hb => exact hb
  | close _ _ _ hp => exact ⟨_, hp, rfl⟩
  | close_exact _ _ _ hp => exact ⟨_, hp, rfl⟩
  | close_empty _ hp => exact ⟨_, hp, rfl⟩
  | measure q r _ => exact .measure _ q r
  | call name args place _ _ => exact .call _ name args place
  | embed shift _ hb =>
      obtain ⟨tp, hp, rfl⟩ := hb
      exact .embed hp
  | cif r _ _ hb =>
      obtain ⟨tp, hp, rfl⟩ := hb
      exact .cif hp
  | ite guard _ _ ht hf =>
      obtain ⟨tp, hp, rfl⟩ := ht
      obtain ⟨tq, hq, rfl⟩ := hf
      exact .ite hp hq
  | forRange _ _ _ _ _ _ _ _ _ _ _ count footprint layout shape _ _ _ =>
      obtain ⟨tp, hp, rfl⟩ := shape
      exact .forRange count footprint layout hp
  | forRange_exact _ _ _ _ _ _ _ _ count footprint layout shape _ _ _ =>
      obtain ⟨tp, hp, rfl⟩ := shape
      exact .forRange count footprint layout hp
  | forRangeH _ _ _ _ _ _ _ _ _ _ _ count footprint layout shape _ _ _ =>
      obtain ⟨tp, hp, rfl⟩ := shape
      exact .forRangeH count footprint layout hp
  | forRangeDown _ _ _ _ _ _ _ _ _ _ count footprint layout shape _ _ _ =>
      obtain ⟨tp, hp, rfl⟩ := shape
      exact .forRangeDown count footprint layout hp
  | forRangeH_exact _ _ _ _ _ _ _ _ count footprint layout shape _ _ _ =>
      obtain ⟨tp, hp, rfl⟩ := shape
      exact .forRangeH count footprint layout hp
  | forRangeDown_exact _ _ _ _ _ _ _ count footprint layout shape _ _ _ =>
      obtain ⟨tp, hp, rfl⟩ := shape
      exact .forRangeDown count footprint layout hp

/-- Gate-by-gate and single-rotation proofs encapsulate through arbitrary finite nested
compiler structure. In particular this theorem takes no whole-program lowering premise. -/
theorem Certificate.sound {dim aenv stage env off c t W Cp Cs J ε}
    (h : Certificate dim aenv stage env off c t W Cp Cs J ε) :
    Bound dim env aenv off stage W Cp Cs J ε := by
  induction h with
  | congr _ hp hs ih => exact ih.congr hp hs
  | run hr hd => exact PendingApproximation.push _ _ _ _ hd
  | run_close hs ht =>
      intro ρ hρ
      have h := ht.sound ρ hρ
      simpa only [c_eval_skip, ideal, PendingRun.emptyAt, idealRotations_nil,
        hs.ideal_eq] using! h
  | seq _ _ hc ha hb =>
      exact PendingApproximation.seq ha hb hc.commutes hc.initial hc.preserves
        hc.error_nonneg hc.ideal_amp_nonneg hc.target_bound hc.ideal_lipschitz
  | seq_exact _ _ hc ha hb => exact PendingApproximation.seq_exact ha hb hc
  | enter_exact _ hf hc hb =>
      have h := PendingApproximation.seq_exact hf.sound
        ((PendingApproximation.empty_iff (b₂ := .lit 0)).mpr hb) hc
      simpa only [Bound, PendingBound, c_eval_useq, c_eval, ideal_emptyAt] using! h
  | enter _ hf hc hb =>
      have h := PendingApproximation.seq hf.sound
        ((PendingApproximation.empty_iff (b₂ := .lit 0)).mpr hb)
        hc.commutes hc.initial hc.preserves hc.error_nonneg hc.ideal_amp_nonneg
        hc.target_bound hc.ideal_lipschitz
      simpa only [Bound, PendingBound, c_eval_useq, c_eval, ideal_emptyAt] using! h
  | enter_empty _ hb => exact PendingApproximation.empty_iff.mpr hb
  | close _ hf hc hp =>
      have h := PendingApproximation.seq hp hf.sound hc.commutes hc.initial hc.preserves
        hc.error_nonneg hc.ideal_amp_nonneg hc.target_bound hc.ideal_lipschitz
      have hh := PendingApproximation.empty_iff.mp h
      simpa only [Bound, ApproxLowersUpToJunkOn, c_eval_useq, c_eval] using! hh
  | close_empty _ hp => exact PendingApproximation.empty_iff.mp hp
  | close_exact _ hf hc hp =>
      have h := PendingApproximation.seq_exact hp hf.sound hc
      have hh := PendingApproximation.empty_iff.mp h
      simpa only [Bound, ApproxLowersUpToJunkOn, c_eval_useq, c_eval] using! hh
  | measure _ _ hl => exact hl
  | call _ _ _ _ ih => exact ih
  | embed _ _ ih => exact ih
  | cif r _ hc ih =>
      intro ρ hρ
      simp only [c_eval, hc.additive, hc.untaken ρ hρ, add_sub_add_right_eq_sub]
      exact (ih _ (hc.clean ρ hρ)).trans (by
        calc
          _ ≤ _ * (_ * ‖ρ‖) := mul_le_mul_of_nonneg_left (hc.bound ρ hρ) hc.error_nonneg
          _ = _ := (mul_assoc _ _ _).symm)
  | ite guard _ _ ht hf =>
      simp only [Bound] at ht hf ⊢
      split
      · exact ht
      · exact hf
  | forRange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc ih =>
      exact hc.fold List.nodup_range ih
  | forRange_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hc ih =>
      exact hc.fold List.nodup_range ih
  | forRangeH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc ih =>
      have hf := hc.fold List.nodup_range ih
      intro ρ hρ
      have hh := hf ρ hρ
      simpa only [eval_foldl_eq_foldr, c_eval] using! hh
  | forRangeDown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc ih =>
      exact hc.fold (by simpa using! List.nodup_range) ih
  | forRangeH_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hc ih =>
      have hf := hc.fold List.nodup_range ih
      intro ρ hρ
      have hh := hf ρ hρ
      simpa only [eval_foldl_eq_foldr, c_eval] using! hh
  | forRangeDown_exact _ _ _ _ _ _ _ _ _ _ _ _ hc ih =>
      exact hc.fold (by simpa using! List.nodup_range) ih

#verify_clean FormalRV.QParamSpecPPM.PendingCertificate.Certificate.graph
#verify_clean FormalRV.QParamSpecPPM.PendingCertificate.Certificate.sound

end FormalRV.QParamSpecPPM.PendingCertificate
