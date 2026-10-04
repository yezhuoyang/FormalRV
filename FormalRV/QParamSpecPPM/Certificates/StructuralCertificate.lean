import FormalRV.QParamSpecPPM.Certificates.StructuralApproximation

/-!
# Local proofs encapsulated through preserved program structure

`Derivation` is a proof certificate for the existing source and allocated target circuits.
Its only semantic leaves come from an explicitly chosen local-rule library. Every sequence,
parameter branch, embedding, and loop derives its parent capsule from child certificates.
In particular no constructor accepts a claimed approximation of its composed parent.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.StructuralCertificate

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.StructuralApproximation
open scoped Matrix.Norms.L2Operator

/-- The interface of a local, separately proved compilation-rule library. -/
abbrev LeafRule (dim : Nat) := VarEnv → Nat → Nat → List Nat → Circ → Circ →
  BaseCom dim → BaseCom dim → (DensityMat dim → DensityMat dim) → ℝ → Prop

/-- Nonsemantic approximation obligations at a sequence boundary. These are the existing
cleanliness, junk-commutation, and amplification hypotheses; neither child bound is included. -/
structure SeqConditions {dim : Nat} (W W₁ W₂ : List Nat) (Cp₁ Cs₂ : BaseCom dim)
    (J₁ J₂ : DensityMat dim → DensityMat dim) (ε₂ K₁ L₂ : ℝ) : Prop where
  commutes : JunkCommutesWith J₁ Cs₂
  initial : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ
  preserves : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ)
  error_nonneg : 0 ≤ ε₂
  ideal_amp_nonneg : 0 ≤ L₂
  target_bound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp₁ ρ‖ ≤ K₁ * ‖ρ‖
  ideal_lipschitz : ∀ σ τ,
    ‖J₂ (c_eval Cs₂ σ) - J₂ (c_eval Cs₂ τ)‖ ≤ L₂ * ‖σ - τ‖

/-- Conditions at a classical-record branch, including the branch on which no gadget runs. -/
structure CifConditions {dim : Nat} (record : Nat) (W Wb : List Nat)
    (J : DensityMat dim → DensityMat dim) (ε K : ℝ) : Prop where
  error_nonneg : 0 ≤ ε
  clean : ∀ ρ, CleanOn dim W ρ → CleanOn dim Wb
    (BaseUCom.proj record dim true * ρ * (BaseUCom.proj record dim true).conjTranspose)
  bound : ∀ ρ, CleanOn dim W ρ →
    ‖BaseUCom.proj record dim true * ρ * (BaseUCom.proj record dim true).conjTranspose‖ ≤
      K * ‖ρ‖
  additive : ∀ σ τ, J (σ + τ) = J σ + J τ
  untaken : ∀ ρ, CleanOn dim W ρ →
    J (BaseUCom.proj record dim false * ρ * (BaseUCom.proj record dim false).conjTranspose) =
      BaseUCom.proj record dim false * ρ * (BaseUCom.proj record dim false).conjTranspose

/-- A structural proof tree. Loop children are the same body at each bound parameter value,
not an unrolled replacement of the source or target AST. -/
inductive Derivation (dim : Nat) (aenv : ArrEnv) (Leaf : LeafRule dim) :
    VarEnv → Nat → Nat → List Nat → Circ → Circ → BaseCom dim → BaseCom dim →
      (DensityMat dim → DensityMat dim) → ℝ → Prop where
  | leaf {env po so W p s Cp Cs J ε} (h : Leaf env po so W p s Cp Cs J ε) :
      Derivation dim aenv Leaf env po so W p s Cp Cs J ε
  | seq {env po so W W₁ W₂ p₁ p₂ s₁ s₂ Cp₁ Cp₂ Cs₁ Cs₂ J₁ J₂ ε₁ ε₂ K₁ L₂}
      (ha : Derivation dim aenv Leaf env po so W₁ p₁ s₁ Cp₁ Cs₁ J₁ ε₁)
      (hb : Derivation dim aenv Leaf env po so W₂ p₂ s₂ Cp₂ Cs₂ J₂ ε₂)
      (hc : SeqConditions W W₁ W₂ Cp₁ Cs₂ J₁ J₂ ε₂ K₁ L₂) :
      Derivation dim aenv Leaf env po so W (.seq p₁ p₂) (.seq s₁ s₂)
        (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁)
  | ite {env po so W pt pf st sf Cpt Cpf Cst Csf Jt Jf εt εf} (b : GPred)
      (ht : Derivation dim aenv Leaf env po so W pt st Cpt Cst Jt εt)
      (hf : Derivation dim aenv Leaf env po so W pf sf Cpf Csf Jf εf) :
      Derivation dim aenv Leaf env po so W (.ite b pt pf) (.ite b st sf)
        (if b.eval env aenv then Cpt else Cpf) (if b.eval env aenv then Cst else Csf)
        (if b.eval env aenv then Jt else Jf) (if b.eval env aenv then εt else εf)
  | embed {env po so W p s Cp Cs J ε} (pt st : GExpr)
      (h : Derivation dim aenv Leaf env (po + pt.eval env aenv) (so + st.eval env aenv)
        W p s Cp Cs J ε) :
      Derivation dim aenv Leaf env po so W (.embed pt p) (.embed st s) Cp Cs J ε
  | cif {env po so W Wb p s Cp Cs J ε K} (record : GExpr)
      (hb : Derivation dim aenv Leaf env po so Wb p s Cp Cs J ε)
      (hc : CifConditions (record.eval env aenv) W Wb J ε K) :
      Derivation dim aenv Leaf env po so W (.cif record p) (.cif record s)
        (Com.meas (record.eval env aenv) Cp Com.cskip)
        (Com.meas (record.eval env aenv) Cs Com.cskip) J (ε * K)
  | forRange {env po so p s} (v : String) (lo hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
      (hb : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
        Derivation dim aenv Leaf ((v, lo.eval env aenv + k) :: env) po so
          (W k) p s (F k) (S k) (Jf k) (ε k))
      (hc : LoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
        F S Jf W ε L K W0) :
      Derivation dim aenv Leaf env po so W0 (.forRange v lo hi p) (.forRange v lo hi s)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Com.useq acc (F k)) Com.cskip)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => Com.useq acc (S k)) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id)
        (errorFoldL ε L K (List.range (hi.eval env aenv - lo.eval env aenv)) 0 1)
  | forRangeH {env po so p s} (v : String) (lo hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
      (hb : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
        Derivation dim aenv Leaf ((v, lo.eval env aenv + k) :: env) po so
          (W k) p s (F k) (S k) (Jf k) (ε k))
      (hc : LoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
        F S Jf W ε L K W0) :
      Derivation dim aenv Leaf env po so W0 (.forRangeH v lo hi p) (.forRangeH v lo hi s)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Com.useq (F k) acc) Com.cskip)
        ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k acc => Com.useq (S k) acc) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id)
        (errorFoldL ε L K (List.range (hi.eval env aenv - lo.eval env aenv)) 0 1)
  | forRangeDown {env po so p s} (v : String) (hi : GExpr)
      (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
      (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
      (hb : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
        Derivation dim aenv Leaf ((v, k) :: env) po so (W k) p s (F k) (S k) (Jf k) (ε k))
      (hc : LoopConditions (List.range (hi.eval env aenv)).reverse F S Jf W ε L K W0) :
      Derivation dim aenv Leaf env po so W0 (.forRangeDown v hi p) (.forRangeDown v hi s)
        ((List.range (hi.eval env aenv)).reverse.foldl
          (fun acc k => Com.useq acc (F k)) Com.cskip)
        ((List.range (hi.eval env aenv)).reverse.foldl
          (fun acc k => Com.useq acc (S k)) Com.cskip)
        (junkFoldL Jf (List.range (hi.eval env aenv)).reverse id)
        (errorFoldL ε L K (List.range (hi.eval env aenv)).reverse 0 1)

/-- Gate-by-gate correctness encapsulates through arbitrary nested preserved structure.
The only correctness premise supplied by a rule library is its LOCAL leaf theorem. -/
theorem Derivation.sound {dim : Nat} {aenv : ArrEnv} {Leaf : LeafRule dim}
    (hleaf : ∀ env po so W p s Cp Cs J ε, Leaf env po so W p s Cp Cs J ε →
      Capsule aenv dim env po so W p s Cp Cs J ε)
    {env po so W p s Cp Cs J ε}
    (h : Derivation dim aenv Leaf env po so W p s Cp Cs J ε) :
    Capsule aenv dim env po so W p s Cp Cs J ε := by
  induction h with
  | leaf hl => exact hleaf _ _ _ _ _ _ _ _ _ _ hl
  | seq ha hb hc iha ihb =>
      exact Capsule.seq iha ihb hc.commutes hc.initial hc.preserves hc.error_nonneg
        hc.ideal_amp_nonneg hc.target_bound hc.ideal_lipschitz
  | ite b ht hf iht ihf => exact Capsule.ite b iht ihf
  | embed pt st h ih => exact Capsule.embed pt st ih
  | cif record hb hc ih =>
      exact Capsule.cif record ih hc.error_nonneg hc.clean hc.bound hc.additive hc.untaken
  | forRange v lo hi F S Jf W ε L K W0 hb hc ih =>
      exact Capsule.forRange v lo hi F S Jf W ε L K W0 ih hc
  | forRangeH v lo hi F S Jf W ε L K W0 hb hc ih =>
      exact Capsule.forRangeH v lo hi F S Jf W ε L K W0 ih hc
  | forRangeDown v hi F S Jf W ε L K W0 hb hc ih =>
      exact Capsule.forRangeDown v hi F S Jf W ε L K W0 ih hc

#verify_clean FormalRV.QParamSpecPPM.StructuralCertificate.Derivation.sound

end FormalRV.QParamSpecPPM.StructuralCertificate
