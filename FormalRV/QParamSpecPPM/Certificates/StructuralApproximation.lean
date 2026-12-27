import FormalRV.QParamSpecPPM.Semantics.Approximation
import FormalRV.QParamSpecPPM.Semantics.FoldInduction

/-!
# Structural approximation through the existing circuit interpreter

Every capsule records successful source and target `Circ.toBaseCom` results. The rules below
derive the parent result from child capsules; no parent semantic-correctness premise occurs.
Parameter loops retain their exact index order and environment updates, and `forRangeH` keeps
the interpreter's right-associated syntax. Quantum reasoning reuses `CleanLowering` and
`Approximation`, including their explicit amplification and resource-junk hypotheses.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.StructuralApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.Junk
open scoped Matrix.Norms.L2Operator

/-- A successful pair of existing denotations and its local clean-input quantum bound.
Source and allocated target offsets remain separate. -/
structure Capsule (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (pOff sOff : Nat)
    (W : List Nat) (p s : Circ) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε : ℝ) : Prop where
  target_denote : p.toBaseCom aenv dim env pOff = some Cp
  source_denote : s.toBaseCom aenv dim env sOff = some Cs
  approximation : ApproxLowersUpToJunkOn W Cp Cs J ε

namespace Capsule

variable {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {pOff sOff : Nat}

/-- Sequence capsules using exactly the existing cleanliness and amplification obligations. -/
theorem seq {W W₁ W₂ : List Nat} {p₁ p₂ s₁ s₂ : Circ}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₁ J₂ : DensityMat dim → DensityMat dim}
    {ε₁ ε₂ K₁ L₂ : ℝ}
    (h₁ : Capsule aenv dim env pOff sOff W₁ p₁ s₁ Cp₁ Cs₁ J₁ ε₁)
    (h₂ : Capsule aenv dim env pOff sOff W₂ p₂ s₂ Cp₂ Cs₂ J₂ ε₂)
    (hcomm : JunkCommutesWith J₁ Cs₂)
    (hW₁ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₁ ρ)
    (hpres : ∀ ρ, CleanOn dim W ρ → CleanOn dim W₂ (c_eval Cp₁ ρ))
    (hε₂ : 0 ≤ ε₂) (hL₂ : 0 ≤ L₂)
    (hbound : ∀ ρ, CleanOn dim W ρ → ‖c_eval Cp₁ ρ‖ ≤ K₁ * ‖ρ‖)
    (hlip : ∀ σ τ, ‖J₂ (c_eval Cs₂ σ) - J₂ (c_eval Cs₂ τ)‖ ≤ L₂ * ‖σ - τ‖) :
    Capsule aenv dim env pOff sOff W (.seq p₁ p₂) (.seq s₁ s₂)
      (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) (L₂ * ε₁ + ε₂ * K₁) where
  target_denote := by simp only [Circ.toBaseCom, h₁.target_denote, h₂.target_denote]
  source_denote := by simp only [Circ.toBaseCom, h₁.source_denote, h₂.source_denote]
  approximation := approxLowersUpToJunkOn_useq h₁.approximation h₂.approximation
    hcomm hW₁ hpres hε₂ hL₂ hbound hlip

/-- A parameter predicate selects the same source and target branch, including its error.
This is a parameter branch, not a quantum measurement or a classical-record branch. -/
theorem ite {W : List Nat} (b : GPred) {pt pf st sf : Circ}
    {Cpt Cpf Cst Csf : BaseCom dim} {Jt Jf : DensityMat dim → DensityMat dim}
    {εt εf : ℝ}
    (ht : Capsule aenv dim env pOff sOff W pt st Cpt Cst Jt εt)
    (hf : Capsule aenv dim env pOff sOff W pf sf Cpf Csf Jf εf) :
    Capsule aenv dim env pOff sOff W (.ite b pt pf) (.ite b st sf)
      (if b.eval env aenv then Cpt else Cpf) (if b.eval env aenv then Cst else Csf)
      (if b.eval env aenv then Jt else Jf) (if b.eval env aenv then εt else εf) := by
  cases hb : b.eval env aenv with
  | false =>
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Circ.toBaseCom, hb, Bool.false_eq_true, ↓reduceIte] using! hf.target_denote
      · simpa only [Circ.toBaseCom, hb, Bool.false_eq_true, ↓reduceIte] using! hf.source_denote
      · simpa only [hb, Bool.false_eq_true, ↓reduceIte] using! hf.approximation
  | true =>
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Circ.toBaseCom, hb, ↓reduceIte] using! ht.target_denote
      · simpa only [Circ.toBaseCom, hb, ↓reduceIte] using! ht.source_denote
      · simpa only [hb, ↓reduceIte] using! ht.approximation

/-- Embedding uses each interpreter's actual updated offset. Record indices are not shifted. -/
theorem embed {W : List Nat} (po so : GExpr) {p s : Circ}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : Capsule aenv dim env (pOff + po.eval env aenv) (sOff + so.eval env aenv)
      W p s Cp Cs J ε) :
    Capsule aenv dim env pOff sOff W (.embed po p) (.embed so s) Cp Cs J ε :=
  ⟨h.target_denote, h.source_denote, h.approximation⟩

/-- A classical-record guard projects onto the taken branch. Junk must distribute over the
branch sum and leave the untaken branch unchanged; projected-input cleanliness and norm
amplification are explicit. No record index is shifted by either data offset. -/
theorem cif {W Wb : List Nat} (c : GExpr) {p s : Circ}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K : ℝ}
    (h : Capsule aenv dim env pOff sOff Wb p s Cp Cs J ε)
    (hε : 0 ≤ ε)
    (hclean : ∀ ρ, CleanOn dim W ρ → CleanOn dim Wb
      (BaseUCom.proj (c.eval env aenv) dim true * ρ *
        (BaseUCom.proj (c.eval env aenv) dim true).conjTranspose))
    (hbound : ∀ ρ, CleanOn dim W ρ →
      ‖BaseUCom.proj (c.eval env aenv) dim true * ρ *
        (BaseUCom.proj (c.eval env aenv) dim true).conjTranspose‖ ≤ K * ‖ρ‖)
    (hadd : ∀ σ τ, J (σ + τ) = J σ + J τ)
    (hfalse : ∀ ρ, CleanOn dim W ρ → J
      (BaseUCom.proj (c.eval env aenv) dim false * ρ *
        (BaseUCom.proj (c.eval env aenv) dim false).conjTranspose) =
      BaseUCom.proj (c.eval env aenv) dim false * ρ *
        (BaseUCom.proj (c.eval env aenv) dim false).conjTranspose) :
    Capsule aenv dim env pOff sOff W (.cif c p) (.cif c s)
      (Com.meas (c.eval env aenv) Cp Com.cskip)
      (Com.meas (c.eval env aenv) Cs Com.cskip) J (ε * K) where
  target_denote := by simp only [Circ.toBaseCom, h.target_denote]
  source_denote := by simp only [Circ.toBaseCom, h.source_denote]
  approximation := by
    intro ρ hρ
    simp only [c_eval, hadd, hfalse ρ hρ, add_sub_add_right_eq_sub]
    calc
      _ ≤ ε * ‖BaseUCom.proj (c.eval env aenv) dim true * ρ *
          (BaseUCom.proj (c.eval env aenv) dim true).conjTranspose‖ :=
        h.approximation _ (hclean ρ hρ)
      _ ≤ ε * (K * ‖ρ‖) := mul_le_mul_of_nonneg_left (hbound ρ hρ) hε
      _ = (ε * K) * ‖ρ‖ := (mul_assoc _ _ _).symm

end Capsule

/-- Successful admitted iterations can replace their Option denotations in a left fold.
This extends the existing all-`some` fold lemma to membership-scoped premises. -/
theorem option_foldl_of_some {dim : Nat} (B : Nat → Option (BaseCom dim))
    (F : Nat → BaseCom dim) (l : List Nat) (A : BaseCom dim)
    (h : ∀ k ∈ l, B k = some (F k)) :
    l.foldl (fun acc k => match acc, B k with
      | some x, some y => some (Com.useq x y)
      | _, _ => none) (some A) = some (l.foldl (fun acc k => Com.useq acc (F k)) A) := by
  have hsame : l.foldl (fun acc k => match acc, B k with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some A) =
      l.foldl (fun acc k => match acc, some (F k) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some A) := by
    induction l generalizing A with
    | nil => rfl
    | cons k ks ih =>
        simp only [List.foldl_cons, h k List.mem_cons_self]
        exact ih _ (fun j hj => h j (List.mem_cons_of_mem k hj))
  rw [hsame]
  exact FoldInduction.foldl_option_some F l A

/-- Successful admitted iterations preserve the interpreter's right-fold association. -/
theorem option_foldr_of_some {dim : Nat} (B : Nat → Option (BaseCom dim))
    (F : Nat → BaseCom dim) (l : List Nat) (A : BaseCom dim)
    (h : ∀ k ∈ l, B k = some (F k)) :
    l.foldr (fun k acc => match B k, acc with
      | some x, some y => some (Com.useq x y)
      | _, _ => none) (some A) = some (l.foldr (fun k acc => Com.useq (F k) acc) A) := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldr_cons, h k List.mem_cons_self,
        ih (fun j hj => h j (List.mem_cons_of_mem k hj))]

/-- Left and right folds are equal as channels, with a general prefix on the left.
The result does not assert a false equality between their different `BaseCom` syntax trees. -/
theorem eval_foldl_eq_foldr {dim : Nat} (F : Nat → BaseCom dim) (l : List Nat)
    (A : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (l.foldl (fun acc k => Com.useq acc (F k)) A) ρ =
      c_eval (l.foldr (fun k acc => Com.useq (F k) acc) Com.cskip) (c_eval A ρ) := by
  induction l generalizing A with
  | nil => rfl
  | cons k ks ih =>
      simpa only [List.foldl_cons, List.foldr_cons, c_eval_useq] using! ih (Com.useq A (F k))

/-- Per-loop side conditions reused from the existing approximate clean fold. Clean initial
wires and preservation remain explicit; no data-wire distinctness is required. -/
structure LoopConditions {dim : Nat} (l : List Nat) (F S : Nat → BaseCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat)
    (ε L K : Nat → ℝ) (W0 : List Nat) : Prop where
  commutes : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (S j)
  preserves : ∀ k ∈ l, ∀ j ∈ l, j ≠ k → ∀ ρ, CleanOn dim (W k) ρ →
    CleanOn dim (W j) ρ → CleanOn dim (W j) (c_eval (F k) ρ)
  error_nonneg : ∀ k ∈ l, 0 ≤ ε k
  ideal_amp_nonneg : ∀ k ∈ l, 0 ≤ L k
  target_amp_nonneg : ∀ k ∈ l, 0 ≤ K k
  target_bound : ∀ k ∈ l, ∀ ρ, CleanOn dim (W k) ρ → ‖c_eval (F k) ρ‖ ≤ K k * ‖ρ‖
  ideal_lipschitz : ∀ k ∈ l, ∀ σ τ,
    ‖Jf k (c_eval (S k) σ) - Jf k (c_eval (S k) τ)‖ ≤ L k * ‖σ - τ‖
  clean_initial : ∀ k ∈ l, ∀ w ∈ W k, w ∈ W0

/-- Assemble only the semantic part of a loop from its child approximations and conditions. -/
theorem LoopConditions.fold {dim : Nat} {l : List Nat} {F S : Nat → BaseCom dim}
    {Jf : Nat → DensityMat dim → DensityMat dim} {W : Nat → List Nat}
    {ε L K : Nat → ℝ} {W0 : List Nat} (h : LoopConditions l F S Jf W ε L K W0)
    (hnd : l.Nodup) (hleaf : ∀ k ∈ l, ApproxLowersUpToJunkOn (W k) (F k) (S k) (Jf k) (ε k)) :
    ApproxLowersUpToJunkOn W0 (l.foldl (fun acc k => Com.useq acc (F k)) Com.cskip)
      (l.foldl (fun acc k => Com.useq acc (S k)) Com.cskip) (junkFoldL Jf l id)
      (errorFoldL ε L K l 0 1) :=
  approxLowersUpToJunkOn_foldl F S Jf W ε L K l hnd hleaf h.commutes h.preserves
    h.error_nonneg h.ideal_amp_nonneg h.target_amp_nonneg h.target_bound h.ideal_lipschitz
    Com.cskip Com.cskip id W0 0 1
    (approxLowersUpToJunkOn_of_exact (lowersUpToJunkOn_refl W0 Com.cskip))
    (fun _ _ => junkCommutesWith_id _)
    (fun k hk _ hρ => cleanOn_mono (h.clean_initial k hk) hρ)
    (fun _ _ => by simp [c_eval])

namespace Capsule

variable {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {pOff sOff : Nat}

/-- Ascending half-open loops use `lo + k` in the body environment, exactly as `toBaseCom`. -/
theorem forRange (v : String) (lo hi : GExpr) {p s : Circ}
    (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
    (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
    (hc : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
      Capsule aenv dim ((v, lo.eval env aenv + k) :: env) pOff sOff
        (W k) p s (F k) (S k) (Jf k) (ε k))
    (hs : LoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
      F S Jf W ε L K W0) :
    Capsule aenv dim env pOff sOff W0 (.forRange v lo hi p) (.forRange v lo hi s)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => Com.useq acc (F k)) Com.cskip)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => Com.useq acc (S k)) Com.cskip)
      (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id)
      (errorFoldL ε L K (List.range (hi.eval env aenv - lo.eval env aenv)) 0 1) where
  target_denote := option_foldl_of_some _ F _ _ (fun k hk => (hc k hk).target_denote)
  source_denote := option_foldl_of_some _ S _ _ (fun k hk => (hc k hk).source_denote)
  approximation := hs.fold List.nodup_range (fun k hk => (hc k hk).approximation)

/-- Head-first loops keep their right-associated parent denotation while reusing the same
local clean-input proof in execution order. -/
theorem forRangeH (v : String) (lo hi : GExpr) {p s : Circ}
    (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
    (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
    (hc : ∀ k ∈ List.range (hi.eval env aenv - lo.eval env aenv),
      Capsule aenv dim ((v, lo.eval env aenv + k) :: env) pOff sOff
        (W k) p s (F k) (S k) (Jf k) (ε k))
    (hs : LoopConditions (List.range (hi.eval env aenv - lo.eval env aenv))
      F S Jf W ε L K W0) :
    Capsule aenv dim env pOff sOff W0 (.forRangeH v lo hi p) (.forRangeH v lo hi s)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => Com.useq (F k) acc) Com.cskip)
      ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => Com.useq (S k) acc) Com.cskip)
      (junkFoldL Jf (List.range (hi.eval env aenv - lo.eval env aenv)) id)
      (errorFoldL ε L K (List.range (hi.eval env aenv - lo.eval env aenv)) 0 1) where
  target_denote := option_foldr_of_some _ F _ _ (fun k hk => (hc k hk).target_denote)
  source_denote := option_foldr_of_some _ S _ _ (fun k hk => (hc k hk).source_denote)
  approximation := by
    intro ρ hρ
    have h := hs.fold List.nodup_range (fun k hk => (hc k hk).approximation) ρ hρ
    simpa only [eval_foldl_eq_foldr, c_eval] using! h

/-- Descending loops retain the reversed index order and bind the body variable to `k`. -/
theorem forRangeDown (v : String) (hi : GExpr) {p s : Circ}
    (F S : Nat → BaseCom dim) (Jf : Nat → DensityMat dim → DensityMat dim)
    (W : Nat → List Nat) (ε L K : Nat → ℝ) (W0 : List Nat)
    (hc : ∀ k ∈ (List.range (hi.eval env aenv)).reverse,
      Capsule aenv dim ((v, k) :: env) pOff sOff (W k) p s (F k) (S k) (Jf k) (ε k))
    (hs : LoopConditions (List.range (hi.eval env aenv)).reverse F S Jf W ε L K W0) :
    Capsule aenv dim env pOff sOff W0 (.forRangeDown v hi p) (.forRangeDown v hi s)
      ((List.range (hi.eval env aenv)).reverse.foldl
        (fun acc k => Com.useq acc (F k)) Com.cskip)
      ((List.range (hi.eval env aenv)).reverse.foldl
        (fun acc k => Com.useq acc (S k)) Com.cskip)
      (junkFoldL Jf (List.range (hi.eval env aenv)).reverse id)
      (errorFoldL ε L K (List.range (hi.eval env aenv)).reverse 0 1) where
  target_denote := option_foldl_of_some _ F _ _ (fun k hk => (hc k hk).target_denote)
  source_denote := option_foldl_of_some _ S _ _ (fun k hk => (hc k hk).source_denote)
  approximation := hs.fold (by simpa using! (List.nodup_range (n := hi.eval env aenv)))
    (fun k hk => (hc k hk).approximation)

end Capsule

#verify_clean FormalRV.QParamSpecPPM.StructuralApproximation.Capsule.seq
#verify_clean FormalRV.QParamSpecPPM.StructuralApproximation.Capsule.ite
#verify_clean FormalRV.QParamSpecPPM.StructuralApproximation.Capsule.forRange
#verify_clean FormalRV.QParamSpecPPM.StructuralApproximation.Capsule.forRangeH
#verify_clean FormalRV.QParamSpecPPM.StructuralApproximation.Capsule.forRangeDown

end FormalRV.QParamSpecPPM.StructuralApproximation
