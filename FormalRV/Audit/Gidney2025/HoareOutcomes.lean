import FormalRV.Audit.Gidney2025.Semantic.MzOutcomes
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.ExpMeasure
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Basis.MxLCFold

/-!
# Gidney's parsed measurement and its Born column

The measurement loop carries its clean-record invariant through `Triple.range`. Its parsed
quantum assertion and its probability-one record assertion are checked on the same output.
Prepared contracts retain the exact zero initialization supplied by `Assertion.toVec`.
This module does not claim the top-level Ekerå–Håstad success bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareOutcomes

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Audit.Gidney2025.SemanticProof
open FormalRV.Audit.Gidney2025.MzOutcomes
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

/-- The actual parsed call lowers to the same cells used by the invariant proof. -/
theorem mzDescending_lower (dim W base stride cb fuel : Nat) (env : VarEnv) :
    (elabAt gGadgets [] (fuel + 6) env
      (.call "mzDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM)).toBaseCom
      [] dim env 0 = some (mzChain dim base stride cb W) := by
  have h : elabAt gGadgets [] (fuel + 6) env
      (.call "mzDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM) =
      unrollAsc (fun k ↦ Circ.mzInto (.lit (base + stride * k)) (.lit (cb + k))) W := by
    change unrollAsc _ (W - 0) = _
    congr 1
    funext k
    simp [Circ.mzInto, Circ.instantiate, Circ.substE, FormalRV.Symbolic.NExpr.subst, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  rw [h]
  exact FormalRV.QParam.ExE.toBaseCom_unrollAsc [] env 0 _
    (mzCell dim base stride cb) (fun k ↦ by
      simpa only [Nat.zero_add] using
        FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzInto_toBaseCom_cells
          dim [] env 0 (.lit (base + stride * k)) (.lit (cb + k))) W

/-- Coherence survives exactly when both basis labels agree on every measured bit.
The off-diagonal action is proved from the real measurement cell, not inferred from a basis row. -/
theorem mzDescending_pair (dim W base stride cb : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (f g : BasisFn)
    (hf : ∀ k, k < W → f (cb + k) = false)
    (hg : ∀ k, k < W → g (cb + k) = false) :
    Triple (fun ρ ↦ ρ = outerOf dim f g) (mzChain dim base stride cb W)
      (fun ρ ↦ ρ =
        (if ∀ k, k < W → f (base + stride * k) = g (base + stride * k)
          then (1 : ℂ) else 0) •
            outerOf dim (mzFold base stride cb W f) (mzFold base stride cb W g)) := by
  classical
  let σ : Nat → DensityMat dim := fun k ↦
    (if ∀ j, j < k → f (base + stride * j) = g (base + stride * j)
      then (1 : ℂ) else 0) •
        outerOf dim (mzFold base stride cb k f) (mzFold base stride cb k g)
  have hstep : ∀ k, k < W → Triple (fun ρ ↦ ρ = σ k) (mzCell dim base stride cb k)
      (fun ρ ↦ ρ = σ (k + 1)) := by
    intro k hk
    apply Triple.exactState
    have hfc := mzFold_slot_above base stride cb W hsep k (by omega) f k le_rfl hk
    have hgc := mzFold_slot_above base stride cb W hsep k (by omega) g k le_rfl hk
    have hfw := mzFold_wire_above base stride cb W hst hsep k (by omega) f k le_rfl hk
    have hgw := mzFold_wire_above base stride cb W hst hsep k (by omega) g k le_rfl hk
    dsimp only [σ]
    rw [c_eval_smul]
    change _ = _
    rw [show c_eval (mzCell dim base stride cb k)
        (outerOf dim (mzFold base stride cb k f) (mzFold base stride cb k g)) = _ from
      mzInto_pair_channel dim (base + stride * k) (cb + k) (hwd k hk)
        (by omega) (hsep k k hk hk) _ _ (hfc.trans (hf k hk)) (hgc.trans (hg k hk)),
      hfw, hgw, smul_smul, mzFold_succ, mzFold_succ]
    have hall : (∀ j, j < k + 1 → f (base + stride * j) = g (base + stride * j)) ↔
        (∀ j, j < k → f (base + stride * j) = g (base + stride * j)) ∧
          f (base + stride * k) = g (base + stride * k) := by
      constructor
      · intro h; exact ⟨fun j hj ↦ h j (by omega), h k (by omega)⟩
      · rintro ⟨h, he⟩ j hj
        by_cases hlast : j = k
        · simpa [hlast] using he
        · exact h j (by omega)
    change _ = (if _ then (1 : ℂ) else 0) •
      outerOf dim (mzAct base stride cb k (mzFold base stride cb k f))
        (mzAct base stride cb k (mzFold base stride cb k g))
    simp only [hall]
    split_ifs <;> simp_all [mzAct]
  have h := Triple.range (mzCell dim base stride cb) (fun k ρ ↦ ρ = σ k) W hstep
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl] at h
  exact h.conseq (fun ρ hp ↦ by simpa [σ, mzFold] using hp) (fun _ hp ↦ hp)

/-- An arbitrary finite coherent input is measured term by term, retaining every surviving
cross term. This is usable after a coherent arithmetic or phase-state proof. -/
theorem mzDescending_superposition (dim W base stride cb : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (L : ι → BasisFn)
    (hclean : ∀ a ∈ S, ∀ k, k < W → L a (cb + k) = false) :
    Triple (fun ρ ↦ ρ = superOf dim S α L) (mzChain dim base stride cb W)
      (fun ρ ↦ ρ = ∑ a ∈ S, ∑ b ∈ S,
        ((α a * star (α b)) *
          (if ∀ k, k < W → L a (base + stride * k) = L b (base + stride * k)
            then (1 : ℂ) else 0)) •
              outerOf dim (mzFold base stride cb W (L a)) (mzFold base stride cb W (L b))) := by
  classical
  apply Triple.exactState
  rw [superOf, c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [c_eval_smul, mzDescending_pair dim W base stride cb hst hwd hcd hsep
    (L a) (L b) (hclean a ha) (hclean b hb) _ rfl, smul_smul]

/-- Every measured source wire is zero after its trip, and later trips preserve it. -/
theorem mzFold_wire_zero (base stride cb N : Nat) (hst : 0 < stride)
    (hsep : ∀ a b : Nat, a < N → b < N → base + stride * a ≠ cb + b) :
    ∀ W, W ≤ N → ∀ (f : BasisFn) i, i < W →
      mzFold base stride cb W f (base + stride * i) = false := by
  intro W
  induction W with
  | zero => intro _ _ _ hi; omega
  | succ W ih =>
      intro hW f i hi
      rw [mzFold_succ]
      change update (update _ (cb + W) _) (base + stride * W) false
        (base + stride * i) = false
      by_cases he : i = W
      · subst i; exact update_eq ..
      · have hne : base + stride * i ≠ base + stride * W := by
          intro h
          exact he (Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel h))
        rw [update_neq _ _ _ _ hne, update_neq _ _ _ _ (hsep i W (by omega) (by omega))]
        exact ih (by omega) f i (by omega)

/-- At an explicitly instantiated source binder, reset and readout hold on the same run.
The prepared input includes clean records; this theorem does not infer them from support alone. -/
theorem mzDescending_prepared_semantic (de : DefEnv) (F : Nat) (c : Ctx)
    (dim W base stride cb x : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (hB : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "base") = (base : ℂ))
    (hHi : SExpr.evalF de F (c.withVar "x" (x : ℂ))
      ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "W"))) =
        ((base + stride * W : Nat) : ℂ))
    (hSt : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "stride") = (stride : ℂ))
    (hW : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "W") = (W : ℂ))
    (hcb : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "cb") = (cb : ℂ))
    (hx : toN (SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "x")) = x)
    (hRec : (c.withVar "x" (x : ℂ)).recBase = 0) :
    Triple (PreparedInput de F (c.withVar "x" (x : ℂ)) dim gMzDescendingReq.assumes)
      (mzChain dim base stride cb W)
      (SemanticPost gMzDescendingReq de F (c.withVar "x" (x : ℂ)) dim) := by
  let cx := c.withVar "x" (x : ℂ)
  have hwires : Band.wires de F cx mzBand = strideWires base stride W := by
    rw [mzBand, wires_strided_q de F cx _ _ _ base (base + stride * W) stride
      hB hHi hSt hst, Nat.add_sub_cancel_left, stride_cells W stride hst]
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "x") mzBand)) =
      f_to_vec dim (mzEnc base stride W x) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, mzEnc]
    rw [show toN (SExpr.evalF de F cx (.var "x")) = x from hx]
  have hchan : c_eval (mzChain dim base stride cb W) (pureOf dim (mzEnc base stride W x)) =
      pureOf dim (mzFold base stride cb W (mzEnc base stride W x)) :=
    mzDescChan dim base stride cb W hst hwd hcd hsep W le_rfl _
      (fun i hi ↦ mzEnc_offBand base stride W x cb i hi hsep)
  rintro ρ ⟨pre, hp, rfl⟩
  have hp' : pre = { ket := .w (.ketE (.var "x") mzBand) } :=
    Option.some.inj (hp.symm.trans mz_assumes)
  subst pre
  change SemanticPost gMzDescendingReq de F cx dim
    (c_eval (mzChain dim base stride cb W)
      (Ket.toVec de F cx dim (.w (.ketE (.var "x") mzBand)) *
        (Ket.toVec de F cx dim (.w (.ketE (.var "x") mzBand)))ᴴ))
  rw [hvec]
  refine ⟨⟨?_, ?_⟩, mzDescending_outcomes de F c dim W base stride cb x
    hst hwd hcd hsep hW hcb hx hRec⟩
  · change satisfiesWriter de F cx dim (.ketConst false mzBand) _
    apply satisfiesWriter_ketConst_of_support de F cx dim mzBand false _ _
      (outer_conjTranspose _)
    intro q hq
    rw [hwires] at hq
    simp only [strideWires, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    change BaseUCom.proj (base + stride * i) dim false *
      c_eval (mzChain dim base stride cb W) (pureOf dim (mzEnc base stride W x)) =
      c_eval (mzChain dim base stride cb W) (pureOf dim (mzEnc base stride W x))
    rw [hchan]
    exact MzOutcomes.proj_pureOf dim _ (hwd i hi) false _
      (mzFold_wire_zero base stride cb W hst hsep W le_rfl _ i hi)
  · change cregHolds de F cx dim _ []
    simp [cregHolds]

/-- The joint parsed assertion/outcome proof, attached to the actual source call. -/
theorem mzDescending_prepared_parsedCall (de : DefEnv) (F : Nat) (c : Ctx)
    (dim W base stride cb x fuel : Nat) (env : VarEnv)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (hB : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "base") = (base : ℂ))
    (hHi : SExpr.evalF de F (c.withVar "x" (x : ℂ))
      ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "W"))) =
        ((base + stride * W : Nat) : ℂ))
    (hSt : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "stride") = (stride : ℂ))
    (hW : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "W") = (W : ℂ))
    (hcb : SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "cb") = (cb : ℂ))
    (hx : toN (SExpr.evalF de F (c.withVar "x" (x : ℂ)) (.var "x")) = x)
    (hRec : (c.withVar "x" (x : ℂ)).recBase = 0) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (fuel + 6) env
        (.call "mzDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM)).toBaseCom
        [] dim env 0 = some C ∧
      Triple (PreparedInput de F (c.withVar "x" (x : ℂ)) dim gMzDescendingReq.assumes) C
        (SemanticPost gMzDescendingReq de F (c.withVar "x" (x : ℂ)) dim) :=
  ⟨_, mzDescending_lower dim W base stride cb fuel env,
    mzDescending_prepared_semantic de F c dim W base stride cb x
      hst hwd hcd hsep hB hHi hSt hW hcb hx hRec⟩

/-- Cross terms with different measured words are actually removed. This fails for a
hypothetical replacement of measurement by a reversible copy. -/
theorem mzDescending_kills_distinct (dim W base stride cb : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (f g : BasisFn)
    (hf : ∀ k, k < W → f (cb + k) = false)
    (hg : ∀ k, k < W → g (cb + k) = false)
    (hdiff : ∃ k, k < W ∧ f (base + stride * k) ≠ g (base + stride * k)) :
    c_eval (mzChain dim base stride cb W) (outerOf dim f g) = 0 := by
  classical
  rw [mzDescending_pair dim W base stride cb hst hwd hcd hsep f g hf hg _ rfl]
  obtain ⟨k, hk, hne⟩ := hdiff
  rw [if_neg (fun h ↦ hne (h k hk)), zero_smul]

/-- Clean record support suffices to reset the source band in an arbitrary surrounding
state. No basis preparation, independence, or purity is assumed. -/
theorem mzDescending_universal (dim W base stride cb : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b) :
    Triple (satCells dim ((List.range W).map (fun k ↦ (cb + k, false))))
      (mzChain dim base stride cb W)
      (satCells dim ((List.range W).map (fun k ↦ (base + stride * k, false)))) := by
  apply triple_of_pair_support
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hk' := List.mem_range.mp hk
    dsimp
    omega
  · intro f g hf hg
    have hf' : ∀ k, k < W → f (cb + k) = false := fun k hk ↦
      hf _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hg' : ∀ k, k < W → g (cb + k) = false := fun k hk ↦
      hg _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    rw [mzDescending_pair dim W base stride cb hst hwd hcd hsep f g hf' hg' _ rfl]
    apply satCells_smul
    apply satCells_outerOf
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact hwd k (List.mem_range.mp hk)
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact mzFold_wire_zero base stride cb W hst hsep W le_rfl f k
        (List.mem_range.mp hk)
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact mzFold_wire_zero base stride cb W hst hsep W le_rfl g k
        (List.mem_range.mp hk)

/-- The universal reset contract is attached to the actual parsed source call. -/
theorem mzDescending_universal_parsedCall (dim W base stride cb fuel : Nat) (env : VarEnv)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (fuel + 6) env
        (.call "mzDescending" [.lit W, .lit base, .lit stride, .lit cb] .idM)).toBaseCom
        [] dim env 0 = some C ∧
      Triple (satCells dim ((List.range W).map (fun k ↦ (cb + k, false)))) C
        (satCells dim ((List.range W).map (fun k ↦ (base + stride * k, false)))) :=
  ⟨_, mzDescending_lower dim W base stride cb fuel env,
    mzDescending_universal dim W base stride cb hst hwd hcd hsep⟩

/-- The parsed assumes/ensures contract now applies to arbitrary supported inputs when
record cleanliness is supplied explicitly by the caller. Its absolute Born claim is separate. -/
theorem mzDescending_local_assertions (de : DefEnv) (F : Nat) (c : Ctx)
    (dim W base stride cb : Nat)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (hB : SExpr.evalF de F c (.var "base") = (base : ℂ))
    (hHi : SExpr.evalF de F c
      ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "W"))) =
        ((base + stride * W : Nat) : ℂ))
    (hSt : SExpr.evalF de F c (.var "stride") = (stride : ℂ)) :
    Triple (fun ρ ↦ AssertionHolds de F c dim gMzDescendingReq.assumes ρ ∧
        satCells dim ((List.range W).map (fun k ↦ (cb + k, false))) ρ)
      (mzChain dim base stride cb W) (AssertionHolds de F c dim gMzDescendingReq.ensures) := by
  have hwires : Band.wires de F c mzBand = strideWires base stride W := by
    rw [mzBand, wires_strided_q de F c _ _ _ base (base + stride * W) stride
      hB hHi hSt hst, Nat.add_sub_cancel_left, stride_cells W stride hst]
  have hcells : writerCells de F c (.ketConst false mzBand) =
      (List.range W).map (fun k ↦ (base + stride * k, false)) := by
    have hmap := congrArg (List.map (fun q : Nat ↦ (q, false)))
      (List.zipIdx_map_fst 0 (Band.wires de F c mzBand))
    simp only [List.map_map, Function.comp_def] at hmap
    rw [writerCells, hmap, hwires]
    simp only [strideWires, List.map_map, Function.comp_def]
  intro ρ hρ
  have hreset := mzDescending_universal dim W base stride cb hst hwd hcd hsep ρ hρ.2
  change satisfiesWriter de F c dim (.ketConst false mzBand) _
  apply (satisfiesWriter_iff_satCells de F c dim (.ketConst false mzBand) rfl _).mpr
  rwa [hcells]

#verify_clean mzDescending_universal
#verify_clean mzDescending_universal_parsedCall
#verify_clean mzDescending_local_assertions

#verify_clean mzDescending_lower
#verify_clean mzDescending_pair
#verify_clean mzDescending_superposition
#verify_clean mzFold_wire_zero
#verify_clean mzDescending_prepared_semantic
#verify_clean mzDescending_prepared_parsedCall
#verify_clean mzDescending_kills_distinct

end FormalRV.Audit.Gidney2025.HoareOutcomes
