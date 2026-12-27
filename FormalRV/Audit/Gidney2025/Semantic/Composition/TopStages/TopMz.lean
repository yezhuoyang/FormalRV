import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopCross
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareMzFramedRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.HoareOnePrimeTools
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeCanon

/-!
# Measured stage `mzDescending` on the branch invariant

This module reads the measured stage `mzDescending` on the branch invariant from its parsed row alone
(`mz_stage`). Two members measuring one word move by the row's polarized pair rows (`mz_pairs`); two
members measuring different words have a cross term that positivity sends onto the off-diagonal entries
between their two outputs, and those differ on a record, so forgetting the records `mzR` clears it. The
output label `mzOut` has the rail cleared and its word recorded.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareLoop3Coherent (BrInv)
open HoareMzFramedRow (mzRow lin lout fam inW outW)
open HoareReadoutContracts (Geometry names)

/-- `c_eval` commutes with the adjoint on every matrix -/
theorem ceval_herm {dim : Nat} (C : BaseCom dim) (X : DensityMat dim) :
    c_eval C Xᴴ = (c_eval C X)ᴴ := by
  obtain ⟨A, B, hA, hB, hX, hXh⟩ : ∃ A B : DensityMat dim, Aᴴ = A ∧ Bᴴ = B ∧
      X = A + Complex.I • B ∧ Xᴴ = A - Complex.I • B := by
    refine ⟨(1 / 2 : ℂ) • (X + Xᴴ), (Complex.I / 2) • (Xᴴ - X), ?_, ?_, ?_, ?_⟩ <;>
      ext i j <;>
      simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        smul_eq_mul] <;>
      apply Complex.ext <;> simp <;> ring
  have e1 := c_eval_conjTranspose C A hA
  have e2 := c_eval_conjTranspose C B hB
  rw [hXh]
  conv_rhs => rw [hX]
  change ReadoutGraphSupport.evalLin C (A - Complex.I • B) =
    (ReadoutGraphSupport.evalLin C (A + Complex.I • B))ᴴ
  rw [map_sub, map_add, map_smul, conjTranspose_add, conjTranspose_smul]
  change c_eval C A - Complex.I • c_eval C B = (c_eval C A)ᴴ + star Complex.I • (c_eval C B)ᴴ
  rw [e1, e2, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- the word a label holds on the measured rail -/
def railW (v : String → Nat) (f : Nat → Bool) : Nat :=
  bitWord (fun k ↦ f (v "base" + v "stride" * k)) (v "W")

/-- the measured stage's records -/
def mzR (v : String → Nat) : List Nat := strideWires (v "cb") 1 (v "W")

/-- the measured stage's output label: the rail cleared and its word recorded -/
noncomputable def mzOut (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  lout v (railW v f) (bitWord f (v "dim"))

theorem mem_mzR (v : String → Nat) (q : Nat) : q ∈ mzR v ↔ ∃ k < v "W", q = v "cb" + k :=
  HoareMzFramedRow.rec_mem v q

/-- a label with clean records is the row's input member at its own words -/
theorem lin_agree (v : String → Nat) (hg : Geometry v) (f : Nat → Bool)
    (hf : ∀ k < v "W", f (v "cb" + k) = false) (q : Nat) (hq : q < v "dim") :
    lin v (railW v f) (bitWord f (v "dim")) q = f q := by
  by_cases hr : ∃ k < v "W", q = v "base" + v "stride" * k
  · obtain ⟨k, hk, rfl⟩ := hr
    rw [HoareMzFramedRow.lin_rail v hg _ _ k hk, railW, testBit_bitWord _ _ _ hk]
  by_cases hc : ∃ k < v "W", q = v "cb" + k
  · obtain ⟨k, hk, rfl⟩ := hc
    rw [HoareMzFramedRow.lin_rec v hg _ _ k hk, hf k hk]
  have hoff : ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k :=
    fun k hk ↦ ⟨fun h ↦ hr ⟨k, hk, h⟩, fun h ↦ hc ⟨k, hk, h⟩⟩
  rw [HoareMzFramedRow.lin_off v _ _ q hoff, HoareMzFramedRow.spect_at v _ q hq,
    testBit_bitWord _ _ _ hq]

/-- off the rail and the records the output label is the input label -/
theorem mzOut_off (v : String → Nat) (f : Nat → Bool) (q : Nat) (hq : q < v "dim")
    (hoff : ∀ k < v "W", q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k) :
    mzOut v f q = f q := by
  rw [mzOut, HoareMzFramedRow.lout_off v _ _ q hoff, HoareMzFramedRow.spect_at v _ q hq,
    testBit_bitWord _ _ _ hq]

section pairs
variable (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
  (hv : HoareMzFramedRow.Values c v) (hg : Geometry v) (C : BaseCom (v "dim"))
  (hblock : Block mzRow de F c (v "dim") C)
include hv hg hblock

/-- the row's polarized pair rows at one measured word -/
theorem mz_pairs (x : Nat) (hx : x < 2 ^ v "W") (z z' : Nat) (hz : z < 2 ^ v "dim")
    (hz' : z' < 2 ^ v "dim") :
    c_eval C (outerOf (v "dim") (lin v x z) (lin v x z')) =
      outerOf (v "dim") (lout v x z) (lout v x z') := by
  let ctx : (Nat → ℂ) → Ctx := fun α ↦
    { c.withVar "x" (x : ℂ) with amps := ("α", α) :: (c.withVar "x" (x : ℂ)).amps }
  have hvx (α : Nat → ℂ) : HoareMzFramedRow.Values (ctx α) v :=
    (hv.bind "x" (by simp [names]) (x : ℂ)).amp "α" α
  have hxv (α : Nat → ℂ) : (ctx α).lookupVar "x" = (x : ℂ) := by
    simp [ctx, Ctx.withVar, Ctx.lookupVar]
  have hamp (α : Nat → ℂ) : (ctx α).lookupAmp "α" = α := by
    simp [ctx, Ctx.lookupAmp]
  have hrow (α : Nat → ℂ) : BlockAt mzRow de F (ctx α) (v "dim") C := by
    have hb := hblock
    unfold Block at hb
    rw [HoareMzFramedRow.row_binders] at hb
    have hbound : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (.var "W"))) = 2 ^ v "W" :=
      valN_toN (valN_pow de F c _ _ 2 (v "W") (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (hv _ (by simp [names]))))
    exact hb x (by rw [hbound]; exact hx) α
      (HoareMzFramedRow.requires_of_geometry de F v _ (hvx α) hg)
  have h := HoareOnePrimeCoherent.family_pair mzRow de F (v "dim") ctx C
    { ket := fam inW } { ket := fam outW } [] HoareMzFramedRow.row_assumes
    HoareMzFramedRow.row_ensures rfl rfl (Finset.range (2 ^ v "dim")) id
    (fun _ _ _ _ h ↦ h) (lin v x) (lout v x)
    (fun α ↦ by
      rw [HoareMzFramedRow.fam_vector de F (ctx α) v (hvx α) inW rfl (lin v x)
        (HoareMzFramedRow.basis_in de F (ctx α) v (hvx α) hg x (hxv α)), hamp]
      rfl)
    (fun α ↦ by
      rw [HoareMzFramedRow.fam_vector de F (ctx α) v (hvx α) outW rfl (lout v x)
        (HoareMzFramedRow.basis_out de F (ctx α) v (hvx α) hg x (hxv α)), hamp]
      rfl)
    (fun α ↦ HoareMzFramedRow.names_out de F (ctx α) v (hvx α) hg) hrow z z'
    (Finset.mem_range.mpr hz) (Finset.mem_range.mpr hz')
  simpa only [forgetRest_nil] using! h

/-- the measured stage on the branch invariant: the records are forgotten -/
theorem mz_stage {ι : Type} (W B : List Nat) (hW : ∀ w ∈ W, w < v "dim")
    (hB : ∀ w ∈ B, w < v "dim") (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w)
    (hWR : ∀ w ∈ mzR v, ∀ q ∈ W, q ≠ w)
    (hoff : ∀ q, q ∈ W ∨ q ∈ B → ∀ k < v "W",
      q ≠ v "base" + v "stride" * k ∧ q ≠ v "cb" + k)
    (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat (v "dim")) (I : BrInv W B S amp lab rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ k < v "W", lab m x (v "cb" + k) = false) :
    BrInv W (mzR v ++ B) S amp (fun m x ↦ mzOut v (lab m x)) (c_eval C rho) := by
  have hR : ∀ w ∈ mzR v, w < v "dim" := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := (mem_mzR v w).mp hw
    have := hg.record_fit; omega
  have hRB : ∀ w ∈ mzR v ++ B, w < v "dim" := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hR w h
    · exact hB w h
  let Adm : (Nat → Bool) → Prop := fun f ↦ ∀ k < v "W", f (v "cb" + k) = false
  have hAdm : ∀ f f', (∀ w, w < v "dim" → w ∉ B → f w = f' w) → Adm f → Adm f' := by
    intro f f' hag hf k hk
    have hlt : v "cb" + k < v "dim" := by have := hg.record_fit; omega
    rw [← hag _ hlt (fun hm ↦ (hoff _ (Or.inr hm) k hk).2 rfl)]
    exact hf k hk
  have hwrd (f f' : Nat → Bool) (hag : ∀ w, w < v "dim" → w ∉ B → f w = f' w) :
      railW v f = railW v f' := by
    unfold railW
    apply bitWord_congr
    intro k hk
    exact hag _ (hg.data_fit k hk) (fun hm ↦ (hoff _ (Or.inr hm) k hk).1 rfl)
  have rows : ∀ f g, Adm f → Adm g →
      forgetRest (v "dim") (mzR v ++ B) (c_eval C (outerOf (v "dim") f g)) =
        forgetRest (v "dim") (mzR v ++ B) (((1 : ℂ) * star (1 : ℂ)) •
          outerOf (v "dim") (mzOut v f) (mzOut v g)) := by
    intro f g hf hg'
    rw [star_one, mul_one, one_smul]
    have hfg : outerOf (v "dim") f g = outerOf (v "dim") (lin v (railW v f) (bitWord f (v "dim")))
        (lin v (railW v g) (bitWord g (v "dim"))) :=
      HoareUnloop3Coherent.outerOf_congr _ _ _ _
        (fun q hq ↦ (lin_agree v hg f hf q hq).symm) (fun q hq ↦ (lin_agree v hg g hg' q hq).symm)
    have hx : railW v f < 2 ^ v "W" := bitWord_lt _ _
    have hx' : railW v g < 2 ^ v "W" := bitWord_lt _ _
    have hz := bitWord_lt f (v "dim")
    have hz' := bitWord_lt g (v "dim")
    rw [hfg]
    by_cases he : railW v f = railW v g
    · rw [he, mz_pairs de F c v hv hg C hblock _ hx' _ _ hz hz', mzOut, mzOut, he]
    · obtain ⟨k, hk, hne⟩ : ∃ k < v "W", (railW v f).testBit k ≠ (railW v g).testBit k := by
        by_contra hc
        push Not at hc
        apply he
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k < v "W"
        · exact hc k hk
        · have hWk : 2 ^ v "W" ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hWk),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hx' hWk)]
      have hmem : v "cb" + k ∈ mzR v ++ B := List.mem_append_left _ ((mem_mzR v _).mpr ⟨k, hk, rfl⟩)
      have hne' : lout v (railW v f) (bitWord f (v "dim")) (v "cb" + k) ≠
          lout v (railW v g) (bitWord g (v "dim")) (v "cb" + k) := by
        rw [HoareMzFramedRow.lout_rec v hg _ _ k hk, HoareMzFramedRow.lout_rec v hg _ _ k hk]
        exact hne
      rw [show mzOut v f = lout v (railW v f) (bitWord f (v "dim")) from rfl,
        show mzOut v g = lout v (railW v g) (bitWord g (v "dim")) from rfl,
        HoareUnloop3StepCells.forgetRest_outerOf_zero _ hRB _ _ _ hmem hne']
      exact cross_forget (ReadoutGraphSupport.evalLin C) (c_eval_psd_preserving C)
        (ceval_herm C) _ _ _ _
        (mz_pairs de F c v hv hg C hblock _ hx _ _ hz hz)
        (mz_pairs de F c v hv hg C hblock _ hx' _ _ hz' hz') _ hRB _ hmem hne'
  have st := HoareLoop3Coherent.stage_plain W B (mzR v) hW hB hR hWB hWR S amp lab rho I Adm
    hAdm hlab C (fun _ ↦ (1 : ℂ)) (mzOut v)
    (fun f _ w hw ↦ mzOut_off v f w (hB w hw) (hoff w (Or.inr hw)))
    (fun f _ w hw ↦ mzOut_off v f w (hW w hw) (hoff w (Or.inl hw)))
    (fun f f' _ _ hag w hw hwB ↦ by
      by_cases hr : ∃ k < v "W", w = v "base" + v "stride" * k
      · obtain ⟨k, hk, rfl⟩ := hr
        rw [mzOut, mzOut, HoareMzFramedRow.lout_rail v _ _ k hk,
          HoareMzFramedRow.lout_rail v _ _ k hk]
      by_cases hc : ∃ k < v "W", w = v "cb" + k
      · obtain ⟨k, hk, rfl⟩ := hc
        rw [mzOut, mzOut, HoareMzFramedRow.lout_rec v hg _ _ k hk,
          HoareMzFramedRow.lout_rec v hg _ _ k hk, hwrd f f' hag]
      have ho : ∀ k < v "W", w ≠ v "base" + v "stride" * k ∧ w ≠ v "cb" + k :=
        fun k hk ↦ ⟨fun h ↦ hr ⟨k, hk, h⟩, fun h ↦ hc ⟨k, hk, h⟩⟩
      rw [mzOut_off v f w hw ho, mzOut_off v f' w hw ho]
      exact hag w hw hwB)
    (fun _ _ _ _ _ ↦ rfl) rows
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr st hW (fun m _ x _ ↦ mul_one _) (fun _ _ _ _ _ _ ↦ rfl)

end pairs

#verify_clean ceval_herm
#verify_clean mz_stage

end FormalRV.Audit.Gidney2025.TopFramed
