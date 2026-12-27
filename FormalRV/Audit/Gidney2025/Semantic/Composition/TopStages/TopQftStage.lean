import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopQftVec
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopStageL
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop3Pair

/-!
# Readout given row as a stage of the branch invariant

This module reads the framed `gQftMeasure` given row as a record-writing stage of the branch invariant,
in the gradient frame: the state conjugated by the fixed gradient unitary `gU`, in which the gradient
register's state is the clear label. The row is consumed only through its parsed `assumes` and `ensures`
columns (`inL`, `outL`), polarized over its amplitude table; a label dressed with the gradient state is
its `assumes` column at the label's own table (`in_f`). `q_post` gives the row at one reading and one
table, and `q_classical` and `q_branch` its classical records and its branch on every pair of tables.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareLoop3Coherent (BrInv keyL keyBranch branchLin)
open HoareQftMeasureState (Inst Geo lab P ω)
open HoareQftMeasureSteps (amp)
open QftMeasureFramed (Qr SS camp pamp clab labZ mrow inKet outKet Wr Bn Named)
open ResourceProof (gDefs)

/-! ### The columns as linear maps of the amplitude table -/

noncomputable def inL (Q : Inst) : (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ Q.dim)) (Fin 1) ℂ where
  toFun := inV Q
  map_add' α β := by
    unfold inV pamp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    split_ifs <;> simp [add_mul, add_smul]
  map_smul' t α := by
    unfold inV pamp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    split_ifs <;> simp [mul_assoc, smul_smul]

noncomputable def outL (Q : Inst) (r : Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ Q.dim)) (Fin 1) ℂ where
  toFun := outV Q r
  map_add' α β := by
    unfold outV camp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    split_ifs <;> simp [add_mul, add_smul]
  map_smul' t α := by
    unfold outV camp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    split_ifs <;> simp [mul_assoc, smul_smul]

/-! ### The row at one reading and one table -/

/-- the requirement from the row's values -/
theorem qreq_of (F : Nat) (v : String → Nat) (cc : Ctx)
    (hc : HoareQftMeasureValues.RowCtx v cc) (hw : 0 < v "w") (hg : 2 ≤ v "g")
    (hgs : v "gradBase" + 3 * v "g" ≤ v "base" ∨
      (v "base" + v "w" ≤ v "gradBase" ∧ v "gradBase" + 3 * v "g" ≤ v "top"))
    (hbt : v "base" + v "w" ≤ v "top") (htd : v "top" ≤ v "dim")
    (hcd : v "cb" + v "w" + (v "w" - 1) * (v "g" - 1) ≤ v "dim") (htc : v "top" ≤ v "cb") :
    SProp'.holds gDefs F cc mrow.requires := by
  have V (s : String) (hs : s ∈ HoareQftMeasureValues.names) :=
    HoareQftMeasureValues.hv F v cc hc s hs
  rw [QftMeasureFramed.mrow_requires, HoareQftMeasureValues.requires_shape]
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "w" (by decide)) hw,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "g" (by decide)) hg,
    by
      rcases hgs with h | ⟨h1, h2⟩
      · exact Or.inl (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "gradBase" (by decide))
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "g" (by decide)))) (V "base" (by decide))
          h)
      · exact Or.inr ⟨holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "base" (by decide))
            (V "w" (by decide))) (V "gradBase" (by decide)) h1,
          holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "gradBase" (by decide))
            (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (V "g" (by decide)))) (V "top" (by decide))
            h2⟩,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "base" (by decide)) (V "w" (by decide)))
      (V "top" (by decide)) hbt,
    holds_le _ _ _ _ _ _ _ (V "top" (by decide)) (V "dim" (by decide)) htd,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "cb" (by decide))
      (V "w" (by decide))) (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (V "w" (by decide))
        (evalF_lit_any _ _ _ _) hw) (valN_sub _ _ _ _ _ _ _ (V "g" (by decide)) (evalF_lit_any _ _ _ _)
          (by omega)))) (V "dim" (by decide)) hcd,
    holds_le _ _ _ _ _ _ _ (V "top" (by decide)) (V "cb" (by decide)) htc⟩

/-- the numeric facts the stage reads -/
structure QNum (v : String → Nat) : Prop where
  w : 0 < v "w"
  g : 2 ≤ v "g"
  /-- the gradient band below the data word, or between the data word and `top` -/
  gs : v "gradBase" + 3 * v "g" ≤ v "base" ∨
    (v "base" + v "w" ≤ v "gradBase" ∧ v "gradBase" + 3 * v "g" ≤ v "top")
  bt : v "base" + v "w" ≤ v "top"
  td : v "top" ≤ v "dim"
  cd : v "cb" + v "w" + (v "w" - 1) * (v "g" - 1) ≤ v "dim"
  tc : v "top" ≤ v "cb"

theorem qgeo (v : String → Nat) (N : QNum v) (r : Nat) (hr : r < 2 ^ v "w") :
    Geo (HoareQftMeasureValues.inst v r) :=
  ⟨N.w, N.g, by
      have := N.gs; have := N.tc
      show v "gradBase" + 3 * v "g" ≤ v "base" ∨
        (v "base" + v "w" ≤ v "gradBase" ∧ v "gradBase" + 3 * v "g" ≤ v "cb")
      omega,
    by have := N.bt; have := N.tc; show v "base" + v "w" ≤ v "cb"; omega, N.cd, hr⟩

section row
variable (F : Nat) (v : String → Nat) (c : Ctx) (hc : HoareQftMeasureValues.RowCtx v c)
  (N : QNum v) (C : BaseCom (v "dim"))
  (hrow : SourceRow mrow gDefs (F + 2) c (v "dim") C)
include hc N hrow

/-- the given row at one reading and one table -/
theorem q_post (r : Nat) (hr : r < 2 ^ v "w") (α : Nat → ℂ) :
    ClassicalOnWires (v "dim") (Wr (HoareQftMeasureValues.inst v 0) (v "w"))
        (c_eval C (inV (HoareQftMeasureValues.inst v 0) α *
          (inV (HoareQftMeasureValues.inst v 0) α)ᴴ)) ∧
      forgetRest (v "dim") (Bn (HoareQftMeasureValues.inst v 0) (v "w" - 1))
        (keyBranch (v "dim") (Wr (HoareQftMeasureValues.inst v 0) (v "w")) r
          (c_eval C (inV (HoareQftMeasureValues.inst v 0) α *
            (inV (HoareQftMeasureValues.inst v 0) α)ᴴ))) =
      forgetRest (v "dim") (Bn (HoareQftMeasureValues.inst v 0) (v "w" - 1))
        (outV (HoareQftMeasureValues.inst v 0) r α *
          (outV (HoareQftMeasureValues.inst v 0) r α)ᴴ) := by
  set Q := HoareQftMeasureValues.inst v 0 with hQ
  have G : Geo Q := qgeo v N 0 (Nat.two_pow_pos _)
  let cc : Ctx := { c.withVar "r" ((r : Nat) : ℂ) with
    amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps }
  have hcr : HoareQftMeasureValues.RowCtx v cc :=
    let h := hc.bind "r" (by simp [HoareQftMeasureValues.names]) ((r : Nat) : ℂ)
    ⟨h.values, h.record_base⟩
  have hQV : QftMeasureFramed.QV Q cc :=
    ⟨hcr.values "w" (by simp [HoareQftMeasureValues.names]),
      hcr.values "g" (by simp [HoareQftMeasureValues.names]),
      hcr.values "gradBase" (by simp [HoareQftMeasureValues.names]),
      hcr.values "base" (by simp [HoareQftMeasureValues.names]),
      hcr.values "cb" (by simp [HoareQftMeasureValues.names]),
      hcr.values "dim" (by simp [HoareQftMeasureValues.names])⟩
  have hrv : cc.lookupVar "r" = (r : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hamp : cc.lookupAmp "α" = α := by simp [cc, Ctx.lookupAmp]
  have hreq := qreq_of (F + 2) v cc hcr N.w N.g N.gs N.bt N.td N.cd N.tc
  have hrow' := hrow
  unfold SourceRow RecordRows.Row at hrow'
  rw [QftMeasureFramed.mrow_binders] at hrow'
  have hbound : toN (SExpr.evalF gDefs (F + 2) c ((SExpr.lit 2).pow (.var "w"))) = 2 ^ v "w" :=
    valN_toN (valN_pow gDefs (F + 2) c _ _ 2 (v "w") (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values "w" (by simp [HoareQftMeasureValues.names]))))
  have hA := hrow' r (by rw [hbound]; exact hr) α hreq
  rw [QftMeasureFramed.mrow_given] at hA
  obtain ⟨_, htr⟩ := hA
  have hin : Ket.toVec gDefs (F + 2) cc Q.dim inKet = inV Q α := by
    rw [QftMeasureFramed.vec_in Q G F cc hQV, hamp]; rfl
  have hpre : StateAssertionHolds gDefs (F + 2) cc (v "dim") mrow.assumes
      (inV Q α * (inV Q α)ᴴ) := by
    rw [QftMeasureFramed.mrow_assumes]
    refine ⟨?_, fun p hp ↦ (List.not_mem_nil hp).elim⟩
    change satisfiesKetStab gDefs (F + 2) cc Q.dim inKet _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (QftMeasureFramed.wires_in Q F cc hQV), hin]
  obtain ⟨_, hcl, hst⟩ := htr _ hpre
  have htop : cc.lookupVar "top" = (cc.recBase : ℂ) := by
    rw [hcr.values "top" (by simp [HoareQftMeasureValues.names]), hcr.record_base]
  have hrec : cc.recBase ≤ Q.cb := by rw [hcr.record_base]; exact N.tc
  have hslot : Band.wires gDefs (F + 2) cc HoareQftMeasureValues.slotB = Wr Q Q.w :=
    HoareQftMeasureValues.slot_wires Q (F + 2) cc hQV.w hQV.cb htop hrec
  refine ⟨by rw [hslot] at hcl; exact hcl, ?_⟩
  have hsel := hst.1
  rw [QftMeasureFramed.mrow_ensures] at hsel
  change satisfiesKetStab gDefs (F + 2) cc Q.dim outKet _ at hsel
  unfold satisfiesKetStab at hsel
  simp only at hsel
  have hsr : selectedRecord gDefs (F + 2) cc (v "dim") (HoareQftMeasureValues.slotB, .var "r")
      (c_eval C (inV Q α * (inV Q α)ᴴ)) =
      keyBranch (v "dim") (Wr Q Q.w) r (c_eval C (inV Q α * (inV Q α)ᴴ)) := by
    simp only [selectedRecord, keyBranch, hslot, valN_toN (valN_var _ _ _ _ _ hrv)]
  have hout : Ket.toVec gDefs (F + 2) cc Q.dim outKet = outV Q r α := by
    rw [QftMeasureFramed.vec_out Q G F cc hQV r hr hrv, hamp]; rfl
  rw [hsr, hout, GEWordContract.forgetRest_perm _ (QftMeasureFramed.rest_perm Q G F cc hQV),
    GEWordContract.forgetRest_perm _ (QftMeasureFramed.rest_perm Q G F cc hQV)] at hsel
  exact hsel

/-- the given row's classical records on every pair of tables -/
theorem q_classical (α β : Nat → ℂ) :
    ClassicalOnWires (v "dim") (Wr (HoareQftMeasureValues.inst v 0) (v "w"))
      (c_eval C (inV (HoareQftMeasureValues.inst v 0) α *
        (inV (HoareQftMeasureValues.inst v 0) β)ᴴ)) := by
  set Q := HoareQftMeasureValues.inst v 0
  set ws := Wr Q (v "w")
  let Dm : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    (LinearMap.id - ∑ m : Fin (2 ^ ws.length), branchLin (v "dim") ws m.val).comp
      (ReadoutGraphSupport.evalLin C)
  have hD (X : DensityMat (v "dim")) : Dm X = c_eval C X -
      ∑ m : Fin (2 ^ ws.length), keyBranch (v "dim") ws m.val (c_eval C X) := by
    simp only [Dm, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [LinearMap.sum_apply]
    rfl
  have hp2 := linear_pair_of_pure_family Dm 0 (inL Q) (inL Q)
    (fun a ↦ by
      rw [LinearMap.zero_apply, hD, sub_eq_zero]
      exact (q_post F v c hc N C hrow 0 (Nat.two_pow_pos _) a).1) α β
  rw [LinearMap.zero_apply, hD, sub_eq_zero] at hp2
  exact hp2

/-- the given row's branch on every pair of tables -/
theorem q_branch (r : Nat) (hr : r < 2 ^ v "w") (α β : Nat → ℂ) :
    forgetRest (v "dim") (Bn (HoareQftMeasureValues.inst v 0) (v "w" - 1))
        (keyBranch (v "dim") (Wr (HoareQftMeasureValues.inst v 0) (v "w")) r
          (c_eval C (inV (HoareQftMeasureValues.inst v 0) α *
            (inV (HoareQftMeasureValues.inst v 0) β)ᴴ))) =
      forgetRest (v "dim") (Bn (HoareQftMeasureValues.inst v 0) (v "w" - 1))
        (outV (HoareQftMeasureValues.inst v 0) r α *
          (outV (HoareQftMeasureValues.inst v 0) r β)ᴴ) := by
  set Q := HoareQftMeasureValues.inst v 0
  have hp2 := linear_pair_of_pure_family
    ((HoareUnloop3StepCells.forgetLin (v "dim") (Bn Q (v "w" - 1))).comp
      ((branchLin (v "dim") (Wr Q (v "w")) r).comp (ReadoutGraphSupport.evalLin C)))
    (HoareUnloop3StepCells.forgetLin (v "dim") (Bn Q (v "w" - 1))) (inL Q) (outL Q r)
    (fun a ↦ (q_post F v c hc N C hrow r hr a).2) α β
  simpa only [LinearMap.comp_apply] using! hp2

end row

#verify_clean q_classical
#verify_clean q_branch

end FormalRV.Audit.Gidney2025.TopFramed
