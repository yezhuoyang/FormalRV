import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohFinal
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeLoop2Pairs

/-!
# The coherent third loop's given row on pairs of members

This module reads the coherent third loop's parsed given row on pairs of its members, polarized over the
row's amplitude table: `l3_post` reads the row at one amplitude table as a column pair, its output is
classical on the given records, and `l3_branch` moves each pair at the bound reading to the pair of output
labels with the reading's sign weights, once the loop's other records are forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Coherent (draft l3Defs Idx S0 lab0 outLab givenW nRec keyBranch rowFuel fam2
  coefE outW)
open HoareOnePrimeCoherent (famCol famCol_single)
open HoareDlogTables (Tables)

/-- a weighted family column, linear in the amplitude table -/
noncomputable def famColK (dim : Nat) {ι : Type} (S : Finset ι) (enc : ι → Nat) (κ : ι → ℂ)
    (L : ι → Nat → Bool) : (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ where
  toFun α := ∑ p ∈ S, (α (enc p) * κ p) • f_to_vec dim (L p)
  map_add' α β := by simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r α := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, SemigroupAction.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem famColK_single (dim : Nat) {ι : Type} (S : Finset ι) (enc : ι → Nat)
    (henc : ∀ p ∈ S, ∀ q ∈ S, enc p = enc q → p = q) (κ : ι → ℂ) (L : ι → Nat → Bool) (p : ι)
    (hp : p ∈ S) :
    famColK dim S enc κ L (fun n ↦ if n = enc p then 1 else 0) = κ p • f_to_vec dim (L p) := by
  show ∑ q ∈ S, ((if enc q = enc p then (1 : ℂ) else 0) * κ q) • f_to_vec dim (L q) = _
  rw [Finset.sum_eq_single_of_mem p hp (fun q hq hne ↦ by
    rw [if_neg (fun h ↦ hne (henc q hq p hp h)), zero_mul, zero_smul]), if_pos rfl, one_mul]

/-- forgetting a band, as a linear map -/
noncomputable def forgetL (dim : Nat) (rs : List Nat) : DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun := forgetRest dim rs
  map_add' := FormalRV.QParamSpec.BasisForget.forgetRest_add dim rs
  map_smul' := FormalRV.QParamSpec.BasisForget.forgetRest_smul dim rs

/-- the sign weight of a member's `dlog` word at the bound reading -/
noncomputable def l3κ (T : Tables) (w : String → Nat) (d : Nat) : ℂ :=
  (-1 : ℂ) ^ ((List.range (w "W3a" - 2)).foldl (fun acc u ↦ acc +
    HoareUnloop3Coherent.phaseN T (w "w3") (w "W3a") (w "W3b") (w "ell") (w "i") (w "rec") d u) 0) /
    (Real.sqrt ((2 : ℝ) ^ nRec w) : ℂ)

/-- the output label of a member at the bound reading -/
noncomputable def l3Out (T : Tables) (w : String → Nat) (p : Idx) : Nat → Bool :=
  outLab w (HoareUnloop3Coherent.oldN T (w "w3") (w "i") p.2 (w "W3a" - 2)) (w "rec") p.1 p.2

def enc3 (dim : Nat) (p : Idx) : Nat := p.1 + 2 ^ dim * p.2

section l3
variable (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv)
  (hw : ∀ s, cc.lookupVar s = (w s : ℂ))
  (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At cc)
  (hrb : cc.recBase = w "top")
  (hr : ∀ α, SProp'.holds l3Defs (rowFuel F w) (ampC cc α) draft.requires)
include hw ht hT hrb hr

/-- the row's forgotten records: the wires its `ensures` leaves unnamed -/
noncomputable def l3Rest : List Nat :=
  restWires (w "dim") (Ket.wires l3Defs (rowFuel F w) cc (fam2 coefE outW))

omit hw ht hT hrb hr in
theorem enc3_inj (dim : Nat) (v : String → Nat) (hd : v "dim" = dim) :
    ∀ p ∈ S0 v, ∀ q ∈ S0 v, enc3 dim p = enc3 dim q → p = q := by
  intro p hp q hq e
  subst hd
  exact enc2_inj (v "dim") p q (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    (Finset.mem_range.mp (Finset.mem_product.mp hq).1) e

/-- the row at one amplitude table, read as a column pair -/
theorem l3_post (α : ℕ → ℂ) :
    ClassicalOnWires (w "dim") (givenW w)
        (c_eval (HoareLoop3A2ParentContract.command w aenv)
          (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α *
            (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α)ᴴ)) ∧
      forgetRest (w "dim") (l3Rest F cc w) (keyBranch (w "dim") (givenW w) (w "rec")
        (c_eval (HoareLoop3A2ParentContract.command w aenv)
          (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α *
            (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α)ᴴ))) =
        forgetRest (w "dim") (l3Rest F cc w)
          (famColK (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ l3κ T w p.2) (l3Out T w) α *
            (famColK (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ l3κ T w p.2) (l3Out T w) α)ᴴ) := by
  have hwa : ∀ s, (ampC cc α).lookupVar s = (w s : ℂ) := fun s ↦ hw s
  have hold := HoareLoop3Coherent.hold_draft _ (ampC cc α) (hr α)
  obtain ⟨h, htop⟩ := HoareLoop3Coherent.layout_draft _ (ampC cc α) w hwa (hr α)
  obtain ⟨hmod, hmle⟩ := HoareLoop3Coherent.modulus_eq (F + 2 * w "W3a" + 2 * w "W3b" + 40)
    (ampC cc α) w hwa h aenv (fun n ↦ ht n) T hT hold
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") := by
    rw [← hmod]; exact hmle.trans (Nat.pow_le_pow_right (by norm_num) h.covers_residue)
  have hp1 : 1 < T.pr (w "i") := by have := h.modulus_pos; omega
  have hpg : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self
  have ha := h.outer_count
  obtain ⟨G, hG⟩ : ∃ G, rowFuel F w = G + 1 :=
    ⟨rowFuel F w - 1, by unfold rowFuel HoareLoop3TableAgreement.fuel; omega⟩
  have hGb : 2 * w "W3a" + 2 * w "W3b" + 20 ≤ G := by
    unfold rowFuel HoareLoop3TableAgreement.fuel at hG; omega
  have hA := HoareLoop3Coherent.l3_at F (ampC cc α) w aenv hwa (fun n ↦ ht n) T hT hrb (hr α)
  rw [HoareLoop3Coherent.given_shape] at hA
  obtain ⟨_, htr⟩ := hA
  have hin : Ket.toVec l3Defs (rowFuel F w) (ampC cc α) (w "dim")
      (fam2 (.amp "α" HoareLoop3Coherent.idxE) HoareLoop3Coherent.inW) =
      famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α := by
    rw [HoareLoop3Coherent.in_vector _ (ampC cc α) w hwa hpg ha]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampC_lookup]
    rfl
  have hpre : StateAssertionHolds l3Defs (rowFuel F w) (ampC cc α) (w "dim") draft.assumes
      (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α *
        (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2) α)ᴴ) := by
    rw [HoareLoop3Coherent.assumes_shape]
    refine ⟨?_, fun p hp ↦ (List.not_mem_nil hp).elim⟩
    change satisfiesKetStab l3Defs (rowFuel F w) (ampC cc α) (w "dim")
      (fam2 (.amp "α" HoareLoop3Coherent.idxE) HoareLoop3Coherent.inW) _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _
      (HoareLoop3Coherent.in_rest _ (ampC cc α) w hwa hpg ha), hin]
  obtain ⟨_, hcl, hst⟩ := htr _ hpre
  rw [hG, HoareLoop3Coherent.given_wires G (ampC cc α) w hwa h htop hrb] at hcl
  refine ⟨hcl, ?_⟩
  have hsel := hst.1
  rw [HoareLoop3Coherent.ensures_shape] at hsel
  change satisfiesKetStab l3Defs (rowFuel F w) (ampC cc α) (w "dim") (fam2 coefE outW) _ at hsel
  unfold satisfiesKetStab at hsel
  simp only at hsel
  rw [hG] at hsel
  have hsr : ∀ X : DensityMat (w "dim"), selectedRecord l3Defs (G + 1) (ampC cc α) (w "dim")
      (Band.mapped .c "t" HoareLoop3Coherent.NE
        (HoareLoop3Coherent.recPosE.sub (.var "top")), SExpr.var "rec") X =
      keyBranch (w "dim") (givenW w) (w "rec") X := by
    intro X
    unfold selectedRecord keyBranch
    simp only
    rw [HoareLoop3Coherent.given_wires G (ampC cc α) w hwa h htop hrb, evalF_var_any, hwa,
      toN_natCast]
  have hout : Ket.toVec l3Defs (G + 1) (ampC cc α) (w "dim") (fam2 coefE outW) =
      famColK (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ l3κ T w p.2) (l3Out T w) α := by
    rw [HoareLoop3Coherent.fam2_vector _ _ (ampC cc α) w hwa coefE outW
      HoareLoop3Coherent.outW_basis]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [HoareLoop3Coherent.coef_value G (ampC cc α) w hwa ha T hT hp1 hcap hGb p,
      HoareLoop3Coherent.basis_at G (ampC cc α) w hwa hpg ha T hT hp1 hcap hGb p, ampC_lookup]
    unfold l3κ l3Out enc3
    rw [mul_div_assoc]
  have hrs : restWires (w "dim") (Ket.wires l3Defs (G + 1) (ampC cc α) (fam2 coefE outW)) =
      l3Rest F cc w := by
    unfold l3Rest restWires
    rw [hG]
    apply List.filter_congr
    intro q _
    rw [decide_eq_decide, HoareLoop3Coherent.named_iff G (ampC cc α) w hwa hpg ha T hT hp1 hcap hGb,
      HoareLoop3Coherent.named_iff G cc w hw hpg ha T hT hp1 hcap hGb]
  rw [hrs, hsr, hout] at hsel
  exact hsel
/-- the third loop's given row on a pair of its members at the bound reading -/
theorem l3_branch (p q : Idx) (hp : p ∈ S0 w) (hq : q ∈ S0 w) :
    ClassicalOnWires (w "dim") (givenW w) (c_eval (HoareLoop3A2ParentContract.command w aenv)
        (outerOf (w "dim") (lab0 w p.1 p.2) (lab0 w q.1 q.2))) ∧
      forgetRest (w "dim") (l3Rest F cc w) (keyBranch (w "dim") (givenW w) (w "rec")
        (c_eval (HoareLoop3A2ParentContract.command w aenv)
          (outerOf (w "dim") (lab0 w p.1 p.2) (lab0 w q.1 q.2)))) =
        forgetRest (w "dim") (l3Rest F cc w) ((l3κ T w p.2 * star (l3κ T w q.2)) •
          outerOf (w "dim") (l3Out T w p) (l3Out T w q)) := by
  set C := HoareLoop3A2ParentContract.command w aenv
  have henc := enc3_inj (w "dim") w rfl
  have hinp (x : Idx) (hx : x ∈ S0 w) :
      famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2)
        (fun n ↦ if n = enc3 (w "dim") x then 1 else 0) = f_to_vec (w "dim") (lab0 w x.1 x.2) :=
    famCol_single _ _ _ henc _ x hx
  have hout (x : Idx) (hx : x ∈ S0 w) :
      famColK (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ l3κ T w p.2) (l3Out T w)
        (fun n ↦ if n = enc3 (w "dim") x then 1 else 0) =
        l3κ T w x.2 • f_to_vec (w "dim") (l3Out T w x) :=
    famColK_single _ _ _ henc _ _ x hx
  refine ⟨?_, ?_⟩
  · set ws := givenW w
    let Dm : DensityMat (w "dim") →ₗ[ℂ] DensityMat (w "dim") :=
      (LinearMap.id - ∑ m : Fin (2 ^ ws.length),
        HoareLoop3Coherent.branchLin (w "dim") ws m.val).comp
        (ReadoutGraphSupport.evalLin C)
    have hD (X : DensityMat (w "dim")) : Dm X = c_eval C X -
        ∑ m : Fin (2 ^ ws.length), keyBranch (w "dim") ws m.val (c_eval C X) := by
      simp only [Dm, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [LinearMap.sum_apply]
      rfl
    have hp2 := linear_pair_of_pure_family Dm 0
      (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2))
      (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2))
      (fun a ↦ by
        rw [LinearMap.zero_apply, hD, sub_eq_zero]
        exact (l3_post F cc w aenv hw ht T hT hrb hr a).1)
      (fun n ↦ if n = enc3 (w "dim") p then 1 else 0)
      (fun n ↦ if n = enc3 (w "dim") q then 1 else 0)
    rw [LinearMap.zero_apply, hD, sub_eq_zero, hinp p hp, hinp q hq] at hp2
    exact hp2
  · have hp2 := linear_pair_of_pure_family
      ((forgetL (w "dim") (l3Rest F cc w)).comp
        ((HoareLoop3Coherent.branchLin (w "dim") (givenW w) (w "rec")).comp
          (ReadoutGraphSupport.evalLin C)))
      (forgetL (w "dim") (l3Rest F cc w))
      (famCol (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ lab0 w p.1 p.2))
      (famColK (w "dim") (S0 w) (enc3 (w "dim")) (fun p ↦ l3κ T w p.2) (l3Out T w))
      (fun a ↦ (l3_post F cc w aenv hw ht T hT hrb hr a).2)
      (fun n ↦ if n = enc3 (w "dim") p then 1 else 0)
      (fun n ↦ if n = enc3 (w "dim") q then 1 else 0)
    rw [hinp p hp, hinp q hq, hout p hp, hout q hq] at hp2
    simp only [LinearMap.comp_apply] at hp2
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hp2
    exact hp2

end l3

#verify_clean l3_post
#verify_clean l3_branch

end FormalRV.Audit.Gidney2025.OnePrimeFramed
