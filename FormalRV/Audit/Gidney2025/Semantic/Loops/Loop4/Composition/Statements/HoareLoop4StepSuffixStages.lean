import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepSuffixPairs

/-!
# Fourth-loop step suffix and uncopy on a retained marginal

This module carries the fourth-loop step's suffix (products, vents, releases) and the uncopy on a retained
pair-sum marginal, through their parsed rows. `suffixCells` are the cells that must be clean before the
suffix, `suffix_stage` keeps each pair's labels and multiplies by the recorded vent phases, and `uncopy_stage`
is the uncopy through the parsed cascade row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisCascade (cascActS cascActS_off)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4StepCoherent (bands split_geo copyBase)
open HoareLoop4StepChannel (ventSign)
open HoareUnloop3StepCells (cascade_congr)
open FormalRV.QParamSpec.Hoare (fit_app)
open ReadoutGraphSupport (Meets Supported evalLin pair_of_two_family marginal_stage
  meets_invariant supported_of_satCells satCells_of_marginal)
open LookupPP (ppAct ppAct_bands)
open GidneyEkera2021.SemanticProof (ppAct_off ppUpto)
open scoped BigOperators ComplexOrder

/-- The copy's action on a label: the residue window XORed onto the address band. -/
def copyAct (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  cascActS (copyBase v) 3 (v "addrBase") 1 (v "w4") f

theorem copyAct_off (v : String → Nat) (f : Nat → Bool) (q : Nat)
    (hq : q < v "addrBase" ∨ v "addrBase" + v "w4" ≤ q) : copyAct v f q = f q :=
  cascActS_off _ _ _ _ f _ q (fun i hi ↦ by omega)

/-- The copy's output below the record band depends only on the input there. -/
theorem copyAct_congr (v : String → Nat) (h : Layout v) (f f' : Nat → Bool)
    (hf : ∀ w, w < v "cb" → f w = f' w) (w : Nat) (hw : w < v "cb") :
    copyAct v f w = copyAct v f' w := by
  have hra := h.res_addr; have hap := h.addr_pp; have hpt := h.pp_top; have htc := h.top_cb
  have hpad := h.res_pad
  have hjw := Nat.mul_le_mul_right (v "w4") h.j_lt
  rw [Nat.succ_mul] at hjw
  have hpow := h.pow
  unfold copyAct
  apply cascade_congr _ _ _ _ (· < v "cb") _ _ hf (v "w4") _ _ w hw
  · intro i hi
    show copyBase v + 3 * i < v "cb"
    unfold copyBase
    omega
  · intro i hi
    show v "addrBase" + 1 * i < v "cb"
    omega

/-- The copy (and uncopy) on a pair, through the parsed cascade row. -/
theorem copy_pair (v : String → Nat) (h : Layout v) (f g : Nat → Bool) :
    c_eval (copyCmd v) (outerOf (v "dim") f g) =
      outerOf (v "dim") (copyAct v f) (copyAct v g) := by
  have hp := pair_of_two_family (evalLin (copyCmd v)) LinearMap.id f g id (copyAct v)
    (fun _ ↦ 1) (fun β ↦ by
      have := HoareLoop4StepChannel.copy_step v h Finset.univ β
        (fun z ↦ if z then g else f)
      simpa only [mul_one, id, copyAct] using! this)
  simpa using! hp

/-- On a clean product band, both product postconditions fill the band from the address. -/
theorem productsLabel_band (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ v "w4", f (v "ppBase" + j) = false) :
    (∀ S < 2 ^ half v, productsLabel v f (v "ppBase" + S) =
      ppUpto (bitWord (fun t ↦ f (v "addrBase" + t)) (half v)) S (half v)) ∧
    (∀ S < 2 ^ rest v, productsLabel v f (v "ppBase" + 2 ^ half v + S) =
      ppUpto (bitWord (fun t ↦ f (v "addrBase" + half v + t)) (rest v)) S (rest v)) := by
  obtain ⟨hh, hr, hhr, hsL, hsH, hcb⟩ := split_geo v h
  have hhalves := h.halves; have hap0 := h.addr_pp
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hsum := h.sum
  constructor
  · intro S hS
    unfold productsLabel
    rw [ppAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v) hr hsH _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ (bitWord (fun t ↦ f (v "addrBase" + t)) (half v)) hh hsL f
      (fun j hj ↦ hz j (by omega))
      (fun t ht ↦ (testBit_bitWord (fun t ↦ f (v "addrBase" + t)) _ t ht).symm)).1 S hS
  · intro S hS
    unfold productsLabel
    have hi : ∀ j < 2 ^ rest v, ppAct (half v) (v "addrBase") (v "ppBase") f
        (v "ppBase" + 2 ^ half v + j) = false := by
      intro j hj
      rw [ppAct_off (half v) (v "addrBase") (v "ppBase") hh hsL _ _
        (by rintro ⟨t, ht, he⟩; omega)]
      simpa only [Nat.add_assoc] using! hz (2 ^ half v + j) (by omega)
    have haddr : ∀ t < rest v, ppAct (half v) (v "addrBase") (v "ppBase") f
        (v "addrBase" + half v + t) =
          (bitWord (fun t ↦ f (v "addrBase" + half v + t)) (rest v)).testBit t := by
      intro t ht
      rw [ppAct_off (half v) (v "addrBase") (v "ppBase") hh hsL _ _
        (by rintro ⟨j, hj, he⟩; omega), testBit_bitWord _ _ _ ht]
    exact (ppAct_bands _ _ _ (bitWord (fun t ↦ f (v "addrBase" + half v + t)) (rest v))
      hr hsH _ hi haddr).1 S hS

/-- A vent sign reads only the two product bands. -/
theorem ventSign_congr (v : String → Nat) (tb : Nat → Nat) (base b : Nat) (u u' : Nat → Bool)
    (hlo : ∀ i < 2 ^ half v, u (v "ppBase" + i) = u' (v "ppBase" + i))
    (hhi : ∀ i < 2 ^ rest v, u (v "ppBase" + 2 ^ half v + i) =
      u' (v "ppBase" + 2 ^ half v + i)) :
    ventSign v tb base b u = ventSign v tb base b u' := by
  unfold ventSign GidneyEkera2021.HoareUnlookPhaseupCoh.phaseExponent
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hlo i (Finset.mem_range.mp hi), hhi j (Finset.mem_range.mp hj)]

/-- The vent phase of a pair reads only the product bands and the two readout records. -/
theorem ventPhase_congr (v : String → Nat) (tb : Nat → Nat) (u w u' w' : Nat → Bool)
    (hu : ∀ q, (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ half v + 2 ^ rest v) ∨
      (recordBase v + v "f" ≤ q ∧ q < recordBase v + v "f" + (v "f" + 1)) ∨
      (mx2Base v ≤ q ∧ q < mx2Base v + (v "f" + 1)) →
      u q = u' q)
    (hw : ∀ q, (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ half v + 2 ^ rest v) ∨
      (recordBase v + v "f" ≤ q ∧ q < recordBase v + v "f" + (v "f" + 1)) ∨
      (mx2Base v ≤ q ∧ q < mx2Base v + (v "f" + 1)) →
      w q = w' q) :
    ventPhase v tb u w = ventPhase v tb u' w' := by
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have pp (x x' : Nat → Bool) (hx : ∀ q, (v "ppBase" ≤ q ∧
      q < v "ppBase" + 2 ^ half v + 2 ^ rest v) ∨
      (recordBase v + v "f" ≤ q ∧ q < recordBase v + v "f" + (v "f" + 1)) ∨
      (mx2Base v ≤ q ∧ q < mx2Base v + (v "f" + 1)) →
      x q = x' q) :
      (∀ i, i < 2 ^ half v → x (v "ppBase" + i) = x' (v "ppBase" + i)) ∧
      ∀ j, j < 2 ^ rest v → x (v "ppBase" + 2 ^ half v + j) = x' (v "ppBase" + 2 ^ half v + j) :=
    ⟨fun i hi ↦ hx _ (Or.inl ⟨by omega, by omega⟩), fun j hj ↦ hx _ (Or.inl ⟨by omega, by omega⟩)⟩
  unfold ventPhase
  congr 1
  · exact FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa_congr _ _ _ _ _ _ _ _ _ _ _
      (fun i hi ↦ ⟨(pp u u' hu).1 i hi, (pp w w' hw).1 i hi⟩)
      (fun j hj ↦ ⟨(pp u u' hu).2 j hj, (pp w w' hw).2 j hj⟩)
      (fun k hk ↦ ⟨hu _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
        hw _ (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
  · exact FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa_congr _ _ _ _ _ _ _ _ _ _ _
      (fun i hi ↦ ⟨(pp u u' hu).1 i hi, (pp w w' hw).1 i hi⟩)
      (fun j hj ↦ ⟨(pp u u' hu).2 j hj, (pp w w' hw).2 j hj⟩)
      (fun k hk ↦ ⟨hu _ (Or.inr (Or.inr ⟨by omega, by omega⟩)),
        hw _ (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)

/-- The product band and the release records must be clean before the suffix. -/
def suffixCells (v : String → Nat) : List (Nat × Bool) :=
  ppZ v ++ recRelL v ++ recRelH v

/-- The products, vent loops and releases on a retained pair-sum marginal: each pair keeps its
labels and gains the recorded vent phases of its product labels. -/
theorem suffix_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (K : List Nat)
    (hK : ∀ q ∈ K, nextBase v ≤ q ∧ q < mx2Base v)
    (sigma : DensityMat (v "dim")) (hpos : sigma.PosSemidef)
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (hmeet : ∀ x ∈ T, w x ≠ 0 → Meets (suffixCells v) (Fl x) ∧ Meets (suffixCells v) (Gl x))
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") (relRecs v ++ K)
      (c_eval (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
          (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v))) sigma) =
      forgetRest (v "dim") (relRecs v ++ K) (∑ x ∈ T,
        (w x * ventPhase v tb (productsLabel v (Fl x)) (productsLabel v (Gl x))) •
          outerOf (v "dim") (Fl x) (Gl x)) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := bands v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  obtain ⟨hh, hr, hhr, hsL, hsH, hcb⟩ := split_geo v h
  have hhalves := h.halves; have hap0 := h.addr_pp
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hbd := h.band_dim; have hsum := h.sum; have hpt := h.pp_top; have htc := h.top_cb
  have hend : relBase v + relW v + relWH v ≤ v "dim" := by omega
  have hrw : relBase v + 2 ^ half v - (half v + 1) = relBase v + relW v := by
    have := h.half_pow; unfold relW; omega
  let L := suffixCells v
  have hL : ∀ p ∈ L, p.1 < v "dim" :=
    fit_app (fit_app (ppZ_fit v h) (recRelL_fit v h)) (recRelH_fit v h)
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ by have := hK q hq; omega
  have hLK : ∀ p ∈ L, ∀ q ∈ K, p.1 ≠ q := by
    intro p hp' q hq
    have := hK q hq
    simp only [L, suffixCells, ppZ, recRelL, recRelH, List.mem_append,
      mem_zeroBandCells] at hp'
    rcases hp' with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩ <;> dsimp only <;> omega
  have hR : ∀ q ∈ relRecs v, q < v "dim" := by
    intro q hq
    simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hq
    exact hq.1.1
  have hsupp := supported_of_satCells L hL sigma
    (satCells_of_marginal K hKdim L hL hLK sigma hpos T w Fl Gl he hmeet)
  have pp (u : Nat → Bool) (hu : Meets L u) : ∀ j < 2 ^ v "w4",
      u (v "ppBase" + j) = false := fun j hj ↦
    hu _ (List.mem_append_left _ (List.mem_append_left _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)))
  have rel (u : Nat → Bool) (hu : Meets L u) : ∀ q, relBase v ≤ q →
      q < relBase v + relW v + relWH v → u q = false := by
    intro q hlo hhi
    by_cases hq : q < relBase v + relW v
    · exact hu (q, false) (List.mem_append_left _ (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨q - relBase v, by omega,
          by rw [show relBase v + (q - relBase v) = q by omega]⟩)))
    · have e : relBase v + 2 ^ half v - half v - 1 = relBase v + relW v := by
        unfold relW; have := Nat.lt_two_pow_self (n := half v); omega
      exact hu (q, false) (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨q - (relBase v + relW v), by omega,
          by rw [e, show relBase v + relW v + (q - (relBase v + relW v)) = q by omega]⟩))
  have hlt (q : Nat) (hq : q < nextBase v) : q ∉ K := fun hm ↦ by
    have := (hK q hm).1; omega
  have hge (q : Nat) (hq : mx2Base v ≤ q) : q ∉ K := fun hm ↦ by
    have := (hK q hm).2; omega
  have prodEq (u u' : Nat → Bool) (hu : Meets L u) (hu' : Meets L u')
      (hoff : ∀ q, q < v "dim" → q ∉ K → u q = u' q) (q : Nat)
      (hq : (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ half v + 2 ^ rest v) ∨
        (recordBase v + v "f" ≤ q ∧ q < recordBase v + v "f" + (v "f" + 1)) ∨
        (mx2Base v ≤ q ∧ q < mx2Base v + (v "f" + 1))) :
      productsLabel v u q = productsLabel v u' q := by
    have hb := productsLabel_band v h u (pp u hu)
    have hb' := productsLabel_band v h u' (pp u' hu')
    rcases hq with ⟨hlo, hhi⟩ | hr' | hr'
    · by_cases hlow : q < v "ppBase" + 2 ^ half v
      · obtain ⟨S, hS, rfl⟩ : ∃ S < 2 ^ half v, q = v "ppBase" + S :=
          ⟨q - v "ppBase", by omega, by omega⟩
        rw [hb.1 S hS, hb'.1 S hS, bitWord_congr _ _ _ (fun t ht ↦
          hoff _ (by omega) (hlt _ (by omega)))]
      · obtain ⟨S, hS, rfl⟩ : ∃ S < 2 ^ rest v, q = v "ppBase" + 2 ^ half v + S :=
          ⟨q - (v "ppBase" + 2 ^ half v), by omega, by omega⟩
        rw [hb.2 S hS, hb'.2 S hS, bitWord_congr _ _ _ (fun t ht ↦
          hoff _ (by omega) (hlt _ (by omega)))]
    · rw [productsLabel_record v h _ _ (by omega), productsLabel_record v h _ _ (by omega)]
      exact hoff q (by omega) (hlt q (by omega))
    · rw [productsLabel_record v h _ _ (by omega), productsLabel_record v h _ _ (by omega)]
      exact hoff q (by omega) (hge q (by omega))
  have stage := marginal_stage K (relRecs v) hKdim hR (Meets L) (meets_invariant K L hL hLK)
    (evalLin (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
      (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v))))
    (fun f g ↦ ventPhase v tb (productsLabel v f) (productsLabel v g)) id
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ hoff q hq hr ↦ hoff q hq hr)
    (fun f g f' g' hf hg hf' hg' hoff ↦ by
      show ventPhase v tb (productsLabel v f) (productsLabel v g) =
        ventPhase v tb (productsLabel v f') (productsLabel v g')
      exact ventPhase_congr v tb _ _ _ _
        (prodEq f f' hf hf' (fun q hq hr ↦ (hoff q hq hr).1))
        (prodEq g g' hg hg' (fun q hq hr ↦ (hoff q hq hr).2)))
    (fun f g hf hg ↦ by
      rw [FormalRV.QParamSpec.Hoare.forgetRest_append,
        FormalRV.QParamSpec.Hoare.forgetRest_append]
      congr 1
      exact suffix_pair F c v h hv tb ht f g (pp f hf) (pp g hg) (rel f hf) (rel g hg))
    sigma hsupp T w Fl Gl hmeet he
  simpa only [id] using! stage

/-- The uncopy on a retained pair-sum marginal, through the parsed cascade row. -/
theorem uncopy_stage (v : String → Nat) (h : Layout v)
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < v "dim") (sigma : DensityMat (v "dim"))
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") K (c_eval (copyCmd v) sigma) =
      forgetRest (v "dim") K (∑ x ∈ T, w x •
        outerOf (v "dim") (copyAct v (Fl x)) (copyAct v (Gl x))) := by
  have hap := h.addr_pp; have hpt := h.pp_top; have htc := h.top_cb
  have hpow := h.pow; have hbd := h.band_dim
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ (hK q hq).2
  have stage := marginal_stage K [] hKdim (by simp) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (evalLin (copyCmd v)) (fun _ _ ↦ (1 : ℂ)) (copyAct v)
    (fun f _ q hq ↦ copyAct_off v f q (Or.inr (by have := (hK q hq).1; omega)))
    (fun f f' _ _ hoff q hq hr ↦ by
      by_cases hc : q < v "cb"
      · exact copyAct_congr v h f f' (fun w' hw' ↦ hoff w' (by omega)
          (fun hm ↦ by have := (hK w' hm).1; omega)) q hc
      · rw [copyAct_off v f q (Or.inr (by omega)), copyAct_off v f' q (Or.inr (by omega))]
        exact hoff q hq hr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f g _ _ ↦ by
      rw [one_smul]
      exact congrArg _ (copy_pair v h f g))
    sigma (fun _ _ _ ↦ ⟨trivial, trivial⟩) T w Fl Gl (fun _ _ _ ↦ ⟨trivial, trivial⟩) he
  simpa only [List.nil_append, mul_one] using! stage

#verify_clean copyAct_off
#verify_clean copyAct_congr
#verify_clean copy_pair
#verify_clean productsLabel_band
#verify_clean ventSign_congr
#verify_clean ventPhase_congr
#verify_clean suffix_stage
#verify_clean uncopy_stage

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
