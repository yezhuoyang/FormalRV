import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Statements.HoareLoop4StepCondMarginal
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4PhaseConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.CalleeRows.HoareLoop4ProductConsume

/-!
# Fourth-loop step: products, vent loops and releases

This module carries the fourth-loop step's two power products (unequal halves), the two record-conditioned
vent loops and the two releases, each through its parsed row, on coherent families. `products_family`,
`vent_family` and `releases_family` treat each stage, `products_release_cancel` shows that both releases
restore the original data labels, and `products_vents_releases_family` composes all six calls.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepLowering
open HoareLoop4AdderReadout (recordBase nextBase)
open HoareLoop4StepCoherent (split_geo bands)
open HoareProductFamilyConsume (above)
open HoareProductSuperpositionConsume (canonical)
open LookupPP (ppAct ppAct_bands relAct)
open GidneyEkera2021.SemanticProof (ppAct_off relAct_off relAct_clears_pp_at_every_k ppUpto)
open scoped BigOperators

theorem pow_pos3 (v : String → Nat) :
    0 < 2 ^ half v ∧ 0 < 2 ^ rest v ∧ 0 < 2 ^ v "w4" :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩

/-- The labels specified by the two product calls. -/
noncomputable def productsLabel (v : String → Nat) (f : Nat → Bool) : Nat → Bool :=
  ppAct (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
    (ppAct (half v) (v "addrBase") (v "ppBase") f)

/-- Both product calls consume their parsed rows. -/
theorem products_family (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hz : ∀ i ∈ S, ∀ j < 2 ^ v "w4", f i (v "ppBase" + j) = false) :
    c_eval (.useq (ppLCmd v) (ppHCmd v)) (superOf (v "dim") S a f) =
      superOf (v "dim") S a (fun i ↦ productsLabel v (f i)) := by
  obtain ⟨hh, hr, hhr, hlo, hhi, hcb⟩ := split_geo v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hsum := h.sum
  have one (high : Bool) (g : I → Nat → Bool)
      (hp : ∀ i ∈ S, ∀ j < 2 ^ HoareLoop4ProductConsume.values v high "k",
        g i (HoareLoop4ProductConsume.values v high "ppBase" + j) = false) :=
    let pv := HoareLoop4ProductConsume.values v high
    let pc := HoareLoop4ProductConsume.context c v high
    have hpv := HoareLoop4ProductConsume.context_values c v high hv
    have hg := HoareLoop4ProductConsume.compute_geometry v h high
    HoareProductActionConsume.compute_on_action 0 pc pv hpv hg.1 hg.2.1 hg.2.2 S a g hp _
      (HoareLeafContracts.powerProduct_block 0 pc pv hpv)
  rw [c_eval_useq, show c_eval (ppLCmd v) (superOf (v "dim") S a f) = _ from
    one false f (fun i hi j hj ↦ hz i hi j (by change j < 2 ^ half v at hj; omega))]
  apply one true
  intro i hi j hj
  change j < 2 ^ rest v at hj
  change ppAct (half v) (v "addrBase") (v "ppBase") (f i) (v "ppBase" + 2 ^ half v + j) = false
  rw [ppAct_off _ _ _ hh hlo _ _ (by rintro ⟨k, hk, he⟩; omega)]
  simpa only [Nat.add_assoc] using! hz i hi (2 ^ half v + j) (by omega)

/-- The product postconditions leave the later record bits to the vents. -/
theorem productsLabel_record (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (q : Nat) (hq : v "ppBase" + 2 ^ v "w4" ≤ q) :
    productsLabel v f q = f q := by
  obtain ⟨hh, hr, hhr, hlo, hhi, hcb⟩ := split_geo v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hsum := h.sum
  unfold productsLabel
  rw [ppAct_off _ _ _ hr hhi _ _ (by rintro ⟨k, hk, he⟩; omega)]
  exact ppAct_off _ _ _ hh hlo _ _ (by rintro ⟨k, hk, he⟩; omega)

/-- One phaseup grid on a superposition whose records are fixed. -/
theorem vent_family (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (rec base : Nat) (hc : v "cb" ≤ rec) (hr : rec + (v "f" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (record : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ b < v "f" + 1, lab x (rec + b) = record b) :
    c_eval (phaseCom v tb rec base) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "f" + 1),
        if record b then HoareLoop4StepChannel.ventSign v tb base b (lab x) else 1) lab := by
  obtain ⟨_, _, _, _, _, hpc⟩ := split_geo v h
  exact HoareLoop4PhaseConsume.vent_grid v tb rec base (by omega) hr S α lab record hrec

/-- Both products through their parsed rows, then both phaseup grids. -/
theorem products_vents_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hz : ∀ x ∈ S, ∀ j < 2 ^ v "w4", lab x (v "ppBase" + j) = false)
    (first second : Nat → Bool)
    (hfirst : ∀ x ∈ S, ∀ b < v "f" + 1, lab x (recordBase v + v "f" + b) = first b)
    (hsecond : ∀ x ∈ S, ∀ b < v "f" + 1, lab x (mx2Base v + b) = second b) :
    c_eval (.useq (.useq (ppLCmd v) (ppHCmd v))
        (.useq (phaseACmd v tb) (phaseBCmd v tb))) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦
        (α x * ∏ b ∈ Finset.range (v "f" + 1), if first b then
          HoareLoop4StepChannel.ventSign v tb (v "tOff" * 4096) b (productsLabel v (lab x))
          else 1) *
        ∏ b ∈ Finset.range (v "f" + 1), if second b then
          HoareLoop4StepChannel.ventSign v tb ((v "tOff" + 2 ^ v "w4") * 4096) b
            (productsLabel v (lab x)) else 1) (fun x ↦ productsLabel v (lab x)) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := bands v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hbd := h.band_dim
  have hpt := h.pp_top; have htc := h.top_cb
  have hlk : v "cb" ≤ recordBase v := by omega
  have hA : recordBase v + v "f" + (v "f" + 1) ≤ v "dim" := by omega
  have hB : mx2Base v + (v "f" + 1) ≤ v "dim" := by omega
  have hArec (x : ι) (hx : x ∈ S) (b : Nat) (hb : b < v "f" + 1) :
      productsLabel v (lab x) (recordBase v + v "f" + b) = first b := by
    rw [productsLabel_record v h _ _ (by omega)]
    exact hfirst x hx b hb
  have hBrec (x : ι) (hx : x ∈ S) (b : Nat) (hb : b < v "f" + 1) :
      productsLabel v (lab x) (mx2Base v + b) = second b := by
    rw [productsLabel_record v h _ _ (by omega)]
    exact hsecond x hx b hb
  rw [c_eval_useq, products_family c v h hv S α lab hz, c_eval_useq]
  change c_eval (phaseCom v tb (mx2Base v) _)
    (c_eval (phaseCom v tb (recordBase v + v "f") _)
      (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) = _
  rw [vent_family v h tb _ (v "tOff" * 4096) (by omega) hA S α _ first hArec]
  exact vent_family v h tb _ _ (by omega) hB S _ _ second hBrec

/-- The high release's command at its record base. -/
theorem relH_eq (v : String → Nat) :
    relHCmd v = PPRelease.ppReleaseCom (v "dim") (rest v) (v "addrBase" + half v)
      (v "ppBase" + 2 ^ half v) (relBase v + relW v) PPRelease.lamCZ := by
  unfold relHCmd relW
  congr 1
  have := Nat.lt_two_pow_self (n := half v)
  omega

/-- The two actual releases compose using their parsed pre/postconditions. -/
theorem releases_family (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hlo : ∀ x ∈ S, ∀ j < 2 ^ half v, lab x (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ lab x (v "addrBase" + t)) (half v)) j (half v))
    (hhi : ∀ x ∈ S, ∀ j < 2 ^ rest v,
      relAct (half v) (v "addrBase") (v "ppBase") (lab x) (v "ppBase" + 2 ^ half v + j) =
      ppUpto (bitWord (fun t ↦ relAct (half v) (v "addrBase") (v "ppBase") (lab x)
        (v "addrBase" + half v + t)) (rest v)) j (rest v))
    (hz : ∀ x ∈ S, ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → lab x q = false) :
    forgetRest (v "dim") ((above (v "dim") (relBase v)).filter
      (fun q ↦ decide (q < relBase v + relW v + relWH v)))
      (c_eval (.useq (relLCmd v) (relHCmd v)) (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") ((above (v "dim") (relBase v)).filter
        (fun q ↦ decide (q < relBase v + relW v + relWH v)))
        (superOf (v "dim") S α (fun x ↦ relAct (rest v) (v "addrBase" + half v)
          (v "ppBase" + 2 ^ half v) (relAct (half v) (v "addrBase") (v "ppBase") (lab x)))) := by
  let base := relBase v
  let lo := HoareLoop4ProductConsume.values v false
  let hi := HoareLoop4ProductConsume.values v true
  let lc := HoareLoop4ProductConsume.context c v false
  let hc := HoareLoop4ProductConsume.context c v true
  have lv := HoareLoop4ProductConsume.context_values c v false hv
  have hvh := HoareLoop4ProductConsume.context_values c v true hv
  obtain ⟨lowSep, lowCb, lowFit⟩ := HoareLoop4ProductConsume.release_geometry v h false
  obtain ⟨highSep, highCb, highFit⟩ := HoareLoop4ProductConsume.release_geometry v h true
  have first := HoareProductActionConsume.release_on_action 0 lc lo lv lowSep lowCb lowFit
    S α lab hlo (fun x hx q hq hd ↦ hz x hx q hq (by
      change q < relBase v + (2 ^ half v - half v - 1) at hd
      change q < relBase v + relW v + relWH v
      unfold relW; omega)) _
    (HoarePowerProductRelease.block 0 lc lo lv)
  have highCut : hi "ppBase" + 2 ^ hi "k" ≤ base := by
    obtain ⟨hh, hr, hhr, hlo', hhi', hcb⟩ := split_geo v h
    obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := bands v h
    obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
    change v "ppBase" + 2 ^ half v + 2 ^ rest v ≤ relBase v
    omega
  have highFit' : HoareProductReleaseConsume.endRecord hi ≤ hi "dim" := by
    change relBase v + relW v + (2 ^ rest v - rest v - 1) ≤ v "dim"
    change relBase v + relW v + (2 ^ rest v - rest v - 1) ≤ v "dim" at highFit
    exact highFit
  have zeroHigh (x : ι) (hx : x ∈ S) (q : Nat) (hq : base ≤ q)
      (hd : q < HoareProductReleaseConsume.endRecord hi) :
      relAct (half v) (v "addrBase") (v "ppBase") (lab x) q = false := by
    rw [relAct_off (half v) (v "addrBase") (v "ppBase") lowSep (lab x) q (by
      rintro ⟨j, hj, he⟩
      change v "ppBase" + 2 ^ half v ≤ relBase v at lowCb
      omega)]
    exact hz x hx q hq (by
      change q < relBase v + relW v + (2 ^ rest v - rest v - 1) at hd
      unfold relWH; omega)
  have filt : (above (v "dim") (relBase v)).filter
      (fun q ↦ decide (q < relBase v + relW v + relWH v)) =
      (above (v "dim") base).filter
        (fun q ↦ decide (q < HoareProductReleaseConsume.endRecord hi)) := rfl
  rw [c_eval_useq, relH_eq v, filt]
  exact HoareProductActionConsume.release_on_marginal 0 hc hi hvh highSep base highCut
    (Nat.le_add_right _ _) highFit' S α
    (fun x ↦ relAct (half v) (v "addrBase") (v "ppBase") (lab x))
    hhi zeroHigh (c_eval (relLCmd v) (superOf (v "dim") S α lab)) first _
    (HoarePowerProductRelease.block 0 hc hi hvh)

/-- The two product postconditions supply both release product-word preconditions. -/
theorem products_release_inputs (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ v "w4", f (v "ppBase" + j) = false) :
    (∀ j < 2 ^ half v, productsLabel v f (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (half v))
        j (half v)) ∧
    (∀ j < 2 ^ rest v, relAct (half v) (v "addrBase") (v "ppBase") (productsLabel v f)
        (v "ppBase" + 2 ^ half v + j) =
      ppUpto (bitWord (fun t ↦ relAct (half v) (v "addrBase") (v "ppBase")
        (productsLabel v f) (v "addrBase" + half v + t)) (rest v)) j (rest v)) := by
  obtain ⟨hh, hr, hhr, hsL, hsH, hcb⟩ := split_geo v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hsum := h.sum
  have hhalves := h.halves; have hap := h.addr_pp
  have lo : ∀ j < 2 ^ half v, f (v "ppBase" + j) = false :=
    fun j hj ↦ hz j (by omega)
  have addrL (t : Nat) (ht : t < half v) :
      f (v "addrBase" + t) =
        (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (half v)).testBit t := by
    rw [testBit_bitWord _ _ _ ht]
    unfold productsLabel
    rw [ppAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
      hr hsH _ _ (by rintro ⟨j, hj, he⟩; omega),
      ppAct_off (half v) (v "addrBase") (v "ppBase") hh hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
  have hi : ∀ j < 2 ^ rest v,
      ppAct (half v) (v "addrBase") (v "ppBase") f (v "ppBase" + 2 ^ half v + j) = false := by
    intro j hj
    rw [ppAct_off (half v) (v "addrBase") (v "ppBase") hh hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    simpa only [Nat.add_assoc] using! hz (2 ^ half v + j) (by omega)
  have addrH (t : Nat) (ht : t < rest v) :
      ppAct (half v) (v "addrBase") (v "ppBase") f (v "addrBase" + half v + t) =
        (bitWord (fun t ↦ relAct (half v) (v "addrBase") (v "ppBase")
          (productsLabel v f) (v "addrBase" + half v + t)) (rest v)).testBit t := by
    rw [testBit_bitWord _ _ _ ht,
      relAct_off (half v) (v "addrBase") (v "ppBase") hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
    unfold productsLabel
    rw [ppAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
      hr hsH _ _ (by rintro ⟨j, hj, he⟩; omega)]
  constructor
  · intro j hj
    unfold productsLabel
    rw [ppAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
      hr hsH _ (v "ppBase" + j) (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ hh hsL f lo addrL).1 j hj
  · intro j hj
    rw [relAct_off (half v) (v "addrBase") (v "ppBase") hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ hr hsH _ hi addrH).1 j hj

/-- The postconditions of both releases restore the original data labels. -/
theorem products_release_cancel (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ v "w4", f (v "ppBase" + j) = false) :
    relAct (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
      (relAct (half v) (v "addrBase") (v "ppBase") (productsLabel v f)) = f := by
  obtain ⟨hh, hr, hhr, hsL, hsH, hcb⟩ := split_geo v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hsum := h.sum
  obtain ⟨low, high⟩ := products_release_inputs v h f hz
  funext q
  by_cases hl : ∃ j < 2 ^ half v, q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hl
    rw [relAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
      hsH _ _ (by rintro ⟨t, ht, he⟩; omega)]
    rw [relAct_clears_pp_at_every_k _ _ _ _ j hsL _ hj low
      (fun t ht ↦ (testBit_bitWord (fun s ↦ productsLabel v f (v "addrBase" + s))
        (half v) t ht).symm), hz j (by omega)]
  · by_cases hh' : ∃ j < 2 ^ rest v, q = v "ppBase" + 2 ^ half v + j
    · obtain ⟨j, hj, rfl⟩ := hh'
      rw [relAct_clears_pp_at_every_k _ _ _ _ j hsH _ hj high
        (fun t ht ↦ (testBit_bitWord (fun s ↦ relAct (half v) (v "addrBase")
          (v "ppBase") (productsLabel v f) (v "addrBase" + half v + s))
          (rest v) t ht).symm)]
      simpa only [Nat.add_assoc] using! (hz (2 ^ half v + j) (by omega)).symm
    · rw [relAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
        hsH _ _ hh', relAct_off (half v) (v "addrBase") (v "ppBase") hsL _ _ hl]
      unfold productsLabel
      rw [ppAct_off (rest v) (v "addrBase" + half v) (v "ppBase" + 2 ^ half v)
        hr hsH _ _ hh', ppAct_off (half v) (v "addrBase") (v "ppBase") hh hsL _ _ hl]

/-- Both release preconditions follow from the preceding product postconditions. -/
theorem releases_products_family (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ v "w4", lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → lab x q = false) :
    forgetRest (v "dim") ((above (v "dim") (relBase v)).filter
      (fun q ↦ decide (q < relBase v + relW v + relWH v)))
      (c_eval (.useq (relLCmd v) (relHCmd v))
        (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) =
      forgetRest (v "dim") ((above (v "dim") (relBase v)).filter
        (fun q ↦ decide (q < relBase v + relW v + relWH v)))
        (superOf (v "dim") S α lab) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := bands v h
  obtain ⟨hq1, hq2, hq3⟩ := pow_pos3 v
  have hpt := h.pp_top; have htc := h.top_cb
  have fresh (x : ι) (hx : x ∈ S) (q : Nat) (hq : relBase v ≤ q)
      (hd : q < relBase v + relW v + relWH v) :
      productsLabel v (lab x) q = false := by
    rw [productsLabel_record v h _ _ (by omega)]
    exact hz x hx q hq hd
  refine (releases_family c v h hv S α (fun x ↦ productsLabel v (lab x))
    (fun x hx ↦ (products_release_inputs v h (lab x) (hpp x hx)).1)
    (fun x hx ↦ (products_release_inputs v h (lab x) (hpp x hx)).2) fresh).trans ?_
  apply congrArg _
  exact HoareCascadeConsume.superOf_congr_on _ _ _ _ _
    (fun x hx q _ ↦ congrFun (products_release_cancel v h (lab x) (hpp x hx)) q)

/-- The two products, two phase loops and two releases through their parsed rows. -/
theorem products_vents_releases_family (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (tb : Nat → Nat) (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ v "w4", lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, relBase v ≤ q → q < relBase v + relW v + relWH v → lab x q = false)
    (first second : Nat → Bool)
    (hfirst : ∀ x ∈ S, ∀ b < v "f" + 1, lab x (recordBase v + v "f" + b) = first b)
    (hsecond : ∀ x ∈ S, ∀ b < v "f" + 1, lab x (mx2Base v + b) = second b) :
    forgetRest (v "dim") ((above (v "dim") (relBase v)).filter
      (fun q ↦ decide (q < relBase v + relW v + relWH v)))
      (c_eval (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
          (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v)))
        (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") ((above (v "dim") (relBase v)).filter
        (fun q ↦ decide (q < relBase v + relW v + relWH v)))
        (superOf (v "dim") S (fun x ↦
          (α x * ∏ b ∈ Finset.range (v "f" + 1), if first b then
            HoareLoop4StepChannel.ventSign v tb (v "tOff" * 4096) b (productsLabel v (lab x))
            else 1) *
          ∏ b ∈ Finset.range (v "f" + 1), if second b then
            HoareLoop4StepChannel.ventSign v tb ((v "tOff" + 2 ^ v "w4") * 4096) b
              (productsLabel v (lab x)) else 1) lab) := by
  rw [c_eval_useq, products_vents_family F c v h hv tb ht S α lab hpp first second hfirst
    hsecond]
  exact releases_products_family c v h hv S _ lab hpp hz

#verify_clean products_family
#verify_clean productsLabel_record
#verify_clean vent_family
#verify_clean products_vents_family
#verify_clean relH_eq
#verify_clean releases_family
#verify_clean products_release_inputs
#verify_clean products_release_cancel
#verify_clean releases_products_family
#verify_clean products_vents_releases_family

end FormalRV.Audit.Gidney2025.HoareLoop4StepCells
