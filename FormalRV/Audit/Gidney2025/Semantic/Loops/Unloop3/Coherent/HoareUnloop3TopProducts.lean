import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3TopReq
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictSuffix

/-!
The reverse third loop's closing products, vent and releases, through the parsed
`powerProduct`, `maskedPhaseFlips` and `powerProductRelease` rows, at the top's own placement:
the reverse step's family lemmas restated on the few layout facts they read, with the release
records at any base.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa cif_pair_channel)
open HoareUnloop3StepLowering (phaseCom phaseCell)
open HoareUnloop3StepCells (powerValues powerContext powerContext_values productsLabel ventSign
  phaseValues phaseContext phaseContext_values relW)
open ReadoutGraphSupport (evalLin pair_of_two_family range_phase_pair)
open LookupPP (ppAct ppAct_bands relAct)
open GidneyEkera2021.SemanticProof (ppAct_off relAct_off relAct_clears_pp_at_every_k ppUpto)

/-- The layout facts the products, vents and releases read. -/
structure PLay (v : String → Nat) : Prop where
  w_pos : 0 < v "w3"
  addr_pp : v "addrBase" + 2 * v "w3" ≤ v "ppBase"
  pp_dim : v "ppBase" + 2 ^ (2 * v "w3") ≤ v "dim"

theorem PLay.pow {v : String → Nat} (h : PLay v) :
    v "w3" < 2 ^ v "w3" ∧ 2 * v "w3" < 2 ^ (2 * v "w3") ∧
      2 ^ v "w3" + 2 ^ v "w3" ≤ 2 ^ (2 * v "w3") :=
  HoareUnloop3TopCells.pow3 (v "w3") h.w_pos

/-! ### The two products -/

theorem pp_family (v : String → Nat) (h : PLay v)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hz : ∀ i ∈ S, ∀ j < 2 ^ (2 * v "w3"), f i (v "ppBase" + j) = false) :
    c_eval (.useq (HoareUnloop3TopLowering.ppLCmd v) (HoareUnloop3TopLowering.ppHCmd v))
      (superOf (v "dim") S a f) =
      superOf (v "dim") S a (fun i ↦ productsLabel v (f i)) := by
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have ha := h.addr_pp
  have hd := h.pp_dim
  have one (ab pb : Nat) (hs : ab + v "w3" ≤ pb)
      (hf : pb + 2 ^ v "w3" ≤ v "dim") (g : I → Nat → Bool)
      (hp : ∀ i ∈ S, ∀ j < 2 ^ v "w3", g i (pb + j) = false) :
      c_eval (GidneyEkera2021.HoarePowerProductCoh.command (v "dim") ab pb (v "w3"))
        (superOf (v "dim") S a g) =
        superOf (v "dim") S a (fun i ↦ LookupPP.ppAct (v "w3") ab pb (g i)) := by
    let pv := powerValues v ab pb 0
    let pc := powerContext v ab pb 0
    have hv := powerContext_values v ab pb 0
    exact HoareProductActionConsume.compute_on_action 0 pc pv hv h.w_pos hs hf S a g hp
      _ (HoareLeafContracts.powerProduct_block 0 pc pv hv)
  rw [c_eval_useq, show c_eval (HoareUnloop3TopLowering.ppLCmd v) (superOf (v "dim") S a f) = _
    from one (v "addrBase") (v "ppBase") (by omega) (by omega) f
      (fun i hi j hj ↦ hz i hi j (by omega))]
  apply one (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (by omega) (by omega)
  intro i hi j hj
  rw [GidneyEkera2021.SemanticProof.ppAct_off _ _ _ h.w_pos (by omega) _ _
    (by rintro ⟨k, hk, he⟩; omega)]
  simpa only [Nat.add_assoc] using hz i hi (2 ^ v "w3" + j) (by omega)

theorem pp_pair (v : String → Nat) (h : PLay v) (f g : Nat → Bool)
    (hf : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false)
    (hg : ∀ j < 2 ^ (2 * v "w3"), g (v "ppBase" + j) = false) :
    c_eval (.useq (HoareUnloop3TopLowering.ppLCmd v) (HoareUnloop3TopLowering.ppHCmd v))
      (outerOf (v "dim") f g) =
      outerOf (v "dim") (productsLabel v f) (productsLabel v g) := by
  have hp := pair_of_two_family (evalLin (.useq (HoareUnloop3TopLowering.ppLCmd v)
    (HoareUnloop3TopLowering.ppHCmd v))) LinearMap.id f g
    id (productsLabel v) (fun _ ↦ 1) (fun β ↦ by
      have := pp_family v h Finset.univ β (fun z ↦ if z then g else f)
        (fun z _ j hj ↦ by cases z <;> simp [hf j hj, hg j hj])
      simpa only [mul_one, productsLabel, id] using this)
  simpa using hp

#verify_clean pp_pair

/-! ### The two releases -/

theorem rel_inputs (v : String → Nat) (h : PLay v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    (∀ j < 2 ^ v "w3", productsLabel v f (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (v "w3"))
        j (v "w3")) ∧
    (∀ j < 2 ^ v "w3", relAct (v "w3") (v "addrBase") (v "ppBase") (productsLabel v f)
        (v "ppBase" + 2 ^ v "w3" + j) =
      ppUpto (bitWord (fun t ↦ relAct (v "w3") (v "addrBase") (v "ppBase")
        (productsLabel v f) (v "addrBase" + v "w3" + t)) (v "w3")) j (v "w3")) := by
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  have lo : ∀ j < 2 ^ v "w3", f (v "ppBase" + j) = false :=
    fun j hj ↦ hz j (by omega)
  have addrL (t : Nat) (ht : t < v "w3") :
      f (v "addrBase" + t) =
        (bitWord (fun t ↦ productsLabel v f (v "addrBase" + t)) (v "w3")).testBit t := by
    rw [testBit_bitWord _ _ _ ht]
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ _ (by rintro ⟨j, hj, he⟩; omega),
      ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
  have hi : ∀ j < 2 ^ v "w3",
      ppAct (v "w3") (v "addrBase") (v "ppBase") f
        (v "ppBase" + 2 ^ v "w3" + j) = false := by
    intro j hj
    rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    simpa only [Nat.add_assoc] using hz (2 ^ v "w3" + j) (by omega)
  have addrH (t : Nat) (ht : t < v "w3") :
      ppAct (v "w3") (v "addrBase") (v "ppBase") f (v "addrBase" + v "w3" + t) =
        (bitWord (fun t ↦ relAct (v "w3") (v "addrBase") (v "ppBase")
          (productsLabel v f) (v "addrBase" + v "w3" + t)) (v "w3")).testBit t := by
    rw [testBit_bitWord _ _ _ ht,
      relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _
        (by rintro ⟨j, hj, he⟩; omega)]
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ _ (by rintro ⟨j, hj, he⟩; omega)]
  constructor
  · intro j hj
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      h.w_pos hsH _ (v "ppBase" + j) (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ h.w_pos hsL f lo addrL).1 j hj
  · intro j hj
    rw [relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ _ h.w_pos hsH _ hi addrH).1 j hj

theorem rel_cancel (v : String → Nat) (h : PLay v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    relAct (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      (relAct (v "w3") (v "addrBase") (v "ppBase") (productsLabel v f)) = f := by
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  obtain ⟨low, high⟩ := rel_inputs v h f hz
  funext q
  by_cases hl : ∃ j < 2 ^ v "w3", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hl
    rw [relAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
      hsH _ _ (by rintro ⟨t, ht, he⟩; omega)]
    rw [relAct_clears_pp_at_every_k _ _ _ _ j hsL _ hj low
      (fun t ht ↦ (testBit_bitWord (fun s ↦ productsLabel v f (v "addrBase" + s))
        (v "w3") t ht).symm), hz j (by omega)]
  · by_cases hh : ∃ j < 2 ^ v "w3", q = v "ppBase" + 2 ^ v "w3" + j
    · obtain ⟨j, hj, rfl⟩ := hh
      rw [relAct_clears_pp_at_every_k _ _ _ _ j hsH _ hj high
        (fun t ht ↦ (testBit_bitWord (fun s ↦ relAct (v "w3") (v "addrBase")
          (v "ppBase") (productsLabel v f) (v "addrBase" + v "w3" + s))
          (v "w3") t ht).symm)]
      simpa only [Nat.add_assoc] using (hz (2 ^ v "w3" + j) (by omega)).symm
    · rw [relAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
        hsH _ _ hh, relAct_off (v "w3") (v "addrBase") (v "ppBase") hsL _ _ hl]
      unfold productsLabel
      rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
        h.w_pos hsH _ _ hh, ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _ hl]

#verify_clean rel_cancel

/-- The release records from base `rb`. -/
noncomputable def relRecsAt (v : String → Nat) (rb : Nat) : List Nat :=
  (HoareProductFamilyConsume.above (v "dim") rb).filter
    (fun q ↦ decide (q < rb + relW v + relW v))

theorem rel_family (v : String → Nat) (h : PLay v) (rb : Nat)
    (hcut : v "ppBase" + 2 ^ (2 * v "w3") ≤ rb) (hfit : rb + relW v + relW v ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hlo : ∀ x ∈ S, ∀ j < 2 ^ v "w3", lab x (v "ppBase" + j) =
      ppUpto (bitWord (fun t ↦ lab x (v "addrBase" + t)) (v "w3")) j (v "w3"))
    (hhi : ∀ x ∈ S, ∀ j < 2 ^ v "w3",
      LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x)
        (v "ppBase" + 2 ^ v "w3" + j) =
      ppUpto (bitWord (fun t ↦ LookupPP.relAct (v "w3") (v "addrBase")
        (v "ppBase") (lab x) (v "addrBase" + v "w3" + t)) (v "w3")) j (v "w3"))
    (hz : ∀ x ∈ S, ∀ q, rb ≤ q → q < rb + relW v + relW v → lab x q = false) :
    forgetRest (v "dim") (relRecsAt v rb)
      (c_eval (.useq (PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase") (v "ppBase") rb
          PPRelease.lamCZ) (PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3")
          (v "ppBase" + 2 ^ v "w3") (rb + relW v) PPRelease.lamCZ))
        (superOf (v "dim") S α lab)) =
      forgetRest (v "dim") (relRecsAt v rb)
        (superOf (v "dim") S α (fun x ↦ LookupPP.relAct (v "w3")
          (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
            (LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x)))) := by
  let lo := powerValues v (v "addrBase") (v "ppBase") rb
  let hi := powerValues v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") (rb + relW v)
  let lc := powerContext v (v "addrBase") (v "ppBase") rb
  let hc := powerContext v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") (rb + relW v)
  have lv := powerContext_values v (v "addrBase") (v "ppBase") rb
  have hv := powerContext_values v (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3")
    (rb + relW v)
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have ha := h.addr_pp
  have lowSep : lo "addrBase" + lo "k" ≤ lo "ppBase" := by
    change v "addrBase" + v "w3" ≤ v "ppBase"; omega
  have lowCb : lo "ppBase" + 2 ^ lo "k" ≤ lo "cb" := by
    change v "ppBase" + 2 ^ v "w3" ≤ rb; omega
  have lowFit : lo "cb" + (2 ^ lo "k" - lo "k" - 1) ≤ lo "dim" := by
    change rb + relW v ≤ v "dim"; unfold relW at hfit ⊢; omega
  have first := HoareProductActionConsume.release_on_action 0 lc lo lv lowSep lowCb lowFit
    S α lab hlo (fun x hx q hq hd ↦ hz x hx q hq (by
      change q < rb + relW v at hd
      omega)) _
    (HoarePowerProductRelease.block 0 lc lo lv)
  have highSep : hi "addrBase" + hi "k" ≤ hi "ppBase" := by
    change v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3"; omega
  have highCut : hi "ppBase" + 2 ^ hi "k" ≤ rb := by
    change v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3" ≤ rb; omega
  have highFit : HoareProductReleaseConsume.endRecord hi ≤ hi "dim" := by
    change rb + relW v + relW v ≤ v "dim"; exact hfit
  have zeroHigh (x : ι) (hx : x ∈ S) (q : Nat) (hq : rb ≤ q)
      (hd : q < HoareProductReleaseConsume.endRecord hi) :
      LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x) q = false := by
    rw [GidneyEkera2021.SemanticProof.relAct_off (v "w3") (v "addrBase") (v "ppBase")
      lowSep (lab x) q (by
      rintro ⟨j, hj, he⟩; change v "ppBase" + 2 ^ v "w3" ≤ rb at lowCb; omega)]
    exact hz x hx q hq hd
  rw [c_eval_useq]
  exact HoareProductActionConsume.release_on_marginal 0 hc hi hv highSep rb highCut
    (Nat.le_add_right _ _) highFit S α
    (fun x ↦ LookupPP.relAct (v "w3") (v "addrBase") (v "ppBase") (lab x))
    hhi zeroHigh _ first _ (HoarePowerProductRelease.block 0 hc hi hv)

/-- Both releases undo both products on a family, with the release records forgotten. -/
theorem rel_products_family (v : String → Nat) (h : PLay v) (rb : Nat)
    (hcut : v "ppBase" + 2 ^ (2 * v "w3") ≤ rb) (hfit : rb + relW v + relW v ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool)
    (hpp : ∀ x ∈ S, ∀ j < 2 ^ (2 * v "w3"), lab x (v "ppBase" + j) = false)
    (hz : ∀ x ∈ S, ∀ q, rb ≤ q → q < rb + relW v + relW v → lab x q = false) :
    forgetRest (v "dim") (relRecsAt v rb)
      (c_eval (.useq (PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase") (v "ppBase") rb
          PPRelease.lamCZ) (PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3")
          (v "ppBase" + 2 ^ v "w3") (rb + relW v) PPRelease.lamCZ))
        (superOf (v "dim") S α (fun x ↦ productsLabel v (lab x)))) =
      forgetRest (v "dim") (relRecsAt v rb) (superOf (v "dim") S α lab) := by
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have ha := h.addr_pp
  have fresh (x : ι) (hx : x ∈ S) (q : Nat) (hq : rb ≤ q) (hd : q < rb + relW v + relW v) :
      productsLabel v (lab x) q = false := by
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") h.w_pos
      (by omega) _ _ (by rintro ⟨j, hj, he⟩; omega), ppAct_off (v "w3") (v "addrBase")
      (v "ppBase") h.w_pos (by omega) _ _ (by rintro ⟨j, hj, he⟩; omega)]
    exact hz x hx q hq hd
  refine (rel_family v h rb hcut hfit S α (fun x ↦ productsLabel v (lab x))
    (fun x hx ↦ (rel_inputs v h (lab x) (hpp x hx)).1)
    (fun x hx ↦ (rel_inputs v h (lab x) (hpp x hx)).2) fresh).trans ?_
  apply congrArg _
  exact HoareCascadeConsume.superOf_congr_on _ _ _ _ _
    (fun x hx q _ ↦ congrFun (rel_cancel v h (lab x) (hpp x hx)) q)

/-- Both releases undo both products on a pair, with the release records forgotten. -/
theorem rel_pair (v : String → Nat) (h : PLay v) (rb : Nat)
    (hcut : v "ppBase" + 2 ^ (2 * v "w3") ≤ rb) (hfit : rb + relW v + relW v ≤ v "dim")
    (f g : Nat → Bool)
    (hpf : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false)
    (hpg : ∀ j < 2 ^ (2 * v "w3"), g (v "ppBase" + j) = false)
    (hzf : ∀ q, rb ≤ q → q < rb + relW v + relW v → f q = false)
    (hzg : ∀ q, rb ≤ q → q < rb + relW v + relW v → g q = false) :
    forgetRest (v "dim") (relRecsAt v rb)
      (c_eval (.useq (PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase") (v "ppBase") rb
          PPRelease.lamCZ) (PPRelease.ppReleaseCom (v "dim") (v "w3") (v "addrBase" + v "w3")
          (v "ppBase" + 2 ^ v "w3") (rb + relW v) PPRelease.lamCZ))
        (outerOf (v "dim") (productsLabel v f) (productsLabel v g))) =
      forgetRest (v "dim") (relRecsAt v rb) (outerOf (v "dim") f g) := by
  have hp := pair_of_two_family ((HoareUnloop3StepCells.forgetLin (v "dim")
      (relRecsAt v rb)).comp (evalLin (.useq (PPRelease.ppReleaseCom (v "dim") (v "w3")
        (v "addrBase") (v "ppBase") rb PPRelease.lamCZ) (PPRelease.ppReleaseCom (v "dim")
        (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") (rb + relW v)
        PPRelease.lamCZ)))) (HoareUnloop3StepCells.forgetLin (v "dim") (relRecsAt v rb)) f g
    (productsLabel v) id (fun _ ↦ 1) (fun β ↦ by
      have := rel_products_family v h rb hcut hfit Finset.univ β (fun z ↦ if z then g else f)
        (fun z _ j hj ↦ by cases z <;> simp [hpf j hj, hpg j hj])
        (fun z _ q hq hd ↦ by cases z <;> simp [hzf q hq hd, hzg q hq hd])
      simpa only [mul_one, id] using this)
  simpa using hp

#verify_clean rel_pair

/-! ### The closing vent -/

theorem phase_req (F : Nat) (c : Ctx) (v : String → Nat) (h : PLay v) (base b : Nat) :
    SProp'.holds TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b)
      TransplantedLeafSpecs.g25MaskedPhaseFlipsReq.requires := by
  have hv := phaseContext_values c v base b
  have va (n : String) (hn : n ∈ GidneyEkera2021.HoareMaskedPhaseFlips.names) :=
    valN_var TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b) n
      (phaseValues v base b n) (hv n hn)
  have vl := valN_pow TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b)
    (.lit 2) (.var "kL") 2 (v "w3") (valN_lit _ _ _ _)
    (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names]))
  have vh := valN_pow TransplantedLeafSpecs.Row.gDefsHere (F + 1) (phaseContext c v base b)
    (.lit 2) (.var "kH") 2 (v "w3") (valN_lit _ _ _ _)
    (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names]))
  obtain ⟨hg1, hg2, hg3⟩ := h.pow
  have hd := h.pp_dim
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨holds_lt _ _ _ _ _ 0 (v "w3") (valN_lit _ _ _ _)
    (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) h.w_pos,
    holds_lt _ _ _ _ _ 0 (v "w3") (valN_lit _ _ _ _)
      (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) h.w_pos, ?_, ?_⟩
  · exact holds_le _ _ _ _ _ (v "ppBase" + 2 ^ v "w3") (v "ppBase" + 2 ^ v "w3")
      (valN_add _ _ _ _ _ _ _
        (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) vl)
      (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) le_rfl
  · exact holds_le _ _ _ _ _ (v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") (v "dim")
      (valN_add _ _ _ _ _ _ _
        (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) vh)
      (va _ (by simp [GidneyEkera2021.HoareMaskedPhaseFlips.names])) (by omega)

theorem vent_body_pairT (F : Nat) (c : Ctx) (v : String → Nat) (h : PLay v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (base b : Nat) (f g : Nat → Bool) :
    c_eval (GidneyEkera2021.SemanticProof.mpfCom (v "dim")
        (fun i k ↦ Nat.testBit (tb (base + b * 2 ^ v "w3" + i)) k) (v "ppBase")
        (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3") (2 ^ v "w3")) (outerOf (v "dim") f g) =
      (ventSign v tb base b f * star (ventSign v tb base b g)) • outerOf (v "dim") f g := by
  have hp := pair_of_two_family (evalLin (GidneyEkera2021.SemanticProof.mpfCom (v "dim")
      (fun i k ↦ Nat.testBit (tb (base + b * 2 ^ v "w3" + i)) k) (v "ppBase")
      (v "ppBase" + 2 ^ v "w3") (2 ^ v "w3") (2 ^ v "w3"))) LinearMap.id f g id id
    (ventSign v tb base b) (fun β ↦ by
      have step := HoareMaskedPhaseConsume.row_on_superposition F (phaseContext c v base b)
        (phaseValues v base b) (phaseContext_values c v base b) tb ht
        (phase_req F c v h base b) Finset.univ β (fun z ↦ if z then g else f) _
        (HoareMaskedPhaseConsume.source_row F (phaseContext c v base b)
          (phaseValues v base b) (phaseContext_values c v base b) tb ht)
      simpa only [HoareMaskedPhaseConsume.sign_value, id] using step)
  simpa only [id] using hp

theorem vent_loop_pairT (F : Nat) (c : Ctx) (v : String → Nat) (h : PLay v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (rec base : Nat)
    (hr : rec + (v "ell" + 1) ≤ v "dim") (f g : Nat → Bool) :
    c_eval (phaseCom v tb rec base) (outerOf (v "dim") f g) =
      (∏ b ∈ Finset.range (v "ell" + 1), cifKappa (rec + b) (fun f' g' ↦
        ventSign v tb base b f' * star (ventSign v tb base b g')) f g) •
        outerOf (v "dim") f g := by
  apply range_phase_pair (v "dim") (phaseCell v tb rec base) _ (v "ell" + 1) f g
  intro b hb z
  rw [c_eval_smul, phaseCell, cif_pair_channel (v "dim") (rec + b) (by omega) _ id _
    (fun f' g' ↦ vent_body_pairT F c v h tb ht base b f' g') f g, smul_smul]
  congr 2 <;> simp [FormalRV.Shor.ProgramAdapters.CircPairRail.cifSem]

#verify_clean vent_loop_pairT

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
