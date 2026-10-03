import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictReadout
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepChannel

/-!
Reverse step, statements 16-23 and the vent phases: products, vent loops, releases, uncopies, and
the cancellation of every table-dependent readout sign.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.ReadoutGraphSupport

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)

/-- A family result on two-label families, linear in the amplitudes, determines the action on
the cross term of the two labels, with its exact relative phase. -/
theorem pair_of_two_family {dim : Nat} (L R : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (f g : Nat → Bool) (iota pi : (Nat → Bool) → Nat → Bool) (phi : (Nat → Bool) → ℂ)
    (hfam : ∀ b : Bool → ℂ,
      L (superOf dim Finset.univ b (fun z ↦ iota (if z then g else f))) =
        R (superOf dim Finset.univ (fun z ↦ b z * phi (if z then g else f))
          (fun z ↦ pi (if z then g else f)))) :
    L (outerOf dim (iota f) (iota g)) =
      R ((phi f * star (phi g)) • outerOf dim (pi f) (pi g)) := by
  let lab : Bool → Nat → Bool := fun z ↦ if z then g else f
  let input : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ z : Bool, (LinearMap.proj z).smulRight (f_to_vec dim (iota (lab z)))
  let output : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ z : Bool, (LinearMap.proj z).smulRight (phi (lab z) • f_to_vec dim (pi (lab z)))
  have hp := linear_pair_of_pure_family L R input output (fun b ↦ by
    simpa only [input, output, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, superOf_eq_ket, smul_smul] using hfam b)
    (Pi.single false 1) (Pi.single true 1)
  simpa [input, output, lab, Fintype.sum_bool, Pi.single_apply, outerOf,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm] using hp

/-- The loop rule for cells that only multiply one basis pair by a phase. -/
theorem range_phase_pair (dim : Nat) (cell : Nat → BaseCom dim) (kappa : Nat → ℂ) (n : Nat)
    (f g : Nat → Bool)
    (hstep : ∀ i, i < n → ∀ z : ℂ,
      c_eval (cell i) (z • outerOf dim f g) = (z * kappa i) • outerOf dim f g) :
    c_eval ((List.range n).foldl (fun acc i ↦ Com.useq acc (cell i)) Com.cskip)
      (outerOf dim f g) = (∏ i ∈ Finset.range n, kappa i) • outerOf dim f g := by
  apply Triple.range cell
    (fun i ρ ↦ ρ = (∏ j ∈ Finset.range i, kappa j) • outerOf dim f g) n ?_ _ (by simp)
  intro i hi
  apply Triple.exactState
  rw [Finset.prod_range_succ, hstep i hi]

#verify_clean pair_of_two_family
#verify_clean range_phase_pair

end FormalRV.Audit.Gidney2025.ReadoutGraphSupport

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa cif_pair_channel)
open HoareUnloop3StepLowering
open ReadoutGraphSupport (evalLin pair_of_two_family range_phase_pair)
open scoped BigOperators ComplexOrder

/-- The masked phase flips of one vent cell, through their proved source row, on a pair. -/
theorem vent_body_pair (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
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
        (phase_requires F c v h base b) Finset.univ β (fun z ↦ if z then g else f) _
        (HoareMaskedPhaseConsume.source_row F (phaseContext c v base b)
          (phaseValues v base b) (phaseContext_values c v base b) tb ht)
      simpa only [HoareMaskedPhaseConsume.sign_value, id] using step)
  simpa only [id] using hp

/-- One vent cell on a pair: record-disagreeing pairs vanish, otherwise the recorded phase. -/
theorem vent_cell_pair (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (rec base b : Nat) (hr : rec + b < v "dim")
    (f g : Nat → Bool) (z : ℂ) :
    c_eval (phaseCell v tb rec base b) (z • outerOf (v "dim") f g) =
      (z * cifKappa (rec + b) (fun f' g' ↦ ventSign v tb base b f' *
        star (ventSign v tb base b g')) f g) • outerOf (v "dim") f g := by
  rw [c_eval_smul, phaseCell, cif_pair_channel (v "dim") (rec + b) hr _ id _
    (fun f' g' ↦ vent_body_pair F c v h tb ht base b f' g') f g, smul_smul]
  congr 2 <;> simp [FormalRV.Shor.ProgramAdapters.CircPairRail.cifSem]

/-- A whole record-conditioned vent loop on a pair. -/
theorem vent_loop_pair (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (rec base : Nat)
    (hr : rec + (v "ell" + 1) ≤ v "dim") (f g : Nat → Bool) :
    c_eval (phaseCom v tb rec base) (outerOf (v "dim") f g) =
      (∏ b ∈ Finset.range (v "ell" + 1), cifKappa (rec + b) (fun f' g' ↦
        ventSign v tb base b f' * star (ventSign v tb base b g')) f g) •
        outerOf (v "dim") f g :=
  range_phase_pair (v "dim") (phaseCell v tb rec base) _ (v "ell" + 1) f g
    (fun b hb z ↦ vent_cell_pair F c v h tb ht rec base b (by omega) f g z)

/-- Both actual product calls on a pair, through their proved source rows. -/
theorem products_pair (v : String → Nat) (h : Layout v) (f g : Nat → Bool)
    (hf : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false)
    (hg : ∀ j < 2 ^ (2 * v "w3"), g (v "ppBase" + j) = false) :
    c_eval (.useq (ppLCmd v) (ppHCmd v)) (outerOf (v "dim") f g) =
      outerOf (v "dim") (productsLabel v f) (productsLabel v g) := by
  have hp := pair_of_two_family (evalLin (.useq (ppLCmd v) (ppHCmd v))) LinearMap.id f g
    id (productsLabel v) (fun _ ↦ 1) (fun β ↦ by
      have := products_family v h Finset.univ β (fun z ↦ if z then g else f)
        (fun z _ j hj ↦ by cases z <;> simp [hf j hj, hg j hj])
      simpa only [mul_one, productsLabel, id] using this)
  simpa using hp

/-- Forgetting a fixed list of wires, as a linear map. -/
noncomputable def forgetLin (dim : Nat) (rs : List Nat) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun := forgetRest dim rs
  map_add' := FormalRV.QParamSpec.BasisForget.forgetRest_add dim rs
  map_smul' := FormalRV.QParamSpec.BasisForget.forgetRest_smul dim rs

/-- The release records of the reverse step. -/
noncomputable def relRecs (v : String → Nat) : List Nat :=
  (HoareProductFamilyConsume.above (v "dim") (records v + 5 * v "ell" + 5)).filter
    (fun q ↦ decide (q < records v + 5 * v "ell" + 5 + relW v + relW v))

/-- Both actual releases undo both products on a pair, through their source rows. -/
theorem releases_pair (v : String → Nat) (h : Layout v) (f g : Nat → Bool)
    (hpf : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false)
    (hpg : ∀ j < 2 ^ (2 * v "w3"), g (v "ppBase" + j) = false)
    (hzf : ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → f q = false)
    (hzg : ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → g q = false) :
    forgetRest (v "dim") (relRecs v) (c_eval (.useq (relLCmd v) (relHCmd v))
      (outerOf (v "dim") (productsLabel v f) (productsLabel v g))) =
      forgetRest (v "dim") (relRecs v) (outerOf (v "dim") f g) := by
  have hp := pair_of_two_family ((forgetLin (v "dim") (relRecs v)).comp
      (evalLin (.useq (relLCmd v) (relHCmd v)))) (forgetLin (v "dim") (relRecs v)) f g
    (productsLabel v) id (fun _ ↦ 1) (fun β ↦ by
      have := releases_products_family v h Finset.univ β (fun z ↦ if z then g else f)
        (fun z _ j hj ↦ by cases z <;> simp [hpf j hj, hpg j hj])
        (fun z _ q hq hd ↦ by cases z <;> simp [hzf q hq hd, hzg q hq hd])
      simpa only [mul_one, id] using this)
  simpa using hp

/-- The two vent phases of statements 18-19 on a pair of product labels. -/
noncomputable def ventPhase (v : String → Nat) (tb : Nat → Nat) (f g : Nat → Bool) : ℂ :=
  (∏ b ∈ Finset.range (v "ell" + 1), cifKappa (release v + v "ell" + b) (fun f' g' ↦
    ventSign v tb (v "tOff" * 4096) b f' * star (ventSign v tb (v "tOff" * 4096) b g')) f g) *
  ∏ b ∈ Finset.range (v "ell" + 1), cifKappa (records v + 4 * v "ell" + 4 + b) (fun f' g' ↦
    ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b f' *
      star (ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b g')) f g

/-- Statements 16-21 of the reverse step (both products, both vent loops, both releases) on a
pair: the data labels return, multiplied by the recorded vent phases of the product labels. -/
theorem suffix_pair (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (f g : Nat → Bool)
    (hpf : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false)
    (hpg : ∀ j < 2 ^ (2 * v "w3"), g (v "ppBase" + j) = false)
    (hzf : ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → f q = false)
    (hzg : ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → g q = false) :
    forgetRest (v "dim") (relRecs v)
      (c_eval (.useq (.useq (.useq (ppLCmd v) (ppHCmd v))
          (.useq (phaseACmd v tb) (phaseBCmd v tb))) (.useq (relLCmd v) (relHCmd v)))
        (outerOf (v "dim") f g)) =
      forgetRest (v "dim") (relRecs v)
        (ventPhase v tb (productsLabel v f) (productsLabel v g) • outerOf (v "dim") f g) := by
  have hg := geo v h
  have hband := hg.2.2.2.1
  unfold bandWidth at hband
  have hA : release v + v "ell" + (v "ell" + 1) ≤ v "dim" := by unfold release; omega
  have hB : records v + 4 * v "ell" + 4 + (v "ell" + 1) ≤ v "dim" := by unfold records; omega
  have hpp := products_pair v h f g hpf hpg
  have hrel := releases_pair v h f g hpf hpg hzf hzg
  simp only [c_eval_useq] at hpp hrel ⊢
  rw [hpp]
  unfold phaseACmd phaseBCmd
  rw [vent_loop_pair F c v h tb ht _ _ hA]
  simp only [c_eval_smul]
  rw [vent_loop_pair F c v h tb ht _ _ hB]
  simp only [c_eval_smul, FormalRV.QParamSpec.BasisForget.forgetRest_smul, smul_smul]
  rw [hrel]
  rfl

#verify_clean vent_body_pair
#verify_clean vent_cell_pair
#verify_clean vent_loop_pair
#verify_clean products_pair
#verify_clean releases_pair
#verify_clean suffix_pair

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Meets Supported evalLin pair_of_two_family marginal_stage
  meets_invariant)
open LookupPP (ppAct ppAct_bands)
open GidneyEkera2021.SemanticProof (ppAct_off ppUpto)
open scoped BigOperators ComplexOrder

/-- Both uncopies of the reverse step (statements 22-23) on a pair, through the parsed cascade
rows. -/
theorem uncopies_pair (F : Nat) (c : Ctx) (v : String → Nat)
    (hgeo : ∀ high, HoareCascadeContract.Geometry (HoareLoop3CopyContract.values v high))
    (rows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
      (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
      (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
    (f g : Nat → Bool) :
    c_eval (.useq (copyCmd v false) (copyCmd v true)) (outerOf (v "dim") f g) =
      outerOf (v "dim") (HoareLoop3CoherentCopies.uncopied v f)
        (HoareLoop3CoherentCopies.uncopied v g) := by
  have hp := pair_of_two_family (evalLin (.useq (copyCmd v false) (copyCmd v true)))
    LinearMap.id f g id (HoareLoop3CoherentCopies.uncopied v) (fun _ ↦ 1) (fun β ↦ by
      let lab : Bool → Nat → Bool := fun z ↦ if z then g else f
      have h1 : c_eval (copyCmd v false) (superOf (v "dim") Finset.univ β lab) =
          superOf (v "dim") Finset.univ β
            (fun z ↦ HoareLoop3CoherentCopies.act v false (lab z)) :=
        HoareCascadeConsume.row_on_superposition F c (HoareLoop3CopyContract.values v false)
          (hgeo false) Finset.univ β lab _ (rows false)
      have h2 : c_eval (copyCmd v true) (superOf (v "dim") Finset.univ β
          (fun z ↦ HoareLoop3CoherentCopies.act v false (lab z))) =
          superOf (v "dim") Finset.univ β (fun z ↦ HoareLoop3CoherentCopies.act v true
            (HoareLoop3CoherentCopies.act v false (lab z))) :=
        HoareCascadeConsume.row_on_superposition F c (HoareLoop3CopyContract.values v true)
          (hgeo true) Finset.univ β _ _ (rows true)
      show c_eval (copyCmd v true) (c_eval (copyCmd v false)
        (superOf (v "dim") Finset.univ β lab)) = _
      rw [h1, h2]
      simp only [mul_one, LinearMap.id_apply]
      rfl)
  simpa using hp

#verify_clean uncopies_pair

/-- On a clean product band, both product postconditions fill the band from the address. -/
theorem productsLabel_band (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hz : ∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) :
    (∀ S < 2 ^ v "w3", productsLabel v f (v "ppBase" + S) =
      ppUpto (bitWord (fun t ↦ f (v "addrBase" + t)) (v "w3")) S (v "w3")) ∧
    (∀ S < 2 ^ v "w3", productsLabel v f (v "ppBase" + 2 ^ v "w3" + S) =
      ppUpto (bitWord (fun t ↦ f (v "addrBase" + v "w3" + t)) (v "w3")) S (v "w3")) := by
  have hg := geo v h
  have ha := h.addr_pp
  have hsL : v "addrBase" + v "w3" ≤ v "ppBase" := by omega
  have hsH : v "addrBase" + v "w3" + v "w3" ≤ v "ppBase" + 2 ^ v "w3" := by omega
  constructor
  · intro S hS
    unfold productsLabel
    rw [ppAct_off (v "w3") (v "addrBase" + v "w3") (v "ppBase" + 2 ^ v "w3") h.w_pos hsH _ _
      (by rintro ⟨t, ht, he⟩; omega)]
    exact (ppAct_bands _ _ _ (bitWord (fun t ↦ f (v "addrBase" + t)) (v "w3")) h.w_pos hsL f
      (fun j hj ↦ hz j (by omega))
      (fun t ht ↦ (testBit_bitWord (fun t ↦ f (v "addrBase" + t)) _ t ht).symm)).1 S hS
  · intro S hS
    unfold productsLabel
    have hi : ∀ j < 2 ^ v "w3", ppAct (v "w3") (v "addrBase") (v "ppBase") f
        (v "ppBase" + 2 ^ v "w3" + j) = false := by
      intro j hj
      rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
        (by rintro ⟨t, ht, he⟩; omega)]
      simpa only [Nat.add_assoc] using hz (2 ^ v "w3" + j) (by omega)
    have haddr : ∀ t < v "w3", ppAct (v "w3") (v "addrBase") (v "ppBase") f
        (v "addrBase" + v "w3" + t) =
          (bitWord (fun t ↦ f (v "addrBase" + v "w3" + t)) (v "w3")).testBit t := by
      intro t ht
      rw [ppAct_off (v "w3") (v "addrBase") (v "ppBase") h.w_pos hsL _ _
        (by rintro ⟨j, hj, he⟩; omega), testBit_bitWord _ _ _ ht]
    exact (ppAct_bands _ _ _ (bitWord (fun t ↦ f (v "addrBase" + v "w3" + t)) (v "w3"))
      h.w_pos hsH _ hi haddr).1 S hS

/-- A vent sign reads only the two product bands. -/
theorem ventSign_congr (v : String → Nat) (tb : Nat → Nat) (base b : Nat) (u u' : Nat → Bool)
    (hlo : ∀ i < 2 ^ v "w3", u (v "ppBase" + i) = u' (v "ppBase" + i))
    (hhi : ∀ i < 2 ^ v "w3", u (v "ppBase" + 2 ^ v "w3" + i) =
      u' (v "ppBase" + 2 ^ v "w3" + i)) :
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
    (hu : ∀ q, (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") ∨
      (release v + v "ell" ≤ q ∧ q < release v + v "ell" + (v "ell" + 1)) ∨
      (records v + 4 * v "ell" + 4 ≤ q ∧ q < records v + 4 * v "ell" + 4 + (v "ell" + 1)) →
      u q = u' q)
    (hw : ∀ q, (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") ∨
      (release v + v "ell" ≤ q ∧ q < release v + v "ell" + (v "ell" + 1)) ∨
      (records v + 4 * v "ell" + 4 ≤ q ∧ q < records v + 4 * v "ell" + 4 + (v "ell" + 1)) →
      w q = w' q) :
    ventPhase v tb u w = ventPhase v tb u' w' := by
  have sg (x x' : Nat → Bool) (hx : ∀ q, (v "ppBase" ≤ q ∧
      q < v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") ∨
      (release v + v "ell" ≤ q ∧ q < release v + v "ell" + (v "ell" + 1)) ∨
      (records v + 4 * v "ell" + 4 ≤ q ∧ q < records v + 4 * v "ell" + 4 + (v "ell" + 1)) →
      x q = x' q) (base b : Nat) : ventSign v tb base b x = ventSign v tb base b x' :=
    ventSign_congr v tb base b x x' (fun i hi ↦ hx _ (Or.inl ⟨by omega, by omega⟩))
      (fun i hi ↦ hx _ (Or.inl ⟨by omega, by omega⟩))
  unfold ventPhase
  congr 1
  · apply Finset.prod_congr rfl
    intro b hb
    have hb' := Finset.mem_range.mp hb
    simp only [cifKappa]
    rw [hu _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hw _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      sg u u' hu, sg w w' hw]
  · apply Finset.prod_congr rfl
    intro b hb
    have hb' := Finset.mem_range.mp hb
    simp only [cifKappa]
    rw [hu _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), hw _ (Or.inr (Or.inr ⟨by omega, by omega⟩)),
      sg u u' hu, sg w w' hw]

#verify_clean productsLabel_band
#verify_clean ventSign_congr
#verify_clean ventPhase_congr

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisCascade (cascActS cascActS_succ)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Meets Supported evalLin marginal_stage meets_invariant
  supported_of_satCells satCells_of_marginal)
open GidneyEkera2021.SemanticProof (ppUpto)
open scoped BigOperators ComplexOrder

/-- A cascade's output on wires of a predicate closed over its controls and targets depends
only on the input there. -/
theorem cascade_congr (cB cS tB tS : Nat) (P : Nat → Prop) (f f' : Nat → Bool)
    (hf : ∀ w, P w → f w = f' w) :
    ∀ m, (∀ i < m, P (cB + cS * i)) → (∀ i < m, P (tB + tS * i)) →
      ∀ w, P w → cascActS cB cS tB tS m f w = cascActS cB cS tB tS m f' w := by
  intro m
  induction m with
  | zero => intro _ _ w hw; exact hf w hw
  | succ k ih =>
    intro hc ht w hw
    have ih' := ih (fun i hi ↦ hc i (by omega)) (fun i hi ↦ ht i (by omega))
    rw [cascActS_succ, cascActS_succ]
    by_cases hwt : w = tB + tS * k
    · subst hwt
      have e1 := ih' _ (ht k (by omega))
      have e2 := ih' _ (hc k (by omega))
      simp [e1, e2]
    · rw [update_neq _ _ _ _ hwt, update_neq _ _ _ _ hwt]
      exact ih' w hw

/-- The uncopies' output on wires below the record band depends only on the input there. -/
theorem uncopied_congr (v : String → Nat) (h : Layout v) (f f' : Nat → Bool)
    (hf : ∀ w, w < v "cb" → f w = f' w) (w : Nat) (hw : w < v "cb") :
    HoareLoop3CoherentCopies.uncopied v f w = HoareLoop3CoherentCopies.uncopied v f' w := by
  have hd := h.dlog_res; have hr := h.res_help; have hh := h.help_addr
  have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have ctl (high : Bool) (i : Nat) (hi : i < v "w3") :
      HoareLoop3CopyContract.values v high "cBase" + 3 * i < v "cb" := by
    simp only [Nat.add_mul, Nat.one_mul] at hd hr
    cases high <;> simp [HoareLoop3CopyContract.values] <;> nlinarith
  have tgt (high : Bool) (i : Nat) (hi : i < v "w3") :
      HoareLoop3CopyContract.values v high "tBase" + 1 * i < v "cb" := by
    cases high <;> simp [HoareLoop3CopyContract.values] <;> omega
  unfold HoareLoop3CoherentCopies.uncopied HoareLoop3CoherentCopies.act
  apply cascade_congr _ _ _ _ (· < v "cb") _ _ _ (v "w3") (ctl true) (tgt true) w hw
  exact cascade_congr _ _ _ _ (· < v "cb") _ _ hf (v "w3") (ctl false) (tgt false)

#verify_clean cascade_congr
#verify_clean uncopied_congr

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf cifKappa)
open HoareUnloop3StepLowering
open HoareTailRow (fit_app mem_wordCells)
open ReadoutGraphSupport (Meets Supported evalLin marginal_stage meets_invariant
  supported_of_satCells satCells_of_marginal)
open GidneyEkera2021.SemanticProof (ppUpto)
open scoped BigOperators ComplexOrder

/-- The product band and the release records must be clean before statements 16-21. -/
def suffixCells (v : String → Nat) : List (Nat × Bool) :=
  ppZ v ++ recRelL v ++ recRelH v

/-- The products, vent loops and releases (statements 16-21) on a retained pair-sum marginal:
each pair keeps its labels and gains the recorded vent phases of its product labels. -/
theorem suffix_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (K : List Nat)
    (hK : ∀ q ∈ K, release v + 2 * v "ell" + 1 ≤ q ∧ q < records v + 4 * v "ell" + 4)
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
  have hg := geo v h
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hband := hg.2.2.2.1
  unfold bandWidth at hband
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hend : records v + 5 * v "ell" + 5 + relW v + relW v ≤ v "dim" := by
    unfold records relW lkRecords at *; omega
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
  have pp (u : Nat → Bool) (hu : Meets L u) : ∀ j < 2 ^ (2 * v "w3"),
      u (v "ppBase" + j) = false := fun j hj ↦
    hu _ (List.mem_append_left _ (List.mem_append_left _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)))
  have rel (u : Nat → Bool) (hu : Meets L u) : ∀ q, records v + 5 * v "ell" + 5 ≤ q →
      q < records v + 5 * v "ell" + 5 + relW v + relW v → u q = false := by
    intro q hlo hhi
    by_cases hq : q < records v + 5 * v "ell" + 5 + relW v
    · exact hu (q, false) (List.mem_append_left _ (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨q - (records v + 5 * v "ell" + 5), by omega,
          by rw [show records v + 5 * v "ell" + 5 + (q - (records v + 5 * v "ell" + 5)) = q by
            omega]⟩)))
    · exact hu (q, false) (List.mem_append_right _
        ((mem_zeroBandCells _ _ _).mpr ⟨q - (records v + 5 * v "ell" + 5 + relW v), by omega,
          by rw [show records v + 5 * v "ell" + 5 + relW v +
            (q - (records v + 5 * v "ell" + 5 + relW v)) = q by omega]⟩))
  have hlt (q : Nat) (hq : q < release v + 2 * v "ell" + 1) : q ∉ K := fun hm ↦ by
    have := (hK q hm).1; omega
  have hge (q : Nat) (hq : records v + 4 * v "ell" + 4 ≤ q) : q ∉ K := fun hm ↦ by
    have := (hK q hm).2; omega
  have prodEq (u u' : Nat → Bool) (hu : Meets L u) (hu' : Meets L u')
      (hoff : ∀ q, q < v "dim" → q ∉ K → u q = u' q) (q : Nat)
      (hq : (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w3" + 2 ^ v "w3") ∨
        (release v + v "ell" ≤ q ∧ q < release v + v "ell" + (v "ell" + 1)) ∨
        (records v + 4 * v "ell" + 4 ≤ q ∧ q < records v + 4 * v "ell" + 4 + (v "ell" + 1))) :
      productsLabel v u q = productsLabel v u' q := by
    have hb := productsLabel_band v h u (pp u hu)
    have hb' := productsLabel_band v h u' (pp u' hu')
    have hw2 : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
    have h2 : 2 ^ v "w3" + 2 ^ v "w3" ≤ 2 ^ (2 * v "w3") := hg.2.2.1
    rcases hq with ⟨hlo, hhi⟩ | hr | hr
    · by_cases hlow : q < v "ppBase" + 2 ^ v "w3"
      · obtain ⟨S, hS, rfl⟩ : ∃ S < 2 ^ v "w3", q = v "ppBase" + S :=
          ⟨q - v "ppBase", by omega, by omega⟩
        rw [hb.1 S hS, hb'.1 S hS, bitWord_congr _ _ _ (fun t ht ↦
          hoff _ (by omega) (hlt _ (by omega)))]
      · obtain ⟨S, hS, rfl⟩ : ∃ S < 2 ^ v "w3", q = v "ppBase" + 2 ^ v "w3" + S :=
          ⟨q - (v "ppBase" + 2 ^ v "w3"), by omega, by omega⟩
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
      exact suffix_pair F c v h tb ht f g (pp f hf) (pp g hg) (rel f hf) (rel g hg))
    sigma hsupp T w Fl Gl hmeet he
  simpa only [id] using stage

/-- The two uncopies (statements 22-23) on a retained pair-sum marginal. -/
theorem uncopy_stage (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (rows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
      (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
      (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
    (K : List Nat) (hK : ∀ q ∈ K, v "cb" ≤ q ∧ q < v "dim") (sigma : DensityMat (v "dim"))
    {ι : Type} (T : Finset ι) (w : ι → ℂ) (Fl Gl : ι → Nat → Bool)
    (he : forgetRest (v "dim") K sigma =
      forgetRest (v "dim") K (∑ x ∈ T, w x • outerOf (v "dim") (Fl x) (Gl x))) :
    forgetRest (v "dim") K (c_eval (.useq (copyCmd v false) (copyCmd v true)) sigma) =
      forgetRest (v "dim") K (∑ x ∈ T, w x •
        outerOf (v "dim") (HoareLoop3CoherentCopies.uncopied v (Fl x))
          (HoareLoop3CoherentCopies.uncopied v (Gl x))) := by
  have hg := geo v h
  have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hKdim : ∀ q ∈ K, q < v "dim" := fun q hq ↦ (hK q hq).2
  have stage := marginal_stage K [] hKdim (by simp) (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
    (evalLin (.useq (copyCmd v false) (copyCmd v true))) (fun _ _ ↦ (1 : ℂ))
    (HoareLoop3CoherentCopies.uncopied v)
    (fun f _ q hq ↦ HoareLoop3CoherentCopies.uncopied_off v f q
      (Or.inr (by have := (hK q hq).1; omega)))
    (fun f f' _ _ hoff q hq hr ↦ by
      by_cases hc : q < v "cb"
      · exact uncopied_congr v h f f' (fun w' hw' ↦ hoff w' (by omega)
          (fun hm ↦ by have := (hK w' hm).1; omega)) q hc
      · rw [HoareLoop3CoherentCopies.uncopied_off v f q (Or.inr (by omega)),
          HoareLoop3CoherentCopies.uncopied_off v f' q (Or.inr (by omega))]
        exact hoff q hq hr)
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl)
    (fun f g _ _ ↦ by
      rw [one_smul]
      exact congrArg _ (uncopies_pair F c v (cascade_geometry v h) rows f g))
    sigma (fun _ _ _ ↦ ⟨trivial, trivial⟩) T w Fl Gl (fun _ _ _ ↦ ⟨trivial, trivial⟩) he
  simpa only [List.nil_append, mul_one] using stage

#verify_clean suffix_stage
#verify_clean uncopy_stage

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- Statements 16-21: products, vent loops and releases. -/
noncomputable def suffixCmd (v : String → Nat) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (.useq (.useq (ppLCmd v) (ppHCmd v)) (.useq (phaseACmd v tb) (phaseBCmd v tb)))
    (.useq (relLCmd v) (relHCmd v))

/-- Statements 22-23: the two uncopies. -/
noncomputable def uncopyCmd (v : String → Nat) : BaseCom (v "dim") :=
  .useq (copyCmd v false) (copyCmd v true)

theorem postCells_suffix (v : String → Nat) (f : Nat → Bool) (hf : Meets (postCells v) f) :
    Meets (suffixCells v) f :=
  fun p hp' ↦ hf p (by simp only [suffixCells, postCells, List.mem_append] at hp' ⊢; tauto)

/-- A second-readout branch of the second lookup's output of an admitted label keeps the
product band and release records clean. -/
theorem readout2_label_meets (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (m : Nat)
    (f : Nat → Bool) (hf : Meets (postCells v) f) :
    Meets (suffixCells v) (HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v)
      (v "ell" + 1) m (HoareLookupConsume.familyLabel false (lookup2Values v)
        (arrAt aenv "Tanf") (HoareLookupConsume.canonical (lookup2Values v) f))) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hout := (lookup2_output_meets v h aenv f hf).2.2
  intro p hp'
  have hpos : (∀ k < v "ell" + 1, p.1 ≠ v "helpBase" + 3 * k) ∧
      ∀ k < v "ell" + 1, p.1 ≠ rec2 v + k := by
    simp only [suffixCells, ppZ, recRelL, recRelH, List.mem_append, mem_zeroBandCells] at hp'
    unfold rec2
    rcases hp' with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;> dsimp only <;>
      exact ⟨fun k hk ↦ by omega, fun k hk ↦ by omega⟩
  rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hpos.1 hpos.2]
  exact hout p hp'

#verify_clean postCells_suffix
#verify_clean readout2_label_meets

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
  (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
  (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
  (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
  (hin : ∀ x ∈ S, mxSubInput v table (lab x))
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
    (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
    (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
  (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb copyRows in
/-- Statements 3-23 of the strict reverse step: the whole statement-15 marginal passes the
products, vents and releases, each pair gaining the vent phases of its product labels, then the
uncopies. -/
theorem step_marginal :
    let W := s15Weight v aenv table S a lab
    let Lf := s15Label v aenv (fun x ↦ s14Label v x x.2.2.1)
    let Lg := s15Label v aenv (fun x ↦ s14Label v x x.2.2.2)
    forgetRest (v "dim") (relRecs v ++ condRecs v)
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") (relRecs v ++ condRecs v) (∑ y : S15I v,
        (W y * ventPhase v tb (productsLabel v (Lf y)) (productsLabel v (Lg y))) •
          outerOf (v "dim") (HoareLoop3CoherentCopies.uncopied v (Lf y))
            (HoareLoop3CoherentCopies.uncopied v (Lg y))) := by
  intro W Lf Lg
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  let s15 := c_eval (condCmd v aenv)
    (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))
  have h15 : forgetRest (v "dim") (condRecs v) s15 =
      forgetRest (v "dim") (condRecs v) (∑ y, W y • outerOf (v "dim") (Lf y) (Lg y)) :=
    cond_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean cAB
      hcAB hrAB callees lookupRow2 cmpRow mxRow2
  have hpos : s15.PosSemidef :=
    c_eval_psd_preserving _ _ (c_eval_psd_preserving _ _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _))
  have hK : ∀ q ∈ condRecs v,
      release v + 2 * v "ell" + 1 ≤ q ∧ q < records v + 4 * v "ell" + 4 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
    rcases List.mem_append.mp hq with hq | hq
    all_goals
      obtain ⟨k, hk, rfl⟩ := (HoareAddNoCarryCoherent.mem_recs _ _ _).mp hq
      omega
  have hmeet : ∀ y ∈ Finset.univ, W y ≠ 0 →
      Meets (suffixCells v) (Lf y) ∧ Meets (suffixCells v) (Lg y) := by
    intro y _ hW
    rcases y with ⟨m, x⟩ | x
    · have hwx : s14Weight v aenv table S a lab x ≠ 0 := fun hz ↦ hW (by
        simp only [W, s15Weight, Sum.elim_inl, hz, zero_mul])
      have hm := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
        x hwx
      exact ⟨readout2_label_meets v h aenv m.val _ hm.1,
        readout2_label_meets v h aenv m.val _ hm.2⟩
    · have hwx : s14Weight v aenv table S a lab x ≠ 0 := fun hz ↦ hW (by
        simp only [W, s15Weight, Sum.elim_inr, hz, zero_mul])
      have hm := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean
        x hwx
      exact ⟨postCells_suffix v _ hm.1, postCells_suffix v _ hm.2⟩
  have h21 := suffix_stage F c v h tb htb (condRecs v) hK s15 hpos Finset.univ W Lf Lg hmeet
    h15
  have hK' : ∀ q ∈ relRecs v ++ condRecs v, v "cb" ≤ q ∧ q < v "dim" := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [relRecs, HoareProductFamilyConsume.above, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hq
      exact ⟨by omega, hq.1.1⟩
    · have := hK q hq
      have hend := recMx2_fit v h (records v + 4 * v "ell" + 4, false)
        ((mem_zeroBandCells _ _ _).mpr ⟨0, by omega, rfl⟩)
      dsimp only at hend
      omega
  exact uncopy_stage F c v h copyRows (relRecs v ++ condRecs v) hK' _ Finset.univ
    (fun y ↦ W y * ventPhase v tb (productsLabel v (Lf y)) (productsLabel v (Lg y))) Lf Lg h21

end

#verify_clean step_marginal

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells



set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareUnloop3StepLowering
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppProd_eq)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (ppUpto_split)
open TableLoop (tblAcc_eq_anfFold_bit)
open SubmaskPP (subProd_eq_ppProd)
open FormalRV.Shor.ProgramAdapters.CircPairRail (cifKappa)
open scoped BigOperators

/-- Bit-sliced ANF storage of one reverse-step table at a cube offset: the vent table `tb`
holds, for each output bit, the ANF coefficients of the lookup table `tanf`. -/
def VentLaw (v : String → Nat) (tanf tb : Nat → Nat) (cube : Nat) : Prop :=
  ∀ b, b < v "ell" + 1 → ∀ lo, lo < 2 ^ v "w3" → ∀ hi, hi < 2 ^ v "w3" →
    (tb (cube * 4096 + b * 2 ^ v "w3" + lo)).testBit hi =
      (tanf (cube + lo + 2 ^ v "w3" * hi)).testBit b

/-- Under the table law, a vent's sign on a product label is the looked-up table bit's sign. -/
theorem ventSign_eq (v : String → Nat) (tanf tb : Nat → Nat) (cube b ad : Nat)
    (hb : b < v "ell" + 1) (hlaw : VentLaw v tanf tb cube) (f : Nat → Bool)
    (hl : ∀ lo, lo < 2 ^ v "w3" → f (v "ppBase" + lo) = ppUpto ad lo (v "w3"))
    (hh : ∀ hi, hi < 2 ^ v "w3" → f (v "ppBase" + 2 ^ v "w3" + hi) =
      ppUpto (ad / 2 ^ v "w3") hi (v "w3")) :
    ventSign v tb (cube * 4096) b f =
      if (AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) cube ad
        (2 ^ (2 * v "w3"))).testBit b then -1 else 1 := by
  have hsel : ∀ s, SubmaskPP.subProd ad s (2 * v "w3") =
      if ppUpto ad s (2 * v "w3") then 1 else 0 := by
    intro s
    rw [subProd_eq_ppProd, ppProd_eq]
  rw [← tblAcc_eq_anfFold_bit tanf (2 * v "w3") (v "ell" + 1) cube ad _ hsel b hb,
    ← HoareLoop1Coherent.prod_sign tanf cube b]
  unfold ventSign GidneyEkera2021.HoareUnlookPhaseupCoh.phaseExponent
  simp only [← Finset.prod_pow_eq_pow_sum]
  have he : (∏ lo ∈ Finset.range (2 ^ v "w3"), ∏ hi ∈ Finset.range (2 ^ v "w3"),
      (-1 : ℂ) ^ (if (tb (cube * 4096 + b * 2 ^ v "w3" + lo)).testBit hi &&
        f (v "ppBase" + lo) && f (v "ppBase" + 2 ^ v "w3" + hi) then 1 else 0)) =
      ∏ lo ∈ Finset.range (2 ^ v "w3"), ∏ hi ∈ Finset.range (2 ^ v "w3"),
        if (tanf (cube + (lo + 2 ^ v "w3" * hi))).testBit b then
          (if ppUpto ad (lo + 2 ^ v "w3" * hi) (2 * v "w3") then (-1 : ℂ) else 1) else 1 := by
    refine Finset.prod_congr rfl (fun lo hlo ↦ Finset.prod_congr rfl (fun hi hhi ↦ ?_))
    have hlo := Finset.mem_range.mp hlo
    have hhi := Finset.mem_range.mp hhi
    rw [hlaw b hb lo hlo hi hhi, hl lo hlo, hh hi hhi, two_mul,
      ppUpto_split ad lo hi (v "w3") (v "w3") hlo]
    simp only [Nat.add_assoc]
    cases (tanf (cube + (lo + 2 ^ v "w3" * hi))).testBit b <;>
      cases ppUpto ad lo (v "w3") <;> cases ppUpto (ad / 2 ^ v "w3") hi (v "w3") <;> simp
  rw [he, HoareLoop4StepChannel.prod_packed _ _ (Nat.two_pow_pos _)
    (fun s ↦ if (tanf (cube + s)).testBit b then
      (if ppUpto ad s (2 * v "w3") then (-1 : ℂ) else 1) else 1), ← pow_add, ← two_mul]

/-- A readout's selected-branch sign as a product over its record bits. -/
theorem sign_eq_prod (W m y : Nat) :
    ReadoutGraphFamily.sign W m y =
      ∏ k ∈ Finset.range W, if m.testBit k then (if y.testBit k then (-1 : ℂ) else 1) else 1 := by
  unfold ReadoutGraphFamily.sign
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  cases m.testBit k <;> cases y.testBit k <;> simp

/-- A readout sign squares to one. -/
theorem sign_mul_self (W m y : Nat) :
    ReadoutGraphFamily.sign W m y * ReadoutGraphFamily.sign W m y = 1 := by
  rw [sign_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases m.testBit k <;> cases y.testBit k <;> simp

/-- Under the table law, the vents on a readout's records apply the readout's sign of the
looked-up word, on a product label of the looked-up address. -/
theorem vent_eq_sign (v : String → Nat) (tanf tb : Nat → Nat) (cube m ad : Nat)
    (hlaw : VentLaw v tanf tb cube) (f : Nat → Bool)
    (hl : ∀ lo, lo < 2 ^ v "w3" → f (v "ppBase" + lo) = ppUpto ad lo (v "w3"))
    (hh : ∀ hi, hi < 2 ^ v "w3" → f (v "ppBase" + 2 ^ v "w3" + hi) =
      ppUpto (ad / 2 ^ v "w3") hi (v "w3")) :
    (∏ b ∈ Finset.range (v "ell" + 1),
        if m.testBit b then ventSign v tb (cube * 4096) b f else 1) =
      ReadoutGraphFamily.sign (v "ell" + 1) m
        (AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) cube ad (2 ^ (2 * v "w3"))) := by
  rw [sign_eq_prod]
  refine Finset.prod_congr rfl (fun b hb ↦ ?_)
  rw [ventSign_eq v tanf tb cube b ad (Finset.mem_range.mp hb) hlaw f hl hh]

/-- Hence the vents cancel that readout sign. -/
theorem vent_readout_cancel (v : String → Nat) (tanf tb : Nat → Nat) (cube m ad : Nat)
    (hlaw : VentLaw v tanf tb cube) (f : Nat → Bool)
    (hl : ∀ lo, lo < 2 ^ v "w3" → f (v "ppBase" + lo) = ppUpto ad lo (v "w3"))
    (hh : ∀ hi, hi < 2 ^ v "w3" → f (v "ppBase" + 2 ^ v "w3" + hi) =
      ppUpto (ad / 2 ^ v "w3") hi (v "w3")) :
    ReadoutGraphFamily.sign (v "ell" + 1) m
        (AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) cube ad (2 ^ (2 * v "w3"))) *
      (∏ b ∈ Finset.range (v "ell" + 1),
        if m.testBit b then ventSign v tb (cube * 4096) b f else 1) = 1 := by
  rw [vent_eq_sign v tanf tb cube m ad hlaw f hl hh, sign_mul_self]

/-- Classically controlled pair phases on records both labels agree on split into each side's
recorded product. -/
theorem cifKappa_records (rec n : Nat) (s : Nat → (Nat → Bool) → ℂ) (f g : Nat → Bool)
    (hfg : ∀ b < n, f (rec + b) = g (rec + b)) :
    ∏ b ∈ Finset.range n,
        cifKappa (rec + b) (fun f' g' ↦ s b f' * star (s b g')) f g =
      (∏ b ∈ Finset.range n, if f (rec + b) then s b f else 1) *
        star (∏ b ∈ Finset.range n, if g (rec + b) then s b g else 1) := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun b hb ↦ ?_)
  have e := hfg b (Finset.mem_range.mp hb)
  unfold cifKappa
  rw [if_pos e, ← e]
  cases f (rec + b) <;> simp

/-- A submask test reads only the address bits below its width. -/
theorem ppUpto_congr (a a' S : Nat) : ∀ m, (∀ k < m, a.testBit k = a'.testBit k) →
    ppUpto a S m = ppUpto a' S m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro hk
    simp only [ppUpto, ih (fun k hk' ↦ hk k (by omega)), hk n (by omega)]

/-- A readout's sign of the table word at a label's own address. -/
noncomputable def tableSign (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat)
    (w : Nat → Bool) : ℂ :=
  ReadoutGraphFamily.sign (v "ell" + 1) m
    (AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) cube
      (ewWord (v "addrBase") (2 * v "w3") w) (2 ^ (2 * v "w3")))

/-- On the step's product labels, the two vent loops apply the first and second readouts'
signs of the two table words at each side's own address, under the two table laws. -/
theorem ventPhase_signs (v : String → Nat) (h : Layout v) (tanf tb : Nat → Nat)
    (hA : VentLaw v tanf tb (v "tOff")) (hB : VentLaw v tanf tb (v "tOff" + 2 ^ (2 * v "w3")))
    (u u' : Nat → Bool)
    (hpu : ∀ j < 2 ^ (2 * v "w3"), u (v "ppBase" + j) = false)
    (hpu' : ∀ j < 2 ^ (2 * v "w3"), u' (v "ppBase" + j) = false)
    (h1 : ∀ b < v "ell" + 1, u (release v + v "ell" + b) = u' (release v + v "ell" + b))
    (h2 : ∀ b < v "ell" + 1, u (rec2 v + b) = u' (rec2 v + b)) :
    ventPhase v tb (productsLabel v u) (productsLabel v u') =
      tableSign v tanf (v "tOff") (ewWord (release v + v "ell") (v "ell" + 1) u) u *
        tableSign v tanf (v "tOff" + 2 ^ (2 * v "w3")) (ewWord (rec2 v) (v "ell" + 1) u) u *
        star (tableSign v tanf (v "tOff") (ewWord (release v + v "ell") (v "ell" + 1) u') u' *
          tableSign v tanf (v "tOff" + 2 ^ (2 * v "w3")) (ewWord (rec2 v) (v "ell" + 1) u')
            u') := by
  have hg := geo v h
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hr1 (w : Nat → Bool) (b : Nat) (hb : b < v "ell" + 1) :
      productsLabel v w (release v + v "ell" + b) = w (release v + v "ell" + b) :=
    productsLabel_record v h w _ (by omega)
  have hr2 (w : Nat → Bool) (b : Nat) (hb : b < v "ell" + 1) :
      productsLabel v w (rec2 v + b) = w (rec2 v + b) :=
    productsLabel_record v h w _ (by unfold rec2; omega)
  have side (cube : Nat) (hlaw : VentLaw v tanf tb cube) (rec : Nat) (w : Nat → Bool)
      (hpw : ∀ j < 2 ^ (2 * v "w3"), w (v "ppBase" + j) = false)
      (hrw : ∀ b < v "ell" + 1, productsLabel v w (rec + b) = w (rec + b)) :
      (∏ b ∈ Finset.range (v "ell" + 1),
        if productsLabel v w (rec + b) then ventSign v tb (cube * 4096) b (productsLabel v w)
        else 1) = tableSign v tanf cube (ewWord rec (v "ell" + 1) w) w := by
    have hb := productsLabel_band v h w hpw
    unfold tableSign
    rw [← vent_eq_sign v tanf tb cube (ewWord rec (v "ell" + 1) w)
      (ewWord (v "addrBase") (2 * v "w3") w) hlaw (productsLabel v w)
      (fun lo hlo ↦ by
        rw [hb.1 lo hlo]
        exact ppUpto_congr _ _ _ _ (fun k hk ↦ by
          rw [testBit_bitWord _ _ _ hk, testBit_bitWord _ _ _ (by omega)]))
      (fun hi hhi ↦ by
        rw [hb.2 hi hhi]
        exact ppUpto_congr _ _ _ _ (fun k hk ↦ by
          rw [testBit_bitWord _ _ _ hk, Nat.testBit_div_two_pow,
            testBit_bitWord _ _ _ (by omega)]
          congr 1
          omega))]
    refine Finset.prod_congr rfl (fun b hb' ↦ ?_)
    rw [hrw b (Finset.mem_range.mp hb'), testBit_bitWord _ _ _ (Finset.mem_range.mp hb')]
  unfold ventPhase
  rw [cifKappa_records (release v + v "ell") (v "ell" + 1)
      (fun b w ↦ ventSign v tb (v "tOff" * 4096) b w) _ _
      (fun b hb ↦ by rw [hr1 u b hb, hr1 u' b hb]; exact h1 b hb),
    show records v + 4 * v "ell" + 4 = rec2 v from rfl,
    cifKappa_records (rec2 v) (v "ell" + 1)
      (fun b w ↦ ventSign v tb ((v "tOff" + 2 ^ (2 * v "w3")) * 4096) b w) _ _
      (fun b hb ↦ by rw [hr2 u b hb, hr2 u' b hb]; exact h2 b hb)]
  rw [side _ hA _ u hpu (hr1 u), side _ hA _ u' hpu' (hr1 u'), side _ hB _ u hpu (hr2 u),
    side _ hB _ u' hpu' (hr2 u'), star_mul]
  ring

#verify_clean ventSign_eq
#verify_clean sign_eq_prod
#verify_clean sign_mul_self
#verify_clean vent_eq_sign
#verify_clean vent_readout_cancel
#verify_clean ppUpto_congr
#verify_clean ventPhase_signs
#verify_clean cifKappa_records

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepLowering
open HoareModAddBackFamily (label)
open ReadoutGraphSupport (Meets)
open scoped BigOperators

/-- A readout sign reads only the word's bits below its width. -/
theorem sign_congr (W m y y' : Nat) (h : ∀ k < W, y.testBit k = y'.testBit k) :
    ReadoutGraphFamily.sign W m y = ReadoutGraphFamily.sign W m y' := by
  rw [sign_eq_prod, sign_eq_prod]
  exact Finset.prod_congr rfl (fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)])

/-- The sign of an exclusive-or word is the product of the two signs. -/
theorem sign_xor (W m a b : Nat) :
    ReadoutGraphFamily.sign W m (xorNN W a b) =
      ReadoutGraphFamily.sign W m a * ReadoutGraphFamily.sign W m b := by
  rw [sign_eq_prod, sign_eq_prod, sign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun k hk ↦ ?_)
  rw [testBit_xorNN a b W k (Finset.mem_range.mp hk)]
  cases m.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> simp

/-- The zero reading has the trivial sign. -/
theorem sign_zero (W y : Nat) : ReadoutGraphFamily.sign W 0 y = 1 := by
  rw [sign_eq_prod]
  exact Finset.prod_eq_one (fun k _ ↦ by simp)

/-- The add-back and readout output carries the first reading on its record band. -/
theorem addback_readout_record (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (r b m k : Nat) (hk : k < v "ell" + 1) :
    label (v "helpBase") (v "ell") (release v + 2 * v "ell" + 1) (v "ell")
      (bitWord (HoareXReadoutInstrument.branch (v "helpBase") 3 (release v + v "ell")
        (v "ell" + 1) r f) (v "dim")) b m (release v + v "ell" + k) = r.testBit k := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  have hq : release v + v "ell" + k < v "dim" :=
    recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
  simp only [label, HoareConstAddCoherent.labIn, ModAddBackRow.flagW]
  simp (disch := omega) only [if_neg]
  rw [testBit_bitWord _ _ _ hq]
  exact HoareXReadoutInstrument.branch_record _ _ _ _ _ f k hk

/-- Each statement-14 side keeps its first reading on the first readout's records. -/
theorem s14Label_mx1 (v : String → Nat) (h : Layout v) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    ewWord (release v + v "ell") (v "ell" + 1) (s14Label v x i) = x.1.val := by
  apply (bitWord_eq_iff _ _ _ x.1.isLt).mpr
  intro k hk
  show s14Label v x i (release v + v "ell" + k) = x.1.val.testBit k
  unfold s14Label s14g
  rw [update_neq _ _ _ _ (by unfold fixup; omega)]
  exact addback_readout_record v h _ _ _ _ k hk

/-- Each statement-14 side keeps its basis index's address. -/
theorem s14Label_addr (v : String → Nat) (h : Layout v) (x : S14I v) (i : Fin (2 ^ v "dim")) :
    ewWord (v "addrBase") (2 * v "w3") (s14Label v x i) =
      ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") i) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v := by unfold release; omega
  apply bitWord_congr
  intro t ht
  show s14Label v x i (v "addrBase" + t) = labelOf (v "dim") i (v "addrBase" + t)
  unfold s14Label s14g
  rw [update_neq _ _ _ _ (by unfold fixup; omega)]
  exact addback_readout_off v _ _ _ _ _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))

/-- A statement-15 side keeps its statement-14 side's first reading and address, and reads the
second readout's outcome (selected) or zero (unselected) on its records. -/
theorem s15Label_words (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (pick : S14I v → Nat → Bool) (y : S15I v)
    (hp : Meets (postCells v) (pick (y.elim Prod.snd id))) :
    ewWord (release v + v "ell") (v "ell" + 1) (s15Label v aenv pick y) =
        ewWord (release v + v "ell") (v "ell" + 1) (pick (y.elim Prod.snd id)) ∧
      ewWord (v "addrBase") (2 * v "w3") (s15Label v aenv pick y) =
        ewWord (v "addrBase") (2 * v "w3") (pick (y.elim Prod.snd id)) ∧
      ewWord (rec2 v) (v "ell" + 1) (s15Label v aenv pick y) =
        y.elim (fun z ↦ z.1.val) (fun _ ↦ 0) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hpt := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hlk : release v = v "cb" + lkRecords v := by unfold release lkRecords; omega
  have hrecs : records v = release v + lkRecords v := by unfold records release lkRecords; omega
  have hfit : rec2 v + (v "ell" + 1) ≤ v "dim" := by
    have := recMx2_fit v h (rec2 v + v "ell", false)
      ((mem_zeroBandCells _ _ _).mpr ⟨v "ell", by omega, by unfold rec2; rfl⟩)
    dsimp only at this; omega
  rcases y with ⟨m2, x⟩ | x
  · have keep (q : Nat) (hq : q < v "dim") (hlo : v "ppBase" + 2 ^ (2 * v "w3") ≤ q ∨
        q < v "ppBase") (hpos : ∀ j < v "ell" + 1, q ≠ v "helpBase" + 3 * j)
        (hr : ∀ j < v "ell" + 1, q ≠ rec2 v + j) :
        s15Label v aenv pick (Sum.inl (m2, x)) q = pick x q := by
      show HoareXReadoutInstrument.branch (v "helpBase") 3 (rec2 v) (v "ell" + 1) m2.val
        (out2 v aenv (pick x)) q = pick x q
      rw [HoareXReadoutInstrument.branch_off _ _ _ _ _ _ _ hpos hr]
      exact out2_off v h aenv (pick x) hp q hq hlo hpos
    refine ⟨bitWord_congr _ _ _ (fun k hk ↦ keep _ (by
        have := recMx1_fit v h _ ((mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩)
        simpa using this) (Or.inl (by omega)) (fun j _ ↦ by omega)
        (fun j _ ↦ by unfold rec2; omega)),
      bitWord_congr _ _ _ (fun k hk ↦ keep _ (by omega) (Or.inr (by omega))
        (fun j _ ↦ by omega) (fun j _ ↦ by unfold rec2; omega)), ?_⟩
    show ewWord (rec2 v) (v "ell" + 1) (HoareXReadoutInstrument.branch (v "helpBase") 3
      (rec2 v) (v "ell" + 1) m2.val (out2 v aenv (pick x))) = m2.val
    apply (bitWord_eq_iff _ _ _ m2.isLt).mpr
    intro k hk
    exact HoareXReadoutInstrument.branch_record _ _ _ _ _ _ k hk
  · refine ⟨rfl, rfl, ?_⟩
    show ewWord (rec2 v) (v "ell" + 1) (pick x) = 0
    apply (bitWord_eq_iff _ _ _ (Nat.two_pow_pos _)).mpr
    intro k hk
    rw [Nat.zero_testBit]
    have hm : (rec2 v + k, false) ∈ recMx2 v := (mem_zeroBandCells _ _ _).mpr ⟨k, hk, rfl⟩
    exact hp (rec2 v + k, false) (by simp only [postCells, List.mem_append]; tauto)

#verify_clean sign_congr
#verify_clean sign_xor
#verify_clean sign_zero
#verify_clean addback_readout_record
#verify_clean s14Label_mx1
#verify_clean s14Label_addr
#verify_clean s15Label_words

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareUnloop3StepLowering
open ReadoutGraphSupport (Meets)
open scoped BigOperators

/-- A table sign reads its label only through the address. -/
theorem tableSign_congr (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat) (w w' : Nat → Bool)
    (hw : ewWord (v "addrBase") (2 * v "w3") w = ewWord (v "addrBase") (2 * v "w3") w') :
    tableSign v tanf cube m w = tableSign v tanf cube m w' := by
  unfold tableSign
  rw [hw]

/-- Equal record words agree bitwise. -/
theorem bits_of_words (base n : Nat) (u u' : Nat → Bool)
    (hw : ewWord base n u = ewWord base n u') : ∀ b < n, u (base + b) = u' (base + b) := by
  intro b hb
  have := congrArg (fun z ↦ Nat.testBit z b) hw
  simpa only [testBit_bitWord _ _ _ hb] using this

/-- A statement-15 side of an admitted statement-14 side meets the suffix cells. -/
theorem s15Label_suffix (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (pick : S14I v → Nat → Bool) (y : S15I v)
    (hp : Meets (postCells v) (pick (y.elim Prod.snd id))) :
    Meets (suffixCells v) (s15Label v aenv pick y) := by
  rcases y with ⟨m2, x⟩ | x
  · exact readout2_label_meets v h aenv m2.val (pick x) hp
  · exact postCells_suffix v (pick x) hp

/-- On an admitted statement-15 pair, the two vent loops apply the table signs of the first
reading and of the second outcome (zero when unselected) at the pair's two basis addresses,
under the two table laws. -/
theorem s15_vents (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (tb : Nat → Nat)
    (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
    (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3")))
    (y : S15I v)
    (hf : Meets (postCells v) (s14Label v (y.elim Prod.snd id) (y.elim Prod.snd id).2.2.1))
    (hg : Meets (postCells v) (s14Label v (y.elim Prod.snd id) (y.elim Prod.snd id).2.2.2)) :
    let x := y.elim Prod.snd id
    let m2 := y.elim (fun z ↦ z.1.val) (fun _ ↦ 0)
    let T := fun (cube m : Nat) (i : Fin (2 ^ v "dim")) ↦
      tableSign v (arrAt aenv "Tanf") cube m (labelOf (v "dim") i)
    ventPhase v tb (productsLabel v (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y))
        (productsLabel v (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y)) =
      T (v "tOff") x.1.val x.2.2.1 * T (v "tOff" + 2 ^ (2 * v "w3")) m2 x.2.2.1 *
        star (T (v "tOff") x.1.val x.2.2.2 * T (v "tOff" + 2 ^ (2 * v "w3")) m2 x.2.2.2) := by
  intro x m2 T
  have wf := s15Label_words v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y hf
  have wg := s15Label_words v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y hg
  have sf := s15Label_suffix v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y hf
  have sg := s15Label_suffix v h aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y hg
  have pp (u : Nat → Bool) (hu : Meets (suffixCells v) u) :
      ∀ j < 2 ^ (2 * v "w3"), u (v "ppBase" + j) = false := fun j hj ↦
    hu _ (List.mem_append_left _ (List.mem_append_left _
      ((mem_zeroBandCells _ _ _).mpr ⟨j, hj, rfl⟩)))
  have r1f : ewWord (release v + v "ell") (v "ell" + 1)
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y) = x.1.val :=
    wf.1.trans (s14Label_mx1 v h x x.2.2.1)
  have r1g : ewWord (release v + v "ell") (v "ell" + 1)
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y) = x.1.val :=
    wg.1.trans (s14Label_mx1 v h x x.2.2.2)
  have af : ewWord (v "addrBase") (2 * v "w3")
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.1) y) =
      ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") x.2.2.1) :=
    wf.2.1.trans (s14Label_addr v h x x.2.2.1)
  have ag : ewWord (v "addrBase") (2 * v "w3")
      (s15Label v aenv (fun x : S14I v ↦ s14Label v x x.2.2.2) y) =
      ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") x.2.2.2) :=
    wg.2.1.trans (s14Label_addr v h x x.2.2.2)
  have hv := ventPhase_signs v h (arrAt aenv "Tanf") tb hA hB _ _ (pp _ sf) (pp _ sg)
    (bits_of_words _ _ _ _ (r1f.trans r1g.symm))
    (bits_of_words _ _ _ _ (wf.2.2.trans wg.2.2.symm))
  rw [hv, r1f, r1g, wf.2.2, wg.2.2,
    tableSign_congr v _ (v "tOff") _ _ _ af, tableSign_congr v _ (v "tOff") _ _ _ ag,
    tableSign_congr v _ (v "tOff" + 2 ^ (2 * v "w3")) _ _ _ af,
    tableSign_congr v _ (v "tOff" + 2 ^ (2 * v "w3")) _ _ _ ag] <;> rfl

#verify_clean tableSign_congr
#verify_clean bits_of_words
#verify_clean s15Label_suffix
#verify_clean s15_vents

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open HoareModAddBackChain (wrap)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- A readout sign of a stored exclusive-or word splits into the two signs. -/
theorem sign_word_xor (W r a b : Nat) :
    ReadoutGraphFamily.sign W r (ReadoutGraphValues.word W ((xorNN W a b : Nat) : ℂ)) =
      ReadoutGraphFamily.sign W r a * ReadoutGraphFamily.sign W r b := by
  rw [sign_congr W r _ (xorNN W a b) (fun k hk ↦ ReadoutGraphValues.word_nat _ _ _ hk),
    sign_xor]

/-- The second readout's pair sign is the second table's sign at the label's address. -/
theorem mx2_sign (v : String → Nat) (h : Layout v) (aenv : ArrEnv)
    (m2 : Fin (2 ^ (v "ell" + 1))) (u : Nat → Bool) :
    ReadoutGraphCaller.pairSign (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v)))
      (fun z ↦ table2 v aenv (mxAddress v z)) m2 u =
      tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (2 * v "w3")) m2.val u := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hr2 : v "cb" ≤ rec2 v := by unfold rec2 records; omega
  show ReadoutGraphFamily.sign (v "ell" + 1) m2.val (ReadoutGraphValues.word (v "ell" + 1)
      ((table2 v aenv (mxAddress v (ReadoutGraphCaller.canonical
        (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v))) u)) : Nat) : ℂ)) = _
  rw [mx_retained_address v h (rec2 v) hr2 u]
  unfold tableSign table2
  exact sign_congr _ _ _ _ (fun k hk ↦ ReadoutGraphValues.word_nat _ _ _ hk)

/-- The first readout's sign of the initial rail-0 word at a basis index's address. -/
noncomputable def initSign (v : String → Nat) (table : Nat → Nat) (r : Nat)
    (i : Fin (2 ^ v "dim")) : ℂ :=
  ReadoutGraphFamily.sign (v "ell" + 1) r
    (table (ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") i)))

/-- The statement-14 weight after the first vent: its lookup-table readout sign removed. -/
noncomputable def s14Vented (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) : ℂ :=
  let b := fun i ↦ bitWord (fun k ↦ labelOf (v "dim") i (v "helpBase" + (3 * k + 1)))
    (v "ell" + 1)
  let rho := c_eval (.useq (lookupCmd v aenv (v "tOff") (v "cb")) (subCmd v))
    (superOf (v "dim") S a lab)
  let kappa := fun (r : Fin (2 ^ (v "ell" + 1))) (m : Fin (2 ^ 1)) i ↦
    initSign v table r.val i * (-1 : ℂ) ^ (m.val * wrap (v "ell") (b i))
  if s14g v x.1 x.2.1 x.2.2.1 (v "cb" + v "rOff") =
      s14g v x.1 x.2.1 x.2.2.2 (v "cb" + v "rOff") then
    rho x.2.2.1 x.2.2.2 * (1 / 2 : ℂ) ^ (v "ell" + 1) * (1 / 2 : ℂ) *
      (star (kappa x.1 x.2.1 x.2.2.2) * kappa x.1 x.2.1 x.2.2.1)
  else 0

/-- The statement-15 weight after both vents: no table-dependent readout sign remains. -/
noncomputable def s15Vented (v : String → Nat) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) : S15I v → ℂ :=
  let w := s14Vented v aenv table S a lab
  let Fl := fun x : S14I v ↦ s14Label v x x.2.2.1
  let Gl := fun x : S14I v ↦ s14Label v x x.2.2.2
  let sel := fun f : Nat → Bool ↦ if f (fixup v + 1) = true then (1 : ℂ) else 0
  let uns := fun f : Nat → Bool ↦ if f (fixup v + 1) = false then (1 : ℂ) else 0
  let sp := HoareCompareConsume.strictPhase (v "helpBase") (v "ell" + 1)
  Sum.elim
    (fun y ↦ w y.2 * (sel (Fl y.2) * star (sel (Gl y.2))) * 1 *
      (sp (out2 v aenv (Fl y.2)) * star (sp (out2 v aenv (Gl y.2)))) *
      (1 / 2 : ℂ) ^ (v "ell" + 1))
    (fun x ↦ w x * (uns (Fl x) * star (uns (Gl x))))

/-- The first-table signs a statement-14 weight carries. -/
theorem s14Weight_split (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (x : S14I v) :
    let T := fun i : Fin (2 ^ v "dim") ↦
      tableSign v (arrAt aenv "Tanf") (v "tOff") x.1.val (labelOf (v "dim") i)
    s14Weight v aenv table S a lab x =
      s14Vented v aenv table S a lab x * (T x.2.2.1 * star (T x.2.2.2)) := by
  intro T
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hrel : v "cb" ≤ release v + v "ell" := by unfold release; omega
  simp only [s14Weight, s14Coeff, s14Vented, T]
  rw [sign_word_xor, sign_word_xor,
    mx_retained_address v h (release v + v "ell") hrel (labelOf (v "dim") x.2.2.1),
    mx_retained_address v h (release v + v "ell") hrel (labelOf (v "dim") x.2.2.2)]
  split_ifs
  · simp only [initSign, tableSign, star_mul']
    ring
  · simp

#verify_clean sign_word_xor
#verify_clean mx2_sign
#verify_clean s14Weight_split

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells


set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3StepCells

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs gCmpReq)
open HoareUnloop3StepLowering
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-- The statement-15 weight carries the first-table signs of its statement-14 pair and, on the
selected reading, the second readout's pair signs. -/
theorem s15Weight_split (v : String → Nat) (h : Layout v) (aenv : ArrEnv) (table : Nat → Nat)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (y : S15I v) :
    let x := y.elim Prod.snd id
    let T := fun i : Fin (2 ^ v "dim") ↦
      tableSign v (arrAt aenv "Tanf") (v "tOff") x.1.val (labelOf (v "dim") i)
    let sg := fun u : Nat → Bool ↦ y.elim (fun z ↦ ReadoutGraphCaller.pairSign
      (ReadoutGraphSemantic.absoluteValues (mxVal v (rec2 v)))
      (fun q ↦ table2 v aenv (mxAddress v q)) z.1 u) (fun _ ↦ 1)
    s15Weight v aenv table S a lab y = s15Vented v aenv table S a lab y *
      (T x.2.2.1 * star (T x.2.2.2) * (sg (out2 v aenv (s14Label v x x.2.2.1)) *
        star (sg (out2 v aenv (s14Label v x x.2.2.2))))) := by
  rcases y with ⟨m2, z⟩ | z
  · intro x T sg
    have hs := s14Weight_split v h aenv table S a lab z
    dsimp only at hs
    simp only [s15Weight, s15Vented, Sum.elim_inl, sg, x, T]
    rw [hs]
    ring
  · intro x T sg
    have hs := s14Weight_split v h aenv table S a lab z
    dsimp only at hs
    simp only [s15Weight, s15Vented, Sum.elim_inr, sg, x, T, star_one, mul_one, id_eq]
    rw [hs]
    ring

/-- A table sign squares to one. -/
theorem tableSign_mul_self (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat)
    (w : Nat → Bool) : tableSign v tanf cube m w * tableSign v tanf cube m w = 1 :=
  sign_mul_self _ _ _

theorem tableSign_star (v : String → Nat) (tanf : Nat → Nat) (cube m : Nat)
    (w : Nat → Bool) : star (tableSign v tanf cube m w) = tableSign v tanf cube m w := by
  unfold tableSign
  rw [sign_eq_prod, star_prod]
  refine Finset.prod_congr rfl (fun k _ ↦ ?_)
  split_ifs <;> simp

section
variable (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : HoareModAddSubCoherent.Values c (v "dim") (v "helpBase") (v "ell") (release v))
  (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ))
  {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (table : Nat → Nat)
  (hpp : ∀ x ∈ S, ∀ k < 2 ^ (2 * v "w3"), lab x (v "ppBase" + k) = false)
  (hrec : ∀ x ∈ S, ∀ k < lkRecords v, lab x (v "cb" + k) = false)
  (hin : ∀ x ∈ S, mxSubInput v table (lab x))
  (lookupRow : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookupValues v (v "tOff") (v "cb")))
    (HoareLookupWriters.argumentCtx c (lookupValues v (v "tOff") (v "cb")))
    (v "dim") (lookupCmd v aenv (v "tOff") (v "cb")))
  (subRow : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
    SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
      BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subCmd v)))
  (clean : ∀ x ∈ S, ∀ p ∈ (carryZ v ++ flagC v ++ recAB v ++ recFix v ++ laterCells v) ++
    recSub v, lab x p.1 = p.2)
  (cAB : Ctx) (hcAB : ∀ n, cAB.lookupVar n = (addbackValues v n : ℂ))
  (hrAB : cAB.recBase = 3 * (v "ell" + 2))
  (callees : ∀ (r : Fin (2 ^ 1)) (amp : Nat → ℂ),
    HoareModAddBackConditional.CalleeRows F (HoareModAddBackDelta.reading cAB amp r.val)
      (HoareModAddBackDelta.values (addbackValues v) r.val))
  (lookupRow2 : Block LookupPP.gLookupPPReq gDefs
    (HoareLookupWriters.fuel F (lookup2Values v))
    (HoareLookupWriters.argumentCtx c (lookup2Values v)) (v "dim")
    (lookupCmd v aenv (v "tOff" + 2 ^ (2 * v "w3")) (release v + 3 * v "ell" + 3)))
  (cmpRow : underBinders gDefs (F + 1) gCmpReq.binders.tail (cmpCtx c v) (fun cc ↦
    SProp'.holds gDefs (F + 1) cc gCmpReq.requires →
      BlockAt gCmpReq gDefs (F + 1) cc (v "dim") (cmpCmd v)))
  (mxRow2 : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
    (ReadoutGraphSemantic.absoluteContext c (mxVal v (rec2 v))) (v "dim") (mx2Cmd v))
  (tb : Nat → Nat) (htb : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (copyRows : ∀ high, Block SemanticProof.gCxCascReq SemanticProof.gDefs (F + (v "w3" + 1))
    (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high)) (v "dim")
    (HoareCascadeContract.command (HoareLoop3CopyContract.values v high)))
  (hA : VentLaw v (arrAt aenv "Tanf") tb (v "tOff"))
  (hB : VentLaw v (arrAt aenv "Tanf") tb (v "tOff" + 2 ^ (2 * v "w3")))

include h hv ht hpp hrec hin lookupRow subRow clean hcAB hrAB callees lookupRow2 cmpRow
  mxRow2 htb copyRows hA hB in
/-- Statements 3-23 of the strict reverse step with both vents applied: under the two table
laws, every lookup-table readout sign cancels, leaving the vented weights. -/
theorem step_vented :
    forgetRest (v "dim") (relRecs v ++ condRecs v)
        (c_eval (uncopyCmd v) (c_eval (suffixCmd v tb) (c_eval (condCmd v aenv)
          (c_eval (step14Cmd v aenv) (superOf (v "dim") S a lab))))) =
      forgetRest (v "dim") (relRecs v ++ condRecs v) (∑ y : S15I v,
        s15Vented v aenv table S a lab y •
          outerOf (v "dim")
            (HoareLoop3CoherentCopies.uncopied v
              (s15Label v aenv (fun x ↦ s14Label v x x.2.2.1) y))
            (HoareLoop3CoherentCopies.uncopied v
              (s15Label v aenv (fun x ↦ s14Label v x x.2.2.2) y))) := by
  have hh := h.help_addr; have ha := h.addr_pp; have hp := h.pp_top; have hct := h.top_cb
  have hd := h.pp_dim
  have hpow := Nat.lt_two_pow_self (n := 2 * v "w3")
  have hm := step_marginal F c v h hv aenv ht S a lab table hpp hrec hin lookupRow subRow clean
    cAB hcAB hrAB callees lookupRow2 cmpRow mxRow2 tb htb copyRows
  dsimp only at hm
  rw [hm]
  congr 1
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  congr 1
  have hsplit := s15Weight_split v h aenv table S a lab y
  dsimp only at hsplit
  rw [hsplit]
  have hunit (cube m : Nat) (i : Fin (2 ^ v "dim")) :
      tableSign v (arrAt aenv "Tanf") cube m (labelOf (v "dim") i) *
        tableSign v (arrAt aenv "Tanf") cube m (labelOf (v "dim") i) = 1 :=
    tableSign_mul_self _ _ _ _ _
  have hstar (cube m : Nat) (w : Nat → Bool) :
      star (tableSign v (arrAt aenv "Tanf") cube m w) = tableSign v (arrAt aenv "Tanf") cube m w :=
    tableSign_star _ _ _ _ _
  have hz14 (z : S14I v) (hw : s14Weight v aenv table S a lab z = 0) :
      s14Vented v aenv table S a lab z = 0 := by
    have hs := s14Weight_split v h aenv table S a lab z
    dsimp only at hs
    rw [hw, hstar] at hs
    have h1 := hunit (v "tOff") z.1.val z.2.2.1
    have h2 := hunit (v "tOff") z.1.val z.2.2.2
    rcases mul_eq_zero.mp hs.symm with h0 | h0
    · exact h0
    · exfalso
      rcases mul_eq_zero.mp h0 with h4 | h4
      · rw [h4] at h1
        simp at h1
      · rw [h4] at h2
        simp at h2
  have hadr (z : S14I v) (i : Fin (2 ^ v "dim")) (hmi : Meets (postCells v) (s14Label v z i)) :
      ewWord (v "addrBase") (2 * v "w3") (out2 v aenv (s14Label v z i)) =
        ewWord (v "addrBase") (2 * v "w3") (labelOf (v "dim") i) := by
    refine (bitWord_congr _ _ _ (fun t ht ↦ ?_)).trans (s14Label_addr v h z i)
    exact out2_off v h aenv _ hmi _ (by omega) (Or.inr (by omega)) (fun j _ ↦ by omega)
  rcases y with ⟨m2, z⟩ | z
  · by_cases hw : s14Weight v aenv table S a lab z = 0
    · have hv0 : s15Vented v aenv table S a lab (Sum.inl (m2, z)) = 0 := by
        simp only [s15Vented, Sum.elim_inl, hz14 z hw, zero_mul]
      rw [hv0]
      ring
    have hmf := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean z hw
    have hvent := s15_vents v h aenv tb hA hB (Sum.inl (m2, z)) hmf.1 hmf.2
    simp only [Sum.elim_inl, id_eq] at hvent
    rw [hvent]
    simp only [Sum.elim_inl, id_eq, mx2_sign v h aenv]
    rw [tableSign_congr v _ _ _ _ _ (hadr z _ hmf.1),
      tableSign_congr v _ _ _ _ _ (hadr z _ hmf.2)]
    simp only [star_mul', hstar]
    set t1 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.1)
    set t2 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.2)
    set t3 := tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (2 * v "w3")) m2.val
      (labelOf (v "dim") z.2.2.1)
    set t4 := tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (2 * v "w3")) m2.val
      (labelOf (v "dim") z.2.2.2)
    set V := s15Vented v aenv table S a lab (Sum.inl (m2, z))
    have e1 : t1 * t1 = 1 := hunit _ _ _
    have e2 : t2 * t2 = 1 := hunit _ _ _
    have e3 : t3 * t3 = 1 := hunit _ _ _
    have e4 : t4 * t4 = 1 := hunit _ _ _
    linear_combination (V * (t2 * t2) * (t3 * t3) * (t4 * t4)) * e1 +
      (V * (t3 * t3) * (t4 * t4)) * e2 + (V * (t4 * t4)) * e3 + V * e4
  · by_cases hw : s14Weight v aenv table S a lab z = 0
    · have hv0 : s15Vented v aenv table S a lab (Sum.inr z) = 0 := by
        simp only [s15Vented, Sum.elim_inr, hz14 z hw, zero_mul]
      rw [hv0]
      ring
    have hmf := flag_meets F c v h hv aenv ht S a lab table hpp hrec lookupRow subRow clean z hw
    have hvent := s15_vents v h aenv tb hA hB (Sum.inr z) hmf.1 hmf.2
    simp only [Sum.elim_inr, id_eq] at hvent
    rw [hvent]
    have h0 (i : Fin (2 ^ v "dim")) :
        tableSign v (arrAt aenv "Tanf") (v "tOff" + 2 ^ (2 * v "w3")) 0 (labelOf (v "dim") i) =
          1 := sign_zero _ _
    simp only [Sum.elim_inr, id_eq, h0, star_one, mul_one, star_mul', hstar]
    set t1 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.1)
    set t2 := tableSign v (arrAt aenv "Tanf") (v "tOff") z.1.val (labelOf (v "dim") z.2.2.2)
    set V := s15Vented v aenv table S a lab (Sum.inr z)
    have e1 : t1 * t1 = 1 := hunit _ _ _
    have e2 : t2 * t2 = 1 := hunit _ _ _
    linear_combination (V * (t2 * t2)) * e1 + V * e2

end

#verify_clean s15Weight_split
#verify_clean tableSign_mul_self
#verify_clean tableSign_star
#verify_clean step_vented

end FormalRV.Audit.Gidney2025.HoareUnloop3StepCells
