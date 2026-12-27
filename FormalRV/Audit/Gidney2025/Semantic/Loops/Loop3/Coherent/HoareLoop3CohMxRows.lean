import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohStepRows
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSemantic

/-!
# Parsed mxDescending readout row read by its caller

This module reads the parsed `mxDescending` row on admitted labels. The row
(`ReadoutGraphSemantic.state_rows`), consumed on any family whose records are clean and whose rail is a fixed
function `beta` of the rest of the label (`ReadoutGraphCaller.row_on_graph`), is classical on its records at
every admitted pair (`mx_classical`), and each reading `k` moves the pair to its `k` branch with the readout
sign, at weight `(1/2)^W` (`mx_pair`). `MxAdm` is the admission and `mxPhi` the branch amplitude.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareReadoutContracts (Geometry mxChain)
open HoareXReadoutInstrument (branch phase)
open ReadoutGraphSupport (Meets)

/-! ### Record branches of a family with one reading -/

theorem keyBranch_superOf {dim : Nat} {ι : Type} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim)
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (m : Nat)
    (hkey : ∀ x ∈ S, keyL ws (lab x) = m) (k : Nat) (hk : k < 2 ^ ws.length) :
    keyBranch dim ws k (superOf dim S a lab) = if k = m then superOf dim S a lab else 0 := by
  change branchLin dim ws k (superOf dim S a lab) = _
  unfold superOf
  simp only [map_sum, map_smul]
  change ∑ x ∈ S, ∑ y ∈ S, (a x * star (a y)) • keyBranch dim ws k (outerOf dim (lab x) (lab y))
    = _
  by_cases h : k = m
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
    rw [keyBranch_outerOf ws hws k hk, ite_eq_left ⟨(hkey x hx).trans h.symm,
      (hkey y hy).trans h.symm⟩, one_smul]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero (fun x hx ↦ Finset.sum_eq_zero (fun y hy ↦ ?_))
    rw [keyBranch_outerOf ws hws k hk, ite_eq_right (fun he ↦ h (he.1.symm.trans (hkey x hx))),
      zero_smul, smul_zero]

/-- A sum of terms each holding one reading is classical on the records. -/
theorem classical_of_keyed_sum {dim : Nat} (ws : List Nat) (n : Nat) (hn : ws.length = n)
    (T : Fin (2 ^ n) → DensityMat dim)
    (hT : ∀ m : Fin (2 ^ n), ∀ k < 2 ^ ws.length,
      keyBranch dim ws k (T m) = if k = m.val then T m else 0) :
    ClassicalOnWires dim ws (∑ m, T m) := by
  subst hn
  show ∑ m, T m = ∑ k : Fin (2 ^ ws.length), keyBranch dim ws k.val (∑ m, T m)
  have hlin (k : Nat) : keyBranch dim ws k (∑ m, T m) = ∑ m, keyBranch dim ws k (T m) := by
    change branchLin dim ws k _ = _
    rw [map_sum]
    rfl
  simp only [hlin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  rw [Finset.sum_eq_single m]
  · rw [hT m m.val m.isLt, ite_eq_left rfl]
  · intro k _ hne
    rw [hT m k.val k.isLt, ite_eq_right (fun h ↦ hne (Fin.ext h))]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- A weight `(1/2)^W` is the amplitudes scaled by `√(1/2)^W`. -/
theorem pow_half_superOf {ι : Type} (dim : Nat) (S : Finset ι) (a : ι → ℂ)
    (F : ι → Nat → Bool) (W : Nat) :
    (1 / 2 : ℂ) ^ W • superOf dim S a F =
      superOf dim S (fun i ↦ a i * (Real.sqrt (1 / 2) : ℂ) ^ W) F := by
  unfold superOf
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [smul_smul]
  congr 1
  have hs : (Real.sqrt (1 / 2) : ℂ) * star (Real.sqrt (1 / 2) : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [star_mul', star_pow, ← hs, mul_pow]
  ring

/-- The readout's records of a branch label hold its reading. -/
theorem keyL_branch (base stride cb W m : Nat) (hm : m < 2 ^ W) (f : Nat → Bool) :
    keyL (strideWires cb 1 W) (branch base stride cb W m f) = m := by
  unfold keyL
  apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (by simpa [strideWires] using! hm)).mpr
  intro j hj
  have hj' : j < W := by simpa [strideWires] using! hj
  simp only [strideWires, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
    Option.map_some, Option.getD_some, Nat.one_mul]
  exact HoareXReadoutInstrument.branch_record _ _ _ _ _ _ _ hj'

/-- The readout's branch amplitude of a label: `√(1/2)^W` times its readout sign. -/
noncomputable def mxPhi (base stride W k : Nat) (f : Nat → Bool) : ℂ :=
  (Real.sqrt (1 / 2) : ℂ) ^ W * phase base stride W k f

section mx
variable (F : Nat) (c : Ctx) (v : String → Nat) (hc : ReadoutGraphAssertions.Values c v)
  (hr : c.recBase = v "top") (hg : Geometry v) (ht : v "top" ≤ v "cb") (beta : Nat → Nat)
include F hc hr hg ht

/-- The readout's admission: clean records and the rail `beta` of the rest of the label. -/
def MxAdm (v : String → Nat) (beta : Nat → Nat) (f : Nat → Bool) : Prop :=
  (∀ k < v "W", f (v "cb" + k) = false) ∧
    ∀ k < v "W", f (v "base" + v "stride" * k) =
      (beta (ReadoutGraphCaller.canonical v f)).testBit k

theorem mx_family {ι : Type} (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hlab : ∀ i ∈ S, MxAdm v beta (lab i)) :
    c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
        (superOf (v "dim") S a lab) =
      ∑ m : Fin (2 ^ v "W"), superOf (v "dim") S
        (fun i ↦ a i * mxPhi (v "base") (v "stride") (v "W") m.val (lab i))
        (fun i ↦ branch (v "base") (v "stride") (v "cb") (v "W") m.val (lab i)) := by
  rw [ReadoutGraphCaller.row_on_graph F c v hc hr hg ht _
    (ReadoutGraphSemantic.state_rows F c v hc hr) S a lab beta (fun i hi ↦ (hlab i hi).1)
    (fun i hi ↦ (hlab i hi).2)]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  unfold HoareXReadoutBranches.familyState
  rw [pow_half_superOf]
  congr 1
  funext i
  unfold mxPhi
  ring

/-- The readout at an admitted pair is classical on its records. -/
theorem mx_classical (f g : Nat → Bool) (hf : MxAdm v beta f) (hg' : MxAdm v beta g) :
    ClassicalOnWires (v "dim") (strideWires (v "cb") 1 (v "W"))
      (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
        (outerOf (v "dim") f g)) := by
  set ws := strideWires (v "cb") 1 (v "W") with hws
  have hwsd : ∀ w ∈ ws, w < v "dim" := by
    intro w hw
    rw [hws, mem_stride1] at hw
    have := hg.record_fit; omega
  have hlen : ws.length = v "W" := by simp [hws, strideWires]
  let D : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    (LinearMap.id - ∑ m : Fin (2 ^ ws.length), branchLin (v "dim") ws m.val).comp
      (ReadoutGraphSupport.evalLin (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")))
  have hD (X : DensityMat (v "dim")) : D X = c_eval (mxChain (v "dim") (v "base") (v "stride")
      (v "cb") (v "W")) X - ∑ m : Fin (2 ^ ws.length), keyBranch (v "dim") ws m.val
        (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) X) := by
    simp only [D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [LinearMap.sum_apply]
    rfl
  have hp := ReadoutGraphSupport.pair_of_two_family D 0 f g id id (fun _ ↦ 1) (fun b ↦ by
    have hlab : ∀ z ∈ (Finset.univ : Finset Bool), MxAdm v beta
        ((fun z ↦ if z then g else f) z) := fun z _ ↦ by cases z <;> simpa
    have hfam := mx_family F c v hc hr hg ht beta Finset.univ b _ hlab
    have hcl := classical_of_keyed_sum ws (v "W") hlen (fun m ↦ superOf (v "dim") Finset.univ
        (fun i ↦ b i * mxPhi (v "base") (v "stride") (v "W") m.val (if i then g else f))
        (fun i ↦ branch (v "base") (v "stride") (v "cb") (v "W") m.val (if i then g else f)))
      (fun m k hk ↦
      keyBranch_superOf ws hwsd _ _ _ m.val (fun z _ ↦ keyL_branch _ _ _ _ _ m.isLt _) k hk)
    rw [← hfam] at hcl
    rw [LinearMap.zero_apply, hD, sub_eq_zero]
    exact hcl)
  rw [LinearMap.zero_apply, hD, sub_eq_zero] at hp
  exact hp

/-- The readout's branch rows at an admitted pair. -/
theorem mx_pair (k : Nat) (hk : k < 2 ^ v "W") (f g : Nat → Bool) (hf : MxAdm v beta f)
    (hg' : MxAdm v beta g) :
    keyBranch (v "dim") (strideWires (v "cb") 1 (v "W")) k
        (c_eval (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))
          (outerOf (v "dim") f g)) =
      (mxPhi (v "base") (v "stride") (v "W") k f *
        star (mxPhi (v "base") (v "stride") (v "W") k g)) •
        outerOf (v "dim") (branch (v "base") (v "stride") (v "cb") (v "W") k f)
          (branch (v "base") (v "stride") (v "cb") (v "W") k g) := by
  set ws := strideWires (v "cb") 1 (v "W") with hws
  have hwsd : ∀ w ∈ ws, w < v "dim" := by
    intro w hw
    rw [hws, mem_stride1] at hw
    have := hg.record_fit; omega
  have hlen : ws.length = v "W" := by simp [hws, strideWires]
  have hp := ReadoutGraphSupport.pair_of_two_family
    ((branchLin (v "dim") ws k).comp
      (ReadoutGraphSupport.evalLin (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W"))))
    LinearMap.id f g id (branch (v "base") (v "stride") (v "cb") (v "W") k)
    (mxPhi (v "base") (v "stride") (v "W") k) (fun b ↦ by
      have hlab : ∀ z ∈ (Finset.univ : Finset Bool), MxAdm v beta
          ((fun z ↦ if z then g else f) z) := fun z _ ↦ by cases z <;> simpa
      have hfam := mx_family F c v hc hr hg ht beta Finset.univ b _ hlab
      simp only [id] at hfam ⊢
      change keyBranch (v "dim") ws k (c_eval _ _) = _
      rw [hfam]
      change branchLin (v "dim") ws k _ = _
      rw [map_sum]
      change ∑ m : Fin (2 ^ v "W"), keyBranch (v "dim") ws k _ = _
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · rw [keyBranch_superOf ws hwsd _ _ _ k (fun z _ ↦ keyL_branch _ _ _ _ _ hk _) _
          (by rw [hlen]; exact hk), ite_eq_left rfl]
        rfl
      · intro m _ hne
        rw [keyBranch_superOf ws hwsd _ _ _ m.val (fun z _ ↦ keyL_branch _ _ _ _ _ m.isLt _) _
          (by rw [hlen]; exact hk), ite_eq_right (fun he ↦ hne (Fin.ext he.symm))]
      · intro hn; exact absurd (Finset.mem_univ _) hn)
  simpa using! hp

end mx

#verify_clean keyBranch_superOf
#verify_clean classical_of_keyed_sum
#verify_clean keyL_branch
#verify_clean mx_family
#verify_clean mx_classical
#verify_clean mx_pair

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
