import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftStageFramed
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictSuffix

/-!
# The framed `gQftStage` row on basis pairs

This module reads the framed `gQftStage` row on basis pairs, as its caller does. From the parsed given row
alone (any command `C` meeting `SourceRow`), every pair of labels with a clean record moves, on the reading
`k` of the record, to the pair with the stage wire and the record set to `k`, with the Hadamard amplitude
`ω(k·b, 2)/√2` of the stage bit `b` (`stage_pair`); the output is classical on the record
(`stage_classical`). A label is the family member at the inverse-Hadamard amplitude table `αf`; pairs follow
by polarization over the two-point family (`pair_of_two_family`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ResourceProof (gDefs)
open ScatterBandFramed (spect)
open HoareQftStageContract (RowCtx names Geometry recordSlot slot_wires requires_of_geometry
  sqrt_two_ne_zero sqrt_two_mul_self)
open HoareLoop3Coherent (keyBranch branchLin)
open QftStageFramed (row inLab outLab om vin uvec vec_in vec_out wires_in wires_out row_binders
  row_assumes row_ensures row_given om_zero om_one_zero om_one_one)

/-! ### Labels as family members -/

theorem f_to_vec_congr_below (dim : Nat) (f g : Nat → Bool) (h : ∀ i, i < dim → f i = g i) :
    f_to_vec dim f = f_to_vec dim g := by
  unfold f_to_vec
  rw [funbool_to_nat_congr dim f g h]

theorem spect_at (dim z i : Nat) (hi : i < dim) : spect dim z i = z.testBit i := by
  have e := writeBits_stride_at 0 1 z (by decide) dim (fun _ ↦ false) i hi
  have hr : strideWires 0 1 dim = List.range dim := by simp [strideWires]
  rw [hr, show 0 + 1 * i = i by omega] at e
  exact e

/-- the stage bit of a label, as a number -/
def bit (f : Nat → Bool) (q : Nat) : Nat := if f q then 1 else 0

theorem bit_testBit (f : Nat → Bool) (q : Nat) : (bit f q).testBit 0 = f q := by
  unfold bit; cases f q <;> rfl

/-- the inverse-Hadamard amplitude table whose family member is the label `f` -/
noncomputable def αf (dim q : Nat) (f : Nat → Bool) (i : Nat) : ℂ :=
  if i % 2 ^ dim = bitWord f dim then om (i / 2 ^ dim) (bit f q) / ((Real.sqrt 2 : ℝ) : ℂ)
  else 0

/-- the stage's amplitude on a label at reading `k` -/
noncomputable def sφ (q k : Nat) (f : Nat → Bool) : ℂ := om k (bit f q) / ((Real.sqrt 2 : ℝ) : ℂ)

/-- the stage's label at reading `k` -/
def sπ (q mb k : Nat) (f : Nat → Bool) : Nat → Bool :=
  update (update f q (k.testBit 0)) mb (k.testBit 0)

theorem enc_mod (N z s : Nat) (hz : z < N) : (z + N * s) % N = z := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

theorem enc_div (N z s : Nat) (hz : z < N) : (z + N * s) / N = s := by
  have hN : 0 < N := by omega
  rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hz, zero_add]

theorem αf_at (dim q : Nat) (f : Nat → Bool) (z s : Nat) (hz : z < 2 ^ dim) :
    αf dim q f (z + 2 ^ dim * s) =
      if z = bitWord f dim then om s (bit f q) / ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  unfold αf
  rw [enc_mod _ _ _ hz, enc_div _ _ _ hz]

theorem inLab_self (dim q mb : Nat) (f : Nat → Bool) (hmb : f mb = false) :
    f_to_vec dim (inLab dim q mb (bitWord f dim) (f q)) = f_to_vec dim f := by
  apply f_to_vec_congr_below
  intro i hi
  unfold inLab
  by_cases h1 : i = mb
  · subst h1; rw [update_eq, hmb]
  · rw [update_neq _ _ _ _ h1]
    by_cases h2 : i = q
    · subst h2; rw [update_eq]
    · rw [update_neq _ _ _ _ h2, spect_at _ _ _ hi, testBit_bitWord _ _ _ hi]

theorem outLab_self (dim q mb : Nat) (f : Nat → Bool) (k : Nat) :
    f_to_vec dim (outLab dim q mb (bitWord f dim) (k.testBit 0)) = f_to_vec dim (sπ q mb k f) := by
  apply f_to_vec_congr_below
  intro i hi
  unfold outLab sπ
  by_cases h1 : i = mb
  · subst h1; rw [update_eq, update_eq]
  · rw [update_neq _ _ _ _ h1, update_neq _ _ _ _ h1]
    by_cases h2 : i = q
    · subst h2; rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ h2, update_neq _ _ _ _ h2, spect_at _ _ _ hi,
        testBit_bitWord _ _ _ hi]

theorem sum_single (dim : Nat) {M : Type} [AddCommMonoid M] (zf : Nat) (hzf : zf < 2 ^ dim)
    (T : Nat → M) (h : ∀ z, z < 2 ^ dim → z ≠ zf → T z = 0) :
    ∑ z ∈ Finset.range (2 ^ dim), T z = T zf := by
  rw [Finset.sum_eq_single_of_mem zf (Finset.mem_range.mpr hzf)
    (fun z hz hne ↦ h z (Finset.mem_range.mp hz) hne)]

/-- the family member at `αf` is the label -/
theorem vin_αf (dim q mb : Nat) (f : Nat → Bool) (hmb : f mb = false) :
    vin dim q mb (αf dim q f) = f_to_vec dim f := by
  have hzf : bitWord f dim < 2 ^ dim := bitWord_lt _ _
  have hne := sqrt_two_ne_zero
  have h2 := sqrt_two_mul_self
  unfold vin
  rw [sum_single dim _ hzf _ (fun z hzl hz ↦ Finset.sum_eq_zero (fun s _ ↦ Finset.sum_eq_zero
    (fun x _ ↦ by rw [αf_at _ _ _ _ _ hzl, if_neg hz]; simp)))]
  · simp only [αf_at _ _ _ _ _ hzf, if_true, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, om_zero, om_one_zero]
    rw [← inLab_self dim q mb f hmb]
    have t0 : Nat.testBit 0 0 = false := rfl
    have t1 : Nat.testBit 1 0 = true := rfl
    unfold bit
    cases hq : f q
    · simp only [Bool.false_eq_true, if_false, om_one_zero, t0, t1]
      have hc : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * 1 / ((Real.sqrt 2 : ℝ) : ℂ) +
          1 / ((Real.sqrt 2 : ℝ) : ℂ) * 1 / ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
        field_simp; linear_combination -h2
      have hc' : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * 1 / ((Real.sqrt 2 : ℝ) : ℂ) +
          1 / ((Real.sqrt 2 : ℝ) : ℂ) * om 1 1 / ((Real.sqrt 2 : ℝ) : ℂ) = 0 := by
        rw [om_one_one]; ring
      rw [add_add_add_comm, ← add_smul, ← add_smul, hc, hc', one_smul, zero_smul, add_zero]
    · simp only [if_true, t0, t1]
      have hc : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * 1 / ((Real.sqrt 2 : ℝ) : ℂ) +
          om 1 1 / ((Real.sqrt 2 : ℝ) : ℂ) * 1 / ((Real.sqrt 2 : ℝ) : ℂ) = 0 := by
        rw [om_one_one]; ring
      have hc' : (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * 1 / ((Real.sqrt 2 : ℝ) : ℂ) +
          om 1 1 / ((Real.sqrt 2 : ℝ) : ℂ) * om 1 1 / ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
        rw [om_one_one]; field_simp; linear_combination -h2
      rw [add_add_add_comm, ← add_smul, ← add_smul, hc, hc', one_smul, zero_smul, zero_add]

theorem uvec_αf (dim q mb : Nat) (f : Nat → Bool) (k : Nat) :
    uvec dim q mb (αf dim q f) k = sφ q k f • f_to_vec dim (sπ q mb k f) := by
  have hzf : bitWord f dim < 2 ^ dim := bitWord_lt _ _
  unfold uvec
  rw [sum_single dim _ hzf _ (fun z hzl hz ↦ by rw [αf_at _ _ _ _ _ hzl, if_neg hz, zero_smul])]
  rw [αf_at _ _ _ _ _ hzf, if_pos rfl, outLab_self]
  rfl

theorem vin_lin (dim q mb : Nat) (a a' : Nat → ℂ) (b0 b1 : ℂ) :
    vin dim q mb (fun i ↦ b0 * a i + b1 * a' i) = b0 • vin dim q mb a + b1 • vin dim q mb a' := by
  unfold vin
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ ↦ Finset.sum_congr rfl (fun s _ ↦
    Finset.sum_congr rfl (fun x _ ↦ ?_)))
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem uvec_lin (dim q mb : Nat) (a a' : Nat → ℂ) (b0 b1 : ℂ) (k : Nat) :
    uvec dim q mb (fun i ↦ b0 * a i + b1 * a' i) k =
      b0 • uvec dim q mb a k + b1 • uvec dim q mb a' k := by
  unfold uvec
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [smul_smul, smul_smul, ← add_smul]

/-! ### The row at a table -/

/-- the row's context at reading `k` and table `α` -/
def actx (c : Ctx) (k : Nat) (α : Nat → ℂ) : Ctx :=
  { c.withVar "r" (k : ℂ) with amps := ("α", α) :: (c.withVar "r" (k : ℂ)).amps }

theorem actx_row {v : String → Nat} {c : Ctx} (hc : RowCtx v c) (k : Nat) (α : Nat → ℂ) :
    RowCtx v (actx c k α) :=
  let h := hc.bind "r" (by simp [names]) (k : ℂ)
  ⟨h.values, h.record_base⟩

/-- the two-point family at a table: `b false |f⟩ + b true |g⟩` -/
theorem two_vin (v : String → Nat) (f g : Nat → Bool) (hf : f (v "mb") = false)
    (hg' : g (v "mb") = false)
    (b : Bool → ℂ) :
    superOf (v "dim") Finset.univ b (fun z ↦ if z then g else f) =
      vin (v "dim") (v "base" + v "k") (v "mb")
          (fun i ↦ b false * αf (v "dim") (v "base" + v "k") f i +
            b true * αf (v "dim") (v "base" + v "k") g i) *
        (vin (v "dim") (v "base" + v "k") (v "mb")
          (fun i ↦ b false * αf (v "dim") (v "base" + v "k") f i +
            b true * αf (v "dim") (v "base" + v "k") g i))ᴴ := by
  rw [vin_lin, vin_αf _ _ _ f hf, vin_αf _ _ _ g hg',
    FormalRV.QParamSpec.BasisTransport.superOf_eq_ket, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [add_comm (b true • _)]

theorem two_uvec (v : String → Nat) (f g : Nat → Bool) (k : Nat) (b : Bool → ℂ) :
    superOf (v "dim") Finset.univ
        (fun z ↦ b z * sφ (v "base" + v "k") k (if z then g else f))
        (fun z ↦ sπ (v "base" + v "k") (v "mb") k (if z then g else f)) =
      uvec (v "dim") (v "base" + v "k") (v "mb")
          (fun i ↦ b false * αf (v "dim") (v "base" + v "k") f i +
            b true * αf (v "dim") (v "base" + v "k") g i) k *
        (uvec (v "dim") (v "base" + v "k") (v "mb")
          (fun i ↦ b false * αf (v "dim") (v "base" + v "k") f i +
            b true * αf (v "dim") (v "base" + v "k") g i) k)ᴴ := by
  rw [uvec_lin, uvec_αf, uvec_αf, FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
    Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, smul_smul]
  rw [add_comm ((b true * _) • _)]

section rows
variable (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (hg : Geometry v)
  (C : BaseCom (v "dim")) (hrow : SourceRow row gDefs F c (v "dim") C)
include hc hg hrow

theorem at_row (k : Nat) (hk : k < 2) (α : Nat → ℂ) :
    RecordRows.At row.given row gDefs F (actx c k α) (v "dim") C := by
  unfold SourceRow RecordRows.Row at hrow
  rw [row_binders] at hrow
  exact hrow k (by rw [valN_toN (valN_lit _ _ _ _)]; exact hk) α
    (requires_of_geometry F v _ (actx_row hc k α) hg)

/-- The row on one family: classical on the record, and the branch at `k` is `uvec`. -/
theorem fam_post (k : Nat) (hk : k < 2) (α : Nat → ℂ) :
    ClassicalOnWires (v "dim") [v "mb"]
        (c_eval C (vin (v "dim") (v "base" + v "k") (v "mb") α *
          (vin (v "dim") (v "base" + v "k") (v "mb") α)ᴴ)) ∧
      keyBranch (v "dim") [v "mb"] k (c_eval C (vin (v "dim") (v "base" + v "k") (v "mb") α *
          (vin (v "dim") (v "base" + v "k") (v "mb") α)ᴴ)) =
        uvec (v "dim") (v "base" + v "k") (v "mb") α k *
          (uvec (v "dim") (v "base" + v "k") (v "mb") α k)ᴴ := by
  have hca := actx_row hc k α
  have hlk : (actx c k α).lookupAmp "α" = α := by simp [actx, Ctx.lookupAmp]
  have hr : (actx c k α).lookupVar "r" = (k : ℂ) := by simp [actx, Ctx.withVar, Ctx.lookupVar]
  have hA := at_row F v c hc hg C hrow k hk α
  rw [row_given] at hA
  obtain ⟨_, htr⟩ := hA
  have hpre : StateAssertionHolds gDefs F (actx c k α) (v "dim") row.assumes
      (vin (v "dim") (v "base" + v "k") (v "mb") α *
        (vin (v "dim") (v "base" + v "k") (v "mb") α)ᴴ) := by
    rw [row_assumes]
    refine ⟨?_, fun p hp ↦ (List.not_mem_nil hp).elim⟩
    change satisfiesKetStab gDefs F (actx c k α) (v "dim") QftStageFramed.inKet _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_in F v _ hca), vec_in F v _ hca, hlk]
  obtain ⟨_, hcl, hst⟩ := htr _ hpre
  refine ⟨?_, ?_⟩
  · rw [slot_wires F v _ hca hg.records_after] at hcl
    exact hcl
  · have hsel := hst.1
    rw [row_ensures] at hsel
    change satisfiesKetStab gDefs F (actx c k α) (v "dim") QftStageFramed.outKet _ at hsel
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_out F v _ hca), vec_out F v _ hca k hr,
      hlk] at hsel
    rw [← hsel]
    simp only [selectedRecord, keyBranch, slot_wires F v _ hca hg.records_after,
      valN_toN (valN_var _ _ _ _ _ hr)]

/-- The stage's branch rows on basis pairs with clean records. -/
theorem stage_pair (k : Nat) (hk : k < 2) (f g : Nat → Bool) (hf : f (v "mb") = false)
    (hg' : g (v "mb") = false) :
    keyBranch (v "dim") [v "mb"] k (c_eval C (outerOf (v "dim") f g)) =
      (sφ (v "base" + v "k") k f * star (sφ (v "base" + v "k") k g)) •
        outerOf (v "dim") (sπ (v "base" + v "k") (v "mb") k f)
          (sπ (v "base" + v "k") (v "mb") k g) := by
  have hp := ReadoutGraphSupport.pair_of_two_family
    ((branchLin (v "dim") [v "mb"] k).comp (ReadoutGraphSupport.evalLin C))
    LinearMap.id f g id (sπ (v "base" + v "k") (v "mb") k) (sφ (v "base" + v "k") k)
    (fun b ↦ by
      simp only [id, LinearMap.comp_apply, LinearMap.id_apply]
      change keyBranch (v "dim") [v "mb"] k (c_eval C _) = _
      rw [two_vin v f g hf hg' b, two_uvec v f g k b]
      exact (fam_post F v c hc hg C hrow k hk _).2)
  simpa using hp

/-- The stage's output on basis pairs with clean records is classical on the record. -/
theorem stage_classical (f g : Nat → Bool) (hf : f (v "mb") = false)
    (hg' : g (v "mb") = false) :
    ClassicalOnWires (v "dim") [v "mb"] (c_eval C (outerOf (v "dim") f g)) := by
  set ws := [v "mb"] with hws
  let D : DensityMat (v "dim") →ₗ[ℂ] DensityMat (v "dim") :=
    (LinearMap.id - ∑ m : Fin (2 ^ ws.length), branchLin (v "dim") ws m.val).comp
      (ReadoutGraphSupport.evalLin C)
  have hD (X : DensityMat (v "dim")) : D X = c_eval C X -
      ∑ m : Fin (2 ^ ws.length), keyBranch (v "dim") ws m.val (c_eval C X) := by
    simp only [D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [LinearMap.sum_apply]
    rfl
  have hp := ReadoutGraphSupport.pair_of_two_family D 0 f g id id (fun _ ↦ 1) (fun b ↦ by
    simp only [id]
    rw [LinearMap.zero_apply, hD, sub_eq_zero, two_vin v f g hf hg' b]
    exact (fam_post F v c hc hg C hrow 0 (by decide) _).1)
  rw [LinearMap.zero_apply, hD, sub_eq_zero] at hp
  exact hp

end rows

#verify_clean vin_αf
#verify_clean uvec_αf
#verify_clean fam_post
#verify_clean stage_pair
#verify_clean stage_classical

end FormalRV.Audit.Gidney2025.QftMeasureFramed
