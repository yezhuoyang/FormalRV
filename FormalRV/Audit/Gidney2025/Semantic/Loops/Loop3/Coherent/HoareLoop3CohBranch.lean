import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohTools
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsChain
import FormalRV.QParamSpec.Hoare.Record.RecordPackedSequence
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundFamily

/-!
# Record branches through a chain of callee rows

This module carries record branches through a chain of callee rows without framing any callee. A state is
tracked by its records written so far (classical on them) and, for every reading of them, the retained
marginal of its branch as a finite family; this is the branch invariant `BrInv`. A later callee is consumed
through its pair rows only; that it keeps the old records' branches apart is read from positivity and the
retained marginal (a branch whose marginal family holds one reading is its own branch), never from the
callee's body. `lin_stage` is a retained-marginal stage through a linear map, `stage_plain` a stage that
writes no record and `stage_branch` a stage that writes records.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop3Coherent

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open ReadoutGraphSupport (Supported marginal_stage evalLin)

/-! ### Entries of a record branch -/

theorem keyBranch_apply {dim : Nat} (ws : List Nat) (hws : ∀ w ∈ ws, w < dim) (m : Nat)
    (X : DensityMat dim) (i j : Fin (2 ^ dim)) :
    keyBranch dim ws m X i j =
      (if ∀ p ∈ ws.zipIdx, labelOf dim i p.1 = m.testBit p.2 then 1 else 0) * X i j *
        (if ∀ p ∈ ws.zipIdx, labelOf dim j p.1 = m.testBit p.2 then 1 else 0) := by
  simp only [keyBranch, FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal dim _ _ hws,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
    labelOf]
  by_cases hi : ∀ p ∈ ws.zipIdx, nat_to_funbool dim i p.1 = m.testBit p.2 <;>
    by_cases hj : ∀ p ∈ ws.zipIdx, nat_to_funbool dim j p.1 = m.testBit p.2 <;>
    simp +contextual only [hi, hj, implies_true, ite_true, ite_false, star_one, star_zero]

theorem keyL_congr (ws : List Nat) (f f' : Nat → Bool) (h : ∀ q ∈ ws, f q = f' q) :
    keyL ws f = keyL ws f' := by
  unfold keyL
  apply FormalRV.QParamSpec.Hoare.bitWord_congr
  intro j hj
  apply h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

/-- A positive state whose retained marginal is a family of labels all reading `m'` on kept
record wires is its own `m'` branch, and every other branch of it is zero. -/
theorem keyBranch_marginal {dim : Nat} {ι : Type} (ws K : List Nat) (hws : ∀ w ∈ ws, w < dim)
    (hK : ∀ w ∈ K, w < dim) (hdis : ∀ w ∈ K, ∀ q ∈ ws, q ≠ w) (X : DensityMat dim)
    (hpos : X.PosSemidef) (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool) (m' : Nat)
    (he : forgetRest dim K X = forgetRest dim K (superOf dim S a lab))
    (hkey : ∀ x ∈ S, keyL ws (lab x) = m') (m : Nat) (hm : m < 2 ^ ws.length) :
    keyBranch dim ws m X = if m = m' then X else 0 := by
  have hAdm : ∀ f f', (∀ w, w < dim → w ∉ K → f w = f' w) → keyL ws f = m' →
      keyL ws f' = m' := by
    intro f f' hag hf
    rw [← hf]
    symm
    apply keyL_congr
    intro q hq
    exact hag q (hws q hq) (fun hqK ↦ hdis q hqK q hq rfl)
  have hsup := HoareUnloop3Coherent.supported_of_family_off K hK (fun f ↦ keyL ws f = m') hAdm
    X hpos S a lab he hkey
  ext i j
  rw [keyBranch_apply ws hws m X i j]
  by_cases hij : X i j = 0
  · rw [hij]
    split_ifs <;> simp [hij]
  obtain ⟨hi, hj⟩ := hsup i j hij
  have pi := key_pattern_iff ws (labelOf dim i) m hm
  have pj := key_pattern_iff ws (labelOf dim j) m hm
  by_cases hmm : m = m'
  · subst hmm
    rw [ite_eq_left (pi.mpr hi), ite_eq_left (pj.mpr hj), ite_eq_left rfl]
    simp
  · rw [ite_eq_right (fun h ↦ hmm ((pi.mp h).symm.trans hi)), ite_eq_right hmm]
    simp

/-! ### Classical records -/

theorem classical_zero {dim : Nat} (ws : List Nat) : ClassicalOnWires dim ws 0 := by
  unfold ClassicalOnWires
  simp

theorem classical_smul {dim : Nat} (ws : List Nat) (c : ℂ) (X : DensityMat dim)
    (h : ClassicalOnWires dim ws X) : ClassicalOnWires dim ws (c • X) := by
  unfold ClassicalOnWires at h ⊢
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum]
  exact congrArg (c • ·) h

/-- A linear map classical on the records at every admitted pair is classical on every
supported state. -/
theorem classical_of_pairs {dim : Nat} (ws : List Nat) (Adm : (Nat → Bool) → Prop)
    (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (h : ∀ f g, Adm f → Adm g → ClassicalOnWires dim ws (Phi (outerOf dim f g)))
    (sigma : DensityMat dim) (hs : Supported Adm sigma) :
    ClassicalOnWires dim ws (Phi sigma) := by
  rw [expand_outerOf dim sigma, map_sum]
  apply RecordPackedSequence.classical_sum
  intro i
  rw [map_sum]
  apply RecordPackedSequence.classical_sum
  intro j
  rw [map_smul]
  by_cases hz : sigma i j = 0
  · rw [hz, zero_smul]
    exact classical_zero ws
  · obtain ⟨hi, hj⟩ := hs i j hz
    exact classical_smul ws _ _ (h _ _ hi hj)

/-- A classical state is the sum of its record branches. -/
theorem sum_branches {dim : Nat} (ws : List Nat) (X : DensityMat dim)
    (h : ClassicalOnWires dim ws X) :
    X = ∑ m : Fin (2 ^ ws.length), keyBranch dim ws m.val X := h

/-! ### A stage on a weighted pure family, through any linear map -/

/-- A retained-marginal stage through a linear map: each admitted pair gains the label phases
`φ` and moves to `π`. -/
theorem lin_stage {dim : Nat} {ι : Type} (rs R : List Nat) (hrs : ∀ w ∈ rs, w < dim)
    (hR : ∀ w ∈ R, w < dim) (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ rs → f w = f' w) → Adm f → Adm f')
    (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim) (φ : (Nat → Bool) → ℂ)
    (π : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ rs, π f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) →
      ∀ w, w < dim → w ∉ rs → π f w = π f' w)
    (hφ : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ rs → f w = f' w) → φ f = φ f')
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ rs) (Phi (outerOf dim f g)) =
        forgetRest dim (R ++ rs) ((φ f * star (φ g)) • outerOf dim (π f) (π g)))
    (sigma : DensityMat dim) (hsigma : Supported Adm sigma)
    (S : Finset ι) (a : ι → ℂ) (lab : ι → Nat → Bool)
    (hlab : ∀ x ∈ S, Adm (lab x))
    (he : forgetRest dim rs sigma = forgetRest dim rs (superOf dim S a lab)) :
    forgetRest dim (R ++ rs) (Phi sigma) = forgetRest dim (R ++ rs)
      (superOf dim S (fun x ↦ a x * φ (lab x)) (fun x ↦ π (lab x))) := by
  have he' : forgetRest dim rs sigma = forgetRest dim rs (∑ p ∈ S ×ˢ S,
      (a p.1 * star (a p.2)) • outerOf dim (lab p.1) (lab p.2)) := by
    rw [he, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
  have stage := marginal_stage rs R hrs hR Adm hAdm Phi
    (fun f g ↦ φ f * star (φ g)) π hkeep hpi
    (fun f g f' g' hf hg hf' hg' hoff ↦ by
      show φ f * star (φ g) = φ f' * star (φ g')
      rw [hφ f f' hf hf' (fun q hq hr ↦ (hoff q hq hr).1),
        hφ g g' hg hg' (fun q hq hr ↦ (hoff q hq hr).2)]) rows
    sigma hsigma (S ×ˢ S) (fun p ↦ a p.1 * star (a p.2))
    (fun p ↦ lab p.1) (fun p ↦ lab p.2)
    (fun p hp _ ↦ ⟨hlab p.1 (Finset.mem_product.mp hp).1,
      hlab p.2 (Finset.mem_product.mp hp).2⟩)
    he'
  rw [stage, Shor.ProgramAdapters.CircPairRail.superOf_pairs]
  congr 1
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [star_mul']
  congr 1
  ring

#verify_clean keyBranch_apply
#verify_clean keyL_congr
#verify_clean keyBranch_marginal
#verify_clean classical_of_pairs
#verify_clean lin_stage

/-! ### The branch invariant -/

/-- A state classical on the records `W`, each of whose record branches has, with `B`
forgotten, a family marginal whose labels hold that branch's reading. -/
structure BrInv {dim : Nat} {ι : Type} (W B : List Nat) (S : Finset ι) (amp : Nat → ι → ℂ)
    (lab : Nat → ι → Nat → Bool) (rho : DensityMat dim) : Prop where
  pos : rho.PosSemidef
  cl : ClassicalOnWires dim W rho
  br : ∀ m < 2 ^ W.length,
    forgetRest dim B (keyBranch dim W m rho) = forgetRest dim B (superOf dim S (amp m) (lab m))
  key : ∀ m < 2 ^ W.length, ∀ x ∈ S, keyL W (lab m x) = m

/-- a branch invariant is kept when labels and amplitudes agree on its readings and members -/
theorem brInv_congr {dim : Nat} {ι : Type} {W B : List Nat} {S : Finset ι}
    {amp amp' : Nat → ι → ℂ} {lab lab' : Nat → ι → Nat → Bool} {rho : DensityMat dim}
    (I : BrInv W B S amp lab rho) (hW : ∀ w ∈ W, w < dim)
    (ha : ∀ m < 2 ^ W.length, ∀ x ∈ S, amp m x = amp' m x)
    (hl : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ q, q < dim → lab m x q = lab' m x q) :
    BrInv W B S amp' lab' rho := by
  refine ⟨I.pos, I.cl, fun m hm ↦ ?_, fun m hm x hx ↦ ?_⟩
  · rw [I.br m hm]
    congr 1
    exact HoareUnloop3Coherent.superOf_congr2 _ _ _ _ _ _ (fun x hx ↦ ha m hm x hx)
      (fun x hx q hq ↦ hl m hm x hx q hq)
  · rw [← keyL_congr W _ _ (fun q hq ↦ hl m hm x hx q (hW q hq))]
    exact I.key m hm x hx

section stages
variable {dim : Nat} {ι : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
  (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
  (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
include hW hB hR hWB hWR

/-- The branches of the output of a stage whose every branch's marginal holds its reading. -/
theorem branch_of_parts (Y : Nat → DensityMat dim)
    (hY : ∀ m < 2 ^ W.length, ∀ m'' < 2 ^ W.length,
      keyBranch dim W m'' (Y m) = if m'' = m then Y m else 0)
    (m'' : Nat) (hm'' : m'' < 2 ^ W.length) :
    keyBranch dim W m'' (∑ m : Fin (2 ^ W.length), Y m.val) = Y m'' := by
  unfold keyBranch
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_eq_single ⟨m'', hm''⟩]
  · have := hY m'' hm'' m'' hm''
    unfold keyBranch at this
    rw [this, ite_eq_left rfl]
  · intro m _ hne
    have := hY m.val m.isLt m'' hm''
    unfold keyBranch at this
    rw [this, ite_eq_right (fun h ↦ hne (Fin.ext h.symm))]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- A stage that writes no record: every branch moves by the stage's pair rows. -/
theorem stage_plain (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B S amp lab rho)
    (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f')
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, Adm (lab m x))
    (C : BaseCom dim) (φ : (Nat → Bool) → ℂ) (π : (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ f, Adm f → ∀ w ∈ B, π f w = f w)
    (hkeepW : ∀ f, Adm f → ∀ w ∈ W, π f w = f w)
    (hpi : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ w, w < dim → w ∉ B → π f w = π f' w)
    (hφ : ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) → φ f = φ f')
    (rows : ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (c_eval C (outerOf dim f g)) =
        forgetRest dim (R ++ B) ((φ f * star (φ g)) • outerOf dim (π f) (π g))) :
    BrInv W (R ++ B) S (fun m x ↦ amp m x * φ (lab m x)) (fun m x ↦ π (lab m x))
      (c_eval C rho) := by
  have hRB : ∀ w ∈ R ++ B, w < dim := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hR w h
    · exact hB w h
  have hdis : ∀ w ∈ R ++ B, ∀ q ∈ W, q ≠ w := by
    intro w hw q hq
    rcases List.mem_append.mp hw with h | h
    · exact hWR w h q hq
    · exact hWB w h q hq
  -- each old branch, through the stage
  set sig : Nat → DensityMat dim := fun m ↦ keyBranch dim W m rho with hsig
  have hpos (m : Nat) : (sig m).PosSemidef := I.pos.mul_mul_conjTranspose_same _
  have hsup (m : Nat) (hm : m < 2 ^ W.length) : Supported Adm (sig m) :=
    HoareUnloop3Coherent.supported_of_family_off B hB Adm hAdm (sig m) (hpos m) S (amp m)
      (lab m) (I.br m hm) (hlab m hm)
  have st (m : Nat) (hm : m < 2 ^ W.length) :=
    lin_stage B R hB hR Adm hAdm (evalLin C) φ π hkeep hpi hφ rows (sig m) (hsup m hm) S
      (amp m) (lab m) (hlab m hm) (I.br m hm)
  have hkeyO (m : Nat) (hm : m < 2 ^ W.length) (x : ι) (hx : x ∈ S) :
      keyL W (π (lab m x)) = m := by
    rw [keyL_congr W _ _ (fun q hq ↦ hkeepW _ (hlab m hm x hx) q hq)]
    exact I.key m hm x hx
  have hY (m : Nat) (hm : m < 2 ^ W.length) (m'' : Nat) (hm'' : m'' < 2 ^ W.length) :
      keyBranch dim W m'' (c_eval C (sig m)) = if m'' = m then c_eval C (sig m) else 0 :=
    keyBranch_marginal W (R ++ B) hW hRB hdis _ (c_eval_psd_preserving _ _ (hpos m)) S _ _ m
      (st m hm) (fun x hx ↦ hkeyO m hm x hx) m'' hm''
  have hsum : c_eval C rho = ∑ m : Fin (2 ^ W.length), c_eval C (sig m.val) := by
    conv_lhs => rw [sum_branches W rho I.cl]
    rw [c_eval_finset_sum]
  have hbr (m'' : Nat) (hm'' : m'' < 2 ^ W.length) :
      keyBranch dim W m'' (c_eval C rho) = c_eval C (sig m'') := by
    rw [hsum]
    exact branch_of_parts W B R hW hB hR hWB hWR (fun m ↦ c_eval C (sig m)) hY m'' hm''
  refine ⟨c_eval_psd_preserving _ _ I.pos, ?_, ?_, ?_⟩
  · show c_eval C rho = ∑ m : Fin (2 ^ W.length), keyBranch dim W m.val (c_eval C rho)
    rw [hsum]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [← hsum, hbr m.val m.isLt]
  · intro m hm
    rw [hbr m hm]
    exact st m hm
  · intro m hm x hx
    exact hkeyO m hm x hx

end stages

#verify_clean branch_of_parts
#verify_clean stage_plain

/-! ### Two record bands -/

theorem keyL_append (W N : List Nat) (f : Nat → Bool) :
    keyL (W ++ N) f = keyL W f + 2 ^ W.length * keyL N f := by
  have h1 : keyL W f < 2 ^ W.length := bitWord_lt _ _
  have h2 : keyL N f < 2 ^ N.length := bitWord_lt _ _
  have hlt : keyL W f + 2 ^ W.length * keyL N f < 2 ^ (W ++ N).length := by
    rw [List.length_append, pow_add]
    calc keyL W f + 2 ^ W.length * keyL N f < 2 ^ W.length + 2 ^ W.length * keyL N f := by
          omega
      _ = 2 ^ W.length * (keyL N f + 1) := by ring
      _ ≤ 2 ^ W.length * 2 ^ N.length := Nat.mul_le_mul_left _ h2
  apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ hlt).mpr
  intro j hj
  rw [List.length_append] at hj
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ h1]
  by_cases hjw : j < W.length
  · rw [ite_eq_left hjw]
    unfold keyL
    rw [testBit_bitWord _ _ _ hjw]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjw]
  · rw [ite_eq_right hjw]
    unfold keyL
    rw [testBit_bitWord _ _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : W.length ≤ j)]

/-- A record branch as a linear map. -/
noncomputable def branchLin (dim : Nat) (ws : List Nat) (k : Nat) :
    DensityMat dim →ₗ[ℂ] DensityMat dim where
  toFun X := keyBranch dim ws k X
  map_add' X Y := by simp only [keyBranch, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [keyBranch, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem keyBranch_append {dim : Nat} (W N : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hN : ∀ w ∈ N, w < dim) (M : Nat) (X : DensityMat dim) :
    keyBranch dim (W ++ N) M X =
      keyBranch dim N (M / 2 ^ W.length) (keyBranch dim W (M % 2 ^ W.length) X) := by
  unfold keyBranch
  rw [RecordPackedSelection.band_reading_mod dim W M]
  exact RecordPackedSelection.select_append dim W N M hW hN X

section branching
variable {dim : Nat} {ι : Type} (W B R N : List Nat) (hW : ∀ w ∈ W, w < dim)
  (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim) (hN : ∀ w ∈ N, w < dim)
  (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
  (hNB : ∀ w ∈ B, ∀ q ∈ N, q ≠ w) (hNR : ∀ w ∈ R, ∀ q ∈ N, q ≠ w)
include hW hB hR hN hWB hWR hNB hNR

/-- A stage that writes the records `N`: at every admitted pair the stage is classical on
`N`, and each reading `k` of `N` moves the pair by its branch rows. -/
theorem stage_branch (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
    (rho : DensityMat dim) (I : BrInv W B S amp lab rho)
    (Adm : (Nat → Bool) → Prop)
    (hAdm : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → Adm f → Adm f')
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, Adm (lab m x))
    (C : BaseCom dim) (φ : Nat → (Nat → Bool) → ℂ) (π : Nat → (Nat → Bool) → Nat → Bool)
    (hkeep : ∀ k, ∀ f, Adm f → ∀ w ∈ B, π k f w = f w)
    (hkeepW : ∀ k, ∀ f, Adm f → ∀ w ∈ W, π k f w = f w)
    (hkeyN : ∀ k < 2 ^ N.length, ∀ f, Adm f → keyL N (π k f) = k)
    (hpi : ∀ k, ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) →
      ∀ w, w < dim → w ∉ B → π k f w = π k f' w)
    (hφ : ∀ k, ∀ f f', Adm f → Adm f' → (∀ w, w < dim → w ∉ B → f w = f' w) →
      φ k f = φ k f')
    (hcl : ∀ f g, Adm f → Adm g → ClassicalOnWires dim N (c_eval C (outerOf dim f g)))
    (rows : ∀ k < 2 ^ N.length, ∀ f g, Adm f → Adm g →
      forgetRest dim (R ++ B) (keyBranch dim N k (c_eval C (outerOf dim f g))) =
        forgetRest dim (R ++ B) ((φ k f * star (φ k g)) • outerOf dim (π k f) (π k g))) :
    BrInv (W ++ N) (R ++ B) S
      (fun M x ↦ amp (M % 2 ^ W.length) x *
        φ (M / 2 ^ W.length) (lab (M % 2 ^ W.length) x))
      (fun M x ↦ π (M / 2 ^ W.length) (lab (M % 2 ^ W.length) x)) (c_eval C rho) := by
  have hRB : ∀ w ∈ R ++ B, w < dim := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hR w h
    · exact hB w h
  have hdisW : ∀ w ∈ R ++ B, ∀ q ∈ W, q ≠ w := by
    intro w hw q hq
    rcases List.mem_append.mp hw with h | h
    · exact hWR w h q hq
    · exact hWB w h q hq
  set sig : Nat → DensityMat dim := fun m ↦ keyBranch dim W m rho with hsig
  have hpos (m : Nat) : (sig m).PosSemidef := I.pos.mul_mul_conjTranspose_same _
  have hsup (m : Nat) (hm : m < 2 ^ W.length) : Supported Adm (sig m) :=
    HoareUnloop3Coherent.supported_of_family_off B hB Adm hAdm (sig m) (hpos m) S (amp m)
      (lab m) (I.br m hm) (hlab m hm)
  -- the new record's branches of each old branch
  set Y : Nat → Nat → DensityMat dim := fun m k ↦ keyBranch dim N k (c_eval C (sig m))
    with hYd
  have st (m : Nat) (hm : m < 2 ^ W.length) (k : Nat) (hk : k < 2 ^ N.length) :=
    lin_stage B R hB hR Adm hAdm ((branchLin dim N k).comp (evalLin C)) (φ k) (π k)
      (hkeep k) (hpi k) (hφ k) (rows k hk) (sig m) (hsup m hm) S (amp m) (lab m) (hlab m hm)
      (I.br m hm)
  have hYpos (m k : Nat) : (Y m k).PosSemidef :=
    (c_eval_psd_preserving _ _ (hpos m)).mul_mul_conjTranspose_same _
  have hkW (m : Nat) (hm : m < 2 ^ W.length) (k : Nat) (x : ι) (hx : x ∈ S) :
      keyL W (π k (lab m x)) = m := by
    rw [keyL_congr W _ _ (fun q hq ↦ hkeepW k _ (hlab m hm x hx) q hq)]
    exact I.key m hm x hx
  have hYW (m : Nat) (hm : m < 2 ^ W.length) (k : Nat) (hk : k < 2 ^ N.length) (n : Nat)
      (hn : n < 2 ^ W.length) : keyBranch dim W n (Y m k) = if n = m then Y m k else 0 :=
    keyBranch_marginal W (R ++ B) hW hRB hdisW _ (hYpos m k) S _ _ m (st m hm k hk)
      (fun x hx ↦ hkW m hm k x hx) n hn
  -- each old branch through the stage is the sum of its new branches
  have hCN (m : Nat) (hm : m < 2 ^ W.length) :
      c_eval C (sig m) = ∑ k : Fin (2 ^ N.length), Y m k.val :=
    classical_of_pairs N Adm (evalLin C) hcl (sig m) (hsup m hm)
  have hCW (m : Nat) (hm : m < 2 ^ W.length) (n : Nat) (hn : n < 2 ^ W.length) :
      keyBranch dim W n (c_eval C (sig m)) = if n = m then c_eval C (sig m) else 0 := by
    rw [hCN m hm]
    change branchLin dim W n (∑ k : Fin (2 ^ N.length), Y m k.val) = _
    rw [map_sum]
    change ∑ k : Fin (2 ^ N.length), keyBranch dim W n (Y m k.val) = _
    by_cases h : n = m
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [hYW m hm k.val k.isLt n hn, ite_eq_left h]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero (fun k _ ↦ ?_)
      rw [hYW m hm k.val k.isLt n hn, ite_eq_right h]
  have hsum : c_eval C rho = ∑ m : Fin (2 ^ W.length), c_eval C (sig m.val) := by
    conv_lhs => rw [sum_branches W rho I.cl]
    rw [c_eval_finset_sum]
  have hbr (n : Nat) (hn : n < 2 ^ W.length) :
      keyBranch dim W n (c_eval C rho) = c_eval C (sig n) := by
    rw [hsum]
    exact branch_of_parts W B R hW hB hR hWB hWR (fun m ↦ c_eval C (sig m))
      (fun m hm n' hn' ↦ hCW m hm n' hn') n hn
  have hlen : (W ++ N).length = W.length + N.length := List.length_append
  have hMlo (M : Nat) : M % 2 ^ W.length < 2 ^ W.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hMhi (M : Nat) (hM : M < 2 ^ (W ++ N).length) : M / 2 ^ W.length < 2 ^ N.length := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [hlen, pow_add] at hM
    rwa [Nat.mul_comm]
  refine ⟨c_eval_psd_preserving _ _ I.pos, ?_, ?_, ?_⟩
  · apply RecordPackedSelection.classical_append dim W N hW hN
    · show c_eval C rho = ∑ m : Fin (2 ^ W.length), keyBranch dim W m.val (c_eval C rho)
      rw [hsum]
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      rw [← hsum, hbr m.val m.isLt]
    · rw [hsum]
      apply RecordPackedSequence.classical_sum
      intro m
      exact classical_of_pairs N Adm (evalLin C) hcl (sig m.val) (hsup m.val m.isLt)
  · intro M hM
    rw [keyBranch_append W N hW hN, hbr _ (hMlo M)]
    exact st _ (hMlo M) _ (hMhi M hM)
  · intro M hM x hx
    rw [keyL_append, hkW _ (hMlo M) _ x hx, hkeyN _ (hMhi M hM) _ (hlab _ (hMlo M) x hx)]
    exact Nat.mod_add_div M (2 ^ W.length)

end branching

#verify_clean keyL_append
#verify_clean keyBranch_append
#verify_clean stage_branch

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
