import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohStages
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictFamily
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeFamily

/-!
# Generic tools for the coherent `gLoop1` row

This module provides generic tools for the coherent `gLoop1` row. A window of `gLoop1` is a chain of
callee rows and parent statements carried through the record-branch invariant `HoareLoop3Coherent.BrInv`.
The stage conditions a label map owes (it keeps the forgotten wires and reads nothing there) follow from
its commuting with writes to those wires (`FramesIn`, `keep_of_framesIn`, `pi_of_framesIn`), read on the
label cut to the register (`trunc`). The vent is a record-controlled stage: its rows hold on pairs of
labels reading one record word (`stage_keyed`). After a window the readout branches differ only on their
records, at one weight, and merge into one retained family (`merge_records`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareLoop1Coherent

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open GEWordContract (forgetRest_sum' forgetRest_smul' forgetRest_comm forgetRest_perm)
open ReadoutGraphSupport (Supported evalLin)
open HoareLoop3Coherent (BrInv keyL keyBranch keyL_congr lin_stage sum_branches branch_of_parts
  keyBranch_marginal)

/-! ### Labels cut to the register -/

/-- the label cut to the register: `false` from `dim` up -/
def trunc (dim : Nat) (f : Nat → Bool) : Nat → Bool := fun q ↦ if q < dim then f q else false

theorem trunc_lt {dim : Nat} (f : Nat → Bool) {q : Nat} (hq : q < dim) : trunc dim f q = f q :=
  if_pos hq

theorem trunc_of_high {dim : Nat} (f : Nat → Bool) (hf : ∀ q, dim ≤ q → f q = false) :
    trunc dim f = f := by
  funext q
  unfold trunc
  split_ifs with h
  · rfl
  · exact (hf q (by omega)).symm

theorem outerOf_trunc (dim : Nat) (f g : Nat → Bool) :
    outerOf dim (trunc dim f) (trunc dim g) = outerOf dim f g := by
  have hc : ∀ h : Nat → Bool, f_to_vec dim (trunc dim h) = f_to_vec dim h := fun h ↦
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _
      (fun q hq ↦ trunc_lt h hq)
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [hc f, hc g]

/-! ### Maps that commute with writing a wire -/

/-- `F` commutes with writing any wire `P` holds of: it neither reads nor writes such a wire -/
def FramesIn (P : Nat → Prop) (F : (Nat → Bool) → Nat → Bool) : Prop :=
  ∀ (g : Nat → Bool) (s : Nat) (b : Bool), P s → F (update g s b) = update (F g) s b

theorem FramesIn.fixes {P : Nat → Prop} {F : (Nat → Bool) → Nat → Bool} (h : FramesIn P F)
    (g : Nat → Bool) (s : Nat) (hs : P s) : F g s = g s := by
  have h1 := h g s (g s) hs
  rw [update_self] at h1
  have h2 := congrFun h1 s
  rwa [update_eq] at h2

theorem FramesIn.mono {P Q : Nat → Prop} {F : (Nat → Bool) → Nat → Bool} (h : FramesIn P F)
    (hQP : ∀ s, Q s → P s) : FramesIn Q F := fun g s b hs ↦ h g s b (hQP s hs)

theorem framesIn_of_frames {B : Nat} {F : (Nat → Bool) → Nat → Bool}
    (h : FormalRV.QParamSpec.BasisMeasChain.Frames B F) : FramesIn (fun s ↦ B ≤ s) F := h

theorem FramesIn.comp {P : Nat → Prop} (F G : (Nat → Bool) → Nat → Bool) (hF : FramesIn P F)
    (hG : FramesIn P G) : FramesIn P (fun g ↦ G (F g)) := by
  intro g s b hs
  show G (F (update g s b)) = update (G (F g)) s b
  rw [hF g s b hs, hG (F g) s b hs]

/-- write every wire of `L` with the value `val` gives it -/
def writeAll (L : List Nat) (val g : Nat → Bool) : Nat → Bool :=
  L.foldl (fun h s ↦ update h s (val s)) g

theorem writeAll_apply (L : List Nat) (val g : Nat → Bool) (w : Nat) :
    writeAll L val g w = if w ∈ L then val w else g w := by
  induction L generalizing g with
  | nil => simp [writeAll]
  | cons s t ih =>
    show writeAll t val (update g s (val s)) w = _
    rw [ih]
    by_cases hw : w ∈ t
    · simp [hw]
    · by_cases hs : w = s
      · subst hs
        simp [hw, update_eq]
      · simp [hw, hs]

theorem FramesIn.write_all {P : Nat → Prop} {F : (Nat → Bool) → Nat → Bool} (h : FramesIn P F)
    (L : List Nat) (hL : ∀ s ∈ L, P s) (val g : Nat → Bool) :
    F (writeAll L val g) = writeAll L val (F g) := by
  induction L generalizing g with
  | nil => rfl
  | cons s t ih =>
    show F (writeAll t val (update g s (val s))) = writeAll t val (update (F g) s (val s))
    rw [ih (fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')),
      h g s (val s) (hL s List.mem_cons_self)]

/-- a map read on the cut label keeps the forgotten wires -/
theorem keep_of_framesIn {dim : Nat} (B : List Nat) (hB : ∀ w ∈ B, w < dim) (P : Nat → Prop)
    (hBP : ∀ w ∈ B, P w) (F : (Nat → Bool) → Nat → Bool) (hF : FramesIn P F)
    (f : Nat → Bool) (w : Nat) (hw : w ∈ B) : F (trunc dim f) w = f w := by
  rw [hF.fixes _ w (hBP w hw), trunc_lt f (hB w hw)]

/-- a map read on the cut label reads no forgotten wire -/
theorem pi_of_framesIn {dim : Nat} (B : List Nat) (hB : ∀ w ∈ B, w < dim) (P : Nat → Prop)
    (hBP : ∀ w ∈ B, P w) (F : (Nat → Bool) → Nat → Bool) (hF : FramesIn P F)
    (f f' : Nat → Bool) (hag : ∀ w, w < dim → w ∉ B → f w = f' w) (w : Nat) (hw : w ∉ B) :
    F (trunc dim f) w = F (trunc dim f') w := by
  have e : trunc dim f' = writeAll B f' (trunc dim f) := by
    funext q
    rw [writeAll_apply]
    by_cases hq : q ∈ B
    · rw [if_pos hq, trunc_lt f' (hB q hq)]
    · rw [if_neg hq]
      unfold trunc
      split_ifs with h
      · exact (hag q h hq).symm
      · rfl
  rw [e, hF.write_all B hBP, writeAll_apply, if_neg hw]

/-! ### The invariant with no record read yet -/

theorem keyBranch_nil {dim : Nat} (X : DensityMat dim) : keyBranch dim [] 0 X = X := by
  ext i j
  rw [HoareLoop3Coherent.keyBranch_apply [] (fun w hw ↦ absurd hw List.not_mem_nil) 0 X i j]
  simp

/-- a retained family with no record read is the invariant on no records -/
theorem brInv_start {dim : Nat} {ι : Type} (B : List Nat) (S : Finset ι) (a : ι → ℂ)
    (L : ι → Nat → Bool) (rho : DensityMat dim) (hpos : rho.PosSemidef)
    (he : forgetRest dim B rho = forgetRest dim B (superOf dim S a L)) :
    BrInv [] B S (fun _ ↦ a) (fun _ ↦ L) rho := by
  have h0 : ∀ m, m < 2 ^ ([] : List Nat).length → m = 0 := fun m hm ↦ by simpa using hm
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold ClassicalOnWires
    rw [Finset.sum_eq_single ⟨0, by simp⟩
      (fun b _ hb ↦ absurd (Fin.ext (h0 b.val b.isLt)) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact (keyBranch_nil rho).symm
  · intro m hm
    rw [h0 m hm, keyBranch_nil]
    exact he
  · intro m hm x _
    rw [h0 m hm]
    rfl

/-! ### A record-controlled stage -/

section keyed
variable {dim : Nat} {ι : Type} (W B R : List Nat) (hW : ∀ w ∈ W, w < dim)
  (hB : ∀ w ∈ B, w < dim) (hR : ∀ w ∈ R, w < dim)
  (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w) (hWR : ∀ w ∈ R, ∀ q ∈ W, q ≠ w)
include hW hB hR hWB hWR

/-- A stage whose rows hold on pairs reading one record word of `W`: each branch moves by
its rows. -/
theorem stage_keyed (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool)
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
    (rows : ∀ m < 2 ^ W.length, ∀ f g, Adm f → Adm g → keyL W f = m → keyL W g = m →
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
  have hkeyB : ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → keyL W f = keyL W f' :=
    fun f f' hag ↦ keyL_congr W f f' (fun q hq ↦ hag q (hW q hq) (fun hb ↦ hWB q hb q hq rfl))
  set sig : Nat → DensityMat dim := fun m ↦ keyBranch dim W m rho with hsig
  have hpos (m : Nat) : (sig m).PosSemidef := I.pos.mul_mul_conjTranspose_same _
  let AdmK : Nat → (Nat → Bool) → Prop := fun m f ↦ Adm f ∧ keyL W f = m
  have hAdmK (m : Nat) :
      ∀ f f', (∀ w, w < dim → w ∉ B → f w = f' w) → AdmK m f → AdmK m f' :=
    fun f f' hag hf ↦ ⟨hAdm f f' hag hf.1, (hkeyB f f' hag).symm.trans hf.2⟩
  have hlabK (m : Nat) (hm : m < 2 ^ W.length) : ∀ x ∈ S, AdmK m (lab m x) :=
    fun x hx ↦ ⟨hlab m hm x hx, I.key m hm x hx⟩
  have hsup (m : Nat) (hm : m < 2 ^ W.length) : Supported (AdmK m) (sig m) :=
    HoareUnloop3Coherent.supported_of_family_off B hB (AdmK m) (hAdmK m) (sig m) (hpos m) S
      (amp m) (lab m) (I.br m hm) (hlabK m hm)
  have st (m : Nat) (hm : m < 2 ^ W.length) :=
    lin_stage B R hB hR (AdmK m) (hAdmK m) (evalLin C) φ π (fun f hf ↦ hkeep f hf.1)
      (fun f f' hf hf' ↦ hpi f f' hf.1 hf'.1) (fun f f' hf hf' ↦ hφ f f' hf.1 hf'.1)
      (fun f g hf hg ↦ rows m hm f g hf.1 hg.1 hf.2 hg.2) (sig m) (hsup m hm) S
      (amp m) (lab m) (hlabK m hm) (I.br m hm)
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

end keyed

#verify_clean pi_of_framesIn
#verify_clean brInv_start
#verify_clean stage_keyed

/-! ### Merging the branches of a window -/

theorem superOf_forget {dim : Nat} {ι : Type} (K : List Nat) (S : Finset ι) (b : ι → ℂ)
    (F G : ι → Nat → Bool)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      forgetRest dim K (outerOf dim (F x) (F y)) = outerOf dim (G x) (G y)) :
    forgetRest dim K (superOf dim S b F) = superOf dim S b G := by
  unfold superOf
  rw [forgetRest_sum']
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [forgetRest_sum']
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [forgetRest_smul', h x hx y hy]

theorem superOf_smul_amp {dim : Nat} {ι : Type} (S : Finset ι) (κ : ℂ) (a : ι → ℂ)
    (F : ι → Nat → Bool) :
    superOf dim S (fun x ↦ κ * a x) F = (κ * star κ) • superOf dim S a F := by
  unfold superOf
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [smul_smul, star_mul']
  congr 1
  ring

/-- labels reading one record word agree on every record wire -/
theorem agree_of_key (W : List Nat) (f g : Nat → Bool) (h : keyL W f = keyL W g) (w : Nat)
    (hw : w ∈ W) : f w = g w := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  have e := congrArg (fun n ↦ Nat.testBit n j) h
  simp only [keyL, testBit_bitWord _ _ _ hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some] at e
  exact e

/-- After a window: branches that differ only on their records `W`, at one weight `κ` with
`2^|W| |κ|² = 1`, merge into one retained family once `W` is forgotten with `B`. -/
theorem merge_records {dim : Nat} {ι : Type} (W B : List Nat) (hW : ∀ w ∈ W, w < dim)
    (S : Finset ι) (a : ι → ℂ) (κ : ℂ) (hκ : (2 ^ W.length : ℂ) * (κ * star κ) = 1)
    (L : ι → Nat → Bool) (hLW : ∀ x ∈ S, ∀ w ∈ W, L x w = false)
    (lab : Nat → ι → Nat → Bool)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ S, ∀ w, w < dim → w ∉ W → lab m x w = L x w)
    (rho : DensityMat dim) (I : BrInv W B S (fun _ x ↦ κ * a x) lab rho) :
    forgetRest dim (W ++ B) rho = forgetRest dim (W ++ B) (superOf dim S a L) := by
  have hclean : forgetRest dim W (superOf dim S a L) = superOf dim S a L :=
    superOf_forget W S a L L (fun x hx y hy ↦
      HoareCascadeFamily.forgetRest_outerOf_clean dim W _ _ hW (hLW x hx) (hLW y hy))
  have hbranch (m : Nat) (hm : m < 2 ^ W.length) :
      forgetRest dim W (superOf dim S (fun x ↦ κ * a x) (lab m)) =
        (κ * star κ) • superOf dim S a L := by
    rw [superOf_smul_amp, forgetRest_smul']
    congr 1
    refine superOf_forget W S a (lab m) L (fun x hx y hy ↦ ?_)
    rw [HoareUnloop3StepCells.forgetRest_outerOf_congr W hW (lab m x) (lab m y) (L x) (L y)
      (fun q hq hqW ↦ hlab m hm x hx q hq hqW) (fun q hq hqW ↦ hlab m hm y hy q hq hqW)
      (fun q hq ↦ agree_of_key W _ _ ((I.key m hm x hx).trans (I.key m hm y hy).symm) q hq)
      (fun q hq ↦ by rw [hLW x hx q hq, hLW y hy q hq])]
    exact HoareCascadeFamily.forgetRest_outerOf_clean dim W _ _ hW (hLW x hx) (hLW y hy)
  rw [forgetRest_perm dim (List.perm_append_comm : (W ++ B).Perm (B ++ W)),
    forgetRest_perm dim (List.perm_append_comm : (W ++ B).Perm (B ++ W)),
    FormalRV.QParamSpec.Hoare.forgetRest_append, FormalRV.QParamSpec.Hoare.forgetRest_append,
    forgetRest_comm dim W B (superOf dim S a L), hclean]
  conv_lhs => rw [sum_branches W rho I.cl]
  rw [forgetRest_sum', forgetRest_sum']
  have hterm : ∀ m : Fin (2 ^ W.length),
      forgetRest dim W (forgetRest dim B (keyBranch dim W m.val rho)) =
        (κ * star κ) • forgetRest dim B (superOf dim S a L) := by
    intro m
    rw [I.br m.val m.isLt, forgetRest_comm, hbranch m.val m.isLt, forgetRest_smul']
  rw [Finset.sum_congr rfl (fun m _ ↦ hterm m), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [hκ, one_smul]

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

#verify_clean merge_records

end FormalRV.Audit.Gidney2025.HoareLoop1Coherent
