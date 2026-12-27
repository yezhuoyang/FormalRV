import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohInit
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InitCalls
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3InitValue

/-!
# Copy, lookup and uncopy of the coherent gLoop3 row on label pairs

This module reads the coherent `gLoop3` row's first three calls (copy, lookup, uncopy) from their parsed rows
on pairs of labels: the cascade's row moves a pair exactly by the cascade map (`cx_pair_gen`); the lookup's
row, with its release records forgotten, moves a pair of labels with clean products and records to the
looked-up labels (`lk_rows`). `init_labels` shows that the three calls take the input label to `labR` with the
residue lane holding `g^(dlog mod 2^(2w3)) mod p`.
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
open FormalRV.QParamSpec.BasisCascade (cascActS)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareAddNoCarryCoherent (recs mem_recs)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareUnloop3Coherent (oldN)
open HoareConstAddCoherent (writeBits_ite3)

/-! ### The cascade's row on a pair -/

/-- The cascade's parsed row moves a pair exactly by the cascade map. -/
theorem cx_pair_gen (F : Nat) (c : Ctx) (u : String → Nat)
    (hg : HoareCascadeContract.Geometry u) (f g : Nat → Bool) :
    c_eval (HoareCascadeContract.command u) (outerOf (u "dim") f g) =
      outerOf (u "dim") (cascActS (u "cBase") (u "cStride") (u "tBase") (u "tStride") (u "n") f)
        (cascActS (u "cBase") (u "cStride") (u "tBase") (u "tStride") (u "n") g) := by
  have hp := ReadoutGraphSupport.pair_of_two_family
    (ReadoutGraphSupport.evalLin (HoareCascadeContract.command u)) LinearMap.id f g id
    (cascActS (u "cBase") (u "cStride") (u "tBase") (u "tStride") (u "n")) (fun _ ↦ 1)
    (fun β ↦ by
      have := HoareCascadeConsume.row_on_superposition F c u hg Finset.univ β
        (fun z ↦ if z then g else f) _ (HoareCascadeContract.block F c u)
      simpa only [mul_one, id] using! this)
  simpa only [id, star_one, mul_one, one_smul] using! hp

/-! ### The lookup's row on a pair -/

/-- The lookup's admission: clean products and release records. -/
def LkAdm (v : String → Nat) (f : Nat → Bool) : Prop :=
  (∀ j < 2 ^ (2 * v "w3"), f (v "ppBase" + j) = false) ∧
    ∀ j < HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v), f (v "cb" + j) = false

/-- The lookup's release records. -/
def lkRecs (v : String → Nat) : List Nat :=
  recs (v "cb") (HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v))

/-- The looked-up label. -/
noncomputable def lkOut (v : String → Nat) (aenv : ArrEnv) (f : Nat → Bool) : Nat → Bool :=
  HoareLookupConsume.familyLabel false (HoareLoop3InitCalls.lookupValues v) (arrAt aenv "Tanf")
    (HoareLookupConsume.canonical (HoareLoop3InitCalls.lookupValues v) f)

/-- The lookup's parsed row on a pair of admitted labels, its release records forgotten. -/
theorem lk_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : HoareLoop3Layout.Layout v)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (B : List Nat) :
    ∀ f g, LkAdm v f → LkAdm v g →
      forgetRest (v "dim") (lkRecs v ++ B)
          (c_eval (HoareLookupContract.command (HoareLoop3InitCalls.lookupValues v)
            (arrAt aenv "Tanf")) (outerOf (v "dim") f g)) =
        forgetRest (v "dim") (lkRecs v ++ B)
          (((fun _ ↦ (1 : ℂ)) f * star ((fun _ ↦ (1 : ℂ)) g)) •
            outerOf (v "dim") (lkOut v aenv f) (lkOut v aenv g)) := by
  set lv := HoareLoop3InitCalls.lookupValues v with hlv
  have hL := HoareLoop3InitCalls.lookup_layout v h
  apply rows_of_two _ _ B (LkAdm v) (fun _ ↦ 1) (lkOut v aenv)
  intro f g hf hg b
  have hrow := HoareLookupContract.block F (HoareLookupWriters.argumentCtx c lv) lv
    (HoareLookupWriters.argumentCtx_values c lv) (arrAt aenv "Tanf") (fun k ↦ ht k)
  have := HoareLookupConsume.row_on_superposition F (HoareLookupWriters.argumentCtx c lv) lv
    (HoareLookupWriters.argumentCtx_values c lv) hL (arrAt aenv "Tanf") (fun k ↦ ht k)
    Finset.univ b (two f g)
    (fun z _ j hj ↦ by cases z <;> [exact hf.1 j hj; exact hg.1 j hj])
    (fun z _ j hj ↦ by cases z <;> [exact hf.2 j hj; exact hg.2 j hj])
    (lkRecs v) (fun q hq1 hq2 ↦ by
      change v "cb" ≤ q at hq1
      change q < v "cb" + HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v) at hq2
      exact (mem_recs _ _ _).mpr ⟨q - v "cb", by omega, by omega⟩) _ hrow
  simpa only [mul_one] using! this

#verify_clean cx_pair_gen
#verify_clean lk_rows

/-! ### The labels through copy, lookup and uncopy -/

/-- The input label with the residue lane holding `r`. -/
noncomputable def labR (v : String → Nat) (r z d : Nat) : Nat → Bool :=
  writeBits (strideWires (v "resBase" + 1) 3 (v "ell" + 1)) r (lab0 v z d)

/-- The copy's cascade map. -/
noncomputable def cpMap (v : String → Nat) : (Nat → Bool) → Nat → Bool :=
  cascActS (v "dlogBase" + 1) 3 (v "addrBase") 1 (2 * v "w3")

theorem lkOut_target (v : String → Nat) (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
    (f : Nat → Bool) (j : Nat) (hj : j < v "ell" + 1) :
    lkOut v aenv f (v "resBase" + 1 + 3 * j) =
      (xorNN (v "ell" + 1)
        (bitWord (fun k ↦ f (v "resBase" + 1 + 3 * k)) (v "ell" + 1))
        (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1) (v "tOff")
          (bitWord (fun k ↦ f (v "addrBase" + k)) (2 * v "w3"))
          (2 ^ (2 * v "w3")))).testBit j := by
  have hL := HoareLoop3InitCalls.lookup_layout v h
  unfold lkOut HoareLookupConsume.familyLabel
  simp only [Bool.false_eq_true, ite_false]
  exact HoareLookupWriters.label_position _ hL _ _ _ j hj

section chain
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (h : HoareLoop3Layout.Layout v) (aenv : ArrEnv)
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (T : Tables) (hT : T.At c)
  (hold : SProp'.holds gDefs (HoareLoop3TableAgreement.fuel F v) c
    HoareLoop3RecordGuard.loopRow.requires)
include hv h ht hT hold

/-- Copy, lookup and uncopy take the input label to the label whose residue lane holds
`g^(dlog mod 2^(2w3)) mod p`. -/
theorem init_labels (z d q : Nat) (hq : q < v "dim") :
    cpMap v (lkOut v aenv (cpMap v (lab0 v z d))) q =
      labR v (oldN T (v "w3") (v "i") d 0) z d q := by
  have e1 := h.dlog_residue; have e2 := h.dlog_windows; have e3 := h.residue_helper
  have e4 := h.helper_address; have e5 := h.address_product; have e6 := h.product_records
  have e7 := h.outer_count; have e8 := h.window_pos; have e9 := h.product_fit
  have e10 := h.local_before_persistent
  have hloc : v "cb" ≤ HoareLoop3Layout.localEnd v := by
    unfold HoareLoop3Layout.localEnd; omega
  have hpw := Nat.two_pow_pos (2 * v "w3")
  have h2w : 2 * v "w3" ≤ v "W3a" * v "w3" := Nat.mul_le_mul_right _ e7
  have hrec : HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v) ≤ spanN v := by
    show 2 ^ (2 * v "w3") - 2 * v "w3" - 1 ≤ _
    unfold spanN; omega
  have hsC : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" →
      v "dlogBase" + 1 + 3 * i ≠ v "addrBase" + 1 * k := by intro i k hi hk; omega
  have htC : ∀ i k, i < 2 * v "w3" → k < 2 * v "w3" → i ≠ k →
      v "addrBase" + 1 * i ≠ v "addrBase" + 1 * k := by intro i k _ _ hne; omega
  -- the input label
  have l0_addr (t : Nat) (ht' : t < 2 * v "w3") : lab0 v z d (v "addrBase" + t) = false := by
    rw [lab0_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  have l0_ctrl (i : Nat) (hi : i < 2 * v "w3") :
      lab0 v z d (v "dlogBase" + 1 + 3 * i) = d.testBit i := by
    rw [lab0_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1; omega
  have l0_target (j : Nat) (hj : j < v "ell" + 1) :
      lab0 v z d (v "resBase" + 1 + 3 * j) = false := by
    rw [lab0_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  have l0_pp (k : Nat) (hk : k < 2 ^ (2 * v "w3")) : lab0 v z d (v "ppBase" + k) = false := by
    rw [lab0_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  have l0_rec (k : Nat)
      (hk : k < HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v)) :
      lab0 v z d (v "cb" + k) = false := by
    rw [lab0_ite]; simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_self]
  -- after the copy
  set X := cpMap v (lab0 v z d) with hX
  have X_off (q : Nat) (hq' : ∀ i < 2 * v "w3", q ≠ v "addrBase" + 1 * i) :
      X q = lab0 v z d q :=
    FormalRV.QParamSpec.BasisCascade.cascActS_off _ _ _ _ _ _ _ hq'
  have X_addr (t : Nat) (ht' : t < 2 * v "w3") : X (v "addrBase" + t) = d.testBit t := by
    have e := FormalRV.QParamSpec.BasisCascade.cascActS_at (v "dlogBase" + 1) 3 (v "addrBase") 1
      (lab0 v z d) (2 * v "w3") t ht' hsC htC
    rw [Nat.one_mul] at e
    rw [hX, cpMap, e, l0_addr t ht', l0_ctrl t ht', Bool.false_xor]
  have Xpp : ∀ j < 2 ^ (2 * v "w3"), X (v "ppBase" + j) = false := fun j hj ↦ by
    rw [X_off _ (fun i hi ↦ by omega), l0_pp j hj]
  have Xrec : ∀ j < HoareLookupWriters.records (HoareLoop3InitCalls.lookupValues v),
      X (v "cb" + j) = false := fun j hj ↦ by
    rw [X_off _ (fun i hi ↦ by omega), l0_rec j hj]
  -- after the lookup
  set Y := lkOut v aenv X with hY
  have hL := HoareLoop3InitCalls.lookup_layout v h
  have Y_off (q : Nat) (hq' : q < v "dim")
      (hp : q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q)
      (hw : ∀ j < v "ell" + 1, q ≠ v "resBase" + 1 + 3 * j) : Y q = X q :=
    HoareLookupConsume.canonical_output_off _ hL _ X Xpp Xrec q hq' hp hw
  have Y_pp (k : Nat) (hk : k < 2 ^ (2 * v "w3")) : Y (v "ppBase" + k) = false := by
    rw [hY]; unfold lkOut HoareLookupConsume.familyLabel
    simp only [Bool.false_eq_true, ite_false]
    exact HoareLookupWriters.label_pp _ _ _ _ k hk
  have hzero : bitWord (fun k ↦ X (v "resBase" + 1 + 3 * k)) (v "ell" + 1) = 0 := by
    apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (Nat.two_pow_pos _)).mpr
    intro k hk
    rw [X_off _ (fun i hi ↦ by omega), l0_target k hk, Nat.zero_testBit]
  have haddr : bitWord (fun k ↦ X (v "addrBase" + k)) (2 * v "w3") = d % 2 ^ (2 * v "w3") := by
    apply (FormalRV.QParamSpec.Hoare.bitWord_eq_iff _ _ _ (Nat.mod_lt _ hpw)).mpr
    intro k hk
    rw [X_addr k hk, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  have Y_target (j : Nat) (hj : j < v "ell" + 1) :
      Y (v "resBase" + 1 + 3 * j) = (oldN T (v "w3") (v "i") d 0).testBit j := by
    rw [hY, lkOut_target v h aenv X j hj, hzero, haddr,
      HoareLoop3InitValue.table_agreement F c v hv hold (arrAt aenv "Tanf") ht T hT _
        (Nat.mod_lt _ hpw), testBit_xorNN _ _ _ _ hj, Nat.zero_testBit, Bool.false_xor]
    unfold oldN
    rw [zero_add]
  -- the uncopy and the target label
  have hlabR (q : Nat) : labR v (oldN T (v "w3") (v "i") d 0) z d q =
      if v "resBase" + 1 ≤ q ∧ q < v "resBase" + 1 + 3 * (v "ell" + 1) ∧
        (q - (v "resBase" + 1)) % 3 = 0 then
        (oldN T (v "w3") (v "i") d 0).testBit ((q - (v "resBase" + 1)) / 3)
      else lab0 v z d q := writeBits_ite3 _ _ _ _ q
  by_cases hA : ∃ t < 2 * v "w3", q = v "addrBase" + t
  · obtain ⟨t, ht', rfl⟩ := hA
    have e := FormalRV.QParamSpec.BasisCascade.cascActS_at (v "dlogBase" + 1) 3 (v "addrBase") 1
      Y (2 * v "w3") t ht' hsC htC
    rw [Nat.one_mul] at e
    rw [cpMap, e, Y_off _ (by omega) (Or.inl (by omega)) (fun j hj ↦ by omega),
      Y_off _ (by omega) (Or.inl (by omega)) (fun j hj ↦ by omega), X_addr t ht',
      X_off _ (fun i hi ↦ by omega), l0_ctrl t ht', hlabR, ite_eq_right (by omega), l0_addr t ht']
    cases d.testBit t <;> rfl
  push Not at hA
  rw [cpMap, FormalRV.QParamSpec.BasisCascade.cascActS_off _ _ _ _ _ _ _
    (fun i hi ↦ by rw [Nat.one_mul]; exact hA i hi), hlabR]
  by_cases hT : ∃ j < v "ell" + 1, q = v "resBase" + 1 + 3 * j
  · obtain ⟨j, hj, rfl⟩ := hT
    rw [Y_target j hj, ite_eq_left ⟨by omega, by omega, by omega⟩,
      show (v "resBase" + 1 + 3 * j - (v "resBase" + 1)) / 3 = j by omega]
  push Not at hT
  rw [ite_eq_right (by
    rintro ⟨h1, h2, h3⟩
    exact hT ((q - (v "resBase" + 1)) / 3) (by omega) (by omega))]
  by_cases hP : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3")
  · rw [show q = v "ppBase" + (q - v "ppBase") by omega, Y_pp _ (by omega), l0_pp _ (by omega)]
  rw [Y_off q hq (by omega) hT, X_off q (fun i hi ↦ by rw [Nat.one_mul]; exact hA i hi)]

end chain

#verify_clean lkOut_target
#verify_clean init_labels

end FormalRV.Audit.Gidney2025.HoareLoop3Coherent
