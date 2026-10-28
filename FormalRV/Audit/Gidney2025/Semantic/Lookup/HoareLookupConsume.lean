import FormalRV.QParamSpec.Hoare.Coherent.CoherentCells
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Consuming the coherent lookup row on a caller family

This module consumes the actual coherent lookup row on a finite caller family. Fiber amplitudes
(`fiberAmp`) retain interference between repeated labels; `row_on_family` reads the result from the
parsed row's `ensures` column, `row_on_superposition` admits every caller family with fresh product and
record bands through the canonical index `canonical`, and `row_preserves_cells` derives the preserved
cells from the source postcondition, including on its mixed output. The conclusion determines a retained
marginal; no distribution on the lookup's discarded records is inferred from the supplied block.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLookupConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLookupWriters HoareLookupContract
open HoareConstAddConsume (superOf_reindex)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs)
open LookupPP AnfFold

def ampCtx (c : Ctx) (g : Nat → ℂ) : Ctx := { c with amps := ("α", g) :: c.amps }

noncomputable def fiberAmp (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode v (canon i) = m), α i

theorem fiberAmp_encode (v : String → Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices v) (p : Index)
    (hp : p ∈ indices v) :
    fiberAmp v S α canon (encode v p) = ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, encode_injective v _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

noncomputable def familyLabel (fresh : Bool) (v : String → Nat) (tanf : Nat → Nat)
    (p : Index) : Nat → Bool :=
  if fresh then labelIn v p.1 p.2.1 p.2.2 else
    label v p.1 p.2.1 (xorNN (v "W") p.2.2
      (anfFoldN tanf (v "a") (v "W") (v "tOff") p.2.1 (2 ^ v "a")))

theorem member_value (fresh : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : Values c v) (h : Layout v) (tanf : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ)) (p : Index) :
    basisOf gDefs (fuel F v) (context c p) (writer fresh) (fun _ ↦ false) =
      familyLabel fresh v tanf p := by
  cases fresh with
  | false => exact (members_value F c v hv h tanf ht p).2
  | true => exact (members_value F c v hv h tanf ht p).1

theorem prepared_family (fresh : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : Values c v) (h : Layout v) (tanf : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v) :
    PreparedState gDefs (fuel F v) (ampCtx c (fiberAmp v S α canon)) (v "dim")
        { ket := lpFamily (writer fresh) } =
      superOf (v "dim") S α (fun i ↦ familyLabel fresh v tanf (canon i)) := by
  let cc := ampCtx c (fiberAmp v S α canon)
  have hv' : Values cc v := hv
  have ht' : ∀ j, cc.lookupArr "Tanf" j = (tanf j : ℂ) := ht
  rw [family_density _ cc v hv' (writer fresh) (by cases fresh <;> rfl)]
  simp_rw [member_value fresh F cc v hv' h tanf ht']
  rw [superOf_reindex (v "dim") S (indices v) α _ (familyLabel fresh v tanf)
    canon hcan (fun _ _ ↦ rfl)]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  change fiberAmp v S α canon (encode v p) = _
  exact fiberAmp_encode v S α canon hcan p hp

/-- The caller reads the result from the supplied parsed row's ensures column. -/
theorem row_on_family (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices v)
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < recEnd v → q ∈ rs)
    (C : BaseCom (v "dim")) (row : Block gLookupPPReq gDefs (fuel F v) c (v "dim") C) :
    forgetRest (v "dim") rs
        (c_eval C (superOf (v "dim") S α (fun i ↦ familyLabel true v tanf (canon i)))) =
      forgetRest (v "dim") rs
        (superOf (v "dim") S α (fun i ↦ familyLabel false v tanf (canon i))) := by
  let cc := ampCtx c (fiberAmp v S α canon)
  have hv' : Values cc v := hv
  have hrow : BlockAt gLookupPPReq gDefs (fuel F v) cc (v "dim") C := by
    unfold Block at row
    rw [lp_binders] at row
    exact row (fiberAmp v S α canon) (requires_of_layout (fuel F v) cc v hv' h)
  have hin := prepared_family true F c v hv h tanf ht S α canon hcan
  have hout := prepared_family false F c v hv h tanf ht S α canon hcan
  have hA : AssertionHolds gDefs (fuel F v) cc (v "dim") gLookupPPReq.assumes
      (superOf (v "dim") S α (fun i ↦ familyLabel true v tanf (canon i))) := by
    rw [lp_assumes]
    change satisfiesKetStab _ _ _ _ _ _
    apply satisfiesKetStab_of_eq
    exact hin.symm
  have hE := hrow _ hA
  rw [lp_ensures] at hE
  change satisfiesKetStab _ _ _ _ _ _ at hE
  unfold satisfiesKetStab at hE
  change forgetRest (v "dim") _ _ = forgetRest (v "dim") _
    (PreparedState gDefs (fuel F v) cc (v "dim") { ket := lpFamily lpPost }) at hE
  change PreparedState _ _ cc _ { ket := lpFamily lpPost } = _ at hout
  rw [hout] at hE
  let rowRest := restWires (v "dim") (Ket.wires gDefs (fuel F v) cc (lpFamily lpPost))
  have hsub : ∀ q ∈ rowRest, q ∈ rs := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := (post_rest_mem (fuel F v) cc v hv' h q).mp hq
    exact hrs q hlo hhi
  have hfit : ∀ q ∈ rowRest, q < v "dim" := restWires_lt _ _
  rw [← forgetRest_absorb_subset (v "dim") rowRest rs hsub hfit, hE,
    forgetRest_absorb_subset (v "dim") rowRest rs hsub hfit]

/-- The caller's real wires supply the spectator word and both lookup operands. -/
def canonical (v : String → Nat) (f : Nat → Bool) : Index :=
  (bitWord f (v "dim"), bitWord (fun j ↦ f (v "addrBase" + j)) (v "a"),
    bitWord (fun j ↦ f (v "posBase" + v "posStride" * j)) (v "W"))

theorem canonical_mem (v : String → Nat) (f : Nat → Bool) : canonical v f ∈ indices v := by
  rw [mem_indices]
  exact ⟨bitWord_lt _ _, bitWord_lt _ _, bitWord_lt _ _⟩

theorem canonical_label (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (hpp : ∀ j < 2 ^ v "a", f (v "ppBase" + j) = false)
    (hrec : ∀ j < records v, f (v "cb" + j) = false) (q : Nat) (hq : q < v "dim") :
    labelIn v (canonical v f).1 (canonical v f).2.1 (canonical v f).2.2 q = f q := by
  by_cases hr : v "cb" ≤ q ∧ q < recEnd v
  · have hre : recEnd v = v "cb" + records v := rfl
    obtain ⟨j, hj, rfl⟩ : ∃ j < records v, q = v "cb" + j :=
      ⟨q - v "cb", by omega, by omega⟩
    rw [labelIn_rec _ _ _ _ _ hj, hrec j hj]
  rw [labelIn_off _ _ _ _ _ hr]
  by_cases hp : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "a"
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 2 ^ v "a", q = v "ppBase" + j :=
      ⟨q - v "ppBase", by omega, by omega⟩
    rw [label_pp _ _ _ _ _ hj, hpp j hj]
  by_cases hw : ∃ j < v "W", q = v "posBase" + v "posStride" * j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [label_position _ h _ _ _ _ hj]
    exact testBit_bitWord _ _ _ hj
  by_cases ha : ∃ j < v "a", q = v "addrBase" + j
  · obtain ⟨j, hj, rfl⟩ := ha
    rw [label_address _ h _ _ _ _ hj]
    exact testBit_bitWord _ _ _ hj
  rw [label_off _ _ _ _ _ hp (fun j hj he ↦ hw ⟨j, hj, he⟩)
    (fun j hj he ↦ ha ⟨j, hj, he⟩), spect_at _ _ _ hq (by omega)]
  exact testBit_bitWord _ _ _ hq

/-- Every caller family with fresh product and record bands is admitted by the source family. -/
theorem row_on_superposition (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (Fl : ι → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "a", Fl i (v "ppBase" + j) = false)
    (hrec : ∀ i ∈ S, ∀ j < records v, Fl i (v "cb" + j) = false)
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < recEnd v → q ∈ rs)
    (C : BaseCom (v "dim")) (row : Block gLookupPPReq gDefs (fuel F v) c (v "dim") C) :
    forgetRest (v "dim") rs (c_eval C (superOf (v "dim") S α Fl)) =
      forgetRest (v "dim") rs (superOf (v "dim") S α
        (fun i ↦ familyLabel false v tanf (canonical v (Fl i)))) := by
  have hin : superOf (v "dim") S α Fl = superOf (v "dim") S α
      (fun i ↦ familyLabel true v tanf (canonical v (Fl i))) := by
    apply superOf_congr_on
    intro i hi q hq
    exact (canonical_label v h (Fl i) (hpp i hi) (hrec i hi) q hq).symm
  rw [hin]
  exact row_on_family F c v hv h tanf ht S α (fun i ↦ canonical v (Fl i))
    (fun i _ ↦ canonical_mem v (Fl i)) rs hrs C row

#verify_clean fiberAmp_encode
#verify_clean member_value
#verify_clean prepared_family
#verify_clean row_on_family
#verify_clean canonical_mem
#verify_clean canonical_label
#verify_clean row_on_superposition

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

open scoped BigOperators Classical ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareLookupWriters HoareLookupContract
open ResourceProof (gDefs)
open LookupPP AnfFold

/-- The lookup assertion's canonical output retains every unaffected label bit. -/
theorem canonical_output_off (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
    (f : Nat → Bool) (hpp : ∀ j < 2 ^ v "a", f (v "ppBase" + j) = false)
    (hrec : ∀ j < records v, f (v "cb" + j) = false) (q : Nat) (hq : q < v "dim")
    (hp : q < v "ppBase" ∨ v "ppBase" + 2 ^ v "a" ≤ q)
    (hw : ∀ j < v "W", q ≠ v "posBase" + v "posStride" * j) :
    familyLabel false v tanf (canonical v f) q = f q := by
  have he := labelIn_eq_label v h (canonical v f).1 (canonical v f).2.1
    (canonical v f).2.2 (xorNN (v "W") (canonical v f).2.2
      (anfFoldN tanf (v "a") (v "W") (v "tOff") (canonical v f).2.1 (2 ^ v "a")))
    q hp hw
  exact he.symm.trans (canonical_label v h f hpp hrec q hq)

#verify_clean canonical_output_off

/-- Preserved cells follow from the source postcondition, including on its mixed output. -/
theorem row_preserves_cells (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Layout v) (tanf : Nat → Nat) (ht : ∀ j, c.lookupArr "Tanf" j = (tanf j : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hpp : ∀ i ∈ S, ∀ j < 2 ^ v "a", f i (v "ppBase" + j) = false)
    (hrec : ∀ i ∈ S, ∀ j < records v, f i (v "cb" + j) = false)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < v "dim")
    (hf : ∀ i ∈ S, ∀ p ∈ L, f i p.1 = p.2)
    (hoff : ∀ p ∈ L,
      ((p.1 < v "ppBase" ∨ v "ppBase" + 2 ^ v "a" ≤ p.1) ∧
        ∀ j < v "W", p.1 ≠ v "posBase" + v "posStride" * j) ∨
      (v "ppBase" ≤ p.1 ∧ p.1 < v "ppBase" + 2 ^ v "a" ∧ p.2 = false))
    (rs : List Nat) (hrs : ∀ q, v "cb" ≤ q → q < recEnd v → q ∈ rs)
    (hrfit : ∀ q ∈ rs, q < v "dim") (hdis : ∀ p ∈ L, ∀ q ∈ rs, p.1 ≠ q)
    (C : BaseCom (v "dim")) (row : Block gLookupPPReq gDefs (fuel F v) c (v "dim") C) :
    satCells (v "dim") L (c_eval C (superOf (v "dim") S a f)) := by
  have hm := row_on_superposition F c v hv h tanf ht S a f hpp hrec rs hrs C row
  have output (i : I) (hi : i ∈ S) (p : Nat × Bool) (hp : p ∈ L) :
      familyLabel false v tanf (canonical v (f i)) p.1 = p.2 := by
    rcases hoff p hp with ⟨hq, hw⟩ | ⟨hlo, hhi, hb⟩
    · rw [canonical_output_off v h tanf (f i) (hpp i hi) (hrec i hi) p.1 (hL p hp) hq hw]
      exact hf i hi p hp
    · obtain ⟨k, hk, he⟩ : ∃ k < 2 ^ v "a", p.1 = v "ppBase" + k :=
        ⟨p.1 - v "ppBase", by omega, by omega⟩
      rw [hb, he]
      exact HoareLookupWriters.label_pp v _ _ _ k hk
  apply satCells_of_forgetRest L rs hL hrfit hdis _
    (c_eval_psd_preserving C _ (by
      rw [superOf_eq_ket]
      exact Matrix.posSemidef_self_mul_conjTranspose _))
  change satCells (v "dim") L (forgetRest (v "dim") rs _)
  rw [hm]
  apply satCells_forgetRest L rs hdis
  unfold superOf
  apply satCells_sum
  intro i hi
  apply satCells_sum
  intro j hj
  exact satCells_smul _ (satCells_outerOf L hL _ _ (output i hi) (output j hj))

#verify_clean row_preserves_cells

end

end FormalRV.Audit.Gidney2025.HoareLookupConsume
