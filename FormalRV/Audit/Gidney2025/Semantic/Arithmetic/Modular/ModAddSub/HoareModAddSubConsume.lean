import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubCoherent
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Placed subtraction row on a finite caller superposition

This module consumes the placed arithmetic leaf's coherent row on a finite caller superposition, using the
source family at fiber amplitudes (`fiberAmp`, `sourceWriter`, `familyLabel`, `prepared_family`,
`row_on_family`, `canonical`, `row_on_superposition`). Only the promised marginal is retained: it asserts no
record distribution and does not invoke the lowered arithmetic channel theorem.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddSubConsume

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareModAddSubCoherent
open HoareConstAddConsume (superOf_reindex)
open HoareCascadeConsume (superOf_congr_on)
open ResourceProof (gDefs)

noncomputable def fiberAmp (dim bits : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) : Nat → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode dim bits (canon i) = m), α i

theorem fiberAmp_encode (dim bits : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices dim bits) (p : Index)
    (hp : p ∈ indices dim bits) :
    fiberAmp dim bits S α canon (encode dim bits p) =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨hi, encode_injective dim bits _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩
    exact ⟨hi, by rw [he]⟩

def sourceWriter (fresh : Bool) : Writer := if fresh then input else output

def familyLabel (fresh : Bool) (off bits cb : Nat) (p : Index) : Nat → Bool :=
  if fresh then labIn off (bits + 1) cb p.1 p.2.1 p.2.2
  else labOut off (bits + 1) cb p.1 p.2.1 p.2.2

theorem member_value (fresh : Bool) (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    (p : Index) (hp : p ∈ indices dim bits) :
    basisOf gDefs F (contextI c p) (sourceWriter fresh) (fun _ ↦ false) =
      familyLabel fresh off bits cb p := by
  have hv' := contextI_values c dim off bits cb hv p
  have hz := (mem_indices dim bits p).mp hp
  cases fresh with
  | false =>
      exact output_basis F _ dim off bits cb hv' h _ _ _
        (contextI_z c p) (contextI_a c p) (contextI_b c p) hz.1
  | true =>
      exact input_basis F _ dim off bits cb hv' h _ _ _
        (contextI_z c p) (contextI_a c p) (contextI_b c p) hz.1

theorem prepared_family (fresh : Bool) (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices dim bits) :
    PreparedState gDefs F (ampCtx c (fiberAmp dim bits S α canon)) dim
        { ket := family (sourceWriter fresh) } =
      superOf dim S α (fun i ↦ familyLabel fresh off bits cb (canon i)) := by
  let cc := ampCtx c (fiberAmp dim bits S α canon)
  have hv' : Values cc dim off bits cb := values_amps c dim off bits cb hv _
  rw [family_density F cc dim off bits cb hv' (sourceWriter fresh)
    (by cases fresh <;> rfl)]
  rw [superOf_reindex dim S (indices dim bits) α _
    (fun p ↦ basisOf gDefs F (contextI cc p) (sourceWriter fresh) (fun _ ↦ false)) canon hcan
    (fun i hi ↦ member_value fresh F cc dim off bits cb hv' h _ (hcan i hi))]
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro p hp
  change fiberAmp dim bits S α canon (encode dim bits p) = _
  exact fiberAmp_encode dim bits S α canon hcan p hp

theorem row_on_family (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices dim bits)
    (rs : List Nat) (hrs : ∀ q, cb ≤ q → q < cb + bits → q ∈ rs) (C : BaseCom dim)
    (callee : underBinders gDefs F row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc row.requires → BlockAt row gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C (superOf dim S α
      (fun i ↦ familyLabel true off bits cb (canon i)))) =
      forgetRest dim rs (superOf dim S α (fun i ↦ familyLabel false off bits cb (canon i))) := by
  let cc := ampCtx c (fiberAmp dim bits S α canon)
  have hv' : Values cc dim off bits cb := values_amps c dim off bits cb hv _
  have hrow : BlockAt row gDefs F cc dim C := by
    rw [binders_shape] at callee
    exact callee (fiberAmp dim bits S α canon) (requires_of_layout F cc dim off bits cb hv' h)
  have hin := prepared_family true F c dim off bits cb hv h S α canon hcan
  have hout := prepared_family false F c dim off bits cb hv h S α canon hcan
  have hA : AssertionHolds gDefs F cc dim row.assumes
      (superOf dim S α (fun i ↦ familyLabel true off bits cb (canon i))) := by
    rw [source_fields.1]
    change satisfiesKetStab _ _ _ _ _ _
    exact satisfiesKetStab_of_eq _ _ _ _ _ _ hin.symm
  have hE := hrow _ hA
  rw [source_fields.2] at hE
  change satisfiesKetStab _ _ _ _ _ _ at hE
  unfold satisfiesKetStab at hE
  change forgetRest dim _ _ = forgetRest dim _
    (PreparedState gDefs F cc dim { ket := family output }) at hE
  change PreparedState _ _ cc _ { ket := family output } = _ at hout
  rw [hout] at hE
  let rowRest := restWires dim (Ket.wires gDefs F cc (family output))
  have hsub : ∀ q ∈ rowRest, q ∈ rs := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := rest_is_record F cc dim off bits cb hv' h q hq
    exact hrs q hlo hhi
  have hfit : ∀ q ∈ rowRest, q < dim := restWires_lt _ _
  rw [← forgetRest_absorb_subset dim rowRest rs hsub hfit, hE,
    forgetRest_absorb_subset dim rowRest rs hsub hfit]

def canonical (dim off bits : Nat) (f : Nat → Bool) : Index :=
  (bitWord f dim, bitWord (fun i ↦ f (off + 3 * i)) (bits + 1),
    bitWord (fun i ↦ f (off + (3 * i + 1))) (bits + 1))

theorem canonical_mem (dim off bits : Nat) (f : Nat → Bool) :
    canonical dim off bits f ∈ indices dim bits := by
  rw [mem_indices]
  exact ⟨bitWord_lt _ _, bitWord_lt _ _, bitWord_lt _ _⟩

theorem canonical_label (dim off bits cb : Nat) (f : Nat → Bool)
    (hclean : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (hrec : ∀ i < bits, f (cb + i) = false) (q : Nat) (hq : q < dim) :
    familyLabel true off bits cb (canonical dim off bits f) q = f q :=
  (labIn_of_facts dim off bits cb _ _ f
    (fun i hi ↦ (testBit_bitWord (fun j ↦ f (off + 3 * j)) (bits + 1) i hi).symm)
    (fun i hi ↦ (testBit_bitWord (fun j ↦ f (off + (3 * j + 1))) (bits + 1) i hi).symm)
    hclean hrec q hq).symm

theorem row_on_superposition (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (Fl : ι → Nat → Bool)
    (hclean : ∀ x ∈ S, ∀ i < bits + 1, Fl x (off + (3 * i + 2)) = false)
    (hrec : ∀ x ∈ S, ∀ i < bits, Fl x (cb + i) = false)
    (rs : List Nat) (hrs : ∀ q, cb ≤ q → q < cb + bits → q ∈ rs) (C : BaseCom dim)
    (callee : underBinders gDefs F row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc row.requires → BlockAt row gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C (superOf dim S α Fl)) =
      forgetRest dim rs (superOf dim S α
        (fun x ↦ familyLabel false off bits cb (canonical dim off bits (Fl x)))) := by
  have hin : superOf dim S α Fl = superOf dim S α
      (fun x ↦ familyLabel true off bits cb (canonical dim off bits (Fl x))) := by
    apply superOf_congr_on
    intro x hx q hq
    exact (canonical_label dim off bits cb (Fl x) (hclean x hx) (hrec x hx) q hq).symm
  rw [hin]
  exact row_on_family F c dim off bits cb hv h S α (fun x ↦ canonical dim off bits (Fl x))
    (fun x _ ↦ canonical_mem dim off bits (Fl x)) rs hrs C callee

#verify_clean fiberAmp_encode
#verify_clean member_value
#verify_clean prepared_family
#verify_clean row_on_family
#verify_clean canonical_mem
#verify_clean canonical_label
#verify_clean row_on_superposition

end FormalRV.Audit.Gidney2025.HoareModAddSubConsume
