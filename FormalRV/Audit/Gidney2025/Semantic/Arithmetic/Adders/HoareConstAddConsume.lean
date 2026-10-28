import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent

/-!
# Constant-adder row on a parent's superposition

This module reads the placed constant-adder rows on a parent's superposition. It re-indexes a superposition
so that the amplitudes of a fiber add (`superOf_reindex`, `superOf_congr_amp`), defines the fiber amplitude
`fiberAmp`, shows that the leaf's family at that amplitude is the parent's superposition (`amplitude_fiber`,
`prepared_input`, `prepared_output`), applies the placed row to it (`row_on_superposition`), and states the
clauses on the row constants and what the placed body avoids (`placed_const`, `placed_masked`). The caller
proofs that used a callee body or callee-body locality are not in this module; their composition is to be
rebuilt through the parsed pre/postconditions.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareConstAddConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (restWires_lt)
open ResourceProof (gDefs)
open HoarePrepCallCells (prepGate)
open HoareConstAddCoherent

/-! ## §1 Re-indexing a superposition: the amplitudes of a fiber add -/

theorem superOf_reindex {ι κ : Type} [DecidableEq κ] (dim : Nat) (S : Finset ι) (T : Finset κ)
    (α : ι → ℂ) (F : ι → Nat → Bool) (G : κ → Nat → Bool) (canon : ι → κ)
    (hmap : ∀ i ∈ S, canon i ∈ T) (hlab : ∀ i ∈ S, G (canon i) = F i) :
    superOf dim S α F =
      superOf dim T (fun p ↦ ∑ i ∈ S.filter (fun i ↦ canon i = p), α i) G := by
  have hv : ∑ x ∈ S, α x • f_to_vec dim (F x) =
      ∑ p ∈ T, (∑ i ∈ S.filter (fun i ↦ canon i = p), α i) • f_to_vec dim (G p) := by
    simp_rw [Finset.sum_smul]
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i ↦ α i • f_to_vec dim (F i))]
    refine Finset.sum_congr rfl (fun p _ ↦ Finset.sum_congr rfl (fun i hi ↦ ?_))
    rw [Finset.mem_filter] at hi
    rw [← hi.2, hlab i hi.1]
  rw [superOf_eq_ket, superOf_eq_ket, hv]

theorem superOf_congr_amp {ι : Type} (dim : Nat) (S : Finset ι) (α β : ι → ℂ)
    (F : ι → Nat → Bool) (h : ∀ i ∈ S, α i = β i) : superOf dim S α F = superOf dim S β F := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

/-! ## §2 The fiber amplitude -/

/-- the parent's amplitudes summed over the members carried to one leaf index -/
noncomputable def fiberAmp (masked : Bool) (dim : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) : ℕ → ℂ :=
  fun m ↦ ∑ i ∈ S.filter (fun i ↦ encode masked dim (canon i) = m), α i

theorem fiberAmp_encode (masked : Bool) (dim W : Nat) {ι : Type} (S : Finset ι) (α : ι → ℂ)
    (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices masked dim W) (p : Index)
    (hp : p ∈ indices masked dim W) :
    fiberAmp masked dim S α canon (encode masked dim p) =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  unfold fiberAmp
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, he⟩; exact ⟨hi, encode_injective masked dim W _ _ (hcan i hi) hp he⟩
  · rintro ⟨hi, he⟩; exact ⟨hi, by rw [he]⟩

theorem amplitude_fiber (masked : Bool) (c : Ctx) (dim W : Nat) {ι : Type} (S : Finset ι)
    (α : ι → ℂ) (canon : ι → Index) (hcan : ∀ i ∈ S, canon i ∈ indices masked dim W)
    (p : Index) (hp : p ∈ indices masked dim W) :
    amplitude masked (ampCtx c (fiberAmp masked dim S α canon)) dim p =
      ∑ i ∈ S.filter (fun i ↦ canon i = p), α i := by
  have : amplitude masked (ampCtx c (fiberAmp masked dim S α canon)) dim p =
      fiberAmp masked dim S α canon (encode masked dim p) := by
    simp [amplitude, ampCtx, Ctx.lookupAmp]
  rw [this, fiberAmp_encode masked dim W S α canon hcan p hp]

/-! ## §3 The leaf's family at the fiber amplitude is the parent's superposition -/

theorem prepared_input (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices masked dim W) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, Fl i = labIn masked off W cb flag (canon i).1 (canon i).2.1 (canon i).2.2) :
    PreparedState gDefs F (ampCtx c (fiberAmp masked dim S α canon)) dim
      { ket := family masked (input masked) } = superOf dim S α Fl := by
  set g := fiberAmp masked dim S α canon with hg
  have hvc := values_amps c dim off W cb d flag hv g
  rw [family_density masked F (ampCtx c g) dim off W cb d flag hvc (input masked)
    (by cases masked <;> rfl)]
  rw [superOf_reindex dim S (indices masked dim W) α Fl
    (fun p ↦ basisOf gDefs F (contextI masked (ampCtx c g) p) (input masked) (fun _ ↦ false))
    canon hcan (fun i hi ↦ ?_)]
  · exact superOf_congr_amp dim _ _ _ _ (fun p hp ↦ amplitude_fiber masked c dim W S α canon
      hcan p hp)
  · have hp := hcan i hi
    rw [mem_indices] at hp
    dsimp only
    rw [input_basis masked F _ dim off W cb d flag
      (contextI_values masked (ampCtx c g) dim off W cb d flag hvc (canon i)) h _ _ _
      (contextI_z _ _ _) (contextI_x _ _ _) (fun hm ↦ by subst hm; exact contextI_s _ _) hp.1,
      hF i hi]

theorem prepared_output (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices masked dim W) :
    PreparedState gDefs F (ampCtx c (fiberAmp masked dim S α canon)) dim
      { ket := family masked (output masked) } =
      superOf dim S α (fun i ↦
        labOut masked off W cb flag d (canon i).1 (canon i).2.1 (canon i).2.2) := by
  set g := fiberAmp masked dim S α canon with hg
  have hvc := values_amps c dim off W cb d flag hv g
  rw [family_density masked F (ampCtx c g) dim off W cb d flag hvc (output masked)
    (by cases masked <;> rfl)]
  rw [superOf_reindex dim S (indices masked dim W) α _
    (fun p ↦ basisOf gDefs F (contextI masked (ampCtx c g) p) (output masked) (fun _ ↦ false))
    canon hcan (fun i hi ↦ ?_)]
  · exact superOf_congr_amp dim _ _ _ _ (fun p hp ↦ amplitude_fiber masked c dim W S α canon
      hcan p hp)
  · have hp := hcan i hi
    rw [mem_indices] at hp
    dsimp only
    rw [output_basis masked F _ dim off W cb d flag
      (contextI_values masked (ampCtx c g) dim off W cb d flag hvc (canon i)) h _ _ _
      (contextI_z _ _ _) (contextI_x _ _ _) (fun hm ↦ by subst hm; exact contextI_s _ _) hp.1]

/-! ## §4 The placed row on a parent's superposition -/

/-- the row's clause at the fiber amplitude reads the parent's state after the call off the
row's `ensures`; the conclusion forgets any list `rs` containing the leaf's record band -/
theorem row_on_superposition (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices masked dim W) (Fl : ι → Nat → Bool)
    (hF : ∀ i ∈ S, Fl i = labIn masked off W cb flag (canon i).1 (canon i).2.1 (canon i).2.2)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + (W - 1) → w ∈ rs)
    (C : BaseCom dim)
    (hB : underBinders gDefs F (row masked).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row masked).requires → BlockAt (row masked) gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C (superOf dim S α Fl)) =
      forgetRest dim rs (superOf dim S α (fun i ↦
        labOut masked off W cb flag d (canon i).1 (canon i).2.1 (canon i).2.2)) := by
  set g := fiberAmp masked dim S α canon with hg
  set cc : Ctx := ampCtx c g with hcc
  have hvc : Values cc dim off W cb d flag := values_amps c dim off W cb d flag hv g
  have hBA : BlockAt (row masked) gDefs F cc dim C := by
    rw [binders_shape] at hB
    simp only [List.tail_cons, underBinders] at hB
    exact hB g (requires_of_layout masked F cc dim off W cb d flag hvc h)
  have hin := prepared_input masked F c dim off W cb d flag hv h S α canon hcan Fl hF
  have hout := prepared_output masked F c dim off W cb d flag hv h S α canon hcan
  have hA : AssertionHolds gDefs F cc dim (row masked).assumes (superOf dim S α Fl) := by
    rw [(source_fields masked).1]
    show satisfiesKetStab gDefs F cc dim (family masked (input masked)) _
    unfold satisfiesKetStab
    rw [input_names_all masked F cc dim off W cb d flag hvc h, ← hin]
    rfl
  have hE := hBA _ hA
  rw [(source_fields masked).2] at hE
  change satisfiesKetStab gDefs F cc dim (family masked (output masked)) _ at hE
  unfold satisfiesKetStab at hE
  change forgetRest dim _ _ = forgetRest dim _
    (PreparedState gDefs F cc dim { ket := family masked (output masked) }) at hE
  rw [hout] at hE
  set rsRow := restWires dim (Ket.wires gDefs F cc (family masked (output masked))) with hrow
  have hsub : ∀ w ∈ rsRow, w ∈ rs := fun w hw ↦ by
    obtain ⟨h1, h2⟩ := rest_is_record masked F cc dim off W cb d flag hvc h w hw
    exact hrs w h1 h2
  have hfit : ∀ w ∈ rsRow, w < dim := restWires_lt _ _
  rw [← forgetRest_absorb_subset dim rsRow rs hsub hfit, hE,
    forgetRest_absorb_subset dim rsRow rs hsub hfit]

/-! ## §5 The clauses on the row constants, and what the placed body avoids -/

/-- the constant adder's clause at its placement, on the bound row constant -/
theorem placed_const (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) :
    underBinders gDefs F constRow.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc constRow.requires →
        BlockAt constRow gDefs F cc dim (commandAt false dim off W cb d flag)) :=
  placed false F c dim off W cb d flag hv

/-- the conditional adder's clause at its placement, on the bound row constant -/
theorem placed_masked (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) :
    underBinders gDefs F maskedRow.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc maskedRow.requires →
        BlockAt maskedRow gDefs F cc dim (commandAt true dim off W cb d flag)) :=
  placed true F c dim off W cb d flag hv


#verify_clean superOf_reindex
#verify_clean prepared_input
#verify_clean prepared_output
#verify_clean row_on_superposition
#verify_clean placed_const
#verify_clean placed_masked

end FormalRV.Audit.Gidney2025.HoareConstAddConsume
