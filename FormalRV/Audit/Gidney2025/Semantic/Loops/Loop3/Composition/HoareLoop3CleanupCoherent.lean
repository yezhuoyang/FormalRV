import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapSpectatorChain
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3RoundHandoff
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphCaller
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSemantic
import FormalRV.QParamSpec.Hoare.Record.RecordPackedSelection

/-!
# Coherent swap and readout cleanup of the third loop

This module proves the coherent swap and readout cleanup through the existing Hoare assertions, in several
namespaces. `HoareLoop3CleanupLabels` defines the swapped and cleaned labels; `HoareLoop3CleanupChannel`
composes the existing swap implementation with the actual readout assertion (`from_rows`, `parsed`);
`HoareLoop3CleanupSelection` shows that the exact cleanup Hoare row supplies all conditional branches with
arbitrary incoming weights (`conditional_of_row`, `weighted_conditional`); `HoareLoop3CleanupFrame` keeps
previous scratch in the full state (`weighted_marginal`); and `HoareLoop3CleanupScope` transports the ghost
admission boundary (`from_row`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CleanupLabels

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (Layout localEnd)
open HoareLoop3RoundCalls (swapValues recordBase record_geometry swap_geometry)
open HoareSwapSpectatorChain (action action_output action_left action_right action_off output)
open HoareXReadoutInstrument (branch branch_data branch_record branch_off)
open HoareLoop3InnerState (inner)
open HoareLoop3RoundState (boundary boundary_mem common common_outside future_after)
open HoareLoop3InitState (exponent residue)
open HoareLoop1CopyCells (wordCells)

def readValues (v : String → Nat) (j : Nat) : String → Nat
  | "W" => v "ell" + 1
  | "base" => v "helpBase" + 1
  | "stride" => 3
  | "cb" => recordBase v j
  | s => v s

def swapped (v : String → Nat) (f : Nat → Bool) : Nat → Bool := output (swapValues v) f

def cleaned (v : String → Nat) (j m : Nat) (f : Nat → Bool) : Nat → Bool :=
  branch (v "helpBase" + 1) 3 (recordBase v j) (v "ell" + 1) m (swapped v f)

noncomputable def retainedExponent (v : String → Nat) (z : Nat) : Nat :=
  bitWord (fun k ↦ z.testBit (v "dlogBase" + 1 + 3 * k)) (v "D")

theorem read_geometry (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") : HoareReadoutContracts.Geometry (readValues v j) := by
  have hg := record_geometry v h j hj0 hj
  have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  have hf := hg.2.trans (h.local_fit.trans h.records_fit)
  refine ⟨by change 0 < 3; decide, ?_, hf, ?_⟩
  · intro k hk
    change k < v "ell" + 1 at hk
    change v "helpBase" + 1 + 3 * k < v "dim"
    omega
  · intro k t hk ht
    change k < v "ell" + 1 at hk
    change v "helpBase" + 1 + 3 * k ≠ recordBase v j + t
    omega

theorem swapped_off (v : String → Nat) (h : Layout v) (f : Nat → Bool) (q : Nat)
    (ha : ∀ k < v "ell" + 1, q ≠ v "resBase" + 1 + 3 * k)
    (hb : ∀ k < v "ell" + 1, q ≠ v "helpBase" + 1 + 3 * k) :
    swapped v f q = f q := by
  rw [swapped, ← action_output _ (swap_geometry v h)]
  exact action_off _ f q ha hb

theorem swapped_helper (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (k : Nat) (hk : k < v "ell" + 1) :
    swapped v f (v "helpBase" + 1 + 3 * k) = f (v "resBase" + 1 + 3 * k) := by
  rw [swapped, ← action_output _ (swap_geometry v h)]
  exact action_right _ (swap_geometry v h) f k hk

theorem swapped_exponent (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (k : Nat) (hk : k < v "D") :
    swapped v f (v "dlogBase" + 1 + 3 * k) = f (v "dlogBase" + 1 + 3 * k) := by
  have hd := h.dlog_residue; have hr := h.residue_helper
  apply swapped_off v h f <;> intro t ht <;> omega

theorem swapped_record (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (f : Nat → Bool) (k : Nat) :
    swapped v f (recordBase v j + k) = f (recordBase v j + k) := by
  have hg := (record_geometry v h j hj0 hj).1
  have hr := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  apply swapped_off v h f <;> intro t ht <;> omega

theorem canonical_exponent (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (f : Nat → Bool) (x : Nat)
    (hx : x < 2 ^ v "D")
    (he : ∀ k < v "D", f (v "dlogBase" + 1 + 3 * k) = x.testBit k) :
    retainedExponent v (ReadoutGraphCaller.canonical (readValues v j) (swapped v f)) = x := by
  apply (bitWord_eq_iff _ _ _ hx).mpr
  intro k hk
  have hd := h.dlog_residue; have hr := h.residue_helper
  have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  have hg := record_geometry v h j hj0 hj
  have hf := hg.2.trans (h.local_fit.trans h.records_fit)
  rw [ReadoutGraphCaller.canonical, testBit_bitWord _ _ _ (by
    change v "dlogBase" + 1 + 3 * k < v "dim"; omega)]
  rw [branch_off _ _ _ _ _ _ _ (by
    intro t ht
    change v "dlogBase" + 1 + 3 * k ≠ v "helpBase" + 1 + 3 * t
    omega) (by
    intro t ht
    change v "dlogBase" + 1 + 3 * k ≠ recordBase v j + t
    omega), swapped_exponent v h f k hk, he k hk]

theorem graph_word (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (f : Nat → Bool) (x : Nat) (old : Nat → Nat)
    (hx : x < 2 ^ v "D")
    (he : ∀ k < v "D", f (v "dlogBase" + 1 + 3 * k) = x.testBit k)
    (hr : ∀ k < v "ell" + 1, f (v "resBase" + 1 + 3 * k) = (old x).testBit k) :
    ∀ k < v "ell" + 1, swapped v f (v "helpBase" + 1 + 3 * k) =
      (old (retainedExponent v
        (ReadoutGraphCaller.canonical (readValues v j) (swapped v f)))).testBit k := by
  intro k hk
  rw [canonical_exponent v h j hj0 hj f x hx he, swapped_helper v h f k hk, hr k hk]

theorem inner_bands (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (f : Nat → Bool) (x r b : Nat)
    (hf : ∀ p ∈ inner v j (v "W3b") x r b, f p.1 = p.2) :
    (∀ k < v "D", f (v "dlogBase" + 1 + 3 * k) = x.testBit k) ∧
    (∀ k < v "ell" + 1, f (v "resBase" + 1 + 3 * k) = r.testBit k) ∧
    (∀ k < v "ell" + 1, f (recordBase v j + k) = false) := by
  have hb : ∀ p ∈ boundary v j (v "W3b") x r b, f p.1 = p.2 :=
    fun p hp ↦ hf p ((boundary_mem v j (v "W3b") x r b p).mpr hp)
  have hg := record_geometry v h j hj0 hj
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    apply hb (v "dlogBase" + 1 + 3 * k, x.testBit k)
    simp only [boundary, common, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))))
  · intro k hk
    apply hb (v "resBase" + 1 + 3 * k, r.testBit k)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))
  · intro k hk
    apply hb (recordBase v j + k, false)
    apply List.mem_append_right
    apply List.mem_append_left
    rw [HoareLoop3InitFrame.mem_zeros]
    exact ⟨by change recordBase v j ≤ recordBase v j + k; omega, by dsimp; omega, rfl⟩

#verify_clean read_geometry
#verify_clean swapped_off
#verify_clean swapped_helper
#verify_clean swapped_exponent
#verify_clean swapped_record
#verify_clean canonical_exponent
#verify_clean graph_word
#verify_clean inner_bands

end FormalRV.Audit.Gidney2025.HoareLoop3CleanupLabels

namespace FormalRV.Audit.Gidney2025.HoareLoop3CleanupChannel

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout)
open HoareLoop3RoundCalls (swapValues recordBase record_geometry swap_geometry command)
open HoareLoop3InnerState (inner)
open HoareLoop3CleanupLabels
open HoareXReadoutInstrument (phase)
open HoareXReadoutBranches (familyState)

noncomputable def result {I : Type} (v : String → Nat) (j : Nat) (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat) :=
  ∑ m : Fin (2 ^ (v "ell" + 1)), (1 / 2 : ℂ) ^ (v "ell" + 1) •
    superOf (v "dim") S
      (fun i ↦ a i * ReadoutGraphFamily.sign (v "ell" + 1) m.val (old (x i)))
      (fun i ↦ cleaned v j m.val (f i))

theorem readout_from_rows (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a")
    (hc : ReadoutGraphAssertions.Values c (readValues v j))
    (htop : c.recBase = v "top") (ht : v "top" ≤ v "cb")
    (rows : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2) c
      (v "dim") (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
        (recordBase v j) (v "ell" + 1)))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (x : I → Nat) (old : Nat → Nat) (b : I → Nat)
    (hx : ∀ i ∈ S, x i < 2 ^ v "D")
    (hf : ∀ i ∈ S, ∀ p ∈ inner v j (v "W3b") (x i) (old (x i)) (b i), f i p.1 = p.2) :
    c_eval (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
      (recordBase v j) (v "ell" + 1))
      (superOf (v "dim") S a (fun i ↦ swapped v (f i))) = result v j S a f x old := by
  have bands := fun i hi ↦ inner_bands v h j hj0 hj (f i) (x i) (old (x i)) (b i) (hf i hi)
  have channel := ReadoutGraphCaller.row_on_graph F c (readValues v j) hc htop
    (read_geometry v h j hj0 hj) (ht.trans (record_geometry v h j hj0 hj).1) _ rows
    S a (fun i ↦ swapped v (f i)) (fun z ↦ old (retainedExponent v z))
    (fun i hi k hk ↦ (swapped_record v h j hj0 hj (f i) k).trans ((bands i hi).2.2 k hk))
    (fun i hi ↦ graph_word v h j hj0 hj (f i) (x i) old (hx i hi)
      (bands i hi).1 (bands i hi).2.1)
  change c_eval (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
    (recordBase v j) (v "ell" + 1)) (superOf (v "dim") S a (fun i ↦ swapped v (f i))) =
      ∑ m : Fin (2 ^ (v "ell" + 1)), (1 / 2 : ℂ) ^ (v "ell" + 1) •
        familyState (v "dim") (v "helpBase" + 1) 3 (recordBase v j) (v "ell" + 1)
          S a (fun i ↦ swapped v (f i)) m at channel
  rw [channel]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  unfold familyState
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro i hi
  congr 1
  apply ReadoutGraphPhase.phase_word
  intro k hk
  exact (swapped_helper v h (f i) k hk).trans ((bands i hi).2.1 k hk)

/-- Compose the existing swap implementation with the actual readout assertion. -/
theorem from_rows (F : Nat) (readCtx : Ctx)
    (v : String → Nat) (h : Layout v) (j : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a")
    (hc : ReadoutGraphAssertions.Values readCtx (readValues v j))
    (htop : readCtx.recBase = v "top") (ht : v "top" ≤ v "cb")
    (readoutRows : SourceRow ReadoutGraphSourceCheck.row ReadoutGraphValues.defs (F + 2)
      readCtx (v "dim") (HoareReadoutContracts.mxChain (v "dim") (v "helpBase" + 1) 3
        (recordBase v j) (v "ell" + 1)))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (x : I → Nat) (old : Nat → Nat) (b : I → Nat)
    (hx : ∀ i ∈ S, x i < 2 ^ v "D")
    (hf : ∀ i ∈ S, ∀ p ∈ inner v j (v "W3b") (x i) (old (x i)) (b i), f i p.1 = p.2) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ rho = result v j S a f x old) := by
  have swap := HoareSwapSpectatorChain.from_rows F readCtx (swapValues v)
    (swap_geometry v h) S a f
    (HoareCascadeContract.block F readCtx (HoareSwapContracts.forward (swapValues v)))
    (HoareCascadeContract.block F readCtx (HoareSwapContracts.reverse (swapValues v)))
    (HoareCascadeContract.block F readCtx (HoareSwapContracts.forward (swapValues v)))
  have readout := readout_from_rows F readCtx v h j hj0 hj hc htop ht readoutRows
    S a f x old b hx hf
  exact Triple.seq swap (Triple.exactState readout)

/-- The parsed cleanup uses existing source proofs, with no assumed callee implementation. -/
theorem parsed (G F : Nat) (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (readCtx : Ctx)
    (v : String → Nat) (h : Layout v) (j : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a")
    (hc : ReadoutGraphAssertions.Values readCtx (readValues v j))
    (htop : readCtx.recBase = v "top") (ht : v "top" ≤ v "cb")
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (x : I → Nat) (old : Nat → Nat) (b : I → Nat)
    (hx : ∀ i ∈ S, x i < 2 ^ v "D")
    (hf : ∀ i ∈ S, ∀ p ∈ inner v j (v "W3b") (x i) (old (x i)) (b i), f i p.1 = p.2) :
    (elabAt ResourceProof.gGadgets aenv (G + 7) (HoareLoop3InnerInvariant.outerEnv v j)
      HoareLoop3RoundCalls.statement).toBaseCom aenv (v "dim")
        (HoareLoop3InnerInvariant.outerEnv v j) 0 = some (command v j) ∧
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ rho = result v j S a f x old) := by
  refine ⟨HoareLoop3RoundCalls.lower G v j aenv, ?_⟩
  exact from_rows F readCtx v h j hj0 hj hc htop ht
    (ReadoutGraphSemantic.state_rows F readCtx (readValues v j) hc htop)
    S a f x old b hx hf

#verify_clean readout_from_rows
#verify_clean from_rows
#verify_clean parsed

end FormalRV.Audit.Gidney2025.HoareLoop3CleanupChannel

namespace FormalRV.Audit.Gidney2025.HoareLoop3CleanupHandoff

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3Layout (Layout)
open HoareLoop3RoundCalls (swapValues recordBase record_geometry swap_geometry)
open HoareSwapSpectatorChain (action_output action_left)
open HoareLoop3CleanupLabels
open HoareLoop3InnerState (inner)
open HoareLoop3RoundState (boundary boundary_mem common_outside future_after)
open HoareXReadoutInstrument (branch branch_data branch_record branch_off)

theorem swapped_after (v : String → Nat) (h : Layout v) (f : Nat → Bool)
    (q : Nat) (hq : v "cb" ≤ q) : swapped v f q = f q := by
  have hr := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  apply swapped_off v h f <;> intro k hk <;> omega

theorem swapped_boundary (v : String → Nat) (h : Layout v) (j k x r b : Nat)
    (f : Nat → Bool) (hf : ∀ p ∈ inner v j k x r b, f p.1 = p.2) :
    ∀ p ∈ boundary v j k x b r, swapped v f p.1 = p.2 := by
  have hb : ∀ p ∈ boundary v j k x r b, f p.1 = p.2 :=
    fun p hp ↦ hf p ((boundary_mem v j k x r b p).mpr hp)
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · have ho := common_outside v h x p hp
        rw [swapped_off v h f p.1 (fun i hi ↦ (ho.2 i hi).1)
          (fun i hi ↦ (ho.2 i hi).2)]
        exact hb p (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hp)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        have hi := List.mem_range.mp hi
        change swapped v f (v "resBase" + 1 + 3 * i) = b.testBit i
        rw [swapped, ← action_output _ (swap_geometry v h)]
        change HoareSwapSpectatorChain.action (swapValues v) f
          (swapValues v "aBase" + swapValues v "aStride" * i) = _
        rw [action_left (swapValues v) (swap_geometry v h) f i hi]
        exact hb _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi := List.mem_range.mp hi
      change swapped v f (v "helpBase" + 1 + 3 * i) = r.testBit i
      rw [swapped_helper v h f i hi]
      exact hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))))
  · rw [swapped_after v h f p.1 (future_after v h j k p hp)]
    exact hb p (List.mem_append_right _ hp)

theorem cleaned_record (v : String → Nat) (j m k : Nat) (hk : k < v "ell" + 1)
    (f : Nat → Bool) : cleaned v j m f (recordBase v j + k) = m.testBit k :=
  branch_record _ _ _ _ _ _ k hk

theorem cleaned_helper (v : String → Nat) (h : Layout v) (j m k : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "ell" + 1) (f : Nat → Bool) :
    cleaned v j m f (v "helpBase" + 1 + 3 * k) = false :=
  branch_data _ _ _ _ _ _ (by change 0 < 3; decide)
    (read_geometry v h j hj0 hj).separated k hk

theorem cleaned_inner (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (x r b m : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ inner v j (v "W3b") x r b, f p.1 = p.2) :
    ∀ p ∈ inner v (j + 1) 0 x b 0, cleaned v j m f p.1 = p.2 := by
  have hb := swapped_boundary v h j (v "W3b") x r b f hf
  have hg := record_geometry v h j hj0 hj
  have hr := h.residue_helper; have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  intro p hin
  have hin := (boundary_mem v (j + 1) 0 x b 0 p).mp hin
  rcases List.mem_append.mp hin with hin | hin
  · rcases List.mem_append.mp hin with hin | hin
    · rcases List.mem_append.mp hin with hin | hin
      · have ho := common_outside v h x p hin
        rw [cleaned, branch_off _ _ _ _ _ _ _ (fun i hi ↦ (ho.2 i hi).2)
          (by intro i hi; omega)]
        exact hb p (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hin)))
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hin
        have hk := List.mem_range.mp hk
        change cleaned v j m f (v "resBase" + 1 + 3 * k) = b.testBit k
        rw [cleaned, branch_off _ _ _ _ _ _ _
          (by intro i hi; omega) (by intro i hi; omega)]
        exact hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hin
      have hk := List.mem_range.mp hk
      change cleaned v j m f (v "helpBase" + 1 + 3 * k) = Nat.testBit 0 k
      rw [cleaned_helper v h j m k hj0 hj hk, Nat.zero_testBit]
  · have hn := HoareLoop3RoundHandoff.next_future v h j hj0 hj p hin
    rw [cleaned, branch_off _ _ _ _ _ _ _
      (by intro i hi; omega) (by intro i hi; omega)]
    exact hb p (List.mem_append_right _ hn.1)

#verify_clean swapped_after
#verify_clean swapped_boundary
#verify_clean cleaned_record
#verify_clean cleaned_helper
#verify_clean cleaned_inner

end FormalRV.Audit.Gidney2025.HoareLoop3CleanupHandoff

namespace FormalRV.Audit.Gidney2025.HoareLoop3CleanupSelection

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout)
open HoareLoop3RoundCalls (recordBase record_geometry command)
open HoareLoop3CleanupLabels (cleaned swapped)
open HoareLoop3CleanupChannel (result)

noncomputable def branchFamily {I : Type} (v : String → Nat) (j : Nat) (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (m : Fin (2 ^ (v "ell" + 1))) : DensityMat (v "dim") :=
  superOf (v "dim") S
    (fun i ↦ a i * ReadoutGraphFamily.sign (v "ell" + 1) m.val (old (x i)))
    (fun i ↦ cleaned v j m.val (f i))

theorem selected_family (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (m n : Fin (2 ^ (v "ell" + 1))) :
    RecordPartition.branch (v "dim") (recordBase v j) (v "ell" + 1) m
        (branchFamily v j S a f x old n) =
      if m = n then branchFamily v j S a f x old n else 0 := by
  exact HoareXReadoutBranches.recorded_family_selected
    ((record_geometry v h j hj0 hj).2.trans (h.local_fit.trans h.records_fit)) m n S
    (fun i ↦ a i * ReadoutGraphFamily.sign (v "ell" + 1) n.val (old (x i)))
    (fun i ↦ swapped v (f i))

theorem selected_result (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (m : Fin (2 ^ (v "ell" + 1))) :
    RecordPartition.branch (v "dim") (recordBase v j) (v "ell" + 1) m
        (result v j S a f x old) =
      (1 / 2 : ℂ) ^ (v "ell" + 1) • branchFamily v j S a f x old m := by
  change RecordPartition.branch _ _ _ m
    (∑ n : Fin (2 ^ (v "ell" + 1)), (1 / 2 : ℂ) ^ (v "ell" + 1) •
      branchFamily v j S a f x old n) = _
  rw [RecordPartition.branch_sum]
  simp_rw [RecordPartition.branch_smul, selected_family v h j hj0 hj S a f x old]
  simp

theorem classical_result (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat) :
    RecordPartition.ClassicalOn (v "dim") (recordBase v j) (v "ell" + 1)
      (result v j S a f x old) := by
  unfold RecordPartition.ClassicalOn
  simp_rw [selected_result v h j hj0 hj S a f x old]
  rfl

/-- The exact cleanup Hoare row supplies all conditional branches; no implementation is used. -/
theorem conditional_of_row (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (row : Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ rho = result v j S a f x old)) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ RecordPartition.ClassicalOn (v "dim") (recordBase v j) (v "ell" + 1) rho ∧
        ∀ m : Fin (2 ^ (v "ell" + 1)),
          RecordPartition.branch (v "dim") (recordBase v j) (v "ell" + 1) m rho =
            (1 / 2 : ℂ) ^ (v "ell" + 1) • branchFamily v j S a f x old m) := by
  intro rho hr
  have he := row rho hr
  change c_eval (command v j) rho = result v j S a f x old at he
  rw [he]
  exact ⟨classical_result v h j hj0 hj S a f x old,
    selected_result v h j hj0 hj S a f x old⟩

/-- Arbitrary incoming branch weights are retained, including zero and complex weights. -/
theorem weighted_conditional (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (row : Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ rho = result v j S a f x old)) (p : ℂ) :
    Triple (fun rho ↦ rho = p • superOf (v "dim") S a f) (command v j)
      (fun rho ↦ RecordPartition.ClassicalOn (v "dim") (recordBase v j) (v "ell" + 1) rho ∧
        ∀ m : Fin (2 ^ (v "ell" + 1)),
          RecordPartition.branch (v "dim") (recordBase v j) (v "ell" + 1) m rho =
            (p * (1 / 2 : ℂ) ^ (v "ell" + 1)) • branchFamily v j S a f x old m) := by
  intro rho hr
  rw [hr, c_eval_smul]
  have hc := conditional_of_row v h j hj0 hj S a f x old row _ rfl
  refine ⟨?_, ?_⟩
  · unfold RecordPartition.ClassicalOn at *
    calc
      _ = p • (∑ m : Fin (2 ^ (v "ell" + 1)),
          RecordPartition.branch (v "dim") (recordBase v j) (v "ell" + 1) m
            (c_eval (command v j) (superOf (v "dim") S a f))) :=
        congrArg (fun z ↦ p • z) hc.1
      _ = _ := by simp only [Finset.smul_sum, RecordPartition.branch_smul]
  · intro m
    rw [RecordPartition.branch_smul, hc.2 m, smul_smul]

#verify_clean selected_family
#verify_clean selected_result
#verify_clean classical_result
#verify_clean conditional_of_row
#verify_clean weighted_conditional

end FormalRV.Audit.Gidney2025.HoareLoop3CleanupSelection

namespace FormalRV.Audit.Gidney2025.HoareLoop3CleanupFrame

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout)
open HoareLoop3RoundCalls (recordBase command)
open HoareLoop3CleanupChannel (result)
open HoareLoop3CleanupSelection (branchFamily)
open RecordPartition (branch_marginal_transport)

def Outside (v : String → Nat) (j q : Nat) : Prop :=
  v "cb" ≤ q ∧ ∀ k < v "ell" + 1, q ≠ recordBase v j + k

theorem command_avoids (v : String → Nat) (h : Layout v) (j q : Nat)
    (hq : Outside v j q) : ComAvoids q (command v j) := by
  have hh := h.helper_address; have ha := h.address_product
  have hp : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans h.product_records
  refine .useq (HoareLoop3RoundHandoff.after_swap_avoids v h q hq.1) ?_
  apply HoareReadoutFrame.mx_avoids
  intro k hk
  exact ⟨by have := hq.1; omega, hq.2 k hk⟩

theorem classical (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (rho : DensityMat (v "dim")) :
    RecordPartition.ClassicalOn (v "dim") (recordBase v j) (v "ell" + 1)
      (c_eval (command v j) rho) := by
  have hg := HoareLoop3CleanupLabels.read_geometry v h j hj0 hj
  rw [command, c_eval_useq]
  apply (classicalOnWires_stride (v "dim") (recordBase v j) (v "ell" + 1) _).mp
  exact HoareReadoutClassical.chain_classical (v "dim") (v "helpBase" + 1) 3
    (recordBase v j) (v "ell" + 1) hg.record_fit hg.separated _

/-- Previous scratch stays in the full state and the exact old weight reaches every new branch. -/
theorem weighted_marginal (v : String → Nat) (h : Layout v) (j : Nat)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (row : Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ rho = result v j S a f x old)) (p : ℂ) (before : List Nat)
    (ho : ∀ q ∈ before, Outside v j q) :
    Triple (fun rho ↦ forgetRest (v "dim") before rho =
        forgetRest (v "dim") before (p • superOf (v "dim") S a f)) (command v j)
      (fun rho ↦ RecordPartition.ClassicalOn (v "dim") (recordBase v j) (v "ell" + 1) rho ∧
        ∀ m : Fin (2 ^ (v "ell" + 1)),
          forgetRest (v "dim") before
              (RecordPartition.branch (v "dim") (recordBase v j) (v "ell" + 1) m rho) =
            forgetRest (v "dim") before
              ((p * (1 / 2 : ℂ) ^ (v "ell" + 1)) • branchFamily v j S a f x old m)) := by
  intro rho hin
  have ha := fun q hq ↦ command_avoids v h j q (ho q hq)
  have hm : forgetRest (v "dim") before (c_eval (command v j) rho) =
      forgetRest (v "dim") before
        (c_eval (command v j) (p • superOf (v "dim") S a f)) := by
    rw [← c_eval_forgetRest_comm before ha, ← c_eval_forgetRest_comm before ha, hin]
  have hr := HoareLoop3CleanupSelection.weighted_conditional v h j hj0 hj
    S a f x old row p _ rfl
  refine ⟨classical v h j hj0 hj rho, ?_⟩
  intro m
  have hs := branch_marginal_transport (v "dim") (recordBase v j) (v "ell" + 1)
    before (by
      intro q hq w hw
      obtain ⟨k, hk, rfl⟩ := (mem_strideWires_one _ _ _).mp hw
      exact (ho q hq).2 k hk |>.symm) m _ _ hm
  exact hs.trans (congrArg (forgetRest (v "dim") before) (hr.2 m))

#verify_clean command_avoids
#verify_clean classical
#verify_clean weighted_marginal

end FormalRV.Audit.Gidney2025.HoareLoop3CleanupFrame

namespace FormalRV.Audit.Gidney2025.HoareLoop3CleanupScope

open FormalRV.Framework FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout)
open HoareLoop3InnerState (inner)
open HoareLoop3CleanupChannel (result)
open HoareLoop3RoundCalls (command)

def values (v : String → Nat) : String → Nat
  | "top" => v "cb"
  | s => v s

theorem layout (v : String → Nat) (h : Layout v) : Layout (values v) :=
  ⟨h.outer_count, h.width, h.window_pos, h.covers_residue, h.inner_pos, h.modulus_pos,
    h.dlog_windows, h.dlog_residue, h.residue_helper, h.padded_residue, h.helper_address,
    h.address_product, h.product_fit, h.product_records, h.local_fit, h.persistent_fit,
    h.records_fit, h.local_before_persistent⟩

theorem inner_eq (v : String → Nat) (j k x r b : Nat) :
    inner (values v) j k x r b = inner v j k x r b := rfl

theorem command_eq (v : String → Nat) (j : Nat) : command (values v) j = command v j := rfl

theorem result_eq (v : String → Nat) (j : Nat) {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat) :
    result (values v) j S a f x old = result v j S a f x old := rfl

/-- Transport only the ghost admission boundary; the physical command and family are equal. -/
theorem from_row (v : String → Nat) (j : Nat) {I : Type} (S : Finset I)
    (a : I → ℂ) (f : I → Nat → Bool) (x : I → Nat) (old : Nat → Nat)
    (row : Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command (values v) j)
      (fun rho ↦ rho = result (values v) j S a f x old)) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v j)
      (fun rho ↦ rho = result v j S a f x old) := row

#verify_clean layout
#verify_clean inner_eq
#verify_clean command_eq
#verify_clean result_eq
#verify_clean from_row

end FormalRV.Audit.Gidney2025.HoareLoop3CleanupScope
