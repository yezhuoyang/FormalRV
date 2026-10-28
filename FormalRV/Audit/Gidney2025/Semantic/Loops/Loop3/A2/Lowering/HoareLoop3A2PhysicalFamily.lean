import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2CoherentParentCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2BasisLabels

/-!
# Caller's physical state admitted to the A2 step row

This module admits a caller's physical coherent state to the parsed conditional step row. The canonical
index `canonical` of a caller label lies in the family (`canonical_mem`), the caller's state is the row's
initial family (`initial_eq`), and `row_on_superposition` uses the physical cell facts to establish the
child's `assumes` before its conditional `ensures` is used.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2PhysicalFamily

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3A2Family (row Index indices context input)
open HoareLoop3A2CoherentParentCall (initial post)
open ResourceProof (gDefs)

def canonical (v : String → Nat) (f : Nat → Bool) (ad x y b : Nat) : Index :=
  (bitWord f (v "dim"), ad, x, y, b)

theorem canonical_mem (v : String → Nat) (f : Nat → Bool) (ad x y b : Nat)
    (ha : ad < 2 ^ (2 * v "w3")) (hx : x < 2 ^ v "w3")
    (hy : y < 2 ^ v "w3") (hb : b < 2 ^ (v "ell" + 1)) :
    canonical v f ad x y b ∈ indices v :=
  (HoareLoop3A2Contexts.mem_indices v _).mpr ⟨bitWord_lt _ _, ha, hx, hy, hb⟩

theorem initial_eq (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (ad x y b : I → Nat)
    (hf : ∀ i ∈ S, ∀ p ∈ HoareLoop3State.state v true (x i) (y i) (ad i) (b i),
      f i p.1 = p.2) :
    initial F c v S a (fun i ↦ canonical v (f i) (ad i) (x i) (y i) (b i)) =
      superOf (v "dim") S a f := by
  unfold initial
  apply HoareCascadeConsume.superOf_congr_on
  intro i hi q hq
  let can := fun i ↦ canonical v (f i) (ad i) (x i) (y i) (b i)
  let ca := HoareModAddBackDelta.reading c (HoareLoop3A2FiberUse.fiberAmp v S a can) 0
  let vm := HoareModAddBackDelta.values v 0
  let vi := HoareLoop3A2Contexts.values vm (can i)
  have hc := HoareLoop3A2Contexts.context_values ca vm (can i)
    (HoareModAddBackDelta.reading_values c v _ 0 hv)
  exact HoareLoop3A2BasisLabels.input_exact F (context ca (can i)) vi hc (f i) rfl
    (hf i hi) q hq

/-- Physical cell facts establish the child assumes before its conditional ensures is used. -/
theorem row_on_superposition (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) (hr : c.recBase = v "top")
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (ad x y b : I → Nat)
    (ha : ∀ i ∈ S, ad i < 2 ^ (2 * v "w3"))
    (hx : ∀ i ∈ S, x i < 2 ^ v "w3") (hy : ∀ i ∈ S, y i < 2 ^ v "w3")
    (hb : ∀ i ∈ S, b i < 2 ^ (v "ell" + 1))
    (hf : ∀ i ∈ S, ∀ p ∈ HoareLoop3State.state v true (x i) (y i) (ad i) (b i),
      f i p.1 = p.2)
    (C : BaseCom (v "dim")) (rows : SourceRow row gDefs F c (v "dim") C) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) C
      (post F c v S a (fun i ↦ canonical v (f i) (ad i) (x i) (y i) (b i))) := by
  have hp := HoareLoop3A2CoherentParentCall.from_source F c v hv hreq hr S a
    (fun i ↦ canonical v (f i) (ad i) (x i) (y i) (b i))
    (fun i hi ↦ canonical_mem v (f i) (ad i) (x i) (y i) (b i)
      (ha i hi) (hx i hi) (hy i hi) (hb i hi)) C rows
  rwa [initial_eq F c v hv S a f ad x y b hf] at hp

#verify_clean canonical_mem
#verify_clean initial_eq
#verify_clean row_on_superposition

end FormalRV.Audit.Gidney2025.HoareLoop3A2PhysicalFamily
