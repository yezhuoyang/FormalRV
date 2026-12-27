import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentInnerCall
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerInvariant

/-!
# Finite coherent family at each third-loop inner iteration

This module defines the finite coherent family at each inner iteration, retaining every saved borrow sign:
`evolve` is the family after a number of iterations, and `admitted` shows that every generated label supplies
the next child's complete cell precondition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerFamily

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3A2InnerInvariant (accumulator)
open HoareLoop3InnerState (inner)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

noncomputable def evolve (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j : Nat)
    {I : Type} (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) :
    Nat → Nat → (I → ℂ) × (I → Nat → Bool)
  | 0, _ => (a, f)
  | k + 1, mr =>
    let previous := evolve T Q c v j S x r a f k (mr % 2 ^ k)
    let m := mr / 2 ^ k
    let b := fun i ↦ accumulator T v j k (x i) (r i)
    ((fun i ↦ previous.1 i * (-1 : ℂ) ^
        (m * HoareLoop3CoherentArithmetic.borrow T v j k (x i) (r i) (b i))),
      fun i ↦ basisOf gDefs (HoareLoop3StepValue.fuel Q (HoareLoop3Layout.values v j k))
        (HoareLoop3CoherentInnerCall.entry c v j k S previous.1 previous.2 x r b m i)
        HoareLoop3A2PostFamily.output (fun _ ↦ false))

/-- Every generated label supplies the next child's complete cell precondition. -/
theorem admitted (F Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u : Nat) (hu : u < v "W3a" - 2) {I : Type}
    (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (hrword : ∀ i ∈ S, r i < 2 ^ (v "ell" + 1))
    (hf : ∀ i ∈ S, ∀ p ∈ inner v (u + 2) 0 (x i) (r i) 0, f i p.1 = p.2)
    (k : Nat) (hk : k ≤ v "W3b") (mr : Nat) :
    ∀ i ∈ S, ∀ p ∈ inner v (u + 2) k (x i) (r i)
      (accumulator T v (u + 2) k (x i) (r i)),
      (evolve T Q c v (u + 2) S x r a f k mr).2 i p.1 = p.2 := by
  have h := HoareLoop3Layout.layout_of_requires _ c v hv hr
  have hF : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hm := HoareLoop3TableAgreement.modulus_facts (fuel F v - 2) c v hv T hT (by rwa [← hF])
  induction k generalizing mr with
  | zero => simpa only [evolve, HoareLoop3A2InnerInvariant.accumulator_zero] using! hf
  | succ k ih =>
    have hk' : k < v "W3b" := by omega
    have ha := ih (by omega) (mr % 2 ^ k)
    intro i hi p hp
    have hs := HoareLoop3CoherentInnerCall.output_admits_successor F Q c v hv hr aenv ht T hT
      u k hu hk' S (evolve T Q c v (u + 2) S x r a f k (mr % 2 ^ k)).1
      (evolve T Q c v (u + 2) S x r a f k (mr % 2 ^ k)).2 x r
      (fun i ↦ accumulator T v (u + 2) k (x i) (r i)) hrword
      (fun i _ ↦ Nat.mod_lt _ (by have := h.modulus_pos; omega)) ha i hi (mr / 2 ^ k)
    have he : HoareLoop3CoherentArithmetic.result T v (u + 2) k (x i) (r i)
        (accumulator T v (u + 2) k (x i) (r i)) =
        accumulator T v (u + 2) (k + 1) (x i) (r i) :=
      HoareLoop3A2InnerInvariant.accumulator_succ T v (u + 2) k (x i) (r i) hm.1
    rw [he] at hs
    exact hs p hp

#verify_clean admitted

end FormalRV.Audit.Gidney2025.HoareLoop3InnerFamily
