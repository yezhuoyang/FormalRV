import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2PhysicalFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3CoherentArithmetic

/-!
# Parsed inner call consuming its coherent source row

The parsed inner call consumes its coherent source row on the complete caller invariant. `call_values_eq` and
`call_context_values` evaluate the call's arguments and context, `canonical`, `reading`, `entry` and `post`
name the call's labels and families, and the main results are `post_of_source` and `output_admits_successor`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CoherentInnerCall

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (values)
open HoareLoop3InnerState (inner window)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open HoareLoop3A2PostFamily (target output)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

theorem call_values_eq (v : String → Nat) (j k : Nat) :
    HoareLoop3A2ParentCall.values v j k = values v j k := by
  funext s
  by_cases hs : s = "top"
  · subst s; rfl
  · simp [HoareLoop3A2ParentCall.values, hs]

theorem call_context_values (c : Ctx) (v : String → Nat) (j k : Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (HoareLoop3A2ParentCall.context c v j k).lookupVar s = (values v j k s : ℂ) := by
  rw [← call_values_eq]
  exact HoareLoop3A2ParentCall.context_values c v j k hv

noncomputable def canonical (v : String → Nat) (j k : Nat) {I : Type}
    (f : I → Nat → Bool) (x r b : I → Nat) (i : I) : HoareLoop3A2Family.Index :=
  HoareLoop3A2PhysicalFamily.canonical (values v j k) (f i) 0
    (window (v "w3") j (x i)) (window (v "w3") k (r i)) (b i)

noncomputable def reading (c : Ctx) (v : String → Nat) (j k : Nat) {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat) (m : Nat) : Ctx :=
  HoareModAddBackDelta.reading (HoareLoop3A2ParentCall.context c v j k)
    (HoareLoop3A2FiberUse.fiberAmp (values v j k) S a (canonical v j k f x r b)) m

noncomputable def entry (c : Ctx) (v : String → Nat) (j k : Nat) {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat) (m : Nat) (i : I) : Ctx :=
  HoareLoop3A2Family.context (reading c v j k S a f x r b m) (canonical v j k f x r b i)

theorem entry_values (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (j k : Nat) {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat) (m : Nat) (i : I) :
    ∀ s, (entry c v j k S a f x r b m i).lookupVar s =
      (HoareLoop3CoherentHandoff.sourceValues v j k (f i) (x i) (r i) (b i) m s : ℂ) :=
  HoareLoop3A2Contexts.context_values _ _ _ (HoareModAddBackDelta.reading_values _ _ _ _
    (call_context_values c v j k hv))

noncomputable def post (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j k : Nat) {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat) : Predicate (v "dim") :=
  let F := HoareLoop3StepValue.fuel Q (values v j k)
  fun rho ↦ RecordPartition.ClassicalOn (v "dim") (HoareLoop3Layout.slot v j k) 1 rho ∧
    ∀ m : Fin (2 ^ 1),
      forgetRest (v "dim") (restWires (v "dim")
        (Ket.wires gDefs F (reading c v j k S a f x r b m.val) target))
        (RecordPartition.branch (v "dim") (HoareLoop3Layout.slot v j k) 1 m rho) =
      forgetRest (v "dim") (restWires (v "dim")
        (Ket.wires gDefs F (reading c v j k S a f x r b m.val) target))
        ((1 / 2 : ℂ) • superOf (v "dim") S
          (fun i ↦ a i * (-1 : ℂ) ^ (m.val *
            HoareLoop3CoherentArithmetic.borrow T v j k (x i) (r i) (b i)))
          (fun i ↦ basisOf gDefs F (entry c v j k S a f x r b m.val i)
            output (fun _ ↦ false)))

theorem post_of_source (F Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat)
    (hb : ∀ i ∈ S, b i < v "modulus") (rho : DensityMat (v "dim"))
    (hout : HoareLoop3A2CoherentParentCall.post
      (HoareLoop3StepValue.fuel Q (values v (u + 2) k))
      (HoareLoop3A2ParentCall.context c v (u + 2) k) (values v (u + 2) k)
      S a (canonical v (u + 2) k f x r b) rho) :
    post T Q c v (u + 2) k S a f x r b rho := by
  refine ⟨hout.1, ?_⟩
  intro m
  have he := hout.2 m
  refine he.trans (congrArg (fun sigma ↦ forgetRest (v "dim") (restWires (v "dim")
    (Ket.wires gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k))
      (reading c v (u + 2) k S a f x r b m.val) target)) ((1 / 2 : ℂ) • sigma)) ?_)
  apply FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp
  intro i hi
  exact congrArg (a i * ·) (HoareLoop3CoherentArithmetic.phase_value F Q c
    (entry c v (u + 2) k S a f x r b m.val i) v hv hr aenv ht T hT
    u k (x i) (r i) (b i) m.val (f i) hu hk (hb i hi)
    (entry_values c v hv (u + 2) k S a f x r b m.val i) ht)


theorem output_admits_successor (F Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b") {I : Type}
    (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (x r b : I → Nat)
    (hrword : ∀ i ∈ S, r i < 2 ^ (v "ell" + 1))
    (hb : ∀ i ∈ S, b i < v "modulus")
    (hf : ∀ i ∈ S, ∀ p ∈ inner v (u + 2) k (x i) (r i) (b i), f i p.1 = p.2)
    (i : I) (hi : i ∈ S) (m : Nat) :
    ∀ p ∈ inner v (u + 2) (k + 1) (x i) (r i)
      (HoareLoop3CoherentArithmetic.result T v (u + 2) k (x i) (r i) (b i)),
      basisOf gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k))
        (entry c v (u + 2) k S a f x r b m i) output (fun _ ↦ false) p.1 = p.2 :=
  HoareLoop3CoherentArithmetic.next_inner F Q c (entry c v (u + 2) k S a f x r b m i)
    v hv hr aenv ht T hT u k (x i) (r i) (b i) m (f i) hu hk (hb i hi) (hrword i hi)
    (entry_values c v hv (u + 2) k S a f x r b m i) ht (hf i hi)

#verify_clean call_values_eq
#verify_clean call_context_values
#verify_clean entry_values
#verify_clean post_of_source
#verify_clean output_admits_successor

end FormalRV.Audit.Gidney2025.HoareLoop3CoherentInnerCall
