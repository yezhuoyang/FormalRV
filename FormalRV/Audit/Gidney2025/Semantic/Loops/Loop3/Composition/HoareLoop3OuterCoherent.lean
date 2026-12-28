import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3OuterFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentRange
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3RangeFrame

/-!
# Outer third-loop composition interfaces on coherent families

This module keeps source interfaces, lowering, geometry and label algebra for the third loop's outer
composition. `HoareLoop3RoundCompose.from_rows` consumes both supplied Hoare rows at the exact intermediate
selected marginal, `HoareLoop3OuterCompose.loop_from_steps` shows that the maintained range rule consumes a
proved step for every executed outer iteration, and `HoareLoop3OuterBound.cleanup` gives the local cleanup
with its record boundary supplied explicitly. It contains no caller proof that uses a callee body or
callee-body locality, and none of the semantic claims that depended on such proofs; the composition is to be
rebuilt through parsed pre/postconditions.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3RoundCompose

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout)
open HoareLoop3A2OuterInvariant (residue iterationCommand)
open HoareLoop3InnerFamilyStep (records weight)
open HoareLoop3InnerMarginal (usedScratch)
open HoareLoop3CoherentRange (familyState)
open HoareLoop3RoundGeometry (helperRecords roundRecords)
open HoareDlogTables (Tables)

noncomputable def post (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (u : Nat)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (p : ℂ) (before : List Nat) : Predicate (v "dim") := fun rho ↦
  ClassicalOnWires (v "dim") (roundRecords v (u + 2)) rho ∧
    ∀ k : Fin (2 ^ (roundRecords v (u + 2)).length),
      forgetRest (v "dim") (usedScratch v (u + 2) (v "W3b") ++ before)
          (RecordPackedSequence.branch (v "dim") (roundRecords v (u + 2)) k.val rho) =
        forgetRest (v "dim") (usedScratch v (u + 2) (v "W3b") ++ before)
          ((p * weight (v "W3b" + (v "ell" + 1))) • superOf (v "dim") S
            (HoareLoop3RoundFamily.evolve T Q c v u S x a f
              (k.val % 2 ^ v "W3b") (k.val / 2 ^ v "W3b")).1
            (HoareLoop3RoundFamily.evolve T Q c v u S x a f
              (k.val % 2 ^ v "W3b") (k.val / 2 ^ v "W3b")).2)

/-- Both supplied Hoare rows are consumed at the exact intermediate selected marginal. -/
theorem from_rows (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (u : Nat) (hu : u < v "W3a" - 2) (aenv : ArrEnv) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (p : ℂ) (before : List Nat)
    (ho : ∀ q ∈ before, HoareLoop3CleanupFrame.Outside v (u + 2) q)
    (first : Triple (fun rho ↦ forgetRest (v "dim") before rho =
        forgetRest (v "dim") before (p • superOf (v "dim") S a f))
      (HoareLoop3A2InnerInvariant.command v (u + 2) aenv)
      (fun rho ↦ ClassicalOnWires (v "dim") (records v (u + 2) (v "W3b")) rho ∧
        ∀ m : Fin (2 ^ (records v (u + 2) (v "W3b")).length),
          forgetRest (v "dim") (usedScratch v (u + 2) (v "W3b") ++ before)
              (RecordPackedSequence.branch (v "dim")
                (records v (u + 2) (v "W3b")) m.val rho) =
            forgetRest (v "dim") (usedScratch v (u + 2) (v "W3b") ++ before)
              (p • familyState T Q c v (u + 2) S x
                (fun i ↦ residue T v u (x i)) a f (v "W3b") m.val)))
    (cleanup : ∀ m : Fin (2 ^ (records v (u + 2) (v "W3b")).length),
      let previous := HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x
        (fun i ↦ residue T v u (x i)) a f (v "W3b") m.val
      Triple (fun rho ↦ rho = superOf (v "dim") S previous.1 previous.2)
        (HoareLoop3RoundCalls.command v (u + 2)) (fun rho ↦ rho =
          HoareLoop3CleanupChannel.result v (u + 2) S previous.1 previous.2 x (residue T v u))) :
    Triple (fun rho ↦ forgetRest (v "dim") before rho =
        forgetRest (v "dim") before (p • superOf (v "dim") S a f))
      (iterationCommand v (u + 2) aenv) (post T Q c v u S x a f p before) := by
  let rest := usedScratch v (u + 2) (v "W3b") ++ before
  let previous (m : Nat) := HoareLoop3InnerFamily.evolve T Q c v (u + 2) S x
    (fun i ↦ residue T v u (x i)) a f (v "W3b") m
  let pre (m : Fin (2 ^ (records v (u + 2) (v "W3b")).length)) :
      Predicate (v "dim") := fun rho ↦ forgetRest (v "dim") rest rho =
    forgetRest (v "dim") rest
      (p • familyState T Q c v (u + 2) S x (fun i ↦ residue T v u (x i)) a f (v "W3b") m.val)
  let out (m : Fin (2 ^ (records v (u + 2) (v "W3b")).length))
      (n : Fin (2 ^ (helperRecords v (u + 2)).length)) : Predicate (v "dim") :=
    fun rho ↦ forgetRest (v "dim") rest rho = forgetRest (v "dim") rest
      ((p * weight (v "W3b" + (v "ell" + 1))) • superOf (v "dim") S
        (HoareLoop3RoundFamily.evolve T Q c v u S x a f m.val n.val).1
        (HoareLoop3RoundFamily.evolve T Q c v u S x a f m.val n.val).2)
  have steps := RecordPackedSequence.conditional_sequence (v "dim")
    (records v (u + 2) (v "W3b")) (helperRecords v (u + 2))
    (HoareLoop3InnerFamilyStep.records_fit v h (u + 2) (v "W3b")
      (by omega) (by omega) (Nat.le_refl _))
    (HoareLoop3RoundGeometry.helper_fit v h (u + 2) (by omega) (by omega))
    _ pre out (HoareLoop3A2InnerInvariant.command v (u + 2) aenv)
    (HoareLoop3RoundCalls.command v (u + 2))
    (fun q hq ↦ HoareLoop3CleanupFrame.command_avoids v h (u + 2) q
      (HoareLoop3RoundGeometry.wrap_cleanup_outside v h (u + 2)
        (by omega) (by omega) q hq)) first (by
      intro m rho hin
      have step := HoareLoop3CleanupFrame.weighted_marginal v h (u + 2)
        (by omega) (by omega) S (previous m.val).1 (previous m.val).2 x (residue T v u)
        (cleanup m) (p * weight (v "W3b")) rest
        (HoareLoop3RoundGeometry.used_and_before_outside v (u + 2) before ho)
      have hin' : forgetRest (v "dim") rest rho = forgetRest (v "dim") rest
          ((p * weight (v "W3b")) • superOf (v "dim") S
            (previous m.val).1 (previous m.val).2) := by
        simpa only [pre, familyState, smul_smul] using! hin
      obtain ⟨hc, hb⟩ := step rho hin'
      refine ⟨(classicalOnWires_stride _ _ _ _).mpr hc, ?_⟩
      intro n
      let nr : Fin (2 ^ (v "ell" + 1)) :=
        ⟨n.val, by simpa only [HoareLoop3RoundGeometry.helper_length] using! n.isLt⟩
      have hn := hb nr
      change forgetRest (v "dim") rest
        (RecordPackedSequence.branch (v "dim") (helperRecords v (u + 2)) n.val
          (c_eval (HoareLoop3RoundCalls.command v (u + 2)) rho)) =
        forgetRest (v "dim") rest ((p * weight (v "W3b") * weight (v "ell" + 1)) •
          HoareLoop3CleanupSelection.branchFamily v (u + 2) S
            (previous m.val).1 (previous m.val).2 x (residue T v u) nr) at hn
      rw [HoareLoop3RoundFamily.selected_family] at hn
      exact hn)
  intro rho hin
  obtain ⟨hc, hb⟩ := steps rho hin
  refine ⟨hc, ?_⟩
  intro k
  have hk := hb k
  simpa only [out, HoareLoop3InnerFamilyStep.records_length] using! hk

#verify_clean from_rows

end FormalRV.Audit.Gidney2025.HoareLoop3RoundCompose

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterClassical

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open HoareLoop3Layout (Layout values stepBase)
open HoareLoop3RoundGeometry (roundRecords helperRecords)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open ResourceProof (gDefs)

theorem round_fit (v : String → Nat) (h : Layout v) (u : Nat)
    (hu : u < v "W3a" - 2) : ∀ q ∈ roundRecords v (u + 2), q < v "dim" := by
  intro q hq
  rcases List.mem_append.mp hq with hw | hh
  · exact HoareLoop3InnerFamilyStep.records_fit v h (u + 2) (v "W3b")
      (by omega) (by omega) (Nat.le_refl _) q hw
  · exact HoareLoop3RoundGeometry.helper_fit v h (u + 2) (by omega) (by omega) q hh


def InitialScratch (v : String → Nat) (q : Nat) : Prop :=
  v "cb" ≤ q ∧ q < stepBase v 2 0

theorem initial_before (v : String → Nat) (u q : Nat) (hq : InitialScratch v q) :
    HoareLoop3OuterGeometry.Before v u q := by
  refine Or.inl ⟨hq.1, hq.2.trans_le ?_⟩
  simp only [stepBase, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  omega


#verify_clean round_fit
#verify_clean initial_before

end FormalRV.Audit.Gidney2025.HoareLoop3OuterClassical

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterCompose

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout values)
open HoareLoop3A2OuterInvariant (iterationCommand command)
open HoareLoop3InnerFamilyStep (weight)
open HoareLoop3OuterFamily (width records scratch evolve records_length)
open HoareLoop3RoundGeometry (roundRecords round_length)
open HoareDlogTables (Tables)

noncomputable def familyState (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (u m : Nat) : DensityMat (v "dim") :=
  weight (u * width v) • superOf (v "dim") S
    (evolve T Q c v S x a f u m).1 (evolve T Q c v S x a f u m).2

noncomputable def invariant (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (u : Nat) : Predicate (v "dim") := fun rho ↦
  ClassicalOnWires (v "dim") (records v u) rho ∧
    ∀ m : Fin (2 ^ (records v u).length),
      forgetRest (v "dim") (scratch v u)
          (RecordPackedSequence.branch (v "dim") (records v u) m.val rho) =
        forgetRest (v "dim") (scratch v u) (familyState T Q c v S x a f u m.val)


theorem exact_input (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool) :
    invariant T Q c v S x a f 0 (superOf (v "dim") S a f) := by
  constructor
  · change superOf (v "dim") S a f = ∑ m : Fin 1, bandProj (v "dim") [] (Nat.testBit m.val) *
      superOf (v "dim") S a f * (bandProj (v "dim") [] (Nat.testBit m.val)).conjTranspose
    simp [bandProj]
  · intro m
    simp [records, scratch, familyState, weight, evolve, RecordPackedSequence.branch, bandProj]

/-- The maintained range rule consumes a proved step for every executed outer iteration. -/
theorem loop_from_steps (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    {I : Type} (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (steps : ∀ u < v "W3a" - 2, Triple (invariant T Q c v S x a f u)
      (iterationCommand v (u + 2) aenv) (invariant T Q c v S x a f (u + 1))) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (command v aenv)
      (invariant T Q c v S x a f (v "W3a" - 2)) := by
  apply Triple.conseq _ (fun _ h ↦ h) (Triple.range _ _ _ steps)
  rintro rho rfl
  exact exact_input T Q c v S x a f

#verify_clean exact_input
#verify_clean loop_from_steps

end FormalRV.Audit.Gidney2025.HoareLoop3OuterCompose

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterFrame

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3Layout (Layout stepBase localEnd)
open HoareLoop3RoundGeometry (roundRecords helperRecords)
open HoareLoop3OuterFamily (records scratch)
open HoareLoop3OuterCompose (invariant familyState)
open HoareLoop3OuterClassical (InitialScratch)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open ResourceProof (gDefs)

theorem round_after_initial (v : String → Nat) (h : Layout v) (u : Nat)
    (hu : u < v "W3a" - 2) :
    ∀ q ∈ roundRecords v (u + 2), stepBase v 2 0 ≤ q := by
  intro q hq
  rcases List.mem_append.mp hq with hw | hh
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have hs := (HoareLoop3Layout.step_records v h (u + 2) k
      (by omega) (by omega) (List.mem_range.mp hk)).2.2.1
    have hlo : stepBase v 2 0 ≤ localEnd v := by
      unfold stepBase localEnd
      simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      omega
    exact hlo.trans hs
  · obtain ⟨k, _, rfl⟩ := (mem_strideWires_one _ _ _).mp hh
    unfold HoareLoop3RoundCalls.recordBase stepBase
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    omega

theorem records_after_initial (v : String → Nat) (h : Layout v) (u : Nat)
    (hu : u ≤ v "W3a" - 2) : ∀ q ∈ records v u, stepBase v 2 0 ≤ q := by
  induction u with
  | zero => simp [records]
  | succ u ih =>
    intro q hq
    rcases List.mem_append.mp hq with hold | hnew
    · exact ih (by omega) q hold
    · exact round_after_initial v h u (by omega) q hnew


#verify_clean round_after_initial
#verify_clean records_after_initial

end FormalRV.Audit.Gidney2025.HoareLoop3OuterFrame

namespace FormalRV.Audit.Gidney2025.HoareLoop3OuterBound

open FormalRV.Framework FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (Layout)
open HoareLoop3InnerState (inner)
open HoareLoop3A2OuterInvariant (residue)
open HoareLoop3TableAgreement (fuel)
open HoareLoop3RecordGuard (loopRow)
open ResourceProof (gDefs)

noncomputable def readContext (c : Ctx) (v : String → Nat) (j : Nat) : Ctx :=
  { c with
    rbase := v "cb"
    vars := ReadoutGraphAssertions.names.map (fun s ↦
      (s, (HoareLoop3CleanupLabels.readValues
        (HoareLoop3CleanupScope.values v) j s : ℂ))) ++ c.vars }

theorem read_context_values (c : Ctx) (v : String → Nat) (j : Nat) :
    ReadoutGraphAssertions.Values (readContext c v j)
      (HoareLoop3CleanupLabels.readValues (HoareLoop3CleanupScope.values v) j) := by
  intro s hs
  simp only [ReadoutGraphAssertions.names, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [readContext, ReadoutGraphAssertions.names, Ctx.lookupVar]

/-- The local cleanup has a proved implementation; its record boundary is supplied explicitly. -/
theorem cleanup (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") {I : Type}
    (S : Finset I) (x : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (old : Nat → Nat) (b : I → Nat) (hx : ∀ i ∈ S, x i < 2 ^ v "D")
    (hf : ∀ i ∈ S, ∀ p ∈ inner v j (v "W3b") (x i) (old (x i)) (b i),
      f i p.1 = p.2) :
    Triple (fun rho ↦ rho = superOf (v "dim") S a f) (HoareLoop3RoundCalls.command v j)
      (fun rho ↦ rho = HoareLoop3CleanupChannel.result v j S a f x old) := by
  apply HoareLoop3CleanupScope.from_row v j S a f x old
  exact (HoareLoop3CleanupChannel.parsed 0 F [] (readContext c v j)
    (HoareLoop3CleanupScope.values v) (HoareLoop3CleanupScope.layout v h) j hj0 hj
    (read_context_values c v j) rfl (Nat.le_refl _) S a f x old b hx hf).2


#verify_clean read_context_values
#verify_clean cleanup

end FormalRV.Audit.Gidney2025.HoareLoop3OuterBound
