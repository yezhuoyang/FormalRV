import FormalRV.Examples.NestedCompactRouting.SourceAdmission

/-! Canonical VM admission of both nested compiler outputs at all parameter values. Upper
bounds carry actual execution and opaque-call admission; lower bounds quantify independently
over every admitted rescheduling of the same physical instructions.
-/
namespace FormalRV.Examples.NestedCompactRouting.FullAdmission
open QParamSpecSys FormalRV.System.SysProg Materialize CompactRouting.AllCounts SourceLink
open FormalRV.QParamSys.Parser SourceOwnership
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

def localOwnership (limited : Bool) (n m i j : Nat) :
    Block timing (output limited).gadgets (globals n m) [("j", j), ("i", i)] [] 0
      (body limited) := by
  cases limited <;> ownership_by_parts

theorem local_regions (limited : Bool) (n m i j : Nat) :
    (localOwnership limited n m i j).regions =
      CompactRouting.ScopedOwnership.localRegions limited := by cases limited <;> rfl

def regions (limited : Bool) (k : Nat) :=
  (CompactRouting.ScopedOwnership.localRegions limited).map
    (SourceOwnershipClock.region (k * period limited))

theorem inner_ownership (limited : Bool) (n m i : Nat) :
    Exposes timing (output limited).gadgets (globals n m) [("i", i)] []
      (i * (m * period limited))
      (.forRange "j" (.lit 0) (.var "m") ⟨.lit (period limited), .ns⟩ (body limited))
      ((List.range m).flatMap (fun j ↦ regions limited (i * m + j))) := by
  apply OwnershipLoopAssembly.exposed (fun j ↦ regions limited (i * m + j))
    (first := 0) (step := period limited)
  · rfl
  · rfl
  · cases limited <;> rfl
  · intro j _
    simpa only [Nat.zero_add, local_regions, RectangularIterations.clock, regions] using
      SourceOwnershipClock.exposes (localOwnership limited n m i j).source
        (i * (m * period limited) + j * period limited)

def ownership (limited : Bool) (n m : Nat) :
    SourceOwnership.Certificate timing (file limited n m) := by
  refine ⟨(List.range (n * m)).flatMap (regions limited), ?_, ?_⟩
  · change Exposes timing (output limited).gadgets (globals n m) [] [] 0 (output limited).body _
    rw [source_shape, ← RectangularIterations.flatMap n m (regions limited)]
    apply OwnershipLoopAssembly.exposed
      (fun i ↦ (List.range m).flatMap (fun j ↦ regions limited (i * m + j)))
      (first := 0) (step := m * period limited)
    · rfl
    · rfl
    · cases limited <;> rfl
    · intro i _
      simpa only [Nat.zero_add] using inner_ownership limited n m i
  · have saved := (CompactRouting.ScopedOwnership.ownership limited (n * m)).safe
    have same : CompactRouting.ScopedOwnership.regions limited (n * m) = regions limited := by
      funext k
      simp only [CompactRouting.ScopedOwnership.regions,
        CompactRouting.ScopedOwnership.local_regions, regions]
    change Safe ((List.range (n * m)).flatMap
      (CompactRouting.ScopedOwnership.regions limited (n * m))) at saved
    rw [same] at saved
    exact saved

theorem source_obligations (limited : Bool) (n m : Nat) :
    Nonempty (VMResources.SourceObligations timing (supply limited) [] (fields limited n m)
      (file limited n m) (n * m * period limited)) := by
  obtain ⟨services⟩ := SourceAdmission.source_services limited n m
  exact ⟨⟨ownership limited n m, services, ⟨10, SourceAdmission.source_completion limited n m⟩⟩⟩

abbrev totals := CompactRouting.FullAdmission.totals

theorem trace_closed (limited : Bool) (n m : Nat) :
    (trace limited (n * m)).all (opClosed []) = true :=
  CompactRouting.FullAdmission.trace_closed limited (n * m)

theorem actual_physical (limited : Bool) (n m : Nat) :
    ∃ result : VerifiedResources.Certificate timing (file limited n m).env (supply limited) [] 4
        (Materialize.asProgram (trace limited (n * m))), result.ops = trace limited (n * m) ∧
      AuthoredResourceSpec.Budget.check ⟨4, n * m * period limited⟩ result = true := by
  obtain ⟨saved, same, accepted⟩ := physical_upper limited (n * m)
  have closed : saved.ops.all (opClosed []) = true := by
    rw [same]; exact trace_closed limited n m
  refine ⟨ClosedEnvironmentResources.certificate env (file limited n m).env saved closed,
    same, ?_⟩
  rw [ClosedEnvironmentResources.budget]
  exact accepted

theorem declarations (limited : Bool) (n m : Nat) :
    (trace limited (n * m)).all
      (VerifiedResources.withinDeclarations (file limited n m).env totals) = true := by
  simp only [trace, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i _
  cases limited <;> rfl

theorem actual_ssa (limited : Bool) (n m : Nat) :
    WholeTraceSSA.check (file limited n m).env (trace limited (n * m)) = true :=
  WholeTraceSSA.transported_checked
    (ClosedOperationEnvironment.images env (file limited n m).env _ (trace_closed limited n m))
    (CompactRouting.AllCounts.ssa limited (n * m))

theorem certified (limited : Bool) (n m : Nat) :
    Nonempty (VMResources.Certificate (machine limited) (fields limited n m)
      (file limited n m)) := by
  obtain ⟨region, same, accepted⟩ := actual_physical limited n m
  obtain ⟨fuel, materialized⟩ := MaterializeCompleteness.executable (source_expands limited n m)
    (by cases limited <;> rfl)
  let execution : StructuredResources.FileCertificate timing (supply limited) []
      (file limited n m) :=
    { totals := totals
      declared := by cases limited <;> rfl
      parameterPoint := by cases limited <;> rfl
      widthsClosed := rfl
      timingDeclared := by cases limited <;> rfl
      fuel := fuel
      ops := trace limited (n * m)
      materialized := materialized
      region := region
      bounds := declarations limited n m }
  let physical : ProgramResourceBounds.Certificate (machine limited) (fields limited n m)
      (file limited n m) :=
    { timing := timing
      supply := supply limited
      factories := []
      budget := ⟨4, n * m * period limited⟩
      machine := written_machine limited
      factorySpecs := by simp
      budgetSpec := (written_bounds limited n m).1
      execution := execution
      accepted := accepted }
  obtain ⟨source⟩ := source_obligations limited n m
  exact ⟨⟨physical, source⟩⟩

theorem lower (limited : Bool) (n m : Nat) {candidateBody : SysProg}
    (candidate : VerifiedResources.Certificate timing (file limited n m).env (supply limited)
      [] 4 candidateBody)
    (same : ProgramResourceBounds.SameInstructions (trace limited (n * m)) candidate.ops) :
    4 ≤ candidate.ledger.peak ∧ n * m * floor limited ≤
      TextResourceAudit.completionNs timing (file limited n m).env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have work := ProgramResourceBounds.every_schedule_work_floor (trace limited (n * m))
    candidate same .routing
    (TextResourceAudit.completionNs timing (file limited n m).env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [ServiceWorkTransport.image
    (ClosedOperationEnvironment.images env (file limited n m).env _ (trace_closed limited n m)),
    routing_work] at work
  have capacity : MachineContract.capacity (supply limited) .routing =
      if limited then 2 else 4 := by cases limited <;> decide +kernel
  rw [capacity] at work
  cases limited <;> simp only [Bool.false_eq_true, ↓reduceIte, floor] at * <;> omega

theorem written_resource_bounds (limited : Bool) (n m : Nat) :
    ∃ upper lowerBound : AuthoredResourceSpec.Budget,
      AuthoredResourceSpec.readBudget (fields limited n m) = some upper ∧
      DeclaredLowerBounds.readLower (fields limited n m) = some lowerBound ∧
      Nonempty (VMResources.Certificate (machine limited) (fields limited n m)
        (file limited n m)) ∧
      WholeTraceSSA.check (file limited n m).env (trace limited (n * m)) = true ∧
      (∀ {candidateBody : SysProg}
        (candidate : VerifiedResources.Certificate timing (file limited n m).env
          (supply limited) [] 4 candidateBody),
        ProgramResourceBounds.SameInstructions (trace limited (n * m)) candidate.ops →
        lowerBound.qubits ≤ candidate.ledger.peak ∧ lowerBound.runtimeNs ≤
          TextResourceAudit.completionNs timing (file limited n m).env candidate.ops) := by
  exact ⟨⟨4, n * m * period limited⟩, ⟨4, n * m * floor limited⟩,
    (written_bounds limited n m).1, (written_bounds limited n m).2,
    certified limited n m, actual_ssa limited n m, lower limited n m⟩

#verify_clean localOwnership
#verify_clean local_regions
#verify_clean inner_ownership
#verify_clean ownership
#verify_clean source_obligations
#verify_clean trace_closed
#verify_clean actual_physical
#verify_clean declarations
#verify_clean actual_ssa
#verify_clean certified
#verify_clean lower
#verify_clean written_resource_bounds
end FormalRV.Examples.NestedCompactRouting.FullAdmission
