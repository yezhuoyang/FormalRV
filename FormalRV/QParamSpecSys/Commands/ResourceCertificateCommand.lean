import FormalRV.QParamSpecSys.Certificate.ResourceReflection
import FormalRV.QParamSpecSys.Commands.SharedSource
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion
import FormalRV.QParamSpecSys.SourceChecks.CompletionAssembly
import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership
import FormalRV.QParamSpecSys.SourceChecks.OwnershipAssembly
import FormalRV.QParamSpecSys.CallLeases.CallMemoryReturn
import FormalRV.QParamSpecSys.Commands.VMResources
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.QParamSpecSys.SSA.LifetimeRetirement
import FormalRV.QParamSpecSys.Certificate.ParametricResourceSpec
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveFileAdmission
import FormalRV.QParamSpecSys.Parametric.UniformCallSpecifications
import FormalRV.QParamSpecSys.SourceAssembly.SourceAdmissionAssembly
import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly
import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionReturn
import FormalRV.QParamSpecSys.Certificate.VerifiedResourceReindex

/-!
# Resource certificate commands for witnessed system files

This module defines the commands `sys_certify_resources` and `sys_certify_scheduled_resources`,
which produce resource proofs for a finite, explicitly witnessed system file. The command reads the
actual file and fills the certificate records. Every admission condition and both reflected-data
equations are kernel checked. It neither supplies missing parameters nor changes the machine,
schedule, program budget or unsupported-operation boundary.

## Use

Run the command once in a fresh namespace. The resulting `certificate` can be used with all general
resource, composition and pool theorems. Factory contracts are read for the two supported output
species; missing contracts are never replaced with free factory service.
-/

namespace FormalRV.QParamSpecSys.ResourceCertificateCommand

open Lean Elab Command
open FormalRV.System.SysProg FormalRV.QParamSpecSys AuthoredResourceSpec VerifiedResources

register_option sys.resource.primitiveParts : Bool := {
  defValue := false
  descr := "assemble call-free source admission from one segmented memory proof"
}

register_option sys.resource.lifetimeSelection : Bool := {
  defValue := false
  descr := "prove physical lifetimes locally and recover the returned caller data order"
}

register_option sys.resource.progressFile : String := {
  defValue := ""
  descr := "optional file reporting the current resource certificate construction stage"
}

register_option sys.resource.phase : Nat := {
  defValue := 0
  descr := "certificate phase: 0 all, 1 input, 2 source boundaries, 3 opaque services, 4 trace, 5 lifetimes, 6 final admission; later phases import earlier declarations in the same namespace"
}

/-- Read and certify a complete file at its printed witness, using the canonical strict checks. -/
syntax "sys_certify_resources " "from " str : command

syntax "sys_certify_scheduled_resources " "from " str : command

private def elaborateCertificate (path : TSyntax `str)
    (reorderEvents : Bool) : CommandElabM Unit := do
    -- Never evaluate cached data through a failed `.get` proof. Lean may install an error
    -- placeholder after logging the failure; continuing into native data reflection can crash.
    let elabCommand (command : Syntax) : CommandElabM Unit := do
      let progress := sys.resource.progressFile.get (← getOptions)
      unless progress.isEmpty do
        liftIO (IO.FS.writeFile progress ((command.reprint.getD "command").take 240).toString)
      Lean.Elab.Command.elabCommand command
      if (← get).messages.hasErrors then
        throwError "system certificate construction stopped after a failed prerequisite"
    let program := mkIdent `program
    let machineFields := mkIdent `machineFields
    let specFields := mkIdent `specFields
    let timing := mkIdent `timing
    let supply := mkIdent `supply
    let budget := mkIdent `budget
    let totals := mkIdent `totals
    let factories := mkIdent `factories
    let ops := mkIdent `ops
    let raw := if reorderEvents then mkIdent `raw else ops
    let schedule := mkIdent `schedule
    let ordering := mkIdent `ordering
    let selected := mkIdent `selected
    let ledger := mkIdent `ledger
    let materialized := mkIdent `materialized
    let ssaChecked := mkIdent `whole_trace_ssa_checked
    let executedSSA := mkIdent `executed_trace_ssa_checked
    let retiredNames := mkIdent `retired_ancilla_names
    let sourceSSA := mkIdent `source_ssa
    let lifetimeChecked := mkIdent `lifetime_checked
    let region := mkIdent `region
    let execution := mkIdent `execution
    let certificate := mkIdent `certificate
    let vmCertificate := mkIdent `vm_certificate
    let sourceCompletion := mkIdent `source_completion
    let sourceOwnership := mkIdent `source_ownership
    let sourceServices := mkIdent `source_services
    let traversalFuel := mkIdent `traversal_fuel
    let primitiveMemory := mkIdent `primitive_memory
    let primitiveParts := sys.resource.primitiveParts.get (← getOptions)
    let phase := sys.resource.phase.get (← getOptions)
    if phase > 6 then throwError "system resource phase must be between 0 and 6"
    -- A resumed phase must use exactly the input saved by phase 1. This includes
    -- machine, contracts, witness and the complete source, not just a path name.
    -- Prove the equality in the kernel; cached stages cannot silently certify a
    -- different file after it is edited or the command is pointed elsewhere.
    if phase != 0 then
      let savedSource := mkIdent `resource_source_text
      let sourceText ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
      let quoted := Syntax.mkStrLit sourceText
      if phase == 1 then
        elabCommand (← `(def $savedSource : String := $quoted))
      else
        let same := mkIdent (Name.mkSimple s!"phase_{phase}_input_bound")
        elabCommand (← `(theorem $same : $savedSource = $quoted := by rfl))
        elabCommand (← `(#verify_clean $same))
    if phase == 0 || phase == 1 then
      elabCommand (← `(#sys_roundtrip $path))
      elabCommand (← `(sys_def_shared $program from $path))
      -- Fuel limits traversal depth, not the number of loop iterations. Choose it
      -- from the source instead of imposing the same 4096-depth ceiling on every file.
      -- This is only a search bound: each existing kernel-checked admission equation
      -- remains required, including rejection of recursive or unsupported programs.
      -- Store the bound as a numeral. Re-unfolding a source-sized expression for
      -- fuel in every kernel check defeats the purpose of caching the input.
      -- Fuel is not proof evidence: even an incorrect reflected bound must pass
      -- all of the unchanged admission equations below.
      elabCommand (← `(sys_nat $traversalFuel := 1 + ($program).body.nodes +
        (($program).gadgets.map (fun g ↦ g.body.nodes)).sum))
      elabCommand (← `(sys_contract_fields $machineFields "machine" from $path))
      let source ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
      match parseNamedResourceSpecs source with
      | .ok _ => elabCommand (← `(sys_contract_fields $specFields "spec" from $path))
      | .error _ =>
        let expressions := mkIdent `spec_expressions
        let scopeChecked := mkIdent `spec_scope_checked
        elabCommand (← `(sys_resource_expressions $expressions from $path))
        -- Freeze only after checking every reachable call's actual argument scope.
        -- A changed local parameter must not silently inherit the global value.
        -- Call-free loop bodies are handled structurally by this check.
        elabCommand (← `(theorem $scopeChecked :
            UniformCallSpecifications.check ($program).gadgets ($program).witness $expressions
              $traversalFuel [] ($program).body = true := by
          decide +kernel))
        elabCommand (← `(#verify_clean $scopeChecked))
        let localFields := mkIdent `local_spec_interpretation
        elabCommand (← `(theorem $localFields : UniformCallSpecifications.Uniform
            ($program).gadgets ($program).witness $expressions [] ($program).body :=
          UniformCallSpecifications.sound $scopeChecked))
        elabCommand (← `(#verify_clean $localFields))
        elabCommand (← `(def $specFields :=
          ParametricResourceSpec.evaluate ($program).env $expressions))
      elabCommand (← `(def $timing := (HeaderTiming.read ($program).header).get
        (by decide +kernel)))
      elabCommand (← `(def $supply :=
        (MachineContract.supplyOf $machineFields).toOption.get (by decide +kernel)))
      elabCommand (← `(def $budget := (readBudget $specFields).get (by decide +kernel)))
    if phase == 0 || phase == 2 then
      elabCommand (← `(def $sourceCompletion :
          SourceCompletion.Certificate $timing $specFields $program ($budget).runtimeNs where
        fuel := $traversalFuel
        accepted := by completion_by_parts))
      elabCommand (← `(#verify_clean $sourceCompletion))
      elabCommand (← `(def $sourceOwnership : SourceOwnership.Certificate $timing $program := by
        ownership_by_parts))
      elabCommand (← `(#verify_clean $sourceOwnership))
      elabCommand (← `(def $totals := ($program).totals.get (by decide +kernel)))
      elabCommand (← `(def $factories := [0, 1].filterMap (readFactory $specFields)))
    if phase == 0 || phase == 3 then
      if !primitiveParts then
        let sourceBlock := mkIdent `source_block
        let sourceMemory := mkIdent `source_memory
        let sourcePeak := mkIdent `source_peak
        -- Keep the local call proof and caller memory separate. In particular,
        -- caller input uniqueness uses dataInputs_unique, not a quadratic decision
        -- over every physical data qubit. The existing memory assembler caches
        -- each immediate boundary and retains the canonical interpreter equations.
        elabCommand (← `(def $sourceBlock :=
          (SourceServices.compile $timing ($program).gadgets ($program).witness
            $specFields (factoryDemand $factories) $traversalFuel [] [] 0 ($program).body).get
            (by decide +kernel)))
        elabCommand (← `(#verify_clean $sourceBlock))
        elabCommand (← `(def $sourceMemory : CallMemory.Certificate $timing ($program).env
            ($sourceBlock).actions (dataInputs (($totals).data.eval ($program).env)) := by
          call_memory_cached))
        elabCommand (← `(#verify_clean $sourceMemory))
        elabCommand (← `(sys_nat $sourcePeak := ($sourceMemory).final.peak))
        elabCommand (← `(def $sourceServices : SourceServices.Certificate $timing
            (factoryDemand $factories) $specFields $supply $program :=
          SourceAdmissionAssembly.ofPeak $timing (factoryDemand $factories) $specFields
            $supply $program $sourceBlock (by decide +kernel) (by decide +kernel)
            $totals (by decide +kernel) (by decide +kernel) $budget (by decide +kernel)
            $sourceMemory $sourcePeak (by decide +kernel) (by decide +kernel)
            (by decide +kernel)))
        elabCommand (← `(#verify_clean $sourceServices))
    if phase == 0 || phase == 4 then
      elabCommand (← `(sys_trace $raw :=
        Materialize.materialize $traversalFuel ($program).witness ($program).gadgets
          ($program).body))
      if reorderEvents then
        elabCommand (← `(sys_order $ordering := ((List.finRange ($raw).length).mergeSort
          (fun i j ↦ decide
            ((($raw).get i).startAt.toNs ($program).env <
                (($raw).get j).startAt.toNs ($program).env ∨
              ((($raw).get i).startAt.toNs ($program).env =
                  (($raw).get j).startAt.toNs ($program).env ∧ i.val ≤ j.val)))).map Fin.val))
        elabCommand (← `(def $schedule :=
          (IndexedSchedule.read ($program).env $raw $ordering).get (by decide +kernel)))
        elabCommand (← `(sys_trace $ops := some (IndexedSchedule.select $raw ($schedule).order)))
        elabCommand (← `(theorem $selected :
          $ops = IndexedSchedule.select $raw ($schedule).order := by decide +kernel))
      if !primitiveParts then
        elabCommand (← `(sys_ledger $ledger := Lifetimes.run $timing ($program).env $ops
          (Lifetimes.initial (dataInputs (($totals).data.eval ($program).env)))))
      elabCommand (← `(theorem $materialized :
        Materialize.materialize $traversalFuel ($program).witness ($program).gadgets
        ($program).body = some $raw :=
          by decide +kernel))
    if phase == 0 || phase == 5 then
      if primitiveParts then
        elabCommand (← `(theorem $ssaChecked :
            WholeTraceSSA.check ($program).env $raw = true := by
          first
          | exact PrimitiveFileAdmission.ssa_ascending _ _ (by decide +kernel)
          | cbv))
      else
        elabCommand (← `(theorem $ssaChecked :
            WholeTraceSSA.check ($program).env $raw = true := by cbv))
      elabCommand (← `(def $sourceSSA := WholeTraceSSA.source_linked $materialized $ssaChecked))
      elabCommand (← `(#verify_clean $sourceSSA))
      if primitiveParts then
        elabCommand (← `(def $primitiveMemory : CallMemory.Certificate $timing ($program).env
            (($raw).map CallMemory.Action.primitive)
            (dataInputs (($totals).data.eval ($program).env)) := by call_memory_by_parts))
        elabCommand (← `(def $ledger := ($primitiveMemory).final.outside))
        elabCommand (← `(theorem $lifetimeChecked : Lifetimes.run $timing ($program).env $ops
            (Lifetimes.initial (dataInputs (($totals).data.eval ($program).env))) = some $ledger :=
          PrimitiveFileAdmission.lifetime $primitiveMemory (by decide +kernel)))
        elabCommand (← `(def $sourceServices : SourceServices.Certificate $timing
            (factoryDemand $factories) $specFields $supply $program :=
          PrimitiveFileAdmission.fromMemory (Materialize.materialize_sound $materialized).2
            (by decide +kernel) $totals (by decide +kernel)
            (Materialize.materialize_sound $materialized).1
            (by decide +kernel) $budget (by decide +kernel) $primitiveMemory
            (by
              rw [← ServiceSweepAdmission.caller_eq]
              simp only [ServiceSweepAdmission.caller, PrimitiveServiceGroups.exact_claims]
              decide +kernel)
            (by decide +kernel) (by decide +kernel)))
        elabCommand (← `(#verify_clean $sourceServices))
      else if sys.resource.lifetimeSelection.get (← getOptions) then
        let selectedLifetime := mkIdent `selected_lifetime
        elabCommand (← `(theorem $selectedLifetime : LifetimeSelection.Derivation $timing
            ($program).env $ops
            (Lifetimes.initial (dataInputs (($totals).data.eval ($program).env))) $ledger := by
          lifetime_by_selection))
        elabCommand (← `(#verify_clean $selectedLifetime))
        elabCommand (← `(theorem $lifetimeChecked : Lifetimes.run $timing ($program).env $ops
            (Lifetimes.initial (dataInputs (($totals).data.eval ($program).env))) = some $ledger :=
          LifetimeSelectionReturn.data_run $selectedLifetime (by decide +kernel)
            (by decide +kernel)))
      else
        elabCommand (← `(theorem $lifetimeChecked : Lifetimes.run $timing ($program).env $ops
          (Lifetimes.initial (dataInputs (($totals).data.eval ($program).env))) = some $ledger :=
            by decide +kernel))
      elabCommand (← `(#verify_clean $lifetimeChecked))
    if phase == 0 || phase == 6 then
      elabCommand (← `(def $region : VerifiedResources.Certificate $timing ($program).env $supply
          $factories (($totals).data.eval ($program).env) (Materialize.asProgram $ops) where
        ops := $ops
        exactTrace := Materialize.flatten_asProgram $ops
        supportedTrace := by decide +kernel
        factoryContracts := by decide +kernel
        ledger := $ledger
        lifetime := $lifetimeChecked
        protocol := by decide +kernel
        returned := by decide +kernel
        capacity := by decide +kernel))
      elabCommand (← `(#verify_clean $region))
      if reorderEvents then
        elabCommand (← `(theorem $executedSSA :
            WholeTraceSSA.check ($program).env $ops = true := by
          simpa only [← $selected] using
            (WholeTraceSSA.reordered_checked ($schedule).ops_perm.symm $ssaChecked)))
      else
        elabCommand (← `(theorem $executedSSA :
            WholeTraceSSA.check ($program).env $ops = true := $ssaChecked))
      elabCommand (← `(#verify_clean $executedSSA))
      elabCommand (← `(theorem $retiredNames (position : Fin ($ops).length) (index : Nat)
          (returned : (.anc, index) ∈ Lifetimes.releasedKeys ($program).env
            (($ops).get position)) :
          (∀ op ∈ ($ops).drop (position.val + 1),
            (.anc, index) ∉ LifetimeFrame.touched ($program).env op) ∧
            (.anc, index) ∉ PoolRealization.liveKeys $ledger :=
        LifetimeRetirement.certificate_retired_at $region $executedSSA position index returned))
      elabCommand (← `(#verify_clean $retiredNames))
      if reorderEvents then
        elabCommand (← `(def $execution :
            ScheduledResources.FileCertificate $timing $supply $factories $program where
          totals := $totals
          declared := by decide +kernel
          parameterPoint := by decide +kernel
          widthsClosed := by decide +kernel
          timingDeclared := by decide +kernel
          fuel := $traversalFuel
          raw := $raw
          materialized := $materialized
          schedule := $schedule
          orderPreserved := by
            first
            | exact PrimitiveFileAdmission.identity_order _ _ _ (by decide +kernel)
            | decide +kernel
          region := VerifiedResourceReindex.reindex $region
            (Materialize.asProgram (IndexedSchedule.select $raw ($schedule).order))
            (congrArg Materialize.asProgram (Eq.symm $selected))
          bounds := by decide +kernel))
        elabCommand (← `(def $certificate :
            TextResourceAudit.ScheduledCertificate $machineFields $specFields $program where
          timing := $timing
          supply := $supply
          factories := $factories
          budget := $budget
          machine := by decide +kernel
          factorySpecs := by decide +kernel
          budgetSpec := by decide +kernel
          execution := $execution
          accepted := by decide +kernel))
      else
        elabCommand (← `(def $execution :
            StructuredResources.FileCertificate $timing $supply $factories $program where
          totals := $totals
          declared := by decide +kernel
          parameterPoint := by decide +kernel
          widthsClosed := by decide +kernel
          timingDeclared := by decide +kernel
          fuel := $traversalFuel
          ops := $ops
          materialized := $materialized
          region := $region
          bounds := by decide +kernel))
        elabCommand (← `(def $certificate :
            ProgramResourceBounds.Certificate $machineFields $specFields $program where
          timing := $timing
          supply := $supply
          factories := $factories
          budget := $budget
          machine := by decide +kernel
          factorySpecs := by decide +kernel
          budgetSpec := by decide +kernel
          execution := $execution
          accepted := by decide +kernel))
      elabCommand (← `(#verify_clean $certificate))
      if reorderEvents then
        elabCommand (← `(def $vmCertificate :
            VMResources.ScheduledCertificate $machineFields $specFields $program :=
          ⟨$certificate, ⟨$sourceOwnership, $sourceServices, $sourceCompletion⟩⟩))
      else
        elabCommand (← `(def $vmCertificate :
            VMResources.Certificate $machineFields $specFields $program :=
          ⟨$certificate, ⟨$sourceOwnership, $sourceServices, $sourceCompletion⟩⟩))
      elabCommand (← `(#verify_clean $vmCertificate))

elab_rules : command
  | `(sys_certify_resources from $path:str) => elaborateCertificate path false
  | `(sys_certify_scheduled_resources from $path:str) => elaborateCertificate path true

end FormalRV.QParamSpecSys.ResourceCertificateCommand
