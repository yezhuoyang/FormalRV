import FormalRV.Compile.FileCertificate.FileExecution
import FormalRV.Compile.FileCertificate.DynamicFileQuantum
import FormalRV.Compile.Register.Cursor.CursorDeclaredInput
import FormalRV.Compile.FileCertificate.InventoryExecutionProperties

/-!
# Automatic quantum evidence for complete files, sparse and dense

This module produces automatic quantum evidence for complete files with initially unallocated source scratch,
for sparse allocation replay (`certifySparse`, `certifySparse_complete`) and from dense certificates
(`ofDense`, `certify`, `dense_complete`, `sparse_complete`). All quantum maps are generated
(`Certificate.encoder`, `Certificate.sourceEncoder`, `Certificate.isometry`, `Certificate.initial`);
acceptance checks finite source bounds and cursor layouts, and `Certificate.correct` states the execution
result.
-/

namespace FormalRV.Compile.FileQuantum

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (SourceFile File)
open AddressedPauliMatrix TranslationValidation

structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (width dataCapacity sourceWidth : Nat) (place : Placement) (inventory : List GroundFactor)
    (loopBudget callFuel syntaxBudget : Nat) where
  structural : FileStructure.Certificate source target environment width place inventory
    loopBudget callFuel syntaxBudget
  declared : FormalRV.Shor.Program.GateLang.GExpr
  declared_eq : source.progQubits = some declared
  inputBounds : environment.dataOffset + declared.eval environment.vars environment.arrays ≤
    dataCapacity
  capacity : dataCapacity ≤ sourceWidth
  sourceChecked : CanonicalPreparation.check dataCapacity sourceWidth
    (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
      structural.body) = true
  cursor : CursorLogicalLayout.Certificate structural.code dataCapacity sourceWidth inventory
    (DynamicFileStructure.initialCursor environment).ports
  separate : environment.dataFamily ≠ "LogicalAncilla"
  empty : environment.ancilla = fun _ ↦ none

def certifySparse (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat) :
    Except String (Certificate source target environment width dataCapacity sourceWidth place
      inventory loopBudget callFuel syntaxBudget) := do
  let structural ← FileStructure.certify source target environment width place inventory
    loopBudget callFuel syntaxBudget
  match hd : source.progQubits with
  | none => throw "dynamic quantum: missing declared source input"
  | some declared =>
    if hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤
        dataCapacity then
      if hc : dataCapacity ≤ sourceWidth then
        if hf : environment.dataFamily ≠ "LogicalAncilla" then
          if hs : CanonicalPreparation.check dataCapacity sourceWidth
              (SourceExecution.expand source.gadgets callFuel
                (CheckedExecution.sourceContext environment) structural.body) = true then
            let cursor ← CursorLogicalLayout.generate structural.code dataCapacity sourceWidth
              inventory (DynamicFileStructure.initialCursor environment).ports
            return ⟨structural, declared, hd, hb, hc, hs, cursor, hf, empty⟩
          else throw "dynamic quantum: unsupported source leaf or out-of-bounds source port"
        else throw "dynamic quantum: data and fresh resource families coincide"
      else throw "dynamic quantum: source register omits data capacity"
    else throw "dynamic quantum: declared source input exceeds data capacity"

theorem certifySparse_complete (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat)
    (s : FileStructure.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (hs : FileStructure.certify source target environment width place inventory
      loopBudget callFuel syntaxBudget = .ok s)
    (hd : source.progQubits = some declared)
    (hb : environment.dataOffset + declared.eval environment.vars environment.arrays ≤ dataCapacity)
    (hc : dataCapacity ≤ sourceWidth) (hf : environment.dataFamily ≠ "LogicalAncilla")
    (hq : CanonicalPreparation.check dataCapacity sourceWidth
      (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
        s.body) = true)
    (hi : (CursorLogicalLayout.generate s.code dataCapacity sourceWidth inventory
      (DynamicFileStructure.initialCursor environment).ports).isOk = true) :
    (certifySparse source target environment empty width dataCapacity sourceWidth place inventory
      loopBudget callFuel syntaxBudget).isOk = true := by
  cases hg : CursorLogicalLayout.generate s.code dataCapacity sourceWidth inventory
      (DynamicFileStructure.initialCursor environment).ports with
  | error message => simp [hg, Except.isOk, Except.toBool] at hi
  | ok cursor =>
    simp only [certifySparse, hs, Bind.bind, Except.bind]
    split
    · rename_i absent
      simp [hd] at absent
    · rename_i actual ha
      have he : actual = declared := Option.some.inj (ha.symm.trans hd)
      subst actual
      simp [hb, hc, hf, hq, hg, Pure.pure, Except.pure, Except.isOk, Except.toBool]

variable {source : SourceFile} {target : File} {environment : Environment}
  {width dataCapacity sourceWidth : Nat} {place : Placement} {inventory : List GroundFactor}
  {loopBudget callFuel syntaxBudget : Nat}
  (c : Certificate source target environment width dataCapacity sourceWidth place inventory
    loopBudget callFuel syntaxBudget)

def Certificate.inputWidth := c.declared.eval environment.vars environment.arrays

theorem Certificate.ready : CursorReachability.Available c.structural.code dataCapacity sourceWidth
    inventory (DynamicFileStructure.initialCursor environment) := by
  refine ⟨⟨c.separate, ?_⟩, ⟨c.cursor⟩⟩
  intro source port h
  change environment.ancilla source = some port at h
  rw [c.empty] at h
  contradiction

noncomputable def Certificate.encoder := CursorDeclaredInput.encoder c.cursor environment.dataOffset
  c.inputWidth c.inputBounds c.capacity c.structural.physicalLayout c.structural.block

noncomputable def Certificate.sourceEncoder := CursorDeclaredInput.sourceEncoder
  environment.dataOffset c.inputWidth c.inputBounds c.capacity

theorem Certificate.isometry : c.encoder.conjTranspose * c.encoder = 1 :=
  CursorDeclaredInput.isometry c.cursor environment.dataOffset c.inputWidth c.inputBounds c.capacity
    c.structural.physicalLayout c.structural.block

theorem Certificate.initial (ρ : Density c.inputWidth) :
    (CursorRegister.observation c.cursor c.structural.physicalLayout c.structural.block).run
        (EncodingIsometry.encodeDensity c.encoder ρ) =
      EncodingIsometry.encodeDensity c.sourceEncoder ρ :=
  CursorDeclaredInput.recovers c.cursor environment.dataOffset c.inputWidth c.inputBounds c.capacity
    c.structural.physicalLayout c.structural.block ρ

theorem Certificate.correct (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density c.inputWidth) :
    let start : GuardedObservation.State (Density width) :=
      ⟨DynamicFileStructure.initialCursor environment,
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets
      syntaxBudget callFuel (CheckedExecution.targetContext environment) target.body
        start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth)
      source.gadgets callFuel
      (CheckedExecution.sourceContext environment) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := dataCapacity)
        (sourceWidth := sourceWidth) c.structural initial)) ∧
    (∀ next ∈ outputs,
      DynamicPreparationSimulation.Invariant
        (AddressedExecution.GlobalSpace c.structural.code width place inventory)
        c.structural.replay.after next ∧
      CursorReachability.Available c.structural.code dataCapacity sourceWidth inventory
        next.cursor) ∧
    (∀ event : (CReg → Nat → Bool) → Bool,
      ExecutionObservation.eventWeight event (outputs.map
        (FileExecution.observation (dataCapacity := dataCapacity)
          (sourceWidth := sourceWidth) c.structural initial)) =
      ExecutionObservation.eventWeight event (outputs.map (fun next ↦
        ExecutionSimulation.observe next.cursor.records initial next.physical))) := by
  let start : GuardedObservation.State (Density width) :=
    ⟨DynamicFileStructure.initialCursor environment,
      ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
  have hv := CursorDeclaredInput.globalSpace c.cursor environment.dataOffset c.inputWidth
    c.inputBounds c.capacity c.structural.physicalLayout c.structural.block ρ
  have result := FileExecution.correct c.structural c.sourceChecked c.ready initial start
    ⟨rfl, hv⟩
  have ho : FileExecution.observation (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) c.structural initial start =
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ := by
    change ObservedPreparationExecution.observeState
      (CursorObservationFamily.generate c.structural.code dataCapacity sourceWidth width place
        inventory c.structural.physicalLayout c.structural.block
          (DynamicFileStructure.initialCursor environment).ports.addressing)
      {} initial start.physical = _
    rw [CursorObservationFamily.exact c.cursor c.structural.physicalLayout c.structural.block]
    change (⟨(CursorRegister.observation c.cursor c.structural.physicalLayout
      c.structural.block).run (EncodingIsometry.encodeDensity c.encoder ρ), initial⟩ :
        Instrument.State (Density sourceWidth)) = _
    rw [c.initial]
  rw [ho] at result
  simpa only [c.structural.sourceBody, Option.getD_some] using! result

#verify_clean Certificate.correct
#verify_clean certifySparse_complete
#verify_clean certifySparse
#verify_clean Certificate.ready
#verify_clean Certificate.isometry
#verify_clean Certificate.initial

/-- Embed a consecutive-allocation certificate in the common sparse-capable receipt. -/
def ofDense (c : DynamicFileQuantum.Certificate source target environment
    width dataCapacity sourceWidth place inventory loopBudget callFuel syntaxBudget) :
    Certificate source target environment width dataCapacity sourceWidth place inventory
      loopBudget callFuel syntaxBudget :=
  ⟨FileStructure.ofDense c.structural, c.declared, c.declared_eq, c.inputBounds, c.capacity,
    c.sourceChecked, c.cursor, c.separate, c.empty⟩

/-- Common producer: preserve previously accepted receipts and certify allocation gaps through
the same code, whole-file, physical-action and canonical-source checks. -/
def certify (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat) :
    Except String (Certificate source target environment width dataCapacity sourceWidth place
      inventory loopBudget callFuel syntaxBudget) :=
  match DynamicFileQuantum.certify source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget with
  | .ok receipt => .ok (ofDense receipt)
  | .error _ => certifySparse source target environment empty width dataCapacity sourceWidth
      place inventory loopBudget callFuel syntaxBudget

theorem dense_complete (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat)
    (accepted : (DynamicFileQuantum.certify source target environment empty width dataCapacity
      sourceWidth place inventory loopBudget callFuel syntaxBudget).isOk = true) :
    (certify source target environment empty width dataCapacity sourceWidth place inventory
      loopBudget callFuel syntaxBudget).isOk = true := by
  cases old : DynamicFileQuantum.certify source target environment empty width dataCapacity
      sourceWidth place inventory loopBudget callFuel syntaxBudget with
  | error message => simp [old, Except.isOk, Except.toBool] at accepted
  | ok receipt => simp [certify, old, Except.isOk, Except.toBool]

#verify_clean ofDense
#verify_clean certify
#verify_clean dense_complete

theorem sparse_complete (source : SourceFile) (target : File) (environment : Environment)
    (empty : environment.ancilla = fun _ ↦ none) (width dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat)
    (accepted : (certifySparse source target environment empty width dataCapacity
      sourceWidth place inventory loopBudget callFuel syntaxBudget).isOk = true) :
    (certify source target environment empty width dataCapacity sourceWidth place inventory
      loopBudget callFuel syntaxBudget).isOk = true := by
  cases old : DynamicFileQuantum.certify source target environment empty width dataCapacity
      sourceWidth place inventory loopBudget callFuel syntaxBudget with
  | error message => simpa only [certify, old] using! accepted
  | ok receipt => simp [certify, old, Except.isOk, Except.toBool]

#verify_clean sparse_complete

theorem ofDense_encoder (c : DynamicFileQuantum.Certificate source target environment
    width dataCapacity sourceWidth place inventory loopBudget callFuel syntaxBudget) :
    (ofDense c).encoder = c.encoder := rfl

theorem ofDense_execution (c : DynamicFileQuantum.Certificate source target environment
    width dataCapacity sourceWidth place inventory loopBudget callFuel syntaxBudget)
    (state : GuardedObservation.State (Density width)) :
    (ofDense c).structural.replay.plan.run (FileExecution.leaf (ofDense c).structural) state =
      c.structural.replay.plan.run (CursorFileExecution.leaf c.structural) state := rfl

#verify_clean ofDense_encoder
#verify_clean ofDense_execution

end FormalRV.Compile.FileQuantum

