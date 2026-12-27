import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Compile.Validation.TranslationValidation
import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
# Scoped QEC preparation witness for magic-state delivery

This module defines `QecPreparationWitness`, a scoped QEC preparation witness for the exact logical
allocation and magic-delivery pair at explicit source and system boundaries, checked by `read`. Both
suffixes are retained (`source_split`, `system_split`, `source_boundary`, `system_boundary`). The
physical port is read from the actual allocation and matched in full, including order, to the actual
delivery (`actual_delivery`, `code_and_extents`, `port_nonempty`, `indexed_operations`); logical-band
indices never determine physical ancilla offsets.

## Scope

The caller binds the supplied code to its source declaration. A same-width system request does not
identify an encoding. This witness proves neither whole-program translation correctness nor an injection
or a factory's encoded output state. Timing, workspace, availability and release remain the existing
resource certificate's obligations; factory-state meaning is external.
-/

namespace FormalRV.Compile.SystemMagicPreparation

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.System.SysProg (SysOp)
open FormalRV.QParamSpecSys

def blocks : MagicKind → Nat
  | .tState => 1
  | .cczState => 3
  | .autoCczState => 9

def stateCode : MagicKind → Nat
  | .tState => 0
  | .cczState => 1
  | .autoCczState => 2

/-- The exact two source leaves; only ordinary sequencing and explicit skips are flattened. -/
def sourcePair (species : MagicKind) (count : IdxExpr) (band : Band) : List Prog :=
  [.stmt (.alloc .logical band), .stmt (.magic species count (some band))]

/-- Preparation has no classical or adaptive side effects. Factory workspace remains explicit. -/
def metadata (allocation delivery : SysOp) : Bool :=
  !allocation.adaptive && allocation.reads.isEmpty && allocation.writes.isEmpty &&
    allocation.consumes.isEmpty && allocation.work.isEmpty &&
    !delivery.adaptive && delivery.reads.isEmpty && delivery.writes.isEmpty &&
    delivery.consumes.isEmpty &&
    (allocation.qubits ++ delivery.qubits ++ delivery.work).all
      (fun site ↦ site.pauli.isNone)

/-- Proof data describes one exact region, not an authorization for an arbitrary later use. -/
structure QecPreparationWitness (code : CodeBlock) (qecEnv : TranslationValidation.Environment)
    (sysEnv : String → Nat) (source : Prog) (ops : List SysOp)
    (sourceStart operationStart : Nat) where
  species : MagicKind
  band : Band
  count : IdxExpr
  sourceTail : List Prog
  sourceShape : source.spine.drop sourceStart = sourcePair species count band ++ sourceTail
  positiveCode : 0 < code.n
  singleLogical : code.k = 1
  validCode : CodeInterpretation.checkCode code = true
  singleDelivery : qecEnv.eval count = 1
  logicalExtent : qecEnv.eval band.hi = qecEnv.eval band.lo + blocks species
  allocation : SysOp
  delivery : SysOp
  allocationCount : IdxExpr
  systemTail : List SysOp
  systemShape : ops.drop operationStart = allocation :: delivery :: systemTail
  allocationKind : allocation.kind = .requestAncilla allocationCount
  deliveryKind : delivery.kind = .requestMagic (stateCode species)
  physicalCount : allocationCount.eval sysEnv = blocks species * code.n
  port : List Lifetimes.Key
  allocationPort : Lifetimes.allocationKeys sysEnv allocation = port
  deliveryPort : Lifetimes.keysOf sysEnv 1 delivery.qubits = port
  physicalWidth : port.length = blocks species * code.n
  distinctPort : port.Nodup
  ancillaPort : ∀ key ∈ port, key.1 = .anc
  cleanMetadata : metadata allocation delivery = true

/-- Read both adjacent pairs at the supplied boundaries and check every witness field. -/
def read (code : CodeBlock) (qecEnv : TranslationValidation.Environment)
    (sysEnv : String → Nat) (source : Prog) (ops : List SysOp)
    (sourceStart operationStart : Nat) :
    Option (QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :=
  match sourceShape : source.spine.drop sourceStart with
  | .stmt (.alloc .logical band) :: .stmt (.magic species count (some delivered)) :: sourceTail =>
    if sameBand : delivered = band then
      if codeFacts : 0 < code.n ∧ code.k = 1 ∧ CodeInterpretation.checkCode code = true ∧
          qecEnv.eval count = 1 ∧ qecEnv.eval band.hi = qecEnv.eval band.lo + blocks species then
        match systemShape : ops.drop operationStart with
        | allocation :: delivery :: systemTail =>
          match allocationKind : allocation.kind with
          | .requestAncilla allocationCount =>
            if deliveryKind : delivery.kind = .requestMagic (stateCode species) then
              let port := Lifetimes.allocationKeys sysEnv allocation
              if portFacts : allocationCount.eval sysEnv = blocks species * code.n ∧
                  Lifetimes.keysOf sysEnv 1 delivery.qubits = port ∧
                  port.length = blocks species * code.n ∧ port.Nodup ∧
                  (∀ key ∈ port, key.1 = .anc) ∧ metadata allocation delivery = true then
                some {
                  species := species, band := band, count := count, sourceTail := sourceTail
                  sourceShape := by simpa only [sameBand, sourcePair, List.cons_append,
                    List.nil_append] using! sourceShape
                  positiveCode := codeFacts.1
                  singleLogical := codeFacts.2.1
                  validCode := codeFacts.2.2.1
                  singleDelivery := codeFacts.2.2.2.1
                  logicalExtent := codeFacts.2.2.2.2
                  allocation := allocation, delivery := delivery, allocationCount := allocationCount
                  systemTail := systemTail, systemShape := systemShape
                  allocationKind := allocationKind, deliveryKind := deliveryKind
                  physicalCount := portFacts.1
                  port := port, allocationPort := rfl, deliveryPort := portFacts.2.1
                  physicalWidth := portFacts.2.2.1
                  distinctPort := portFacts.2.2.2.1
                  ancillaPort := portFacts.2.2.2.2.1
                  cleanMetadata := portFacts.2.2.2.2.2 }
              else none
            else none
          | _ => none
        | _ => none
      else none
    else none
  | _ => none

variable {code : CodeBlock} {qecEnv : TranslationValidation.Environment}
  {sysEnv : String → Nat} {source : Prog} {ops : List SysOp}
  {sourceStart operationStart : Nat}

/-- The source prefix, exact pair and remaining suffix cover the original source spine. -/
theorem source_split
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    source.spine = source.spine.take sourceStart ++
      sourcePair w.species w.count w.band ++ w.sourceTail := by
  calc
    source.spine = source.spine.take sourceStart ++ source.spine.drop sourceStart :=
      (List.take_append_drop sourceStart source.spine).symm
    _ = _ := by rw [w.sourceShape, List.append_assoc]

/-- The actual prefix, allocation, delivery and suffix cover the original operation list. -/
theorem system_split
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    ops = ops.take operationStart ++ [w.allocation, w.delivery] ++ w.systemTail := by
  calc
    ops = ops.take operationStart ++ ops.drop operationStart :=
      (List.take_append_drop operationStart ops).symm
    _ = _ := by rw [w.systemShape]; simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem source_boundary
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    sourceStart + 2 ≤ source.spine.length := by
  have extent := congrArg List.length w.sourceShape
  simp only [List.length_drop, sourcePair, List.length_append, List.length_cons,
    List.length_nil] at extent
  omega

theorem system_boundary
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    operationStart + 2 ≤ ops.length := by
  have extent := congrArg List.length w.systemShape
  simp only [List.length_drop, List.length_cons] at extent
  omega

/-- The physical count is the declared code width per logical block, not the logical offset. -/
theorem code_and_extents
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    CodeInterpretation.checkCode code = true ∧ 0 < code.n ∧ code.k = 1 ∧
      qecEnv.eval w.count = 1 ∧
      qecEnv.eval w.band.hi = qecEnv.eval w.band.lo + blocks w.species ∧
      w.allocationCount.eval sysEnv = blocks w.species * code.n ∧
      w.port.length = blocks w.species * code.n :=
  ⟨w.validCode, w.positiveCode, w.singleLogical, w.singleDelivery, w.logicalExtent,
    w.physicalCount, w.physicalWidth⟩

/-- The full ordered output is identical across allocation and species-specific delivery. -/
theorem actual_delivery
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    w.allocation.kind = .requestAncilla w.allocationCount ∧
      w.delivery.kind = .requestMagic (stateCode w.species) ∧
      Lifetimes.allocationKeys sysEnv w.allocation = w.port ∧
      Lifetimes.keysOf sysEnv 1 w.delivery.qubits = w.port ∧
      w.port.Nodup ∧ (∀ key ∈ w.port, key.1 = .anc) :=
  ⟨w.allocationKind, w.deliveryKind, w.allocationPort, w.deliveryPort,
    w.distinctPort, w.ancillaPort⟩

theorem port_nonempty
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    w.port ≠ [] := by
  intro empty
  have width := w.physicalWidth
  have positive := w.positiveCode
  rw [empty, List.length_nil] at width
  cases species : w.species <;> simp only [species, blocks] at width <;> omega

/-- The allocation and request are the exact indexed operations at the supplied boundary. -/
theorem indexed_operations
    (w : QecPreparationWitness code qecEnv sysEnv source ops sourceStart operationStart) :
    ops[operationStart]? = some w.allocation ∧ ops[operationStart + 1]? = some w.delivery := by
  have first := congrArg (fun list : List SysOp ↦ list[0]?) w.systemShape
  have second := congrArg (fun list : List SysOp ↦ list[1]?) w.systemShape
  simpa only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
    List.getElem?_cons_succ] using! And.intro first second

#verify_clean read
#verify_clean source_split
#verify_clean system_split
#verify_clean source_boundary
#verify_clean system_boundary
#verify_clean code_and_extents
#verify_clean actual_delivery
#verify_clean port_nonempty
#verify_clean indexed_operations

end FormalRV.Compile.SystemMagicPreparation
