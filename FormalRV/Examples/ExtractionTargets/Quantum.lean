import FormalRV.Compile.System.Protocol.SystemCheckAddressing
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Compile.Extraction.DirectExtraction
import FormalRV.Examples.ExtractionTargets.ancilla1000
import FormalRV.Examples.ExtractionTargets.ancilla2000

namespace FormalRV.Examples.ExtractionTargets.Quantum
open FormalRV.Compile FormalRV.System.SysProg
open FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax FormalRV.QEC.Parametric
open FormalRV.Framework.PauliSem FormalRV.QEC.Semantics.CanonicalSurgery
open SystemSurgeryQuantum SystemSurgeryTensor
open scoped Kronecker
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def code := source.codes[0]'(by decide +kernel)
def allocation : Band := ⟨.lit 0, .lit 1⟩
def request : ExtractSite :=
  ⟨⟨"LogicalAncilla", .lit 0, .lit 0⟩, allocation, 1, some allocation, none⟩

theorem source_body : source.body.spine =
    [.stmt (.alloc .logical allocation), .stmt (.extract (.lit 1) (some request)),
      .stmt (.decode (.lit 1) (some (.cSyn, allocation)))] := by decide +kernel

theorem selected : ExtractionTargets.resolve "LogicData" none none (some request) =
    some (.direct request.eblk 1) := by decide +kernel

theorem code_valid : CodeInterpretation.checkCode code = true := by decide +kernel

-- No surgery is executed here. The disjoint carrier is an unused coordinate placeholder,
-- not an allocation or an additional qubit in either complete resource certificate.
def layout : SystemCheckAddressing.CheckedLayout :=
  ⟨⟨[(.anc, 0), (.anc, 1)], (.anc, 3), [(.anc, 2)]⟩, by decide +kernel⟩

theorem target_binding : layout.val.targets =
    (List.range code.n).map (fun i ↦ (.anc, request.eblk.blk.eval ancilla1000.program.env *
      code.n + i)) := by decide +kernel

def checkOps := ancilla1000.raw.drop 1 |>.take 7
def checks := (SystemSurgery.decodeChecks ancilla1000.program.env 1 checkOps).get
  (by decide +kernel)
def actual := checks[0]'(by decide +kernel)
def normalized := (SystemCheckAddressing.normalizeCheck layout actual).get (by decide +kernel)
def atoms := (SystemCheckAddressing.resolveWord layout false actual).get (by decide +kernel)
def word := (normalized.word 2 (SystemKeyCoordinates.canonical layout.val) false).get
  (by decide +kernel)
def observable := CodeInterpretation.denseOper code.n (code.stabs[0]'(by decide +kernel))

def decoder := ancilla1000.raw[9]'(by decide +kernel)

theorem complete_trace : ancilla1000.raw = ancilla1000.raw.take 1 ++ checkOps ++
    ancilla1000.raw.drop 8 := by decide +kernel

theorem source_records : actual.result = (.syndrome, request.edst.lo.eval
    ancilla1000.program.env) ∧ checks.length = code.stabs.length := by decide +kernel

theorem source_decoder : DirectExtraction.decoderMatches ancilla1000.program.env
    ⟨.lit 1, request, .lit 1, allocation⟩ decoder = true := by decide +kernel

theorem decode_after_extraction : ∀ op ∈ checkOps,
    op.startAt.toNs ancilla1000.program.env + opHoldNsAt ancilla1000.timing
      ancilla1000.program.env op.kind ≤ decoder.startAt.toNs ancilla1000.program.env := by
  decide +kernel

theorem explicit_release : (ancilla1000.raw[8]'(by decide +kernel)).kind =
    .releaseAncilla (.lit code.n) := by decide +kernel

theorem exact_check : SystemSurgery.decodeChecks ancilla1000.program.env 1 checkOps =
    some [actual] := by decide +kernel

theorem second_machine_same_check : SystemSurgery.decodeChecks ancilla2000.program.env 1
    (ancilla2000.raw.drop 1 |>.take 7) = some [actual] := by decide +kernel

theorem source_observable : normalized.observable 2
    (SystemKeyCoordinates.canonical layout.val) false = some observable := by decide +kernel

/-- The physical CY instructions implement the declared YY projector instrument on any input.
This is the local extraction branch; enclosing allocation, release and decoding are admitted
by the complete resource certificates for the same files. -/
theorem quantum_branch (ρ : Density 2) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout actual.basis b) *
      (SystemCheckPhase.wordMatrix 2 atoms * (ρ ⊗ₖ preparation actual.basis) *
        (SystemCheckPhase.wordMatrix 2 atoms).conjTranspose) *
      (1 ⊗ₖ readout actual.basis b))) =
      some (extractCheck (SignedPauliMatrix.signedMatrix 2 observable) ρ b) := by
  calc
    _ = checkBranch normalized 2 (SystemKeyCoordinates.canonical layout.val) false ρ b :=
      SystemCheckAddressing.primitive_branch layout false actual normalized atoms word
        (by decide +kernel) (by decide +kernel) (by decide +kernel) ρ b
    _ = _ := checkBranch_eq_extractCheck normalized 2
      (SystemKeyCoordinates.canonical layout.val) false observable source_observable
      (CodeInterpretation.denseOper_real _ _) ρ b

theorem data_substitution_refused : SystemKeyLayout.rename layout.val (.data, 0) = none := by
  decide +kernel

theorem overlapping_scratch_refused : SystemKeyLayout.read
    { layout.val with checks := [(.anc, 1)] } = none := by decide +kernel

#verify_clean source_body
#verify_clean selected
#verify_clean code_valid
#verify_clean target_binding
#verify_clean complete_trace
#verify_clean source_records
#verify_clean source_decoder
#verify_clean decode_after_extraction
#verify_clean explicit_release
#verify_clean exact_check
#verify_clean second_machine_same_check
#verify_clean source_observable
#verify_clean quantum_branch
#verify_clean data_substitution_refused
#verify_clean overlapping_scratch_refused
end FormalRV.Examples.ExtractionTargets.Quantum
