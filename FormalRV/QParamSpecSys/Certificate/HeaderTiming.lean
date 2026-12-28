import FormalRV.QParamSpecSys.Certificate.StructuredResources

/-!
# Timing parameters from the system header

This module reads all eight timing parameters from the actual system header, without defaults or a
second timing model: `hold` and `read`, with `read_sound`, `read_complete`, `read_iff` and
`matching_unique`. Required hold names must occur exactly once; the header predicate stays the
acceptance boundary. Frame bookkeeping keeps its independently declared hold
(`distinct_frame_preserved`), and the sample checks `missing_required_refused`,
`duplicate_required_refused` and `contradictory_duplicate_refused` exercise the refusals.

## File certificate and units

`certifyFile` returns the structured resource certificate paired with this timing table
(`certifyFile_eq`, `certifyFile_complete`, `certifyFile_sound`, `certificate_timing`). Machine
capacities and factory contracts stay explicit external assumptions. It follows the header
predicate's raw hold-number convention: callers must establish that the header uses nanoseconds. The
machine-block reader and cycle-unit validation are unchanged.
-/

namespace FormalRV.QParamSpecSys.HeaderTiming

open FormalRV.QParamSys.Parser

/-- A required hold has exactly one declaration. Missing and duplicate names both fail. -/
def hold (header : SysHeader) (name : String) : Option Nat :=
  match header.holds.filter (fun field ↦ field.1 == name) with
  | [(_, value)] => some value
  | _ => none

private def candidate (header : SysHeader) : Option SysParams := do
  let gate1q ← hold header "gate1q"
  let gate2q ← hold header "gate2q"
  let measure ← hold header "measure"
  let reset ← hold header "request_ancilla"
  let route ← hold header "transit"
  let decoder ← hold header "decode_syndrome"
  let magic ← hold header "request_magic"
  let frame ← hold header "pauli_frame_update"
  return ⟨gate1q, gate2q, measure, reset, route, decoder, magic, frame⟩

/-- Validate the reconstructed table with the same predicate used by every file certificate. -/
def read (header : SysHeader) : Option SysParams := do
  let timing ← candidate header
  if VerifiedResources.timingMatchesHeader timing header then some timing else none

theorem read_sound {header : SysHeader} {timing : SysParams}
    (accepted : read header = some timing) :
    VerifiedResources.timingMatchesHeader timing header = true := by
  unfold read at accepted
  obtain ⟨found, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · cases Option.some.inj accepted
    assumption
  · contradiction

/-- Any table admitted by the existing predicate is recovered exactly, in every field. -/
theorem read_complete {header : SysHeader} {timing : SysParams}
    (matching : VerifiedResources.timingMatchesHeader timing header = true) :
    read header = some timing := by
  have entries := matching
  simp only [VerifiedResources.timingMatchesHeader, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, beq_iff_eq] at entries
  rcases entries with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [read, candidate, hold, h1, h2, h3, h4, h5, h6, h7, h8,
    Option.bind_eq_bind, Option.bind_some, pure]
  simp only [matching, ite_true]

theorem read_iff (header : SysHeader) (timing : SysParams) :
    read header = some timing ↔ VerifiedResources.timingMatchesHeader timing header = true :=
  ⟨read_sound, read_complete⟩

/-- A matching header fixes every timing parameter, including the frame-update hold. -/
theorem matching_unique {header : SysHeader} {left right : SysParams}
    (hl : VerifiedResources.timingMatchesHeader left header = true)
    (hr : VerifiedResources.timingMatchesHeader right header = true) : left = right :=
  Option.some.inj ((read_complete hl).symm.trans (read_complete hr))

/-- Infer only timing; all admission and resource proof data comes from the existing checker. -/
def certifyFile (fuel : Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) :
    Option ((timing : SysParams) ×
      StructuredResources.FileCertificate timing supply factories file) :=
  do
    let timing ← read file.header
    let certificate ← StructuredResources.certifyFile fuel timing supply factories file
    return ⟨timing, certificate⟩

/-- This wrapper is exactly the existing checker at the timing table read from the header. -/
theorem certifyFile_eq (fuel : Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) (timing : SysParams)
    (accepted : read file.header = some timing) :
    certifyFile fuel supply factories file =
      (StructuredResources.certifyFile fuel timing supply factories file).map
        (fun certificate ↦ ⟨timing, certificate⟩) := by
  simp only [certifyFile, accepted, Option.bind_some, Option.bind_eq_bind]
  cases StructuredResources.certifyFile fuel timing supply factories file <;> rfl

/-- An existing successful file admission is preserved without reauthoring its timing table. -/
theorem certifyFile_complete (fuel : Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile) (timing : SysParams)
    (certificate : StructuredResources.FileCertificate timing supply factories file)
    (accepted : StructuredResources.certifyFile fuel timing supply factories file =
      some certificate) :
    certifyFile fuel supply factories file = some ⟨timing, certificate⟩ := by
  rw [certifyFile_eq fuel supply factories file timing
    (read_complete certificate.timingDeclared), accepted]
  rfl

/-- The old certificate type alone guarantees that its timing is this unique header reading. -/
theorem certificate_timing (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile)
    (certificate : (timing : SysParams) ×
      StructuredResources.FileCertificate timing supply factories file) :
    read file.header = some certificate.1 :=
  read_complete certificate.2.timingDeclared

/-- Successful wrapping preserves the exact old checker result, not merely its existence. -/
theorem certifyFile_sound (fuel : Nat) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (file : SysFile)
    (result : (timing : SysParams) ×
      StructuredResources.FileCertificate timing supply factories file)
    (accepted : certifyFile fuel supply factories file = some result) :
    read file.header = some result.1 ∧
      StructuredResources.certifyFile fuel result.1 supply factories file = some result.2 := by
  have reading := certificate_timing supply factories file result
  refine ⟨reading, ?_⟩
  rw [certifyFile_eq fuel supply factories file result.1 reading] at accepted
  rcases result with ⟨timing, certificate⟩
  cases old : StructuredResources.certifyFile fuel timing supply factories file with
  | none => simp [old] at accepted
  | some found =>
      simp only [old, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff,
        heq_eq_eq, true_and] at accepted
      simp only [accepted]

private def sampleTiming : SysParams := ⟨5, 7, 11, 3, 13, 17, 19, 23⟩

private def sampleHeader : SysHeader := { holds :=
  [("gate1q", 5), ("gate2q", 7), ("measure", 11), ("request_ancilla", 3),
    ("transit", 13), ("decode_syndrome", 17), ("request_magic", 19),
    ("pauli_frame_update", 23)] }

theorem distinct_frame_preserved : read sampleHeader = some sampleTiming ∧
    sampleTiming.gate1qNs = 5 ∧ sampleTiming.frameUpdateNs = 23 := by decide +kernel

theorem missing_required_refused : ∀ entry ∈ sampleHeader.holds,
    read { sampleHeader with
      holds := sampleHeader.holds.filter (fun field ↦ field.1 != entry.1) } = none := by
  decide +kernel

theorem duplicate_required_refused : ∀ entry ∈ sampleHeader.holds,
    read { sampleHeader with holds := sampleHeader.holds ++ [entry] } = none := by decide +kernel

theorem contradictory_duplicate_refused : ∀ entry ∈ sampleHeader.holds,
    read { sampleHeader with holds :=
      sampleHeader.holds ++ [(entry.1, entry.2 + 1)] } = none := by decide +kernel

theorem declaration_order_preserved :
    read { sampleHeader with holds := sampleHeader.holds.reverse } = some sampleTiming := by
  decide +kernel

/-- Unrelated metadata and hold names remain outside the existing required-field predicate. -/
theorem unrelated_fields_preserved : read { sampleHeader with
    d := some 3, react := some 100, factories := some 5, cycleNs := some 1000,
    claimedMeas := some 99, claimedMagic := some 42,
    holds := sampleHeader.holds ++ [("other", 7), ("other", 9)] } = some sampleTiming := by
  decide +kernel

#verify_clean read_sound
#verify_clean read_complete
#verify_clean read_iff
#verify_clean matching_unique
#verify_clean certifyFile_eq
#verify_clean certifyFile_complete
#verify_clean certificate_timing
#verify_clean certifyFile_sound
#verify_clean distinct_frame_preserved
#verify_clean missing_required_refused
#verify_clean duplicate_required_refused
#verify_clean contradictory_duplicate_refused
#verify_clean declaration_order_preserved
#verify_clean unrelated_fields_preserved

end FormalRV.QParamSpecSys.HeaderTiming
