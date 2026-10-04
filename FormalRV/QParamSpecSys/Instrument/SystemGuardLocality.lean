import FormalRV.QParamSpecSys.Instrument.SystemGuardCommutation
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentCommutation
import FormalRV.QParamSpecSys.Instrument.RecordChannelPrimitives

/-! Actual record footprints discharge guard stability. These contracts concern every complete
physical outcome, not one chosen Kraus effect. Selectors retain their original grouped XOR and
conjunction semantics. An explicit counterexample rules out swapping a selector's writer. -/
namespace FormalRV.QParamSpecSys.SystemGuardLocality
open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg
open SystemGuardCommutation SystemInstrumentOutcomes SystemInstrumentTransport
open RecordChannelSchedule SystemInstrumentQuantum
set_option autoImplicit false
variable {α : Type*}

def Preserves (keys : List Protocol.RecordKey) (step : Step α) : Prop :=
  ∀ state outputs, step state = .ok outputs → ∀ next ∈ outputs,
    Agree keys next.records state.records

theorem fold_reads (keys : List Protocol.RecordKey) (left right : Records)
    (same : Agree keys left right) (seed : Bool) :
    keys.foldl (fun bit key ↦ Bool.xor bit (read left key)) seed =
      keys.foldl (fun bit key ↦ Bool.xor bit (read right key)) seed := by
  induction keys generalizing seed with
  | nil => rfl
  | cons key keys ih =>
      simp only [List.foldl_cons, same key (by simp)]
      exact ih (fun k member ↦ same k (by simp [member])) _

theorem selected_agree (env : SystemInstrument.Environment) (bands : List RecordBand)
    (left right : Records) (same : Agree (Protocol.recordKeys env bands) left right) :
    SystemInstrument.selected env bands left = SystemInstrument.selected env bands right := by
  induction bands with
  | nil => rfl
  | cons band bands ih =>
      have first : Agree (Protocol.bandKeys env band) left right :=
        fun key member ↦ same key (List.mem_append_left _ member)
      have rest : Agree (Protocol.recordKeys env bands) left right :=
        fun key member ↦ same key (List.mem_append_right _ member)
      have restEq := ih rest
      change bands.all (SystemInstrument.parity env left) =
        bands.all (SystemInstrument.parity env right) at restEq
      simp only [SystemInstrument.selected, List.all_cons]
      rw [show SystemInstrument.parity env left band = SystemInstrument.parity env right band
        from fold_reads _ _ _ first false, restEq]

theorem selector_stable (env : SystemInstrument.Environment) (bands : List RecordBand)
    (step : Step α) (preserves : Preserves (Protocol.recordKeys env bands) step) :
    Stable (fun state ↦ SystemInstrument.selected env bands state.records) step :=
  fun state outputs ran next member ↦ selected_agree env bands _ _
    (preserves state outputs ran next member)

theorem channel_preserves (keys : List Protocol.RecordKey) (action : α → α) :
    Preserves keys (channel action) := by
  intro state outputs ran next member
  cases ran
  simp only [List.mem_singleton] at member
  subst next
  exact fun _ _ ↦ rfl

theorem sequence_preserves (keys : List Protocol.RecordKey) (a b : Step α)
    (first : Preserves keys a) (second : Preserves keys b) :
    Preserves keys (fun state ↦ follow (a state) b) := by
  intro state outputs ran next member key found
  exact stable_sequence (fun s ↦ read s.records key) a b
    (fun s out ok t mem ↦ first s out ok t mem key found)
    (fun s out ok t mem ↦ second s out ok t mem key found) state outputs ran next member

theorem guard_preserves (keys : List Protocol.RecordKey) (test : State α → Bool) (body : Step α)
    (preserves : Preserves keys body) : Preserves keys (guarded test body) := by
  intro state outputs ran next member key found
  exact stable_guard (fun s ↦ read s.records key) test body
    (fun s out ok t mem ↦ preserves s out ok t mem key found) state outputs ran next member

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem measurement_preserves (keys : List Protocol.RecordKey) (P : Matrix d d ℂ)
    (written : Protocol.RecordKey) (outside : written ∉ keys) :
    Preserves keys (SystemInstrumentQuantum.measure P (register written.1) written.2) := by
  intro state outputs ran next member
  cases ran
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp member
  intro key found
  change read (RecordChannelPrimitives.write state.records written bit) key = read state.records key
  rw [RecordChannelPrimitives.read_write, if_neg (by rintro rfl; exact outside found)]

/-- Disjoint record writes plus commuting observables justify guarded measurement swaps.
Each skipped body produces one branch, regardless of how many outcomes the body could produce. -/
theorem guarded_measurements (env : SystemInstrument.Environment)
    (leftBands rightBands : List RecordBand) (P Q : Matrix d d ℂ)
    (leftWrite rightWrite : Protocol.RecordKey)
    (different : (register leftWrite.1, leftWrite.2) ≠ (register rightWrite.1, rightWrite.2))
    (leftFrame : rightWrite ∉ Protocol.recordKeys env leftBands)
    (rightFrame : leftWrite ∉ Protocol.recordKeys env rightBands) (physical : Commute P Q) :
    Commutes
      (guarded (fun state ↦ SystemInstrument.selected env leftBands state.records)
        (SystemInstrumentQuantum.measure P (register leftWrite.1) leftWrite.2))
      (guarded (fun state ↦ SystemInstrument.selected env rightBands state.records)
        (SystemInstrumentQuantum.measure Q (register rightWrite.1) rightWrite.2)) :=
  guard_both _ _ _ _
    (selector_stable env leftBands _ (measurement_preserves _ Q rightWrite leftFrame))
    (selector_stable env rightBands _ (measurement_preserves _ P leftWrite rightFrame))
    (SystemInstrumentCommutation.measurements P Q physical _ _ _ _ different)

theorem guarded_channels (env : SystemInstrument.Environment)
    (leftBands rightBands : List RecordBand) (F G : α → α) (physical : Function.Commute F G) :
    Commutes
      (guarded (fun state ↦ SystemInstrument.selected env leftBands state.records) (channel F))
      (guarded (fun state ↦ SystemInstrument.selected env rightBands state.records) (channel G)) :=
  guard_both _ _ _ _
    (selector_stable env leftBands _ (channel_preserves _ G))
    (selector_stable env rightBands _ (channel_preserves _ F))
    (SystemInstrumentCommutation.channels F G physical)

/-- Actual unitary/projective instruments commute in exact outcome order under these matrix
conditions. The same rule applies to arbitrary entangled input density matrices. -/
theorem unitary_measure_exact {width : Nat}
    (U P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (hermitian : P.conjTranspose = P) (physical : Commute P U)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (state : FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :
    follow (SystemInstrumentQuantum.unitary U state) (SystemInstrumentQuantum.measure P reg index) =
      follow (SystemInstrumentQuantum.measure P reg index state)
        (SystemInstrumentQuantum.unitary U) := by
  change follow (channel (fun ρ ↦ U * ρ * U.conjTranspose) state)
    (SystemInstrumentQuantum.measure P reg index) =
      follow (SystemInstrumentQuantum.measure P reg index state)
        (channel (fun ρ ↦ U * ρ * U.conjTranspose))
  apply SystemInstrumentCommutation.channel_measure
    (fun ρ ↦ U * ρ * U.conjTranspose) P reg index
  intro bit ρ
  have projected : Commute (FormalRV.PauliRotation.projHalf P bit) U := by
    rw [FormalRV.QEC.Semantics.Instr.projHalf_norm]
    exact ((Commute.one_left U).smul_left _).add_left (physical.smul_left _)
  have swap := FormalRV.QParamSpec.Hoare.KrausCommutation.conjugations projected ρ
  rw [FormalRV.Compile.PreparationPositivity.projector_hermitian P hermitian bit] at swap
  exact swap

/-- Two versus three outcomes is observable even if all zero-weight branches are retained.
The first measurement overwrites c[0], so quantum commutation cannot justify moving it across
the other measurement's guard. No assumption about the input quantum matrix is needed. -/
theorem selector_writer_changes_outcome_count (P Q ρ : Matrix d d ℂ) :
    let state : FormalRV.QParamPPM.Instrument.State (Matrix d d ℂ) := ⟨ρ, fun _ _ ↦ false⟩
    let guardedRead := guarded (fun s ↦ s.records .c 0)
      (SystemInstrumentQuantum.measure Q .c 1)
    let writer := SystemInstrumentQuantum.measure P .c 0
    (follow (guardedRead state) writer).toOption.map List.length = some 2 ∧
      (follow (writer state) guardedRead).toOption.map List.length = some 3 := by
  constructor <;> rfl

theorem selector_writer_does_not_commute (P Q : Matrix d d ℂ) :
    ¬ Commutes (guarded (fun s ↦ s.records .c 0) (SystemInstrumentQuantum.measure Q .c 1))
      (SystemInstrumentQuantum.measure P .c 0) := by
  intro commutes
  have equal := congrArg (fun result ↦ result.toOption.map Multiset.card)
    (commutes ⟨0, fun _ _ ↦ false⟩)
  change (some 2 : Option Nat) = some 3 at equal
  cases equal

#verify_clean fold_reads
#verify_clean selected_agree
#verify_clean selector_stable
#verify_clean channel_preserves
#verify_clean sequence_preserves
#verify_clean guard_preserves
#verify_clean measurement_preserves
#verify_clean guarded_measurements
#verify_clean guarded_channels
#verify_clean unitary_measure_exact
#verify_clean selector_writer_changes_outcome_count
#verify_clean selector_writer_does_not_commute
end FormalRV.QParamSpecSys.SystemGuardLocality
