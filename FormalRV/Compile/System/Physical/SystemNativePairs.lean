import FormalRV.Compile.System.Physical.SystemNativeLocality

/-! Decidable operand-based commutation for the native identity alphabet. This proves quantum
reordering only. Actual routing/decoder dependencies and opaque call ownership remain enforced
by the separate source and timed-trace certificates. -/
namespace FormalRV.Compile.SystemNativePairs

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemNativeIdentity SystemNativeLocality
open SystemInstrumentQuantum SystemInstrumentTransport SystemInstrumentOutcomes
open SystemPhysicalInstrument

variable {width : Nat}

def wires : Identity width → List (Fin width)
  | .single q _ | .measure q _ _ => [q]
  | .cnot c t => [c, t]
  | .prepare qs | .retire qs => qs
  | .service => []

def records : Identity width → List (FormalRV.QParamPPM.CReg × Nat)
  | .measure _ reg index => [(reg, index)]
  | _ => []

def Valid : Identity width → Prop
  | .cnot c t => c ≠ t
  | _ => True

instance (action : Identity width) : Decidable (Valid action) := by
  cases action <;> unfold Valid <;> infer_instance

theorem single_any (q : Fin width) (g : SignedEncoderPrimitives.Single)
    (right : Identity width) (valid : Valid right) (outside : q ∉ wires right) :
    SystemInstrumentOutcomes.Commutes (Identity.single q g).step right.step := by
  have away : ∀ p ∈ wires right, q ≠ p :=
    fun p member equal ↦ outside (equal.symm ▸ member)
  cases right with
  | single p otherGate =>
    exact unitaries _ _ (single_pad q p (away p (by simp [wires])) _ _)
  | cnot c t =>
    exact unitaries _ _ (cnot_right _ c t valid
      (single_pad q c (away c (by simp [wires])) _)
      (single_pad q t (away t (by simp [wires])) _))
  | prepare ps | retire ps =>
    exact SystemInstrumentCommutation.channels _ _ (unitary_resets _ ps
      (fun p member ↦ single_pad q p (away p member) _))
  | measure p reg index =>
    apply unitary_measurement _ _ (SignedPauliMatrix.opsMat_hermitian _ _) _ reg index
    change Commute (pad_u width (width - q.val - 1) (SignedEncoderPrimitives.gate g))
      (axisMat width [⟨p.val, .z⟩])
    rw [CanonicalInjectionAxes.axis width p .z]
    exact single_pad q p (away p (by simp [wires])) _ _
  | service => exact SystemNativeCommutation.service_right _

theorem cnot_any (c t : Fin width) (distinct : c ≠ t) (right : Identity width)
    (valid : Valid right) (outsideC : c ∉ wires right) (outsideT : t ∉ wires right) :
    SystemInstrumentOutcomes.Commutes (Identity.cnot c t).step right.step := by
  have away : ∀ q ∈ wires right, q ≠ c ∧ q ≠ t :=
    fun q member ↦ ⟨fun equal ↦ outsideC (equal ▸ member),
      fun equal ↦ outsideT (equal ▸ member)⟩
  cases right with
  | single q g =>
    have apart := away q (by simp [wires])
    exact unitaries _ _ (cnot_pad c t q distinct apart.1 apart.2 _)
  | cnot c' t' =>
    have hc := away c' (by simp [wires])
    have ht := away t' (by simp [wires])
    exact unitaries _ _ (cnot_right _ c' t' valid
      (cnot_pad c t c' distinct hc.1 hc.2) (cnot_pad c t t' distinct ht.1 ht.2))
  | prepare ps | retire ps =>
    exact SystemInstrumentCommutation.channels _ _ (unitary_resets _ ps
      (fun q member ↦ cnot_pad c t q distinct (away q member).1 (away q member).2))
  | measure q reg index =>
    apply unitary_measurement _ _ (SignedPauliMatrix.opsMat_hermitian _ _) _ reg index
    change Commute (applyMat width (.CX c.val t.val)) (axisMat width [⟨q.val, .z⟩])
    rw [CanonicalInjectionAxes.axis width q .z]
    exact cnot_pad c t q distinct (away q (by simp [wires])).1
      (away q (by simp [wires])).2 _
  | service => exact SystemNativeCommutation.service_right _

theorem resets_any (qs : List (Fin width)) (right : Identity width) (valid : Valid right)
    (disjoint : List.Disjoint qs (wires right)) :
    SystemInstrumentOutcomes.Commutes (Identity.retire qs).step right.step := by
  have away : ∀ q ∈ wires right, q ∉ qs := fun q hr hq ↦ disjoint hq hr
  cases right with
  | single q g =>
    exact fun state ↦ (single_any q g (.retire qs) trivial
      (away q (by simp [wires])) state).symm
  | cnot c t =>
    exact fun state ↦ (cnot_any c t valid (.retire qs) trivial
      (away c (by simp [wires])) (away t (by simp [wires])) state).symm
  | prepare ps | retire ps =>
    exact SystemInstrumentCommutation.channels _ _ (resets qs ps disjoint)
  | measure q reg index =>
    exact SystemNativeCommutation.retirement_measurement qs q (away q (by simp [wires])) reg index
  | service => exact SystemNativeCommutation.service_right _

theorem measurements_any (q : Fin width) (reg : FormalRV.QParamPPM.CReg) (index : Nat)
    (right : Identity width) (valid : Valid right) (outside : q ∉ wires right)
    (apart : (reg, index) ∉ records right) :
    SystemInstrumentOutcomes.Commutes (Identity.measure q reg index).step right.step := by
  cases right with
  | single p g =>
    have different : p ≠ q := (by simpa [wires] using outside : q ≠ p).symm
    exact fun state ↦ (single_any p g (.measure q reg index) trivial
      (by simpa [wires] using different) state).symm
  | cnot c t =>
    have different : q ≠ c ∧ q ≠ t := by simpa [wires] using outside
    exact fun state ↦ (cnot_any c t valid (.measure q reg index) trivial
      (by simpa [wires] using different.1.symm)
      (by simpa [wires] using different.2.symm) state).symm
  | prepare ps | retire ps =>
    exact fun state ↦ (SystemNativeCommutation.retirement_measurement ps q outside reg index
      state).symm
  | measure p reg' index' =>
    exact SystemNativeCommutation.measurements q p (by simpa [wires] using outside)
      reg reg' index index' (by simpa [records] using apart)
  | service => exact SystemNativeCommutation.service_right _

def check (left right : Identity width) : Bool :=
  decide (Valid left) && decide (Valid right) &&
    (wires left).all (fun q ↦ !(wires right).contains q) &&
    (records left).all (fun key ↦ !(records right).contains key)

theorem sound (left right : Identity width) (accepted : check left right = true) :
    SystemInstrumentOutcomes.Commutes left.step right.step := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨hl, hr⟩, quantum⟩, classicalRecords⟩ := accepted
  have separated : List.Disjoint (wires left) (wires right) := by
    intro q hl hr
    have fresh := List.all_eq_true.mp quantum q hl
    simp [List.contains_iff_mem, hr] at fresh
  have recordSeparation : List.Disjoint (records left) (records right) := by
    intro key hl hr
    have fresh := List.all_eq_true.mp classicalRecords key hl
    simp [List.contains_iff_mem, hr] at fresh
  cases left with
  | single q g => exact single_any q g right hr (fun h ↦ separated (by simp [wires]) h)
  | cnot c t =>
    exact cnot_any c t hl right hr (fun h ↦ separated (by simp [wires]) h)
      (fun h ↦ separated (by simp [wires]) h)
  | prepare qs | retire qs => exact resets_any qs right hr separated
  | measure q reg index =>
    exact measurements_any q reg index right hr (fun h ↦ separated (by simp [wires]) h)
      (fun h ↦ recordSeparation (by simp [records]) h)
  | service => exact SystemNativeCommutation.service_left _

#verify_clean single_any
#verify_clean cnot_any
#verify_clean resets_any
#verify_clean measurements_any
#verify_clean sound

end FormalRV.Compile.SystemNativePairs
