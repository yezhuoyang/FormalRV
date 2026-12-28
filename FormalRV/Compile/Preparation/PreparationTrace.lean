import FormalRV.Compile.Execution.ObservedPreparationExecution
import FormalRV.Compile.Preparation.PreparationStates

/-!
# Branch-weight preservation of preparation and observation

Physical preparation and observation must preserve branch weights. Kraus completeness supplies this
globally (`gram`, `TracePreserving`, `trace_preserving_iff`, `carrier_tracePreserving`), and a
finite Gram/projector equation supplies it on the checked code space (`projector`,
`GramCertificate`, `GramCertificate.preserves`, `GramCertificate.globalSpace`). Typed isometric
delivery preserves the normalization of each named magic state (`DeliveryNormalized`). None of these
facts follows merely from an observation diagram or preservation of stabilizer checks.
-/

namespace FormalRV.Compile.PreparationTrace

open FormalRV.QParamPPM
open PreparationExecution ObservedPreparationExecution
open scoped BigOperators

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]

noncomputable def gram (a : Kraus P L) : Matrix P P ℂ :=
  ∑ i, (a.operator i).conjTranspose * a.operator i

def TracePreserving (a : Kraus P L) : Prop := gram a = 1

def TracePreservingOn (a : Kraus P L) (domain : Matrix P P ℂ → Prop) : Prop :=
  ∀ ρ, domain ρ → Matrix.trace (a.run ρ) = Matrix.trace ρ

omit [DecidableEq P] in
theorem run_trace (a : Kraus P L) (ρ : Matrix P P ℂ) :
    Matrix.trace (a.run ρ) = Matrix.trace (gram a * ρ) := by
  simp only [Kraus.run, gram, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Matrix.trace_mul_cycle (a.operator i) ρ (a.operator i).conjTranspose

theorem trace_preserving_iff (a : Kraus P L) :
    TracePreserving a ↔ ∀ ρ, Matrix.trace (a.run ρ) = Matrix.trace ρ := by
  constructor
  · intro h ρ
    rw [run_trace, h, Matrix.one_mul]
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro ρ
    rw [← run_trace, h, Matrix.one_mul]

theorem TracePreserving.on {a : Kraus P L} (h : TracePreserving a)
    (domain : Matrix P P ℂ → Prop) :
    TracePreservingOn a domain := fun ρ _ ↦ (trace_preserving_iff a).mp h ρ

omit [DecidableEq P] in
theorem trace_submatrix_equiv {Q : Type*} [Fintype Q] (e : Q ≃ P) (M : Matrix P P ℂ) :
    Matrix.trace (M.submatrix e e) = Matrix.trace M :=
  Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

omit [DecidableEq P] in
theorem carrier_trace (carrier : Carrier P species)
    (hE : carrier.encoder.conjTranspose * carrier.encoder = 1) (ρ : Matrix P P ℂ) :
    Matrix.trace (carrier.targetChannel ρ) = Matrix.trace ρ := by
  have hψ := PreparationStates.encoded_normalized carrier.encoder hE (ket species)
    (PreparationStates.ket_normalized species)
  rw [Carrier.targetChannel, trace_submatrix_equiv,
    deliver_trace carrier.prepared hψ, trace_submatrix_equiv]

theorem carrier_tracePreserving (carrier : Carrier P species)
    (hE : carrier.encoder.conjTranspose * carrier.encoder = 1) :
    TracePreserving (carrierKraus carrier) := by
  apply (trace_preserving_iff _).mpr
  intro ρ
  rw [carrierKraus_run]
  exact carrier_trace carrier hE ρ

/-- The exact typed delivery map must preserve every logical input, not just stabilizer signs. -/
def DeliveryNormalized (services : DeliveryModel P) (action : TargetExecution.Action) : Prop :=
  match action with
  | .preparation species family band =>
      (services species family band).encoder.conjTranspose *
        (services species family band).encoder = 1
  | _ => True

noncomputable def projector (checks : List (Matrix P P ℂ)) : Matrix P P ℂ :=
  (checks.map fun S ↦ (1 / 2 : ℂ) • (1 + S)).prod

theorem projector_fixed (checks : List (Matrix P P ℂ)) (ρ : Matrix P P ℂ)
    (hρ : ∀ S ∈ checks, S * ρ = ρ) : projector checks * ρ = ρ := by
  induction checks with
  | nil => simp [projector]
  | cons S rest ih =>
      have hS := hρ S List.mem_cons_self
      have hr := ih (fun T hT ↦ hρ T (List.mem_cons_of_mem S hT))
      simp only [projector, List.map_cons, List.prod_cons, Matrix.mul_assoc] at ⊢
      change ((1 / 2 : ℂ) • (1 + S)) * (projector rest * ρ) = ρ
      rw [hr, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hS]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring

/-- This finite equation allows code-space decoding that need not preserve trace off the code. -/
structure GramCertificate (a : Kraus P L) (checks : List (Matrix P P ℂ)) : Type where
  equation : gram a * projector checks = projector checks

theorem GramCertificate.preserves {a : Kraus P L} {checks : List (Matrix P P ℂ)}
    (c : GramCertificate a checks) :
    TracePreservingOn a (fun ρ ↦ ∀ S ∈ checks, S * ρ = ρ) := by
  intro ρ hρ
  have hP := projector_fixed checks ρ hρ
  rw [run_trace, ← hP, ← Matrix.mul_assoc, c.equation, hP]

def TracePreserving.certificate {a : Kraus P L} (h : TracePreserving a)
    (checks : List (Matrix P P ℂ)) :
    GramCertificate a checks :=
  ⟨by rw [h, Matrix.one_mul]⟩

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem GramCertificate.globalSpace {width : Nat} {a : Kraus (Fin (2 ^ width)) L}
    (c : GramCertificate a (AddressedExecution.checks code width place inventory)) :
    TracePreservingOn a (AddressedExecution.GlobalSpace code width place inventory) :=
  fun ρ hρ ↦ c.preserves ρ (fun S hS ↦ (hρ S hS).1)

#verify_clean run_trace
#verify_clean trace_preserving_iff
#verify_clean TracePreserving.on
#verify_clean trace_submatrix_equiv
#verify_clean carrier_trace
#verify_clean carrier_tracePreserving
#verify_clean projector_fixed
#verify_clean GramCertificate.preserves
#verify_clean TracePreserving.certificate
#verify_clean GramCertificate.globalSpace

end FormalRV.Compile.PreparationTrace
