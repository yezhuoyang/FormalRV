import FormalRV.Examples.Grover.CompilationInputChecks
import FormalRV.Examples.Grover.CompiledTheorem
import FormalRV.Examples.Grover.ProgramModel

/-! Public meanings and proofs of all eight declarations in the actual Grover file.
The same locally constructed junk map is used for compilation and frame closure. -/
set_option autoImplicit false
namespace FormalRV.Examples.Grover.CompilationChecks
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.RegionComposition FormalRV.QParamSpecPPM.Junk
open FormalRV.Examples.Grover.CompilationInputChecks
open FormalRV.Examples.Grover.ActualParsedOutcomes
open FormalRV.Examples.Grover.Spec (groverEnv)

abbrev Check := QParamSpecPPM.CompilationChecks.Check

def slots (n k : Nat) : Nat := 3*n+k*ProgramNumeric.width n
def ancBase (n rec : Nat) : Nat := rec+2*n
def recordBase (n k rec : Nat) : Nat := ancBase n rec+slots n k
def parity (n k rec : Nat) : Nat := ancBase n rec+4*slots n k
def recordEnd (n k rec : Nat) : Nat := recordBase n k rec+3*slots n k
def clean (n k rec : Nat) : List Nat := pool (parity n k rec) (recordBase n k rec) (recordEnd n k rec)
def retained (n rec : Nat) : List Nat := List.range (rec+2*n)

noncomputable def targetModel (dim n k s anc rec : Nat) : BaseCom dim :=
  ProgramNumeric.command dim n k s anc rec (ancBase n rec) (recordBase n k rec) (parity n k rec)

noncomputable def executionPins (dim n k s anc rec : Nat) : Prop :=
  (FormalRV.QParam.elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
      [] dim (groverEnv n k s anc rec) 0 = some (ProgramSource.command dim n k s anc rec) ∧
  QParamSpecPPM.ScopedCompilation.compiledExecutable ScopedCompilation.sourceGadgets 1024
      (.var "__AB") (.var "__MB") (.var "__M") ScopedCompilation.source =
    QParamSpecPPM.ScopedCompilation.executable ScopedArtifact.body.file.gadgets 1024
      (.var "__AB") (.var "__MB") (.var "__M") ScopedArtifact.body.file.prog ∧
  ∃ actual : BaseCom dim,
    ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
      (.lit (ancBase n rec)) (.lit (recordBase n k rec)) (.lit (parity n k rec))
      (groverEnv n k s anc rec) ScopedArtifact.body.file.prog=some actual ∧
    ∀ ρ, c_eval actual ρ=c_eval (targetModel dim n k s anc rec) ρ

noncomputable def meaning (F dim n k s anc rec : Nat) (J : DensityMat dim→DensityMat dim) : Check→Prop
  | .sourceSpec =>
      specTriple grProgramReq reviewed_defs F (context dim n k s anc rec) dim
        (ProgramSource.command dim n k s anc rec) ∧
      specCregOf grProgramReq reviewed_defs F (context dim n k s anc rec) dim
        (ProgramSource.command dim n k s anc rec) ∧
      specOutcomesOf grProgramReq reviewed_defs F (context dim n k s anc rec) dim
        (ProgramSource.command dim n k s anc rec)
  | .parameterBindings =>
      ApproximateObligation.ContextFor dim (groverEnv n k s anc rec) [] (context dim n k s anc rec) ∧
      ApproximateObligation.circProgramInputsBound (groverEnv n k s anc rec) [] ScopedCompilation.source ∧
      ∀ c, targetCircuit (ancBase n rec) (recordBase n k rec) (parity n k rec)=some c →
        ApproximateObligation.circProgramInputsBound (groverEnv n k s anc rec) [] c
  | .executionPins => executionPins dim n k s anc rec
  | .localCompilation => Capsule dim (rec+2*n) (parity n k rec) (recordBase n k rec) (recordEnd n k rec)
      (targetModel dim n k s anc rec) (ProgramSource.command dim n k s anc rec) J
  | .cleanResources => ∀ pre, reviewed.assumes=some pre →
      CleanOn dim (clean n k rec) (inputDensity reviewed_defs F (context dim n k s anc rec) dim pre)
  | .localFrame =>
      CheckedCompilation.FrameClosedOn dim (retained n rec) (clean n k rec) J ∧
      ∀ pre, reviewed.assumes=some pre → CleanOn dim (clean n k rec)
        (c_eval (ProgramSource.command dim n k s anc rec)
          (inputDensity reviewed_defs F (context dim n k s anc rec) dim pre))
  | .errorBudget => reviewed_outcomeError=none ∧
      ∀ post, reviewed.ensures=some post →
        errorWellFormed reviewed_defs F (context dim n k s anc rec) post ∧
        errorValue reviewed_defs F (context dim n k s anc rec) post=0
  | .preservedClauses => SameClauses grProgramReq reviewed ∧
      ResourceColumn.Correct CompiledResources.column ScopedArtifact.body
        ScopedArtifact.body.ancWidth ScopedArtifact.body.file.cwidth

noncomputable def Verified (F dim n k s anc rec : Nat) : Prop :=
  ∃ J : DensityMat dim→DensityMat dim,
    QParamSpecPPM.CompilationChecks.Satisfies (meaning F dim n k s anc rec J) reviewed_checks

theorem execution_pins (dim n k s anc rec : Nat) (hn : 2≤n) : executionPins dim n k s anc rec := by
  refine ⟨ProgramSource.lowering dim n k s anc rec hn,ScopedCompilation.executable_pin,?_⟩
  obtain ⟨actual,hd,he⟩ := ProgramAllocated.denotes (groverEnv n k s anc rec) [] dim
    (ancBase n rec) (recordBase n k rec) (parity n k rec)
  exact ⟨actual,hd,fun ρ => (he ρ).trans
    (by simpa only [groverEnv,nexpr_eval] using ProgramModel.channel (groverEnv n k s anc rec) [] dim (ancBase n rec) (recordBase n k rec) (parity n k rec) hn ρ)⟩

theorem verified (F dim n k s anc rec : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (hfit : parity n k rec+1≤dim) : Verified F dim n k s anc rec := by
  obtain ⟨J,hc⟩ := ProgramCertificate.closed dim n k s anc rec
    (ancBase n rec) (recordBase n k rec) (parity n k rec) hn ha har
    (by simp [ancBase]) (by dsimp [ancBase,recordBase,slots]; omega)
    (by dsimp [recordBase,parity,slots]; omega) (by omega)
  have hcols : Capsule dim (rec+2*n) (parity n k rec) (recordBase n k rec) (recordEnd n k rec)
      (targetModel dim n k s anc rec) (ProgramSource.command dim n k s anc rec) J := hc
  have hW := pool_bounds dim (parity n k rec) (recordBase n k rec) (recordEnd n k rec)
    hcols.record_before hcols.syndrome_lt
  have hinput : ∀ pre, reviewed.assumes=some pre →
      CleanOn dim (clean n k rec) (inputDensity reviewed_defs F (context dim n k s anc rec) dim pre) := by
    intro pre hp
    rw [row_pin,CompiledSpec.input_pin] at hp
    cases Option.some.inj hp
    rw [defs_pin]
    exact CompiledSpec.clean_input F dim n k s anc rec _ hW
  refine ⟨J,declarations_complete,?_⟩
  intro check _
  cases check with
  | sourceSpec =>
      have hsd : rec+n+n≤dim := by
        have := hcols.record_after; have := hcols.ordered
        have := hcols.record_before; have := hcols.syndrome_lt; omega
      have hs' := source_specs F dim n k s anc rec hf hn ha har hsd hs
        (ProgramSource.command dim n k s anc rec) (ProgramSource.lowering dim n k s anc rec hn)
      change specTriple _ _ _ _ _ _ ∧ specCregOf _ _ _ _ _ _ ∧ specOutcomesOf _ _ _ _ _ _
      rw [defs_pin]
      refine ⟨hs'.1,?_,hs'.2⟩
      change ∀ p∈([] : List (Band×SExpr)), _
      simp
  | parameterBindings => exact context_and_inputs dim n k s anc rec (ancBase n rec) (recordBase n k rec) (parity n k rec)
  | executionPins => exact execution_pins dim n k s anc rec hn
  | localCompilation => exact hcols
  | cleanResources => exact hinput
  | localFrame =>
      refine ⟨hcols.frame _ (fun w hw => List.mem_range.mp hw),?_⟩
      intro pre hp
      exact hcols.source_preserves _ _ hcols.record_after hcols.record_before _ (hinput pre hp)
  | errorBudget =>
      change reviewed_outcomeError=none ∧ _
      rw [defs_pin]
      exact ⟨outcome_budget_pin,quantum_budget F dim n k s anc rec⟩
  | preservedClauses => exact ⟨same_clauses,CompiledResources.complete_resource_column⟩

theorem Verified.sound {F dim n k s anc rec : Nat} (h : Verified F dim n k s anc rec)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denoteExact ScopedArtifact.body.file.gadgets 1024 [] dim
        (.lit (ancBase n rec)) (.lit (recordBase n k rec)) (.lit (parity n k rec))
        (groverEnv n k s anc rec) ScopedArtifact.body.file.prog=some actual ∧
      ClassicalTransfer.approxFullTriple reviewed reviewed_defs F (context dim n k s anc rec) dim actual ∧
      approxSpecOutcomesOf reviewed reviewed_outcomeError reviewed_defs F
        (context dim n k s anc rec) dim actual ∧
      ResourceColumn.Correct CompiledResources.column ScopedArtifact.body
        ScopedArtifact.body.ancWidth ScopedArtifact.body.file.cwidth := by
  obtain ⟨J,h⟩ := h
  have hc : Capsule dim (rec+2*n) (parity n k rec) (recordBase n k rec) (recordEnd n k rec)
      (targetModel dim n k s anc rec) (ProgramSource.command dim n k s anc rec) J := h.get .localCompilation
  obtain ⟨hsource,_,actual,hd,he⟩ := h.get .executionPins
  have hactual := hc.congr he (fun _ => rfl) hc.source_fresh
  refine ⟨actual,hd,?_,?_,(h.get .preservedClauses).2⟩
  · rw [row_pin,defs_pin]
    exact CompiledSpec.full_of_capsule F dim n k s anc rec (parity n k rec)
      (recordBase n k rec) (recordEnd n k rec) hf hn ha har hs actual _ J hsource hactual
  · rw [row_pin,defs_pin,outcome_budget_pin]
    exact CompiledSpec.outcomes_of_capsule F dim n k s anc rec (parity n k rec)
      (recordBase n k rec) (recordEnd n k rec) hf hn ha har hs actual _ J hsource hactual

#verify_clean execution_pins
#verify_clean verified
#verify_clean Verified.sound
end FormalRV.Examples.Grover.CompilationChecks

