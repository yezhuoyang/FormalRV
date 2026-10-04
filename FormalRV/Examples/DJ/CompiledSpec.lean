import FormalRV.Examples.DJ.SourceSemantic
import FormalRV.Examples.DJ.SpecTargets
import FormalRV.QParamSpecPPM.Regions.RegionComposition
import FormalRV.QParamSpecPPM.Semantics.OutcomeForget
import FormalRV.QParamSpecPPM.CompilationClauses.OutcomeTransfer
import FormalRV.QParamSpecPPM.CompilationClauses.ClassicalTransfer

/-! The whole DJ target's parsed state and outcome clauses are obtained from the proved
source clauses and the resource-region capsule. The transfer itself never assumes target
correctness: projector locality and retained-record equality discharge its side conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Examples.DJ.CompiledSpec
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Examples.DJ.SourceSemantic
open Matrix

def inputAssertion : Assertion :=
  {ket := .w (.ketConst false (.range .q (.lit 0) (.add (.var "n") (.lit 1))))}
def outputWriter : Writer :=
  .tensor (.ketConst false (.range .q (.lit 0) (.var "n"))) (.ketMinus (.one .q (.var "n")))
def outputAssertion : Assertion := {ket := .w outputWriter}

theorem clauses : SameClauses djCReq SpecTargets.djProgram := by constructor <;> rfl
theorem input_pin : SpecTargets.djProgram.assumes = some inputAssertion := rfl
theorem output_pin : SpecTargets.djProgram.ensures = some outputAssertion := rfl
theorem binders_pin : SpecTargets.djProgram.binders = [] := rfl
theorem outcomes_pin : SpecTargets.djProgram.outcomes =
    .prCmp (.range .c (.lit 0) (.var "n")) (.var "a") .eq (.lit 1) := rfl
theorem input_source : djCReq.assumes = some inputAssertion := rfl

theorem projector_pin (de : DefEnv) (F dim n a : Nat) :
    Writer.proj de F (context dim n a) dim outputWriter =
      bandProj dim (List.range n) (fun _ => false) * pad_u dim n (pmMat true) := by
  unfold outputWriter
  simp only [Writer.proj,Band.wires,evalF_var_any]
  have hn : (context dim n a).lookupVar "n"=(n:ℂ) := by
    exact (evalF_var_any de F _ "n").symm.trans (eval_n de F dim n a)
  have hz : toN (0:ℂ)=0 := by simp [toN,toI]
  simp [hn,padBand,evalF_lit_any,toN_natCast,hz]

theorem projector_commutes (de : DefEnv) (F dim n a w : Nat) (hw : 2*n+1≤w) :
    CommutesAt (Writer.proj de F (context dim n a) dim outputWriter) w := by
  rw [projector_pin]
  apply CommutesAt.mul
  · intro N
    apply OutcomeForget.bandProj_commutes_resource
    simp only [List.mem_range]
    omega
  · intro N
    exact pad_u_disjoint_comm' _ _ _ _ _ (by omega)

theorem quantum_of_capsule (de : DefEnv) (F dim n a M lo hi : Nat)
    (hn : 0<n) (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hc : Capsule dim (2*n+1) M lo hi Cp (model dim n a) J) :
    approxSpecTriple SpecTargets.djProgram de F (context dim n a) dim Cp := by
  have hfit : n+1+n≤dim := by
    have h0 := hc.record_after
    have h1 := hc.ordered
    have h2 := hc.record_before
    have h3 := hc.syndrome_lt
    omega
  apply approxSpecTriple_of_clean_lowering clauses de F (context dim n a) dim Cp
    (model dim n a) (fun _ => J) (fun _ => pool M lo hi) (quantum_spec de F dim n a hn hfit)
  rw [binders_pin]
  change errorWellFormed de F (context dim n a) outputAssertion ∧
    CleanOn dim (pool M lo hi) (inputDensity de F (context dim n a) dim inputAssertion) ∧
    LowersUpToJunkOn (pool M lo hi) Cp (model dim n a) J ∧
    ResourceLocal (Writer.proj de F (context dim n a) dim outputWriter) J
  refine ⟨?_,clean_input de F dim n a _ input_source _
    (pool_bounds dim M lo hi hc.record_before hc.syndrome_lt),hc.lowering,?_⟩
  · simp [errorWellFormed,errorArraysBound,errorInputsSupplied,errorValue,outputAssertion]
  · exact hc.resource_local _ (fun w hw => projector_commutes de F dim n a w hw)

theorem outcome_junk (de : DefEnv) (F dim n a M lo hi : Nat)
    (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hc : Capsule dim (2*n+1) M lo hi Cp (model dim n a) J)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool M lo hi) ρ) :
    specOutcomes SpecTargets.djProgram de F (context dim n a) dim (J ρ) ↔
      specOutcomes SpecTargets.djProgram de F (context dim n a) dim ρ := by
  have hw : ∀ w ∈ Band.wires de F (context dim n a) (.range .c (.lit 0) (.var "n")),
      w ∈ List.range (2*n+1) := by
    rw [djC_c_wires de F (context dim n a) (runEnv n a) (eval_n de F dim n a) rfl]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hi : i<n := List.mem_range.mp hi
    simp only [List.mem_range]
    change n+1+i<2*n+1
    omega
  have he := OutcomeForget.bandReadsProb_eq_of_forget_eq dim (List.range (2*n+1)) _
    (toN (SExpr.evalF de F (context dim n a) (.var "a"))) hw (J ρ) ρ
    (hc.frame _ (fun w hw => List.mem_range.mp hw) ρ hρ)
  unfold specOutcomes
  rw [outcomes_pin]
  change CmpOp.relR .eq (bandReadsProb dim _ _ (J ρ)).re _ ↔
    CmpOp.relR .eq (bandReadsProb dim _ _ ρ).re _
  rw [he]

theorem outcomes_of_capsule (de : DefEnv) (F dim n a M lo hi : Nat)
    (hn : 0<n) (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hc : Capsule dim (2*n+1) M lo hi Cp (model dim n a) J) :
    approxSpecOutcomesOf SpecTargets.djProgram none de F (context dim n a) dim Cp := by
  have hfit : n+1+n≤dim := by
    have h0 := hc.record_after
    have h1 := hc.ordered
    have h2 := hc.record_before
    have h3 := hc.syndrome_lt
    omega
  apply (approxSpecOutcomesOf_none _ _ _ _ _ _).mpr
  have hs := OutcomeTransfer.source_outcomes clauses de F (context dim n a) dim
    (model dim n a) (outcome_spec de F dim n a hn hfit)
  unfold specOutcomesOf at hs ⊢
  rw [binders_pin] at hs ⊢
  change _ → specOutcomes SpecTargets.djProgram de F (context dim n a) dim
    (c_eval Cp (inputDensity de F (context dim n a) dim inputAssertion))
  intro hg
  have hclean := clean_input de F dim n a _ input_source (pool M lo hi)
    (pool_bounds dim M lo hi hc.record_before hc.syndrome_lt)
  rw [hc.lowering _ hclean]
  apply (outcome_junk de F dim n a M lo hi Cp J hc _
    (hc.source_preserves lo hi hc.record_after hc.record_before _ hclean)).mpr
  exact hs hg

theorem classical_target (de : DefEnv) (F dim n a : Nat) (Cp : BaseCom dim) :
    specCregOf SpecTargets.djProgram de F (context dim n a) dim Cp := by
  unfold specCregOf
  rw [binders_pin,input_pin,output_pin]
  change cregHolds _ _ _ _ _ []
  simp [cregHolds]

theorem semantics_of_capsule (de : DefEnv) (F dim n a M lo hi : Nat)
    (hn : 0<n) (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hc : Capsule dim (2*n+1) M lo hi Cp (model dim n a) J) :
    approxSpecTriple SpecTargets.djProgram de F (context dim n a) dim Cp ∧
    specCregOf SpecTargets.djProgram de F (context dim n a) dim Cp ∧
    approxSpecOutcomesOf SpecTargets.djProgram none de F (context dim n a) dim Cp :=
  ⟨quantum_of_capsule de F dim n a M lo hi hn Cp J hc,classical_target de F dim n a Cp,
    outcomes_of_capsule de F dim n a M lo hi hn Cp J hc⟩

/-- The full ensures clause uses one common comparison state for its quantum and classical
parts. The actual DJ post has no additional classical equality conjuncts. -/
theorem full_of_capsule (de : DefEnv) (F dim n a M lo hi : Nat)
    (hn : 0<n) (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hc : Capsule dim (2*n+1) M lo hi Cp (model dim n a) J) :
    ClassicalTransfer.approxFullTriple SpecTargets.djProgram de F (context dim n a) dim Cp := by
  have h := quantum_of_capsule de F dim n a M lo hi hn Cp J hc
  unfold approxSpecTriple at h
  unfold ClassicalTransfer.approxFullTriple
  rw [binders_pin,input_pin,output_pin] at h ⊢
  obtain ⟨hw,σ,hσ,he⟩ := h
  exact ⟨hw,σ,hσ,by simp [cregHolds,outputAssertion],he⟩

#verify_clean clauses
#verify_clean quantum_of_capsule
#verify_clean outcomes_of_capsule
#verify_clean semantics_of_capsule
#verify_clean full_of_capsule
end FormalRV.Examples.DJ.CompiledSpec
