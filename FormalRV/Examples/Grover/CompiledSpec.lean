import FormalRV.Examples.Grover.ActualSource
import FormalRV.Examples.Grover.SpecTargets
import FormalRV.Examples.Primer.NparHClean
import FormalRV.QParamSpecPPM.Regions.RegionComposition
import FormalRV.QParamSpecPPM.Semantics.OutcomeForget
import FormalRV.QParamSpecPPM.CompilationClauses.OutcomeTransfer
import FormalRV.QParamSpecPPM.CompilationClauses.ClassicalTransfer

/-! Transfer the actual current20 Grover source specification to its parsed PPM program
row. Only the local-capsule composition is used: the algorithmic probability proof is
reused from the source, with explicit fuel for its recursive probability expression. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Examples.Grover.CompiledSpec
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Examples.Grover.ActualParsedOutcomes
open FormalRV.Examples.Grover.Spec (groverEnv)
open Matrix

def zeroWriter : Writer := .ketConst false (.range .q (.lit 0) (.add (.var "rec") (.var "n")))
def zeroAssertion : Assertion := {ket := .w zeroWriter}

theorem clauses : SameClauses grProgramReq SpecTargets.groverProgram := by constructor <;> rfl
theorem defs_pin : SpecTargets.groverProgram_defs = grDefs := by rfl
theorem input_pin : SpecTargets.groverProgram.assumes = some zeroAssertion := rfl
theorem output_pin : SpecTargets.groverProgram.ensures = some zeroAssertion := rfl
theorem binders_pin : SpecTargets.groverProgram.binders = [] := rfl
theorem outcomes_pin : SpecTargets.groverProgram.outcomes =
    .prCmp (.range .c (.lit 0) (.var "n")) (.var "s") .eq
      (.app "groverProb" [.var "n",.var "k"]) := rfl

theorem clean_input (F dim n k s anc rec : Nat) (W : List Nat)
    (hW : ∀ w ∈ W, w<dim) :
    CleanOn dim W (inputDensity grDefs F (context dim n k s anc rec) dim zeroAssertion) := by
  unfold inputDensity Assertion.toVec zeroAssertion zeroWriter
  rw [toVec_ketConst_false]
  exact FormalRV.Examples.Primer.NparHClean.cleanOn_zero dim W hW

theorem projector_pin (F dim n k s anc rec : Nat) :
    Writer.proj grDefs F (context dim n k s anc rec) dim zeroWriter =
      bandProj dim (List.range (rec+n)) (fun _ => false) := by
  have hv : SExpr.evalF grDefs F (context dim n k s anc rec)
      (.add (.var "rec") (.var "n")) = ((rec+n : Nat):ℂ) := by
    rw [evalF_add_any,evalF_var_any,evalF_var_any,lookup_rec,lookup_n,Nat.cast_add]
  simp only [zeroWriter,Writer.proj,Band.wires,padBand,hv,evalF_lit_any,
    toN_natCast,Nat.sub_zero,Nat.add_zero]
  simp only [show (Space.q == Space.c) = false from rfl, Bool.false_eq_true, if_false,
    Nat.zero_add]
  change bandProj dim (List.map id (List.range (rec+n))) (fun _ => false) = _
  rw [List.map_id]

theorem projector_commutes (F dim n k s anc rec w : Nat) (hw : rec+2*n≤w) :
    CommutesAt (Writer.proj grDefs F (context dim n k s anc rec) dim zeroWriter) w := by
  rw [projector_pin]
  intro N
  apply OutcomeForget.bandProj_commutes_resource
  simp only [List.mem_range]
  omega

theorem quantum_of_capsule (F dim n k s anc rec M lo hi : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hCs : (FormalRV.QParam.elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
      [] dim (groverEnv n k s anc rec) 0 = some Cs)
    (hc : Capsule dim (rec+2*n) M lo hi Cp Cs J) :
    approxSpecTriple SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim Cp := by
  have hfit : rec+n+n≤dim := by
    have := hc.record_after; have := hc.ordered
    have := hc.record_before; have := hc.syndrome_lt
    omega
  have hsource := (source_specs F dim n k s anc rec hf hn ha har hfit hs Cs hCs).1
  apply approxSpecTriple_of_clean_lowering clauses grDefs F (context dim n k s anc rec) dim
    Cp Cs (fun _ => J) (fun _ => pool M lo hi) hsource
  rw [binders_pin]
  change errorWellFormed grDefs F (context dim n k s anc rec) zeroAssertion ∧
    CleanOn dim (pool M lo hi) (inputDensity grDefs F (context dim n k s anc rec) dim zeroAssertion) ∧
    LowersUpToJunkOn (pool M lo hi) Cp Cs J ∧
    ResourceLocal (Writer.proj grDefs F (context dim n k s anc rec) dim zeroWriter) J
  refine ⟨?_,clean_input F dim n k s anc rec _
    (pool_bounds dim M lo hi hc.record_before hc.syndrome_lt),hc.lowering,?_⟩
  · simp [errorWellFormed,errorArraysBound,errorInputsSupplied,errorValue,zeroAssertion]
  · exact hc.resource_local _ (fun w hw => projector_commutes F dim n k s anc rec w hw)

theorem outcome_junk (F dim n k s anc rec M lo hi : Nat)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hc : Capsule dim (rec+2*n) M lo hi Cp Cs J)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool M lo hi) ρ) :
    specOutcomes SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim (J ρ) ↔
      specOutcomes SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim ρ := by
  have hw : ∀ w ∈ Band.wires grDefs F (context dim n k s anc rec)
      (.range .c (.lit 0) (.var "n")), w ∈ List.range (rec+2*n) := by
    rw [band_pin]
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hi : i<n := List.mem_range.mp hi
    simp only [List.mem_range]
    change rec+n+i<rec+2*n
    omega
  have he := OutcomeForget.bandReadsProb_eq_of_forget_eq dim (List.range (rec+2*n)) _
    (toN (SExpr.evalF grDefs F (context dim n k s anc rec) (.var "s"))) hw (J ρ) ρ
    (hc.frame _ (fun w hw => List.mem_range.mp hw) ρ hρ)
  unfold specOutcomes
  rw [outcomes_pin]
  change CmpOp.relR .eq (bandReadsProb dim _ _ (J ρ)).re _ ↔
    CmpOp.relR .eq (bandReadsProb dim _ _ ρ).re _
  rw [he]

theorem outcomes_of_capsule (F dim n k s anc rec M lo hi : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hCs : (FormalRV.QParam.elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
      [] dim (groverEnv n k s anc rec) 0 = some Cs)
    (hc : Capsule dim (rec+2*n) M lo hi Cp Cs J) :
    approxSpecOutcomesOf SpecTargets.groverProgram none grDefs F
      (context dim n k s anc rec) dim Cp := by
  have hfit : rec+n+n≤dim := by
    have := hc.record_after; have := hc.ordered
    have := hc.record_before; have := hc.syndrome_lt
    omega
  apply (approxSpecOutcomesOf_none _ _ _ _ _ _).mpr
  have hsource := OutcomeTransfer.source_outcomes clauses grDefs F (context dim n k s anc rec)
    dim Cs ((source_specs F dim n k s anc rec hf hn ha har hfit hs Cs hCs).2)
  unfold specOutcomesOf at hsource ⊢
  rw [binders_pin] at hsource ⊢
  change _ → specOutcomes SpecTargets.groverProgram grDefs F (context dim n k s anc rec) dim
    (c_eval Cp (inputDensity grDefs F (context dim n k s anc rec) dim zeroAssertion))
  intro hg
  have hclean := clean_input F dim n k s anc rec (pool M lo hi)
    (pool_bounds dim M lo hi hc.record_before hc.syndrome_lt)
  rw [hc.lowering _ hclean]
  apply (outcome_junk F dim n k s anc rec M lo hi Cp Cs J hc _
    (hc.source_preserves lo hi hc.record_after hc.record_before _ hclean)).mpr
  exact hsource hg

theorem full_of_capsule (F dim n k s anc rec M lo hi : Nat)
    (hf : 2*k+4≤F) (hn : 2≤n) (ha : n≤anc) (har : anc+(n-2)≤rec) (hs : s<2^n)
    (Cp Cs : BaseCom dim) (J : DensityMat dim → DensityMat dim)
    (hCs : (FormalRV.QParam.elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
      [] dim (groverEnv n k s anc rec) 0 = some Cs)
    (hc : Capsule dim (rec+2*n) M lo hi Cp Cs J) :
    ClassicalTransfer.approxFullTriple SpecTargets.groverProgram grDefs F
      (context dim n k s anc rec) dim Cp := by
  have h := quantum_of_capsule F dim n k s anc rec M lo hi hf hn ha har hs Cp Cs J hCs hc
  unfold approxSpecTriple at h
  unfold ClassicalTransfer.approxFullTriple
  rw [binders_pin,input_pin,output_pin] at h ⊢
  obtain ⟨hw,σ,hσ,he⟩ := h
  exact ⟨hw,σ,hσ,by simp [cregHolds,zeroAssertion],he⟩

#verify_clean clauses
#verify_clean defs_pin
#verify_clean clean_input
#verify_clean quantum_of_capsule
#verify_clean outcomes_of_capsule
#verify_clean full_of_capsule
end FormalRV.Examples.Grover.CompiledSpec
