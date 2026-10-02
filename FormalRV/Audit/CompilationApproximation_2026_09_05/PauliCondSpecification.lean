import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliLegacyRows
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.InputLocality
import FormalRV.QParamSpecPPM.SpecificationCompletion
import FormalRV.QParamSpecPPM.AccessCapacity
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

/-! Source-specification transfer for the whole saved constant-load program `PauliCond`, a
parametric loop whose body is selected by a compile-time parameter branch. The only semantic
premise is the original parsed source specification; both branches of the target compilation,
the saved upper operation row and VM access are proved from the actual files at every symbolic
width and constant. Every emitted operation is a software frame, so the synthesis error is zero
and no VM handle is consumed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCondSpecification

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ProductionSavedFrontend
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.LegacyOperationResources

prog_def source from "FormalRV/Examples/PauliCond/PauliCond.prog"
prog_env sourceGs from "FormalRV/Examples/PauliCond/PauliCond.prog"
qparmspec_def original from "FormalRV/Examples/PauliCond/PauliCond.prog" for "program"
qparmspec_defs original_defs from "FormalRV/Examples/PauliCond/PauliCond.prog"

run_cmd Lean.Elab.Command.liftTermElabM (Lean.enableRealizationsForConst ``original)

/-- The saved program, its definitions and its operation row, as already reflected. -/
abbrev saved := PauliLegacyRows.branch

theorem definitions_preserved : original_defs = saved.defs := rfl
theorem clauses_preserved : ApproximateSpec.SameClauses original saved.spec := by
  constructor <;> rfl

def compilerGs : PPMGadgetEnv := sourceGs.filterMap fun g ↦
  (Circ.toQParamPPMAST g.body).map (fun body ↦ ⟨g.name, g.params, body⟩)

def context (dim D : Nat) : Context :=
  ⟨sourceGs, compilerGs, saved.file.gadgets, Synthesis.truncate, 64, [],
    dim, D, D, .lit D, .lit D, .lit D⟩

def parameters (n cst : Nat) : VarEnv := [("n", n), ("cst", cst)]

noncomputable def generated (dim D : Nat) :
    Generated (context dim D) 4 source saved.file.gadgets saved.body :=
  (build (context dim D) 4 source saved.file.gadgets saved.body).get (by rfl)

theorem conditions (dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    (generated dim D).draft.conditions (parameters n cst) := by
  qppm_discharge_conditions [parameters, context]

theorem intervals (dim D n cst : Nat) :
    (generated dim D).draft.lo (parameters n cst) = D ∧
      (generated dim D).draft.hi (parameters n cst) = D := by
  change D = D ∧ D + 0 * (n-0) = D
  simp

theorem compiler_correct (dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate saved.file.gadgets 64 [] dim
        (.lit D) (.lit D) (.lit D) (parameters n cst) saved.body = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J 0 := by
  simpa only [(intervals dim D n cst).1, (intervals dim D n cst).2,
    (generated dim D).draft.error_zero rfl] using
    ((generated dim D).correct (parameters n cst) (conditions dim D n cst hn hfit)).2

def scopedBody : QParamPPMAST :=
  ((ScopedCalls.inlineCallsScoped saved.file.gadgets 64 saved.body).get (by rfl)).1

theorem scoped_pin (dim D : Nat) : (generated dim D).target.out = scopedBody := rfl

theorem scoped_body_is_saved : scopedBody = saved.body := rfl

theorem inputs (fuel dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    ScopedExactSpecTransport.Inputs original_defs fuel
      (Obligation.ctxOfEnv dim (parameters n cst)) dim original none D
      (RegionComposition.pool D D D) 0 := by
  unfold ScopedExactSpecTransport.Inputs
  change ∀ v : Nat, _ → _
  intro v hv
  refine ⟨rfl, by trivial, ?_, le_refl 0, ?_⟩
  · apply InputLocality.input_clean
    · intro w hw
      rw [RegionComposition.mem_pool] at hw
      omega
    · intro w hw hbad
      simp [Assertion.wires, Ket.wires, Writer.wires, Band.wires,
        evalF_lit_any, evalF_var_any, Ctx.withVar, Ctx.lookupVar, Obligation.ctxOfEnv,
        parameters, toN, toI_natCast, Int.toNat_natCast] at hbad
      rw [RegionComposition.mem_pool] at hw
      omega
  · change ∀ w ∈ Writer.wires _ _ _ (.ketE _ _), w < D
    intro w hw
    simp [Writer.wires, Band.wires, evalF_lit_any, evalF_var_any,
      Ctx.withVar, Ctx.lookupVar, Obligation.ctxOfEnv, parameters,
      toN, toI_natCast, Int.toNat_natCast] at hw
    omega

/-- This endpoint uses the original `.prog` proof directly and discharges the remaining
spatial obligations. No target assertion or compiler-correctness premise is supplied. -/
theorem compiled_quantum (fuel dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S →
      specTriple original original_defs fuel (Obligation.ctxOfEnv dim (parameters n cst)) dim S) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate saved.file.gadgets 64 [] dim
        (.lit D) (.lit D) (.lit D) (parameters n cst) saved.body = some actual ∧
      SpecErrorResolved.approxSpecTriple saved.spec saved.defs fuel
        (Obligation.ctxOfEnv dim (parameters n cst)) dim actual := by
  have result := (generated dim D).exact_source (parameters n cst)
    (conditions dim D n cst hn hfit) original_defs fuel
    (Obligation.ctxOfEnv dim (parameters n cst)) original none (.lit 1) hs
    (by simpa only [(intervals dim D n cst).1, (intervals dim D n cst).2,
          (generated dim D).draft.error_zero rfl] using inputs fuel dim D n cst hn hfit)
  obtain ⟨S, actual, hS, ht, hq⟩ := result
  exact ⟨S, actual, hS, ht, hq⟩

theorem full_assertion_of_quantum (fuel dim : Nat) (c : Ctx) (actual : BaseCom dim)
    (h : SpecErrorResolved.approxSpecTriple saved.spec saved.defs fuel c dim actual) :
    ResolvedFullSpec.approxSpecTriple saved.spec saved.defs fuel c dim actual := by
  apply SpecificationCompletion.full_of_no_creg _ h
  intro post hp
  cases hp
  rfl

theorem outcomes_none (fuel dim : Nat) (c : Ctx) (actual : BaseCom dim) :
    specOutcomesOf saved.spec saved.defs fuel c dim actual := by
  unfold specOutcomesOf
  change ∀ v : Nat, _ → _ → True
  intros
  trivial

theorem no_vm_handles (n cst : Nat) :
    AccessCapacity.Admitted scopedBody (parameters n cst) [] (fun _ ↦ 0) := by
  unfold AccessCapacity.Admitted
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · intro r
    qppm_reduce_resource_syntax
    simp [SSAReservation.conditions, SSAReservation.width, SSAReservation.destination,
      ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  · qppm_reduce_resource_syntax
    change (AccessSummary.Summary.fold _).required = []
    apply AccessSummary.Summary.fold_closed
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp [AccessSummary.analyze, AccessSummary.leaf, AccessSummary.ancillaReads]
  · intro r
    qppm_reduce_resource_syntax
    simp [SSAReservation.width, SSAReservation.destination, ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]

/-- The saved upper row reserves `n` frames for the actual scoped body. -/
theorem saved_resource_row (fuel dim n cst : Nat) :
    CountsAt saved.resource saved.defs fuel (Obligation.ctxOfEnv dim (parameters n cst))
      scopedBody (parameters n cst) [] ∧
    ErrorAt saved.resource saved.defs fuel (Obligation.ctxOfEnv dim (parameters n cst)) 0 :=
  PauliLegacyRows.branch_row fuel (Obligation.ctxOfEnv dim (parameters n cst))
    (parameters n cst) []
    (Obligation.ctxOfEnv_lookupVar dim (parameters n cst) [] "n" (by decide))

/-- All checked columns refer to one saved program and its actual scoped stage. The parity
wire required by this general interpreter is explicit in `D < dim`; the data register is
explicit in `n ≤ D`. No semantic fact about the target is a premise. -/
theorem verified_program (fuel dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S →
      specTriple original original_defs fuel (Obligation.ctxOfEnv dim (parameters n cst)) dim S) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate saved.file.gadgets 64 [] dim
        (.lit D) (.lit D) (.lit D) (parameters n cst) saved.body = some actual ∧
      ResolvedFullSpec.approxSpecTriple saved.spec saved.defs fuel
        (Obligation.ctxOfEnv dim (parameters n cst)) dim actual ∧
      specOutcomesOf saved.spec saved.defs fuel
        (Obligation.ctxOfEnv dim (parameters n cst)) dim actual ∧
      CountsAt saved.resource saved.defs fuel (Obligation.ctxOfEnv dim (parameters n cst))
        (generated dim D).target.out (parameters n cst) [] ∧
      ErrorAt saved.resource saved.defs fuel (Obligation.ctxOfEnv dim (parameters n cst)) 0 ∧
      AccessCapacity.Admitted (generated dim D).target.out (parameters n cst) []
        (fun _ ↦ 0) := by
  obtain ⟨S, actual, hS, ht, hq⟩ := compiled_quantum fuel dim D n cst hn hfit hs
  rw [scoped_pin]
  exact ⟨S, actual, hS, ht, full_assertion_of_quantum fuel dim _ actual hq,
    outcomes_none fuel dim _ actual, (saved_resource_row fuel dim n cst).1,
    (saved_resource_row fuel dim n cst).2, no_vm_handles n cst⟩

/-- A witness at which both branch polarities occur: `cst = 5` sets bits 0 and 2 of a
four-bit register and clears bits 1 and 3. -/
theorem positive_admission (fuel : Nat) :
    original.pre original_defs fuel (Obligation.ctxOfEnv 5 (parameters 4 5)) ∧
      (generated 5 4).draft.conditions (parameters 4 5) := by
  refine ⟨?_, conditions 5 4 4 5 (by omega) (by omega)⟩
  unfold SpecBlock.pre
  change ∀ v : Nat, _ → _
  intro v hv
  norm_num [original, underBinders, SProp'.holds, CmpOp.rel,
    evalF_lit_any, evalF_var_any, evalF_pow_any,
    Ctx.lookupVar, Ctx.withVar, Obligation.ctxOfEnv, parameters, toI_natCast,
    List.find?_cons, toI,
    show ("v" == "n") = false from by decide,
    show ("dim" == "n") = false from by decide,
    show ("v" == "dim") = false from by decide,
    show ("v" == "cst") = false from by decide,
    show ("dim" == "cst") = false from by decide,
    show ("n" == "cst") = false from by decide]

#verify_clean definitions_preserved
#verify_clean clauses_preserved
#verify_clean conditions
#verify_clean intervals
#verify_clean compiler_correct
#verify_clean scoped_pin
#verify_clean scoped_body_is_saved
#verify_clean inputs
#verify_clean compiled_quantum
#verify_clean full_assertion_of_quantum
#verify_clean outcomes_none
#verify_clean no_vm_handles
#verify_clean saved_resource_row
#verify_clean verified_program
#verify_clean positive_admission

end FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCondSpecification
