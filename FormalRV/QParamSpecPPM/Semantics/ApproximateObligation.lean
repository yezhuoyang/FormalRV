import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec
import FormalRV.QParamPPM.Synthesis

/-!
# Approximate compilation obligations for the existing denotations

These obligations pin the source command to `Circ.toBaseCom` and the target command to
`Obligation.ppmDenote`, or to the existing synthesis-policy adapter. They retain the parsed
source specification and prove only its quantum postcondition with the target's parsed error.
Classical records, outcome probabilities, resource costs, nonvacuity of `requires`, and the
syntactic artifact-is-the-compilation equation remain separate obligations.

The specification context is explicit. Its scalar parameters and program-array values agree
with the environment that builds both commands; additional real error arrays may be supplied.
No interpreter or numeric expression evaluator is introduced here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateObligation

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec

/-- The specification reads the execution parameters. Every declared program-array name has an
explicit specification binding whose lookup agrees with the existing program evaluator.
`programInputsBound` separately checks that the actual programs' reads are declared.
Additional specification arrays, such as real-valued `synthEps`, are permitted. -/
structure ContextFor (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) : Prop where
  vars : c.vars = (Obligation.ctxOfEnv dim env).vars
  variablesAgree : ∀ name ∈ env.map Prod.fst,
    c.lookupVar name = (((GExpr.var name).eval env aenv : Nat) : ℂ)
  arrays : ∀ name ∈ aenv.map Prod.fst,
    name ∈ c.arrs.map Prod.fst ∧
      ∀ k, c.lookupArr name k = (((GExpr.idx name (.lit k)).eval env aenv : Nat) : ℂ)

/-- The existing circuit scope checker requires every scalar and array read to be declared,
while treating loop indices as locally bound. -/
def circProgramInputsBound (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Prop :=
  c.wellScoped (env.map Prod.fst) (aenv.map Prod.fst) = true

/-- Check the existing inliner/allocator's circuit, including all expanded callees and placement
expressions. This reuses `Circ.wellScoped` and introduces no parallel walk over PPM syntax. -/
def ppmProgramInputsBound (env : VarEnv) (aenv : ArrEnv) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) : Prop :=
  ∀ c : Circ, ToCirc.toCircFreshInlined genv ifuel ancBase mBase measAnc p = some c →
    circProgramInputsBound env aenv c

/-- Input coverage for the source and the actual PPM realization. Refused lowering is dealt with
by the separate successful-denotation equations, so it cannot make an admitted obligation pass. -/
def programInputsBound (env : VarEnv) (aenv : ArrEnv) (src : Circ)
    (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) : Prop :=
  circProgramInputsBound env aenv src ∧
    ppmProgramInputsBound env aenv genv ifuel ancBase mBase measAnc p

/-- For a policy, check the arrays of the implementation it actually returns. Request metadata
that is consumed only by resource accounting remains in the separate resource obligation. -/
def policyProgramInputsBound (policy : Synthesis.Policy) (env : VarEnv) (aenv : ArrEnv) (src : Circ)
    (genv : PPMGadgetEnv) (ifuel : Nat) (ancBase mBase measAnc : GExpr)
    (p : QParamPPMAST) : Prop :=
  circProgramInputsBound env aenv src ∧
    ∀ gs body, Synthesis.resolveGadgets policy genv = some gs →
      Synthesis.resolve policy p = some body →
      ppmProgramInputsBound env aenv gs ifuel ancBase mBase measAnc body

/-- At one parameter point, both actual programs lower successfully and the carried quantum
postcondition holds. The precondition guards the commands and their specifications together. -/
noncomputable def approxCompilationAt (source target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx) : Prop :=
  ContextFor dim env aenv c ∧ SameClauses source target ∧
    programInputsBound env aenv src genv ifuel ancBase mBase measAnc p ∧
    (target.pre de fuel c → ∃ Cs Cp : BaseCom dim,
      src.toBaseCom aenv dim env 0 = some Cs ∧
      Obligation.ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp ∧
      specTriple source de fuel c dim Cs ∧ approxSpecTriple target de fuel c dim Cp)

/-- The policy-relative form still uses the existing allocator and PPM interpreter. A policy
which refuses a request cannot witness successful denotation at an admitted parameter point. -/
noncomputable def approxCompilationWithPolicyAt (source target : SpecBlock)
    (de : DefEnv) (fuel : Nat) (policy : Synthesis.Policy)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx) : Prop :=
  ContextFor dim env aenv c ∧ SameClauses source target ∧
    policyProgramInputsBound policy env aenv src genv ifuel ancBase mBase measAnc p ∧
    (target.pre de fuel c → ∃ Cs Cp : BaseCom dim,
      src.toBaseCom aenv dim env 0 = some Cs ∧
      Synthesis.denote policy genv ifuel aenv dim ancBase mBase measAnc env p = some Cp ∧
      specTriple source de fuel c dim Cs ∧ approxSpecTriple target de fuel c dim Cp)

/-- A parametric obligation ranges over the execution environments. The source body may be the
result of the existing call elaborator at that environment; it is still pinned by `toBaseCom`. -/
noncomputable def approxCompilation (source target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (aenv : ArrEnv) (src : VarEnv → Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (context : Nat → VarEnv → Ctx) : Prop :=
  ∀ dim env, approxCompilationAt source target de fuel aenv (src env) genv ifuel
    ancBase mBase measAnc p dim env (context dim env)

/-- Parametric form for an explicitly supplied synthesis policy. -/
noncomputable def approxCompilationWithPolicy (source target : SpecBlock)
    (de : DefEnv) (fuel : Nat) (policy : Synthesis.Policy)
    (aenv : ArrEnv) (src : VarEnv → Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (context : Nat → VarEnv → Ctx) : Prop :=
  ∀ dim env, approxCompilationWithPolicyAt source target de fuel policy aenv (src env)
    genv ifuel ancBase mBase measAnc p dim env (context dim env)

/-- Transfer a proved source row and the local approximate lowering capsules, requiring both
denotations to succeed. Neither existential command may be chosen independently of its program. -/
theorem approxCompilationAt_of_approx_lowering
    (source target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx)
    (hcontext : ContextFor dim env aenv c) (hclauses : SameClauses source target)
    (hinputs : programInputsBound env aenv src genv ifuel ancBase mBase measAnc p)
    (hsource : source.pre de fuel c → ∃ Cs : BaseCom dim,
      src.toBaseCom aenv dim env 0 = some Cs ∧ specTriple source de fuel c dim Cs)
    (htarget : target.pre de fuel c → ∃ Cp : BaseCom dim,
      Obligation.ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp)
    (hlower : ∀ Cs Cp : BaseCom dim, target.pre de fuel c →
      src.toBaseCom aenv dim env 0 = some Cs →
      Obligation.ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp →
      ∃ (J : Ctx → DensityMat dim → DensityMat dim) (W : Ctx → List Nat) (ε : Ctx → ℝ),
        approxLoweringConditions target de fuel c dim Cp Cs J W ε) :
    approxCompilationAt source target de fuel aenv src genv ifuel
      ancBase mBase measAnc p dim env c := by
  refine ⟨hcontext, hclauses, hinputs, ?_⟩
  intro hp
  have hsPre := (pre_of_sameClauses hclauses de fuel c).mpr hp
  obtain ⟨Cs, hCs, hs⟩ := hsource hsPre
  obtain ⟨Cp, hCp⟩ := htarget hp
  obtain ⟨J, W, ε, hcapsule⟩ := hlower Cs Cp hp hCs hCp
  exact ⟨Cs, Cp, hCs, hCp, hs,
    approxSpecTriple_of_approx_clean_lowering hclauses de fuel c dim Cp Cs J W ε hs hcapsule⟩

/-- The same source-proof transfer for a realized synthesis policy, with the actual policy
denotation pinned in both the successful-lowering and local-capsule premises. -/
theorem approxCompilationWithPolicyAt_of_approx_lowering
    (source target : SpecBlock) (de : DefEnv) (fuel : Nat) (policy : Synthesis.Policy)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx)
    (hcontext : ContextFor dim env aenv c) (hclauses : SameClauses source target)
    (hinputs : policyProgramInputsBound policy env aenv src genv ifuel ancBase mBase measAnc p)
    (hsource : source.pre de fuel c → ∃ Cs : BaseCom dim,
      src.toBaseCom aenv dim env 0 = some Cs ∧ specTriple source de fuel c dim Cs)
    (htarget : target.pre de fuel c → ∃ Cp : BaseCom dim,
      Synthesis.denote policy genv ifuel aenv dim ancBase mBase measAnc env p = some Cp)
    (hlower : ∀ Cs Cp : BaseCom dim, target.pre de fuel c →
      src.toBaseCom aenv dim env 0 = some Cs →
      Synthesis.denote policy genv ifuel aenv dim ancBase mBase measAnc env p = some Cp →
      ∃ (J : Ctx → DensityMat dim → DensityMat dim) (W : Ctx → List Nat) (ε : Ctx → ℝ),
        approxLoweringConditions target de fuel c dim Cp Cs J W ε) :
    approxCompilationWithPolicyAt source target de fuel policy aenv src genv ifuel
      ancBase mBase measAnc p dim env c := by
  refine ⟨hcontext, hclauses, hinputs, ?_⟩
  intro hp
  have hsPre := (pre_of_sameClauses hclauses de fuel c).mpr hp
  obtain ⟨Cs, hCs, hs⟩ := hsource hsPre
  obtain ⟨Cp, hCp⟩ := htarget hp
  obtain ⟨J, W, ε, hcapsule⟩ := hlower Cs Cp hp hCs hCp
  exact ⟨Cs, Cp, hCs, hCp, hs,
    approxSpecTriple_of_approx_clean_lowering hclauses de fuel c dim Cp Cs J W ε hs hcapsule⟩

/-- A refused source denotation cannot satisfy an admitted compilation obligation. -/
theorem source_failure_rejects
    (source target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx)
    (hp : target.pre de fuel c) (hfail : src.toBaseCom aenv dim env 0 = none) :
    ¬ approxCompilationAt source target de fuel aenv src genv ifuel
      ancBase mBase measAnc p dim env c := by
  intro h
  obtain ⟨Cs, Cp, hCs, _⟩ := h.2.2.2 hp
  rw [hfail] at hCs
  cases hCs

/-- A refused PPM denotation cannot be replaced by an unrelated witness command. -/
theorem target_failure_rejects
    (source target : SpecBlock) (de : DefEnv) (fuel : Nat)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx)
    (hp : target.pre de fuel c)
    (hfail : Obligation.ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = none) :
    ¬ approxCompilationAt source target de fuel aenv src genv ifuel
      ancBase mBase measAnc p dim env c := by
  intro h
  obtain ⟨Cs, Cp, _, hCp, _⟩ := h.2.2.2 hp
  rw [hfail] at hCp
  cases hCp

/-- The same refusal control for a synthesis policy. -/
theorem policy_failure_rejects
    (source target : SpecBlock) (de : DefEnv) (fuel : Nat) (policy : Synthesis.Policy)
    (aenv : ArrEnv) (src : Circ) (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST)
    (dim : Nat) (env : VarEnv) (c : Ctx)
    (hp : target.pre de fuel c)
    (hfail : Synthesis.denote policy genv ifuel aenv dim ancBase mBase measAnc env p = none) :
    ¬ approxCompilationWithPolicyAt source target de fuel policy aenv src genv ifuel
      ancBase mBase measAnc p dim env c := by
  intro h
  obtain ⟨Cs, Cp, _, hCp, _⟩ := h.2.2.2 hp
  rw [hfail] at hCp
  cases hCp

/-- Coverage rejects a missing source array even if a separate specification context supplies
that name: the executable would otherwise read its default zero. -/
theorem missing_circuit_array_rejects (env : VarEnv) (aenv : ArrEnv) (c : Circ) (name : String)
    (hread : name ∈ c.arrSyms) (hmissing : name ∉ aenv.map Prod.fst) :
    ¬ circProgramInputsBound env aenv c := by
  intro h
  simp only [circProgramInputsBound, Circ.wellScoped, Bool.and_eq_true] at h
  have hmem := List.all_eq_true.mp h.2 name hread
  exact hmissing (by simpa using! hmem)

/-- The same coverage control applies to the actual lowered PPM circuit. -/
theorem missing_target_array_rejects (env : VarEnv) (aenv : ArrEnv)
    (genv : PPMGadgetEnv) (ifuel : Nat)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) (c : Circ) (name : String)
    (hlow : ToCirc.toCircFreshInlined genv ifuel ancBase mBase measAnc p = some c)
    (hread : name ∈ c.arrSyms) (hmissing : name ∉ aenv.map Prod.fst) :
    ¬ ppmProgramInputsBound env aenv genv ifuel ancBase mBase measAnc p := by
  intro h
  exact missing_circuit_array_rejects env aenv c name hread hmissing (h c hlow)

/-- The existing scope checker also refuses an undeclared scalar parameter. -/
theorem missing_circuit_scalar_rejects (env : VarEnv) (aenv : ArrEnv) (c : Circ) (name : String)
    (hread : name ∈ c.freeVars (env.map Prod.fst)) (hmissing : name ∉ env.map Prod.fst) :
    ¬ circProgramInputsBound env aenv c := by
  intro h
  simp only [circProgramInputsBound, Circ.wellScoped, Bool.and_eq_true] at h
  have hmem := List.all_eq_true.mp h.1 name hread
  exact hmissing (by simpa using! hmem)

#print axioms approxCompilationAt_of_approx_lowering
#print axioms approxCompilationWithPolicyAt_of_approx_lowering
#print axioms source_failure_rejects
#print axioms target_failure_rejects
#print axioms policy_failure_rejects
#print axioms missing_circuit_array_rejects
#print axioms missing_target_array_rejects
#print axioms missing_circuit_scalar_rejects

end FormalRV.QParamSpecPPM.ApproximateObligation
