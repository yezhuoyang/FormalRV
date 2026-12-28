import FormalRV.QParamSpecPPM.Certificates.PendingCertifiedSpec
import FormalRV.QParamSpecPPM.Surface.SpecParse

/-!
# Meaning of the compilation clauses carried by a QParamSpecPPM row

The eight demands are fixed by the verifier (`CompilationChecks.all`); an artifact's spec block
declares none. `Verified` supplies proofs of every demand, and `Verified.sound`
derives the target quantum specification by reusing the source proof and the inductive compiler
certificate. Successful parsing, a cost calculation, and a compiler equation supply no quantum
proof. The source/target channel comparison is a conclusion of certificate induction.

The frame demand uses the existing `forgetRest` interpreter. A junk map must preserve the
supplied data list on clean inputs, and the ideal source output must satisfy that cleanliness
condition. Artifact clients must separately pin this list to their complete data register.
For that register, an unapplied data correction cannot be hidden in the resource-junk map.
Quantum cleanliness is separate from resource SSA and the resource-cost specification.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CheckedCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateObligation
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.PendingCertificate

/-- Execution, specification, and certificate parameters. This record carries no proof fields. -/
structure Witness (dim : Nat) where
  /-- The source's `dim` parameter, bounded by the physical register used by every channel.
  The default preserves the original equal-width interface. -/
  logicalWidth : Fin (dim + 1) := ⟨dim, Nat.lt_succ_self dim⟩
  source : Circ
  target : QParamPPMAST
  sourceSpec : SpecBlock
  targetSpec : SpecBlock
  defs : DefEnv
  specFuel : Nat
  context : Ctx
  env : VarEnv
  arrays : ArrEnv
  sourceGadgets : GadgetEnv
  sourceFuel : Nat
  policy : Synthesis.Policy
  rawGadgets : PPMGadgetEnv
  gadgets : PPMGadgetEnv
  targetFuel : Nat
  ancBase : GExpr
  recordBase : GExpr
  measurementAnc : GExpr
  after : Cursor
  pending : PendingRun
  sourceModel : BaseCom dim
  targetModel : BaseCom dim
  junk : Ctx → DensityMat dim → DensityMat dim
  clean : Ctx → List Nat
  error : Ctx → ℝ
  /-- Retained data wires. Artifact clients must establish coverage of their complete data
  region. -/
  data : List Nat

theorem Witness.logicalWidth_le {dim : Nat} (w : Witness dim) : w.logicalWidth.val ≤ dim :=
  Nat.le_of_lt_succ w.logicalWidth.isLt

noncomputable def rows {dim : Nat} (w : Witness dim)
    (P : Ctx → Assertion → Assertion → Prop) : Prop :=
  underBinders w.defs w.specFuel w.targetSpec.binders w.context (fun c =>
    match w.targetSpec.assumes, w.targetSpec.ensures with
    | some pre, some post => P c pre post
    | _, _ => False)

theorem rows_and {dim : Nat} {w : Witness dim}
    {P Q : Ctx → Assertion → Assertion → Prop} (hp : rows w P) (hq : rows w Q) :
    rows w (fun c pre post => P c pre post ∧ Q c pre post) := by
  unfold rows at *
  refine underBinders_mp2 w.defs w.specFuel w.targetSpec.binders w.context _ _ _ ?_ hp hq
  intro c hp hq
  cases ha : w.targetSpec.assumes <;> cases hb : w.targetSpec.ensures <;>
    simp_all only
  exact ⟨True.intro, True.intro⟩

/-- Local frame closure on the complete retained data register, using the existing erasure map. -/
noncomputable def FrameClosedOn (dim : Nat) (data clean : List Nat)
    (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ ρ, Junk.CleanOn dim clean ρ →
    forgetRest dim (restWires dim data) (J ρ) = forgetRest dim (restWires dim data) ρ

theorem frameClosed_id (dim : Nat) (data clean : List Nat) :
    FrameClosedOn dim data clean id := fun _ _ => rfl

/-- The eight clause names have fixed meanings. None is an uninterpreted proof label. -/
noncomputable def meaning {dim : Nat} (w : Witness dim) : CompilationChecks.Check → Prop
  | .sourceSpec => specTriple w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel
  | .parameterBindings => ContextFor w.logicalWidth.val w.env w.arrays w.context ∧
      policyProgramInputsBound w.policy w.env w.arrays w.source w.rawGadgets w.targetFuel
        w.ancBase w.recordBase w.measurementAnc w.target
  | .executionPins => Circ.toQParamPPMAST w.source = some w.target ∧
      Synthesis.resolveGadgets w.policy w.rawGadgets = some w.gadgets ∧
      PendingCompiler.SourceAt w.sourceGadgets w.sourceFuel w.arrays dim w.env 0
        w.source w.sourceModel ∧
      Realizes w.policy w.gadgets w.targetFuel
        ⟨w.ancBase, w.recordBase, w.measurementAnc, .lit 0⟩ ⟨.lit 0, []⟩ w.after
        w.arrays dim w.env w.target w.targetModel
  | .localCompilation => rows w (fun c _ _ =>
      Certificate dim w.arrays (.closed (.lit 0) w.pending) w.env 0 w.source w.target
        (w.clean c) w.targetModel w.sourceModel (w.junk c) (w.error c))
  | .cleanResources => rows w (fun c pre _ =>
      Junk.CleanOn dim (w.clean c) (QParamSpec.Hoare.PreparedState w.defs w.specFuel c dim pre))
  | .localFrame => rows w (fun c pre post =>
      let ρ := c_eval w.sourceModel (QParamSpec.Hoare.PreparedState w.defs w.specFuel c dim pre)
      FrameClosedOn dim w.data (w.clean c) (w.junk c) ∧ Junk.CleanOn dim (w.clean c) ρ ∧
        junkInvisible w.defs w.specFuel c dim post (w.junk c) ρ)
  | .errorBudget => rows w (fun c _ post => errorWellFormed w.defs w.specFuel c post ∧
      w.error c ≤ errorValue w.defs w.specFuel c post)
  | .preservedClauses => SameClauses w.sourceSpec w.targetSpec

noncomputable def Verified {dim : Nat} (w : Witness dim)
    (checks : List CompilationChecks.Check) : Prop := CompilationChecks.Satisfies (meaning w) checks

theorem Verified.get {dim : Nat} {w : Witness dim} {checks : List CompilationChecks.Check}
    (h : Verified w checks) (k : CompilationChecks.Check) : meaning w k :=
  CompilationChecks.Satisfies.get h k

/-- The assembled certificate obligations contain no assumed whole-program approximation. -/
theorem Verified.conditions {dim : Nat} {w : Witness dim}
    {checks : List CompilationChecks.Check} (h : Verified w checks) :
    PendingCertifiedSpec.conditions w.targetSpec w.defs w.specFuel w.context dim w.env w.arrays
      w.pending w.source w.target w.targetModel w.sourceModel w.junk w.clean w.error := by
  have hc := rows_and (h.get .localCompilation) (rows_and (h.get .cleanResources)
    (rows_and (h.get .localFrame) (h.get .errorBudget)))
  unfold rows at hc
  unfold PendingCertifiedSpec.conditions
  refine underBinders_mp1 w.defs w.specFuel w.targetSpec.binders w.context _ _ ?_ hc
  intro c hc
  cases ha : w.targetSpec.assumes with
  | none => simp only [ha] at hc
  | some pre =>
    cases hb : w.targetSpec.ensures with
    | none => simp only [ha, hb] at hc
    | some post =>
      simp only [ha, hb] at hc ⊢
      exact ⟨hc.2.2.2.1, hc.2.1, hc.1, hc.2.2.1.2.2, hc.2.2.2.2⟩

/-- Actual successful compilation and execution, and the exact parsed target quantum row.
The syntactic equation is an explicit execution check; the quantum bound is derived from
local certificates. Keeping these separate also handles vacuous quantified binder domains. -/
theorem Verified.sound {dim : Nat} {w : Witness dim}
    {checks : List CompilationChecks.Check} (h : Verified w checks) :
    Circ.toQParamPPMAST w.source = some w.target ∧
      (FormalRV.QParam.elabAt w.sourceGadgets w.arrays w.sourceFuel w.env w.source).toBaseCom
        w.arrays dim w.env 0 = some w.sourceModel ∧
      ∃ actual : BaseCom dim,
        Synthesis.denote w.policy w.rawGadgets w.targetFuel w.arrays dim
          w.ancBase w.recordBase w.measurementAnc w.env w.target = some actual ∧
        approxSpecTriple w.targetSpec w.defs w.specFuel w.context dim actual := by
  obtain ⟨hc, hg, hs, ht⟩ := h.get .executionPins
  obtain ⟨actual, hd, he⟩ := ht.denote hg
  exact ⟨hc, hs, actual, hd, PendingCertifiedSpec.spec_of_certificates
    (h.get .preservedClauses) w.defs w.specFuel w.context dim w.env w.arrays w.pending
    w.source w.target w.targetModel w.sourceModel actual w.junk w.clean w.error
    (h.get .sourceSpec) h.conditions he⟩

/-- This is genuine data-frame closure, in addition to the row-specific assertion equality. -/
theorem Verified.frame_applied {dim : Nat} {w : Witness dim}
    {checks : List CompilationChecks.Check} (h : Verified w checks) :
    rows w (fun c pre _ =>
      let ρ := c_eval w.sourceModel (QParamSpec.Hoare.PreparedState w.defs w.specFuel c dim pre)
      forgetRest dim (restWires dim w.data) (w.junk c ρ) =
        forgetRest dim (restWires dim w.data) ρ) := by
  have hf := h.get .localFrame
  unfold meaning rows at hf
  unfold rows
  refine underBinders_mp1 w.defs w.specFuel w.targetSpec.binders w.context _ _ ?_ hf
  intro c hc
  cases ha : w.targetSpec.assumes <;> cases hb : w.targetSpec.ensures <;>
    simp only [ha, hb] at hc ⊢
  exact hc.1 _ hc.2.1

#verify_clean FormalRV.QParamSpecPPM.CheckedCompilation.Verified.conditions
#verify_clean FormalRV.QParamSpecPPM.CheckedCompilation.Witness.logicalWidth_le
#verify_clean FormalRV.QParamSpecPPM.CheckedCompilation.Verified.sound
#verify_clean FormalRV.QParamSpecPPM.CheckedCompilation.Verified.frame_applied

end FormalRV.QParamSpecPPM.CheckedCompilation
