import FormalRV.Audit.CompilationApproximation_2026_09_05.PauliCallSpecification
import FormalRV.QParamSpecPPM.CitedCallDraft
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Exercise retained-call certification on the existing `PauliCall.prog` / `.qppm` pair.
The local production frontend handles only the declared callee body. The caller cites that
certificate, and its parsed target spec follows from its original parsed source spec.
The target program index remains the call read from the saved `.qppm` file. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedPauliCall

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedCallProducer
open FormalRV.QParamSpecPPM.ProductionConditions
open PauliCallCoverage (source sourceGs compilerGs saved context parameters)

def sourceGadget : GadgetDef :=
  (GadgetEnv.find sourceGs "loadConst").get (by qppm_kernel_rfl)
def targetGadget : PPMGadget :=
  (saved.file.gadgets.find? (fun g ↦ g.name == "loadConst")).get (by qppm_kernel_rfl)
def arguments : List GExpr := [.var "n", .var "cst"]
theorem source_parameters : sourceGadget.params = ["w", "k"] := by qppm_kernel_rfl
def body : Circ := ScopedCallBoundary.sourceBody sourceGadget arguments
def targetBody : QParamPPMAST := ScopedCallBoundary.targetBody targetGadget arguments (.lit 0)

noncomputable def generated (dim D : Nat) :
    ProductionSavedFrontend.Generated (context dim D) 3 body saved.file.gadgets targetBody :=
  (ProductionSavedFrontend.build (context dim D) 3 body saved.file.gadgets targetBody).get
    (by qppm_kernel_rfl)

theorem conditions (dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    (generated dim D).draft.conditions (parameters n cst) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first
    | rfl
    | (solve | simp [parameters, context, FormalRV.Symbolic.NExpr.subst, nexpr_eval,
        source_parameters, arguments] at * <;> omega)
    | (rename_i k hk
       simp [parameters, context, FormalRV.Symbolic.NExpr.subst, nexpr_eval, source_parameters, arguments] at hk
       qppm_decide_true
       change (0 + (0+k)).succ ≤ D
       omega)

noncomputable def body_draft (dim D : Nat) :
    CitedCallDraft.Draft (context dim D) 3 63 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      body targetBody :=
  CitedCallDraft.ofLocal ⟨.lit 0, []⟩ (generated dim D).draft (by qppm_kernel_rfl)
    (by rw [(generated dim D).output_eq]; qppm_kernel_rfl)

noncomputable def caller_draft (dim D : Nat) :
    CitedCallDraft.Draft (context dim D) 4 64 ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      source saved.body :=
  CitedCallDraft.call (g := sourceGadget) (pg := targetGadget) rfl rfl (body_draft dim D)

theorem checked (dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim) :
    Checked sourceGs compilerGs saved.file.gadgets [] dim 4 64 (context dim D).cfg
      (parameters n cst) ⟨.lit 0, []⟩ ⟨.lit 0, []⟩
      ⟨.lit 0, []⟩ (generated dim D).draft.after 0 D D
      ((generated dim D).draft.lo (parameters n cst))
      ((generated dim D).draft.hi (parameters n cst)) source saved.body
      ((generated dim D).draft.bounds (parameters n cst)) := by
  apply (caller_draft dim D).checked (parameters n cst)
  exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, conditions dim D n cst hn hfit⟩

theorem intervals (dim D n cst : Nat) :
    (generated dim D).draft.lo (parameters n cst) = D ∧
      (generated dim D).draft.hi (parameters n cst) = D := by
  change D = D ∧ D + 0 * (n - 0) = D
  simp

/-- The existing saved target spec is proved under the new call denotation. The sole semantic
input is the same parsed source-spec premise used by the established compilation endpoint. -/
theorem compiled_quantum (fuel dim D n cst : Nat) (hn : n ≤ D) (hfit : D < dim)
    (hs : ∀ S : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S →
      specTriple PauliCallSpecification.original PauliCallSpecification.original_defs fuel
        (Obligation.ctxOfEnv dim (parameters n cst)) dim S) :
    ∃ S P : BaseCom dim,
      PendingCompiler.SourceAt sourceGs 4 [] dim (parameters n cst) 0 source S ∧
      Denotes saved.file.gadgets [] dim 64 (.lit D) (.lit D) (.lit D)
        (parameters n cst) saved.body P ∧
      SpecErrorResolved.approxSpecTriple saved.spec saved.defs fuel
        (Obligation.ctxOfEnv dim (parameters n cst)) dim P := by
  obtain ⟨P, S, J, h⟩ := produce (checked dim D n cst hn hfit)
  refine ⟨S, P, h.source.source, h.denotes.1, ?_⟩
  apply h.exact_source PauliCallSpecification.original_defs fuel
    (Obligation.ctxOfEnv dim (parameters n cst)) PauliCallSpecification.original none (.lit 1)
    (hs S h.source.source)
  simpa only [(intervals dim D n cst).1, (intervals dim D n cst).2,
    (generated dim D).draft.error_zero rfl] using
    PauliCallSpecification.inputs fuel dim D n cst hn hfit

#verify_clean conditions
#verify_clean caller_draft
#verify_clean checked
#verify_clean compiled_quantum

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedPauliCall
