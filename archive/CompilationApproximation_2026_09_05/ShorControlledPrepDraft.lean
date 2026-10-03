import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledCarry

/-! Actual controlled preparation leaves, including their symbolic loops and parameter branches.
Control wires are explicitly separated from the addressed data interval. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionConditions
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees (context)

inductive Kind where
  | constant | masked

def name : Kind → String
  | .constant => "!ctl!prepConst"
  | .masked => "!ctl!prepMasked"

def args : Kind → List GExpr
  | .constant => [.var "bits", .var "base", .var "cst", .var "__cw", .var "__anc"]
  | .masked =>
    [.var "bits", .var "base", .var "cst", .var "flag", .var "__cw", .var "__anc"]

def source (kind : Kind) : Circ := .call (name kind) (args kind) MapExpr.idM

def target (kind : Kind) : QParamPPMAST := .call (name kind) (args kind) MapExpr.idM

def gadget (kind : Kind) : GadgetDef where
  name := name kind
  params := match kind with
    | .constant => ["bits", "base", "cst", "__cw", "__anc"]
    | .masked => ["bits", "base", "cst", "flag", "__cw", "__anc"]
  body := .forRange "b" (.lit 0) (.var "bits")
    (.ite (.testBit (.var "cst") (.var "b"))
      (match kind with
      | .constant => .CX (.var "__cw")
          (.add (.add (.var "base") (.mul (.lit 2) (.var "b"))) (.lit 2))
      | .masked => .CCX (.var "__cw") (.var "flag")
          (.add (.add (.var "base") (.mul (.lit 2) (.var "b"))) (.lit 2))) .skip)
  doc := match kind with
    | .constant => "controlled twin of prepConst"
    | .masked => "controlled twin of prepMasked"

def targetGadget (kind : Kind) : PPMGadget where
  name := name kind
  params := (gadget kind).params
  body := (Synthesis.resolve Synthesis.truncate
    ((Circ.toQParamPPMAST (gadget kind).body).get
      (by cases kind <;> qppm_kernel_rfl))).get
      (by cases kind <;> qppm_kernel_rfl)

theorem source_lookup (kind : Kind) : shGadgetsCtl.find (name kind) = some (gadget kind) := by
  cases kind <;> qppm_kernel_rfl

theorem target_lookup (kind : Kind) :
    ShorCompileStages.resolvedGs.find? (fun g ↦ g.name == name kind) =
      some (targetGadget kind) := by
  cases kind <;> qppm_kernel_rfl

theorem source_identity (kind : Kind) :
    ScopedCallBoundary.sourceBody (gadget kind) (args kind) = (gadget kind).body := by
  cases kind <;> qppm_kernel_rfl

theorem target_identity (kind : Kind) :
    ScopedCallBoundary.targetBody (targetGadget kind) (args kind) (.lit 0) =
      (targetGadget kind).body := by
  cases kind <;> qppm_kernel_rfl

noncomputable def draft (kind : Kind) (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 16 128
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) (source kind) (target kind) := by
  cases kind with
  | constant =>
    exact CitedCallDraft.call (source_lookup .constant) (target_lookup .constant)
      ((CitedCallFrontend.localDraft (context dim D R M) 15 127
        ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
        (gadget .constant).body (targetGadget .constant).body).get (by qppm_kernel_rfl))
  | masked =>
    exact CitedCallDraft.call (source_lookup .masked) (target_lookup .masked)
      ((CitedCallFrontend.localDraft (context dim D R M) 15 127
        ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
        (gadget .masked).body (targetGadget .masked).body).get (by qppm_kernel_rfl))

def parameters (bits base cst flag control : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("cst", cst), ("flag", flag),
    ("__cw", control), ("__anc", 0)]

def pitch : Kind → Nat
  | .constant => 3
  | .masked => 21

#verify_clean draft
#verify_clean source_lookup
#verify_clean target_lookup
#verify_clean source_identity
#verify_clean target_identity

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledPrep
