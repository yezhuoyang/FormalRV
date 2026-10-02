import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees
import FormalRV.QParamSpecPPM.PPMCompileNorm
import FormalRV.QParamSpecPPM.CitedContractiveMeasurement
import FormalRV.QParamSpecPPM.CitedPacketStructure
import FormalRV.QParamSpecPPM.CitedPacketEntry
import FormalRV.QParamSpecPPM.CitedUnitBounds
import FormalRV.QParamSpecPPM.ClosedProductionConditions

/-! The printed `measurePhase` callee with unit amplification, including the correction
after each measurement. The caller's private allocation entry is retained symbolically. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation CitedCallSemantics ScopedProductionCore
def printedRawGs : PPMGadgetEnv := ShorCompileStages.rawGs.map
  (fun g ↦ { g with body := DJTransport.railNorm g.body })

def printedGs : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate printedRawGs).get (by qppm_kernel_rfl)

def printedContext (dim D R M : Nat) : ProductionDraft.Context :=
  { ShorLocalCallees.context dim D R M with compilerGs := printedRawGs, pgs := printedGs }

theorem printed_library :
    Synthesis.resolveGadgets Synthesis.truncate printedRawGs = some printedGs := by
  qppm_kernel_rfl

#verify_clean printed_library

def q : GExpr := .add (.var "base") (.var "i")
def r : GExpr := .add (.var "cb") (.var "i")
def targetCell : QParamPPMAST := ContractiveMeasurementPacket.readoutTarget q r

def insideRecords (cmap : CMap) : Cursor :=
  ⟨.add (.var "record") (.mul (.sub (.var "i") (.lit 0))
    (recordPitch "i" (.var "n") (mWidth targetCell))), cmap⟩

def allocated (D R M : Nat) (cmap : CMap) : Circ × GExpr × CMap :=
  (allocCircAt (.lit D) (.lit R) (.lit M) (.var "offset")
    (insideRecords cmap).base cmap targetCell).get (by qppm_kernel_rfl)

def layout (dim D R M : Nat) (cmap : CMap) :
    LoopLayout printedGs 126
      ((printedContext dim D R M).cfgAt (.var "offset"))
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ "i" (.lit 0) (.var "n") targetCell where
  counted := targetCell
  width := .lit 0
  countedNames := []
  count := by qppm_kernel_rfl
  pitch := .lit 0
  footprint := by qppm_kernel_rfl
  hygiene := by qppm_kernel_rfl
  out := targetCell
  bodyScope := ⟨.var "site", []⟩
  scope := by qppm_kernel_rfl
  bodyAfter := insideRecords cmap
  bodyCirc := (allocated D R M cmap).1
  recordLayout := by qppm_kernel_rfl
  allocation := by qppm_kernel_rfl

noncomputable def cell (dim D R M : Nat) (cmap : CMap) :=
  CitedContractiveMeasurement.readout (printedContext dim D R M) 4 126
    (layout dim D R M cmap).inside (layout dim D R M cmap).bodyScope
    (layout dim D R M cmap).recordInside (.var "offset") q r (by qppm_kernel_rfl)

noncomputable def body (dim D R M : Nat) (cmap : CMap) :
    CitedPacketDraft.Draft (printedContext dim D R M) 8 127
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      (.forRange "i" (.lit 0) (.var "n") (Circ.mzInto q r))
      (.forRange "i" (.lit 0) (.var "n") targetCell) :=
  CitedPacketDraft.forRange (layout dim D R M cmap) (cell dim D R M cmap)
    rfl (by qppm_kernel_rfl)
    (fun env ↦ R + (GExpr.var "record").eval env []) (fun _ ↦ 0)

def targetGadget : PPMGadget :=
  (printedGs.find? (fun g ↦ g.name == "measurePhase")).get
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) (cmap : CMap) :
    CitedPacketDraft.Draft (printedContext dim D R M) 9 128
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorLocalCallees.readoutCall ShorLocalCallees.readoutTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorLocalCallees.measurePhase) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (body dim D R M cmap)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem bounds_exact (dim D R M : Nat) (cmap : CMap) (env : VarEnv) :
    (called dim D R M cmap).bounds env = Bounds.exact := by
  change Bounds.loop _ _ = _
  exact Bounds.loop_exact _ _ (fun _ ↦ rfl)

def parameters (n base rec cb offset site record : Nat) : VarEnv :=
  [("n", n), ("base", base), ("cb", cb), ("rec", rec),
    ("offset", offset), ("site", site), ("record", record)]

theorem conditions (dim D R M n base rec cb offset site record : Nat) (cmap : CMap)
    (hdata : offset + base + n ≤ cb) (hcb : cb + n ≤ D)
    (hanc : D ≤ R + record) (hrec : R + record ≤ M) (hfit : M < dim) :
    (called dim D R M cmap).conditions (parameters n base rec cb offset site record) := by
  qppm_prepare_closed [printedContext, ShorLocalCallees.context, parameters, q, r, insideRecords]

#verify_clean layout
#verify_clean cell
#verify_clean body
#verify_clean targetGadget
#verify_clean called
#verify_clean bounds_exact
#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout


