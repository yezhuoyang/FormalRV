import FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH

/-! Reuse one produced nparH proof across actual saved artifact libraries. DJ's saved row
matches. Shor's library supports the generated source row under explicit placement bounds,
but its saved row omits those bounds. LP2 repeats private measurement names; ShorLegacy has no
quantum contract for this gadget. These boundaries are checked, not counted as saved-row
certificates. No per-file gate or target-quantum lemma is added. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparHCorpus

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH

namespace DJ

qppm_file_def artifact from "FormalRV/Examples/DJ/DJ.qppm"
qppm_spec_def row from "FormalRV/Examples/DJ/DJ.qppm" for "nparH"

def resolvedGs : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate artifact.gadgets).getD []

theorem pins : ScopedProducedSpec.Pins Synthesis.truncate artifact.gadgets resolvedGs 64
    invocation emitted emitted out width := by constructor <;> rfl

theorem parsed_spec (dim base n F : Nat) (hfit : base+13*n < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate artifact.gadgets 64 [] dim
        (.lit (base+n)) (.lit (base+4*n)) (.lit (base+13*n)) (env base n) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple row row_defs F
        (Obligation.ctxOfEnv dim (env base n)) dim actual := by
  obtain ⟨actual, ht, hs⟩ := from_library artifact.gadgets resolvedGs pins
    row_defs dim base n F hfit
  exact ⟨actual, ht, hs⟩

end DJ

namespace Shor

qppm_file_def artifact from "FormalRV/Examples/Shor/Shor.qppm"
qppm_spec_def row from "FormalRV/Examples/Shor/Shor.qppm" for "nparH"

def resolvedGs : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate artifact.gadgets).getD []

theorem pins : ScopedProducedSpec.Pins Synthesis.truncate artifact.gadgets resolvedGs 64
    invocation emitted emitted out width := by constructor <;> rfl

theorem generated_spec (dim base n F : Nat) (hfit : base+13*n < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate artifact.gadgets 64 [] dim
        (.lit (base+n)) (.lit (base+4*n)) (.lit (base+13*n)) (env base n) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block none (.lit 1) nparHReq) row_defs F
        (Obligation.ctxOfEnv dim (env base n)) dim actual := by
  obtain ⟨actual, ht, hs⟩ := from_library artifact.gadgets resolvedGs pins
    row_defs dim base n F hfit
  exact ⟨actual, ht, hs⟩

/-- The saved source-sized bound does not imply the concrete VM placement used here. -/
theorem missing_workspace_bound (F : Nat) :
    row.pre row_defs F (Obligation.ctxOfEnv 2 (env 0 1)) ∧ ¬ (0+13*1 < 2) := by
  constructor
  · change SProp'.holds row_defs F (Obligation.ctxOfEnv 2 (env 0 1))
      (.and (.cmp .lt (.lit 0) (.var "n"))
        (.cmp .le (.add (.var "base") (.var "n")) (.var "dim")))
    norm_num [SProp'.holds, SExpr.evalF,
      env, HLayerPacket.env, Obligation.ctxOfEnv, Ctx.lookupVar, toN, toI, CmpOp.rel,
      List.find?_cons, show ("dim" == "n") = false from by decide,
      show ("dim" == "base") = false from by decide,
      show ("base" == "n") = false from by decide]
  · omega

end Shor

namespace ShorLP2

qppm_file_def artifact from "FormalRV/Examples/Shor/Shor_LP2.qppm"

def resolvedGs : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate artifact.gadgets).getD []

def savedBody : QParamPPMAST :=
  ((artifact.gadgets.find? (fun g ↦ g.name == "nparH")).map PPMGadget.body).getD .nop

theorem repeated_private_names :
    ToCirc.mWrites savedBody = [.lit 0, .lit 1, .lit 0, .lit 1, .lit 0, .lit 1] := rfl

theorem single_assignment_check_fails : ToCirc.mSlotsSingleAssigned savedBody = false := rfl

end ShorLP2

namespace ExShor

qppm_file_def artifact from "FormalRV/Examples/Shor/ShorLegacy.qppm"

def resolvedGs : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate artifact.gadgets).getD []

theorem pins : ScopedProducedSpec.Pins Synthesis.truncate artifact.gadgets resolvedGs 64
    invocation emitted emitted out width := by constructor <;> rfl

theorem generated_spec (de : DefEnv) (dim base n F : Nat) (hfit : base+13*n < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate artifact.gadgets 64 [] dim
        (.lit (base+n)) (.lit (base+4*n)) (.lit (base+13*n)) (env base n) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block none (.lit 1) nparHReq) de F
        (Obligation.ctxOfEnv dim (env base n)) dim actual := by
  obtain ⟨actual, ht, hs⟩ := from_library artifact.gadgets resolvedGs pins
    de dim base n F hfit
  exact ⟨actual, ht, hs⟩

theorem missing_quantum_contract :
    ((artifact.specs.find? (fun s ↦ s.1 == "nparH")).map Prod.snd) = some
      ["  verify source-spec", "  verify parameter-bindings", "  verify execution-pins",
        "  verify local-compilation", "  verify clean-resources", "  verify local-frame",
        "  verify error-budget", "  verify preserved-clauses",
        "  resource   { meas: n·6, frame: n·6, magicT: 0, synthEps: 0 }"] := rfl

end ExShor

#verify_clean DJ.pins
#verify_clean DJ.parsed_spec
#verify_clean Shor.pins
#verify_clean Shor.generated_spec
#verify_clean Shor.missing_workspace_bound
#verify_clean ShorLP2.repeated_private_names
#verify_clean ShorLP2.single_assignment_check_fails
#verify_clean ExShor.pins
#verify_clean ExShor.generated_spec
#verify_clean ExShor.missing_quantum_contract

end FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparHCorpus
