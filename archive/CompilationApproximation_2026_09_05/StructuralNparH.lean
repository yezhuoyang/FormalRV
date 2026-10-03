import FormalRV.QParamSpecPPM.ScopedProducedSpec
import FormalRV.QParamSpecPPM.ScopedProductionBounds
import FormalRV.Examples.Primer.NparHMechanical
import FormalRV.Examples.Primer.ArtifactIsTheCompilation

/-! The actual Primer nparH call through the shared structural producer. The source
superposition theorem is reused; the target quantum proof comes from the generic run,
loop and call induction. Both gadget libraries and the target row are parsed artifacts. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedPacketProducer
open FormalRV.QParamSpecPPM.ScopedCallBoundary
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.Primer
open FormalRV.Examples.Primer.ArtifactIsTheCompilation (primerQppm)

qppm_spec_def targetSpec from "FormalRV/Examples/Primer/primer.qppm" for "nparH"

def callee : GadgetDef :=
  (GadgetEnv.find primerGadgets "nparH").getD ⟨"missing", [], .skip, ""⟩
def rawGadget : PPMGadget :=
  (primerQppm.gadgets.find? (fun d ↦ d.name == "nparH")).getD ⟨"missing", [], .nop⟩
def compilerGadget : PPMGadget :=
  ⟨callee.name, callee.params, (Circ.toQParamPPMAST callee.body).getD .nop⟩
def compilerGs : PPMGadgetEnv := [compilerGadget]
def resolvedGadgets : PPMGadgetEnv :=
  (Synthesis.resolveGadgets Synthesis.truncate primerQppm.gadgets).getD []
def args : List GExpr := [.var "n", .var "base"]
def invocation : Circ := .call "nparH" args MapExpr.idM
def emitted : QParamPPMAST := .call "nparH" args MapExpr.idM
def q : GExpr := .add (.var "base") (.var "i")
def body : Circ := .H q
def site : GExpr := .mul (.var "i") (.lit 3)
def rawCell : QParamPPMAST := DJTransport.normApp (ScopedCheckedRun.target site body)
def cell : QParamPPMAST :=
  match (ScopedCalls.inlineCallsScoped resolvedGadgets 64 emitted).getD (.nop, .lit 0) with
  | (.forRange _ _ _ body, _) => body
  | _ => .nop
def out : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") cell
def width : GExpr := .mul (.sub (.var "n") (.lit 0)) (.lit 3)
def start : Cursor := ⟨.lit 0, []⟩
def inside : Cursor := loopInside start "i" (.lit 0) (.var "n") cell
def rawAfter (cfg : Placement) : Cursor :=
  PrimitiveRunAllocation.after cfg inside (ScopedCheckedRun.merged body)
def allocatedCell (cfg : Placement) : Circ × GExpr × CMap :=
  (allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff inside.base inside.cmap cell).getD
    (.skip, .lit 0, [])
def after (cfg : Placement) : Cursor :=
  ⟨(allocatedCell cfg).2.1, (allocatedCell cfg).2.2⟩
def finish : Cursor := loopAfter start "i" (.lit 0) (.var "n") cell

theorem link : ScopedProducedCalls.Linked primerGadgets compilerGs
    "nparH" args callee compilerGadget :=
  .of_raw ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pins : ScopedProducedSpec.Pins Synthesis.truncate primerQppm.gadgets resolvedGadgets
    64 invocation emitted emitted out width := by
  constructor <;> rfl

def config := HLayerPacket.config
def env := HLayerPacket.env

noncomputable def stepBounds (dim base n k : Nat) : Bounds :=
  runBounds primerGadgets 1 (config base n) inside [] dim
    (("i", k) :: env base n) site body
noncomputable def budget (dim base n : Nat) : Bounds :=
  Bounds.loop (stepBounds dim base n) n

theorem pitch (e : VarEnv) : (recordPitch "i" (.var "n") (mWidth cell)).eval e [] = 9 := rfl

theorem preparations :
    ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged body) = 3 := rfl

theorem admission (dim base n : Nat) (hfit : base+13*n < dim) :
    Checked primerGadgets compilerGs (config base n) [] dim (base+n) 3
      (env base n) start finish 0 (base+13*n) (base+4*n) (base+4*n+9*n)
      invocation out (budget dim base n) := by
  apply Checked.call args link (by decide) (by decide) (by decide)
  change Checked _ _ _ _ _ _ 2 _ _ _ _ _ _ _
    (.forRange "i" (.lit 0) (.var "n") body) out (budget dim base n)
  let bodyCirc := (allocCircAt (config base n).ancBase (config base n).mBase
    (config base n).measAnc (config base n).dataOff inside.base inside.cmap cell).getD
      (.skip, (after (config base n)).base, (after (config base n)).cmap)
  have h := Checked.forRange (gs := primerGadgets) (rawGs := compilerGs)
    (cfg := config base n) (ae := []) (dim := dim) (D := base+n) (sf := 1)
    (env := env base n) (st := start) (bodyAfter := after (config base n))
    (off := 0) (M := base+13*n) (r := base+4*n) (pitch := 9) (body := body) (out := cell)
    "i" (.lit 0) (.var "n") bodyCirc.1 (stepBounds dim base n)
    (by decide) (by rfl) (by omega) (by simp [env, HLayerPacket.env, nexpr_eval]; omega) hfit
    (by
      intro k hk
      have hn : k < n := by simpa [env, HLayerPacket.env, nexpr_eval] using hk
      have hc : RunCertificateProducer.check (base+n) (("i", k) :: env base n) []
          ((config base n).dataOff.eval (("i", k) :: env base n) []) body = true := by
        simp [RunCertificateProducer.check, body, q, config, HLayerPacket.config,
          env, HLayerPacket.env, nexpr_eval]
        omega
      have hr := Checked.run (gs := primerGadgets) (rawGs := compilerGs)
        (cfg := config base n) (ae := []) (dim := dim) (D := base+n) 1
        (("i", k) :: env base n) inside site body (by decide) hc (by decide)
        (by simp [ScopedRunIntervals.ancStart, config, HLayerPacket.config, site,
          env, HLayerPacket.env, nexpr_eval])
        (by
          simp [ScopedRunIntervals.ancStart, ScopedRunIntervals.recordStart, config,
            HLayerPacket.config, inside, loopInside, start, site, pitch,
            env, HLayerPacket.env, nexpr_eval]
          change base+n+k*3+3 ≤ base+4*n+k*9
          omega)
        (by
          simp [ScopedRunIntervals.recordStart, config, HLayerPacket.config, inside,
            loopInside, start, pitch, env, HLayerPacket.env, nexpr_eval]
          change base+4*n+k*9+9 ≤ base+13*n
          omega) hfit
      have hn := Checked.normalize (ScopedCheckedRunLoops.BodySyntax.normalized
        (raw := ScopedCheckedRun.target site body) (by decide)) hr
      have hp := Checked.reallocate (s2 := after (config base n))
        (out := cell) (allocatedCell (config base n)).1 (by rfl) (by rfl) hn
      simpa [stepBounds, rawCell, rawAfter, inside, loopInside, start,
        ScopedRunIntervals.recordStart, config, HLayerPacket.config, pitch,
        env, HLayerPacket.env, nexpr_eval, preparations, Nat.mul_add, Nat.add_mul,
        Nat.mul_comm, Nat.add_assoc] using hp)
  simpa [out, budget, finish, env, HLayerPacket.env, nexpr_eval] using h

theorem error_zero (dim base n : Nat) : (budget dim base n).error = 0 :=
  Bounds.loop_error_zero _ _ (fun _ ↦ rfl)

theorem source_execution (dim base n : Nat) :
    SourceExecution.At primerGadgets 3 [] dim (env base n) 0 invocation
      (HLayerPacket.sourceCommand dim base n) := by
  apply SourceScopedSubstitution.call_id args link.source_lookup link.forward
    (by decide) (by decide) (by decide)
  have h := SourceExecution.At.forRange (gs := primerGadgets) (fuel := 1) (ae := [])
    (dim := dim) (env := env base n) (off := 0) (body := body)
    "i" (.lit 0) (.var "n") (HLayerPacket.ideal dim base) (by
      intro k hk
      simpa [body, q, HLayerPacket.ideal, env, HLayerPacket.env, nexpr_eval] using
        SourceExecution.At.h primerGadgets 0 [] dim (("i", k) :: env base n) 0 q)
  simpa [HLayerPacket.sourceCommand, sourceBody, env, HLayerPacket.env, nexpr_eval] using h

/-- A different artifact library needs only its actual scoper pin. The same admitted tree
and existing source proof are reused; no target quantum or resource lemma is supplied. -/
theorem from_library (rawGs pgs : PPMGadgetEnv)
    (pin : ScopedProducedSpec.Pins Synthesis.truncate rawGs pgs 64
      invocation emitted emitted out width)
    (de : DefEnv) (dim base n F : Nat) (hfit : base+13*n < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate rawGs 64 [] dim
        (.lit (base+n)) (.lit (base+4*n)) (.lit (base+13*n)) (env base n) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block none (.lit 1) nparHReq)
        de F (Obligation.ctxOfEnv dim (env base n)) dim actual := by
  have h := ScopedProducedSpec.exact_source de F (Obligation.ctxOfEnv dim (env base n))
    nparHReq none (.lit 1) (admission dim base n hfit) pin (by
      intro S hs
      have he : S = HLayerPacket.sourceCommand dim base n :=
        Option.some.inj (hs.symm.trans (source_execution dim base n).source)
      rw [he]
      exact NparHMechanical.source_spec de F dim base n (by omega))
    (by rw [error_zero]; exact NparHMechanical.inputs de F dim base n hfit)
  obtain ⟨_, S, actual, _, ht, hs⟩ := h
  exact ⟨actual, ht, hs⟩

theorem parsed_spec (dim base n F : Nat) (hfit : base+13*n < dim) :
    ∃ actual : BaseCom dim,
      ScopedInterpretation.denote Synthesis.truncate primerQppm.gadgets 64 [] dim
        (.lit (base+n)) (.lit (base+4*n)) (.lit (base+13*n)) (env base n) emitted = some actual ∧
      SpecErrorResolved.approxSpecTriple targetSpec targetSpec_defs F
        (Obligation.ctxOfEnv dim (env base n)) dim actual := by
  obtain ⟨actual, ht, hs⟩ := from_library primerQppm.gadgets resolvedGadgets pins
    targetSpec_defs dim base n F hfit
  exact ⟨actual, ht, hs⟩

def wrongControls : QParamPPMAST → QParamPPMAST
  | .app a b => .app (wrongControls a) (wrongControls b)
  | .cond _ b => .cond ⟨.lit 1000, .m⟩ b
  | p => p

theorem wrong_controls_rejected (base n : Nat) :
    allocCircAt (config base n).ancBase (config base n).mBase (config base n).measAnc
      (config base n).dataOff inside.base inside.cmap (wrongControls cell) = none := rfl

theorem nonvacuous (F : Nat) :
    nparHReq.pre targetSpec_defs F (Obligation.ctxOfEnv 14 (env 0 1)) ∧ 0+13*1 < 14 := by
  constructor
  · norm_num [SpecBlock.pre, nparHReq, underBinders, SProp'.holds, SExpr.evalF,
      env, HLayerPacket.env, Obligation.ctxOfEnv, Ctx.lookupVar, toN, toI, CmpOp.rel,
      List.find?_cons, show ("dim" == "n") = false from by decide,
      show ("dim" == "base") = false from by decide,
      show ("base" == "n") = false from by decide]
  · omega

#verify_clean link
#verify_clean pins
#verify_clean pitch
#verify_clean preparations
#verify_clean admission
#verify_clean error_zero
#verify_clean source_execution
#verify_clean from_library
#verify_clean parsed_spec
#verify_clean wrong_controls_rejected
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.StructuralNparH
