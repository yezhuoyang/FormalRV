import FormalRV.QParamSpecPPM.ScopedCallBoundary
import FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals

/-! Produce a call packet from actual library lookup, a syntactic compatibility check,
and scalar resource inequalities. The child quantum packet is constructed internally by the
existing maximal-run prover. No source command model, target channel identity, frame equation,
per-rotation readiness proof, or child packet is an input. Calls remain in the emitted AST.
This producer covers forward identity-placed calls whose instantiated bodies are exact runs. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedCall

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.Descent
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedCallBoundary
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target command junk runFactor)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

theorem packet (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim D : Nat)
    (base : GExpr) (am : AMap) (name : String) (args : List GExpr)
    (g : GadgetDef) (pg : PPMGadget)
    (link : Linked gs pgs name args g pg)
    (compat : Compatible g pg args base)
    (shape : SourceCallSubstitution.binderFree g.body = true)
    (hsf : depth g.body ≤ sf) (htf : (merged (sourceBody g args)).length + 16 ≤ tf)
    (hc : check D env ae (cfg.dataOff.eval env ae) (sourceBody g args) = true)
    (hb : ScopedCheckedRunIntervals.backendCheck (sourceBody g args) = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged (sourceBody g args)) ≤
      recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged (sourceBody g args)) ≤
      cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae < dim) :
    ∃ Cs : BaseCom dim,
      inlineAt pgs (tf + 1) base am (.call name args MapExpr.idM) =
        some (target base (sourceBody g args),
          ScopedRunAllocation.finalBase base (merged (sourceBody g args)), []) ∧
      ScopedProgramComposition.Packet gs (sf + 1) cfg st
        (PrimitiveRunAllocation.after cfg st (merged (sourceBody g args))) ae dim env
        (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
        (recordStart cfg st env ae + 3 * preparationCount (merged (sourceBody g args)))
        (.call name args MapExpr.idM) (target base (sourceBody g args))
        (command cfg st env ae dim base (sourceBody g args)) Cs
        (junk cfg st env ae dim base (sourceBody g args)) 0
        (ExactChannelBounds.factor (command cfg st env ae dim base (sourceBody g args)))
        (runFactor cfg st env ae dim base (sourceBody g args) * ExactChannelBounds.factor Cs)
        (runFactor cfg st env ae dim base (sourceBody g args)) := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base (sourceBody g args)
    hc hb hda har hrm hm
  obtain ⟨Cs, hp, hs, pk⟩ := ScopedCheckedRun.packet gs sf pgs tf cfg st env ae dim D
    (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
    (recordStart cfg st env ae + 3 * preparationCount (merged (sourceBody g args)))
    base (.lit 0) [] (sourceBody g args) (List.range D)
    (by simpa only [sourceBody, depth_substE] using hsf) htf hc hl.ready
    (by omega) (by omega) hrm hm hl.clean hl.touched
  have compiled : Circ.toQParamPPMAST (sourceBody g args) =
      some (PendingRun.flush ⟨rotations (sourceBody g args), distinct (sourceBody g args),
        .lit 0⟩) := by
    simp only [Circ.toQParamPPMAST, PendingRun.empty, hp, Option.map_some, QParamPPMAST.appS]
  have body_pin := Option.some.inj (compat.symm.trans compiled)
  refine ⟨Cs, ?_, ScopedCallBoundary.packet args link.source_lookup link.forward shape hsf pk⟩
  apply inline_id pgs tf base _ am _ name args pg _ link.target_lookup
    (link.parameters ▸ link.arity)
  rw [body_pin]
  exact hs

/-- Actual root compilation and scoped interpretation are proved, with fresh zero-based VM
namespaces. The source command is obtained from the source checker, rather than supplied. -/
theorem correct (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D : Nat) (ab mb ma : GExpr)
    (name : String) (args : List GExpr) (g : GadgetDef) (pg : PPMGadget)
    (link : Linked gs pgs name args g pg) (compat : Compatible g pg args (.lit 0))
    (shape : SourceCallSubstitution.binderFree g.body = true)
    (hsf : depth g.body ≤ sf) (htf : (merged (sourceBody g args)).length + 16 ≤ tf)
    (hc : check D env ae 0 (sourceBody g args) = true)
    (hb : ScopedCheckedRunIntervals.backendCheck (sourceBody g args) = true)
    (hda : D ≤ ab.eval env ae)
    (har : ab.eval env ae + preparationCount (merged (sourceBody g args)) ≤ mb.eval env ae)
    (hrm : mb.eval env ae + 3 * preparationCount (merged (sourceBody g args)) ≤ ma.eval env ae)
    (hm : ma.eval env ae < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST (.call name args MapExpr.idM) = some (.call name args MapExpr.idM) ∧
      PendingCompiler.SourceAt gs (sf + 1) ae dim env 0 (.call name args MapExpr.idM) Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs (tf + 1) ae dim ab mb ma env
          (.call name args MapExpr.idM) = some actual ∧
        ApproxLowersUpToJunkOn
          (pool (ma.eval env ae) (mb.eval env ae)
            (mb.eval env ae + 3 * preparationCount (merged (sourceBody g args)))) actual Cs
          (junk ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) (sourceBody g args)) 0 := by
  obtain ⟨Cs, hs, pk⟩ := packet gs sf pgs tf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D
    (.lit 0) [] name args g pg link compat shape hsf htf hc hb hda har hrm hm
  exact ⟨Cs, pk.correct pgs (tf + 1) _ (compile_call name args MapExpr.idM)
    (root_derives pgs (tf + 1) _ _ _ [] hs)⟩

#verify_clean packet
#verify_clean correct

end FormalRV.QParamSpecPPM.ScopedCheckedCall
