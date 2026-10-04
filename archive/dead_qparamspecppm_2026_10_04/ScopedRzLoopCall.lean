import FormalRV.QParamSpecPPM.ScopedStructuralCall
import FormalRV.QParamSpecPPM.ScopedRzLoop

/-! A producer for calls to symbolic Rz loops realized by the explicit truncation policy.
The contract contains only source/library/argument checks. Quantum lowering, local frames,
source execution and the additive compiler-error bound are constructed internally. The
emitted call and its callee loop survive compilation and policy resolution. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedRzLoopCall

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedCallBoundary
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RzLadderPacket (compiledCommand sourceCommand)

/-- Source and target shapes are equations of the actual substituted syntax. No channel,
error inequality, allocation certificate or child Packet is hidden in this contract. -/
structure Checked (gs : GadgetEnv) (rawGs pgs : PPMGadgetEnv) (name : String)
    (args : List GExpr) (g : GadgetDef) (rawG pg : PPMGadget)
    (v : String) (n q k : GExpr) : Prop where
  link : Linked gs rawGs name args g rawG
  library : Synthesis.resolveGadgets Synthesis.truncate rawGs = some pgs
  lookup : pgs.find? (fun d ↦ d.name == name) = some pg
  parameters : pg.params = g.params
  source_shape : sourceBody g args = ScopedRzLoop.source v n q k
  target_shape : targetBody pg args (.lit 0) = ScopedRzLoop.target v n
  capture : SourceScopedSubstitution.avoidsCheck (g.params.zip args) g.body = true
  calls : SourceScopedSubstitution.forwardCalls gs g.body = true
  fuel : depth g.body ≤ 2

theorem packet (gs : GadgetEnv) (rawGs pgs : PPMGadgetEnv) (env : VarEnv) (ae : ArrEnv)
    (dim D M cursor : Nat) (ab mb ma : GExpr) (name : String) (args : List GExpr)
    (g : GadgetDef) (rawG pg : PPMGadget) (v : String) (n q k : GExpr)
    (checked : Checked gs rawGs pgs name args g rawG pg v n q k)
    (hqfree : v ∉ q.freeVars []) (hkfree : v ∉ k.freeVars [])
    (hq : q.eval env ae < D) (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    ScopedCalls.inlineCallsScoped pgs 3 (.call name args MapExpr.idM) =
        some (ScopedRzLoop.target v n, .lit 0) ∧
      ScopedProgramComposition.Packet gs 3 ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩
        (ScopedRzLoop.finish ⟨.lit 0, []⟩ v n) ae dim env 0 D M cursor cursor
        (.call name args MapExpr.idM) (ScopedRzLoop.target v n)
        (compiledCommand dim (n.eval env ae))
        (sourceCommand dim (q.eval env ae) (n.eval env ae) (k.eval env ae)) id
        ((n.eval env ae : ℝ) * RzTruncationPacket.error (k.eval env ae)) 1 1 1 := by
  have child := ScopedRzLoop.packet gs ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ ae env dim 0
    D M cursor v n q k hqfree hkfree (fun _ _ ↦ rfl) (by simpa using hq) hD hcursor hM
  rw [← checked.source_shape] at child
  have pk := ScopedStructuralCall.packet args checked.link.source_lookup checked.link.forward
    checked.capture checked.calls checked.fuel child
  have hs := ScopedCallBoundary.inline_id pgs 2 (.lit 0) (.lit 0) [] [] name args pg
    (ScopedRzLoop.target v n) checked.lookup (checked.parameters ▸ checked.link.arity)
    (by rw [checked.target_shape]; exact ScopedRzLoop.scoping pgs v n)
  exact ⟨ScopedCalls.root_derives pgs 3 _ _ _ [] hs, by simpa only [Nat.zero_add] using pk⟩

/-- The actual resolved library and emitted call are used by the interpreter. Successful
lowering includes the source loop's positive allowance whenever it executes at least once. -/
theorem correct (gs : GadgetEnv) (rawGs pgs : PPMGadgetEnv) (env : VarEnv) (ae : ArrEnv)
    (dim D M cursor : Nat) (ab mb ma : GExpr) (name : String) (args : List GExpr)
    (g : GadgetDef) (rawG pg : PPMGadget) (v : String) (n q k : GExpr)
    (checked : Checked gs rawGs pgs name args g rawG pg v n q k)
    (hqfree : v ∉ q.freeVars []) (hkfree : v ∉ k.freeVars [])
    (hq : q.eval env ae < D) (hD : D ≤ cursor) (hcursor : cursor ≤ M) (hM : M < dim) :
    Circ.toQParamPPMAST (.call name args MapExpr.idM) = some (.call name args MapExpr.idM) ∧
      PendingCompiler.SourceAt gs 3 ae dim env 0 (.call name args MapExpr.idM)
        (sourceCommand dim (q.eval env ae) (n.eval env ae) (k.eval env ae)) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denote Synthesis.truncate rawGs 3 ae dim ab mb ma env
          (.call name args MapExpr.idM) = some actual ∧
        ApproxLowersUpToJunkOn (pool M cursor cursor) actual
          (sourceCommand dim (q.eval env ae) (n.eval env ae) (k.eval env ae)) id
          ((n.eval env ae : ℝ) * RzTruncationPacket.error (k.eval env ae)) := by
  obtain ⟨hs, pk⟩ := packet gs rawGs pgs env ae dim D M cursor ab mb ma name args g rawG pg
    v n q k checked hqfree hkfree hq hD hcursor hM
  exact pk.correct_resolved Synthesis.truncate rawGs pgs 3 (.lit 0)
    (compile_call name args MapExpr.idM) checked.library rfl hs

#verify_clean packet
#verify_clean correct

end FormalRV.QParamSpecPPM.ScopedRzLoopCall
