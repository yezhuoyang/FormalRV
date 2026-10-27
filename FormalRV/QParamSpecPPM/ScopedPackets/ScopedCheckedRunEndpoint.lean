import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRun

/-!
# Root execution of a checked compact run

This module proves `correct`, the root execution of a checked compact run. Both production compiler and
scoper pins are derived internally, so the client supplies the same finite input and resource obligations
as the composable packet endpoint.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedRunEndpoint

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)

/-- Successful actual scoped interpretation and its derived bound. Resource
namespace indices begin at zero; `ab`, `mb`, and `ma` are the explicit physical
placement expressions, and data retain their source indices. -/
theorem correct (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (env : VarEnv) (ae : ArrEnv) (dim D M lo hi : Nat) (ab mb ma : GExpr)
    (c : Circ) (data : List Nat)
    (hsf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check D env ae 0 c = true)
    (hr : Ready ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) c data)
    (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hpool : ∀ i ∈ items ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ (.lit 0) c,
      ∀ w ∈ PrimitiveRotation.clean ⟨ab, mb, ma, .lit 0⟩ i.before env ae i.rotation,
        w ∈ pool M lo hi)
    (ht : ∀ i ∈ items ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ (.lit 0) c,
      ∀ w ∈ PrimitiveRotation.touched ⟨ab, mb, ma, .lit 0⟩ i.before env ae i.site i.rotation,
        D ≤ w ∧ w < hi) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST c = some (PendingRun.flush ⟨rotations c, distinct c, .lit 0⟩) ∧
      PendingCompiler.SourceAt gs sf ae dim env 0 c Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact pgs tf ae dim ab mb ma env
          (PendingRun.flush ⟨rotations c, distinct c, .lit 0⟩) = some actual ∧
        ApproxLowersUpToJunkOn (pool M lo hi) actual Cs
          (junk ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim (.lit 0) c) 0 := by
  obtain ⟨Cs, hp, hs, hpacket⟩ := ScopedCheckedRun.packet gs sf pgs tf
    ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ env ae dim D M lo hi (.lit 0) (.lit 0) [] c data
    hsf htf hc hr hlo hD hhi hM hpool ht
  have hcompile : Circ.toQParamPPMAST c =
      some (PendingRun.flush ⟨rotations c, distinct c, .lit 0⟩) := by
    simp only [Circ.toQParamPPMAST, PendingRun.empty, hp, Option.map_some, QParamPPMAST.appS]
  have hscope := ScopedCalls.root_derives pgs tf
    (PendingRun.flush ⟨rotations c, distinct c, .lit 0⟩) (target (.lit 0) c)
    (ScopedRunAllocation.finalBase (.lit 0) (merged c))
    (ScopedRunAllocation.finalMap [] (merged c)) hs
  exact ⟨Cs, hpacket.correct pgs tf _ hcompile hscope⟩

#verify_clean correct

end FormalRV.QParamSpecPPM.ScopedCheckedRunEndpoint
