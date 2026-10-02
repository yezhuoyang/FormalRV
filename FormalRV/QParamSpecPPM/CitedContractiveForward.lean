import FormalRV.QParamSpecPPM.CitedPacketDraft
import FormalRV.QParamSpecPPM.PrimitiveRunPacket

/-! Forward retained-call runs with unit amplification from the existing primitive theorem.
The ordinary run's complete conditions, allocation cursor and interval remain unchanged. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedContractiveForward

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics
open ProductionDraft (Context)
open ScopedProductionCore (Bounds)

noncomputable def runAt (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names)) :
    CitedPacketDraft.Draft ctx sf tf s0 r0 off src target where
  after := s1
  records := (ProductionDraft.run ctx sf r0 off site src).after
  lo := (ProductionDraft.run ctx sf r0 off site src).lo
  hi := (ProductionDraft.run ctx sf r0 off site src).hi
  bounds _ := Bounds.exact
  conditions := (ProductionDraft.run ctx sf r0 off site src).conditions
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨hf, hc, hb, hda, har, hrm, hm, hdim⟩ := h
    obtain ⟨P, S, J, hp⟩ := PrimitiveRunPacket.produce ctx.gs sf (ctx.cfgAt off) r0 ctx.ae
      ctx.dim ctx.D env site src hf hc hb hda har
      (by simpa only [Context.cfgAt, hm] using hrm)
      (by simpa only [Context.cfgAt, hm] using hdim)
    refine ⟨P, S, J, ?_⟩
    simpa only [ProductionDraft.run, Context.cfgAt, hm] using
      CitedCallPacket.Packet.of_scoped (b := Bounds.exact) closed scope hp

theorem conditions_unchanged (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names)) :
    (runAt ctx sf tf s0 s1 r0 off site src target closed scope).conditions =
      (ProductionDraft.run ctx sf r0 off site src).conditions := rfl

theorem bounds_exact (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names))
    (env : VarEnv) :
    (runAt ctx sf tf s0 s1 r0 off site src target closed scope).bounds env = Bounds.exact := rfl

#verify_clean runAt
#verify_clean conditions_unchanged
#verify_clean bounds_exact

end FormalRV.QParamSpecPPM.CitedContractiveForward
