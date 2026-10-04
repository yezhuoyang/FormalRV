import FormalRV.QParamSpecPPM.CertifiedLoopBounds

/-! Bounds projections for certified composition. Unit amplification is proved independently
of the compiler's zero-error flag, and preserves an approximate neighbor's complete budget. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc ScopedProductionCore

namespace CertifiedPacket

theorem seq_unit_prefix_bounds {ctx sf tf s0 r0 off a b ta tb}
    (x : Certificate ctx sf tf s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb)
    (env : VarEnv) (h : x.packet.bounds env = Bounds.exact) :
    (seq x y).packet.bounds env = y.packet.bounds env :=
  CitedPacketDraft.seq_exact_prefix_bounds x.packet y.packet env h

theorem seq_unit_suffix_bounds {ctx sf tf s0 r0 off a b ta tb}
    (x : Certificate ctx sf tf s0 r0 off a ta)
    (y : Certificate ctx sf tf x.packet.after x.packet.records off b tb)
    (env : VarEnv) (h : y.packet.bounds env = Bounds.exact) :
    (seq x y).packet.bounds env = x.packet.bounds env :=
  CitedPacketDraft.seq_exact_suffix_bounds x.packet y.packet env h

theorem ite_unit_bounds {ctx sf tf s0 r0 off a b ta tb} (guard : GPred)
    (x : Certificate ctx sf tf s0 r0 off a ta)
    (y : Certificate ctx sf tf ⟨x.packet.after.next, s0.names⟩
      ⟨x.packet.records.base, r0.cmap⟩ off b tb)
    (env : VarEnv) (hx : x.packet.bounds env = Bounds.exact)
    (hy : y.packet.bounds env = Bounds.exact) :
    (ite guard x y).packet.bounds env = Bounds.exact := by
  change (if guard.eval env ctx.ae then x.packet.bounds env else y.packet.bounds env) = _
  rw [hx, hy, ite_self]

theorem callWithEntryBodies_bounds
    {s0 : Scope} {ctx sf tf r0 off name g pg args src target childScope childRecords}
    (hg : ctx.gs.find name = some g)
    (hp : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (arity : pg.params.length = args.length)
    (c : Certificate ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    (callWithEntryBodies hg hp arity c scope records sourceBody targetBody).packet.bounds =
      c.packet.bounds := by
  subst childScope
  subst childRecords
  subst src
  subst target
  rfl

theorem embed_bounds {target : QParamPPMAST} {ctx sf tf s0 r0 off src} (shift : GExpr)
    (c : Certificate ctx sf tf s0 r0 (.add off shift) src
      (target.substEWithAvoid (shift.freeVars []) [])) :
    (embed shift c).packet.bounds = c.packet.bounds := rfl

theorem atEntry_bounds {ctx sf tf s0 r0 s1 r1 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) (hs : s0 = s1) (hr : r0 = r1) :
    (atEntry c hs hr).packet.bounds = c.packet.bounds := rfl

#verify_clean seq_unit_prefix_bounds
#verify_clean seq_unit_suffix_bounds
#verify_clean ite_unit_bounds
#verify_clean callWithEntryBodies_bounds
#verify_clean embed_bounds
#verify_clean atEntry_bounds
end CertifiedPacket

theorem CertifiedBackwardLocal.forget_bounds {ctx sf tf s0 r0 off src target}
    (c : CertifiedBackwardLocal.Certificate ctx sf tf s0 r0 off src target) :
    c.forget.packet.bounds = c.packet.bounds := rfl

#verify_clean CertifiedBackwardLocal.forget_bounds
end FormalRV.QParamSpecPPM
