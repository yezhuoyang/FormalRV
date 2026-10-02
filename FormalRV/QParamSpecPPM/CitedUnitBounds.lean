import FormalRV.QParamSpecPPM.CitedLoopAssemblyProof
import FormalRV.QParamSpecPPM.CitedCallBodyTransport
import FormalRV.QParamSpecPPM.CitedPacketEntry
import FormalRV.QParamSpecPPM.DescendingBounds

/-! Unit amplification survives retained calls and either loop order. These scalar laws
preserve every component of an approximate suffix's budget when its prefix is exact. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM CitedCallSemantics
open ScopedProductionCore

theorem ScopedProductionCore.Bounds.exact_seq (b : Bounds) :
    Bounds.exact.seq b = b := by
  cases b
  simp [Bounds.seq, Bounds.exact]

theorem ScopedProductionCore.Bounds.seq_exact (b : Bounds) :
    b.seq Bounds.exact = b := by
  cases b
  simp [Bounds.seq, Bounds.exact]

theorem ScopedProductionCore.Bounds.loop_exact (b : Nat → Bounds) (n : Nat)
    (h : ∀ k, b k = Bounds.exact) : Bounds.loop b n = Bounds.exact := by
  have hb : b = fun _ ↦ Bounds.exact := funext h
  rw [hb]
  simpa only [Bounds.exact, mul_zero] using Bounds.loop_constant 0 n

theorem ScopedProductionCore.Bounds.down_exact (b : Nat → Bounds) (n : Nat)
    (h : ∀ k, b k = Bounds.exact) : Bounds.down b n = Bounds.exact := by
  have hb : b = fun _ ↦ Bounds.exact := funext h
  rw [hb]
  simpa only [Bounds.exact, mul_zero] using Bounds.down_constant 0 n

theorem CitedCallDraft.callWithEntryBodies_bounds
    {s0 : Scope} {ctx sf tf r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : CitedCallDraft.Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    (CitedCallDraft.callWithEntryBodies sourceLookup targetLookup d scope records
      sourceBody targetBody).bounds = d.bounds := by
  subst childScope
  subst childRecords
  subst src
  subst target
  rfl

theorem CitedBackwardDraft.callWithEntryBodies_bounds
    {s0 : Scope} {ctx sf tf r0 off name g pg args src target childScope childRecords}
    (sourceLookup : ctx.gs.find name = some g)
    (targetLookup : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (d : CitedBackwardDraft.Draft ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    (CitedBackwardDraft.callWithEntryBodies sourceLookup targetLookup d scope records
      sourceBody targetBody).bounds = d.bounds := by
  subst childScope
  subst childRecords
  subst src
  subst target
  rfl

theorem CitedLoopDraft.assembleChecked_bounds
    {ctx sf tf s0 r0 off src body v lo hi}
    (rightAssociated : Bool)
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : CitedCallDraft.Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (env : VarEnv) :
    (CitedLoopDraft.assembleChecked rightAssociated layout d ancillas records).bounds env =
      Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
        (hi.eval env ctx.ae - lo.eval env ctx.ae) := by
  cases rightAssociated <;> rfl

/-- An exact, unit-amplification prefix preserves the suffix's entire certified budget. -/
theorem CitedPacketDraft.seq_exact_prefix_bounds {ctx sf tf s0 r0 off a b ta tb}
    (x : CitedPacketDraft.Draft ctx sf tf s0 r0 off a ta)
    (y : CitedPacketDraft.Draft ctx sf tf x.after x.records off b tb)
    (env : VarEnv) (h : x.bounds env = Bounds.exact) :
    (CitedPacketDraft.seq x y).bounds env = y.bounds env := by
  change (x.bounds env).seq (y.bounds env) = _
  rw [h, Bounds.exact_seq]

/-- An exact, unit-amplification suffix preserves the prefix's approximation allowance. -/
theorem CitedPacketDraft.seq_exact_suffix_bounds {ctx sf tf s0 r0 off a b ta tb}
    (x : CitedPacketDraft.Draft ctx sf tf s0 r0 off a ta)
    (y : CitedPacketDraft.Draft ctx sf tf x.after x.records off b tb)
    (env : VarEnv) (h : y.bounds env = Bounds.exact) :
    (CitedPacketDraft.seq x y).bounds env = x.bounds env := by
  change (x.bounds env).seq (y.bounds env) = _
  rw [h, Bounds.seq_exact]

#verify_clean ScopedProductionCore.Bounds.exact_seq
#verify_clean ScopedProductionCore.Bounds.seq_exact
#verify_clean ScopedProductionCore.Bounds.loop_exact
#verify_clean ScopedProductionCore.Bounds.down_exact
#verify_clean CitedCallDraft.callWithEntryBodies_bounds
#verify_clean CitedBackwardDraft.callWithEntryBodies_bounds
#verify_clean CitedLoopDraft.assembleChecked_bounds
#verify_clean CitedPacketDraft.seq_exact_prefix_bounds
#verify_clean CitedPacketDraft.seq_exact_suffix_bounds

end FormalRV.QParamSpecPPM
