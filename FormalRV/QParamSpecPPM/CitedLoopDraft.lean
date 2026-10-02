import FormalRV.QParamSpecPPM.CitedCallDraft
import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! Loop assembly consumes a supplied layout certificate, checks the child's final cursors,
and generates the existing interval and offset conditions. No expanded-body check is attempted
when a layout provider refuses a request. Both source loop associations share this adapter. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedLoopDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.CitedCallDraft
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

private instance : DecidableEq Scope := fun a b ↦
  decidable_of_iff (a.next = b.next ∧ a.names = b.names) (by
    cases a; cases b; simp only [Scope.mk.injEq])

private instance : DecidableEq Cursor := fun a b ↦
  decidable_of_iff (a.base = b.base ∧ a.cmap = b.cmap) (by
    cases a; cases b; simp only [Cursor.mk.injEq])

abbrev Layouts (ctx : Context) := (tf : Nat) → (s0 : Scope) → (r0 : Cursor) →
  (off : GExpr) → (v : String) → (lo hi : GExpr) → (body : QParamPPMAST) →
  Option (LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)

def none (ctx : Context) : Layouts ctx := fun _ _ _ _ _ _ _ _ ↦ Option.none

structure Key where
  fuel : Nat
  ancilla : GExpr
  ancillaNames : ScopedCalls.AMap
  record : GExpr
  recordNames : ToCirc.CMap
  offset : GExpr
  binder : String
  lower : GExpr
  upper : GExpr
  body : QParamPPMAST
  deriving DecidableEq

abbrev Certificate (ctx : Context) (k : Key) :=
  LoopLayout ctx.pgs k.fuel (ctx.cfgAt k.offset) ⟨k.ancilla, k.ancillaNames⟩
    ⟨k.record, k.recordNames⟩ k.binder k.lower k.upper k.body

structure Entry (ctx : Context) where
  key : Key
  certificate : Certificate ctx key

def lookup (ctx : Context) (wanted : Key) : List (Entry ctx) → Option (Certificate ctx wanted)
  | [] => Option.none
  | entry :: rest =>
    if h : entry.key = wanted then some (h ▸ entry.certificate) else lookup ctx wanted rest

def catalog (ctx : Context) (entries : List (Entry ctx)) : Layouts ctx :=
  fun tf s0 r0 off v lo hi body ↦
    lookup ctx ⟨tf, s0.next, s0.names, r0.base, r0.cmap, off, v, lo, hi, body⟩ entries

def assemble {ctx sf tf s0 r0 off src body v lo hi} (rightAssociated : Bool)
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body) :
    Option (Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (if rightAssociated then .forRangeH v lo hi src else .forRange v lo hi src)
      (if rightAssociated then .forRangeH v lo hi body else .forRange v lo hi body)) :=
  if hs : d.after = layout.bodyScope then
    if hr : d.records = layout.bodyAfter then
      let start := fun env ↦ ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
      let pitch := fun env ↦ (ToCirc.recordPitch v hi (ToCirc.mWidth layout.out)).eval env ctx.ae
      match rightAssociated with
      | true => some (CitedCallDraft.forRangeH layout d hs hr start pitch)
      | false => some (CitedCallDraft.forRange layout d hs hr start pitch)
    else Option.none
  else Option.none

#verify_clean assemble
#verify_clean lookup
#verify_clean catalog

end FormalRV.QParamSpecPPM.CitedLoopDraft
