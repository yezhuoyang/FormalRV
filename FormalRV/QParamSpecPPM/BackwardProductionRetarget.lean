import FormalRV.QParamSpecPPM.BackwardProductionDraft

/-! Retargeting preserves the stronger certificate only after checking the actual allocated
syntax, or applying the proved association relation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionDraft

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

def targetAssociation {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : Draft ctx sf st src) (out : QParamPPMAST)
    (shape : Nonempty (AllocatedAssociation.Shape d.out out)) : Draft ctx sf st src where
  toDraft := GuardedProductionDraft.targetAssociation d.toDraft out shape
  backward env h := by
    obtain ⟨P, S, J, hp⟩ := d.backward env h
    obtain ⟨shape⟩ := shape
    exact ⟨P, S, J, hp.source, shape.allocated hp.allocated, hp.region⟩

def adapt {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st src) :
    Option (Draft ctx sf st src) :=
  match ha : allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) st.base st.cmap out with
  | none => none
  | some (c, base, cmap) => some {
      out := out, after := ⟨base, cmap⟩, next := next
      lo := d.lo, hi := d.hi, bounds := d.bounds, guards := d.guards
      conditions env := d.conditions env ∧
        allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) st.base st.cmap d.out =
          some (c, d.after.base, d.after.cmap)
      isExact := d.isExact, error_zero := d.error_zero
      produced env h := by
        obtain ⟨P, S, J, hp⟩ := d.backward env h.1
        obtain ⟨c', actual, hold, hd, he⟩ := hp.allocated
        have hc : c = c' := (Prod.mk.inj (Option.some.inj (h.2.symm.trans hold))).1
        subst c'
        exact ⟨P, S, J, hp.source, ⟨c, actual, ha, hd, he⟩, hp.region.toCapsule⟩
      backward env h := by
        obtain ⟨P, S, J, hp⟩ := d.backward env h.1
        obtain ⟨c', actual, hold, hd, he⟩ := hp.allocated
        have hc : c = c' := (Prod.mk.inj (Option.some.inj (h.2.symm.trans hold))).1
        subst c'
        exact ⟨P, S, J, hp.source, ⟨c, actual, ha, hd, he⟩, hp.region⟩ }

theorem adapt_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st src}
    (h : adapt out next d = some result) : result.out = out ∧ result.next = next := by
  unfold adapt at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

def finish {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st src) :
    Option (Draft ctx sf st src) :=
  if d.out = out then some { d with next := next }
  else
    match AllocatedAssociation.relate d.out out with
    | some shape => some { targetAssociation d out ⟨shape⟩ with next := next }
    | none => adapt out next d

theorem finish_out {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    {out : QParamPPMAST} {next : GExpr} {d result : Draft ctx sf st src}
    (h : finish out next d = some result) : result.out = out ∧ result.next = next := by
  unfold finish at h
  split at h
  · rename_i same
    cases h
    exact ⟨same, rfl⟩
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · exact adapt_out h

#verify_clean targetAssociation
#verify_clean adapt
#verify_clean adapt_out
#verify_clean finish
#verify_clean finish_out

def normalize {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : Draft ctx sf st src) : Draft ctx sf st src where
  toDraft := { d.toDraft with
    out := DJTransport.normApp d.out
    conditions env := d.conditions env ∧ AllocatedNormalization.runFragment d.out = true
    produced env h := by
      obtain ⟨P, S, J, hp⟩ := d.backward env h.1
      exact ⟨P, S, J, hp.source, AllocatedNormalization.normApp h.2 hp.allocated,
        hp.region.toCapsule⟩ }
  backward env h := by
    obtain ⟨P, S, J, hp⟩ := d.backward env h.1
    exact ⟨P, S, J, hp.source, AllocatedNormalization.normApp h.2 hp.allocated, hp.region⟩

def finishDraft {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (out : QParamPPMAST) (next : GExpr) (d : Draft ctx sf st src) :
    Option (Draft ctx sf st src) :=
  if d.out = out || (AllocatedAssociation.relate d.out out).isSome then finish out next d
  else finish out next (if AllocatedNormalization.runFragment d.out then normalize d else d)

#verify_clean normalize
#verify_clean finishDraft

end FormalRV.QParamSpecPPM.BackwardProductionDraft
