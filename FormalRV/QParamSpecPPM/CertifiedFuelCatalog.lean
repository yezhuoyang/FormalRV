import FormalRV.QParamSpecPPM.CertifiedFuel
import FormalRV.QParamSpecPPM.CertifiedCatalog

/-! A completed callee certificate can serve larger expansion limits. All other request data,
including bodies, offsets, and allocation cursors, must still match exactly. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedFuelCatalog

open ProductionDraft (Context)
open CitedBodyCatalog (Key request)

structure ReadyEntry (ctx : Context) where
  entry : CertifiedCatalog.Entry ctx
  ground : FormalRV.QParam.groundAfter ctx.gs entry.key.sourceFuel entry.key.source = true

def prepare {ctx : Context} (e : CertifiedCatalog.Entry ctx) : Option (ReadyEntry ctx) :=
  if h : FormalRV.QParam.groundAfter ctx.gs e.key.sourceFuel e.key.source = true then
    some ⟨e, h⟩
  else none

def reuse {ctx : Context} (wanted : Key) (e : ReadyEntry ctx) :
    Option (CertifiedCatalog.Certificate ctx wanted) :=
  if h : { e.entry.key with
      sourceFuel := wanted.sourceFuel, targetFuel := wanted.targetFuel } = wanted then
    if hs : e.entry.key.sourceFuel ≤ wanted.sourceFuel then
      if ht : e.entry.key.targetFuel ≤ wanted.targetFuel then
        some (CertifiedCatalog.rekey h
          (CertifiedFuel.increase e.entry.certificate e.ground hs ht))
      else none
    else none
  else none

def lookup {ctx : Context} (wanted : Key) : List (ReadyEntry ctx) →
    Option (CertifiedCatalog.Certificate ctx wanted)
  | [] => none
  | e :: rest => (reuse wanted e).orElse (fun _ ↦ lookup wanted rest)

def catalog {ctx : Context} (entries : List (ReadyEntry ctx)) :
    CertifiedFrontend.Bodies ctx :=
  fun sf tf s0 r0 off g pg args ↦ lookup (request sf tf s0 r0 off g pg args) entries

theorem reuse_increased {ctx : Context} (e : ReadyEntry ctx) (sf tf : Nat)
    (hs : e.entry.key.sourceFuel ≤ sf) (ht : e.entry.key.targetFuel ≤ tf) :
    reuse { e.entry.key with sourceFuel := sf, targetFuel := tf } e =
      some (CertifiedFuel.increase (sf' := sf) (tf' := tf)
        e.entry.certificate e.ground hs ht) := by
  unfold reuse
  rw [dif_pos rfl, dif_pos hs, dif_pos ht, CertifiedCatalog.rekey_self]

theorem insufficient_source {ctx : Context} (e : ReadyEntry ctx) (wanted : Key)
    (h : ¬ e.entry.key.sourceFuel ≤ wanted.sourceFuel) : reuse wanted e = none := by
  unfold reuse
  split
  · rfl
  · rfl

theorem lookup_increased {ctx : Context} (e : ReadyEntry ctx) (sf tf : Nat)
    (hs : e.entry.key.sourceFuel ≤ sf) (ht : e.entry.key.targetFuel ≤ tf) :
    lookup { e.entry.key with sourceFuel := sf, targetFuel := tf } [e] =
      some (CertifiedFuel.increase (sf' := sf) (tf' := tf)
        e.entry.certificate e.ground hs ht) := by
  rw [lookup, reuse_increased e sf tf hs ht]
  rfl

theorem insufficient_target {ctx : Context} (e : ReadyEntry ctx) (wanted : Key)
    (h : ¬ e.entry.key.targetFuel ≤ wanted.targetFuel) : reuse wanted e = none := by
  unfold reuse
  split
  · split
    · rfl
    · rfl
  · rfl

#verify_clean prepare
#verify_clean reuse
#verify_clean lookup
#verify_clean catalog
#verify_clean reuse_increased
#verify_clean lookup_increased
#verify_clean insufficient_source
#verify_clean insufficient_target

end FormalRV.QParamSpecPPM.CertifiedFuelCatalog
