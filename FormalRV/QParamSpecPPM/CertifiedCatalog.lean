import FormalRV.QParamSpecPPM.CertifiedFrontend
import FormalRV.QParamSpecPPM.CitedBodyCatalog

/-! Reuse the existing exact-instance keys with joint semantic and layout certificates. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedCatalog

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation
open ProductionDraft (Context)
open CitedBodyCatalog (Key request)

abbrev Certificate (ctx : Context) (k : Key) :=
  CertifiedPacket.Certificate ctx k.sourceFuel k.targetFuel ⟨k.site, []⟩
    ⟨k.record, k.recordNames⟩ k.offset k.source k.target

structure Entry (ctx : Context) where
  key : Key
  certificate : Certificate ctx key

def rekey {ctx : Context} {a b : Key} (h : a = b) (c : Certificate ctx a) :
    Certificate ctx b where
  packet := CitedBodyCatalog.rekey h c.packet
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := by cases h; exact c.scope_eq
  allocated := by cases h; exact c.allocated
  width_eq := c.width_eq

def lookup (ctx : Context) (wanted : Key) : List (Entry ctx) →
    Option (Certificate ctx wanted)
  | [] => none
  | entry :: rest =>
    if h : entry.key = wanted then some (rekey h entry.certificate)
    else lookup ctx wanted rest

theorem rekey_self {ctx : Context} {k : Key} (c : Certificate ctx k) : rekey rfl c = c := by
  cases c
  simp only [rekey, CitedBodyCatalog.rekey_self]

theorem lookup_singleton {ctx : Context} (e : Entry ctx) :
    lookup ctx e.key [e] = some e.certificate := by
  rw [lookup, dif_pos rfl, rekey_self]

def catalog (ctx : Context) (entries : List (Entry ctx)) : CertifiedFrontend.Bodies ctx :=
  fun sf tf s0 r0 off g pg args ↦ lookup ctx (request sf tf s0 r0 off g pg args) entries

def entry {ctx sf tf off src target childScope childRecords}
    {s0 : Scope} {r0 : Cursor}
    (c : CertifiedPacket.Certificate ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0) : Entry ctx :=
  ⟨⟨sf, tf, s0.next, r0.base, r0.cmap, off, src, target⟩,
    CertifiedPacket.atEntry c scope records⟩

theorem cite_of_body {ctx : Context} {bodies : CertifiedFrontend.Bodies ctx}
    {sf tf s0 r0 off name g pg args}
    (hg : ctx.gs.find name = some g)
    (hp : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (ha : pg.params.length = args.length)
    (c : CertifiedPacket.Certificate ctx sf tf ⟨s0.next, []⟩ r0 off
      (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next))
    (hc : bodies sf tf s0 r0 off g pg args = some c) :
    CertifiedFrontend.cite ctx bodies sf tf s0 r0 off name args =
      some (CertifiedPacket.callWithEntryBodies hg hp ha c rfl rfl rfl rfl) := by
  unfold CertifiedFrontend.cite
  split
  · rename_i h
    simp only [h, reduceCtorEq] at hg
  · rename_i g' h
    have he : g' = g := Option.some.inj (h.symm.trans hg)
    subst g'
    split
    · rename_i h
      simp only [h, reduceCtorEq] at hp
    · rename_i pg' h
      have he : pg' = pg := Option.some.inj (h.symm.trans hp)
      subst pg'
      rw [dif_pos ha, hc]
      rfl

theorem build {ctx sf tf s0 r0 off name g pg args src target childScope childRecords}
    (hg : ctx.gs.find name = some g)
    (hp : ctx.pgs.find? (fun p ↦ p.name == name) = some pg)
    (ha : pg.params.length = args.length)
    (c : CertifiedPacket.Certificate ctx sf tf childScope childRecords off src target)
    (scope : childScope = ⟨s0.next, []⟩) (records : childRecords = r0)
    (sourceBody : src = ScopedCallBoundary.sourceBody g args)
    (targetBody : target = ScopedCallBoundary.targetBody pg args s0.next) :
    CertifiedFrontend.build ctx (catalog ctx [entry (s0 := s0) c scope records])
      (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) =
        some (CertifiedPacket.callWithEntryBodies hg hp ha c scope records sourceBody
          targetBody) := by
  subst childScope
  subst childRecords
  subst src
  subst target
  have hc : catalog ctx [entry (s0 := s0) c rfl rfl]
      sf tf s0 r0 off g pg args = some c := by
    change lookup ctx (request sf tf s0 r0 off g pg args) [entry (s0 := s0) c rfl rfl] = some c
    exact (lookup_singleton (entry (s0 := s0) c rfl rfl)).trans (by rfl)
  simp only [CertifiedFrontend.build, CertifiedFrontend.buildWith,
    CertifiedFrontend.localCertificate, CitedCallFrontend.sourceCallFree, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, dif_pos]
  rw [cite_of_body hg hp ha c hc]
  rfl

#verify_clean rekey
#verify_clean rekey_self
#verify_clean lookup_singleton
#verify_clean catalog
#verify_clean entry
#verify_clean cite_of_body
#verify_clean build

end FormalRV.QParamSpecPPM.CertifiedCatalog
