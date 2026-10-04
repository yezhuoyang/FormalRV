import FormalRV.QParamSpecPPM.CitedPacketFrontend

/-! Exact-instance callee certificates for the production provider interface.
Keys contain substituted syntax, both fuel bounds, the site and record entry, incoming record
map and data offset. Lookup never treats a formal-argument proof as a specialization theorem.
Call declaration lookup, arity and capture checks remain in the frontend's checked call rule. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedBodyCatalog

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation
open ProductionDraft (Context)
open CitedPacketDraft (Draft)

structure Key where
  sourceFuel : Nat
  targetFuel : Nat
  site : GExpr
  record : GExpr
  recordNames : ToCirc.CMap
  offset : GExpr
  source : Circ
  target : QParamPPMAST
  deriving DecidableEq

abbrev Certificate (ctx : Context) (k : Key) :=
  Draft ctx k.sourceFuel k.targetFuel ⟨k.site, []⟩ ⟨k.record, k.recordNames⟩
    k.offset k.source k.target

structure Entry (ctx : Context) where
  key : Key
  certificate : Certificate ctx key

/-- Keep summaries direct; only the semantic proof is transported through index equality. -/
def rekey {ctx : Context} {a b : Key} (h : a = b) (d : Certificate ctx a) :
    Certificate ctx b where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env hc := by
    cases h
    exact d.produced env hc

theorem rekey_self {ctx : Context} {k : Key} (d : Certificate ctx k) :
    rekey rfl d = d := by
  cases d
  rfl

def lookup (ctx : Context) (wanted : Key) : List (Entry ctx) →
    Option (Certificate ctx wanted)
  | [] => none
  | entry :: rest =>
    if h : entry.key = wanted then some (rekey h entry.certificate)
    else lookup ctx wanted rest

theorem lookup_singleton {ctx : Context} (entry : Entry ctx) :
    lookup ctx entry.key [entry] = some entry.certificate := by
  rw [lookup, dif_pos rfl, rekey_self]

theorem lookup_miss {ctx : Context} (wanted : Key) (entries : List (Entry ctx))
    (missing : ∀ entry ∈ entries, entry.key ≠ wanted) :
    lookup ctx wanted entries = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rw [lookup, dif_neg (missing entry (by simp))]
    exact ih (fun e he ↦ missing e (by simp [he]))

def request (sf tf : Nat) (s0 : Scope) (r0 : Cursor) (off : GExpr)
    (g : GadgetDef) (pg : PPMGadget) (args : List GExpr) : Key :=
  ⟨sf, tf, s0.next, r0.base, r0.cmap, off, ScopedCallBoundary.sourceBody g args,
    ScopedCallBoundary.targetBody pg args s0.next⟩

def catalog (ctx : Context) (entries : List (Entry ctx)) : CitedPacketFrontend.Bodies ctx :=
  fun sf tf s0 r0 off g pg args ↦ lookup ctx (request sf tf s0 r0 off g pg args) entries

/-- Existing providers participate without changing their hypotheses or quantitative bounds. -/
noncomputable def ofNative (ctx : Context) (provider : CitedCallFrontend.Bodies ctx) :
    CitedPacketFrontend.Bodies ctx := fun sf tf s0 r0 off g pg args ↦
  (provider sf tf s0 r0 off g pg args).map CitedPacketDraft.ofDraft

/-- A missed certificate may try another checked provider, never an unverified specification. -/
noncomputable def orElse (ctx : Context) (first second : CitedPacketFrontend.Bodies ctx) :
    CitedPacketFrontend.Bodies ctx := fun sf tf s0 r0 off g pg args ↦
  match first sf tf s0 r0 off g pg args with
  | some d => some d
  | none => second sf tf s0 r0 off g pg args

theorem empty_call_refused (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (name : String) (args : List GExpr) :
    CitedPacketFrontend.build ctx (catalog ctx []) (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM) = none := by
  rw [CitedPacketFrontend.build_call]
  unfold CitedPacketFrontend.cite
  split
  · rfl
  · split <;> rfl

#verify_clean rekey
#verify_clean rekey_self
#verify_clean lookup
#verify_clean lookup_singleton
#verify_clean lookup_miss
#verify_clean request
#verify_clean catalog
#verify_clean ofNative
#verify_clean orElse
#verify_clean empty_call_refused

end FormalRV.QParamSpecPPM.CitedBodyCatalog
