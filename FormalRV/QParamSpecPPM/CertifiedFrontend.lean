import FormalRV.QParamSpecPPM.CertifiedPacketLoops
import FormalRV.QParamSpecPPM.CertifiedPacketGrouping
import FormalRV.QParamSpecPPM.CertifiedCompiler
import FormalRV.QParamSpecPPM.CitedPacketFrontend

/-! Certificate-producing structural compilation. Callee families are checked once and used at
their actual arguments and entries. Loop layouts are inferred from body certificates, rather
than requested as an independent proof tree. Unsupported syntax and failed checks are refused. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedFrontend

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc CertifiedPacket
open ProductionDraft (Context)

/-- A family is quantified over the exact declared bodies, arguments, offset and allocation
state. Returning a certificate of unrelated syntax is excluded by its type. -/
abbrev Bodies (ctx : Context) :=
  (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (g : GadgetDef) → (pg : PPMGadget) → (args : List GExpr) →
      Option (Certificate ctx sf tf ⟨s0.next, []⟩ r0 off
        (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next))

abbrev Local (ctx : Context) :=
  (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
    (src : Circ) → (target : QParamPPMAST) →
      Option (Certificate ctx sf tf s0 r0 off src target)

/-- Attach unconditional allocation evidence to the existing call-free production frontend.
The call-free guards precede scoping, so this adapter cannot inline a callee hierarchy. -/
noncomputable def localCertificate (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (Certificate ctx sf tf s0 r0 off src target) := by
  exact if CitedCallFrontend.sourceCallFree src && callFree target then do
    let d ← CitedPacketFrontend.localDraft ctx sf tf s0 r0 off src target
    match hs : inlineAt ctx.pgs tf s0.next s0.names target with
    | none => none
    | some (out, next, names) =>
      if hn : next = d.after.next then
        if ha : names = d.after.names then
          match hr : allocCircAt ctx.ab ctx.mb ctx.ma off r0.base r0.cmap out with
          | none => none
          | some (circ, record, cmap) =>
            if hb : record = d.records.base then
              if hm : cmap = d.records.cmap then
                some {
                  packet := d
                  out := out
                  circ := circ
                  width := mWidth out
                  scope_eq := by simpa only [hn, ha] using hs
                  allocated := by simpa only [hb, hm] using hr
                  width_eq := rfl }
              else none
            else none
        else none
      else none
  else none

noncomputable def localBodies (ctx : Context) : Bodies ctx :=
  fun sf tf s0 r0 off g pg args ↦ localCertificate ctx sf tf ⟨s0.next, []⟩ r0 off
    (ScopedCallBoundary.sourceBody g args) (ScopedCallBoundary.targetBody pg args s0.next)

noncomputable def cite (ctx : Context) (bodies : Bodies ctx) (sf tf : Nat)
    (s0 : Scope) (r0 : Cursor) (off : GExpr) (name : String) (args : List GExpr) :
    Option (Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.call name args MapExpr.idM) (.call name args MapExpr.idM)) :=
  match hg : ctx.gs.find name with
  | none => none
  | some g =>
    match hp : ctx.pgs.find? (fun p ↦ p.name == name) with
    | none => none
    | some pg =>
      if ha : pg.params.length = args.length then
        (bodies sf tf s0 r0 off g pg args).map fun c ↦
          callWithEntryBodies hg hp ha c rfl rfl rfl rfl
      else none

noncomputable def buildWith (ctx : Context) (leaf : Local ctx) (bodies : Bodies ctx) :
    (sf tf : Nat) → (s0 : Scope) → (r0 : Cursor) → (off : GExpr) →
      (src : Circ) → (target : QParamPPMAST) →
        Option (Certificate ctx sf tf s0 r0 off src target)
  | 0, _, _, _, _, _, _ | _, 0, _, _, _, _, _ => none
  | sf + 1, tf + 1, s0, r0, off, src, target =>
    match leaf (sf + 1) (tf + 1) s0 r0 off src target with
    | some c => some c
    | none => match src, target with
      | .call name args place, target =>
        if hm : place = MapExpr.idM then
          if ht : target = .call name args MapExpr.idM then
            (cite ctx bodies sf tf s0 r0 off name args).map fun c ↦ hm ▸ ht ▸ c
          else none
        else none
      | .seq a (.seq b (.seq c (.seq d e))), .app (.app ta (.app tb (.app tc td))) te =>
        match sf, tf with
        | sf + 3, tf + 3 => do
          let x ← buildWith ctx leaf bodies (sf + 3) (tf + 2) s0 r0 off a ta
          let y ← buildWith ctx leaf bodies (sf + 2) (tf + 1)
            x.packet.after x.packet.records off b tb
          let z ← buildWith ctx leaf bodies (sf + 1) tf y.packet.after y.packet.records off c tc
          let w ← buildWith ctx leaf bodies sf tf z.packet.after z.packet.records off d td
          let v ← buildWith ctx leaf bodies sf (tf + 3) w.packet.after w.packet.records off e te
          return seqFourRightSuffix x y z w v
        | _, _ => none
      | .seq a (.seq b c), .app (.app ta tb) tc =>
        match sf, tf with
        | sf + 1, tf + 1 => do
          let x ← buildWith ctx leaf bodies (sf + 1) tf s0 r0 off a ta
          let y ← buildWith ctx leaf bodies sf tf x.packet.after x.packet.records off b tb
          let z ← buildWith ctx leaf bodies sf (tf + 1) y.packet.after y.packet.records off c tc
          return seqRightLeft x y z
        | _, _ => none
      | .seq a b, .app ta tb => do
        let x ← buildWith ctx leaf bodies sf tf s0 r0 off a ta
        let y ← buildWith ctx leaf bodies sf tf x.packet.after x.packet.records off b tb
        return seq x y
      | .embed shift a, .embed actual b =>
        if he : actual = shift then
          (buildWith ctx leaf bodies sf tf s0 r0 (.add off shift) a
            (b.substEWithAvoid (shift.freeVars []) [])).map fun c ↦ by
              cases he
              exact embed shift c
        else none
      | .ite guard a b, .ite actual ta tb =>
        if he : actual = guard then do
          let x ← buildWith ctx leaf bodies sf tf s0 r0 off a ta
          let y ← buildWith ctx leaf bodies sf tf ⟨x.packet.after.next, s0.names⟩
            ⟨x.packet.records.base, r0.cmap⟩ off b tb
          return (by cases he; exact CertifiedPacket.ite guard x y)
        else none
      | .forRange v lo hi a, .forRange w lower upper b =>
        if hv : w = v then
          if hl : lower = lo then
            if hh : upper = hi then do
              let count ← buildWith ctx leaf bodies sf tf ⟨.lit 0, []⟩ r0 off a b
              let loop ← deriveLoop (s0 := s0) (r0 := r0) false v lo hi count.scopeSummary
                (fun s r ↦ buildWith ctx leaf bodies sf tf s r off a b)
              return (by cases hv; cases hl; cases hh; exact loop)
            else none
          else none
        else none
      | .forRangeH v lo hi a, .forRangeH w lower upper b =>
        if hv : w = v then
          if hl : lower = lo then
            if hh : upper = hi then do
              let count ← buildWith ctx leaf bodies sf tf ⟨.lit 0, []⟩ r0 off a b
              let loop ← deriveLoop (s0 := s0) (r0 := r0) true v lo hi count.scopeSummary
                (fun s r ↦ buildWith ctx leaf bodies sf tf s r off a b)
              return (by cases hv; cases hl; cases hh; exact loop)
            else none
          else none
        else none
      | _, _ => none


noncomputable def build (ctx : Context) (bodies : Bodies ctx) :=
  buildWith ctx (localCertificate ctx) bodies

/-- Run the actual compiler and construct its semantic and layout certificates. A successful
result exposes only generated admission and specification-interface checks to the client. -/
noncomputable def compile (ctx : Context) (rawGs : PPMGadgetEnv)
    (library : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (bodies : Bodies ctx) (sf : Nat) (src : Circ) :
    Option (CertifiedCompiler.Generated ctx rawGs sf src) := do
  let compiled ← CitedCompile.compile ctx.policy src
  let certificate ← build ctx bodies sf ctx.tf ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
    src compiled.resolved
  return ⟨compiled, library, certificate⟩

theorem compile_specification {ctx rawGs library bodies sf src}
    {g : CertifiedCompiler.Generated ctx rawGs sf src}
    (_compiled : compile ctx rawGs library bodies sf src = some g)
    (env : VarEnv) (admitted : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧
      ∃ S actual : FormalRV.Framework.BaseCom ctx.dim,
        PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
        ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env g.compiled.raw = some actual ∧
        ∃ J : FormalRV.Framework.DensityMat ctx.dim → FormalRV.Framework.DensityMat ctx.dim,
          Junk.ApproxLowersUpToJunkOn
            (RegionComposition.pool ctx.M (g.draft.lo env) (g.draft.hi env))
            actual S J (g.draft.bounds env).error :=
  g.correct env admitted

#verify_clean localCertificate
#verify_clean cite
#verify_clean buildWith
#verify_clean build
#verify_clean compile
#verify_clean compile_specification

end FormalRV.QParamSpecPPM.CertifiedFrontend
