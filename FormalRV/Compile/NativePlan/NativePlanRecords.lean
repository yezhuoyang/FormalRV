import FormalRV.Compile.NativePlan.NativePlanOperands

/-!
# Record producers and adaptive selectors of native plans

This module checks native source-record producers and adaptive selectors: `resolve` looks up a selector
(`lookup_sound`), `publishCheck` and `readCheck` check record publication and reads, `callCheck` and
`loopCheck` check record exports across calls and loops, and `writesCheck`, `check` and `checkFile` are the
gate. Uncertain, opaque or loop-bound exports cannot supply a selector here. Loop-export inversion and global
dynamic history coherence are separate: this gate refuses those reads rather than guessing.
-/

namespace FormalRV.Compile.NativePlanRecords
open NativeLoweringPlan NativePlanReservations TranslationValidation
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamPPM (CSite)

def sameBand (a b : Band) : Bool := equalIndex a.lo b.lo && equalIndex a.hi b.hi

def sameSelector : CSel → CSel → Bool
  | .bits ar a ad, .bits br b bd => ar == br && ad == bd && sameBand a b
  | _, _ => false

def resolve (reg : FormalRV.QParamPPM.CReg) (index : IdxExpr) : List RecordExport → Option CSel
  | [] => none
  | e :: rest =>
    if e.register != reg then resolve reg index rest
    else if e.isOpaque || e.binder.isSome then none
    else match NativePlanOperands.compare e.source index with
      | .same _ => if e.maybeWritten || e.unsupportedEscape.isSome then none
          else some (.bits .cRec e.band e.depth)
      | .apart _ => resolve reg index rest
      | .unknown => none

def groundLookup (env : Environment) (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    List RecordExport → Option (Nat × Nat × Nat)
  | [] => none
  | e :: rest =>
    if e.register != reg then groundLookup env reg index rest
    else if e.isOpaque || e.binder.isSome then none
    else if env.eval e.source = index then
      if e.maybeWritten || e.unsupportedEscape.isSome then none
      else some (env.eval e.band.lo, env.eval e.band.hi, e.depth)
    else groundLookup env reg index rest

theorem lookup_sound (accepted : resolve reg index exports = some (.bits .cRec band depth))
    (env : Environment) :
    groundLookup env reg (env.eval index) exports =
      some (env.eval band.lo, env.eval band.hi, depth) := by
  induction exports with
  | nil => simp [resolve] at accepted
  | cons e rest ih =>
    unfold resolve at accepted
    unfold groundLookup
    split at accepted <;> rename_i register
    · rw [ite_eq_left register]
      exact ih accepted
    · rw [ite_eq_right register]
      split at accepted <;> rename_i opaqueCase
      · simp at accepted
      · rw [ite_eq_right opaqueCase]
        cases hc : NativePlanOperands.compare e.source index with
        | same law =>
          simp only [hc] at accepted
          split at accepted <;> rename_i uncertain
          · simp at accepted
          · have eq : e.band = band ∧ e.depth = depth := by simpa using! accepted
            rcases eq with ⟨eq, rfl⟩
            simp [show env.eval e.source = env.eval index from law _ _, uncertain, eq]
        | apart law =>
          have different : env.eval e.source ≠ env.eval index := law _ _
          simpa [different] using! ih (by simpa [hc] using! accepted)
        | unknown => simp [hc] at accepted

theorem selector_values (accepted : sameSelector (.bits ar a ad) (.bits br b bd) = true)
    (env : Environment) :
    ar = br ∧ ad = bd ∧ env.eval a.lo = env.eval b.lo ∧ env.eval a.hi = env.eval b.hi := by
  simp only [sameSelector, sameBand, Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨accepted.1.1, accepted.1.2, equalIndex_eval accepted.2.1 _ _,
    equalIndex_eval accepted.2.2 _ _⟩

def sameBinder : Option (String × IdxExpr × IdxExpr) →
    Option (String × IdxExpr × IdxExpr) → Bool
  | none, none => true
  | some (a, lo, hi), some (b, low, high) =>
      a == b && equalIndex lo low && equalIndex hi high
  | _, _ => false

def sameExport (a b : RecordExport) : Bool :=
  equalIndex a.source b.source && a.register == b.register &&
    a.maybeWritten == b.maybeWritten && a.isOpaque == b.isOpaque &&
    a.unsupportedEscape.isSome == b.unsupportedEscape.isSome &&
    sameBinder a.binder b.binder && sameBand a.band b.band && a.depth == b.depth

def sameExports (a b : List RecordExport) : Bool :=
  a.length == b.length && (a.zip b).all (fun (a, b) ↦ sameExport a b)

def published (s : State) (site : CSite) (body : Prog) (conditional : Bool) :
    Option RecordExport := do
  let index ← SourceIndex.lower site.idx
  let protocol ← read body
  let band : Band := ⟨.sub protocol.merged.mout.hi (.lit 2), protocol.merged.mout.hi⟩
  return ⟨index, site.reg, conditional, false, none, none, band, s.depth⟩

def publishCheck (s : Step) (site : CSite) (body : Prog) (conditional : Bool) : Bool :=
  (published s.before site body conditional).any (fun e ↦
    sameExports s.after.recordExports (e :: s.before.recordExports))

def readCheck (s : Step) : Bool :=
  match s.source with
  | .cond site _ =>
    let actual := match s.target with
      | .guard [sel] _ | .stmt (.condFrame [sel] _) => some sel
      | _ => none
    (SourceIndex.lower site.idx).any (fun index ↦
      (resolve site.reg index s.before.recordExports).any (fun expected ↦
        actual.any (fun sel ↦ sameSelector sel expected)))
  | _ => true

def fresh (entry stop : State) : List RecordExport :=
  stop.recordExports.take (stop.recordExports.length - entry.recordExports.length)

def optional (e : RecordExport) : RecordExport := { e with maybeWritten := true }
def blocked (e : RecordExport) : RecordExport := { e with unsupportedEscape := some "" }

def substBand (bindings : List (String × IdxExpr)) (band : Band) : Band :=
  ⟨CallSubstitution.index bindings band.lo, CallSubstitution.index bindings band.hi⟩

def rebase (base : IdxExpr) (band : Band) : Band := ⟨.add base band.lo, .add base band.hi⟩

def mentions (name : String) (e : IdxExpr) : Bool :=
  !IndexScope.absent name e

def importExport (s : State) (bindings : List (String × IdxExpr))
    (e : RecordExport) : Option RecordExport := do
  if let some (v, _, _) := e.binder then
    if bindings.any (fun (key, value) ↦ key == v || mentions v value) ||
        mentions v s.resources.records then none else pure ()
  return { e with
    source := CallSubstitution.index bindings e.source
    band := rebase s.resources.records (substBand bindings e.band)
    depth := s.depth
    binder := e.binder.map (fun (v, lo, hi) ↦
      (v, CallSubstitution.index bindings lo, CallSubstitution.index bindings hi)) }

def callCheck (roots : List (Option String × Plan)) (s : Step) : Bool :=
  match s.target, s.callee with
  | .call _ args, some c =>
    match roots.find? (fun p ↦ p.1 == some c.name) with
    | none => false
    | some (_, root) =>
      let summary := match c.selfRank with
        | none => sameExports c.records root.step.after.recordExports
        | some _ => c.records.all (fun e ↦ e.isOpaque && e.maybeWritten) &&
            root.step.after.recordExports.all (fun e ↦
              c.records.any (fun a ↦ a.register == e.register))
      let n := c.formals.length - 7
      summary && (c.records.mapM (importExport s.before
        ((c.formals.take n).zip (args.take n)))).any (fun added ↦
          sameExports s.after.recordExports (added ++ s.before.recordExports))
  | _, _ => false

/-- This gate checks literal nonempty final-iteration summaries, and opaque loop-bound
summaries. It does not permit a loop-bound summary to be read through `resolve`. -/
def loopCheck (s : Step) (child : Plan) (v : String) (lo hi : IdxExpr)
    (descending : Bool) : Bool :=
  match s.loopPitch with
  | none => false
  | some pitch =>
    let added := fresh child.step.before child.step.after
    let trips := ArtifactSurface.foldIndex (.sub hi lo)
    let short := match trips with | .lit n => decide (n ≤ 1) | _ => false
    let affected e := added.any (fun a ↦ a.register == e.register)
    let entry := sameExports child.step.before.recordExports
      (s.before.recordExports.map (fun e ↦ if affected e then blocked e else e)) ||
      ((short || added.isEmpty) &&
        sameExports child.step.before.recordExports s.before.recordExports)
    let counter := if descending then .sub (.sub hi (.lit 1)) (.var v) else .sub (.var v) lo
    let base := .add s.before.resources.records (.mul counter pitch.records)
    let ordinary := added.map (fun e ↦ { e with
      band := rebase base e.band
      depth := s.before.depth
      binder := e.binder.orElse (fun _ ↦ some (v, lo, hi)) })
    -- Reasons on loop-bound barriers do not enable reads and need no string equivalence.
    let sameOpaque a b := sameExport { a with unsupportedEscape := none }
      { b with unsupportedEscape := none }
    let ordinaryCheck := s.after.recordExports.length ==
      ordinary.length + s.before.recordExports.length &&
      ((s.after.recordExports.take ordinary.length).zip ordinary).all
        (fun (a, b) ↦ sameOpaque a b) &&
      sameExports (s.after.recordExports.drop ordinary.length) s.before.recordExports
    let fixed := added.all (fun e ↦ !e.maybeWritten && !e.isOpaque &&
      e.unsupportedEscape.isNone && !mentions v e.source && e.binder.isNone)
    let nonempty := match trips with | .lit n => decide (0 < n) | _ => false
    let last := if descending then .lit 0 else .sub hi (.lit 1)
    let final := added.map (fun e ↦ { e with
      band := substBand [(v, last)] (rebase base e.band), depth := s.before.depth })
    entry && if trips == .lit 0 then sameExports s.after.recordExports s.before.recordExports
      else ordinaryCheck || (nonempty && fixed &&
        sameExports s.after.recordExports (final ++ s.before.recordExports))

def writesCheck (roots : List (Option String × Plan)) (p : Plan) : Bool :=
  let s := p.step
  match s.source, p.children with
  | .meas _ dst, [] => publishCheck s ⟨dst, .c⟩ s.target false
  | .measP _ dst, [] => publishCheck s dst s.target false
  | .cond _ (.measP _ dst), [] => match s.target with
    | .guard [_] body => publishCheck s dst body true
    | _ => false
  | .call _ _ _, [] => callCheck roots s
  | .app _ _, _ => true -- Full state seams already checked by coverage.
  | .embed _ _, [child] | .ite _ _ _, [child] =>
    sameExports s.before.recordExports child.step.before.recordExports &&
      sameExports s.after.recordExports child.step.after.recordExports
  | .cond _ _, [child] =>
    sameExports s.before.recordExports child.step.before.recordExports &&
      sameExports s.after.recordExports
        ((fresh s.before child.step.after).map optional ++ s.before.recordExports)
  | .ite _ _ _, [a, b] =>
    sameExports s.before.recordExports a.step.before.recordExports &&
      sameExports s.before.recordExports b.step.before.recordExports &&
      sameExports s.after.recordExports ((fresh s.before a.step.after).map blocked ++
        (fresh s.before b.step.after).map blocked ++ s.before.recordExports)
  | .forRange v lo hi _, [child] | .forRangeH v lo hi _, [child] =>
    match SourceIndex.lower lo, SourceIndex.lower hi with
    | some lo, some hi => loopCheck s child v lo hi false
    | _, _ => false
  | .forRangeDown v hi _, [child] =>
    (SourceIndex.lower hi).any (fun hi ↦ loopCheck s child v (.lit 0) hi true)
  | _, _ => sameExports s.before.recordExports s.after.recordExports

noncomputable def check (roots : List (Option String × Plan)) (p : Plan) : Bool :=
  (NativePlanCoverage.nodes p).all (fun node ↦ readCheck node.step && writesCheck roots node)

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanOperands.checkFile source target roots && roots.all (fun entry ↦
    entry.2.step.before.recordExports.isEmpty && check roots entry.2)

theorem every_node (accepted : check roots root = true)
    (member : p ∈ NativePlanCoverage.nodes root) :
    readCheck p.step = true ∧ writesCheck roots p = true := by
  simpa only [Bool.and_eq_true] using! List.all_eq_true.mp accepted p member

#verify_clean lookup_sound
#verify_clean selector_values
#verify_clean every_node
end FormalRV.Compile.NativePlanRecords
