import FormalRV.Compile.NativePlan.NativePlanHeaders

/-!
# Source-linked operands and prepared-port transitions of native plans

This module checks source-linked operands and native prepared-port transitions. Port `lookup` refuses
uncertain or potentially aliasing newer writers (`lookup_sound`), and numeric operand agreement holds for
every environment (`sameFactor`, `factor_values`, `data_address`). The port transitions `prepared`, `barrier`,
`loopBarrier`, `loopPorts` and `callPorts` are checked by `portsCheck`, and operands by `placementCheck` and
`operandsCheck`; `check` and `checkFile` combine them. This checks the finite exported contexts; global
dynamic allocation and history coherence and classical selector provenance are separate from these local
equations.
-/

namespace FormalRV.Compile.NativePlanOperands
open NativeLoweringPlan NativePlanReservations TranslationValidation
open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM (PFactorS MagicSpecies)
open FormalRV.QEC.Parametric (IdxExpr)

def normal (e : IdxExpr) : IdxExpr := IndexNormalization.normalize (ArtifactSurface.foldIndex e)

theorem normal_eval (e : IdxExpr) (vars : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (normal e).eval vars arrays = e.eval vars arrays := by
  simp [normal, IndexNormalization.normalize_correct, ArtifactSurface.foldIndex_correct]

def compare (a b : IdxExpr) : SymbolicRecordLookup.Comparison a b :=
  match SymbolicRecordLookup.compare (normal a) (normal b) with
  | .same law => .same (fun vars arrays ↦ by simpa only [normal_eval] using! law vars arrays)
  | .apart law => .apart (fun vars arrays ↦ by simpa only [normal_eval] using! law vars arrays)
  | .unknown => .unknown

def lookup (index : IdxExpr) : List PortExport → Option (IdxExpr × Nat)
  | [] => none
  | .prepared source patch depth :: rest => match compare source index with
    | .same _ => some (patch, depth)
    | .apart _ => lookup index rest
    | .unknown => none
  | .uncertain (some source) _ :: rest => match compare source index with
    | .apart _ => lookup index rest
    | _ => none
  | .uncertain none _ :: _ => none

def groundLookup (env : Environment) (index : Nat) : List PortExport → Option (Nat × Nat)
  | [] => none
  | .prepared source patch depth :: rest =>
    if env.eval source = index then some (env.eval patch, depth) else groundLookup env index rest
  | .uncertain (some source) _ :: rest =>
    if env.eval source = index then none else groundLookup env index rest
  | .uncertain none _ :: _ => none

theorem lookup_sound (accepted : lookup index ports = some (patch, depth)) (env : Environment) :
    groundLookup env (env.eval index) ports = some (env.eval patch, depth) := by
  induction ports with
  | nil => simp [lookup] at accepted
  | cons port rest ih =>
    cases port with
    | prepared source allocated level =>
      cases hc : compare source index with
      | same law =>
        have eq : allocated = patch ∧ level = depth := by simpa [lookup, hc] using! accepted
        rcases eq with ⟨rfl, rfl⟩
        simp [groundLookup, show env.eval source = env.eval index from law _ _]
      | apart law =>
        have different : env.eval source ≠ env.eval index := law _ _
        simpa [groundLookup, different] using! ih (by simpa [lookup, hc] using! accepted)
      | unknown => simp [lookup, hc] at accepted
    | uncertain source why =>
      cases source with
      | none => simp [lookup] at accepted
      | some source =>
        cases hc : compare source index with
        | apart law =>
          have different : env.eval source ≠ env.eval index := law _ _
          simpa [groundLookup, different] using! ih (by simpa [lookup, hc] using! accepted)
        | same _ | unknown => simp [lookup, hc] at accepted

def sameFactor (a b : LFactor) : Bool :=
  a.lfam == b.lfam && a.lkind == b.lkind && a.boundDepth == b.boundDepth &&
    equalIndex a.patch b.patch && equalIndex a.logical b.logical

theorem factor_values (accepted : sameFactor a b = true) (env : Environment) :
    a.lfam = b.lfam ∧ a.lkind = b.lkind ∧ a.boundDepth = b.boundDepth ∧
      env.eval a.patch = env.eval b.patch ∧ env.eval a.logical = env.eval b.logical := by
  simp only [sameFactor, Bool.and_eq_true, beq_iff_eq] at accepted
  exact ⟨accepted.1.1.1.1, accepted.1.1.1.2, accepted.1.1.2,
    equalIndex_eval accepted.1.2 _ _, equalIndex_eval accepted.2 _ _⟩

/-- The checked quotient/remainder address denotes exactly the source data wire. -/
theorem data_address (positive : 0 < k)
    (accepted : sameFactor actual
      ⟨family, .div wire (.lit k), .mod wire (.lit k), axis, 0⟩ = true)
    (env : Environment) :
    env.eval actual.patch * k + env.eval actual.logical = env.eval wire ∧
      env.eval actual.logical < k ∧ actual.boundDepth = 0 := by
  obtain ⟨_, _, depth, patch, logical⟩ := factor_values accepted env
  change env.eval actual.patch = env.eval wire / k at patch
  change env.eval actual.logical = env.eval wire % k at logical
  rw [patch, logical]
  exact ⟨by simpa only [Nat.mul_comm] using! Nat.div_add_mod (env.eval wire) k,
    Nat.mod_lt _ positive, depth⟩

def factor (code : CodeBlock) (df lf : String) (s : State) (f : PFactorS) : Option LFactor := do
  let index ← SourceIndex.lower f.qubit
  match f.reg with
  | .q => return ⟨df, .div (.add s.wireOffset index) (.lit code.k),
      .mod (.add s.wireOffset index) (.lit code.k), f.kind, 0⟩
  | .anc =>
    let (patch, depth) ← lookup index s.ports
    return ⟨lf, patch, .lit 0, f.kind, depth⟩

def factors (code : CodeBlock) (df lf : String) (s : State)
    (source : List PFactorS) (target : LTarget) : Bool :=
  source.length == target.length && (source.zip target).all (fun (f, actual) ↦
    (factor code df lf s f).any (sameFactor actual))

def samePort : PortExport → PortExport → Bool
  | .prepared a p d, .prepared b q e =>
    equalIndex a b && equalIndex p q && d == e
  | .uncertain a _, .uncertain b _ => match a, b with
    | none, none => true
    | some a, some b => equalIndex a b
    | _, _ => false
  | _, _ => false

def samePorts (a b : List PortExport) : Bool :=
  a.length == b.length && (a.zip b).all (fun (a, b) ↦ samePort a b)

def prepared (s : State) (source : IdxExpr) (width : Nat) : List PortExport :=
  (List.range width).reverse.map (fun i ↦ .prepared (.add source (.lit i))
    (.add s.resources.logical (.lit i)) s.depth) ++ s.ports

def barrier : PortExport → PortExport
  | .prepared source _ _ => .uncertain (some source) ""
  | p => p

def loopBarrier : PortExport → PortExport
  | .prepared source _ _ | .uncertain (some source) _ =>
    let known := match ArtifactSurface.foldIndex source with | .lit n => some (.lit n) | _ => none
    .uncertain known ""
  | .uncertain none _ => .uncertain none ""

def fresh (entry exit : State) : List PortExport :=
  exit.ports.take (exit.ports.length - entry.ports.length)

def loopPorts (s : Step) (child : Plan) (trips : IdxExpr) : Bool :=
  let entry := child.step.before
  let stop := child.step.after
  let short := match ArtifactSurface.foldIndex trips with | .lit n => decide (n ≤ 1) | _ => false
  let incoming := samePorts entry.ports (s.before.ports.map barrier) ||
    ((short || stop.ports.length == entry.ports.length) &&
      samePorts entry.ports s.before.ports)
  let outgoing := if ArtifactSurface.foldIndex trips == .lit 0 then s.before.ports
    else (fresh entry stop).map loopBarrier ++ s.before.ports
  incoming && samePorts s.after.ports outgoing

def imported (s : State) (bindings : List (String × IdxExpr)) : PortExport → PortExport
  | .prepared source patch _ => .prepared (CallSubstitution.index bindings source)
    (.add s.resources.logical (CallSubstitution.index bindings patch)) s.depth
  | .uncertain source why => .uncertain (source.map (CallSubstitution.index bindings)) why

def callPorts (roots : List (Option String × Plan)) (s : Step) : Bool :=
  match s.target, s.callee with
  | .call _ args, some c =>
    match roots.find? (fun entry ↦ entry.1 == some c.name) with
    | some (_, root) =>
      let n := c.formals.length - 7
      let bindings := (c.formals.take n).zip (args.take n)
      let summary := match c.selfRank with
        | none => samePorts c.ports root.step.after.ports
        | some _ => match c.ports with
          | [.uncertain none _] => true
          | [] => root.step.after.ports.isEmpty
          | _ => false
      summary && samePorts s.after.ports
        (c.ports.map (imported s.before bindings) ++ s.before.ports)
    | none => false
  | _, _ => false

def portsCheck (roots : List (Option String × Plan)) (p : Plan) : Bool :=
  let s := p.step
  match s.source, p.children with
  | .prepMagic species source, [] =>
    (SourceIndex.lower source).any (fun index ↦ samePorts s.after.ports
      (prepared s.before index (PreparationExecution.arity species)))
  | .call _ _ _, [] => callPorts roots s
  | .app _ _, _ => true -- The preceding coverage gate checks complete state equality.
  | .embed _ _, [child] | .ite _ _ _, [child] =>
    samePorts s.before.ports child.step.before.ports &&
      samePorts s.after.ports child.step.after.ports
  | .cond _ _, [child] =>
    samePorts s.before.ports child.step.before.ports &&
      samePorts s.after.ports ((fresh s.before child.step.after).map barrier ++ s.before.ports)
  | .ite _ _ _, [a, b] =>
    samePorts s.before.ports a.step.before.ports && samePorts s.before.ports b.step.before.ports &&
      samePorts s.after.ports ((fresh s.before b.step.after).map loopBarrier ++
        (fresh s.before a.step.after).map loopBarrier ++ s.before.ports)
  | .forRange _ lo hi _, [child] | .forRangeH _ lo hi _, [child] =>
    match SourceIndex.lower lo, SourceIndex.lower hi with
    | some lo, some hi => loopPorts s child (.sub hi lo)
    | _, _ => false
  | .forRangeDown _ hi _, [child] =>
    (SourceIndex.lower hi).any (loopPorts s child)
  | _, _ => samePorts s.before.ports s.after.ports

def placementCheck (p : Plan) : Bool :=
  let s := p.step
  let depths := s.before.depth == s.after.depth && match s.source, p.children with
    | .forRange _ _ _ _, [_] | .forRangeH _ _ _ _, [_]
    | .forRangeDown _ _ _, [_] => true -- Increment checked by the reservation gate.
    | .app _ _, _ => true -- Complete state seams checked by coverage.
    | _, children => children.all (fun child ↦ child.step.before.depth == s.before.depth)
  depths && equalIndex s.before.wireOffset s.after.wireOffset && match s.source, p.children with
  | .embed offset _, [child] => (SourceIndex.lower offset).any (fun offset ↦
      equalIndex child.step.before.wireOffset (.add s.before.wireOffset offset))
  | .app _ _, _ => true
  | _, children => children.all (fun child ↦
      equalIndex child.step.before.wireOffset s.before.wireOffset)

def operandsCheck (code : CodeBlock) (df lf : String) (p : Plan) : Bool :=
  let check := factors code df lf p.step.before
  let measurement source body := (read body).any (fun protocol ↦ check source protocol.target)
  match p.step.source, p.step.target with
  | .meas q _, body => measurement [⟨q, .z, .q⟩] body
  | .measP source _, body => measurement source body
  | .cond _ (.measP source _), .guard [_] body => measurement source body
  | .frameP source, .stmt (.frame actual)
  | .cond _ (.frameP source), .stmt (.condFrame [_] actual) => check source actual
  | .ppmRot _ source _ _ _ _ _ _, .stmt (.ppmRot spec) => check source spec.raxis
  | _, _ => true -- Unsupported/malformed source shapes are rejected by the preceding gate.

noncomputable def check (code : CodeBlock) (df lf : String)
    (roots : List (Option String × Plan)) (p : Plan) : Bool :=
  (NativePlanCoverage.nodes p).all (fun p ↦
    operandsCheck code df lf p && portsCheck roots p && placementCheck p)

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanHeaders.checkFile source target roots && match target.codes, target.progFormals with
  | [code], [.fam _ _ df, .fam _ _ lf] => roots.all (fun entry ↦
      entry.2.step.before.ports.isEmpty && check code df lf roots entry.2)
  | _, _ => false

variable {code : CodeBlock}

theorem every_node (accepted : check code df lf roots root = true)
    (member : p ∈ NativePlanCoverage.nodes root) :
    operandsCheck code df lf p = true ∧ portsCheck roots p = true ∧ placementCheck p = true := by
  have h := List.all_eq_true.mp accepted p member
  simpa only [Bool.and_eq_true, and_assoc] using! h

#verify_clean normal_eval
#verify_clean compare
#verify_clean lookup_sound
#verify_clean factor_values
#verify_clean data_address
#verify_clean every_node
end FormalRV.Compile.NativePlanOperands
