import FormalRV.Compile.Lowering.Walk.CompilerContext
import FormalRV.Compile.Target.TargetComposition
import FormalRV.Compile.Lowering.Walk.ZeroFrame

/-!
# Executable local R1 lowering

This module defines executable local R1 lowering with a threaded symbolic allocation and binding context: the
`Config`, the `State` of bindings and resource positions, the operations `Op`, their instructions and actions,
the leaf translator `leaf` and the sequence walk `lower`. `leaf` lowers magic preparations, measurements,
frames, symbolic rotations and conditional frames; calls, loops and general guards are refused here. This
reference walk constructs its exports and instructions; it does not take a target file, execution derivation,
or write history as input. `LocalConditions` and `Result.Conditions` state the local operand conditions of a
result.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock Band LTarget Prog Stmt PpmRotSpec)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment Protocol)

structure Config where
  code : CodeBlock
  base : IdxExpr := .lit 0
  dataFamily : String := "LogicData"
  ancillaFamily : String := "LogicalAncilla"

structure State where
  bindings : CompilerContext.State := {}
  physical : IdxExpr := .lit 0
  syndrome : IdxExpr := .lit 0
  record : IdxExpr := .lit 0
  serial : Nat := 0

inductive Op where
  | prepare (species : MagicSpecies) (source : IdxExpr)
  | measure (factors : LTarget) (reg : CReg) (source : IdxExpr)
  | frame (factors : LTarget)
  | conditional (band : Band) (factors : LTarget)
  | rotation (spec : PpmRotSpec)

/-- Ordered even before operand conditions are discharged. Under source band ordering this
is exactly translation of both endpoints by the production compiler's allocation base. -/
def rotationBand (base : IdxExpr) (band : Band) : Band :=
  let lo := IdxExpr.add base band.lo
  ⟨lo, .add lo (.sub band.hi band.lo)⟩

def rotationSpec (cfg : Config) (state : State) (spec : PpmRotSpec) : PpmRotSpec :=
  { spec with
    ranc := rotationBand state.physical spec.ranc
    rbits := rotationBand state.record spec.rbits
    rrounds := .lit cfg.code.d }

def rotationAction (env : Environment) (spec : PpmRotSpec) : TargetExecution.Rotation :=
  ⟨spec.rneg, env.eval spec.rexp, env.eval spec.rmagic, spec.ranc.at env, spec.rbits.at env,
    env.eval spec.rrounds, spec.rcommuting, TranslationValidation.groundTarget env spec.raxis⟩

def typeName (factors : LTarget) : String := "merged" ++ toString factors.length

def protocol (cfg : Config) (state : State) (factors : LTarget) : Protocol :=
  SurgeryComposition.protocol cfg.code factors (typeName factors)
    (cfg.dataFamily ++ "Merged" ++ toString state.serial) state.physical state.syndrome state.record

def recordBand (cfg : Config) (state : State) : Band :=
  let upper := IdxExpr.add state.record (.lit (2 * cfg.code.d))
  ⟨.sub upper (.lit 2), upper⟩

def next (cfg : Config) (state : State) : Op → State
  | .prepare species source =>
      { state with bindings := state.bindings.prepare true species source }
  | .measure factors reg source =>
      let demand := SurgeryComposition.width cfg.code factors
      { state with
        bindings := state.bindings.write ⟨reg, source, recordBand cfg state, true⟩
        physical := .add (.add state.physical (.lit (1 + 2 * cfg.code.d))) demand
        syndrome := .add state.syndrome demand
        record := .add state.record (.lit (2 * cfg.code.d))
        serial := state.serial + 1 }
  | .frame _ | .conditional _ _ => state
  | .rotation spec =>
      { state with
        physical := (rotationSpec cfg state spec).ranc.hi
        record := (rotationSpec cfg state spec).rbits.hi }

def preparationBand (state : State) (species : MagicSpecies) : Band :=
  ⟨state.bindings.next, .add state.bindings.next (.lit (PreparationExecution.arity species))⟩

def delivery (species : MagicSpecies) (band : Band) : Stmt :=
  match species with
  | .tState => .magic .tState (.lit 1) (some band)
  | .cczState => .magic .cczState (.lit 1) (some band)
  | .yState => .prepState .yPlus band

def instructions (cfg : Config) (state : State) : Op → List Prog
  | .prepare species _ =>
      let band := preparationBand state species
      [.stmt (.alloc .logical band), .stmt (delivery species band)]
  | .measure factors _ _ => (protocol cfg state factors).instructions
  | .frame factors => [.stmt (.frame factors)]
  | .conditional band factors => [.stmt (.condFrame [.bits .cRec band 0] factors)]
  | .rotation spec => [.stmt (.ppmRot (rotationSpec cfg state spec))]

def action (cfg : Config) (env : Environment) (state : State) : Op → TargetExecution.Action
  | .prepare species _ =>
      .preparation species cfg.ancillaFamily ((preparationBand state species).at env)
  | .measure factors _ _ => .measurement env
      (({} : ValidationTraversal.CallFrame).protocol cfg.ancillaFamily (protocol cfg state factors))
  | .frame factors => .frame (TranslationValidation.groundTarget env factors)
  | .conditional band factors =>
      .conditional (band.at env) (TranslationValidation.groundTarget env factors)
  | .rotation spec => .rotation (rotationAction env (rotationSpec cfg state spec))

structure Item where
  before : State
  op : Op

structure Result where
  after : State
  items : List Item

def factors (cfg : Config) (state : State) (source : List PFactorS) : Except Unit LTarget :=
  source.mapM (FactorCompilation.lower cfg.code cfg.dataFamily cfg.ancillaFamily cfg.base
    state.bindings.ports)

def measurement (cfg : Config) (state : State) (source : List PFactorS) (destination : CSite) :
    Except Unit Op := do
  let target ← factors cfg state source
  let some index := SourceIndex.lower destination.idx | .error ()
  return .measure target destination.reg index

def rotation (cfg : Config) (state : State) (negative : Bool) (source : List PFactorS)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr) :
    Except Unit Op := do
  let target ← factors cfg state source
  let some e := SourceIndex.lower exponent | .error ()
  let some m := SourceIndex.lower magic | .error ()
  let some al := SourceIndex.lower ancLo | .error ()
  let some ah := SourceIndex.lower ancHi | .error ()
  let some bl := SourceIndex.lower bitLo | .error ()
  let some bh := SourceIndex.lower bitHi | .error ()
  return .rotation ⟨negative, true, target, e, m, ⟨al, ah⟩, ⟨bl, bh⟩, .lit cfg.code.d⟩

def leaf (cfg : Config) (state : State) : QParamPPMAST → Except Unit Op
  | .prepMagic species source => do
      let some index := SourceIndex.lower source | .error ()
      return .prepare species index
  | .measP source destination => measurement cfg state source destination
  | .meas qubit destination =>
      measurement cfg state (ExecutionMatch.ordinaryFactors qubit) ⟨destination, .c⟩
  | .frameP source => do return .frame (← factors cfg state source)
  | .ppmRot negative source exponent magic ancLo ancHi bitLo bitHi =>
      rotation cfg state negative source exponent magic ancLo ancHi bitLo bitHi
  | .cond destination (.frameP source) => do
      let some index := SourceIndex.lower destination.idx | .error ()
      let some band ← SymbolicRecordLookup.resolve destination.reg index state.bindings.records
        | .error ()
      return .conditional band (← factors cfg state source)
  | _ => .error ()

def lower (cfg : Config) (state : State) : QParamPPMAST → Except Unit Result
  | .nop => .ok ⟨state, []⟩
  | .app first second => do
      let left ← lower cfg state first
      let right ← lower cfg left.after second
      return ⟨right.after, left.items ++ right.items⟩
  | source => do
      let op ← leaf cfg state source
      return ⟨next cfg state op, [⟨state, op⟩]⟩

def Result.instructions (cfg : Config) (result : Result) : List Prog :=
  result.items.flatMap (fun item ↦ LocalLowering.instructions cfg item.before item.op)

def Result.actions (cfg : Config) (env : Environment) (result : Result) :
    List GuardedTargetExecution.Action :=
  result.items.map (fun item ↦ .atom (action cfg env item.before item.op))

def LocalConditions (cfg : Config) (env : Environment)
    (decls : List (String × String × Nat)) : Op → Prop
  | .measure factors _ _ =>
      factors ≠ [] ∧ (typeName factors, cfg.code.name, factors.length) ∈ decls ∧
      (TranslationValidation.groundTarget env factors).Pairwise
        TranslationValidation.factorsCommute ∧
      ∀ f ∈ factors, env.eval f.logical < cfg.code.k
  | .rotation spec =>
      env.eval spec.ranc.lo ≤ env.eval spec.ranc.hi ∧
      env.eval spec.rbits.lo ≤ env.eval spec.rbits.hi ∧
      TranslationValidation.groundTarget env spec.raxis ≠ [] ∧
      (TranslationValidation.groundTarget env spec.raxis).Pairwise
        TranslationValidation.factorsCommute
  | _ => True

def Result.Conditions (cfg : Config) (env : Environment)
    (decls : List (String × String × Nat)) (result : Result) : Prop :=
  ∀ item ∈ result.items, LocalConditions cfg env decls item.op

end FormalRV.Compile.LocalLowering
