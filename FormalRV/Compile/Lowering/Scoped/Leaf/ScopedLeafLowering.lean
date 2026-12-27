import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveContext
import FormalRV.Compile.Lowering.Scoped.RelocatedSurgerySyntax

/-!
# Origin-preserving local leaf lowering

This module defines origin-preserving local leaf lowering (`leaf`, with `factors`, `measurement` and
`rotation`). Erasure (`eraseTarget`, `eraseOp`) recovers the accepted unscoped leaf, including its refusals
(`factors_erase`, `measurement_erase`, `rotation_erase`, `leaf_erase`, `acceptance`), and `upgrade` lifts an
accepted unscoped leaf to its origin-tagged form. Resource emission uses scoped parent demand; record-family
selector synthesis is a separate integration step and is not supplied by this operand refinement.
-/

namespace FormalRV.Compile.ScopedLeafLowering

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open LocalLowering (Config State Op)
open ScopedPortRelocation (Export)

def eraseTarget (target : LTarget) : LTarget :=
  target.map (fun f ↦ { f with boundDepth := 0 })

def eraseOp : Op → Op
  | .prepare species source => .prepare species source
  | .measure target reg source => .measure (eraseTarget target) reg source
  | .frame target => .frame (eraseTarget target)
  | .conditional band target => .conditional band (eraseTarget target)
  | .rotation spec => .rotation { spec with raxis := eraseTarget spec.raxis }

def factors (cfg : Config) (exports : List Export) (source : List PFactorS) : Except Unit LTarget :=
  source.mapM (ScopedPortRelocation.lower cfg.code cfg.dataFamily cfg.base exports)

def measurement (cfg : Config) (exports : List Export) (source : List PFactorS)
    (destination : CSite) : Except Unit Op := do
  let target ← factors cfg exports source
  let some index := SourceIndex.lower destination.idx | .error ()
  return .measure target destination.reg index

def rotation (cfg : Config) (exports : List Export) (negative : Bool) (source : List PFactorS)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr) :
    Except Unit Op := do
  let target ← factors cfg exports source
  let some e := SourceIndex.lower exponent | .error ()
  let some m := SourceIndex.lower magic | .error ()
  let some al := SourceIndex.lower ancLo | .error ()
  let some ah := SourceIndex.lower ancHi | .error ()
  let some bl := SourceIndex.lower bitLo | .error ()
  let some bh := SourceIndex.lower bitHi | .error ()
  return .rotation ⟨negative, true, target, e, m, ⟨al, ah⟩, ⟨bl, bh⟩, .lit cfg.code.d⟩

def leaf (cfg : Config) (state : State) (exports : List Export) : QParamPPMAST → Except Unit Op
  | .prepMagic species source => do
      let some index := SourceIndex.lower source | .error ()
      return .prepare species index
  | .measP source destination => measurement cfg exports source destination
  | .meas qubit destination =>
      measurement cfg exports (ExecutionMatch.ordinaryFactors qubit) ⟨destination, .c⟩
  | .frameP source => do return .frame (← factors cfg exports source)
  | .ppmRot negative source exponent magic ancLo ancHi bitLo bitHi =>
      rotation cfg exports negative source exponent magic ancLo ancHi bitLo bitHi
  | .cond destination (.frameP source) => do
      let some index := SourceIndex.lower destination.idx | .error ()
      let some band ← SymbolicRecordLookup.resolve destination.reg index state.bindings.records
        | .error ()
      return .conditional band (← factors cfg exports source)
  | _ => .error ()

theorem factors_erase (cfg : Config) (state : State) (exports : List Export)
    (family : cfg.ancillaFamily = "LogicalAncilla")
    (ports : state.bindings.ports = ScopedPortRelocation.erase exports) (source : List PFactorS) :
    (factors cfg exports source).map eraseTarget = LocalLowering.factors cfg state source := by
  induction source with
  | nil => rfl
  | cons factor rest ih =>
      have head := ScopedPortRelocation.lower_erase cfg.code cfg.dataFamily cfg.base exports factor
      simp only [factors, LocalLowering.factors, family, ports] at ih
      simp only [factors, LocalLowering.factors, family, ports, List.mapM_cons]
      rw [← head, ← ih]
      cases ScopedPortRelocation.lower cfg.code cfg.dataFamily cfg.base exports factor <;>
        cases rest.mapM (ScopedPortRelocation.lower cfg.code cfg.dataFamily cfg.base exports) <;>
        rfl

theorem measurement_erase (cfg : Config) (state : State) (exports : List Export)
    (family : cfg.ancillaFamily = "LogicalAncilla")
    (ports : state.bindings.ports = ScopedPortRelocation.erase exports)
    (source : List PFactorS) (destination : CSite) :
    (measurement cfg exports source destination).map eraseOp =
      LocalLowering.measurement cfg state source destination := by
  rw [LocalLowering.measurement, ← factors_erase cfg state exports family ports source]
  cases h : factors cfg exports source <;> cases hi : SourceIndex.lower destination.idx <;>
    simp [measurement, h, hi, Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure, eraseOp]

theorem rotation_erase (cfg : Config) (state : State) (exports : List Export)
    (family : cfg.ancillaFamily = "LogicalAncilla")
    (ports : state.bindings.ports = ScopedPortRelocation.erase exports)
    (negative : Bool) (source : List PFactorS) (exponent magic ancLo ancHi bitLo bitHi) :
    (rotation cfg exports negative source exponent magic ancLo ancHi bitLo bitHi).map eraseOp =
      LocalLowering.rotation cfg state negative source exponent magic ancLo ancHi bitLo bitHi := by
  rw [LocalLowering.rotation, ← factors_erase cfg state exports family ports source]
  cases h : factors cfg exports source <;>
    simp only [rotation, h, Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure]
  all_goals repeat' split
  all_goals simp_all only [Except.ok.injEq, reduceCtorEq]
  all_goals subst_vars
  all_goals rfl

theorem leaf_erase (cfg : Config) (state : State) (exports : List Export)
    (family : cfg.ancillaFamily = "LogicalAncilla")
    (ports : state.bindings.ports = ScopedPortRelocation.erase exports) (source : QParamPPMAST) :
    (leaf cfg state exports source).map eraseOp = LocalLowering.leaf cfg state source := by
  cases source with
  | meas qubit destination =>
    exact measurement_erase cfg state exports family ports _ _
  | prepMagic species source =>
    cases h : SourceIndex.lower source <;>
      simp [leaf, LocalLowering.leaf, h, Except.map, Except.pure, Pure.pure, eraseOp]
  | measP source destination => exact measurement_erase cfg state exports family ports _ _
  | ppmRot negative source exponent magic ancLo ancHi bitLo bitHi =>
    exact rotation_erase cfg state exports family ports _ _ _ _ _ _ _ _
  | frameP source =>
    rw [LocalLowering.leaf, ← factors_erase cfg state exports family ports source]
    cases h : factors cfg exports source <;>
      simp [leaf, h, Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure, eraseOp]
  | cond destination body =>
    cases body <;> try rfl
    rename_i source
    rw [LocalLowering.leaf, ← factors_erase cfg state exports family ports source]
    cases hi : SourceIndex.lower destination.idx <;>
      simp only [leaf, hi, Except.map, Except.bind, Bind.bind, Except.pure, Pure.pure]
    all_goals repeat' split
    all_goals cases h : factors cfg exports source <;>
      simp_all only [Except.ok.injEq, reduceCtorEq]
    all_goals subst_vars
    all_goals rfl
  | _ => rfl

theorem acceptance (cfg : Config) (state : State) (exports : List Export)
    (family : cfg.ancillaFamily = "LogicalAncilla")
    (ports : state.bindings.ports = ScopedPortRelocation.erase exports) (source : QParamPPMAST) :
    (leaf cfg state exports source).isOk = (LocalLowering.leaf cfg state source).isOk := by
  have same := congrArg Except.isOk (leaf_erase cfg state exports family ports source)
  cases h : leaf cfg state exports source <;> simpa only [h, Except.map] using! same

def upgrade (cfg : Config) (state : State) (exports : List Export)
    (family : cfg.ancillaFamily = "LogicalAncilla")
    (ports : state.bindings.ports = ScopedPortRelocation.erase exports) (source : QParamPPMAST)
    (op : Op) (accepted : LocalLowering.leaf cfg state source = .ok op) :
    { tagged : Op // leaf cfg state exports source = .ok tagged ∧ eraseOp tagged = op } := by
  have same := leaf_erase cfg state exports family ports source
  rw [accepted] at same
  cases h : leaf cfg state exports source with
  | error message => simp [h, Except.map] at same
  | ok tagged => exact ⟨tagged, rfl, Except.ok.inj (by simpa only [h, Except.map] using! same)⟩

#verify_clean factors_erase
#verify_clean measurement_erase
#verify_clean rotation_erase
#verify_clean leaf_erase
#verify_clean acceptance
#verify_clean upgrade

end FormalRV.Compile.ScopedLeafLowering
