import FormalRV.Compile.Validation.CallFrame

/-!
# Traversal validation of exported source and target programs

This module defines a conservative traversal of the actual exported source and target programs. It
consumes every target instruction and threads measurement bindings and allocation history (`State`,
`OutcomeBinding`, `CheckedMeasurement`) between local checks (`checkMeasurementPrefix`,
`checkPreparationPrefix`, `validatePrefix`, `validateCall`, `validateAtDepth`). `validateProgram`,
`validateHeader`, `validateFile` and `checkFile` lift it to whole programs and files. Success is
executable translation evidence at the supplied parameter environment, not a whole-program
quantum-correctness theorem. Unsupported syntax returns a named error.
-/

namespace FormalRV.Compile.ValidationTraversal

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM (QParamPPMAST PFactorS CSite MagicSpecies PPMGadget)
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)
open FormalRV.Compile.TranslationValidation

structure OutcomeBinding where
  reg : FormalRV.QParamPPM.CReg
  index : Nat
  record : Nat × Nat

/-- An actual local protocol together with the successful checks used by the traversal. -/
structure CheckedMeasurement where
  code : CodeBlock
  declarations : List (String × String × Nat)
  protocol : Protocol
  environment : Environment
  factors : List PFactorS
  rawProtocol : Protocol
  callFrame : CallFrame
  logicalFamily : String
  instantiated : protocol = callFrame.protocol logicalFamily rawProtocol
  checked : protocol.check code declarations environment = true
  matched : protocol.matchesSource code environment factors = true

structure State where
  env : Environment := {}
  dataWidth : Option Nat := none
  outcomes : List OutcomeBinding := []
  logicalFamily : String := "LogicalAncilla"
  callFrame : CallFrame := {}
  visitedGadgets : List String := []
  usedLogical : List (Nat × Nat) := []
  /-- Maximum total loop iterations checked at this parameter point. -/
  loopBudget : Nat := 1000
  /-- Most recent first; every entry retains its own pre-measurement environment. -/
  measurements : List CheckedMeasurement := []

private def require (test : Bool) (message : String) : Except String Unit :=
  if test then .ok () else .error message

def State.evalSource (s : State) (e : GExpr) : Nat := e.eval s.env.vars s.env.arrays

/-- The compiler's ascending allocation ordinal enumerates the descending source indices
in exactly their original order, uniformly for every upper bound, including zero. -/
theorem descending_values (upper : Nat) :
    (List.range upper).map (fun offset ↦ upper - 1 - offset) = (List.range upper).reverse := by
  simpa only [Nat.zero_add, ← List.range_eq_range'] using
    (List.reverse_range' (s := 0) (n := upper)).symm

#verify_clean descending_values

def State.sourceInBounds (s : State) (factors : List PFactorS) : Bool :=
  factors.all fun factor ↦ match factor.reg with
    | .q => match s.dataWidth with
      | some width => decide (s.env.dataOffset + s.evalSource factor.qubit < width)
      | none => false
    | .anc => (s.env.ancilla (s.evalSource factor.qubit)).isSome

def State.outcome (s : State) (site : CSite) : Option (Nat × Nat) :=
  (s.outcomes.find? fun b ↦ b.reg == site.reg && b.index == s.evalSource site.idx).map
    OutcomeBinding.record

def State.selectorMatches (s : State) (site : CSite) : CSel → Bool
  | .bits .cRec band _ =>
      s.outcome site == some ((offsetBand s.callFrame.record band).at s.env)
  | _ => false

def State.targetMatches (s : State) (code : CodeBlock) (source : List PFactorS)
    (target : LTarget) : Bool :=
  s.sourceInBounds source &&
    sourceTarget code s.env source ==
      some (groundTarget s.env (s.callFrame.target s.logicalFamily target))

def checkMeasurementPrefix (code : CodeBlock) (decls : List (String × String × Nat))
    (s : State) (factors : List PFactorS) (destination : CSite)
    (target : List Prog) : Except String (State × List Prog) := do
  require (s.sourceInBounds factors) "measurement: source factor is outside its declared register"
  let some (raw, rest) := readPrefix target
    | throw "measurement: expected the complete eight-instruction canonical surgery protocol"
  let p := s.callFrame.protocol s.logicalFamily raw
  if checked : p.check code decls s.env = true then
    if matched : p.matchesSource code s.env factors = true then
      let some parentAncilla := p.extraction.eanc
        | throw "measurement: parent-check ancillas are undeclared"
      let output := p.merged.mout.at s.env
      let env := { s.env with
        usedAncilla := p.allocatedData.at s.env :: p.allocatedChecks.at s.env ::
          parentAncilla.at s.env :: s.env.usedAncilla
        usedRecord := output :: s.env.usedRecord
        usedSyndrome := p.extraction.edst.at s.env :: s.env.usedSyndrome }
      let outcome : OutcomeBinding :=
        ⟨destination.reg, s.evalSource destination.idx, (output.2 - 2, output.2)⟩
      let audit : CheckedMeasurement :=
        ⟨code, decls, p, s.env, factors, raw, s.callFrame, s.logicalFamily, rfl, checked, matched⟩
      let next := { s with
        env := env
        outcomes := outcome :: s.outcomes
        measurements := audit :: s.measurements }
      return (next, rest)
    else throw "measurement: target logical Pauli differs from source"
  else throw "measurement: invalid protocol, bands, or freshness"

def checkPreparationPrefix (s : State) (species : MagicSpecies) (destination : GExpr)
    (target : List Prog) : Except String (State × List Prog) := do
  let .stmt (.alloc .logical allocation) :: .stmt delivery :: rest := target
    | throw "preparation: expected logical allocation followed by explicit state delivery"
  let width := match species with | .cczState => 3 | _ => 1
  let delivered := match species, delivery with
    | .tState, .magic .tState count (some band)
    | .cczState, .magic .cczState count (some band) =>
        band == allocation && s.env.eval count == 1
    | .yState, .prepState .yPlus band => band == allocation
    | _, _ => false
  require delivered "preparation: state species, destination, or delivery count differs"
  let allocated := (offsetBand s.callFrame.logical allocation).at s.env
  require (allocated.2 == allocated.1 + width) "preparation: incorrect logical block extent"
  require (s.usedLogical.all fun old ↦ decide (disjoint allocated old))
    "preparation: logical allocation overlaps an earlier allocated block"
  let source := s.evalSource destination
  let old := s.env.ancilla
  let ancilla := fun i ↦
    if source ≤ i ∧ i < source + width then
      some (s.logicalFamily, allocated.1 + (i - source), 0)
    else old i
  let env := { s.env with ancilla := ancilla }
  return ({ s with env := env, usedLogical := allocated :: s.usedLogical }, rest)

/-- Match source structure without interpreting an unrecognized constructor as a no-op.
Only sequence parentheses and explicit target no-ops are erased by the caller's `spine` view. -/
def validatePrefixWith
    (call : State → String → List GExpr → MapExpr → List Prog →
      Except String (State × List Prog))
    (code : CodeBlock) (decls : List (String × String × Nat))
    (s : State) (source : QParamPPMAST) (target : List Prog) :
    Except String (State × List Prog) :=
  match source with
  | .nop => .ok (s, target)
  | .app a b => do
      let (next, rest) ← validatePrefixWith call code decls s a target
      validatePrefixWith call code decls next b rest
  | .measP factors destination =>
      checkMeasurementPrefix code decls s factors destination target
  | .meas qubit destination =>
      checkMeasurementPrefix code decls s [⟨qubit, .z, .q⟩] ⟨destination, .c⟩ target
  | .frameP factors => do
      let .stmt (.frame actual) :: rest := target
        | throw "frame: expected an unconditional Pauli frame instruction"
      require (s.targetMatches code factors actual) "frame: logical Pauli differs from source"
      return (s, rest)
  | .cond site (.frameP factors) => do
      let .stmt (.condFrame [selector] actual) :: rest := target
        | throw "conditional frame: expected one selector and one Pauli frame instruction"
      require (s.selectorMatches site selector) "conditional frame: selector is not the latest source outcome"
      require (s.targetMatches code factors actual) "conditional frame: logical Pauli differs from source"
      return (s, rest)
  | .prepMagic species destination => checkPreparationPrefix s species destination target
  | .embed offset body => do
      let original := s.env.dataOffset
      let shifted := { s with env := { s.env with dataOffset := original + s.evalSource offset } }
      let (next, rest) ← validatePrefixWith call code decls shifted body target
      return ({ next with env := { next.env with dataOffset := original } }, rest)
  | .cond _ _ => .error "unsupported source: compound runtime guard needs conditional binding semantics"
  | .forRange loopVar lo hi body | .forRangeH loopVar lo hi body => do
      let .forRange actualVariable actualLo actualHi actualBody :: rest := target
        | throw "loop: expected a retained target forRange wrapper"
      let lower := s.evalSource lo
      let upper := s.evalSource hi
      require (loopVar == actualVariable && lower == s.env.eval actualLo &&
          upper == s.env.eval actualHi) "loop: binder or evaluated bounds differ"
      let trips := upper - lower
      require (decide (trips ≤ s.loopBudget)) "loop: validation iteration budget exhausted"
      let entryVars := s.env.vars
      let result ← (List.range trips).foldlM (fun state offset ↦ do
        let inside := { state with env := { state.env with vars :=
          (loopVar, lower + offset) :: entryVars } }
        let (next, extra) ← validatePrefixWith call code decls inside body actualBody.spine
        require extra.isEmpty "loop: target body has extra unconsumed instructions"
        return { next with env := { next.env with vars := entryVars } })
        { s with loopBudget := s.loopBudget - trips }
      return (result, rest)
  | .forRangeDown loopVar hi body => do
      let .forRange ordinal outerLo outerHi actualWrapper :: rest := target
        | throw "descending loop: expected the ascending allocation-ordinal wrapper"
      let [.forRange actualVariable actualLo actualHi actualBody] := actualWrapper.spine
        | throw "descending loop: expected exactly one retained singleton binding loop"
      let upper := s.evalSource hi
      require (ordinal.toList.take 3 == ['r', 'v', '_'] && ordinal != loopVar &&
          loopVar == actualVariable && s.env.eval outerLo == 0 &&
          s.env.eval outerHi == upper)
        "descending loop: ordinal, binder, or outer bounds differ"
      require (decide (2 * upper ≤ s.loopBudget))
        "descending loop: validation iteration budget exhausted"
      let entryVars := s.env.vars
      let result ← (List.range upper).foldlM (fun state offset ↦ do
        let ordinalEnv := { state.env with vars := (ordinal, offset) :: entryVars }
        let value := upper - 1 - offset
        require (ordinalEnv.eval actualLo == value && ordinalEnv.eval actualHi == value + 1)
          "descending loop: target singleton does not bind the next descending index"
        let inside := { state with env := { ordinalEnv with vars :=
          (loopVar, value) :: (ordinal, offset) :: entryVars } }
        let (next, extra) ← validatePrefixWith call code decls inside body actualBody.spine
        require extra.isEmpty "descending loop: target body has extra unconsumed instructions"
        return { next with env := { next.env with vars := entryVars } })
        { s with loopBudget := s.loopBudget - 2 * upper }
      return (result, rest)
  | .ite predicate first second => do
      let selected := predicate.eval s.env.vars s.env.arrays
      match target with
      | .forRange yesVar yesLo yesHi yesBody ::
          .forRange noVar noLo noHi noBody :: rest =>
        if yesVar.toList.take 3 == ['r', 'v', '_'] &&
            noVar.toList.take 3 == ['r', 'v', '_'] then do
          require (yesVar != noVar && s.env.eval yesLo == 0 && s.env.eval noLo == 0 &&
              s.env.eval yesHi == (if selected then 1 else 0) &&
              s.env.eval noHi == (if selected then 0 else 1))
            "parameter branch: wrappers do not execute exactly the selected source arm"
          require (decide (0 < s.loopBudget)) "parameter branch: validation iteration budget exhausted"
          let entryVars := s.env.vars
          let inside := { s with
            loopBudget := s.loopBudget - 1
            env := { s.env with vars := ((if selected then yesVar else noVar), 0) :: entryVars } }
          let (next, extra) ← if selected then
              validatePrefixWith call code decls inside first yesBody.spine
            else validatePrefixWith call code decls inside second noBody.spine
          require extra.isEmpty "parameter branch: selected target arm has extra instructions"
          return ({ next with env := { next.env with vars := entryVars } }, rest)
        else
          if selected then validatePrefixWith call code decls s first target
          else validatePrefixWith call code decls s second target
      | _ =>
        -- Constant-folded guards emit only the selected arm.
        if selected then validatePrefixWith call code decls s first target
        else validatePrefixWith call code decls s second target
  | .call name args placement => call s name args placement target
  | .gate _ => .error "unsupported source: circuit gate survived PPM lowering"
  | .rot _ => .error "unsupported source: coherent rotation survived PPM lowering"
  | .frameC _ => .error "unsupported source: signed-angle Clifford frame"
  | .parityC _ _ _ _ _ => .error "unsupported source: record parity needs a parity-record target check"
  | .ppmRot _ _ _ _ _ _ _ _ => .error "unsupported source: symbolic rotation needs a synthesis contract"
  -- REFUSAL: this traversal has no check for `|AutoCCZ>` or for a negated guard yet
  | .prepAutoCcz _ => .error "unsupported source: |AutoCCZ> preparation has no validation rule"
  | .condNot _ _ => .error "unsupported source: negated runtime guard has no validation rule"

def validatePrefix (code : CodeBlock) (decls : List (String × String × Nat))
    (state : State) (source : QParamPPMAST) (target : List Prog) :
    Except String (State × List Prog) :=
  validatePrefixWith (fun _ _ _ _ _ ↦ .error "call: no gadget environment supplied")
    code decls state source target

def validateProgram (code : CodeBlock) (decls : List (String × String × Nat))
    (state : State) (source : QParamPPMAST) (target : Prog) : Except String State := do
  let (result, rest) ← validatePrefix code decls state source target.spine
  require rest.isEmpty "target has extra instructions not consumed by the source traversal"
  return result

def hiddenScalarFormals : List String :=
  ["rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase"]

private def identityPlacement : MapExpr → Bool
  | .gen (.var name) => name == "#i"
  | _ => false

private def newRanges (old current : List (Nat × Nat)) : List (Nat × Nat) :=
  current.take (current.length - old.length)

private def enclosesFrom (base width : Nat) (ranges : List (Nat × Nat)) : Bool :=
  ranges.all fun range ↦ decide (base ≤ range.1 ∧ range.1 ≤ range.2 ∧ range.2 ≤ base + width)

/-- Descend through one retained call. Scalar actuals are evaluated before adding formal
bindings; family actuals are matched as names. Resource bases are offsets in the caller's
frame, whereas the data base is already the absolute source placement. -/
def validateCall
    (descend : State → QParamPPMAST → List Prog → Except String (State × List Prog))
    (sourceGadgets : List PPMGadget) (targetGadgets : List Gadget) (code : CodeBlock)
    (s : State) (name : String) (args : List GExpr) (placement : MapExpr)
    (target : List Prog) : Except String (State × List Prog) := do
  require (identityPlacement placement) "call: only the identity placement map is supported"
  let .call actualName actualArgs :: rest := target
    | throw "call: expected one retained target call node"
  require (actualName == name) "call: target cites a different gadget"
  let some sourceGadget := sourceGadgets.find? fun g ↦ g.name == name
    | throw "call: source gadget is undeclared"
  let some targetGadget := targetGadgets.find? fun g ↦ g.gname == name
    | throw "call: target gadget is undeclared"
  let arity := sourceGadget.params.length
  require (args.length == arity && actualArgs.length == arity + 7)
    "call: source or target argument count differs from the declared arity"
  require (targetGadget.gformals.take (arity + 5) ==
      (sourceGadget.params ++ hiddenScalarFormals).map Formal.idx)
    "call: target scalar formal order differs from the calling convention"
  let [.fam dataCode _ dataFamily, .fam ancillaCode _ logicalFamily] :=
      targetGadget.gformals.drop (arity + 5)
    | throw "call: expected exactly two family formals after the scalar formals"
  require (dataCode == code.name && ancillaCode == code.name &&
      dataFamily == s.env.dataFamily && logicalFamily == s.logicalFamily)
    "call: target family formal names or code types differ"
  require (sourceGadget.params.all fun parameter ↦ !(hiddenScalarFormals.contains parameter))
    "call: a source scalar formal captures a reserved resource-base formal"
  let values := args.map s.evalSource
  require ((actualArgs.take arity).map s.env.eval == values)
    "call: numeric actual arguments differ from the source"
  let [database, physical, logical, syndrome, record, .var actualData, .var actualLogical] :=
      actualArgs.drop arity
    | throw "call: family actuals must be identifiers in the final two positions"
  require (actualData == dataFamily && actualLogical == logicalFamily)
    "call: family actuals differ from the caller's data or logical-ancilla family"
  require (s.env.eval database == s.env.dataOffset)
    "call: hidden data base differs from the source placement"
  let bases := [database, physical, logical, syndrome, record].map s.env.eval
  let inside := { s with
    env := { s.env with vars := sourceGadget.params.zip values ++
      hiddenScalarFormals.zip bases ++ s.env.vars }
    callFrame := {
      physical := s.callFrame.physical + s.env.eval physical
      logical := s.callFrame.logical + s.env.eval logical
      syndrome := s.callFrame.syndrome + s.env.eval syndrome
      record := s.callFrame.record + s.env.eval record }
    visitedGadgets := name :: s.visitedGadgets }
  let (result, extra) ← descend inside sourceGadget.body targetGadget.gbody.spine
  require extra.isEmpty "call: callee target body has unconsumed instructions"
  let physicalWidth := inside.env.eval targetGadget.gtotals.tAnc
  let classicalWidth := inside.env.eval targetGadget.gtotals.tBits
  require (enclosesFrom inside.callFrame.physical physicalWidth
      (newRanges s.env.usedAncilla result.env.usedAncilla) &&
    enclosesFrom inside.callFrame.syndrome classicalWidth
      (newRanges s.env.usedSyndrome result.env.usedSyndrome) &&
    enclosesFrom inside.callFrame.record classicalWidth
      (newRanges s.env.usedRecord result.env.usedRecord))
    "call: instantiated resources exceed the callee's declared local totals"
  return ({ result with
    env := { result.env with vars := s.env.vars, dataOffset := s.env.dataOffset }
    callFrame := s.callFrame }, rest)

/-- Fuel bounds call nesting, and is never consumed by a non-call source node. An exhausted
call is an error, including recursive calls; it is never interpreted as an empty program. -/
def validateAtDepth (fuel : Nat) (sourceGadgets : List PPMGadget) (targetGadgets : List Gadget)
    (code : CodeBlock) (decls : List (String × String × Nat))
    (state : State) (source : QParamPPMAST) (target : List Prog) :
    Except String (State × List Prog) :=
  match fuel with
  | 0 => validatePrefixWith (fun _ _ _ _ _ ↦ .error "call: validation nesting fuel exhausted")
      code decls state source target
  | fuel + 1 => validatePrefixWith
      (validateCall (validateAtDepth fuel sourceGadgets targetGadgets code decls)
        sourceGadgets targetGadgets code)
      code decls state source target

theorem CheckedMeasurement.instantiated_target (measurement : CheckedMeasurement) :
    measurement.protocol.target = measurement.callFrame.target measurement.logicalFamily
      measurement.rawProtocol.target := by
  rw [measurement.instantiated]
  rfl

theorem CheckedMeasurement.instantiated_record (measurement : CheckedMeasurement) :
    measurement.protocol.merged.mout =
      offsetBand measurement.callFrame.record measurement.rawProtocol.merged.mout := by
  rw [measurement.instantiated]
  rfl

#verify_clean CheckedMeasurement.instantiated_target
#verify_clean CheckedMeasurement.instantiated_record

private def encloses (width : Nat) (ranges : List (Nat × Nat)) : Bool :=
  ranges.all fun range ↦ decide (range.1 ≤ range.2 ∧ range.2 ≤ width)

private def codeNameSpace (c : Char) : Bool :=
  c == ' ' || c.toNat == 12 || c == '\n' || c == '\r' || c == '\t'

/-- OCaml's ASCII-only code-name normalization, expressed with kernel-reducible operations. -/
def normalizeCodeName (name : String) : String :=
  let trimmed := ((name.toList.dropWhile codeNameSpace).reverse.dropWhile codeNameSpace).reverse
  String.ofList (trimmed.map fun c ↦
    if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c)

theorem normalizeCodeName_surface : normalizeCodeName " SuRfAcE\t" = "surface" := by decide

#verify_clean normalizeCodeName_surface

/-- The OCaml registry uses distance only for surface codes. This checks registry shape;
the validity and interpretation of the actual check matrices remain separate obligations. -/
def codeSelectionMatches (name : String) (distance : Nat) (code : CodeBlock) : Bool :=
  match normalizeCodeName name with
  | "surface" => code.name == "Surface" && code.d == distance &&
      code.n == distance * distance && code.k == 1
  | "steane" => code.name == "Steane" && code.n == 7 && code.k == 1 && code.d == 3
  | "lp" | "lp2" => code.name == "LP2" && code.n == 6 && code.k == 2 && code.d == 2
  | "lp20" => code.name == "LP20" && code.n == 4350 && code.k == 1224 && code.d == 20
  | "lpproc" => code.name == "LPProc" && code.n == 1122 && code.k == 148 && code.d == 20
  | _ => false

def reservedSourceName (name : String) : Bool :=
  name.toList.take 3 == ['r', 'v', '_']

theorem reservedSourceName_controls :
    reservedSourceName "rv_database" = true ∧ reservedSourceName "r" = false ∧
      reservedSourceName "reset" = false ∧ reservedSourceName "i" = false := by decide

#verify_clean reservedSourceName_controls

def sourceNamespaceValid (source : SourceFile) : Bool :=
  let names := source.params ++ source.gadgets.flatMap (fun gadget ↦
      gadget.params ++ gadget.body.scalarNames) ++
    source.progBody.toList.flatMap QParamPPMAST.scalarNames ++
    (source.progQubits.toList ++ source.progBits.toList).flatMap (fun e ↦ e.freeVars []) ++
    (source.witnessDecl.getD []).map Prod.fst
  names.all fun name ↦ !(reservedSourceName name)

structure FileHeader where
  code : CodeBlock
  body : QParamPPMAST
  sourceWidth : Nat
  logicalAncillas : Nat

/-- Shared file declarations, used by both flat and retained-guard execution certification. -/
def validateHeader (source : SourceFile) (target : File) (env : Environment := {}) :
    Except String FileHeader := do
  require (sourceNamespaceValid source)
    "file: source captures the compiler-reserved rv_ namespace"
  let sourceNames := source.gadgets.map PPMGadget.name
  let targetNames := target.gadgets.map Gadget.gname
  require (sourceNames.eraseDups.length == sourceNames.length &&
      targetNames.eraseDups.length == targetNames.length &&
      sourceNames.length == targetNames.length && sourceNames.all targetNames.contains)
    "file: source and target gadget tables differ or contain duplicate names"
  require (source.params == target.params) "file: source and target parameter declarations differ"
  require (source.params.all fun name ↦ (env.vars.lookup name).isSome)
    "file: the validation environment omits a declared scalar parameter"
  require (source.witnessDecl.getD [] == target.witness) "file: witness declaration differs"
  let [code] := target.codes | throw "file: expected exactly one explicit base code specification"
  require (code.n != 0 && code.k != 0 && code.d != 0) "file: nonpositive base-code parameter"
  match source.codeDecl with
  | some (name, distance) =>
      if source.codes.isEmpty then
        require (codeSelectionMatches name distance code)
          "file: explicit source code selection differs from the target code"
      else
        -- A source-declared code must be repeated exactly by the target, and be the one selected.
        require (source.codes == [code] && normalizeCodeName code.name == normalizeCodeName name &&
            code.d == distance)
          "file: the source's declared code differs from the target code or its selection"
  | none =>
      require source.codes.isEmpty "file: a declared codes block needs a code selection"
  let some body := source.progBody | throw "file: no source program body"
  let some sourceWidth := source.progQubits | throw "file: source quantum width is absent"
  let some targetWidth := target.progQ | throw "file: target quantum width is absent"
  let sourceLogicalWidth := sourceWidth.eval env.vars env.arrays
  let blockWidth := (sourceLogicalWidth + code.k - 1) / code.k
  require (env.eval targetWidth == blockWidth) "file: logical width was not converted to code blocks"
  let [.fam dataCode dataWidth dataFamily, .fam ancillaCode ancillaWidth ancillaFamily] :=
      target.progFormals
    | throw "file: expected exactly the data and logical-ancilla family declarations"
  require (dataCode == code.name && ancillaCode == code.name &&
      env.eval dataWidth == blockWidth && dataFamily == env.dataFamily &&
      ancillaFamily == "LogicalAncilla")
    "file: target code-family declarations differ from the supported data/ancilla layout"
  for sourceGadget in source.gadgets do
    let some targetGadget := target.gadgets.find? fun g ↦ g.gname == sourceGadget.name
      | throw "file: source gadget has no target declaration"
    require (sourceGadget.params.eraseDups.length == sourceGadget.params.length &&
        sourceGadget.params.all (fun name ↦ !(hiddenScalarFormals.contains name)))
      "file: duplicate or reserved gadget scalar formal"
    require (targetGadget.gformals ==
        (sourceGadget.params ++ hiddenScalarFormals).map Formal.idx ++ target.progFormals)
      "file: gadget signature does not preserve source formals and family declarations"
  return ⟨code, body, sourceLogicalWidth, env.eval ancillaWidth⟩

/-- Check a supported file at an explicit parameter environment. All declaration signatures
must agree; bodies are checked at each executed call, including their instantiated resource
bands. Uncalled bodies and zero-trip loop bodies have no execution at this parameter point. -/
def validateFile (source : SourceFile) (target : File) (env : Environment := {})
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) :
    Except String State := do
  let header ← validateHeader source target env
  let initial : State := {
    env := env
    dataWidth := some header.sourceWidth
    loopBudget := loopBudget }
  let (result, rest) ← validateAtDepth callFuel source.gadgets target.gadgets header.code
    target.mergedDecls initial header.body target.body.spine
  require rest.isEmpty "target has extra instructions not consumed by the source traversal"
  let some classicalWidth := target.progC | throw "file: target classical width is absent"
  let some physicalWidth := target.progAnc | throw "file: target physical ancilla width is absent"
  require (encloses (env.eval classicalWidth) result.env.usedRecord &&
      encloses (env.eval classicalWidth) result.env.usedSyndrome &&
      encloses (env.eval physicalWidth) result.env.usedAncilla)
    "file: a used physical or record band exceeds its declared width"
  require (encloses header.logicalAncillas result.usedLogical)
    "file: logical ancilla band exceeds its declaration"
  return result

def checkFile (source : SourceFile) (target : File) (env : Environment := {})
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) : Bool :=
  match validateFile source target env loopBudget callFuel with
  | .ok _ => true
  | .error _ => false

end FormalRV.Compile.ValidationTraversal
