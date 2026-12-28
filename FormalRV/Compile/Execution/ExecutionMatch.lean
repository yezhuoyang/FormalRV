import FormalRV.Compile.Validation.BandRelocation
import FormalRV.Compile.Execution.ExecutionSimulation

/-!
# Matching independently expanded source and QEC executions

This module matches independently expanded source and QEC executions. Source addressing uses the
saved source context, including its placement map (`Addressing`, `groundSource`); target factors
have already been evaluated by the target interpreter. The finite certificate (`certify`,
`certifyAll`, `check`) consumes every source action and every target instruction and carries a
syntactic derivation rather than discarding unmatched suffixes; `matchAtom_sound` and `check_sound`
state its soundness.

This quantum subset accepts measurements, Pauli frames and record-guarded Pauli frames. Preparation
actions and unresolved errors are refused. Initial prepared ancilla ports are an explicit input;
allocation and changing port environments remain separate contracts.
-/

namespace FormalRV.Compile.ExecutionMatch

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.ExecutionSimulation

/-- Data wires are placed by the source context. Prepared ancilla ports are supplied explicitly. -/
structure Addressing where
  dataFamily : String := "LogicData"
  ancilla : Nat → Option (String × Nat × Nat) := fun _ ↦ none

def groundSourceFactor (code : CodeBlock) (addressing : Addressing)
    (ctx : Instrument.Context) (factor : PFactorS) : Option GroundFactor := do
  if code.k = 0 then none else do
    let wire ← (ctx.site factor.reg factor.qubit).toOption
    match factor.reg with
    | .q => some (addressing.dataFamily, wire / code.k, wire % code.k, factor.kind)
    | .anc => do
        let (family, block, logical) ← addressing.ancilla wire
        if logical < code.k then some (family, block, logical, factor.kind) else none

def groundSource (code : CodeBlock) (addressing : Addressing)
    (ctx : Instrument.Context) (factors : List PFactorS) : Option (List GroundFactor) :=
  factors.mapM (groundSourceFactor code addressing ctx)

def ordinaryFactors (qubit : FormalRV.Shor.Program.GateLang.GExpr) : List PFactorS :=
  [{ qubit := qubit, kind := .z, reg := .q }]

def finalPair (environment : Environment) (protocol : Protocol) : TargetExecution.Pair :=
  let output := protocol.merged.mout.at environment
  (output.2 - 2, output.2)

def RotationValid (code : CodeBlock) (ctx : Instrument.Context) (negative : Bool)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr)
    (r : TargetExecution.Rotation) : Prop :=
  r.negative = negative ∧ r.exponent = ctx.index exponent ∧ r.magic = ctx.index magic ∧
    BandRelocation.Relocated (ctx.index ancLo, ctx.index ancHi) r.ancilla ∧
    BandRelocation.Relocated (ctx.index bitLo, ctx.index bitHi) r.records ∧ r.rounds = code.d ∧
    0 < r.rounds ∧ r.ancilla.1 ≤ r.ancilla.2 ∧ r.records.1 ≤ r.records.2 ∧
    r.factors ≠ [] ∧ r.factors.Pairwise factorsCommute

instance (code : CodeBlock) (ctx : Instrument.Context) (negative : Bool)
    (exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr)
    (r : TargetExecution.Rotation) :
    Decidable (RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi r) := by
  unfold RotationValid
  infer_instance

/-- Local evidence exposed to the quantum proof. Every source context is independent of the
environment carried by the actual target action. Records always bind the newest source writer. -/
inductive Atom (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing) :
    Records → SourceExecution.Action → TargetExecution.Action → Records → Prop where
  | meas {before : Records} {ctx : Instrument.Context}
      {qubit destination : FormalRV.Shor.Program.GateLang.GExpr}
      {environment : Environment} {protocol : Protocol}
      (hprotocol : protocol.check code decls environment = true)
      (hfactors : groundSource code addressing ctx (ordinaryFactors qubit) =
        some (groundTarget environment protocol.target))
      (hfresh : finalPair environment protocol ∉ before.used) :
      Atom code decls addressing before (.leaf ctx (.meas qubit destination))
        (.measurement environment protocol)
        (before.bind .c (ctx.index destination) (finalPair environment protocol))
  | measP {before : Records} {ctx : Instrument.Context} {factors : List PFactorS}
      {destination : CSite} {environment : Environment} {protocol : Protocol}
      (hprotocol : protocol.check code decls environment = true)
      (hfactors : groundSource code addressing ctx factors =
        some (groundTarget environment protocol.target))
      (hfresh : finalPair environment protocol ∉ before.used) :
      Atom code decls addressing before (.leaf ctx (.measP factors destination))
        (.measurement environment protocol)
        (before.bind destination.reg (ctx.index destination.idx) (finalPair environment protocol))
  | rotation {before : Records} {ctx : Instrument.Context} {negative : Bool}
      {factors : List PFactorS}
      {exponent magic ancLo ancHi bitLo bitHi : FormalRV.Shor.Program.GateLang.GExpr}
      {request : TargetExecution.Rotation}
      (hfactors : groundSource code addressing ctx factors = some request.factors)
      (hmetadata : RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi request) :
      Atom code decls addressing before
        (.leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi))
        (.rotation request) before
  | frame {before : Records} {ctx : Instrument.Context} {factors : List PFactorS}
      {target : List GroundFactor}
      (hfactors : groundSource code addressing ctx factors = some target) :
      Atom code decls addressing before (.leaf ctx (.frameP factors)) (.frame target) before
  | conditional {before : Records} {guardContext : Instrument.Context} {site : CSite}
      {frameContext : Instrument.Context} {factors : List PFactorS}
      {pair : TargetExecution.Pair} {target : List GroundFactor}
      (hselector : before.lookup site.reg (guardContext.index site.idx) = some pair)
      (hfactors : groundSource code addressing frameContext factors = some target) :
      Atom code decls addressing before
        (.guard guardContext site (.leaf frameContext (.frameP factors)))
        (.conditional pair target) before

/-- A successful local match includes its proof, so certification needs no second recognizer. -/
def checkAtom (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (target : TargetExecution.Action) :
    Option { after : Records // Atom code decls addressing before source target after } :=
  match source, target with
  | .leaf ctx (.meas qubit _destination), .measurement environment protocol =>
      if hp : protocol.check code decls environment = true then
        if hf : groundSource code addressing ctx (ordinaryFactors qubit) =
            some (groundTarget environment protocol.target) then
          if hr : finalPair environment protocol ∉ before.used then
            some ⟨_, .meas hp hf hr⟩
          else none
        else none
      else none
  | .leaf ctx (.measP factors _destination), .measurement environment protocol =>
      if hp : protocol.check code decls environment = true then
        if hf : groundSource code addressing ctx factors =
            some (groundTarget environment protocol.target) then
          if hr : finalPair environment protocol ∉ before.used then
            some ⟨_, .measP hp hf hr⟩
          else none
        else none
      else none
  | .leaf ctx (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi),
      .rotation request =>
      if hf : groundSource code addressing ctx factors = some request.factors then
        if hm : RotationValid code ctx negative exponent magic ancLo ancHi bitLo bitHi request then
          some ⟨_, .rotation hf hm⟩
        else none
      else none
  | .leaf ctx (.frameP factors), .frame target =>
      if hf : groundSource code addressing ctx factors = some target then
        some ⟨_, .frame hf⟩
      else none
  | .guard guardContext site (.leaf frameContext (.frameP factors)), .conditional pair target =>
      if hs : before.lookup site.reg (guardContext.index site.idx) = some pair then
        if hf : groundSource code addressing frameContext factors = some target then
          some ⟨_, .conditional hs hf⟩
        else none
      else none
  | _, _ => none

def matchAtom (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (target : TargetExecution.Action) :
    Option Records :=
  (checkAtom code decls addressing before source target).map Subtype.val

theorem matchAtom_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (addressing : Addressing)
    (before after : Records) (source : SourceExecution.Action) (target : TargetExecution.Action)
    (h : matchAtom code decls addressing before source target = some after) :
    Atom code decls addressing before source target after := by
  unfold matchAtom at h
  cases hcheck : checkAtom code decls addressing before source target with
  | none => simp [hcheck] at h
  | some checked =>
      simp only [hcheck, Option.map_some, Option.some.injEq] at h
      exact h ▸ checked.property

/-- Exact prefix coverage, together with the derivation that interprets the consumed prefix. -/
structure Prefix (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (input : List TargetExecution.Action) where
  after : Records
  consumed : List TargetExecution.Action
  rest : List TargetExecution.Action
  coverage : input = consumed ++ rest
  derivation : Derivation (Atom code decls addressing) before source consumed after

def certify (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (input : List TargetExecution.Action) :
    Option (Prefix code decls addressing before source input) :=
  match source with
  | .skip => some ⟨before, [], input, rfl, .skip before⟩
  | .seq first second => do
      let left ← certify code decls addressing before first input
      let right ← certify code decls addressing left.after second left.rest
      return {
        after := right.after
        consumed := left.consumed ++ right.consumed
        rest := right.rest
        coverage := left.coverage.trans
          ((congrArg (List.append left.consumed) right.coverage).trans
            (List.append_assoc left.consumed right.consumed right.rest).symm)
        derivation := .seq left.derivation right.derivation }
  | source => match input with
      | [] => none
      | target :: rest => do
          let checked ← checkAtom code decls addressing before source target
          return ⟨checked.val, [target], rest, rfl, .leaf checked.property⟩

/-- Whole coverage refuses every unmatched target suffix. -/
def certifyAll (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (input : List TargetExecution.Action) :
    Option { after : Records // Derivation (Atom code decls addressing) before source input
    after } := do
  let covered ← certify code decls addressing before source input
  if hempty : covered.rest = [] then
    let hcoverage : input = covered.consumed :=
      covered.coverage.trans (by simp only [hempty, List.append_nil])
    return ⟨covered.after, Eq.mpr
      (congrArg (fun instructions ↦
        Derivation (Atom code decls addressing) before source instructions covered.after) hcoverage)
      covered.derivation⟩
  else none

def check (code : CodeBlock) (decls : List (String × String × Nat)) (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (input : List TargetExecution.Action) :
    Bool :=
  (certifyAll code decls addressing before source input).isSome

theorem check_sound (code : CodeBlock) (decls : List (String × String × Nat))
    (addressing : Addressing)
    (before : Records) (source : SourceExecution.Action) (input : List TargetExecution.Action)
    (h : check code decls addressing before source input = true) :
    ∃ after, Derivation (Atom code decls addressing) before source input after := by
  unfold check at h
  cases hchecked : certifyAll code decls addressing before source input with
  | none => simp [hchecked] at h
  | some result => exact ⟨result.val, result.property⟩

#verify_clean matchAtom_sound
#verify_clean Prefix.coverage
#verify_clean Prefix.derivation
#verify_clean check_sound

end FormalRV.Compile.ExecutionMatch
