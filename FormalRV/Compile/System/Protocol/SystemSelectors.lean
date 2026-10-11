import FormalRV.QParamSpecSys.Instrument.SystemInstrument
import FormalRV.QParamSpecSys.Core.RangeEncoding
import FormalRV.QParamQEC.Syntax

/-! Source-linked parity groups at the QEC/System boundary. A half-open source band becomes an
inclusive system band without inventing a bit at zero length. Acceptance compares lists of
groups, not flattened record sets. Seam selectors are resolved from an explicit entry context.
This proves selector transport; body lowering, record readiness and resource costs are separate. -/

namespace FormalRV.Compile.SystemSelectors

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.System.SysProg FormalRV.QParamSpecSys

abbrev SourceReg := FormalRV.QParamQEC.Syntax.CReg
abbrev SourceBand := FormalRV.QParamQEC.Syntax.Band
abbrev Selector := FormalRV.QParamQEC.Syntax.CSel

def register : SourceReg → CReg
  | .cRec => .c
  | .cSyn => .syndrome

/-- The raw arithmetic used by OCaml `band_endpoints`, before value-preserving simplification.
The one added to the lower endpoint is present only for an empty band. -/
def encode (reg : CReg) (base count : IdxExpr) : RecordBand :=
  ⟨.add base (.sub (.lit 1) count), .sub (.add base count) (.lit 1), reg⟩

def rangeKeys (reg : CReg) (base count : Nat) : List Protocol.RecordKey :=
  (List.range count).map (fun i ↦ (reg, base + i))

theorem encode_keys (env : String → Nat) (reg : CReg) (base count : IdxExpr) :
    Protocol.bandKeys env (encode reg base count) =
      rangeKeys reg (base.eval env) (count.eval env) := by
  exact RangeEncoding.keys reg (base.eval env) (count.eval env)

def sourceKeys (env : String → Nat) (reg : SourceReg) (band : SourceBand) :
    List Protocol.RecordKey :=
  rangeKeys (register reg) (band.lo.eval env) (band.hi.eval env - band.lo.eval env)

def lowerBits (reg : SourceReg) (band : SourceBand) : RecordBand :=
  encode (register reg) band.lo (.sub band.hi band.lo)

theorem lowerBits_keys (env : String → Nat) (reg : SourceReg) (band : SourceBand) :
    Protocol.bandKeys env (lowerBits reg band) = sourceKeys env reg band :=
  encode_keys env (register reg) band.lo (.sub band.hi band.lo)

def expectedGroups (env : String → Nat) (seam : Option RecordBand) :
    List Selector → Option (List (List Protocol.RecordKey))
  | [] => some []
  | .bits reg band _ :: rest =>
      (expectedGroups env seam rest).map (sourceKeys env reg band :: ·)
  | .seam :: rest => do
      let selected ← seam
      let tail ← expectedGroups env seam rest
      return Protocol.bandKeys env selected :: tail
  | .src _ _ :: _ => none
  | .not _ :: _ => none

def lower (seam : Option RecordBand) : List Selector → Option (List RecordBand)
  | [] => some []
  | .bits reg band _ :: rest => (lower seam rest).map (lowerBits reg band :: ·)
  | .seam :: rest => do
      let selected ← seam
      let tail ← lower seam rest
      return selected :: tail
  | .src _ _ :: _ => none
  | .not _ :: _ => none

theorem lower_groups (env : String → Nat) (seam : Option RecordBand) (selectors : List Selector) :
    (lower seam selectors).map (List.map (Protocol.bandKeys env)) =
      expectedGroups env seam selectors := by
  induction selectors with
  | nil => rfl
  | cons selector rest ih =>
    cases selector with
    | bits reg band depth =>
      simp only [lower, expectedGroups, Option.map_map, Function.comp_def, List.map_cons,
        lowerBits_keys, ← ih]
    | seam =>
      cases seam <;> simp [lower, expectedGroups, Option.bind, Option.map, ← ih]
      cases lower (some _) rest <;> rfl
    | src _ _ => rfl
    | not _ => rfl

def check (env : String → Nat) (seam : Option RecordBand) (source : List Selector)
    (actual : List RecordBand) : Bool :=
  expectedGroups env seam source == some (actual.map (Protocol.bandKeys env))

def observed (records : RecordChannelSchedule.Records) (groups : List (List Protocol.RecordKey)) :
    Bool :=
  groups.all (fun keys ↦ keys.foldl
    (fun bit key ↦ Bool.xor bit (RecordChannelSchedule.read records key)) false)

/-- Acceptance fixes each actual parity group, including order and register namespace. -/
theorem check_sound (env : String → Nat) (seam : Option RecordBand) (source : List Selector)
    (actual : List RecordBand) (accepted : check env seam source actual = true) :
    expectedGroups env seam source = some (actual.map (Protocol.bandKeys env)) := by
  exact beq_iff_eq.mp accepted

/-- The predicate executed by SystemInstrument is exactly the source-declared grouped parity. -/
theorem checked_predicate (env : String → Nat) (seam : Option RecordBand)
    (source : List Selector) (actual : List RecordBand) (groups : List (List Protocol.RecordKey))
    (accepted : check env seam source actual = true)
    (resolved : expectedGroups env seam source = some groups)
    (records : RecordChannelSchedule.Records) :
    SystemInstrument.selected env actual records = observed records groups := by
  have same := Option.some.inj (resolved.symm.trans (check_sound env seam source actual accepted))
  rw [same]
  simp only [SystemInstrument.selected, observed, List.all_map]
  rfl

theorem lower_checked (env : String → Nat) (seam : Option RecordBand)
    (source : List Selector) (actual : List RecordBand)
    (lowered : lower seam source = some actual) :
    check env seam source actual = true := by
  have groups := lower_groups env seam source
  rw [lowered] at groups
  exact beq_iff_eq.mpr groups.symm

/-- The real target guard executes its entire body under the source predicate, sampled once.
This boundary can be composed with a separate local proof of the lowered body. -/
theorem checked_guard (env : String → Nat) (seam : Option RecordBand)
    (source : List Selector) (actual : List RecordBand) (groups : List (List Protocol.RecordKey))
    (accepted : check env seam source actual = true)
    (resolved : expectedGroups env seam source = some groups)
    (leaf : SystemInstrument.Leaf α) (calls : SystemInstrument.Calls α)
    (offset : Nat) (body : SysProg) (state : FormalRV.QParamPPM.Instrument.State α) :
    SystemInstrument.run leaf calls env offset (.guard actual body) state =
      if observed state.records groups then SystemInstrument.run leaf calls env offset body state
      else .ok [state] := by
  simp only [SystemInstrument.run,
    checked_predicate env seam source actual groups accepted resolved state.records,
    FormalRV.QParamPPM.Instrument.pureStep]

#verify_clean encode_keys
#verify_clean lowerBits_keys
#verify_clean lower_groups
#verify_clean check_sound
#verify_clean checked_predicate
#verify_clean lower_checked
#verify_clean checked_guard

end FormalRV.Compile.SystemSelectors
