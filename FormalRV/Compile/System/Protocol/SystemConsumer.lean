import FormalRV.Compile.Validation.ValidatedAdaptive
import FormalRV.Compile.System.Protocol.SystemSurgery

/-!
A source-linked consumer boundary for one canonical measurement followed by one conditional
Pauli frame. Recognition of the QPPM/QEC unit is reused from `ValidatedAdaptive`. The actual
system frame is removed once, and every other instruction remains in the surgery recognizer.
The one read band denotes a single XOR; splitting it into two bands is refused.

Frame annotations denote a positive Pauli word. This bounded adapter refuses signed/non-real
frame representatives rather than silently dropping their phase. Decoder completion is checked
both against the matching full outcome decoder and against the actual incoming protocol state.
Whole-trace ownership, services and capacity still require the separate resource certificate.
-/

namespace FormalRV.Compile.SystemConsumer

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Framework.PauliSem FormalRV.QParamQEC.Syntax

def isFrame (op : SysOp) : Bool :=
  match op.kind with | .pauliFrameUpdate => true | _ => false

def withoutFrame (ops : List SysOp) : List SysOp := ops.filter fun op => !isFrame op
def beforeFrame (ops : List SysOp) : List SysOp := ops.takeWhile fun op => !isFrame op
def afterFrame (ops : List SysOp) : List SysOp := (ops.dropWhile fun op => !isFrame op).drop 1

/-- Guard observation preserves the actual grouping: one band is one XOR, while two bands
are not interchangeable with their flattened list of keys. -/
def selectedOutcome (rounds : Nat) (layout : SystemSurgery.Layout) (env : String → Nat)
    (frame : SysOp) (b : Bool) : Option Bool :=
  if frame.reads.length = 1 ∧
      Protocol.recordKeys env frame.reads = SystemSurgery.outcomePair rounds layout then
    some b else none

def pauliOfAxis : Nat → Option Pauli
  | 0 => some .X | 1 => some .Y | 2 => some .Z | _ => none

/-- Interpret actual annotated physical sites, including inclusive runs; no source support is
used to construct this word. Missing/invalid annotations and aliases are refused. -/
def frameWord (n base : Nat) (env : String → Nat) (op : SysOp) : Option PauliString := do
  let groups ← op.qubits.mapM fun site => do
    let axis ← site.pauli >>= pauliOfAxis
    return (Lifetimes.siteKeys env 1 site).map fun key => (key, axis)
  let axes := groups.flatten
  if Lifetimes.validSites env 1 op.qubits && Lifetimes.unique (axes.map Prod.fst) &&
      axes.all (fun (key, _) => key.1 == .data && base ≤ key.2 && key.2 < base + n) then
    return ⟨.plus, (List.range n).map fun i => (axes.lookup (.data, base + i)).getD .I⟩
  else none

/-- One addressed source logical frame on the same physical data block. -/
def selectedFrame (code : CodeBlock) (e : TranslationValidation.Environment)
    (layout : SystemSurgery.Layout) (target : ValidatedAdaptive.TargetUnit) :
    Option PauliString :=
  match target.frame with
  | [factor] =>
      if factor.lfam = "LogicData" ∧ layout.dataBase = e.eval factor.patch * code.n then
        CodeInterpretation.selectedLogical code factor.lkind (e.eval factor.logical)
      else none
  | _ => none

def matchingDecoder (P : SysParams) (code : CodeBlock) (layout : SystemSurgery.Layout)
    (env : String → Nat) (frame decoder : SysOp) : Bool :=
  match decoder.kind with
  | .decodeSyndrome rounds => rounds.eval env == code.d &&
      decide (Protocol.recordKeys env decoder.reads =
        SystemSurgery.recordRange .c layout.outcomeBase (2 * code.d)) &&
      Time.toNs env decoder.startAt + opHoldNsAt P env decoder.kind ≤
        Time.toNs env frame.startAt
  | _ => false

/-- Raw `c` readiness alone is insufficient: every actual frame input has completed decoding. -/
def inputsDecoded (P : SysParams) (env : String → Nat) (ops : List SysOp)
    (frame : SysOp) : Bool :=
  match Protocol.run P env (beforeFrame ops) (Protocol.initial []) with
  | none => false
  | some state => (Protocol.recordKeys env frame.reads).all
      (Protocol.frameReady state (Time.toNs env frame.startAt))

/-- The local obligations exposed by acceptance. A frame cannot hide output writes, workspace,
consumption, another adaptive mode, another parity group, or following quantum instructions. -/
def FrameMatch (P : SysParams) (code : CodeBlock) (layout : SystemSurgery.Layout)
    (env : String → Nat) (ops : List SysOp) (frame : SysOp) (logical : PauliString) : Prop :=
  frame.kind = .pauliFrameUpdate ∧ frame.adaptive = false ∧
  frame.writes.isEmpty = true ∧ frame.work.isEmpty = true ∧ frame.consumes.isEmpty = true ∧
  frame.reads.length = 1 ∧
  Protocol.recordKeys env frame.reads = SystemSurgery.outcomePair code.d layout ∧
  frameWord code.n layout.dataBase env frame = some logical ∧
  (beforeFrame ops).any (matchingDecoder P code layout env frame) = true ∧
  inputsDecoded P env ops frame = true ∧
  (beforeFrame ops).all (fun op => Time.toNs env op.startAt + opHoldNsAt P env op.kind ≤
    Time.toNs env frame.startAt) = true ∧
  (afterFrame ops).all (fun op => (SystemSurgery.tokenOf env op).any
    SystemSurgery.Token.neutral) = true

instance (P : SysParams) (code : CodeBlock) (layout : SystemSurgery.Layout)
    (env : String → Nat) (ops : List SysOp) (frame : SysOp) (logical : PauliString) :
    Decidable (FrameMatch P code layout env ops frame logical) := by
  unfold FrameMatch
  infer_instance

theorem selectedOutcome_of_match {P : SysParams} {code : CodeBlock}
    {layout : SystemSurgery.Layout} {env : String → Nat} {ops : List SysOp}
    {frame : SysOp} {logical : PauliString}
    (matched : FrameMatch P code layout env ops frame logical) (b : Bool) :
    selectedOutcome code.d layout env frame b = some b := by
  exact if_pos ⟨matched.2.2.2.2.2.1, matched.2.2.2.2.2.2.1⟩

def check (P : SysParams) (code : CodeBlock) (decls : List (String × String × Nat))
    (e : TranslationValidation.Environment) (source : FormalRV.QParamPPM.QParamPPMAST)
    (target : Prog) (layout : SystemSurgery.Layout) (env : String → Nat)
    (ops : List SysOp) : Bool :=
  ValidatedAdaptive.checkAdaptive code decls e source target &&
  match ValidatedAdaptive.readTarget target, ops.filter isFrame with
  | some unit, [frame] => match selectedFrame code e layout unit with
    | some logical =>
        SystemSurgery.check code decls e unit.protocol layout env (withoutFrame ops) &&
        decide (FrameMatch P code layout env ops frame logical)
    | none => false
  | _, _ => false

/-- No replacement frame or selector is synthesized by this certificate. The source and target
recognizers, unique actual frame, signed source representative, and retained trace are explicit. -/
def Accepted (P : SysParams) (code : CodeBlock) (decls : List (String × String × Nat))
    (e : TranslationValidation.Environment) (source : FormalRV.QParamPPM.QParamPPMAST)
    (target : Prog) (layout : SystemSurgery.Layout) (env : String → Nat)
    (ops : List SysOp) : Prop :=
  ValidatedAdaptive.checkAdaptive code decls e source target = true ∧
  ∃ unit frame logical, ValidatedAdaptive.readTarget target = some unit ∧
    ops.filter isFrame = [frame] ∧ selectedFrame code e layout unit = some logical ∧
    SystemSurgery.check code decls e unit.protocol layout env (withoutFrame ops) = true ∧
    FrameMatch P code layout env ops frame logical

theorem check_sound {P : SysParams} {code : CodeBlock}
    {decls : List (String × String × Nat)} {e : TranslationValidation.Environment}
    {source : FormalRV.QParamPPM.QParamPPMAST} {target : Prog}
    {layout : SystemSurgery.Layout} {env : String → Nat} {ops : List SysOp}
    (accepted : check P code decls e source target layout env ops = true) :
    Accepted P code decls e source target layout env ops := by
  simp only [check, Bool.and_eq_true] at accepted
  refine ⟨accepted.1, ?_⟩
  have h := accepted.2
  split at h
  next unit frame ht hf =>
    cases hl : selectedFrame code e layout unit with
    | none => simp [hl] at h
    | some logical =>
        simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨unit, frame, logical, ht, hf, hl, h.1, h.2⟩
  · contradiction

#verify_clean check_sound
#verify_clean selectedOutcome_of_match

end FormalRV.Compile.SystemConsumer
