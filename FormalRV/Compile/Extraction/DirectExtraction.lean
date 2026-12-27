import FormalRV.Compile.Extraction.ScheduledExtraction
import FormalRV.Compile.Code.CodeInterpretation

/-!
# Validation of direct single-block CSS extraction followed by decode

This module validates the complete input and output of a direct single-block CSS extraction followed by
decode (`Request`, `read`, `check`). It binds the executable QEC source, the declared code, every extraction
round and the exact decoder records to the entire supplied system trace (`checked_input`,
`every_round_measures_input`, `checked_decoder_after`, `decoder_records`). It proves per-check observables,
not a full noisy channel or correctness of every Rules2 branch. Resource admission must concern this same
trace.
-/

namespace FormalRV.Compile.DirectExtraction
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax (File CodeBlock Band ExtractSite)
open SystemExtraction
set_option autoImplicit false

structure Request where
  rounds : IdxExpr
  site : ExtractSite
  decodeRounds : IdxExpr
  decodeBand : Band
  deriving DecidableEq, Repr

def Request.instructions (request : Request) : List FormalRV.QParamQEC.Syntax.Prog :=
  [.stmt (.extract request.rounds (some request.site)),
    .stmt (.decode request.decodeRounds (some (.cSyn, request.decodeBand)))]

def read (source : File) : Option Request := match source.body.spine with
  | [.stmt (.extract rounds (some site)), .stmt (.decode decodeRounds (some (.cSyn, band)))] =>
      some ⟨rounds, site, decodeRounds, band⟩
  | _ => none

theorem read_exact {source : File} {request : Request} (accepted : read source = some request) :
    source.body.spine = request.instructions := by
  unfold read at accepted
  split at accepted
  · cases Option.some.inj accepted
    assumption
  · contradiction

def count (code : FormalRV.QEC.CSSCode) : Nat := code.hx.length + code.hz.length

def binding (source : File) (declared : CodeBlock) (code : FormalRV.QEC.CSSCode)
    (env : String → Nat) (request : Request) : Prop :=
  source.codes = [declared] ∧ CodeInterpretation.checkCode declared = true ∧
  source.progFormals = [.fam declared.name (.lit 1) "LogicData"] ∧
  source.progQ = some (.lit 1) ∧ declared.n = code.n ∧
  (CodeInterpretation.interpretCode declared).map (fun c ↦ c.checks) = some code.toStabilizers ∧
  code.well_shaped = true ∧ 0 < count code ∧ 0 < request.rounds.eval env ∧
  request.site.eblk = ⟨"LogicData", .lit 0, .lit 0⟩ ∧ request.site.eblocks = 1 ∧
  request.site.eparents = some [⟨"LogicData", .lit 0, .lit 0, .z, 0⟩] ∧
  request.decodeRounds.eval env = request.rounds.eval env ∧
  request.decodeBand = request.site.edst ∧
  request.site.edst.hi.eval env = request.site.edst.lo.eval env +
    request.rounds.eval env * count code ∧
  ∃ anc ∈ request.site.eanc, anc.hi.eval env = anc.lo.eval env +
    request.rounds.eval env * count code ∧
    ∃ width ∈ source.progAnc, anc.hi.eval env ≤ width.eval env

instance (source : File) (declared : CodeBlock) (code : FormalRV.QEC.CSSCode)
    (env : String → Nat) (request : Request) :
    Decidable (binding source declared code env request) :=
  inferInstanceAs (Decidable (_ ∧ _))

def placement (env : String → Nat) (code : FormalRV.QEC.CSSCode) (request : Request)
    (j : Nat) : Placement :=
  ⟨0, (request.site.eanc.map (fun band ↦ band.lo.eval env)).getD 0 + j * count code,
    request.site.edst.lo.eval env + j * count code⟩

def decoderRounds (env : String → Nat) (decoder : SysOp) : Option Nat :=
  match decoder.kind with
  | .decodeSyndrome rounds => some (rounds.eval env)
  | .decodeSyndromeInput rounds input =>
      if 0 < input.eval env then some (rounds.eval env) else none
  | _ => none

def decoderMatches (env : String → Nat) (request : Request) (decoder : SysOp) : Bool :=
  (decoderRounds env decoder).any fun rounds ↦
      decide (rounds = request.rounds.eval env) &&
      !decoder.adaptive && decoder.qubits.isEmpty && decoder.work.isEmpty &&
      decoder.consumes.isEmpty && decoder.writes.isEmpty && Protocol.bandsValid env decoder.reads &&
      decide (Protocol.recordKeys env decoder.reads =
        (List.range (request.site.edst.hi.eval env - request.site.edst.lo.eval env)).map
          (fun i ↦ (CReg.syndrome, request.site.edst.lo.eval env + i)))

theorem decoder_records {env : String → Nat} {request : Request} {decoder : SysOp}
    (accepted : decoderMatches env request decoder = true) :
    Protocol.recordKeys env decoder.reads =
      (List.range (request.site.edst.hi.eval env - request.site.edst.lo.eval env)).map
        (fun i ↦ (CReg.syndrome, request.site.edst.lo.eval env + i)) := by
  cases found : decoderRounds env decoder with
  | none => simp [decoderMatches, found] at accepted
  | some rounds =>
      simp only [decoderMatches, found, Option.any_some, Bool.and_eq_true,
        decide_eq_true_eq] at accepted
      exact accepted.2

#verify_clean decoder_records

theorem decoder_writes {env : String → Nat} {request : Request} {decoder : SysOp}
    (accepted : decoderMatches env request decoder = true) : decoder.writes = [] := by
  cases found : decoderRounds env decoder with
  | none => simp [decoderMatches, found] at accepted
  | some rounds =>
      simp only [decoderMatches, found, Option.any_some, Bool.and_eq_true] at accepted
      simpa using! accepted.1.1.2

#verify_clean decoder_writes

def check (source : File) (declared : CodeBlock) (code : FormalRV.QEC.CSSCode)
    (timing : SysParams) (env : String → Nat) (parts : List (List SysOp))
    (decoder : SysOp) (ops : List SysOp) : Bool :=
  match read source with
  | none => false
  | some request =>
      decide (binding source declared code env request) &&
      decide (parts.length = request.rounds.eval env) &&
      decide (ops = parts.flatten ++ [decoder]) && decoderMatches env request decoder &&
      parts.flatten.all (fun op ↦ decide
        (op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ decoder.startAt.toNs env)) &&
      (List.range parts.length).all (fun j ↦
        ScheduledExtraction.check code env (placement env code request j) (parts[j]?.getD []))

theorem checked_input {source : File} {declared : CodeBlock} {code : FormalRV.QEC.CSSCode}
    {timing : SysParams} {env : String → Nat} {parts : List (List SysOp)}
    {decoder : SysOp} {ops : List SysOp}
    (accepted : check source declared code timing env parts decoder ops = true) :
    ∃ request, source.body.spine = request.instructions ∧ binding source declared code env request ∧
      parts.length = request.rounds.eval env ∧ ops = parts.flatten ++ [decoder] ∧
      decoderMatches env request decoder = true ∧
      ∀ j ∈ List.range parts.length,
        ScheduledExtraction.check code env (placement env code request j) (parts[j]?.getD []) =
          true := by
  cases found : read source with
  | none => simp [check, found] at accepted
  | some request =>
      simp only [check, found, Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact ⟨request, read_exact found, accepted.1.1.1.1.1, accepted.1.1.1.1.2,
        accepted.1.1.1.2, accepted.1.1.2, List.all_eq_true.mp accepted.2⟩

theorem every_round_measures_input {source : File} {declared : CodeBlock}
    {code : FormalRV.QEC.CSSCode} {timing : SysParams} {env : String → Nat}
    {parts : List (List SysOp)} {decoder : SysOp} {ops : List SysOp}
    (accepted : check source declared code timing env parts decoder ops = true) :
    ∃ request, source.body.spine = request.instructions ∧
      parts.length = request.rounds.eval env ∧ ops = parts.flatten ++ [decoder] ∧
      ∀ j ∈ List.range parts.length,
        (CodeInterpretation.interpretCode declared).map (fun c ↦ c.checks) =
          some (FormalRV.QEC.Circuit.Round.measuredDataObs
            (code.n + code.hx.length + code.hz.length) code.n
            ((decodeRound env code.n (placement env code request j)
              (ScheduledExtraction.executionOrder env (parts[j]?.getD []))).getD [])) := by
  obtain ⟨request, sourceEq, bound, length, complete, decoded, rounds⟩ := checked_input accepted
  rcases bound with ⟨_, _, _, _, _, interpreted, shape, _⟩
  refine ⟨request, sourceEq, length, complete, ?_⟩
  intro j member
  rw [ScheduledExtraction.execution_measures_code (rounds j member) shape]
  exact interpreted

theorem checked_decoder_after {source : File} {declared : CodeBlock}
    {code : FormalRV.QEC.CSSCode} {timing : SysParams} {env : String → Nat}
    {parts : List (List SysOp)} {decoder : SysOp} {ops : List SysOp}
    (accepted : check source declared code timing env parts decoder ops = true) :
    ∀ op ∈ parts.flatten,
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ decoder.startAt.toNs env := by
  cases found : read source with
  | none => simp [check, found] at accepted
  | some request =>
      simp only [check, found, Bool.and_eq_true, decide_eq_true_eq] at accepted
      simpa only [List.all_eq_true, decide_eq_true_eq] using! accepted.1.2

#verify_clean read_exact
#verify_clean checked_input
#verify_clean every_round_measures_input
#verify_clean checked_decoder_after
end FormalRV.Compile.DirectExtraction
