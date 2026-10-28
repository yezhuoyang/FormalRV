import FormalRV.Compile.Extraction.DirectExtraction
import FormalRV.Compile.System.Protocol.SystemSurgeryQuantum

/-!
# Source-linked direct extraction for signed and non-CSS rows

This module links direct extraction for signed and non-CSS stabilizer rows to its source (`layout`,
`expected`, `binding`, `check`). It reuses the surgery token/word recognizer and its complete ordered
measurement instrument (`checked`, `aligned`, `checked_branch`). The physical service implementation and
noise correction remain separate machine contracts.
-/

namespace FormalRV.Compile.SignedExtraction
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax (File CodeBlock CodeOper)
open FormalRV.Framework.PauliSem
open SystemSurgery SystemSurgeryQuantum
set_option autoImplicit false

def layout : SystemSurgery.Layout := ⟨0, 0, 0, 0, 0, 0⟩

def expected (code : CodeBlock) (rounds : Nat) : List PauliString :=
  ((List.replicate rounds code.stabs).flatten).map (CodeInterpretation.denseOper code.n)

def binding (source : File) (code : CodeBlock) (env : String → Nat)
    (request : DirectExtraction.Request) : Prop :=
  source.codes = [code] ∧ CodeInterpretation.checkCode code = true ∧
  source.progFormals = [.fam code.name (.lit 1) "LogicData"] ∧
  source.progQ = some (.lit 1) ∧ 0 < code.stabs.length ∧ 0 < request.rounds.eval env ∧
  request.site.eblk = ⟨"LogicData", .lit 0, .lit 0⟩ ∧ request.site.eblocks = 1 ∧
  request.site.eparents = some [⟨"LogicData", .lit 0, .lit 0, .z, 0⟩] ∧
  request.decodeRounds.eval env = request.rounds.eval env ∧
  request.decodeBand = request.site.edst ∧
  request.site.edst.hi.eval env = request.site.edst.lo.eval env +
    request.rounds.eval env * code.stabs.length ∧
  ∃ anc ∈ request.site.eanc, anc.hi.eval env = anc.lo.eval env +
    request.rounds.eval env * code.stabs.length ∧
    ∃ width ∈ source.progAnc, anc.hi.eval env ≤ width.eval env

instance (source : File) (code : CodeBlock) (env : String → Nat)
    (request : DirectExtraction.Request) : Decidable (binding source code env request) :=
  inferInstanceAs (Decidable (_ ∧ _))

def check (source : File) (code : CodeBlock) (timing : SysParams) (env : String → Nat)
    (dataOps : List SysOp) (decoder : SysOp) (ops : List SysOp) : Bool :=
  match DirectExtraction.read source with
  | none => false
  | some request =>
    match decodeChecks env (request.rounds.eval env * code.stabs.length)
        (ScheduledExtraction.executionOrder env dataOps) with
    | none => false
    | some checks =>
      decide (binding source code env request) && decide (ops = dataOps ++ [decoder]) &&
      DirectExtraction.decoderMatches env request decoder &&
      dataOps.all (fun op ↦ decide
        (op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ decoder.startAt.toNs env)) &&
      decide (checks.map (fun c ↦ c.observable code.n layout false) =
        (expected code (request.rounds.eval env)).map some) &&
      decide (checks.map Check.ancilla = ancillaRange
        ((request.site.eanc.map (fun band ↦ band.lo.eval env)).getD 0)
        (request.rounds.eval env * code.stabs.length)) &&
      decide (checks.map Check.result = recordRange .syndrome (request.site.edst.lo.eval env)
        (request.rounds.eval env * code.stabs.length))

theorem checked {source : File} {code : CodeBlock} {timing : SysParams} {env : String → Nat}
    {dataOps : List SysOp} {decoder : SysOp} {ops : List SysOp}
    (accepted : check source code timing env dataOps decoder ops = true) :
    ∃ request checks,
      DirectExtraction.read source = some request ∧ binding source code env request ∧
      ops = dataOps ++ [decoder] ∧ DirectExtraction.decoderMatches env request decoder = true ∧
      decodeChecks env (request.rounds.eval env * code.stabs.length)
        (ScheduledExtraction.executionOrder env dataOps) = some checks ∧
      checks.map (fun c ↦ c.observable code.n layout false) =
        (expected code (request.rounds.eval env)).map some := by
  cases sourceRead : DirectExtraction.read source with
  | none => simp [check, sourceRead] at accepted
  | some request =>
    cases parsed : decodeChecks env (request.rounds.eval env * code.stabs.length)
        (ScheduledExtraction.executionOrder env dataOps) with
    | none => simp [check, sourceRead, parsed] at accepted
    | some checks =>
        simp only [check, sourceRead, parsed, Bool.and_eq_true, decide_eq_true_eq] at accepted
        exact ⟨request, checks, rfl, accepted.1.1.1.1.1.1, accepted.1.1.1.1.1.2,
          accepted.1.1.1.1.2, parsed, accepted.1.1.2⟩

theorem aligned (code : CodeBlock) (checks : List Check) (rows : List CodeOper)
    (equal : checks.map (fun c ↦ c.observable code.n layout false) =
      (rows.map (CodeInterpretation.denseOper code.n)).map some) :
    List.Forall₂ (fun c p ↦ c.observable code.n layout false = some p ∧
      (p.phase = .plus ∨ p.phase = .minus)) checks
      (rows.map (CodeInterpretation.denseOper code.n)) := by
  induction checks generalizing rows with
  | nil => cases rows <;> simp_all
  | cons c cs ih =>
      cases rows with
      | nil => simp at equal
      | cons row rows =>
          simp only [List.map_cons, List.cons.injEq] at equal
          exact .cons ⟨equal.1, CodeInterpretation.denseOper_real code.n row⟩ (ih rows equal.2)

theorem checked_branch {source : File} {code : CodeBlock} {timing : SysParams}
    {env : String → Nat} {dataOps : List SysOp} {decoder : SysOp} {ops : List SysOp}
    (accepted : check source code timing env dataOps decoder ops = true) :
    ∃ (request : DirectExtraction.Request) (checks : List Check),
      source.body.spine = request.instructions ∧ ops = dataOps ++ [decoder] ∧
      decodeChecks env (request.rounds.eval env * code.stabs.length)
        (ScheduledExtraction.executionOrder env dataOps) = some checks ∧
      ∀ outcomes : List Bool, outcomes.length = checks.length → ∀ ρ : Density code.n,
        checksBranch code.n layout false checks outcomes ρ =
          some (((expected code (request.rounds.eval env)).zip outcomes).foldl
            (fun state pb ↦ FormalRV.QEC.Semantics.CanonicalSurgery.extractCheck
              (SignedPauliMatrix.signedMatrix code.n pb.1) state pb.2) ρ) := by
  obtain ⟨request, checks, sourceRead, bound, complete, decoderValid, parsed, equal⟩ :=
    checked accepted
  refine ⟨request, checks, DirectExtraction.read_exact sourceRead, complete, parsed, ?_⟩
  intro outcomes length ρ
  exact checksBranch_eq code.n layout false checks _ outcomes
    (aligned code checks _ equal) length ρ

#verify_clean checked
#verify_clean aligned
#verify_clean checked_branch
end FormalRV.Compile.SignedExtraction
