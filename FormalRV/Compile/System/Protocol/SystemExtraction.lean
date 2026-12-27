import FormalRV.QEC.Circuit.CircuitSemantics
import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
# Translation validation of physical syndrome-extraction blocks

This module validates actual physical system extraction blocks against the existing CSS circuit.
`tokenOf` retains the physical preparation, ordered CNOT operands, measurement basis, and syndrome
destination of every input instruction, and refuses unsupported opcodes and side effects
(`noSideEffects`, `resultAt`). Candidate parsing is followed by an independent exact token-spine check
in `decodeRound`, so no instruction can disappear through successful recognition (`tokenize_forall₂`,
`decodeRound_tokens`, `decodeRound_exact_ops`). `checkRound` then compares the independently decoded
round to the code's existing `CSSCode.extractionRound` (`checked_round_eq`, `checked_round_exact_ops`)
and reuses its established per-check Heisenberg theorem.

## Normalization contract and scope

A fresh `requestAncilla` resets its carrier to |0>, and an immediately following H prepares |+>. Route
and release services preserve the data's quantum state. This file checks that the actual instruction
list has precisely those shapes; it does not introduce or prove a system-level density-matrix semantics
for these service contracts. Timing, ownership and readiness must be supplied by the resource
certificate for the same trace. The result is a list of per-check observables, not a full-round channel
theorem, decoder correctness, or fault tolerance.

The supported `Placement` is one physical data-register block plus syndrome ancillas in the distinct
ancilla register. Register-role reconstruction through retained calls is outside this boundary.
-/

namespace FormalRV.Compile.SystemExtraction

open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QEC.Circuit
open FormalRV.QParamSpecSys

structure Placement where
  dataBase : Nat := 0
  ancillaBase : Nat := 0
  recordBase : Nat := 0
  deriving DecidableEq, Repr

/-- One token per actual instruction; only route/release tokens are quantum-neutral services. -/
inductive Token where
  | reset (anc : Nat)
  | hadamard (anc : Nat)
  | route (sites : List Nat)
  | cnot (control target : Nat)
  | measure (basis : MeasBasis) (anc result : Nat)
  | release (anc : Nat)
  deriving DecidableEq, Repr

/-- Embed register identities into the existing data-first physical circuit layout. -/
def localKey (width : Nat) (placement : Placement) : Lifetimes.Key → Option Nat
  | (.data, i) =>
      if placement.dataBase ≤ i && i < placement.dataBase + width then
        some (i - placement.dataBase) else none
  | (.anc, i) =>
      if placement.ancillaBase ≤ i then some (width + i - placement.ancillaBase) else none
  | _ => none

/-- Extraction has no hidden control, workspace, destruction, or Pauli annotations. -/
def noSideEffects (o : SysOp) : Bool :=
  !o.adaptive && o.reads.isEmpty && o.work.isEmpty && o.consumes.isEmpty &&
    o.qubits.all (fun q ↦ q.pauli.isNone)

/-- A check writes exactly one explicitly named syndrome bit, never an algorithm output. -/
def resultAt (env : String → Nat) (placement : Placement) : List RecordBand → Option Nat
  | [b] =>
      if b.reg = .syndrome ∧ b.hi.eval env = b.base.eval env ∧
          placement.recordBase ≤ b.base.eval env then
        some (b.base.eval env - placement.recordBase) else none
  | _ => none

def tokenOf (env : String → Nat) (width : Nat) (placement : Placement) (o : SysOp) :
    Option Token := do
  if noSideEffects o then
    if !Lifetimes.validSites env 1 o.qubits then none else
    let sites ← (Lifetimes.keysOf env 1 o.qubits).mapM (localKey width placement)
    match o.kind, sites with
    | .requestAncilla count, [a] =>
        if count.eval env = 1 ∧ width ≤ a ∧ o.writes.isEmpty then some (.reset a) else none
    | .gate1q 0, [a] =>
        if width ≤ a ∧ o.writes.isEmpty then some (.hadamard a) else none
    | .route, sites => if o.writes.isEmpty then some (.route sites) else none
    | .gate2q 0, [control, target] =>
        if o.writes.isEmpty then some (.cnot control target) else none
    | .measure basis, [a] => do
        if width ≤ a then
          let basis ← match basis with | 0 => some MeasBasis.x | 1 => some .z | _ => none
          return .measure basis a (← resultAt env placement o.writes)
        else none
    | .releaseAncilla count, [a] =>
        if count.eval env = 1 ∧ width ≤ a ∧ o.writes.isEmpty then some (.release a) else none
    | _, _ => none
  else none

/-- No filtering: one refused input operation refuses the complete candidate extraction round. -/
def tokenize (env : String → Nat) (width : Nat) (placement : Placement) :
    List SysOp → Option (List Token)
  | [] => some []
  | o :: os => do return (← tokenOf env width placement o) :: (← tokenize env width placement os)

/-- The service-enriched syntax for the existing circuit block, including its exact record index. -/
def blockTokens (width : Nat) (block : CheckBlock) : List Token :=
  [.reset block.anc] ++
    (match block.basis with | .x => [.hadamard block.anc] | .z => []) ++
    [.route (block.anc :: block.supp)] ++
    (block.supp.map fun q ↦ match block.basis with
      | .x => .cnot block.anc q | .z => .cnot q block.anc) ++
    [.measure block.basis block.anc (block.anc - width), .release block.anc]

def roundTokens (width : Nat) (round : Round) : List Token :=
  round.flatMap (blockTokens width)

private def candidateFan (width : Nat) (basis : MeasBasis) (anc : Nat) :
    List Token → Option (List Nat × List Token)
  | .cnot control target :: rest => do
      let q ← match basis with
        | .x => if control = anc ∧ target < width then some target else none
        | .z => if target = anc ∧ control < width then some control else none
      let (tail, rest) ← candidateFan width basis anc rest
      return (q :: tail, rest)
  | .measure measuredBasis measuredAnc result :: .release releasedAnc :: rest =>
      if measuredBasis = basis ∧ measuredAnc = anc ∧ releasedAnc = anc ∧
          result + width = anc then some ([], rest) else none
  | _ => none

private def candidateBlock (width : Nat) : List Token → Option (CheckBlock × List Token)
  | .reset anc :: .hadamard hAnc :: .route sites :: rest => do
      if hAnc = anc then
        let (support, rest) ← candidateFan width .x anc rest
        if sites = anc :: support then some (⟨.x, anc, support⟩, rest) else none
      else none
  | .reset anc :: .route sites :: rest => do
      let (support, rest) ← candidateFan width .z anc rest
      if sites = anc :: support then some (⟨.z, anc, support⟩, rest) else none
  | _ => none

private def candidateRound (width : Nat) : Nat → List Token → Option Round
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, tokens => do
      let (block, rest) ← candidateBlock width tokens
      return block :: (← candidateRound width fuel rest)

/-- Independently decode the actual list, then verify exact coverage against the candidate round. -/
def decodeRound (env : String → Nat) (width : Nat) (placement : Placement)
    (ops : List SysOp) : Option Round := do
  let tokens ← tokenize env width placement ops
  let round ← candidateRound width tokens.length tokens
  if tokens = roundTokens width round then some round else none

/-- Acceptance binds the actual decoded circuit to the independently supplied code matrices. -/
def checkRound (code : FormalRV.QEC.CSSCode) (env : String → Nat) (placement : Placement)
    (ops : List SysOp) : Bool :=
  match decodeRound env code.n placement ops with
  | none => false
  | some round => decide (round = code.extractionRound)

theorem tokenOf_noSideEffects {env : String → Nat} {width : Nat} {placement : Placement}
    {o : SysOp} {token : Token} (h : tokenOf env width placement o = some token) :
    noSideEffects o = true := by
  unfold tokenOf at h
  split at h
  · assumption
  · contradiction

/-- Record normalization cannot relabel raw algorithm output as an extraction syndrome. -/
theorem resultAt_spec {env : String → Nat} {placement : Placement}
    {bands : List RecordBand} {result : Nat} (h : resultAt env placement bands = some result) :
    ∃ band, bands = [band] ∧ band.reg = .syndrome ∧
      band.hi.eval env = band.base.eval env ∧
        band.base.eval env = placement.recordBase + result := by
  cases bands with
  | nil => simp [resultAt] at h
  | cons band bands =>
      cases bands with
      | cons _ _ => simp [resultAt] at h
      | nil =>
          simp only [resultAt] at h
          split at h
          next valid =>
            cases Option.some.inj h
            exact ⟨band, rfl, valid.1, valid.2.1, by omega⟩
          · contradiction

/-- Each input operation contributes its own checked token, in order. -/
theorem tokenize_forall₂ {env : String → Nat} {width : Nat} {placement : Placement}
    {ops : List SysOp} {tokens : List Token} (h : tokenize env width placement ops = some tokens) :
    List.Forall₂ (fun op token ↦ tokenOf env width placement op = some token) ops tokens := by
  induction ops generalizing tokens with
  | nil => cases Option.some.inj h; exact .nil
  | cons op ops ih =>
      simp only [tokenize] at h
      obtain ⟨token, htoken, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, htail, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      exact .cons htoken (ih htail)

/-- Candidate parsing is not trusted: acceptance independently checks the complete token spine. -/
theorem decodeRound_tokens {env : String → Nat} {width : Nat} {placement : Placement}
    {ops : List SysOp} {round : Round} (h : decodeRound env width placement ops = some round) :
    tokenize env width placement ops = some (roundTokens width round) := by
  unfold decodeRound at h
  obtain ⟨tokens, htokens, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨candidate, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next exactSpine =>
    cases Option.some.inj h
    simpa only [exactSpine] using! htokens
  · contradiction

/-- Exact source-operation coverage includes every allocation, route, measurement and release. -/
theorem decodeRound_exact_ops {env : String → Nat} {width : Nat} {placement : Placement}
    {ops : List SysOp} {round : Round} (h : decodeRound env width placement ops = some round) :
    List.Forall₂ (fun op token ↦ tokenOf env width placement op = some token)
      ops (roundTokens width round) :=
  tokenize_forall₂ (decodeRound_tokens h)

theorem checked_round_eq {code : FormalRV.QEC.CSSCode} {env : String → Nat}
    {placement : Placement} {ops : List SysOp} (h : checkRound code env placement ops = true) :
    decodeRound env code.n placement ops = some code.extractionRound := by
  cases hd : decodeRound env code.n placement ops with
  | none => simp [checkRound, hd] at h
  | some round =>
      have hr : round = code.extractionRound := by simpa [checkRound, hd] using! h
      simp only [hr]

theorem checked_round_exact_ops {code : FormalRV.QEC.CSSCode} {env : String → Nat}
    {placement : Placement} {ops : List SysOp} (h : checkRound code env placement ops = true) :
    List.Forall₂ (fun op token ↦ tokenOf env code.n placement op = some token)
      ops (roundTokens code.n code.extractionRound) :=
  decodeRound_exact_ops (checked_round_eq h)

/-- Actual normalized blocks measure the code's checks in the established per-check semantics. -/
theorem checked_round_measures_code {code : FormalRV.QEC.CSSCode} {env : String → Nat}
    {placement : Placement} {ops : List SysOp} (h : checkRound code env placement ops = true)
    (shape : code.well_shaped = true) :
    Round.measuredDataObs (code.n + code.hx.length + code.hz.length) code.n
      ((decodeRound env code.n placement ops).getD []) = code.toStabilizers := by
  rw [checked_round_eq h]
  exact extractionRound_measures_code code shape

#verify_clean tokenOf_noSideEffects
#verify_clean resultAt_spec
#verify_clean tokenize_forall₂
#verify_clean decodeRound_tokens
#verify_clean decodeRound_exact_ops
#verify_clean checked_round_eq
#verify_clean checked_round_exact_ops
#verify_clean checked_round_measures_code

end FormalRV.Compile.SystemExtraction
