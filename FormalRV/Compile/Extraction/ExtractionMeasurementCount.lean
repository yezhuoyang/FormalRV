import FormalRV.Compile.Extraction.SignedExtraction

/-!
# Counting measurements in an accepted extraction circuit

This module counts the actual measurement instructions in an accepted extraction circuit
(`measured`, `tokenMeasured`, `check_measurements`, `decoded_count`, `source_measurements`). It
connects the signed-code instrument checker to physical work, without a noise or decoder-correction
theorem.
-/

namespace FormalRV.Compile.ExtractionMeasurementCount
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemSurgery
set_option autoImplicit false

def measured : SysOp → Bool
  | op => match op.kind with | .measure _ => true | _ => false

def tokenMeasured : Token → Bool
  | .measure .. => true
  | _ => false

theorem token_measurement {env : String → Nat} {op : SysOp} {token : Token}
    (accepted : tokenOf env op = some token) : measured op = tokenMeasured token := by
  unfold tokenOf at accepted
  split at accepted
  · contradiction
  · dsimp only at accepted
    split at accepted <;> (try split at accepted) <;>
      simp_all only [Option.some.injEq, reduceCtorEq, measured, tokenMeasured]
    all_goals try (split at accepted <;> simp only [Option.some.injEq, reduceCtorEq] at accepted)
    all_goals subst token; rfl

theorem tokenize_count {env : String → Nat} {ops : List SysOp} {tokens : List Token}
    (accepted : tokenize env ops = some tokens) :
    (ops.filter measured).length = (tokens.filter tokenMeasured).length := by
  induction ops generalizing tokens with
  | nil => cases Option.some.inj accepted; rfl
  | cons op ops ih =>
      obtain ⟨token, first, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨tail, rest, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      simp only [List.filter_cons]
      rw [token_measurement first]
      cases tokenMeasured token <;> simp [ih rest]

theorem check_measurements (check : Check) :
    (check.tokens.filter tokenMeasured).length = 1 := by
  have atoms : (check.atoms.map Atom.token).filter tokenMeasured = [] := by
    induction check.atoms with
    | nil => rfl
    | cons atom atoms ih => cases atom <;> simp [Atom.token, tokenMeasured, ih]
  cases basis : check.basis <;> cases fresh : check.reset <;>
    simp [Check.tokens, basis, fresh, tokenMeasured, atoms, List.filter_cons]

theorem decoded_count {env : String → Nat} {ops : List SysOp} {count : Nat}
    {checks : List Check} (accepted : decodeChecks env count ops = some checks) :
    (ops.filter measured).length = checks.length := by
  obtain ⟨tokens, tokenized, spine⟩ := decodeChecks_exact accepted
  rw [tokenize_count tokenized]
  have neutral : (tokens.filter (fun token ↦ !token.neutral)).filter tokenMeasured =
      tokens.filter tokenMeasured := by
    rw [List.filter_filter]
    congr 1
    funext token
    cases token <;> rfl
  rw [← neutral, spine]
  clear accepted spine tokenized neutral tokens
  induction checks with
  | nil => rfl
  | cons check checks ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
      rw [check_measurements, ih]
      omega

/-- Every accepted source round contributes one physical measurement per signed stabilizer row.
The count concerns the actual supplied instructions, including their scheduled permutation.
-/
theorem source_measurements {source : FormalRV.QParamQEC.Syntax.File}
    {code : FormalRV.QParamQEC.Syntax.CodeBlock} {timing : SysParams}
    {env : String → Nat} {dataOps : List SysOp} {decoder : SysOp} {ops : List SysOp}
    (accepted : SignedExtraction.check source code timing env dataOps decoder ops = true) :
    ∃ request, DirectExtraction.read source = some request ∧
      (dataOps.filter measured).length = request.rounds.eval env * code.stabs.length := by
  obtain ⟨request, checks, read, _, _, _, parsed, equal⟩ := SignedExtraction.checked accepted
  refine ⟨request, read, ?_⟩
  have length := congrArg List.length equal
  simp only [List.length_map] at length
  have expected : (SignedExtraction.expected code (request.rounds.eval env)).length =
      request.rounds.eval env * code.stabs.length := by
    simp [SignedExtraction.expected, List.length_flatten, List.sum_replicate]
  have order := ((ScheduledExtraction.no_instruction_lost env dataOps).filter measured).length_eq
  rw [← order, decoded_count parsed, length, expected]

#verify_clean token_measurement
#verify_clean tokenize_count
#verify_clean check_measurements
#verify_clean decoded_count
#verify_clean source_measurements
end FormalRV.Compile.ExtractionMeasurementCount
