import FormalRV.Compile.System.Protocol.SystemSurgeryQuantum
import FormalRV.Compile.Code.AddressedPauliMatrix

/-!
Ideal quantum preservation for explicit maintenance checks on an addressed code block.
The target parser reads every operation; its signed observables must equal the source rows,
including repetitions. The ambient density can be entangled with all other data blocks.
Timing, decoder readiness, ownership and service implementations remain separate contracts
on the same trace. This is not a noise-correction theorem or a maintenance insertion policy.
-/
namespace FormalRV.Compile.MaintenanceQuantum

open FormalRV.Framework.PauliSem FormalRV.System.SysProg FormalRV.QParamQEC.Syntax
open SystemSurgery SystemSurgeryQuantum SignedPauliMatrix
open FormalRV.QEC.Semantics.CanonicalSurgery
set_option autoImplicit false

def layout : Layout := ⟨0, 0, 0, 0, 0, 0⟩

/-- Source stabilizer placed in the whole data register, retaining its sign. -/
def placed (code : CodeBlock) (width base : Nat) (row : CodeOper) : PauliString :=
  AddressedPauliMatrix.ambient width code.n (base + ·)
    (CodeInterpretation.denseOper code.n row)

def expected (code : CodeBlock) (width base rounds : Nat) : List PauliString :=
  ((List.replicate rounds code.stabs).flatten).map (placed code width base)

/-- Both-sided membership allows arbitrary mixed states and entangled spectators. -/
def InCode (code : CodeBlock) (width base : Nat) (ρ : Density width) : Prop :=
  ∀ row ∈ code.stabs,
    signedMatrix width (placed code width base row) * ρ = ρ ∧
      ρ * signedMatrix width (placed code width base row) = ρ

def check (code : CodeBlock) (width base rounds : Nat) (env : String → Nat)
    (ops : List SysOp) : Bool :=
  CodeInterpretation.checkCode code && decide (base + code.n ≤ width) &&
    match decodeChecks env (rounds * code.stabs.length) ops with
    | none => false
    | some checks => decide (checks.map (fun c ↦ c.observable width layout false) =
        (expected code width base rounds).map some)

/-- The actual decoded instruction instrument; failed decoding or outcome arity stays failure. -/
noncomputable def run (width count : Nat) (env : String → Nat) (ops : List SysOp)
    (outcomes : List Bool) (ρ : Density width) : Option (Density width) := do
  let checks ← decodeChecks env count ops
  checksBranch width layout false checks outcomes ρ

theorem placed_real (code : CodeBlock) (width base : Nat) (row : CodeOper) :
    (placed code width base row).phase = .plus ∨
      (placed code width base row).phase = .minus :=
  CodeInterpretation.denseOper_real code.n row

theorem expected_length (code : CodeBlock) (width base rounds : Nat) :
    (expected code width base rounds).length = rounds * code.stabs.length := by
  induction rounds with
  | zero => simp [expected]
  | succ rounds ih =>
      simpa [expected, List.replicate_succ, Nat.succ_mul, Nat.add_comm] using
        congrArg (code.stabs.length + ·) ih

theorem expected_fixed (code : CodeBlock) (width base rounds : Nat) (ρ : Density width)
    (hρ : InCode code width base ρ) (p : PauliString)
    (hp : p ∈ expected code width base rounds) :
    (signedMatrix width p).conjTranspose = signedMatrix width p ∧
      signedMatrix width p * ρ = ρ ∧ ρ * signedMatrix width p = ρ := by
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp hp
  obtain ⟨rows, repeated, member⟩ := List.mem_flatten.mp member
  have same : rows = code.stabs := (List.mem_replicate.mp repeated).2
  subst rows
  exact ⟨signedMatrix_hermitian width _ (placed_real code width base row), hρ row member⟩

theorem fold_zero (width : Nat) (pairs : List (PauliString × Bool)) :
    pairs.foldl (fun state pb ↦ extractCheck (signedMatrix width pb.1) state pb.2)
      (0 : Density width) = 0 := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
      have zero : extractCheck (signedMatrix width pair.1) (0 : Density width) pair.2 = 0 := by
        simp only [extractCheck, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
        ext i j
        simp [FormalRV.QEC.Semantics.CanonicalSurgery.discardAncilla]
      simpa only [List.foldl_cons, zero] using ih

/-- All outcome branches are covered, including the impossible nonzero syndrome branches. -/
theorem fold_fixed (width : Nat) (ps : List PauliString) (outcomes : List Bool)
    (hlen : outcomes.length = ps.length) (ρ : Density width)
    (fixed : ∀ p ∈ ps, (signedMatrix width p).conjTranspose = signedMatrix width p ∧
      signedMatrix width p * ρ = ρ ∧ ρ * signedMatrix width p = ρ) :
    (ps.zip outcomes).foldl
      (fun state pb ↦ extractCheck (signedMatrix width pb.1) state pb.2) ρ =
        if outcomes.any id then 0 else ρ := by
  induction ps generalizing outcomes with
  | nil =>
      have : outcomes = [] := List.length_eq_zero_iff.mp hlen
      subst outcomes
      rfl
  | cons p ps ih =>
      cases outcomes with
      | nil => simp at hlen
      | cons b outcomes =>
          obtain ⟨hermitian, left, right⟩ := fixed p (by simp)
          have tail := ih outcomes (by simpa using hlen)
            (fun q hq ↦ fixed q (List.mem_cons_of_mem p hq))
          simp only [List.zip_cons_cons, List.foldl_cons,
            extractCheck_fixed _ _ hermitian left right]
          cases b with
          | false => simpa using tail
          | true => simpa using fold_zero width (ps.zip outcomes)

theorem aligned (width : Nat) (checks : List Check) (ps : List PauliString)
    (heq : checks.map (fun c ↦ c.observable width layout false) = ps.map some)
    (real : ∀ p ∈ ps, p.phase = .plus ∨ p.phase = .minus) :
    List.Forall₂ (fun c p ↦ c.observable width layout false = some p ∧
      (p.phase = .plus ∨ p.phase = .minus)) checks ps := by
  induction checks generalizing ps with
  | nil => cases ps <;> simp_all
  | cons c cs ih =>
      cases ps with
      | nil => simp at heq
      | cons p ps =>
          simp only [List.map_cons, List.cons.injEq] at heq
          exact .cons ⟨heq.1, real p (by simp)⟩
            (ih ps heq.2 (fun q hq ↦ real q (List.mem_cons_of_mem p hq)))

/-- An accepted complete maintenance trace preserves the code state on its zero branch.
This derives the target instrument equality, rather than assuming it as a gadget contract. -/
theorem checked_preserves (code : CodeBlock) (width base rounds : Nat)
    (env : String → Nat) (ops : List SysOp)
    (accepted : check code width base rounds env ops = true)
    (outcomes : List Bool) (hlen : outcomes.length = rounds * code.stabs.length)
    (ρ : Density width) (hρ : InCode code width base ρ) :
    run width (rounds * code.stabs.length) env ops outcomes ρ =
      some (if outcomes.any id then 0 else ρ) := by
  cases parsed : decodeChecks env (rounds * code.stabs.length) ops with
  | none => simp [check, parsed] at accepted
  | some checks =>
      simp only [check, parsed, Bool.and_eq_true, decide_eq_true_eq] at accepted
      have real : ∀ p ∈ expected code width base rounds,
          p.phase = .plus ∨ p.phase = .minus := by
        intro p hp
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp hp
        exact placed_real code width base row
      have align := aligned width checks _ accepted.2 real
      have len := congrArg List.length accepted.2
      simp only [List.length_map, expected_length] at len
      simp only [run, parsed, Bind.bind, Option.bind]
      rw [checksBranch_eq width layout false checks _ outcomes align (hlen.trans len.symm)]
      congr 1
      exact fold_fixed width _ outcomes
        (hlen.trans (expected_length code width base rounds).symm) ρ
        (expected_fixed code width base rounds ρ hρ)

/-- Concatenate already checked local circuits without rechecking their primitive words. -/
theorem check_append (code : CodeBlock) (width base r s : Nat) (env : String → Nat)
    (left right : List SysOp)
    (hl : check code width base r env left = true)
    (hr : check code width base s env right = true) :
    check code width base (r + s) env (left ++ right) = true := by
  cases pl : decodeChecks env (r * code.stabs.length) left with
  | none => simp [check, pl] at hl
  | some a =>
    cases pr : decodeChecks env (s * code.stabs.length) right with
    | none => simp [check, pr] at hr
    | some b =>
      simp only [check, pl, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [check, pr, Bool.and_eq_true, decide_eq_true_eq] at hr
      have la := congrArg List.length hl.2
      have lb := congrArg List.length hr.2
      simp only [List.length_map, expected_length] at la lb
      have joined := decodeChecks_append (la.symm ▸ pl) (lb.symm ▸ pr)
      have plen : (a ++ b).length = (r + s) * code.stabs.length := by
        simp [la, lb, Nat.add_mul]
      rw [plen] at joined
      simp only [check, joined, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hl.1, ?_⟩
      have ex : expected code width base (r + s) =
          expected code width base r ++ expected code width base s := by
        simp only [expected, List.replicate_add, List.flatten_append, List.map_append]
      rw [List.map_append, hl.2, hr.2, ex, List.map_append]

/-- Caller composition is linear in the number of local receipts, with no quantum unfolding. -/
theorem check_chunks (code : CodeBlock) (width base : Nat) (env : String → Nat)
    (valid : CodeInterpretation.checkCode code = true) (fits : base + code.n ≤ width)
    (chunks : List (List SysOp)) (rounds : List Nat)
    (locals : List.Forall₂ (fun ops n ↦ check code width base n env ops = true) chunks rounds) :
    check code width base rounds.sum env chunks.flatten = true := by
  induction locals with
  | nil =>
      simp [check, valid, fits, expected,
        show decodeChecks env 0 [] = some [] from rfl]
  | @cons ops n chunks rounds localAccepted rest ih =>
      exact check_append code width base n rounds.sum env ops chunks.flatten localAccepted ih

#verify_clean placed_real
#verify_clean expected_length
#verify_clean expected_fixed
#verify_clean fold_zero
#verify_clean fold_fixed
#verify_clean aligned
#verify_clean checked_preserves
#verify_clean check_append
#verify_clean check_chunks
end FormalRV.Compile.MaintenanceQuantum
