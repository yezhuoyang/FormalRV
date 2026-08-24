/-
  FormalRV.QEC.Kernel.StmtSem
  ───────────────────────────
  **SEMANTIC LAYER, STEP 5 — THE OPERATOR AN AST STATEMENT MEASURES.**

  Steps 1–4 built a Pauli algebra over `GTarget`.  That is an algebra, not yet a semantics OF THE
  PROGRAM: nothing so far attached an operator to a `QECStmt`.  This module does, and the attachment
  is the obvious one — `Adaptive.resolveTarget` names the operator, `LPauli.groundTarget` grounds
  its indices:

      stmtOperator outs env st  =  groundTarget env (resolveTarget outs env st)

  With that, every fact from steps 1–4 becomes a fact about program statements.

  ## ★ WHAT THIS SAYS ABOUT THE SYSTEM CALLS

  The result worth stating first is §2's: **`request` and `release` measure nothing.**  Their
  operator is the empty product, so they commute with every logical operator and cannot disturb the
  computation.  That is the precise sense in which the syscall boundary is semantically transparent
  — the OS may route however it likes, and the logical state does not notice.  `alloc`, `free`,
  `extract` and `split` are transparent for the same reason.

  Combined with `Syscall.no_leak` (the syscalls are DISCIPLINED) and
  `Compile.both_surgery_paths_run` (they never BLOCK), that is the third and last thing one wants
  from a system call: it does not change the answer.

  ## ⚠ SCOPE

  * `extract` is transparent HERE because this layer sees logical operators only.  Physically it is
    the syndrome extraction and is where fault tolerance lives — out of scope by the owner's
    scoping, and not to be read as "syndrome extraction does nothing".
  * The operator is what the statement DECLARES.  That the merge physically realises it is the
    gadget-level obligation (`SurgeryCorrect.surgery_implements_logical_measurement`), not proved
    here.
-/
import FormalRV.QEC.Kernel.Phases
import FormalRV.QEC.Kernel.Adaptive
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.StmtSem

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.LPauli
open FormalRV.QEC.Kernel.Adaptive

/-! ## §1. The operator a statement measures. -/

/-- **THE STATEMENT'S MEASURED OPERATOR**, ground.  `resolveTarget` picks the branch for a
`condMerge`; `groundTarget` resolves the symbolic indices. -/
def stmtOperator (outs : Outcomes) (env : String → Nat) (st : QECStmt) : GTarget :=
  groundTarget env (resolveTarget outs env st)

/-- Do two statements' measured operators commute? -/
def stmtsCommute (outs : Outcomes) (env : String → Nat) (a b : QECStmt) : Bool :=
  LPauli.commutes (stmtOperator outs env a) (stmtOperator outs env b)

/-! ## §2. ★★ THE SYSTEM CALLS MEASURE NOTHING.

The logical-level content of the syscall boundary: routing is invisible to the computation. -/

/-- **★★ EVERY NON-MERGE STATEMENT HAS THE EMPTY OPERATOR.**  In particular both system calls. -/
theorem nonMerge_operator_is_empty (outs : Outcomes) (env : String → Nat) :
    (∀ r, stmtOperator outs env (.alloc r) = [])
    ∧ stmtOperator outs env .free = []
    ∧ (∀ g, stmtOperator outs env (.request g) = [])
    ∧ (∀ r, stmtOperator outs env (.extract r) = [])
    ∧ stmtOperator outs env .split = []
    ∧ stmtOperator outs env .release = []
    ∧ (∀ r, stmtOperator outs env (.decode r) = [])
    ∧ (∀ k c, stmtOperator outs env (.magic k c) = []) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The empty product commutes with everything. -/
theorem empty_commutes (t : GTarget) : LPauli.commutes [] t = true := rfl

/-- **★★ SO THE SYSTEM CALLS COMMUTE WITH EVERY LOGICAL OPERATOR.**  A `request` or `release` can be
placed anywhere in a schedule without changing what is measured — which is exactly what it means for
the routing layer to be semantically transparent. -/
theorem syscalls_are_transparent (outs : Outcomes) (env : String → Nat) (st : QECStmt) :
    stmtsCommute outs env (.request (.cells [(.lit 0, .lit 1)])) st = true
      ∧ stmtsCommute outs env .release st = true := by
  refine ⟨?_, ?_⟩ <;> exact empty_commutes _

/-- ...and so are the remaining non-logical statements. -/
theorem extraction_and_split_are_transparent (outs : Outcomes) (env : String → Nat) (st : QECStmt)
    (r : IdxExpr) :
    stmtsCommute outs env (.extract r) st = true
      ∧ stmtsCommute outs env .split st = true := by
  refine ⟨?_, ?_⟩ <;> exact empty_commutes _

/-- **★ AND THE MERGES ARE NOT TRANSPARENT.**  Without this the previous theorems would be a
statement about a semantics that sees nothing at all. -/
theorem merges_are_not_transparent :
    stmtsCommute (fun _ => true) (fun _ => 0)
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩])
        (.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]) = false := by decide

/-! ## §3. ★ THE ADAPTIVE STATEMENT.

The operator a `condMerge` measures depends on the outcome; its SUPPORT is provisioned for either
way (`Adaptive.resolved_patches_are_provisioned`). -/

/-- **★ THE TWO BRANCHES GIVE DIFFERENT OPERATORS.** -/
theorem condMerge_operator_depends_on_outcome :
    stmtOperator (fun _ => true) (fun _ => 0)
        (.condMerge [.lit 0] [⟨.lit 9, .lit 0, PKind.z⟩] [⟨.lit 9, .lit 0, PKind.x⟩])
      ≠ stmtOperator (fun _ => false) (fun _ => 0)
        (.condMerge [.lit 0] [⟨.lit 9, .lit 0, PKind.z⟩] [⟨.lit 9, .lit 0, PKind.x⟩]) := by
  decide

/-- **★ AND WHICHEVER BRANCH RUNS, THE OPERATOR SITS ON THE PROVISIONED PATCHES.**  Instantiates
`Adaptive.resolved_patches_are_provisioned` at the statement level: the corridor the syscall asked
for covers the operator that is actually measured, for every outcome. -/
theorem condMerge_operator_is_provisioned (outs : Outcomes) (env : String → Nat)
    (sel : List IdxExpr) (tT tE : LTarget) :
    ∀ p ∈ LTarget.patches (resolveTarget outs env (.condMerge sel tT tE)),
      p ∈ LTarget.patches tT ++ LTarget.patches tE :=
  resolved_patches_are_provisioned outs env sel tT tE

/-! ## §4. ★ PAPER INSTANCES, AT THE STATEMENT LEVEL.

Now the facts of steps 1–4 are facts about program text. -/

/-- **A PLAIN MERGE'S OPERATOR IS OUTCOME-FREE** — only `condMerge` consults the outcomes, so a
non-adaptive statement means the same thing whatever the hardware returned. -/
theorem mergeOp_operator_is_outcome_free (outs : Outcomes) (env : String → Nat) (tgt : LTarget) :
    stmtOperator outs env (.mergeOp tgt) = groundTarget env tgt := rfl

/-- The lattice-surgery CNOT's two statements, as they appear in a compiled program. -/
def cnotZZ : QECStmt := .mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
def cnotXX : QECStmt := .mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]

/-- **★★ THE COMPILED CNOT'S TWO STATEMENTS ANTICOMMUTE.**  Stated about the AST, not about bare
operators — so the ordering constraint is a property of the PROGRAM. -/
theorem cnot_statements_anticommute (outs : Outcomes) :
    stmtsCommute outs (fun _ => 0) cnotZZ cnotXX = false := by
  simp only [stmtsCommute, cnotZZ, cnotXX, mergeOp_operator_is_outcome_free]
  decide

/-- ...and the verdict does not depend on the outcomes, because neither statement is adaptive. -/
theorem cnot_verdict_is_outcome_independent :
    stmtsCommute (fun _ => true) (fun _ => 0) cnotZZ cnotXX
      = stmtsCommute (fun _ => false) (fun _ => 0) cnotZZ cnotXX := by decide

/-- **★ TWO MERGES ON DISJOINT PATCHES COMMUTE, AT THE STATEMENT LEVEL** — the parallel-scheduling
criterion, now applicable to program text. -/
theorem disjoint_statements_commute (outs : Outcomes) :
    stmtsCommute outs (fun _ => 0)
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩])
        (.mergeOp [⟨.lit 5, .lit 0, PKind.x⟩, ⟨.lit 6, .lit 0, PKind.x⟩]) = true := by
  simp only [stmtsCommute, mergeOp_operator_is_outcome_free]
  decide

/-- **★ THE SYMBOLIC INDICES ARE READ.**  The same statement text under two environments can name
different patches, and the commutation verdict follows the environment — so this really is a
semantics of the parametric program, not of a ground instance. -/
theorem verdict_follows_the_environment :
    stmtsCommute (fun _ => true) (fun t => if t = "j" then 1 else 0)
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.var "j", .lit 0, PKind.z⟩])
        (.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]) = false
      ∧ stmtsCommute (fun _ => true) (fun t => if t = "j" then 5 else 0)
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.var "j", .lit 0, PKind.z⟩])
        (.mergeOp [⟨.lit 1, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]) = true := by
  refine ⟨by decide, by decide⟩

/-- **★ A MIXED-KIND MERGE IS EXPRESSIBLE AND ITS OPERATOR IS READ CORRECTLY** — the `mergeOp`
generalisation, exercised at the statement level. -/
theorem mixed_statement_operator :
    stmtOperator (fun _ => true) (fun _ => 0)
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.x⟩])
      = [⟨0, 0, PKind.z⟩, ⟨1, 0, PKind.x⟩] := by decide

/-- **★ AND MULTI-LOGICAL ADDRESSING SURVIVES GROUNDING** — two factors on the same patch but
different logical qubits stay distinct after the indices are resolved. -/
theorem multi_logical_survives_grounding :
    stmtsCommute (fun _ => true) (fun _ => 0)
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩])
        (.mergeOp [⟨.lit 0, .lit 1, PKind.x⟩, ⟨.lit 1, .lit 0, PKind.z⟩]) = true := by decide

/-! ## §5. ★ SCHEDULING AT THE STATEMENT LEVEL. -/

/-- Every pair of statements in the list has commuting operators. -/
def scheduleCommutes (outs : Outcomes) (env : String → Nat) : List QECStmt → Bool
  | [] => true
  | st :: rest => rest.all (fun u => stmtsCommute outs env st u)
      && scheduleCommutes outs env rest

/-- **★ A SURGERY BLOCK'S STATEMENTS ARE MUTUALLY COMPATIBLE** — the syscalls and the extraction
measure nothing, so only the merge carries logical content and the block is trivially consistent. -/
theorem surgery_block_schedule_commutes :
    scheduleCommutes (fun _ => true) (fun _ => 0)
      [.request (.cells [(.lit 0, .lit 1)]), cnotZZ, .extract (.lit 3), .split, .release] = true := by
  decide

/-- **★ AND A BLOCK CONTAINING BOTH CNOT MERGES DOES NOT** — so the criterion is not vacuously
true, and a scheduler may not place them in one cycle. -/
theorem cnot_pair_schedule_does_not_commute :
    scheduleCommutes (fun _ => true) (fun _ => 0)
      [.request (.cells [(.lit 0, .lit 1)]), cnotZZ, cnotXX, .split, .release] = false := by decide

/-! ## §6. THE GATE. -/

#verify_clean nonMerge_operator_is_empty
#verify_clean empty_commutes
#verify_clean syscalls_are_transparent
#verify_clean extraction_and_split_are_transparent
#verify_clean merges_are_not_transparent
#verify_clean condMerge_operator_depends_on_outcome
#verify_clean condMerge_operator_is_provisioned
#verify_clean mergeOp_operator_is_outcome_free
#verify_clean cnot_statements_anticommute
#verify_clean cnot_verdict_is_outcome_independent
#verify_clean disjoint_statements_commute
#verify_clean verdict_follows_the_environment
#verify_clean mixed_statement_operator
#verify_clean multi_logical_survives_grounding
#verify_clean surgery_block_schedule_commutes
#verify_clean cnot_pair_schedule_does_not_commute

end FormalRV.QEC.Kernel.StmtSem
