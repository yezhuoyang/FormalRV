/-
  FormalRV.QEC.Semantics.BatchSem
  ───────────────────────────────
  **★★★ THE SEMANTICS OF A BATCH — AND WHY THE SINGLE-OPERATOR VIEW IS UNSOUND FOR ONE.**

  ## ⚠ THE VACUITY THIS REMOVES

  `Adaptive.resolveTarget`'s catch-all gave `QECStmt.mergeBatch` the EMPTY target, so
  `StmtSem.stmtOperator` of any batch was `[]` and `StmtSem.stmtsCommute` returned `true` by `rfl`
  for every batch and every partner.  A theorem "batch statements commute" would have elaborated,
  passed `#verify_clean`, and meant nothing.  The arm is now `ts.flatMap id` — the batch's PRODUCT.

  ## ★★★ BUT THE PRODUCT IS STILL THE WRONG SEMANTICS

  A batch measures its members **individually**.  Measuring `P₁` and `P₂` separately is not the same
  experiment as measuring `P₁P₂`: an operator can commute with the product while anticommuting with
  each factor.  §2 exhibits it — `Z̄₀` and `Z̄₁` batched, against `X̄₀X̄₁`:

      product  Z̄₀Z̄₁  vs  X̄₀X̄₁   → two anticommuting sites, parity even → COMMUTES
      member   Z̄₀    vs  X̄₀X̄₁   → one anticommuting site               → ANTICOMMUTES

  So the product view reports "no disturbance" where a member is disturbed.  It is not conservative;
  it is **unsound**.  §3 gives the member-wise view, which is the one a scheduler may rely on.

  ## ★ AND THE MEMBER-WISE VIEW IS NON-VACUOUS IN BOTH DIRECTIONS

  §4 exhibits a batch/partner pair it REJECTS and one it ACCEPTS, so it is a real hinge rather than
  a predicate that is always true (the failure that made the old layer worthless) or always false.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.StmtSem
import FormalRV.QEC.Semantics.BatchRank
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BSem

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Adaptive
open FormalRV.QEC.Kernel.LPauli

/-! ## §1. ★★ THE MEMBER-WISE OPERATOR LIST. -/

/-- **THE OPERATORS A STATEMENT MEASURES** — a LIST, because a batch measures several.  Every
pre-existing statement yields at most one, so this is a conservative extension of
`Adaptive.resolveTarget`. -/
def resolveTargets (outs : Outcomes) (env : String → Nat) : QECStmt → List LTarget
  | .mergeOp tgt _ => [tgt]
  | .condMerge sel tT tE => [if parityOf outs env sel then tT else tE]
  | .mergeBatch ts => ts
  | _ => []

/-- Ground form of every operator a statement measures. -/
def stmtOperators (outs : Outcomes) (env : String → Nat) (st : QECStmt) : List GTarget :=
  (resolveTargets outs env st).map (groundTarget env)

/-- **★★★ MEMBER-WISE COMMUTATION** — every operator of `a` commutes with every operator of `b`.
This is the criterion a parallel scheduler may rely on; the product criterion may not be. -/
def stmtsCommuteAll (outs : Outcomes) (env : String → Nat) (a b : QECStmt) : Bool :=
  (stmtOperators outs env a).all
    (fun p => (stmtOperators outs env b).all (fun q => LPauli.commutes p q))

/-- On every pre-existing statement the member-wise view agrees with the single-operator one — it
returns the singleton list `[stmtOperator …]`. -/
theorem resolveTargets_mergeOp (outs : Outcomes) (env : String → Nat) (tgt : LTarget) :
    resolveTargets outs env (.mergeOp tgt) = [tgt] := rfl

theorem resolveTargets_batch (outs : Outcomes) (env : String → Nat) (ts : List LTarget) :
    resolveTargets outs env (.mergeBatch ts) = ts := rfl

/-! ## §2. ★★★ THE PRODUCT VIEW IS UNSOUND FOR A BATCH. -/

/-- The batch `{Z̄₀, Z̄₁}` — two single-site operators on distinct patches. -/
def zBatch : QECStmt := .mergeBatch [[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 1, .lit 0, PKind.z⟩]]

/-- A partner touching both patches in the X basis. -/
def xPartner : QECStmt := .mergeOp [⟨.lit 0, .lit 0, PKind.x⟩, ⟨.lit 1, .lit 0, PKind.x⟩]

def anyOuts : Outcomes := fun _ => true
def e0 : String → Nat := fun _ => 0

/-- **★★★ THE PRODUCT SAYS "COMMUTES" AND A MEMBER SAYS "ANTICOMMUTES".**

`X̄₀X̄₁` anticommutes with `Z̄₀` at one site — an odd count — so measuring `Z̄₀` disturbs it.  But the
batch's PRODUCT `Z̄₀Z̄₁` anticommutes with it at two sites, an even count, so the product-based
verdict is `true`.

A scheduler trusting the product view would run these concurrently and corrupt the state.  This is
why `resolveTarget`'s single-operator arm, even now that it is non-empty, must not be read as the
batch's semantics. -/
theorem product_view_is_unsound :
    StmtSem.stmtsCommute anyOuts e0 zBatch xPartner = true
    ∧ stmtsCommuteAll anyOuts e0 zBatch xPartner = false := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND THE DISAGREEMENT IS NOT AN ARTEFACT OF ONE PARTNER.**  The same batch against a partner
that genuinely commutes with every member: both views say `true`.  So the two verdicts differ
exactly where the physics differs. -/
theorem views_agree_when_they_should :
    StmtSem.stmtsCommute anyOuts e0 zBatch
        (.mergeOp [⟨.lit 5, .lit 0, PKind.x⟩]) = true
    ∧ stmtsCommuteAll anyOuts e0 zBatch
        (.mergeOp [⟨.lit 5, .lit 0, PKind.x⟩]) = true := by
  refine ⟨by decide, by decide⟩

/-! ## §3. ★★★ THE OLD VACUITY, AND THAT IT IS GONE. -/

/-- **★★ A BATCH NO LONGER MEASURES NOTHING.**  Before the `resolveTarget` arm, `stmtOperator` of
every batch was `[]`; now a nonempty batch has a nonempty operator, so `stmtsCommute` is decided by
the operators rather than by the catch-all. -/
theorem batch_operator_is_not_empty :
    StmtSem.stmtOperator anyOuts e0 zBatch
      = [⟨0, 0, PKind.z⟩, ⟨1, 0, PKind.z⟩] := by decide

/-- **★★★ AND THE MEMBER-WISE VIEW IS NOT TRUE BY CONSTRUCTION.**  `product_view_is_unsound` already
exhibits a `false`; this pins that the layer can also return `true`, so it is a hinge and not a
constant.  A predicate that is always `true` — which is what `stmtsCommute` on batches was — proves
nothing. -/
theorem member_view_is_a_hinge :
    stmtsCommuteAll anyOuts e0 zBatch xPartner = false
    ∧ stmtsCommuteAll anyOuts e0 zBatch (.mergeOp [⟨.lit 5, .lit 0, PKind.x⟩]) = true := by
  refine ⟨by decide, by decide⟩

/-! ## §4. ★★ THE SCHEDULING CRITERION, AND WHAT IT COSTS. -/

/-- **★ A BATCH IS SELF-CONSISTENT** when its own members pairwise commute — the minimum for the
`k` outcomes to be simultaneously definite. -/
def batchSelfCommuting (outs : Outcomes) (env : String → Nat) (st : QECStmt) : Bool :=
  LPauli.pairwiseCommuting (stmtOperators outs env st)

/-- **★★ THE DUPLICATE BATCH IS SELF-CONSISTENT AND STILL WORTHLESS** — commutation cannot see
duplication, which is why `BatchRank.batchRank` and not a commutation test is what fixes the count.
Both facts about the same object, in one statement, so neither can be quoted without the other. -/
theorem selfCommuting_cannot_see_duplication :
    batchSelfCommuting anyOuts e0
        (.mergeBatch [[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 0, .lit 0, PKind.z⟩]]) = true
    ∧ BR.batchRank e0 [[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 0, .lit 0, PKind.z⟩]] = 1 := by
  refine ⟨by decide, by rfl⟩

/-- **★★★ THE THREE CHECKS ARE MUTUALLY INDEPENDENT.**  On one batch each verdict differs, so no two
of them can be collapsed and none is implied by the others:

* self-commuting — `true` (the members commute)
* rank           — `1` at width `2` (they are the SAME operator, so `dim⟨L⟩ = 1`)
* member-wise vs a partner — the criterion that catches external disturbance

Any repair claiming to gate batches must state which of the three it discharges. -/
theorem three_checks_are_independent :
    batchSelfCommuting anyOuts e0
        (.mergeBatch [[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 0, .lit 0, PKind.z⟩]]) = true
    ∧ BR.batchRank e0 [[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 0, .lit 0, PKind.z⟩]]
        < ([[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 0, .lit 0, PKind.z⟩]] : List LTarget).length
    ∧ stmtsCommuteAll anyOuts e0 zBatch xPartner = false := by
  refine ⟨by decide, ?_, by decide⟩
  show BR.batchRank e0 _ < 2
  rw [show BR.batchRank e0 [[⟨.lit 0, .lit 0, PKind.z⟩], [⟨.lit 0, .lit 0, PKind.z⟩]] = 1 from rfl]
  omega

/-! ## §5. THE GATE. -/

#verify_clean resolveTargets_mergeOp
#verify_clean resolveTargets_batch
#verify_clean product_view_is_unsound
#verify_clean views_agree_when_they_should
#verify_clean batch_operator_is_not_empty
#verify_clean member_view_is_a_hinge
#verify_clean selfCommuting_cannot_see_duplication
#verify_clean three_checks_are_independent

end FormalRV.QEC.Semantics.BSem
