/-
  FormalRV.QEC.Kernel.Adaptive
  ────────────────────────────
  **THE OUTCOME-DEPENDENT LAYER — what `condMerge` actually measures.**

  `Syntax.evalStmt` grounds a `condMerge` to a merge over the UNION of both branches' patches.  That
  is deliberately outcome-INDEPENDENT: the reference monitor issues the routing request before any
  measurement result exists, so it must provision for whichever branch turns out to run.

  Semantics needs the other reading.  Which logical operator is measured depends on the XOR-parity of
  earlier outcome slots, and a semantic argument about selective destruction has to name it.  This
  module supplies that resolution, and — the point of the file — proves the two readings are
  COMPATIBLE:

      resolved_patches_are_provisioned :
        every patch the executed branch touches was covered by the corridor the syscall requested

  So space safety, proved ONCE against the conservative grounding, holds for EVERY outcome.  A
  semantic proof may then reason about the resolved operator without reopening the safety argument.

  ## ★ WHY THIS IS A SEPARATE MODULE

  `Exec.lean` is outcome-free: its `exec` takes no oracle and its invariant makes no reference to
  measurement results.  Keeping the resolution here means the safety theorems do not acquire an
  outcome parameter they never use, and `Resource.lean` — which must not see semantics at all —
  is untouched.

  ## ⚠ SCOPE

  * The outcome oracle is an ARBITRARY function.  Nothing here says which outcomes actually occur;
    that is Born-rule content and lives above this layer.  Every theorem is `∀ outs`, so it holds
    whatever the hardware returns.
  * `resolveTarget` names the measured operator.  It does NOT say the merge implements it — that is
    the semantic obligation this module exists to make statable, not to discharge.
-/
import FormalRV.QEC.Kernel.Exec
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Adaptive

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. Outcomes and parity. -/

/-- The classical outcome store: slot index ↦ measured bit.  Arbitrary — no theorem below assumes
anything about which outcomes occur. -/
abbrev Outcomes := Nat → Bool

/-- XOR-parity of the named outcome slots, with the slot indices evaluated in the environment. -/
def parityOf (outs : Outcomes) (env : String → Nat) (sel : List IdxExpr) : Bool :=
  sel.foldr (fun e acc => xor (outs (e.eval env)) acc) false

/-! ## §2. Which operator is actually measured. -/

/-- **THE RESOLVED TARGET.**  For a plain merge it is the declared product; for a `condMerge` it is
whichever branch the parity selects.  Non-merge statements measure nothing. -/
def resolveTarget (outs : Outcomes) (env : String → Nat) : QECStmt → LTarget
  | .mergeOp tgt _ => tgt
  | .condMerge sel tT tE => if parityOf outs env sel then tT else tE
  -- A batch's PRODUCT.  ⚠ NOT the batch's full semantics: a batch measures its members
  -- INDIVIDUALLY, and an operator commuting with the product can still anticommute with a member
  -- (`QEC/Semantics/BatchSem.lean` proves it and supplies the member-wise view).  This arm exists
  -- so a batch is not silently the IDENTITY, which made `StmtSem.stmtsCommute` vacuously true.
  | .mergeBatch ts => ts.flatMap id
  | _ => []

/-- A plain merge is outcome-independent — the adaptivity is confined to `condMerge`. -/
theorem resolveTarget_mergeOp (outs : Outcomes) (env : String → Nat) (tgt : LTarget) :
    resolveTarget outs env (.mergeOp tgt) = tgt := rfl

/-- **★ THE PARITY GENUINELY SELECTS.**  Both branches are reachable, so `condMerge` is a real
two-way choice and not one branch wearing a conditional's clothes. -/
theorem parity_selects_then (outs : Outcomes) (env : String → Nat) (sel : List IdxExpr)
    (tT tE : LTarget) (h : parityOf outs env sel = true) :
    resolveTarget outs env (.condMerge sel tT tE) = tT := by
  simp [resolveTarget, h]

theorem parity_selects_else (outs : Outcomes) (env : String → Nat) (sel : List IdxExpr)
    (tT tE : LTarget) (h : parityOf outs env sel = false) :
    resolveTarget outs env (.condMerge sel tT tE) = tE := by
  simp [resolveTarget, h]

/-! ## §3. ★★ THE SAFETY / SEMANTICS COMPATIBILITY.

The corridor was requested for the union; the executed branch is one of the two.  Therefore every
patch actually touched was provisioned for — whatever the outcome. -/

/-- **★★ THE EXECUTED BRANCH IS ALWAYS PROVISIONED FOR.**  Proved `∀ outs`, so it holds for every
possible measurement result, including ones the hardware has not produced yet.  This is what lets
`Exec`'s outcome-free safety proof cover adaptive programs. -/
theorem resolved_patches_are_provisioned (outs : Outcomes) (env : String → Nat)
    (sel : List IdxExpr) (tT tE : LTarget) :
    ∀ p ∈ LTarget.patches (resolveTarget outs env (.condMerge sel tT tE)),
      p ∈ LTarget.patches tT ++ LTarget.patches tE := by
  intro p hp
  simp only [resolveTarget] at hp
  cases hpar : parityOf outs env sel
  · rw [hpar] at hp; simp at hp; exact List.mem_append_right _ hp
  · rw [hpar] at hp; simp at hp; exact List.mem_append_left _ hp

/-- ...and the grounded patch list the monitor sees is exactly that union, so nothing is lost in
translation. -/
theorem grounded_is_the_union (env : String → Nat) (sel : List IdxExpr) (tT tE : LTarget) :
    evalStmt env (.condMerge sel tT tE)
      = .merge ((LTarget.patches tT ++ LTarget.patches tE).map (fun e => e.eval env)) := rfl

/-- **★ THE OVER-APPROXIMATION IS STRICT, AND THAT IS THE POINT.**  When the two branches touch
different patches the union is larger than either — the monitor provisions for both because it
cannot know which will run. -/
theorem union_is_strictly_larger :
    (LTarget.patches [⟨IdxExpr.lit 0, .lit 0, PKind.z⟩]).length
      < (LTarget.patches [⟨IdxExpr.lit 0, .lit 0, PKind.z⟩]
          ++ LTarget.patches [⟨IdxExpr.lit 1, .lit 0, PKind.x⟩]).length := by
  decide

/-! ## §4. ★ THE BRANCHES ARE DISTINGUISHABLE.

A `condMerge` whose two branches were treated alike would be a decoration.  These pin that the
resolved operator really depends on the parity. -/

def tZ0 : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩]
def tX1 : LTarget := [⟨.lit 1, .lit 0, PKind.x⟩]

/-- **★ DIFFERENT PARITIES, DIFFERENT MEASURED OPERATORS.** -/
theorem branches_are_distinguished :
    resolveTarget (fun _ => true) (fun _ => 0) (.condMerge [.lit 0] tZ0 tX1)
      ≠ resolveTarget (fun _ => false) (fun _ => 0) (.condMerge [.lit 0] tZ0 tX1) := by
  decide

/-- **★ AND A MIXED PRODUCT IS EXPRESSIBLE** — the generalisation `mergeOp` bought.  A single merge
may measure `Z̄` on one patch and `X̄` on another, which the old uniform-axis node could not say.
`CssAxis.lean` §5 records the same limitation from the surface-code side. -/
theorem mixed_product_is_expressible (env : String → Nat) :
    resolveTarget (fun _ => true) env
        (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.x⟩])
      = [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.x⟩] := rfl

/-- ...and it is genuinely mixed: the two factors carry different Pauli kinds. -/
theorem mixed_product_is_not_uniform :
    (⟨IdxExpr.lit 0, .lit 0, PKind.z⟩ : LFactor).kind
      ≠ (⟨IdxExpr.lit 1, .lit 0, PKind.x⟩ : LFactor).kind := by decide

/-- **★ A MULTI-LOGICAL BLOCK IS ADDRESSABLE** — the `logical` field.  Two factors on the SAME patch
naming DIFFERENT logical qubits are distinct, which a patch-indexed-only language could not say. -/
theorem multi_logical_is_addressable :
    (⟨IdxExpr.lit 0, .lit 0, PKind.z⟩ : LFactor) ≠ ⟨IdxExpr.lit 0, .lit 1, PKind.z⟩ := by decide

/-! ## §5. THE GATE. -/

#verify_clean resolveTarget_mergeOp
#verify_clean parity_selects_then
#verify_clean parity_selects_else
#verify_clean resolved_patches_are_provisioned
#verify_clean grounded_is_the_union
#verify_clean union_is_strictly_larger
#verify_clean branches_are_distinguished
#verify_clean mixed_product_is_expressible
#verify_clean mixed_product_is_not_uniform
#verify_clean multi_logical_is_addressable

end FormalRV.QEC.Kernel.Adaptive
