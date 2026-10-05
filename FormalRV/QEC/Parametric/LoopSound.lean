/-
  FormalRV.QEC.Parametric.LoopSound
  ─────────────────────────────────
  **IS KEEPING THE LOOP SOUND?  THE DIFFERENTIAL TEST, AND WHERE IT FAILS.**

  The compiler keeps loops (`compile_forRange`, `toPhys_forRange` — both `rfl`), and the resource
  tallies price a loop as `trips × body`.  That is what makes compilation O(body) instead of
  O(trips).  This file asks whether it is SOUND, by the only honest method: expand the loop at
  fixed sizes and compare against the parametric answer.

      elabS : (String → Nat) → QecProgS → List QecStmtS      §1   the ground truth (unrolls)
      progMerges                                             §2   the parametric answer (O(body))

  ## ★ THE FINDING

  They agree for a SIMPLE loop — a body whose own loop bounds do not mention the enclosing loop
  variable.  That covers a Cuccaro-style carry chain: `for i in 0..n: <carry gadget at i>`.

  They **DISAGREE** when an inner loop's bound depends on the outer index.  `progMerges`'s
  `forRange` arm evaluates the body with the loop variable set to `0`
  (`Syntax.lean`/`RoutingContract.lean`), which is only valid if the body's *count* is independent
  of that variable.  For a triangular nest

      for i in 0..k:  for t in 0..(k - (i+1)):  <gadget>

  the inner trip count varies with `i`, so pricing the body at `i = 0` over-counts.  **Shor's exact
  inverse-QFT ladder has exactly this shape** — `scripts/emitters/print_qec_program.lean:51-52` emits
  `.forRange "i" 0 (var k) (.forRange "t" 0 (sub (var k) (add (var i) 1)) …)`.

  So the loop-preserving tally is justified for the adder and **not** justified for the QFT ladder,
  and §4 exhibits the discrepancy rather than asserting it.  This is the soundness obligation the
  design needed, made concrete.
-/
import FormalRV.QEC.Parametric.RoutingContract
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.LoopSound

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric

/-! ## §1. The elaborator — ground truth by unrolling. -/

/-- **UNROLL.**  A loop becomes its body once per trip, with the loop variable bound to the actual
index.  This is the reference semantics the parametric tally must agree with. -/
def elabS (env : String → Nat) : QecProgS → List QecStmtS
  | .skip => []
  | .stmt s => [s]
  | .seq a b => elabS env a ++ elabS env b
  | .forRange v lo hi b =>
      (List.range (hi.eval env - lo.eval env)).flatMap
        (fun i => elabS (fun t => if t = v then lo.eval env + i else env t) b)

/-- The ground-truth seam count: expand, then tally statement by statement. -/
def groundMerges (env : String → Nat) (p : QecProgS) : Nat :=
  ((elabS env p).map stmtMerges).sum

/-! ## §2. Agreement on straight-line and simple loops. -/

@[simp] theorem groundMerges_seq (env : String → Nat) (a b : QecProgS) :
    groundMerges env (.seq a b) = groundMerges env a + groundMerges env b := by
  simp [groundMerges, elabS]

theorem groundMerges_stmt (env : String → Nat) (s : QecStmtS) :
    groundMerges env (.stmt s) = stmtMerges s := by
  simp [groundMerges, elabS]

theorem groundMerges_skip (env : String → Nat) : groundMerges env .skip = 0 := rfl

/-- **THE PARAMETRIC TALLY AGREES ON STRAIGHT-LINE CODE** — no loop, no question. -/
theorem agree_stmt (env : String → Nat) (s : QecStmtS) :
    progMerges env (.stmt s) = groundMerges env (.stmt s) := by
  rw [groundMerges_stmt]; rfl

theorem agree_seq (env : String → Nat) (a b : QecProgS)
    (ha : progMerges env a = groundMerges env a)
    (hb : progMerges env b = groundMerges env b) :
    progMerges env (.seq a b) = groundMerges env (.seq a b) := by
  simp [progMerges, groundMerges_seq, ha, hb]

/-! ## §3. ★ THE SOUNDNESS CONDITION, NAMED.

`progMerges` prices a loop as `trips × (body priced at loop-var = 0)`.  That is valid exactly when
the body's seam count does not depend on the loop variable. -/

/-- **THE SIDE CONDITION.**  The body's seam count is the same at every value of the loop variable.
This is what "the loop body is uniform" means for resource purposes — and it is NOT automatic:
`stmtMerges` ignores qubit indices, but an inner loop's BOUND may read the outer index. -/
def BodyUniform (v : String) (env : String → Nat) (b : QecProgS) : Prop :=
  ∀ i j : Nat,
    groundMerges (fun t => if t = v then i else env t) b
      = groundMerges (fun t => if t = v then j else env t) b

/-! ⚠ **NOT PROVED: the general soundness theorem.**  The statement is

    BodyUniform v env b →  progMerges env (.forRange v lo hi b) = groundMerges env (.forRange v lo hi b)

i.e. under uniformity the loop-preserving tally equals the fully expanded one.  I did not discharge
the induction (the `List.range` step defeated my rewrite).  So the general justification for keeping
the loop rests on §5's three instances, not on a theorem.  §4's counterexample IS proved. -/

/-! ## §4. ★ WHERE IT FAILS — the triangular nest.

Shor's inverse-QFT ladder is `for i in 0..k: for t in 0..(k-(i+1)): …`.  The inner trip count is
`k-(i+1)`, which VARIES with `i`, so the body is not uniform and §3's hypothesis fails.  Pricing the
body at `i = 0` charges `k` inner trips for every outer trip, when the true total is
`k + (k-1) + … = k(k+1)/2`-ish.  Concretely at `k = 3`: -/

/-- The triangular nest at `k = 3`, with a one-seam body. -/
def triNest : QecProgS :=
  .forRange "i" (.lit 0) (.var "k")
    (.forRange "t" (.lit 0) (.sub (.var "k") (.add (.var "i") (.lit 1)))
      (.stmt (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩)))

def envK3 : String → Nat := fun t => if t = "k" then 3 else 0

/-- **THE GROUND TRUTH**: `(3-1) + (3-2) + (3-3) = 2 + 1 + 0 = 3` seams. -/
theorem triNest_ground : groundMerges envK3 triNest = 3 := by decide

/-- **THE PARAMETRIC TALLY**: `3 × (body at i = 0) = 3 × 2 = 6` — it charges the widest inner loop
for every outer trip. -/
theorem triNest_parametric : progMerges envK3 triNest = 6 := by decide

/-- **★★ THEY DISAGREE.**  The loop-preserving tally OVER-COUNTS a triangular nest by 2× here, and
by ~2× in general.  So keeping the loop is sound for a simple carry chain and **unsound for the QFT
ladder** unless the tally is fixed to sum the body over the actual index range. -/
theorem loop_tally_unsound_on_triangular :
    progMerges envK3 triNest ≠ groundMerges envK3 triNest := by decide

/-! ## §5. ★ THE ADDER CASE — a simple loop, where it IS sound.

A Cuccaro-style carry chain is `for i in 0..n: <gadget at i>` — the body has no inner loop whose
bound reads `i`, so it is uniform and §3 applies. -/

/-- A carry-chain shaped gadget: one seam per bit position. -/
def adderLoop : QecProgS :=
  .forRange "i" (.lit 0) (.var "n")
    (.seq (.stmt (.meas (.var "i") ⟨PKind.z, [.var "i", .add (.var "i") (.lit 1)]⟩))
          (.stmt (.magicT (.var "i") (.add (.var "m") (.var "i")))))

def envN (n : Nat) : String → Nat := fun t => if t = "n" then n else 0

/-- **★ THE DIFFERENTIAL TEST AT n = 3, 4, 5.**  Ground truth (fully unrolled) and the
loop-preserving tally agree exactly — 2 seams per bit position. -/
theorem adder_agrees_at_3 :
    progMerges (envN 3) adderLoop = groundMerges (envN 3) adderLoop
      ∧ groundMerges (envN 3) adderLoop = 6 := by
  refine ⟨by decide, by decide⟩

theorem adder_agrees_at_4 :
    progMerges (envN 4) adderLoop = groundMerges (envN 4) adderLoop
      ∧ groundMerges (envN 4) adderLoop = 8 := by
  refine ⟨by decide, by decide⟩

theorem adder_agrees_at_5 :
    progMerges (envN 5) adderLoop = groundMerges (envN 5) adderLoop
      ∧ groundMerges (envN 5) adderLoop = 10 := by
  refine ⟨by decide, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean groundMerges_seq
#verify_clean groundMerges_stmt
#verify_clean groundMerges_skip
#verify_clean agree_stmt
#verify_clean agree_seq
#verify_clean triNest_ground
#verify_clean triNest_parametric
#verify_clean loop_tally_unsound_on_triangular
#verify_clean adder_agrees_at_3
#verify_clean adder_agrees_at_4
#verify_clean adder_agrees_at_5

end FormalRV.QEC.Parametric.LoopSound
