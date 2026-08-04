/-
  FormalRV.QEC.Parametric.RoutingContract
  ───────────────────────────────────────
  **ROUTING AS A COSTED CONTRACT — so the qubit/gate counts are EXACT modulo a named assumption.**

  Full geometric routing for lattice surgery is a research problem (`COMPILER_DESIGN.md` §4: the
  repo has no d-proportional seam, the emitter is kind-blind, and there is no boundary typing).
  Rather than fake it, this module makes routing an **interface**: a `RoutingSpec` supplies the
  routing-qubit and round cost of a merge, and everything downstream is proved EXACTLY against that
  interface.  The resource numbers are then correct *up to the contract*, and the contract is
  named, inspectable and swappable.

  This is the shape the repo already uses at the System layer (`PPMScheduleCert` bundles an
  architecture + SysCall stream + invariants); here it is applied at the QEC layer so the counts
  land on the parametric program.

  ## What is PROVED here (not assumed)

  * Counts are computed in **O(syntax)** — a loop contributes `trips × body`, never expanded.
  * A loop's ROUTING PEAK does **not** grow with the trip count (routing is reused between
    sequential merges) — proved, not asserted.
  * The counts are **derived from the program**: §6's negative controls fail if the program is
    replaced by `skip`, or if a merge's arity changes.  A tally that survives replacing the program is a
    spreadsheet, which this repo has shipped before.

  ## What is ASSUMED (the contract)

  Exactly the fields of `RoutingSpec` plus `RoutingSpecOK`.  Nothing else about geometry is used.
-/
import FormalRV.QEC.Parametric.Syntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. The contract. -/

/-- **THE ROUTING CONTRACT.**  The assumed interface to lattice-surgery routing: how many routing
(ancilla) qubits a merge over `k` patches at distance `d` consumes, and how many rounds it runs.

Everything the compiler needs to know about routing is these two numbers.  Supplying a
`RoutingSpec` is the "system call": the router's EXISTENCE and its COST are assumed; its
correctness is not used anywhere below. -/
structure RoutingSpec where
  /-- Identifies the routing model in printed output and in the audit. -/
  name : String
  /-- Routing qubits consumed by one merge spanning `k` patches at code distance `d`. -/
  ancillaPerMerge : Nat → Nat → Nat
  /-- Syndrome-extraction rounds one merge runs at distance `d`. -/
  roundsPerMerge : Nat → Nat

/-- **THE CONTRACT'S OBLIGATIONS.**  A `RoutingSpec` is only usable if it satisfies these; they are
what the theorems below actually consume.  Stating them separately keeps a degenerate spec
(everything zero) from silently certifying a zero-cost compilation. -/
structure RoutingSpecOK (S : RoutingSpec) : Prop where
  /-- Timelike distance matches spacelike: a merge runs `d` rounds. -/
  rounds_is_d : ∀ d, S.roundsPerMerge d = d
  /-- A merge that touches a patch consumes routing space.  This is the ANTI-DEGENERACY clause:
  without it `ancillaPerMerge = fun _ _ => 0` satisfies everything and the audit reports zero. -/
  ancilla_pos : ∀ k d, 0 < k → 0 < d → 0 < S.ancillaPerMerge k d
  /-- Touching more patches never costs less routing. -/
  ancilla_mono : ∀ k₁ k₂ d, k₁ ≤ k₂ → S.ancillaPerMerge k₁ d ≤ S.ancillaPerMerge k₂ d

/-! ## §2. A concrete instance: one width-`d` channel per participating patch.

The standard picture (Litinski's routing space): each patch participating in a joint measurement
contributes a channel of width `d` into the shared ancilla region.  This is a MODEL — it is exactly
the assumption the register calls `C-ROUTE`/`C-COMPACT` — and it is swappable. -/

/-- One width-`d` routing channel per participating patch. -/
def stripRouting : RoutingSpec :=
  { name := "strip(d per patch)"
    ancillaPerMerge := fun k d => k * d
    roundsPerMerge := fun d => d }

/-- The strip model satisfies the contract. -/
theorem stripRouting_ok : RoutingSpecOK stripRouting := by
  refine ⟨fun d => rfl, ?_, ?_⟩
  · intro k d hk hd
    exact Nat.mul_pos hk hd
  · intro k₁ k₂ d h
    exact Nat.mul_le_mul_right d h

/-! ## §3. Per-statement cost, derived from the statement.

`stmtMerges` and `stmtArity` READ the statement.  A frame update contributes nothing; a `useCCZ`
contributes three merges; a measurement's arity is the number of patches its operator spans.  So
the cost tracks the program, which §6 checks. -/

/-- How many lattice-surgery merges this statement performs. -/
def stmtMerges : QecStmtS → Nat
  | .meas _ _ => 1
  | .measSel _ _ _ _ => 1
  | .magicT _ _ => 1
  | .magicCCZ _ _ _ _ _ _ => 3
  | .frameUpd _ => 0
  | .condFrame _ _ => 0

/-- How many patches the statement's widest merge spans (its surgery arity).  `useT` spans the data
patch and its magic patch; `useCCZ`'s three merges each span two. -/
def stmtArity : QecStmtS → Nat
  | .meas _ op => op.wires.length
  | .measSel _ _ opT opE => max opT.wires.length opE.wires.length
  | .magicT _ _ => 2
  | .magicCCZ _ _ _ _ _ _ => 2
  | .frameUpd _ => 0
  | .condFrame _ _ => 0

/-- Routing qubits this statement needs at its peak (its merges run in sequence, so the region is
reused and the peak is one merge's demand). -/
def stmtRouting (S : RoutingSpec) (d : Nat) (s : QecStmtS) : Nat :=
  if stmtMerges s = 0 then 0 else S.ancillaPerMerge (stmtArity s) d

/-! ## §4. Program cost in O(syntax).

A loop contributes `trips × body` for the additive quantities and `body` for the peak ones.  The
`forRange` arms below are the whole reason the audit is computable at RSA scale. -/

/-- **TOTAL MERGES**, `trips × body` — never expanded. -/
def progMerges (env : String → Nat) : QecProgS → Nat
  | .skip => 0
  | .stmt s => stmtMerges s
  | .seq a b => progMerges env a + progMerges env b
  | .forRange v lo hi b =>
      (hi.eval env - lo.eval env) * progMerges (fun t => if t = v then 0 else env t) b

/-- **TOTAL SYNDROME-EXTRACTION ROUNDS** = rounds-per-merge × merges. -/
def progRounds (S : RoutingSpec) (d : Nat) (env : String → Nat) (p : QecProgS) : Nat :=
  S.roundsPerMerge d * progMerges env p

/-- **PEAK ROUTING QUBITS** — a `max`, not a sum, because sequential merges reuse the region.  Note
the `forRange` arm does NOT multiply by the trip count: that is the content of
`peak_routing_loop_invariant` below. -/
def progPeakRouting (S : RoutingSpec) (d : Nat) : QecProgS → Nat
  | .skip => 0
  | .stmt s => stmtRouting S d s
  | .seq a b => max (progPeakRouting S d a) (progPeakRouting S d b)
  | .forRange _ _ _ b => progPeakRouting S d b

/-! ## §5. The audit theorems. -/

/-- **THE LOOP RULE — additive quantities.**  `trips × body`, with cost independent of `trips`. -/
theorem progMerges_forRange (env : String → Nat) (v : String) (lo hi : IdxExpr) (b : QecProgS) :
    progMerges env (.forRange v lo hi b)
      = (hi.eval env - lo.eval env) * progMerges (fun t => if t = v then 0 else env t) b := rfl

/-- **★ THE PEAK-ROUTING LOOP INVARIANT.**  A loop's routing peak is its BODY's peak — running the
body a million times does not need a million routing regions, because the region is released and
reused.  Stated at arbitrary bounds, so it is a fact about the syntax, not a numeral check. -/
theorem peak_routing_loop_invariant (S : RoutingSpec) (d : Nat) (v : String) (lo hi : IdxExpr)
    (b : QecProgS) :
    progPeakRouting S d (.forRange v lo hi b) = progPeakRouting S d b := rfl

/-- **ROUNDS ARE `d` × MERGES**, for any contract satisfying the obligations — so the round count is
traceable to `rounds_is_d` and to the merge tally, and to nothing else. -/
theorem progRounds_eq (S : RoutingSpec) (hS : RoutingSpecOK S) (d : Nat) (env : String → Nat)
    (p : QecProgS) : progRounds S d env p = d * progMerges env p := by
  unfold progRounds
  rw [hS.rounds_is_d]

/-- **THE PHYSICAL QUBIT TOTAL.**  Data qubits (supplied by the board) plus the peak routing region.
Exact, given the contract. -/
def progPhysQubits (S : RoutingSpec) (d dataQubits : Nat) (p : QecProgS) : Nat :=
  dataQubits + progPeakRouting S d p

/-- The total is monotone in the data area — a sanity property a mis-typed formula would break. -/
theorem progPhysQubits_mono (S : RoutingSpec) (d q₁ q₂ : Nat) (p : QecProgS) (h : q₁ ≤ q₂) :
    progPhysQubits S d q₁ p ≤ progPhysQubits S d q₂ p :=
  Nat.add_le_add_right h _

/-! ## §6. ★ ANTI-SPREADSHEET CONTROLS.

This repo has shipped a resource "match" that was a hand-transcribed ledger rather than a circuit
count.  The defence is that the reported number must CHANGE when the program changes.  Each control
below would fail for a tally that ignored its input. -/

/-- A one-merge program and a two-merge program. -/
def oneMerge : QecProgS := .stmt (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩)
def twoMerge : QecProgS := .seq oneMerge oneMerge
/-- A `useCCZ`, which is THREE merges. -/
def cczStmt : QecProgS :=
  .stmt (.magicCCZ (.lit 0) (.lit 1) (.lit 2) (.lit 3) (.lit 4) (.lit 5))

/-- **CONTROL 1 — the tally counts merges, not statements.** -/
theorem merges_counts_merges (env : String → Nat) :
    progMerges env oneMerge = 1 ∧ progMerges env twoMerge = 2 ∧ progMerges env cczStmt = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- **CONTROL 2 — a frame update is FREE.**  A tally that charged for classical bookkeeping would
inflate every number; one that charged for nothing would deflate them. -/
theorem frame_costs_nothing (env : String → Nat) (S : RoutingSpec) (d : Nat) :
    progMerges env (.stmt (.frameUpd ⟨PKind.x, [.lit 0]⟩)) = 0
      ∧ progPeakRouting S d (.stmt (.frameUpd ⟨PKind.x, [.lit 0]⟩)) = 0 :=
  ⟨rfl, rfl⟩

/-- **CONTROL 3 — the count DEPENDS ON THE PROGRAM.**  Replace the program and the number changes.
This is the control that a hand-typed constant fails. -/
theorem tally_is_program_dependent :
    progMerges (fun _ => 0) oneMerge ≠ progMerges (fun _ => 0) twoMerge := by decide

/-- **CONTROL 4 — routing DEPENDS ON ARITY.**  A weight-2 joint measurement costs more routing than
a weight-1 one, under the strip model.  So the arity is genuinely read. -/
theorem routing_depends_on_arity (d : Nat) (hd : 0 < d) :
    stripRouting.ancillaPerMerge 1 d < stripRouting.ancillaPerMerge 2 d := by
  show 1 * d < 2 * d
  omega

/-- ...and the arity really is READ from the statement: a weight-2 joint measurement has arity 2,
a weight-1 one has arity 1.  Together with the previous theorem this pins that a wider joint
measurement costs more routing. -/
theorem arity_reads_the_operator :
    stmtArity (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩) = 1
      ∧ stmtArity (.meas (.lit 0) ⟨PKind.z, [.lit 0, .lit 1]⟩) = 2 :=
  ⟨rfl, rfl⟩

/-- **CONTROL 5 — the loop count reaches the merge tally.**  A tally blind to the trip count would
report the body's cost; this pins that it does not. -/
theorem loop_count_reaches_tally (n : Nat) :
    progMerges (fun t => if t = "k" then n else 0)
        (.forRange "j" (.lit 0) (.var "k") oneMerge) = n * 1 := rfl

/-! ## §7. Worked audit: a QPE-shaped loop at `d = 27`.

Two merges per trip (one joint measurement, one T-injection), `k` trips. -/

/-- One QPE round: a joint measurement plus a T-injection plus a frame correction. -/
def qpeBody : QecProgS :=
  .seq (.stmt (.meas (.var "j") ⟨PKind.z, [.var "j", .add (.var "j") (.lit 1)]⟩))
    (.seq (.stmt (.magicT (.var "j") (.add (.var "M") (.var "j"))))
      (.stmt (.condFrame [.var "j"] ⟨PKind.x, [.var "j"]⟩)))

def qpeLoop : QecProgS := .forRange "j" (.lit 0) (.var "k") qpeBody

/-- **MERGES = 2k**, at every `k`, computed without expanding the loop. -/
theorem qpeLoop_merges (k : Nat) :
    progMerges (fun t => if t = "k" then k else 0) qpeLoop = k * 2 := rfl

/-- **ROUNDS = 27 × 2k** at `d = 27`, from the contract. -/
theorem qpeLoop_rounds (k : Nat) :
    progRounds stripRouting 27 (fun t => if t = "k" then k else 0) qpeLoop = 27 * (k * 2) := by
  rw [progRounds_eq stripRouting stripRouting_ok, qpeLoop_merges]

/-- **★ ROUTING PEAK = 54, INDEPENDENT OF `k`.**  Two patches per merge, a width-27 channel each.
The loop runs a million times and still needs 54 routing qubits — the fact that makes the audit
meaningful rather than a sum. -/
theorem qpeLoop_routing_peak : progPeakRouting stripRouting 27 qpeLoop = 54 := rfl

/-- **THE AUDIT LINE.**  Physical qubits at `d = 27` on a board of `D` data qubits, at every `k`. -/
theorem qpeLoop_phys_qubits (D : Nat) :
    progPhysQubits stripRouting 27 D qpeLoop = D + 54 := rfl

/-! ## §8. THE GATE. -/

#verify_clean stripRouting_ok
#verify_clean progMerges_forRange
#verify_clean peak_routing_loop_invariant
#verify_clean progRounds_eq
#verify_clean progPhysQubits_mono
#verify_clean merges_counts_merges
#verify_clean frame_costs_nothing
#verify_clean tally_is_program_dependent
#verify_clean routing_depends_on_arity
#verify_clean arity_reads_the_operator
#verify_clean loop_count_reaches_tally
#verify_clean qpeLoop_merges
#verify_clean qpeLoop_rounds
#verify_clean qpeLoop_routing_peak
#verify_clean qpeLoop_phys_qubits

end FormalRV.QEC.Parametric
