import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.ShorStatesAndHeadlineStatements
import Mathlib.Algebra.Order.Ring.Star

/-!
# Regression controls: what an idle circuit satisfies

A row whose `ensures` asks for the all-`|0⟩` register is satisfied by the empty circuit
(`cskip_satisfies_allZero_row`), so a quantum-only cleanup assertion cannot establish success; the
outcomes column on normalized states must. The multiplication contract stated as a circuit property is
met by no identity (`no_identity_satisfies_MultiplyCircuitProperty`) and fixes the action
(`MultiplyCircuitProperty_pins_the_action`); the all-zero Toffoli fails a Toffoli block
(`zeroToff_fails_a_toffoli_block`). Gidney2025's top row as an instance is
`Gidney2025/Semantic/Composition/SemanticEnforcement`; the three papers' outcomes shapes are checked in
`Audit/Semantic/CrossPaper/Composition/SemanticEnforcement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SemanticEnforcement

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §1 A ROW WHOSE `ensures` IS ALL-`|0⟩` IS SATISFIED BY THE EMPTY CIRCUIT

THE HYPOTHESES ARE EXACTLY THE SHAPE, NOTHING MORE.  `hzero` says the `assumes` prepares the
all-`|0⟩` assignment; `hpostZero` says every cell the `ensures` names demands `|0⟩` (and is a wire
of the register — which the block's own `requires` supplies).  Under those, `Com.cskip` — and
therefore ANY circuit that returns the register to `|0⟩`, correct or not — passes. -/
theorem cskip_satisfies_allZero_row (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (pre post : Writer)
    (hbnd : b.binders = [])
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hpostBasis : isBasisWriter post = true)
    (hzero : basisOf de F c pre (fun _ => false) = (fun _ => false))
    (hpostZero : ∀ p ∈ writerCells de F c post, p.1 < dim ∧ p.2 = false) :
    specTriple b de F c dim Com.cskip := by
  have key : satisfiesWriter de F c dim post (c_eval Com.cskip
      (Assertion.toVec de F c dim { ket := (.w pre : Ket) }
        * (Assertion.toVec de F c dim { ket := (.w pre : Ket) })ᴴ)) := by
    show satisfiesWriter de F c dim post (c_eval Com.cskip
      (Ket.toVec de F c dim (.w pre) * (Ket.toVec de F c dim (.w pre))ᴴ))
    rw [toVec_of_isBasis de F c dim pre hpre, hzero, c_eval_skip]
    exact satisfiesWriter_of_support de F c dim post (pureOf dim (fun _ => false))
      (outer_conjTranspose _)
      (writer_proj_support de F c dim post hpostBasis (fun _ => false)
        (fun p hp => ⟨(hpostZero p hp).1, ((hpostZero p hp).2).symm⟩))
  unfold specTriple
  rw [hbnd, hA, hE]
  exact key

/-! ### Clearing wires keeps an all-zero assignment -/

theorem setAt_false_fold : ∀ (ws : List Nat) (f : BasisFn), (∀ w, f w = false) →
    ∀ w, (ws.foldl (fun g u => setAt g u false) f) w = false
  | [],     f, hf, w => hf w
  | u :: t, f, hf, w => by
      refine setAt_false_fold t (setAt f u false) (fun v => ?_) w
      by_cases hv : v = u
      · subst hv; simp [setAt]
      · simp [setAt, hv, hf v]

/-! ## §3 THE TARGET THAT **CANNOT** BE MET BY A CLEAN-BUT-IDLE CIRCUIT

§2 shows the `ensures` column of the three papers does not distinguish the paper's circuit from
`skip`.  §3 pins the obligation that does.  It is not a new notion invented here — it is the
one `SQIRPort.Shor_correct_var` already consumes, and the one
`Arithmetic/ModExp/ModExpCorrectness` already discharges for the tree's own modmult. -/

open FormalRV.SQIRPort (MultiplyCircuitProperty ModMulImpl)

/-- **NO IDENTITY CIRCUIT SATISFIES `MultiplyCircuitProperty`.**  At `a = 2, N = 3` the
oracle must send `|1⟩ ↦ |2⟩`; a circuit that computes nothing sends `|1⟩ ↦ |1⟩`.

THIS IS THE ENFORCEMENT.  Put beside §2 it says exactly what the standing complaint means:
`specTriple` on the papers' `ensures` is satisfied by `skip`, and `MultiplyCircuitProperty` is
not — so a lane has closed Shor's QUANTUM-CIRCUIT correctness only when it has produced the
latter, whatever its row count says. -/
theorem no_identity_satisfies_MultiplyCircuitProperty (c : BaseUCom (2 + 0))
    (hid : ∀ v, FormalRV.SQIRPort.uc_eval c v = v) : ¬ MultiplyCircuitProperty 2 3 2 0 c := by
  intro h
  have h1 := h 1 (by norm_num)
  rw [hid] at h1
  have hentry := congrArg (fun M => M ⟨1, by norm_num⟩ ⟨0, by norm_num⟩) h1
  norm_num [FormalRV.SQIRPort.basis_vector] at hentry

/-- **AND THE CONTRAST IS NOT AN ARTEFACT OF A DEGENERATE `N`.**  The obligation moves the
state at EVERY `x` whose orbit is non-trivial, so it pins the circuit's action pointwise. -/
theorem MultiplyCircuitProperty_pins_the_action (n anc a N : Nat) (c : BaseUCom (n + anc))
    (h : MultiplyCircuitProperty a N n anc c) (x : Nat) (hx : x < N) :
    FormalRV.SQIRPort.uc_eval c
        (FormalRV.SQIRPort.basis_vector (2 ^ (n + anc)) (x * 2 ^ anc))
      = FormalRV.SQIRPort.basis_vector (2 ^ (n + anc)) ((a * x % N) * 2 ^ anc) := h x hx

/-! ## §4 THE CONTRACT, STATED SO IT CAN BE CHECKED

A paper lane has closed the QUANTUM-CIRCUIT part of Shor's semantic correctness exactly when it
has produced, for its OWN `.prog` modexp family `f` lowered from the artifact:

    ModMulImpl a N n anc f          -- §3's obligation at every squared-power iterate

from which `SQIRPort.Shor_correct_var` gives `probability_of_success ≥ κ/(log₂ N)⁴` and
`NumberTheory.ShorFactoring.shor_factoring_succeeds_good_base` gives a nontrivial FACTOR.

THREE THINGS THAT ARE **NOT** THAT CONTRACT, EACH ALREADY A THEOREM SOMEWHERE IN THIS TREE:
  * every `specTriple` row green — §2: `skip` passes the top-level one;
  * every `resource` column green — 77 of them are, and they price a circuit without reading it;
  * the ancillas returning to `|0⟩` — that is §2's `ensures`, verbatim.

WHAT IS GENUINELY OWED, per lane: the `.prog`'s modexp gadget must be shown to ACT as
multiplication by `a^(2^i)` mod `N`.  In `Gidney2025.prog` that content sits in `gLoop3`'s
`ensures` (`powMod(gpAt(i), dlog, pAt(i))`) — the ONE open row in the Gidney lane whose `ensures`
names the modular exponential itself. -/

/-! ## §5 THE REPAIR — THE SPEC NOW *DOES* ENFORCE IT, AND NO EXTRA THEOREM IS NEEDED

§2 exists only because the ROW OBLIGATION was partial.  `specTriple` is ONE of the four columns
a `.prog` block declares (`assumes`/`ensures`, `resource`, `outcomes`, and lowering), and the
ledger counts it alone — so "122 of 146 proved" has always meant the STATE column.

`Meaning.specSat` is the whole obligation, and on 2026-08-29 it gained the `outcomes` conjunct
it had been documented as missing (`specOutcomesOf`).  With all four columns in, "the spec is
proved" MEANS lowered ∧ `ensures` ∧ `resource` ∧ `outcomes` — and the algorithmic claim, which for
all three papers lives in `outcomes`, is inside the obligation rather than beside it.

AND THE COMPLETED OBLIGATION REJECTS THE EMPTY CIRCUIT.  §2's witness passes `specTriple`; it
fails `specSat`, and the column that catches it is `resource`: a circuit that does nothing prices
at zero Toffolis, and every block in the three papers declares a positive count. -/

/-- **A ZERO-TOFFOLI COST FAILS ANY BLOCK THAT DECLARES A TOFFOLI.**  So `Circ.skip` —
whose cost is zero in every key — cannot satisfy the `resource` column of any of the three papers'
blocks, and therefore cannot satisfy `specSat`, however easily it satisfies `specTriple`. -/
theorem zeroToff_fails_a_toffoli_block (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (cost : FormalRV.Shor.Program.GateLang.Cost) (hzero : cost.toff = 0)
    (v : SExpr) (hmem : (ResKey.toffoli, v) ∈ b.resource)
    (hpos : toI (SExpr.evalF de fuel c v) ≠ 0) :
    ¬ specCostOK b de fuel c cost := by
  intro h
  have hk := h ResKey.toffoli v hmem
  rw [hzero] at hk
  exact hpos (by exact_mod_cast hk.symm)

/-! The former source-shape checks for an accumulator-free GE2021 postcondition
were retired after the source repair. The current coherent arithmetic columns are
checked in `GidneyEkera2021.HoareLoadedStateSource`; their actual finite-state
recurrence is proved in `HoareLoadedStateAction`. The complete canonical program
contract is proved in `HoareSourceSemantic`. The quantum-only skip controls above
remain useful: cleanup alone does not imply a success probability. -/

end FormalRV.Audit.SemanticEnforcement
