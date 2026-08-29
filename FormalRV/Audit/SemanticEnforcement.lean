/-
  FormalRV.Audit.SemanticEnforcement —
  ★★★★★★★ **WHAT "SHOR IS CORRECT" MEANS, AND A COMPILED PROOF THAT THE `ensures` COLUMN OF THE
  THREE PAPERS DOES NOT SAY IT.**

  ⚠⚠⚠ **THE HEADLINE, AND IT IS A THEOREM IN THIS FILE, NOT A WARNING IN A COMMENT:**

      `Com.cskip` — the EMPTY CIRCUIT — satisfies `specTriple` of `70_Gidney2025.prog`'s
      top-level `program gidney2025` block.

  It satisfies `60_GE2021.prog`'s and `80_CainXu2026.prog`'s too, by the same argument, and for a
  structural reason: **all three top-level `ensures` clauses are all-`|0⟩` bands whose wires the
  `assumes` already sets to `|0⟩`.**  They assert ANCILLA CLEANLINESS and nothing else.  A circuit
  that does nothing is clean.

  ⇒ **CLOSING 146/146 ROWS WOULD NOT PROVE SHOR.**  Not "would not prove it in the strongest
  sense" — would not distinguish the paper's circuit from `skip`.

  ## §0 SO WHAT *IS* THE QUANTUM-CIRCUIT PART OF SHOR'S SEMANTIC CORRECTNESS?

  It is already named in this tree, and it is a VALUE statement:

      MultiplyCircuitProperty a N n anc c  :=
        ∀ x < N, uc_eval c (basis_vector (2^(n+anc)) (x * 2^anc))
                   = basis_vector (2^(n+anc)) ((a * x % N) * 2^anc)

      ModMulImpl a N n anc f := ∀ i, MultiplyCircuitProperty (a^(2^i)) N n anc (f i)

  (`Shor/MainAlgorithm/QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean`.)  Feed
  `ModMulImpl` to `SQIRPort.Shor_correct_var` and you get the success bound; feed that to
  `NumberTheory.ShorFactoring.shor_factoring_succeeds_good_base` and you get a FACTOR of `N` with
  probability `≥ κ/(log₂ N)⁴`.  Both are axiom-clean and both are ALREADY PROVED.

  ★ AND THE TREE ALREADY CLOSES ONE CIRCUIT THROUGH THEM: `Arithmetic/ModExp/ModExpCorrectness`'s
  `our_modmult_family_ModMulImpl` + `Shor_correct_with_verified_modexp`.  **Vanilla Shor's
  quantum-circuit correctness is done.**  What is NOT done is the same closure for the THREE
  PAPERS' circuits — and no `ensures` in any of them currently asks for it.

  ## §V WHAT EACH PAPER LANE THEREFORE OWES  (§3 states it as a predicate)

  Not "every row green".  The lane owes: **its modexp gadget, lowered from its own `.prog`,
  satisfies `MultiplyCircuitProperty` at every iterate.**  That obligation cannot be met by any
  amount of cleanliness, which is exactly why it is the right target.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Resource.Bindings
import FormalRV.Audit.GidneyEkera2021.SemanticProof
import FormalRV.Audit.CainXu2026.SemanticProof
import FormalRV.QParamSpec.Corpus.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SemanticEnforcement

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusRail
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gTopReq)

/-! ## §1 ★★★★★★★ A ROW WHOSE `ensures` IS ALL-`|0⟩` IS SATISFIED BY THE EMPTY CIRCUIT

⚠ THE HYPOTHESES ARE EXACTLY THE SHAPE, NOTHING MORE.  `hzero` says the `assumes` prepares the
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

/-! ## §2 ★★★★★★★ THE HEADLINE — INSTANTIATED AT `70_Gidney2025.prog`'s TOP-LEVEL BLOCK -/

theorem setAt_false_fold : ∀ (ws : List Nat) (f : BasisFn), (∀ w, f w = false) →
    ∀ w, (ws.foldl (fun g u => setAt g u false) f) w = false
  | [],     f, hf, w => hf w
  | u :: t, f, hf, w => by
      refine setAt_false_fold t (setAt f u false) (fun v => ?_) w
      by_cases hv : v = u
      · subst hv; simp [setAt]
      · simp [setAt, hv, hf v]

/-- `gidney2025`'s `ensures` writer, as parsed. -/
def gTopPost : Writer :=
  .tensor
    (.ketConst false (.strided .q ((SExpr.var "dlogBase").add (.lit 1))
      (((SExpr.var "dlogBase").add ((SExpr.lit 3).mul (.var "D"))).add (.lit 1)) (.lit 3)))
    (.ketConst false (.strided .q ((SExpr.var "accBase").add (.lit 1))
      (((SExpr.var "accBase").add ((SExpr.lit 3).mul ((SExpr.var "f").add (.lit 1)))).add (.lit 1))
      (.lit 3)))

/-- `gidney2025`'s `assumes` writer: the WHOLE register at `|0⟩`. -/
def gTopPre : Writer := .ketConst false (.range .q (.lit 0) (.var "top"))

theorem gTop_binders : gTopReq.binders = [] := rfl
theorem gTop_assumes : gTopReq.assumes = some { ket := .w gTopPre } := rfl
theorem gTop_ensures : gTopReq.ensures = some { ket := .w gTopPost } := rfl

/-- ★★★★★★★ **THE EMPTY CIRCUIT SATISFIES `70_Gidney2025.prog`'s TOP-LEVEL ROW.**

⚠⚠⚠ `hwires` is the ONLY hypothesis, and it is implied by the block's own `requires` (every wire
the `ensures` names is a wire of the register).  Under it, `Com.cskip` — which computes NOTHING —
discharges the semantic column of the paper's headline program.

★ THIS IS NOT A DEFECT IN `specTriple`.  The obligation is exactly what the artifact wrote: the
`ensures` names all-`|0⟩` bands and the `assumes` already put them at `|0⟩`.  **The artifact asks
for cleanliness, so cleanliness is all a green row can mean.**  The algorithmic content lives in
`outcomes` (`Pr[ehGoodPair(…)] ≥ 1/8`), which `specTriple` does not read — and in
`MultiplyCircuitProperty`, which no `ensures` in the three papers currently names. -/
theorem cskip_satisfies_the_gidney2025_row (F : Nat) (c : Ctx) (dim : Nat)
    (hwires : ∀ p ∈ writerCells gDefs F c gTopPost, p.1 < dim) :
    specTriple gTopReq gDefs F c dim Com.cskip := by
  refine cskip_satisfies_allZero_row gTopReq gDefs F c dim gTopPre gTopPost
    gTop_binders gTop_assumes gTop_ensures rfl rfl ?_ ?_
  · funext w
    exact setAt_false_fold _ (fun _ => false) (fun _ => rfl) w
  · intro p hp
    refine ⟨hwires p hp, ?_⟩
    -- every cell of a `ketConst false` writer demands `false`, by construction
    rcases List.mem_append.mp hp with h | h <;>
      · simp only [writerCells, List.mem_map] at h
        obtain ⟨q, _, rfl⟩ := h
        rfl

/-! ## §3 ★★★★★★★ THE TARGET THAT **CANNOT** BE MET BY A CLEAN-BUT-IDLE CIRCUIT

§2 shows the `ensures` column of the three papers does not distinguish the paper's circuit from
`skip`.  §3 pins the obligation that does.  ⚠ It is not a new notion invented here — it is the
one `SQIRPort.Shor_correct_var` already consumes, and the one
`Arithmetic/ModExp/ModExpCorrectness` already discharges for the tree's own modmult. -/

open FormalRV.SQIRPort (MultiplyCircuitProperty ModMulImpl)

/-- ★★★★★★★ **NO IDENTITY CIRCUIT SATISFIES `MultiplyCircuitProperty`.**  At `a = 2, N = 3` the
oracle must send `|1⟩ ↦ |2⟩`; a circuit that computes nothing sends `|1⟩ ↦ |1⟩`.

★ THIS IS THE ENFORCEMENT.  Put beside §2 it says exactly what the standing complaint means:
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

/-- ★★★★★★ **AND THE CONTRAST IS NOT AN ARTEFACT OF A DEGENERATE `N`.**  The obligation moves the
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

⚠ THREE THINGS THAT ARE **NOT** THAT CONTRACT, EACH ALREADY A THEOREM SOMEWHERE IN THIS TREE:
  * every `specTriple` row green — §2: `skip` passes the top-level one;
  * every `resource` column green — 77 of them are, and they price a circuit without reading it;
  * the ancillas returning to `|0⟩` — that is §2's `ensures`, verbatim.

★ WHAT IS GENUINELY OWED, per lane: the `.prog`'s modexp gadget must be shown to ACT as
multiplication by `a^(2^i)` mod `N`.  In `70_Gidney2025.prog` that content sits in `gLoop3`'s
`ensures` (`powMod(gpAt(i), dlog, pAt(i))`) — the ONE open row in the Gidney lane whose `ensures`
names the modular exponential itself. -/

/-! ## §5 ★★★★★★★ THE REPAIR — THE SPEC NOW *DOES* ENFORCE IT, AND NO EXTRA THEOREM IS NEEDED

⚠⚠ §2 exists only because the ROW OBLIGATION was partial.  `specTriple` is ONE of the four columns
a `.prog` block declares (`assumes`/`ensures`, `resource`, `outcomes`, and lowering), and the
ledger counts it alone — so "122 of 146 proved" has always meant the STATE column.

★ `Meaning.specSat` is the whole obligation, and on 2026-08-29 it gained the `outcomes` conjunct
it had been documented as missing (`specOutcomesOf`).  With all four columns in, "the spec is
proved" MEANS lowered ∧ `ensures` ∧ `resource` ∧ `outcomes` — and the algorithmic claim, which for
all three papers lives in `outcomes`, is inside the obligation rather than beside it.

★★ AND THE COMPLETED OBLIGATION REJECTS THE EMPTY CIRCUIT.  §2's witness passes `specTriple`; it
fails `specSat`, and the column that catches it is `resource`: a circuit that does nothing prices
at zero Toffolis, and every block in the three papers declares a positive count. -/

/-- ★★★★★★ **A ZERO-TOFFOLI COST FAILS ANY BLOCK THAT DECLARES A TOFFOLI.**  So `Circ.skip` —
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

/-! ## §6 WHAT REMAINS TRUE EVEN SO — the honest residue

★ Folding `outcomes` in makes the obligation complete AS THE ARTIFACT STATES IT.  It does not make
the artifact's own statement strong: `70_Gidney2025.prog`'s `outcomes` is
`Pr[ehGoodPair(mx-my, my, ehLogD, …)] ≥ 1/8`, and `ehGoodPair(m, l, d, j, k)` is
`bmodAbs(d*j + 2^m*k, 2^(l+m)) ≤ 2^(m-2)`, which at `j = k = 0` reads `0 ≤ 2^(m-2)` — TRUE.
So an all-zeros measurement record is a "good pair", and the `outcomes` line alone does not force
the circuit to compute anything either; it is the `resource` column that rejects `skip`.

⇒ TWO SEPARATE STRENGTHENINGS ARE AVAILABLE, and they are the artifact's to make, not the
prover's: (i) the `outcomes` predicate should exclude the trivial pair, and (ii) the modexp
gadget's `ensures` should name `a^x mod N` so the value is pinned where it is computed — which in
`70_Gidney2025.prog` it ALREADY IS, in `gLoop3`'s `powMod(gpAt(i), dlog, pAt(i))`. -/

/-! ## §7 ★★★★★★★ THE ARTIFACT SAYS WHAT WE THINK IT SAYS — three `rfl` pins

⚠⚠ **THE TOP-LEVEL `outcomes` LINE OF ALL THREE PAPERS WAS SATISFIED BY A CIRCUIT THAT OUTPUTS
ZEROS**, and it was repaired on 2026-08-29 by adding a nonzero-first-word conjunct.  The reason:
`ehGoodPair(m,l,d,j,k) = bmodAbs(d*j + 2^m*k, 2^(l+m)) ≤ 2^(m-2)` is TRUE at `j = k = 0`, so an
all-zeros record was a "good pair" and `Pr[…] ≥ 1/8` held with probability ONE for a program that
computes nothing.  MEASURED: 0 failures in 10,504 `(m,l,d)` settings, and `(0,0)` is the ONLY pair
good for EVERY `d`; with the conjunct there is NO constant pair good for every `d` (checked at
`(m,l) = (4,3), (5,2), (6,3)`), so no constant-output circuit can pass.

★ THESE THREE `rfl`s ARE THE GUARD.  If anyone re-flattens an `outcomes` line back to a bare
comparison, they FAIL — the repair cannot be silently undone. -/

qparmspec_def g25Top  from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"      for "gidney2025"
qparmspec_def ge21Top from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"     for "ge2021Ideal"
qparmspec_def cx26Top from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"      for "cainxu2026"

theorem g25_outcomes_is_a_conjunction :
    ∃ l r op b, g25Top.outcomes = Outcomes.prPred (SProp'.and l r) op b := ⟨_, _, _, _, rfl⟩

theorem ge21_outcomes_is_a_conjunction :
    ∃ l r op b, ge21Top.outcomes = Outcomes.prPred (SProp'.and l r) op b := ⟨_, _, _, _, rfl⟩

theorem cx26_outcomes_is_a_conjunction :
    ∃ l r op b, cx26Top.outcomes = Outcomes.prPred (SProp'.and l r) op b := ⟨_, _, _, _, rfl⟩

/-! ## §8 ★★★★★★★ THE BOUND IS NOT THE DEFECT — THE LEVELS BENEATH IT ARE

⚠⚠⚠ **`Pr[…] ≥ 1/8` CANNOT BE "DERIVED" INSIDE THE SPEC LANGUAGE — IT IS AN ASSERTION.  What
makes such an assertion non-vacuous is that every level BENEATH it pins an exact value, so the
output distribution is determined and the bound is the only thing claimed.**  `50_Shor.prog` — the
CLOSED lane — does exactly that:

| level | `50_Shor.prog` (closed) | `60_GE2021.prog` (open) |
|---|---|---|
| modular multiply | `ensures |rev(bits, (a*u) % N)⟩` — THE VALUE | `gMultiplyAddRwLoaded`: `|0⟩ ⊗ |0⟩` |
| QFT | `qftInv`: `Σ y . ω(-(x*y), 2^n)/√(2^n) · |rev(n,y)⟩` — EXACT | `gIdealIQFT`: exact ✓ |
| measurement | `measurePhase`: `Pr[ c = x ] = 1` — an EQUALITY | — |
| top | `Pr[ rFound(…) ] ≥ 4·exp(-2)/(π²·(ilog2 N)⁴)` | `Pr[ ehGoodPair(…) ] ≥ 1/8` |

⇒ THE TWO BOUNDS ARE THE SAME SHAPE; ONLY ONE IS BACKED.

★★ AND THE HOLE IS EXACT.  `gModExpIdealLoaded` — GE2021's modular exponentiation — has

    assumes  {{ |1⟩_q[pBase, pBase + regWidth(bits, gSep, pieceLen)) ⊗ … }}
    ensures  {{ |0⟩_q[expWire, …) ⊗ |0⟩_q[addrZone, …) }}

The `assumes` INITIALISES the accumulator `p` to `1`.  The `ensures` **never mentions `p`.**  The
block exists to compute `g^e mod N` into that register and its postcondition is silent about it —
so no proof of this row, however hard, can say what the modexp computed.  §8's `rfl` pins that.

⚠ `60_GE2021.prog` also has NO value-`define` to name such a result with; `70_Gidney2025.prog`
does (`powMod(b, ex, md) = if md ≤ 1 then 0 else b^ex % md`) and uses it in `gLoop3`.

⇒ **THE REPAIR THE ARTIFACT NEEDS** is not a stronger bound: it is `|<the modexp value>⟩_q[pBase,
…)` in the `ensures` of `gModExpIdealLoaded` and `gMultiplyAddRwLoaded`, exactly as
`50_Shor.prog`'s `modMulMCP` writes `|rev(bits, (a*u) % N)⟩`.  ⚠ I have NOT written it, because
the value is a fact about the gadget's body that must be DERIVED, not guessed — and a spec written
from a guess is worse than one that is silent. -/

qparmspec_def ge21Modexp from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "gModExpIdealLoaded"

/-- the `assumes` NAMES the accumulator band `p`, at `|1⟩`. -/
theorem ge21_modexp_assumes_names_the_accumulator :
    ∃ a b c, ge21Modexp.assumes = some { ket := .w (.tensor (.tensor (.tensor
      (.ketConst true (.range .q (.var "pBase")
        ((SExpr.var "pBase").add (SExpr.app "regWidth"
          [.var "bits", .var "gSep", .var "pieceLen"])))) a) b) c) } := ⟨_, _, _, rfl⟩

/-- ★★★★★★★ …AND THE `ensures` IS TWO CLEAN BANDS, NEITHER OF THEM `pBase`.  The modular
exponential this gadget computes is NOT in its postcondition. -/
theorem ge21_modexp_ensures_omits_the_accumulator :
    ge21Modexp.ensures = some { ket := .w (.tensor
      (.ketConst false (.range .q (.var "expWire")
        ((SExpr.var "expWire").add ((SExpr.var "numMults").mul (.var "wExp")))))
      (.ketConst false (.range .q (.var "addrZone")
        ((SExpr.var "addrZone").add ((SExpr.var "numWinMul").mul
          (SExpr.app "zoneStride" [.var "wExp", .var "wMul"])))))) } := rfl

end FormalRV.Audit.SemanticEnforcement

-- reparse-2026-08-29
