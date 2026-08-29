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

end FormalRV.Audit.SemanticEnforcement
