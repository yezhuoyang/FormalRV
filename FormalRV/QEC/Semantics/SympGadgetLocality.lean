/-
  FormalRV.QEC.Semantics.SympGadgetLocality
  ─────────────────────────────────────────
  **★★★★★★ THE MISSING CLAUSE, AND THE GADGET IT REJECTS.**

  ## ⚠ THE DEFECT THIS CLOSES

  `SympGadget.verify`'s ten clauses accept a gadget that is not surgery at all: write the target
  logicals in DIRECTLY as extra merged generators, and bolt on an ancilla no check couples to.  §3
  ships that gadget on the real `lp15` and proves `verify = true` for it.

  This is not an oversight in one clause.  An audit established the stronger fact
  (`notes/ParallelPPM/`, Thm. `rejector` and Thm. `locality-extrahom`):

  > **No predicate built from ranks, kernels or images of the merged blocks can reject it** — and,
  > more sharply, no HOMOLOGICAL invariant can either, because a change of basis on the added-check
  > space preserves the mapping cone up to chain isomorphism while changing row weights arbitrarily.

  So the rejector must be a statement about the BASIS, which homology forgets.  That statement is
  locality.

  ## ★ THE CLAUSE

  Cain–Xu restrict attention to protocols "in which `f'ᵀ_X` has the structure that a subset of
  qubits in `Q` is connected ONE-TO-ONE with a subset of X-checks in `S'_X`" (`main.tex:435`).  That
  reads like a scoping convenience.  §2 shows it is load-bearing for soundness: without it a direct
  joint logical measurement — the very thing surgery exists to avoid — satisfies every algebraic
  condition, including the paper's own merging requirement.

  We state it on this carrier as: every merged generator either RESTATES a declared data
  stabilizer, or touches AT MOST ONE data qubit.  The first disjunct is what lets a legitimately
  DEFORMED data check through (its data part is the original check, at full weight); the second is
  the one-to-one condition on the added checks.

  ## ★★ AND THE PAYOFF FROM `GF2Witness`

  §5 converts the shipped decode recipes into genuine membership PROOFS.  `recipeOK` already checks
  `row_combination rec mergedS = lift target` — which is exactly a `memWitness`.  So
  `lpBatch2_measures_genuinely` states, mathematically and with **no uninterpreted primitive
  anywhere in its proof**, that the shipped `t = 2` parallel gadget's targets lie in the merged
  group.  That is the first statement of its kind in this development: every earlier one bottomed
  out in `inRowspace`, which has no soundness theorem.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.BatchDecode
import FormalRV.QEC.GF2Witness
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Loc

open FormalRV.QEC
open FormalRV.Framework.LDPC
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.Symp.SympGadget
open FormalRV.QEC.Codes.LP.Basis (lp15)
open FormalRV.QEC.Semantics.LPSuite
open FormalRV.QEC.Semantics.BD (recipeOK recipe_reconstructs_each_target lpX0Recipe lpX0Recipe_ok
  lpBatch2Recipe lpBatch2Recipe_ok)

/-! ## §1. ★★★ THE LOCALITY CLAUSE. -/

/-- How many DATA qubits a merged generator touches. -/
def dataWeight (g : SympGadget) (r : SPauli) : Nat := sympRowWeight g.dataN (g.dataPart r)

/-- **★★★ LOCALITY.**  Every merged generator either restates a declared data stabilizer, or
touches at most one data qubit.

The first disjunct admits a DEFORMED data check — Cain–Xu's `f_Z ≠ 0` is forced, and such a row
carries the original check's full data weight.  The second is the paper's one-to-one condition on
the added checks (`main.tex:435`). -/
def localityOK (g : SympGadget) : Bool :=
  g.mergedS.all (fun r => decide (g.dataPart r ∈ g.dataS) || decide (dataWeight g r ≤ 1))

/-- The strengthened checker. -/
def verifyLocal (g : SympGadget) : Bool := g.verify && localityOK g

/-- **★★ THE CLAUSE, EXTRACTED.**  ∀ gadget, ∀ merged row — this is what a consumer may rely on. -/
theorem localityOK_row {g : SympGadget} (h : localityOK g = true)
    {r : SPauli} (hr : r ∈ g.mergedS) :
    g.dataPart r ∈ g.dataS ∨ dataWeight g r ≤ 1 := by
  have := (List.all_eq_true.mp h) r hr
  rcases Bool.or_eq_true_iff.mp this with h1 | h2
  · exact Or.inl (of_decide_eq_true h1)
  · exact Or.inr (of_decide_eq_true h2)

theorem verifyLocal_verify {g : SympGadget} (h : verifyLocal g = true) : g.verify = true :=
  ((Bool.and_eq_true _ _).mp h).1

theorem verifyLocal_locality {g : SympGadget} (h : verifyLocal g = true) : localityOK g = true :=
  ((Bool.and_eq_true _ _).mp h).2

/-! ## §2. ★★★ THE FAKE GADGET — WRITTEN ON THE REAL CODE.

`directWrite` measures `X̄₀ = X₂X₃` of `lp15` by declaring it an extra merged generator, and adds
one ancilla qubit carrying a weight-one X-check that NO other generator touches.  There is no
coupling and no deformation (`f_Z = 0` is consistent precisely because `X̄₀` is a logical, hence
already commutes with every Z-check). -/

def directWrite : SympGadget :=
  { dataN := 15
    dataS := lp15S
    ancillaN := 1
    mergedS :=
      lp15.hx.map (fun r => (r ++ zero_vec 1) ++ zero_vec 16)
      ++ [ (ind 15 [2,3] ++ [false]) ++ zero_vec 16
         , (zero_vec 15 ++ [true]) ++ zero_vec 16 ]
      ++ lp15.hz.map (fun r => zero_vec 16 ++ (r ++ zero_vec 1))
    targets := [ xType 15 (ind 15 [2,3]) ]
    qldpcBound := 4
    detachZ := [true] }

/-- **⚠★★★★★ THE TEN-CLAUSE CHECKER ACCEPTS IT.**  On the genuine `lp15`, not a toy. -/
theorem directWrite_passes_verify : directWrite.verify = true := by decide

/-- **⚠★★★ AND IT PASSES EVERY CLAUSE SEPARATELY** — so the acceptance is not an artefact of one
weak conjunct.  This is the attribution the negative control needs. -/
theorem directWrite_passes_each :
    directWrite.shapeOK = true ∧ directWrite.dataIsotropicOK = true
    ∧ directWrite.mergedIsotropicOK = true ∧ directWrite.measuresOK = true
    ∧ directWrite.releaseOK = true ∧ directWrite.ancZSaturatedOK = true
    ∧ directWrite.independentModStabOK = true ∧ directWrite.targetsAreLogicalOK = true
    ∧ directWrite.nontrivialOK = true ∧ directWrite.qldpcOK = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide⟩

/-- **★★★★★ AND LOCALITY REJECTS IT.**  The written-in generator has data weight `2` and is not a
declared stabilizer of `lp15`. -/
theorem directWrite_fails_locality : localityOK directWrite = false := by decide

theorem directWrite_refused : verifyLocal directWrite = false := by
  unfold verifyLocal
  rw [directWrite_fails_locality]
  exact Bool.and_false _

/-- **★★★ THE SEPARATION, IN ONE STATEMENT.**  `directWrite` is accepted by every algebraic clause
and refused by exactly one non-algebraic one. -/
theorem locality_is_the_only_rejector :
    directWrite.verify = true ∧ localityOK directWrite = false :=
  ⟨directWrite_passes_verify, directWrite_fails_locality⟩

/-! ## §3. ★★★ THE CLAUSE DOES NOT OVER-REJECT.

A clause that refused legitimate gadgets would be worse than none.  Every gadget the development
ships passes it — including `lpZ0` (dual type), `lpMixed` (a `Z̄ᵢP̄` instruction shape) and
`lpCross2` (two blocks), and including the DEFORMED classes whose data checks carry full weight. -/

theorem lp15GraphGadget_local : localityOK lp15GraphGadget = true := by decide
theorem lpX0_local : localityOK lpX0 = true := by decide
theorem lpBatch2_local : localityOK lpBatch2 = true := by decide
theorem lpZ0_local : localityOK lpZ0 = true := by decide
theorem lpMixed_local : localityOK lpMixed = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem lpCross2_local : localityOK lpCross2 = true := by decide

/-- **★★★ THE WHOLE SUITE SURVIVES THE STRENGTHENED CHECKER.** -/
theorem suite_verifiesLocal :
    verifyLocal lpX0 = true ∧ verifyLocal lpBatch2 = true ∧ verifyLocal lpZ0 = true
    ∧ verifyLocal lpMixed = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [verifyLocal, lpX0_verifies, lpX0_local]; rfl
  · rw [verifyLocal, lpBatch2_verifies, lpBatch2_local]; rfl
  · rw [verifyLocal, lpZ0_verifies, lpZ0_local]; rfl
  · rw [verifyLocal, lpMixed_verifies, lpMixed_local]; rfl

/-! ## §4. ★★★ THE `lpS` / `lp15` SEAM.

`LPGadgetSuite` hand-transcribes the code's checks as symplectic literals.  Nothing tied those
literals to the CONSTRUCTED lifted-product code, so every `verify` verdict in the suite rode on an
unstated assumption.  `lp15S` is built from `lp15.hx`/`lp15.hz` directly, so the seam is exactly
this equation. -/

/-- **★★★★★ THE HAND-TRANSCRIBED MATRIX IS THE CONSTRUCTED CODE'S.**  Closed instance. -/
theorem lpS_eq_lp15S : lpS 15 = lp15S := by decide

/-- **★★★ HENCE THE SUITE'S GADGETS ARE GADGETS ON THE LIFTED-PRODUCT CODE**, not on a lookalike:
their declared data stabilizers are `lp15`'s own, via the constructor. -/
theorem lpBatch2_dataS_is_lp15 : lpBatch2.dataS = lp15S := by
  show lpS 15 = lp15S
  exact lpS_eq_lp15S

theorem lpX0_dataS_is_lp15 : lpX0.dataS = lp15S := by
  show lpS 15 = lp15S
  exact lpS_eq_lp15S

/-! ## §5. ★★★★★ THE PAYOFF: MEMBERSHIP WITHOUT AN UNINTERPRETED PRIMITIVE.

`measuresOK` says `inRowspace g.mergedS (lift target) = true` — a Boolean produced by a Gaussian
elimination with no soundness theorem.  The decode recipe says something strictly better and
already checked: `row_combination rec g.mergedS = lift target`.  That is a `memWitness`, so it
yields the MATHEMATICAL statement. -/

/-- **★★★ A CHECKED RECIPE IS A MEMBERSHIP PROOF.**  ∀ gadget, ∀ recipe, ∀ target index. -/
theorem recipe_gives_membership (g : SympGadget) (rec : List BoolVec)
    (h : recipeOK g rec = true) (i : Nat) (hi : i < g.targets.length) :
    InRowspace g.mergedS (g.lift (g.targets.getD i [])) :=
  ⟨rec.getD i [], recipe_reconstructs_each_target g rec h i hi⟩

/-- **★★★★★ THE SHIPPED `t = 2` PARALLEL GADGET MEASURES BOTH LOGICALS — MATHEMATICALLY.**

`InRowspace` is the ∃-statement, not a decision procedure: this says there EXISTS a combination of
`lpBatch2`'s merged generators equal to each lifted target.  Nothing in the proof calls `rank`,
`rowReduce` or `inRowspace`. -/
theorem lpBatch2_measures_genuinely (i : Nat) (hi : i < lpBatch2.targets.length) :
    InRowspace lpBatch2.mergedS (lpBatch2.lift (lpBatch2.targets.getD i [])) :=
  recipe_gives_membership lpBatch2 lpBatch2Recipe lpBatch2Recipe_ok i hi

theorem lpX0_measures_genuinely (i : Nat) (hi : i < lpX0.targets.length) :
    InRowspace lpX0.mergedS (lpX0.lift (lpX0.targets.getD i [])) :=
  recipe_gives_membership lpX0 lpX0Recipe lpX0Recipe_ok i hi

/-- **★★★★★ THE HEADLINE, ASSEMBLED.**  On the constructed lifted-product code `lp15`: the shipped
`t = 2` gadget passes the STRENGTHENED checker, its data stabilizers are `lp15`'s own, and both of
its targets are provably in the merged group — the last with no uninterpreted primitive in the
proof. -/
theorem lpBatch2_certified :
    verifyLocal lpBatch2 = true
    ∧ lpBatch2.dataS = lp15S
    ∧ (∀ i, i < lpBatch2.targets.length →
        InRowspace lpBatch2.mergedS (lpBatch2.lift (lpBatch2.targets.getD i []))) := by
  refine ⟨?_, lpBatch2_dataS_is_lp15, fun i hi => lpBatch2_measures_genuinely i hi⟩
  rw [verifyLocal, lpBatch2_verifies, lpBatch2_local]; rfl

/-! ## §6. ⚠ WHAT IS STILL NOT CLOSED.

Stated as a theorem so it cannot be forgotten: locality is a condition on the CHOSEN BASIS of the
added-check space, and the note proves no homological invariant can express it.  It is therefore
not derivable from any of the other clauses — which is exactly why it had to be added, and also why
adding it does not make the checker complete.  What remains absent is the STATE layer: nothing here
says a merged generator is ever measured, or with what probability. -/

/-- **⚠★★ THE CHECKER IS STILL BLIND TO STATES.**  Both a genuine and a fake gadget name the same
target; the checker separates them, but neither statement is about a quantum state.  Exhibited so
the reader cannot mistake `verifyLocal = true` for a measurement claim. -/
theorem checker_is_not_a_measurement_claim :
    directWrite.targets = [ xType 15 (ind 15 [2,3]) ]
    ∧ lpX0.targets = [ xType 15 (ind 15 [2,3]) ]
    ∧ verifyLocal directWrite = false
    ∧ verifyLocal lpX0 = true := by
  refine ⟨rfl, by decide, directWrite_refused, ?_⟩
  rw [verifyLocal, lpX0_verifies, lpX0_local]; rfl

/-! ## §8. ★★★ THE PIPELINE, MINIMISED.

A checker should be as small as it can be while still being sound.  `measuresOK` is not:
it computes, via `inRowspace` — an algorithm with **no soundness theorem** (`GF2Rank.lean` has
zero) — exactly the fact the decode recipe already WITNESSES.  Running both is a redundant check,
and the redundant one is the weaker: the recipe yields a mathematical statement, `measuresOK`
yields a `Bool`.

So the minimal set DROPS `measuresOK` and keeps the recipe. -/

/-- **THE MINIMAL SOUND CLAUSE SET**: nine structural clauses, plus locality, plus a witnessed
recipe.  `measuresOK` is deliberately absent. -/
def verifyMin (g : SympGadget) (rec : List BoolVec) : Bool :=
  g.shapeOK && g.dataIsotropicOK && g.mergedIsotropicOK
    && g.releaseOK && g.ancZSaturatedOK && g.independentModStabOK
    && g.targetsAreLogicalOK && g.nontrivialOK && g.qldpcOK
    && localityOK g && recipeOK g rec

theorem verifyMin_recipe {g : SympGadget} {rec : List BoolVec} (h : verifyMin g rec = true) :
    recipeOK g rec = true := ((Bool.and_eq_true _ _).mp h).2

theorem verifyMin_locality {g : SympGadget} {rec : List BoolVec} (h : verifyMin g rec = true) :
    localityOK g = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2

/-- **★★★ NOTHING IS LOST BY DROPPING `measuresOK`.**  Its entire content — every declared target
lies in the merged group — follows from the recipe, and follows as a PROOF rather than as the
output of an unverified decision procedure. -/
theorem verifyMin_gives_membership {g : SympGadget} {rec : List BoolVec}
    (h : verifyMin g rec = true) (i : Nat) (hi : i < g.targets.length) :
    InRowspace g.mergedS (g.lift (g.targets.getD i [])) :=
  recipe_gives_membership g rec (verifyMin_recipe h) i hi

/-- **★★★★★ THE SHIPPED `t = 2` PARALLEL GADGET PASSES THE MINIMAL CHECKER**, and the fake still
does not — so the simplification removed a redundant clause without weakening the separation. -/
theorem lpBatch2_verifyMin : verifyMin lpBatch2 lpBatch2Recipe = true := by decide

theorem directWrite_fails_verifyMin (rec : List BoolVec) : verifyMin directWrite rec = false := by
  unfold verifyMin
  rw [directWrite_fails_locality]
  simp

/-- **★★ AND THE MINIMAL CHECKER STILL DELIVERS THE FULL GUARANTEE** on the real code: locality,
membership of both targets, and the data stabilizers being `lp15`'s own. -/
theorem lpBatch2_certified_minimal :
    localityOK lpBatch2 = true
    ∧ lpBatch2.dataS = lp15S
    ∧ (∀ i, i < lpBatch2.targets.length →
        InRowspace lpBatch2.mergedS (lpBatch2.lift (lpBatch2.targets.getD i []))) :=
  ⟨verifyMin_locality lpBatch2_verifyMin, lpBatch2_dataS_is_lp15,
   fun i hi => verifyMin_gives_membership lpBatch2_verifyMin i hi⟩

/-! ## §7. THE GATE. -/

#verify_clean localityOK_row
#verify_clean verifyLocal_verify
#verify_clean verifyLocal_locality
#verify_clean directWrite_passes_verify
#verify_clean directWrite_passes_each
#verify_clean directWrite_fails_locality
#verify_clean directWrite_refused
#verify_clean locality_is_the_only_rejector
#verify_clean lp15GraphGadget_local
#verify_clean lpX0_local
#verify_clean lpBatch2_local
#verify_clean lpZ0_local
#verify_clean lpMixed_local
#verify_clean lpCross2_local
#verify_clean suite_verifiesLocal
#verify_clean lpS_eq_lp15S
#verify_clean lpBatch2_dataS_is_lp15
#verify_clean lpX0_dataS_is_lp15
#verify_clean recipe_gives_membership
#verify_clean lpBatch2_measures_genuinely
#verify_clean lpX0_measures_genuinely
#verify_clean lpBatch2_certified
#verify_clean verifyMin_recipe
#verify_clean verifyMin_locality
#verify_clean verifyMin_gives_membership
#verify_clean lpBatch2_verifyMin
#verify_clean directWrite_fails_verifyMin
#verify_clean lpBatch2_certified_minimal
#verify_clean checker_is_not_a_measurement_claim

end FormalRV.QEC.Semantics.Loc
