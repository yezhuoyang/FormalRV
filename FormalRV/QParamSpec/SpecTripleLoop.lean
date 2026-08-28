/-
  FormalRV.QParamSpec.SpecTripleLoop — **THE SEMANTIC LOOP RULE.**

  ## WHY THIS FILE EXISTS

  `QParamCompose.lean` §S built the SEQUENCE rule for `specTriple` and §F the FRAME lemma.  Measured
  against the RESOURCE judgment in the same file, the semantic column was still missing the rule
  that every paper lane's open rows actually need:

  | form        | RESOURCE (`SpecCost`)               | SEMANTIC (`specTriple`)      |
  |-------------|-------------------------------------|------------------------------|
  | sequence    | `SpecCost.seq`, `.seqAdd`           | `SpecTriple.seqBlind/Full/Writer` |
  | loop        | `SpecCost.unrollAsc`, `.unrollAscSum` | **was MISSING — this file** |
  | frame       | —                                   | `frame_of_commuting_replacement` |

  That gap is what blocks `70_Gidney2025.prog`: its open rows come in `Step`/`Loop` pairs, and each
  `Loop` gadget is literally one `for` over one call —

      gadget gLoop2[q: dlogBase + 3*(D+2), c: cb + (D-cl)*(D+cl-2)](D, cl, modulus, dlogBase, cb):
        for 0 ≤ u < D - cl:
          gLoop2Step(D-1-u, cl, modulus, dlogBase, cb + u*(2*D-2-u)) @ id()

  ## ⚠⚠ THE STANDING RULE THIS FILE OBEYS — NO UNROLLING, NO INLINING

  Owner: *"There is definitely no need to completely destroy the syntactic structure (Such as
  inlining, Loop unrolling) to prove the specs."*  So the trip count `m` is **symbolic throughout**;
  nothing below ever instantiates it at a numeral, and the cell is an arbitrary `g : Nat → BaseCom`.
  `70_Gidney2025` has 50 gadgets and 44 loops — an unrolling proof is exponential in that where a
  citing proof is linear.

  ## THE SHAPE, AND WHY IT IS THE HONEST ONE

  A `for` is not a Hoare loop with ONE invariant: `elabAt` turns it into `unrollAsc`, a LEFT FOLD of
  distinct cells (`Elab.elab_forRange`, by `rfl`), and Gidney's trips genuinely differ — trip `u` of
  `gLoop2` runs `gLoop2Step` at `n = D-1-u` over a band of width `D+1-u`, at classical base
  `cb + u*(2*D-2-u)`.  The invariant therefore has to be **indexed**: a family `S : Nat → DensityMat`
  with `{S k} cell k {S (k+1)}`.  That is `SpecCost.unrollAscSum`'s `cc : Nat → Ctx` discipline
  transposed to the state column, and it is the reason this is `loopChain` and not `loopInvariant`.

  ★ WHAT MAKES IT PROVABLE IS THE SAME ONE DEFINITIONAL FACT §S USES: `c_eval (Com.useq C₁ C₂) ρ`
  **is** `c_eval C₂ (c_eval C₁ ρ)` (`Core/DensitySem.lean:49`).  §1 is then four lines.

  ⚠ **THE CELL HYPOTHESIS IS BOUNDED (`k < m`) AND THE ENV IS WRITTEN ONCE.**  Both traps are on
  record (`loop-rule-cell-hypothesis-must-be-bounded`, `a-cost-lemma-must-not-write-the-same-env-twice`)
  and both bit earlier sessions on the resource rail.  The cell at trip `k` may address wires that
  only `k < m` keeps inside `dim`, so an unbounded hypothesis is not merely stronger — it is false
  of the lanes.  `S` is indexed by `Nat`, never re-bound.

  ## LAYERING

  * §1  `c_eval_foldl_useq_chain`       — block-free, `Ctx`-free, `SpecBlock`-free.  EXACT steps.
  * §2  `SpecTriple.loopChain`          — the block rule, over the fold `toBaseCom` emits.
  * §3  `SpecTriple.loopChainKet`       — the endpoint-exact corollary.
  * §4  `c_eval_foldl_useq_chain_blind` — steps that hold only UP TO FORGETTING, plus per-cell
                                          blindness.  §1 is its `fs ≡ []` instance
                                          (`chain_blind_generalises_chain`).
  * §5  `SpecTriple.loopChainBlind`     — ★ the form a loop over CALLS needs: a callee's row pins
                                          its state only up to the wires it never names, so an
                                          EXACT chain cannot be fed from one.  See §4's header.
  * §6  `SpecTriple.unrollAscKet`       — ASSEMBLED: from the `Circ` `for` to `specTriple`, via
                                          `Rail.toBaseCom_unrollAsc`.  What a lane cites.
  * §V   anti-vacuity — `hstep` is inhabited at a MOVING cell and is LOAD-BEARING (the conclusion
         is false without it); `hblind` is inhabited via §1-as-an-instance.

  ⚠ Registered in `FormalRV/QParamSpec.lean` — the lakefile has no glob, so an unimported module is
  NEVER COMPILED by a full build (`unreachable-lean-files-are-never-compiled`).
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParam.ExA_Reversible

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.CorpusRail (pureOf c_eval_x_pure)

/-! ## §1 ★★★★★★ THE CHAIN LEMMA — a fold of cells carries a chain of states

Nothing here mentions a `SpecBlock`, a `Ctx`, a `DefEnv` or a band: it is the density semantics and
one induction.  That is what stops it becoming a per-lane theorem.

⚠ The fold is spelled EXACTLY as `Rail.toBaseCom_unrollAsc` produces it and as
`QParamCompose.foldl_useq_preserves` (§F) consumes it — `(List.range m).foldl (fun a k => useq a (g k))`.
A third spelling would not `rw` against either. -/

/-- ★★★★★★ **`{S 0} cell 0 {S 1}`, …, `{S (m-1)} cell (m-1) {S m}` ⟹ `{S 0} loop {S m}`.**

The accumulator and the input state are universally quantified so the induction goes through, in
the same way `foldl_useq_preserves` generalises them; the START is stated about `c_eval acc ρ`
rather than about `ρ`, which is what lets a caller pass a non-`cskip` seed. -/
theorem c_eval_foldl_useq_chain {dim : Nat} (g : Nat → BaseCom dim)
    (S : Nat → DensityMat dim) (acc : BaseCom dim) (ρ : DensityMat dim)
    (h0 : c_eval acc ρ = S 0) :
    ∀ m : Nat, (∀ k, k < m → c_eval (g k) (S k) = S (k + 1)) →
      c_eval ((List.range m).foldl (fun a k => Com.useq a (g k)) acc) ρ = S m := by
  intro m
  induction m with
  | zero => intro _; simpa using h0
  | succ n ih =>
      intro hstep
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      -- `c_eval (useq X (g n)) ρ` IS `c_eval (g n) (c_eval X ρ)` — definitional.
      show c_eval (g n)
          (c_eval ((List.range n).foldl (fun a k => Com.useq a (g k)) acc) ρ) = S (n + 1)
      rw [ih (fun k hk => hstep k (by omega))]
      exact hstep n (by omega)

/-- ★★★★ **THE CHAIN PINS THE END.**  Two families that start together and step together end
    together — so the rule below cannot be "satisfied" by a second, wrong invariant. -/
theorem c_eval_foldl_useq_chain_det {dim : Nat} (g : Nat → BaseCom dim)
    (S T : Nat → DensityMat dim) (ρ : DensityMat dim) (m : Nat)
    (hS0 : S 0 = ρ) (hT0 : T 0 = ρ)
    (hS : ∀ k, k < m → c_eval (g k) (S k) = S (k + 1))
    (hT : ∀ k, k < m → c_eval (g k) (T k) = T (k + 1)) :
    S m = T m := by
  have e1 := c_eval_foldl_useq_chain g S Com.cskip ρ hS0.symm m hS
  have e2 := c_eval_foldl_useq_chain g T Com.cskip ρ hT0.symm m hT
  rw [← e1, ← e2]

/-! ## §2 ★★★★★★ THE BLOCK RULE

⚠ The block's `∀` prefix is part of the claim (`specTriple` applies `underBinders`), so all three
inputs sit UNDER the SAME binder list and are combined there by `underBinders_mp2` — the discipline
`SpecTriple.seqBlind` established.  A rule that silently re-bound one block's `u` to another's
would be composing two different claims; here there is only ONE block, so the binders are `B`'s
throughout and the question does not arise. -/

-- ⚠ `underBinders` makes the `Ctx` argument appear under a binder-indexed fold, so `whnf` on
--   `specTriple` does more work than the default budget allows.  Same `set_option` as §S's
--   `SpecTriple.seqWriter`, for the same reason: the proof is short, the unfolding is not.
set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE LOOP RULE FOR THE SEMANTIC COLUMN.**

Give an indexed invariant `S`, and the loop's block follows from
* `hstart` — `S` starts at the state the `assumes` prepares;
* `hstep`  — each CELL carries `S k` to `S (k+1)`, for `k < m` **only**;
* `hfin`   — the `ensures` holds of `S m`.

★ NOTHING HERE IS LANE-SPECIFIC: the cell `g`, the trip count `m`, the invariant `S`, the block,
the environment and the context are all arbitrary.  The lane supplies the cell triples and the
endpoint reads, never a rule.

⚠ `hfin` is written as the SAME `match` `specTriple` dispatches on, rather than as a new predicate:
the repository keeps exactly one interpreter for a spec block (`check_one_semantics.py`), and a
second spelling of the arm would be a fork of it. -/
theorem SpecTriple.loopChain {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {g : Nat → BaseCom dim} {pre post : Assertion}
    {S : Ctx → Nat → DensityMat dim} (m : Nat)
    (hA : B.assumes = some pre)
    (hE : B.ensures = some post)
    (hstart : underBinders de fuel B.binders c (fun c' =>
        S c' 0 = Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ))
    -- ⚠ BOUNDED.  The cell at trip `k` may address wires that only `k < m` keeps inside `dim`.
    (hstep : underBinders de fuel B.binders c (fun c' =>
        ∀ k, k < m → c_eval (g k) (S c' k) = S c' (k + 1)))
    (hfin : underBinders de fuel B.binders c (fun c' =>
        match Assertion.asWriter post with
        | some w => satisfiesWriter de fuel c' dim w (S c' m)
        | none   => satisfiesKetStab de fuel c' dim post.ket (S c' m))) :
    specTriple B de fuel c dim
      ((List.range m).foldl (fun a k => Com.useq a (g k)) Com.cskip) := by
  have hSQ : underBinders de fuel B.binders c (fun c' =>
      (S c' 0 = Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ)
      ∧ (∀ k, k < m → c_eval (g k) (S c' k) = S c' (k + 1))) :=
    underBinders_mp2 de fuel B.binders c _ _ _ (fun _ hp hq => ⟨hp, hq⟩) hstart hstep
  unfold specTriple
  refine underBinders_mp2 de fuel B.binders c _ _ _ ?_ hSQ hfin
  rintro c' ⟨hp, hq⟩ hr
  simp only [hA, hE]
  -- the whole loop collapses to the invariant's endpoint, with the trip count still symbolic
  have hkey : c_eval ((List.range m).foldl (fun a k => Com.useq a (g k)) Com.cskip)
        (Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ)
      = S c' m :=
    c_eval_foldl_useq_chain g (S c') Com.cskip _ hp.symm m hq
  cases hpw : Assertion.asWriter post with
  | none   => simp only [hpw] at hr ⊢; rw [hkey]; exact hr
  | some w => simp only [hpw] at hr ⊢; rw [hkey]; exact hr

/-! ## §3 ★★★★★ THE ENDPOINT-EXACT COROLLARY — the case every lane actually meets

`hfin` in §2 is general because the `ensures` may be a bare WRITER (a band) or a general KET (a
state).  When the invariant's last state is EXACTLY the state the `ensures` names — which is the
shape of `gLoop2`, `gUnloop2`, `gLoop4` and every arithmetic loop — the ket arm is free, by
`satisfiesKetStab_of_eq`.

⚠ There is deliberately NO writer-arm twin.  `satisfiesWriter` is `P σ Pᴴ = σ`, and getting it from
`σ = toVec post * (toVec post)ᴴ` needs the projector to stabilise its own ket — a fact about the
writer, not about the loop.  A lane with a writer `ensures` passes `hfin` directly, which is
exactly where that obligation belongs. -/
theorem SpecTriple.loopChainKet {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {g : Nat → BaseCom dim} {pre post : Assertion}
    {S : Ctx → Nat → DensityMat dim} (m : Nat)
    (hA : B.assumes = some pre)
    (hE : B.ensures = some post)
    (hket : Assertion.asWriter post = none)
    (hstart : underBinders de fuel B.binders c (fun c' =>
        S c' 0 = Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ))
    (hstep : underBinders de fuel B.binders c (fun c' =>
        ∀ k, k < m → c_eval (g k) (S c' k) = S c' (k + 1)))
    (hend : underBinders de fuel B.binders c (fun c' =>
        S c' m = Assertion.toVec de fuel c' dim post * (Assertion.toVec de fuel c' dim post)ᴴ)) :
    specTriple B de fuel c dim
      ((List.range m).foldl (fun a k => Com.useq a (g k)) Com.cskip) := by
  refine SpecTriple.loopChain m hA hE hstart hstep ?_
  refine underBinders_mp1 de fuel B.binders c _ _ ?_ hend
  intro c' h
  simp only [hket]
  exact satisfiesKetStab_of_eq de fuel c' dim post.ket _ h

/-! ## §4 ★★★★★★ THE **BLIND** CHAIN — the one a CALLER can actually feed

⚠⚠ **§1 IS NOT ENOUGH TO LET A CALLER CITE A CALLEE, AND THE REASON IS STRUCTURAL.**  §1's `hstep`
is an EXACT density equation.  What a lane HAS about a cell is the callee's own row — a
`specTriple` — and neither of `specTriple`'s two arms is an exact equation:

  * a bare WRITER `ensures` gives `satisfiesWriter`, i.e. `P σ Pᴴ = σ`, a statement about SUPPORT
    that many densities satisfy;
  * a general KET `ensures` gives `satisfiesKetStab`, i.e. equality only AFTER FORGETTING the wires
    the assertion never names.

So a callee's proved row pins the state entering the next trip only up to those forgotten wires,
and an exact chain cannot be assembled from it.  **This is the same weakening that cost
`SpecTriple.seqBlind` its `hblind` hypothesis** (`spectriple-none-arm-is-known-wrong-and-never-fixed`),
and it reappears here for the same reason: at a cell that READS a forgotten wire the exact rule is
not merely unprovable, it is FALSE.

★ So the loop rule gains the same honest hypothesis, once per cell: cell `k` cannot see what the
assertion describing its INPUT forgets.  `fs k` is that forgotten set.  §1 is the special case
`fs ≡ []` (`forgetRest_nil`), and it is kept because a basis-level lane — where the states really
are exact `pureOf`s — should not pay for machinery it does not need. -/

/-- ★★★★★★ **THE BLIND CHAIN.**  Steps that hold only up to forgetting still compose, provided each
    cell is blind to what the assertion at its input forgets.

⚠ `fs` is indexed by the TRIP, not fixed: Gidney's trips run the same callee at a DIFFERENT width
(trip `u` of `gLoop2` calls `gLoop2Step` at `n = D-1-u`), so the forgotten set genuinely moves. -/
theorem c_eval_foldl_useq_chain_blind {dim : Nat} (g : Nat → BaseCom dim)
    (S : Nat → DensityMat dim) (fs : Nat → List Nat)
    (acc : BaseCom dim) (ρ : DensityMat dim)
    (h0 : c_eval acc ρ = S 0) :
    ∀ m : Nat,
      (∀ k, k < m → ∀ σ : DensityMat dim,
          c_eval (g k) σ = c_eval (g k) (forgetRest dim (fs k) σ)) →
      (∀ k, k < m →
          forgetRest dim (fs (k + 1)) (c_eval (g k) (S k))
            = forgetRest dim (fs (k + 1)) (S (k + 1))) →
      forgetRest dim (fs m)
          (c_eval ((List.range m).foldl (fun a k => Com.useq a (g k)) acc) ρ)
        = forgetRest dim (fs m) (S m) := by
  intro m
  induction m with
  | zero => intro _ _; simpa using congrArg (forgetRest dim (fs 0)) h0
  | succ n ih =>
      intro hblind hstep
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show forgetRest dim (fs (n + 1))
          (c_eval (g n) (c_eval ((List.range n).foldl (fun a k => Com.useq a (g k)) acc) ρ))
        = forgetRest dim (fs (n + 1)) (S (n + 1))
      -- the ACTUAL state entering trip `n` agrees with `S n` only after forgetting `fs n` …
      have hIH := ih (fun k hk => hblind k (by omega)) (fun k hk => hstep k (by omega))
      -- … and cell `n` cannot tell the two apart, which is exactly what `hblind n` says.
      have hsame : c_eval (g n)
            (c_eval ((List.range n).foldl (fun a k => Com.useq a (g k)) acc) ρ)
          = c_eval (g n) (S n) := by
        rw [hblind n (by omega) _, hIH, ← hblind n (by omega) _]
      rw [hsame]
      exact hstep n (by omega)

/-! ## §5 ★★★★★★ THE BLIND BLOCK RULE — a loop over CALLS

This is the form `70_Gidney2025`'s `gLoop*`/`gUnloop*` rows need: the cell is a CALL whose callee
has its own proved row, and that row constrains only the band it names.

⚠ `hlast` is what ties the chain's last forgotten set to the LOOP's own `ensures`: the final
`forgetRest` must be the one `satisfiesKetStab` will ask for, or the rule would conclude a
statement about a different band from the one the block declares. -/
theorem SpecTriple.loopChainBlind {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {g : Nat → BaseCom dim} {pre post : Assertion}
    {S : Ctx → Nat → DensityMat dim} {fs : Ctx → Nat → List Nat} (m : Nat)
    (hA : B.assumes = some pre)
    (hE : B.ensures = some post)
    (hket : Assertion.asWriter post = none)
    (hlast : ∀ c' : Ctx, fs c' m = restWires dim (Ket.wires de fuel c' post.ket))
    (hstart : underBinders de fuel B.binders c (fun c' =>
        S c' 0 = Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ))
    (hblind : underBinders de fuel B.binders c (fun c' =>
        ∀ k, k < m → ∀ σ : DensityMat dim,
          c_eval (g k) σ = c_eval (g k) (forgetRest dim (fs c' k) σ)))
    (hstep : underBinders de fuel B.binders c (fun c' =>
        ∀ k, k < m →
          forgetRest dim (fs c' (k + 1)) (c_eval (g k) (S c' k))
            = forgetRest dim (fs c' (k + 1)) (S c' (k + 1))))
    (hend : underBinders de fuel B.binders c (fun c' =>
        S c' m = Assertion.toVec de fuel c' dim post * (Assertion.toVec de fuel c' dim post)ᴴ)) :
    specTriple B de fuel c dim
      ((List.range m).foldl (fun a k => Com.useq a (g k)) Com.cskip) := by
  have h1 := underBinders_mp2 de fuel B.binders c _ _ _ (fun _ hp hq => And.intro hp hq)
    hstart hblind
  have h2 := underBinders_mp2 de fuel B.binders c _ _ _ (fun _ hp hq => And.intro hp hq) h1 hstep
  have h3 := underBinders_mp2 de fuel B.binders c _ _ _ (fun _ hp hq => And.intro hp hq) h2 hend
  unfold specTriple
  refine underBinders_mp1 de fuel B.binders c _ _ ?_ h3
  rintro c' ⟨⟨⟨hp, hbl⟩, hst⟩, hen⟩
  simp only [hA, hE, hket]
  have hchain := c_eval_foldl_useq_chain_blind g (S c') (fs c') Com.cskip
      (Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ)
      hp.symm m hbl hst
  show forgetRest dim (restWires dim (Ket.wires de fuel c' post.ket)) _
      = forgetRest dim (restWires dim (Ket.wires de fuel c' post.ket)) _
  rw [← hlast c', hchain, hen]
  rfl


/-! ## §6 ★★★★★★ ASSEMBLED — from the `for` in the artifact to the block

§2, §3 and §5 speak about the FOLD.  A lane holds a `Circ` (what `elabAt` produced from the `for`) and
an `Option (BaseCom dim)` (what `toBaseCom` lowered it to).  `Rail.toBaseCom_unrollAsc` §10 already
crosses that gap for the ASCENDING fold; this composes the two so a loop row owes exactly what a
straight-line row owes plus the chain.

⚠ `Elab.elab_forRange` gives `elabAt … (.forRange v lo hi b) = unrollAsc (fun k => elabAt … ) (hi - lo)`
by `rfl`, so the `gc` below is the lane's loop body with the trip variable bound — no unrolling. -/
theorem SpecTriple.unrollAscKet {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {pre post : Assertion} {S : Ctx → Nat → DensityMat dim}
    (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (gc : Nat → Circ) (g : Nat → BaseCom dim) (m : Nat)
    (hg : ∀ k, (gc k).toBaseCom aenv dim env off = some (g k))
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.unrollAsc gc m).toBaseCom aenv dim env off = some C)
    (hA : B.assumes = some pre)
    (hE : B.ensures = some post)
    (hket : Assertion.asWriter post = none)
    (hstart : underBinders de fuel B.binders c (fun c' =>
        S c' 0 = Assertion.toVec de fuel c' dim pre * (Assertion.toVec de fuel c' dim pre)ᴴ))
    (hstep : underBinders de fuel B.binders c (fun c' =>
        ∀ k, k < m → c_eval (g k) (S c' k) = S c' (k + 1)))
    (hend : underBinders de fuel B.binders c (fun c' =>
        S c' m = Assertion.toVec de fuel c' dim post * (Assertion.toVec de fuel c' dim post)ᴴ)) :
    specTriple B de fuel c dim C := by
  rw [FormalRV.QParamSpec.CorpusRail.toBaseCom_unrollAsc aenv dim env off gc g hg m] at hC
  cases hC
  exact SpecTriple.loopChainKet m hA hE hket hstart hstep hend

/-! ## §V ★★★★★★ ANTI-VACUITY — the rule is true of SOMETHING, and not of EVERYTHING

⚠ Standing discipline (`unsatisfiable-hypothesis-passes-every-gate`,
`a-proved-spec-can-assert-nothing-about-the-computation`): a rule whose hypotheses no lane can meet
is green and useless, and a rule whose conclusion holds automatically proves nothing.  Both
directions are checked here, on a cell that genuinely MOVES the state — one `X` on wire `0`, run at
every trip, which is the smallest cell for which `hstep` is a real equation and not `rfl`.

★ This is the §V discipline `unrollAscSum_fires_at_a_varying_cell` applies to the RESOURCE loop
rule, transposed to the state column. -/

/-- ⚠ TWO `pureOf` SPELLINGS, ONE DEFINITION.  `CorpusRail.pureOf` is what `c_eval_x_pure` speaks;
    `CircTwoRailBridge.pureOf` is what `ExA.pureOf_ne_of_flip` speaks.  They are the same term, and
    this line is what lets the control below CITE the existing distinctness proof rather than
    become a fourth copy of it (`a-definition-can-have-a-rfl-twin-that-no-census-finds`). -/
private theorem pureOf_bridge (dim : Nat) (f : BasisFn) :
    pureOf dim f = FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim f := rfl

/-- the alternating assignment: wire `0` carries the trip's parity, every other wire stays `|0⟩`. -/
private def xFn (k : Nat) : BasisFn := update (fun _ => false) 0 (decide (k % 2 = 1))

/-- ★★★★ **`hstep` IS INHABITED, AT A CELL THAT MOVES.**  ∀ trip count, ∀ `dim` above the wire —
    nothing here is instantiated at a numeral, so the control exercises the rule's own generality. -/
theorem loopChain_hstep_is_inhabited (dim : Nat) (hdim : 0 < dim) (m : Nat) :
    ∀ k, k < m →
      c_eval (Com.embedU (BaseUCom.X 0) : BaseCom dim) (pureOf dim (xFn k))
        = pureOf dim (xFn (k + 1)) := by
  intro k _
  rw [c_eval_x_pure dim 0 hdim (xFn k)]
  congr 1
  funext w
  by_cases hw : w = 0
  · subst hw
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with hk | hk <;> simp [xFn, update, Nat.add_mod, hk]
  · simp [xFn, update, hw]

/-- ★★★★ **AND THE ENDPOINT REALLY MOVES.**  After an ODD number of trips the state is a
    DIFFERENT density operator from the one the loop started at. -/
theorem loopChain_endpoint_really_moves (dim : Nat) (hdim : 0 < dim) :
    pureOf dim (xFn 1) ≠ pureOf dim (xFn 0) := by
  have h : xFn 1 = update (xFn 0) 0 (!(xFn 0) 0) := by
    funext w; by_cases hw : w = 0 <;> simp [xFn, update, hw]
  rw [h, pureOf_bridge, pureOf_bridge]
  exact FormalRV.QParam.ExA.pureOf_ne_of_flip hdim (xFn 0)

/-- ⚠⚠⚠ **THE NEGATIVE CONTROL — `hstep` IS THE HYPOTHESIS CARRYING THE CONTENT.**

The CONSTANT family `T k := pureOf dim (xFn 0)` satisfies `hstart`, and would satisfy an `hfin`
whose `ensures` merely repeated the `assumes`.  It is not what the loop computes: run the rule's
own fold for ONE trip and the output differs from the input.  So a use of `SpecTriple.loopChain`
that dropped `hstep` — or supplied a chain that does not step — would be proving something FALSE,
which is exactly what an anti-vacuity control has to exhibit. -/
theorem loopChain_hstep_is_load_bearing (dim : Nat) (hdim : 0 < dim) :
    c_eval ((List.range 1).foldl
        (fun a _ => Com.useq a (Com.embedU (BaseUCom.X 0) : BaseCom dim)) Com.cskip)
      (pureOf dim (xFn 0)) ≠ pureOf dim (xFn 0) := by
  rw [c_eval_foldl_useq_chain (fun _ => Com.embedU (BaseUCom.X 0))
        (fun k => pureOf dim (xFn k)) Com.cskip (pureOf dim (xFn 0)) rfl 1
        (loopChain_hstep_is_inhabited dim hdim 1)]
  exact loopChain_endpoint_really_moves dim hdim


/-- ★★★★★ **§1 IS §4 AT `fs ≡ []` — the two chain rules are ONE rule.**

Two things at once, and both are anti-vacuity obligations:

* `hblind` is **INHABITED** — at the empty forget-set it is `forgetRest_nil`, i.e. `rfl`.  A
  hypothesis no lane can meet would make §4 green and unusable
  (`unsatisfiable-hypothesis-passes-every-gate`).
* §4 is a genuine **GENERALISATION** of §1, not a second rule beside it.  This repository's
  standing complaint against per-case theorems (`resource-needs-meta-rules-not-per-case-theorems`)
  applies to composition rules too: had these been independent, a lane would have had to guess
  which of the two to cite. -/
theorem chain_blind_generalises_chain {dim : Nat} (g : Nat → BaseCom dim)
    (S : Nat → DensityMat dim) (acc : BaseCom dim) (ρ : DensityMat dim)
    (h0 : c_eval acc ρ = S 0) (m : Nat)
    (hstep : ∀ k, k < m → c_eval (g k) (S k) = S (k + 1)) :
    c_eval ((List.range m).foldl (fun a k => Com.useq a (g k)) acc) ρ = S m := by
  have h := c_eval_foldl_useq_chain_blind g S (fun _ => []) acc ρ h0 m
      (fun _ _ σ => by rw [forgetRest_nil])
      (fun k hk => by rw [forgetRest_nil, forgetRest_nil]; exact hstep k hk)
  rw [forgetRest_nil, forgetRest_nil] at h
  exact h


end FormalRV.QParamSpec.QParamSpec.Meaning
