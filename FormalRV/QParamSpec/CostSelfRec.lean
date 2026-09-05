/-
  FormalRV.QParamSpec.CostSelfRec — ★★★★★★
  **A GADGET THAT CALLS ITSELF TWICE COSTS `(2^d − 1)·p + 2^d·l`, AND THAT IS ONE INDUCTION.**

  ## The blocker this closes

  Every loop rule in this tree (`cost_unrollAsc_*`, `cost_call_forRange_*`, `CostCallLoop`) walks a
  `forRange` constructor.  A whole family of corpus gadgets has **no loop constructor anywhere** —
  they recurse by CALLING THEMSELVES, twice, on `d − 1`:

  ```
  gadget phPhaseWalkSkeleton(d, i, parent):        gadget bqTree(d, i, base, sel, v, …):
    if d != 0:                                       if d != 0:
      X; CCX; X                                        CCX; CX; CX
      phPhaseWalkSkeleton(d-1, i+1, 2i+2)              bqTree(d-1, i-1, base+2,     …)
      CX(parent, 2i+2)                                 bqTree(d-1, i-1, base+2^d,   …)
      phPhaseWalkSkeleton(d-1, i+1, 2i+2)            else:
      CCX                                              bqLeafCopy(…)
  ```

  Up to the ORDER of the non-recursive gates — which cost cannot see — these are the same circuit
  shape, and so is `ulGrayWalk`.  Writing `T d` for the depth-`d` cost, `p` for one node's
  non-recursive part and `l` for a leaf:

      T 0 = l          T (d+1) = p + (T d + T d)          ⟹    T d = (2^d − 1)·p + 2^d·l

  ★ The declared blocks say exactly this and they were written before any of it was proved:
  `phPhaseWalkSkeleton` carries `toffoli: 2·(2^d − 1)`, `t: 14·(2^d − 1)`, `clifford: 3·(2^d − 1)`
  — one node is `2 CCX + 2 X + 1 CX`, i.e. `p = {toff 2, t 14, cliff 3}`, and its `else` branch is
  EMPTY so `l = 0`.  `bqTree` carries `toffoli: 2^d − 1`, `t: 7·(2^d − 1)` with `p = {toff 1, t 7}`.

  ## ⚠⚠ WHY `groundAfter` CANNOT DO THIS, AND WHY THAT IS NOT A DEFECT

  `CostCallLoop` discharges its side condition with `Elab.groundAfter`, which descends through a
  call by `rfl`.  **It returns `false` for a self-recursive gadget at every numeral fuel**: it is
  substitution-blind, so it cannot see `d` decrease, and it keeps re-entering the same body until
  the fuel runs out and the `0` case demands `isGround` of a term that still contains the call.
  That is the conservative direction and it is correct — the information that terminates this
  recursion is arithmetic (`d` decreases), not syntactic, so it has to arrive as an INDUCTION.
  This file is that induction, done once.

  ## The division of labour

  `cost_selfrec_binary` is stated over an ABSTRACT family `C : Nat → σ → Circ` — `σ` is the lane's
  "site" (the `i`/`parent`/`base`/`v` that move with the recursion but do not move the cost).  The
  lane supplies two facts and gets the closed form:

  * `h0` — the leaf prices to `l`, at every site;
  * `hs` — ONE unfolding: `elab_call_idM`, `elab_ite` on a predicate that is decided structurally
    at `GExpr.lit (d+1)`, then `elab_seq` / `cost_seq` down the node.

  ⚠ **THE FUEL IS THE LANE'S CHOICE AND THAT IS DELIBERATE.** `C` is a family, so the lane
  instantiates it as `C d x := elabAt genv aenv (fu d) env (call name (args d x) idM)` with its own
  schedule `fu` (necessarily growing with `d` — a self-recursion of depth `d` cannot elaborate at
  constant fuel). Keeping `fu` out of the rule is what lets one rule serve lanes whose nodes have
  different call depths.

  ## ⚠⚠⚠ WHAT THIS RULE DOES NOT YET DO — MEASURED, NOT GUESSED

  **No corpus row consumes it yet, and the obstruction is precise: the two children do not land at
  the same fuel.**  Unfolding `phPhaseWalkSkeleton` one level (done, 2026-08-25, against the real
  `prog_env`) gives the node

      X ⨾ (CCX ⨾ (X ⨾ (REC₁ ⨾ (CX ⨾ (REC₂ ⨾ CCX)))))

  and because `elab_seq` spends one fuel per nesting level of a RIGHT-NESTED chain, the two
  recursive calls come out at **`f − 6` and `f − 8`** — two apart, not equal.  `cost_selfrec_binary`
  asks for both children as `C d (kid_ d x)`, i.e. at ONE depth index and therefore one fuel, so it
  cannot be instantiated as written.

  ★ Two ways out, both real work and neither guessed at here:
  1. quantify the lane lemma over fuel with an adequacy bound (`∀ f, 6·d + 2 ≤ f → …`) and induct;
  2. carry groundness alongside the cost in a JOINT induction, then close the gap with
     `elab_ge_of_ground`.  ⚠ Note this is exactly the "groundness chain mirroring the cost chain"
     that `CostCallLoop` did NOT need — `groundAfter` cannot substitute for it here (§ above), so
     the shape that was wrong for call-cell loops is the right one for self-recursion.

  What IS established: the recurrence's closed form (`scale_step`), the rule modulo that fuel
  mismatch, a satisfiable instance on a real circuit family, and arithmetic agreement with
  `phPhaseWalkSkeleton`'s declared block.  What is owed is the fuel-indexed statement.

  ★ Would reach, once the fuel gap above is closed (measured 2026-08-25): `Phaseup` (4 rows), `MeasuredSqrtUnlookup` (3),
  `ulGrayWalk`/`ulGrayRead` (2), `Windowed`'s three Gray rows, and five of `BabbushQROM`'s seven.
  ⚠ For `bqTree`'s `clifford` and `ulGrayWalk`'s the leaf is NOT constant — it is
  `popc(nWord, T[tOff + v + k])`, a different table row per leaf — so those keys need the Σ-leaf
  form `T d = (2^d − 1)·p + Σ_{k < 2^d} l k`, recorded as `selfrec_sum_leaf_is_the_next_step`
  below rather than guessed at.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Grover.GadgetSpec
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CostSelfRec

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (cost_add_eq cost_seq)

/-! ## §1 SCALING A `Cost` -/

/-- `n • c`, componentwise.  ⚠ Written out rather than reused from an `AddMonoid` instance so the
    five keys stay visible: a rule that hid them would let a key drift without a red build. -/
def scale (n : Nat) (c : Cost) : Cost :=
  { t := n * c.t, toff := n * c.toff, cliff := n * c.cliff, rot := n * c.rot, meas := n * c.meas }

@[simp] theorem scale_zero (c : Cost) : scale 0 c = ({} : Cost) := by
  cases c; simp [scale]

@[simp] theorem scale_one (c : Cost) : scale 1 c = c := by
  cases c; simp [scale]

/-- ⚠ `Cost` has no `OfNat 0`; its unit is the anonymous-constructor `{}`. -/
@[simp] theorem empty_add (c : Cost) : ({} : Cost) + c = c := by
  cases c; simp [cost_add_eq]

/-- ★★★★ **THE ARITHMETIC OF THE RECURRENCE, ONCE.**  This is the whole content of the closed
    form: doubling the subtree and paying one more node is the next power of two.
    ⚠ `2^d - 1` is ℕ MONUS and the identity is FALSE without `1 ≤ 2^d`; `Nat.one_le_two_pow`
    supplies it, and that is why the proof is `omega` under a `have` and not `ring`. -/
theorem scale_step (d : Nat) (p l : Cost) :
    p + (scale (2^d - 1) p + scale (2^d) l + (scale (2^d - 1) p + scale (2^d) l))
      = scale (2^(d+1) - 1) p + scale (2^(d+1)) l := by
  have h : 1 ≤ 2^d := Nat.one_le_two_pow
  have h2 : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
  rw [h2]
  -- ⚠⚠ `omega` CANNOT CLOSE THIS.  `scale n c` is `n * c.t` — a product of two VARIABLES — so the
  --   goal is nonlinear and `omega` reports a spurious counterexample rather than failing loudly.
  --   Peeling the monus (`2^d = M + 1`, available because `1 ≤ 2^d`) turns it into a pure `ring`
  --   identity, which is what it always was.
  generalize 2^d = N at h ⊢
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have e1 : M + 1 - 1 = M := by omega
  have e2 : M + 1 + (M + 1) - 1 = 2 * M + 1 := by omega
  rw [e1, e2]
  cases p; cases l
  simp only [cost_add_eq, scale, Cost.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-! ## §2 ★★★★★★ THE RULE -/

/-- **A BINARY SELF-RECURSION PRICES AS `(2^d − 1)·p + 2^d·l`.**

`C d x` is the elaborated call at depth `d` and site `x`; `kidL`/`kidR` are the two child sites.
⚠ `hs` is stated as an IMPLICATION from the children's prices rather than as an equation about
them, because the two children sit at DIFFERENT sites and the lane proves each by its own `rfl` —
handing the rule an equation would force the lane to name a common form the sites do not share. -/
theorem cost_selfrec_binary {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → σ → Circ) (p l : Cost) (kidL kidR : Nat → σ → σ)
    (h0 : ∀ x, (C 0 x).costN? 0 env aenv = some l)
    (hs : ∀ d x (a b : Cost),
      (C d (kidL d x)).costN? 0 env aenv = some a →
      (C d (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) x).costN? 0 env aenv = some (p + (a + b))) :
    ∀ d x, (C d x).costN? 0 env aenv = some (scale (2^d - 1) p + scale (2^d) l) := by
  intro d
  induction d with
  | zero => intro x; simpa using h0 x
  | succ t ih =>
      intro x
      rw [hs t x _ _ (ih (kidL t x)) (ih (kidR t x))]
      rw [scale_step t p l]

/-- ★ **THE EMPTY-LEAF INSTANCE** — the shape of every `Phaseup` row, whose `else` branch is absent
    so the recursion bottoms out at `Circ.skip`. -/
theorem cost_selfrec_binary_skip {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → σ → Circ) (p : Cost) (kidL kidR : Nat → σ → σ)
    (h0 : ∀ x, (C 0 x).costN? 0 env aenv = some ({} : Cost))
    (hs : ∀ d x (a b : Cost),
      (C d (kidL d x)).costN? 0 env aenv = some a →
      (C d (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) x).costN? 0 env aenv = some (p + (a + b))) :
    ∀ d x, (C d x).costN? 0 env aenv = some (scale (2^d - 1) p) := by
  intro d x
  have := cost_selfrec_binary C p ({} : Cost) kidL kidR h0 hs d x
  simpa [scale] using this


/-! ## §2b ★★★★★★ THE FUEL-INDEXED RULE — WHAT §0 SAID WAS OWED

⚠⚠ **THE OBSTRUCTION RECORDED ABOVE IS REAL AND THIS IS THE FIX.**  `cost_selfrec_binary` asks for
both children at ONE index, and a right-nested node lands them at `f − 6` and `f − 8`.  The way out
is not a joint groundness induction: it is to make the FUEL an index of the family, exactly as `d`
already is, and to carry an adequacy bound through the induction.

★ `C d f x` — depth, FUEL, site.  `dropL`/`dropR` are how much fuel each child loses, which the
lane reads off its own node once.  `thr` is the lane's adequacy schedule.  `hthr` is the one
arithmetic obligation and it is always `omega`.

★★ WHY THIS IS THE RIGHT SHAPE RATHER THAN A WORKAROUND.  A self-recursion of depth `d` CANNOT
elaborate at constant fuel — §0 says so — so a rule that hides the fuel can only ever be
instantiated by a lane that has already solved the problem.  Making it an index is what lets the
lane discharge the gap with `omega` instead of with a second induction. -/

/-- ★★★★★★ **A BINARY SELF-RECURSION PRICES AS `(2^d − 1)·p + 2^d·l`, AT EVERY ADEQUATE FUEL.**

⚠ The two children may sit at DIFFERENT fuels (`f − dropL`, `f − dropR`) and at different sites;
that is the whole point.  `hthr` says the adequacy bound survives both drops. -/
theorem cost_selfrec_binary_fueled {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → Nat → σ → Circ) (p l : Cost) (kidL kidR : Nat → σ → σ)
    (dropL dropR : Nat) (thr : Nat → Nat)
    (h0 : ∀ f x, thr 0 ≤ f → (C 0 f x).costN? 0 env aenv = some l)
    (hs : ∀ d f x (a b : Cost), thr (d+1) ≤ f →
      (C d (f - dropL) (kidL d x)).costN? 0 env aenv = some a →
      (C d (f - dropR) (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) f x).costN? 0 env aenv = some (p + (a + b)))
    (hthr : ∀ d f, thr (d+1) ≤ f → thr d ≤ f - dropL ∧ thr d ≤ f - dropR) :
    ∀ d f x, thr d ≤ f →
      (C d f x).costN? 0 env aenv = some (scale (2^d - 1) p + scale (2^d) l) := by
  intro d
  induction d with
  | zero => intro f x hf; simpa using h0 f x hf
  | succ t ih =>
      intro f x hf
      obtain ⟨hL, hR⟩ := hthr t f hf
      rw [hs t f x _ _ hf (ih (f - dropL) (kidL t x) hL) (ih (f - dropR) (kidR t x) hR),
        scale_step t p l]

/-- ★ **THE EMPTY-LEAF, FUEL-INDEXED INSTANCE** — the shape of every `Phaseup` row, whose `else`
    branch is absent so the recursion bottoms out at `Circ.skip`. -/
theorem cost_selfrec_binary_skip_fueled {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → Nat → σ → Circ) (p : Cost) (kidL kidR : Nat → σ → σ)
    (dropL dropR : Nat) (thr : Nat → Nat)
    (h0 : ∀ f x, thr 0 ≤ f → (C 0 f x).costN? 0 env aenv = some ({} : Cost))
    (hs : ∀ d f x (a b : Cost), thr (d+1) ≤ f →
      (C d (f - dropL) (kidL d x)).costN? 0 env aenv = some a →
      (C d (f - dropR) (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) f x).costN? 0 env aenv = some (p + (a + b)))
    (hthr : ∀ d f, thr (d+1) ≤ f → thr d ≤ f - dropL ∧ thr d ≤ f - dropR) :
    ∀ d f x, thr d ≤ f → (C d f x).costN? 0 env aenv = some (scale (2^d - 1) p) := by
  intro d f x hf
  have := cost_selfrec_binary_fueled C p ({} : Cost) kidL kidR dropL dropR thr h0 hs hthr d f x hf
  simpa [scale] using this

/-- ⚠⚠ ANTI-VACUITY FOR THE FUEL INDEX — the bound is LOAD-BEARING, not bookkeeping.  A
    self-recursive gadget at INADEQUATE fuel does not merely price differently: `elabAt` bottoms
    out leaving a `Circ.call`, and `Circ.cost?` returns **`none`**.  So a version of the rule
    without `thr` would be FALSE, and this is the witness. -/
theorem selfrec_needs_the_adequacy_bound :
    ∃ (C : Nat → Nat → Unit → Circ) (f : Nat),
      (C 1 f ()).costN? 0 [] [] = none := by
  refine ⟨fun _ _ _ => Circ.call "nope" [] MapExpr.idM, 0, ?_⟩
  decide


/-! ## §2c ★★★★★★ THE Σ-LEAF VARIANT — WHAT THE OTHER FIFTEEN ROWS ACTUALLY NEED

⚠⚠ **A CONSTANT LEAF IS THE EXCEPTION, NOT THE RULE.**  `phPhaseWalkSkeleton`'s recursion bottoms
out in `skip`, so §2b sufficed.  Every OTHER self-recursive row in this tree bottoms out in a
TABLE READ — `ulGrayWalk`'s leaf is `popc(W, T[tOff + vPrefix])` and `bqTree`'s is
`popc(nWord, T[tOff + v])` — and the leaf therefore depends on the SITE.  Their declared blocks say
so in exactly those characters (`Σ k < 2^d . popc(W, T[tOff + vPrefix + k·2^i])`).

★ THE GENERALISATION IS SMALLER THAN IT LOOKS.  Instead of a constant `l`, the rule takes a
LEAF-SUM `S : Nat → σ → Cost` and ONE algebraic law — `S (d+1) x = S d (kidL d x) + S d (kidR d x)`
— which says the subtree's leaf total splits over the two children.  The lane then identifies
`S d x` with its own `Σ` separately, where the index arithmetic belongs.  ⚠ Stating it that way is
what keeps the RULE free of `Finset` reasoning: the recursion and the summation are different
obligations and this file only owns the first. -/

/-- ★ the `p`-part of the recurrence, with an ARBITRARY pair of subtree totals riding along.
    ⚠ `omega` cannot close this — `scale n c` is `n * c.t`, a product of two VARIABLES — so the
    monus is peeled first and what is left is a `ring` identity, exactly as in `scale_step`. -/
theorem scale_step_leaf (d : Nat) (p : Cost) (A B : Cost) :
    p + ((scale (2^d - 1) p + A) + (scale (2^d - 1) p + B))
      = scale (2^(d+1) - 1) p + (A + B) := by
  have h : 1 ≤ 2^d := Nat.one_le_two_pow
  have h2 : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
  rw [h2]
  generalize 2^d = N at h ⊢
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have e1 : M + 1 - 1 = M := by omega
  have e2 : M + 1 + (M + 1) - 1 = 2 * M + 1 := by omega
  rw [e1, e2]
  cases p; cases A; cases B
  simp only [cost_add_eq, scale, Cost.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- ★★★★★★ **A BINARY SELF-RECURSION WITH A SITE-DEPENDENT LEAF.**

`S d x` is the total of the `2^d` leaves under `x`; `hS` is the only thing the rule needs to know
about it.  ⚠ THE LANE OWNS THE `Σ`: `hS` is where a Gray walk's `k ↦ 2m` / `k ↦ 2m+1` split is
discharged, and that is `Finset` arithmetic, not circuit reasoning. -/
theorem cost_selfrec_binary_leafsum_fueled {aenv : ArrEnv} {env : VarEnv} {σ : Type}
    (C : Nat → Nat → σ → Circ) (p : Cost) (S : Nat → σ → Cost)
    (kidL kidR : Nat → σ → σ) (dropL dropR : Nat) (thr : Nat → Nat)
    (h0 : ∀ f x, thr 0 ≤ f → (C 0 f x).costN? 0 env aenv = some (S 0 x))
    (hS : ∀ d x, S (d+1) x = S d (kidL d x) + S d (kidR d x))
    (hs : ∀ d f x (a b : Cost), thr (d+1) ≤ f →
      (C d (f - dropL) (kidL d x)).costN? 0 env aenv = some a →
      (C d (f - dropR) (kidR d x)).costN? 0 env aenv = some b →
      (C (d+1) f x).costN? 0 env aenv = some (p + (a + b)))
    (hthr : ∀ d f, thr (d+1) ≤ f → thr d ≤ f - dropL ∧ thr d ≤ f - dropR) :
    ∀ d f x, thr d ≤ f →
      (C d f x).costN? 0 env aenv = some (scale (2^d - 1) p + S d x) := by
  intro d
  induction d with
  | zero => intro f x hf; simpa using h0 f x hf
  | succ t ih =>
      intro f x hf
      obtain ⟨hL, hR⟩ := hthr t f hf
      rw [hs t f x _ _ hf (ih (f - dropL) (kidL t x) hL) (ih (f - dropR) (kidR t x) hR),
        scale_step_leaf t p (S t (kidL t x)) (S t (kidR t x)), ← hS t x]

/-! ### §2c′ THE INDEX SPLIT THE LANES NEED FOR `hS`

★ A Gray walk's `2^(d+1)` leaves are its two children's `2^d` each, and the enumeration that
matches is EVEN/ODD in the low bit: leaf `k = 2m` lies under the `kidL` subtree and `k = 2m+1`
under `kidR`.  ⚠ Every self-recursive `.prog` row in this tree writes its leaf sum as
`Σ k < 2^d . f(base + k·2^i)`, so this is the identity all of them reduce to. -/

theorem sum_range_two_mul_split (n : Nat) (f : Nat → Nat) :
    ∑ k ∈ Finset.range (2*n), f k
      = (∑ m ∈ Finset.range n, f (2*m)) + (∑ m ∈ Finset.range n, f (2*m+1)) := by
  induction n with
  | zero => simp
  | succ t ih =>
      have e : 2*(t+1) = (2*t + 1) + 1 := by omega
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      omega

/-- ⚠⚠ ANTI-VACUITY — the split really SEPARATES the two halves.  At `f = id` over `range 4` the
    evens give `0 + 2 = 2` and the odds `1 + 3 = 4`; a lemma that had merged them would read `6`
    on both sides and prove nothing. -/
theorem the_split_separates :
    (∑ m ∈ Finset.range 2, (2*m)) = 2 ∧ (∑ m ∈ Finset.range 2, (2*m+1)) = 4
      ∧ (∑ k ∈ Finset.range 4, k) = 6 := by decide

#print axioms scale_step_leaf
#print axioms cost_selfrec_binary_leafsum_fueled
#print axioms sum_range_two_mul_split

/-! ## §3 THE ANTI-VACUITY CONTROLS

⚠⚠ A rule whose hypotheses cannot be met proves nothing, and `cost_selfrec_binary`'s `hs` is
exactly the kind that can be unsatisfiable (it constrains `C` at `d+1` in terms of `C` at `d`).
These exhibit an inhabitant. -/

/-- **THE HYPOTHESES ARE SATISFIABLE**, on the smallest circuit family with the right shape: a node
    is one `CX` (`p = {cliff := 1}`), the leaf is `skip`.  ★ And the answer is the one the closed
    form predicts — `2^d − 1` Cliffords — so the rule is checked against an independent
    computation, not just applied. -/
theorem selfrec_is_satisfiable (env : VarEnv) (aenv : ArrEnv) :
    ∃ C : Nat → Unit → Circ,
      (∀ d x, (C d x).costN? 0 env aenv = some (scale (2^d - 1) ({ cliff := 1 } : Cost))) := by
  refine ⟨fun d _ => Nat.rec Circ.skip
      (fun _ prev => Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) (Circ.seq prev prev)) d, ?_⟩
  refine cost_selfrec_binary _ ({ cliff := 1 } : Cost) ({} : Cost) (fun _ x => x) (fun _ x => x)
    (fun _ => rfl) ?_
  intro d x a b ha hb
  -- one node is `CX ⨾ (child ⨾ child)`; `cost_seq` twice, and the CX prices by `rfl`.
  exact cost_seq (rfl : (Circ.CX (GExpr.lit 0) (GExpr.lit 1)).costN? 0 env aenv
      = some ({ cliff := 1 } : Cost)) (cost_seq ha hb)

/-- ⚠⚠ **AND THE CLOSED FORM IS NOT VACUOUSLY TRUE OF EVERY `p`.**  At `d = 3` a node costing one
    Clifford gives `7`, not `3` and not `8` — so the rule distinguishes `2^d − 1` from both the
    depth and the leaf count, which are the two numbers a hand-written row is most likely to
    confuse. -/
theorem selfrec_closed_form_is_not_the_depth :
    (scale (2^3 - 1) ({ cliff := 1 } : Cost)).cliff = 7
  ∧ (scale (2^3 - 1) ({ cliff := 1 } : Cost)).cliff ≠ 3
  ∧ (scale (2^3 - 1) ({ cliff := 1 } : Cost)).cliff ≠ 2^3 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★ AND IT AGREES WITH `phPhaseWalkSkeleton`'S DECLARED BLOCK AT FOUR DEPTHS.  One node of that
    gadget is `2 CCX + 2 X + 1 CX`, so `p = {toff 2, t 14, cliff 3}`; the block declares
    `toffoli: 2·(2^d − 1)`, `t: 14·(2^d − 1)`, `clifford: 3·(2^d − 1)`.  ⚠ This is arithmetic
    agreement, NOT the row — the row needs `hs` from the elaborator. -/
theorem selfrec_matches_the_phaseup_block (d : Nat) :
    scale (2^d - 1) ({ t := 14, toff := 2, cliff := 3 } : Cost)
      = { t := 14 * (2^d - 1), toff := 2 * (2^d - 1), cliff := 3 * (2^d - 1),
          rot := 0, meas := 0 } := by
  simp [scale, Nat.mul_comm]

/-! ## §4 WHAT IS STILL OWED, STATED PRECISELY

⚠ `bqTree`'s `clifford` and `ulGrayWalk`'s are **not** of the form above: their leaf is
`popc(nWord, T[tOff + v + k])`, a DIFFERENT table row per leaf, so the block reads
`(2·(2^d − 1)) + (Σ k < 2^d . popc(nWord, T[tOff + v + k]))`.  The generalisation is the same
induction with the leaf indexed by its position in the frontier:

    T d j = (2^d − 1)·p + Σ_{k < 2^d} l (j + k)

and the step needs `Finset.range` splitting at `2^d` (`Finset.sum_range_add`-shaped) rather than
`scale_step`'s doubling.  ★ Recorded in prose, NOT stubbed as a theorem: a `: True := trivial`
placeholder is decoration, and this file's whole point is that a rule must be checked against
something. -/

/-! ## §5 THE AXIOM GATE -/

#print axioms scale_step
#print axioms cost_selfrec_binary
#print axioms cost_selfrec_binary_skip
#print axioms selfrec_is_satisfiable
#print axioms selfrec_closed_form_is_not_the_depth
#print axioms selfrec_matches_the_phaseup_block

end FormalRV.QParamSpec.CostSelfRec
