/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Functional
  ════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **The window fold ACCUMULATES** — Step 8's value column.

  ## Why the existing loop rule is not enough

  `Fold/Workspace.mulAddFold_preserves` crosses a `forRange` with an INVARIANT: something true
  before each window and true after it.  The window fold's value is not of that shape.  Each window
  *changes* the accumulator — by its own table entry — so what has to cross the loop is an
  ACCUMULATION, and no rule in the tree expressed one.

  `mulAddFold_accumulates` below is that rule: if every window adds `word k` to the contiguous
  decode, the whole fold adds `Σ_{k < numWin} word k`.  It is stated over an arbitrary `word :
  Nat → Nat` and an arbitrary body, so it is reusable by both multiplication passes and by the
  modexp fold above them; the GE2021-specific content stays in its `hstep`, which is exactly
  `LookupAdd/Functional.laWindow_value` at window `k`.

  ⚠⚠ **CORRECTION (2026-07-29).**  An earlier version of this header said `hstep`'s ∀-state
  quantification is "the same non-negotiable price `mulAddFold_preserves` documents, and
  `laWindow_value` pays it".  **That is FALSE.**  Relating output decode to INPUT decode is
  necessary but not sufficient: `LaPre` carries five STATE conditions, so the window's value
  theorem does not hold at an arbitrary state, and §1b shows the ∀-state rule then forces
  `word ≡ 0`.  Use `mulAddFold_accumulates_inv` (§1b), never §1, on a real body.

  ## ⚠ The `.call` trap applies here too

  The SHIPPED fold body is `laCall …`, an un-inlined `Circ.call`, and `Circ.denote` sends `.call`
  to the identity — `Fold/Workspace.shipped_fold_denote_is_identity` proves it.  So instantiating
  this rule at the shipped term would give a TRUE and EMPTY theorem (`word k = 0` for every `k`).
  Every non-vacuous instance must supply the EXPANDED window, i.e. `laWindow`, whose region
  arguments genuinely depend on `k`.  §2 exhibits both sides of that.

  ## What this module does NOT claim

  It says nothing about which number `word k` is.  Identifying `word k` with the paper's
  `a·2^(w·k)·v mod N` is the windowed-multiplier arithmetic, which lives in `RunwayWindowed/` and is
  Step 9's business.  Here `word` is an opaque per-window quantity supplied by the caller — which is
  precisely what makes the rule reusable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
import FormalRV.Contract.Instances.CircIR
import FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous (contiguousDecode)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★★ THE ACCUMULATING FOLD RULE -/

/-- **★★★ A fold of per-window additions adds the SUM.**

The reusable half of Step 8: it knows nothing about the QROM, the adder, the runway layout or the
table — only that each window moves the contiguous decode up by some `word k`. -/
theorem mulAddFold_accumulates (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (gSep pc q : Nat) (word : Nat → Nat)
    (hstep : ∀ (t : DState) (k : Nat),
      contiguousDecode gSep pc
          (fun i => (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + word k) :
    ∀ (s : DState),
      contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv (mulAddFold numWinE laB) s).1 (i + q))
        = contiguousDecode gSep pc (fun i => s.1 (i + q))
          + (((List.range (numWinE.eval env aenv)).map word).sum) := by
  -- ★ ONE CITATION, no induction.  `Contract.Transfer` §4b's `accumulates_foldRun_trivial` is this
  -- statement with the circuit, the decoder and the environment abstracted away.
  have go : ∀ (ks : List Nat) (t : DState),
      contiguousDecode gSep pc
          (fun i => (ks.foldl (fun acc k =>
            Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + ((ks.map word).sum) :=
    FormalRV.Contract.accumulates_foldRun_trivial
      (step := fun k acc => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc)
      (d := fun t : DState => contiguousDecode gSep pc (fun i => t.1 (i + q)))
      (word := word) (fun k t => hstep t k)
  intro s
  show contiguousDecode gSep pc
      (fun i => ((List.range (numWinE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
        (fun acc k => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) s).1 (i + q)) = _
  show contiguousDecode gSep pc
      (fun i => ((List.range (numWinE.eval env aenv - 0)).foldl
        (fun acc k => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) s).1 (i + q)) = _
  rw [Nat.sub_zero]
  exact go _ s

/-! ### ⚠⚠ §1b. THE ∀-STATE FORM ABOVE CANNOT BE INSTANTIATED NON-VACUOUSLY — use this one

`mulAddFold_accumulates` demands its step at an ARBITRARY state, which is right for an INVARIANT
(`mulAddFold_preserves` has the same shape) and **wrong for an ACCUMULATION**.  The window body's
value theorem is not ∀-state: `LookupAdd/Functional.LaPre` carries five state conditions
(`ctrl_set`, `SegPre.anc_clean`, `SegPre.word_clean`, `high_clean`, and `IterReadyAt` alongside).

The consequence is fatal and was found by an adversarial pass, not by the type checker.  Take
`t.1 = fun _ => false`: the sub-tree control is LOW, so `QROM/Functional.read_bit_ctrl_low` says the
read writes nothing, `gRunwayAdd_accumulates` then moves the decode by `0`, and the release is
decode-invisible — so the ∀-state `hstep` at that state asserts `X = X + word k`, forcing
`word k = 0` for every `k`.  The only instantiation of §1 at the real window body is therefore the
zero one, i.e. exactly the trap `shipped_fold_accumulates_zero` records for the un-expanded body,
reappearing at the EXPANDED one.

§1 is kept because it is true and because that trap is worth having stated.  Every real consumer
must use the invariant-carrying rule below, whose `inv` is the fold's actual precondition bundle. -/

/-- **★★★ THE ACCUMULATING FOLD RULE, INVARIANT-CARRYING.**

`inv` is what each window must re-establish for the next one — for GE2021's window fold that is
`st ctrl = true`, `word_clean`, `anc_clean` at each window's zone, `high_clean`, and `IterReadyAt`.
This is the shape `Fold/Workspace.lean` already says is the only one that works for a shared
register, now on the value column. -/
theorem mulAddFold_accumulates_inv (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (gSep pc q : Nat) (word : Nat → Nat) (inv : DState → Prop)
    (hpres : ∀ (t : DState) (k : Nat), inv t →
      inv (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t))
    (hstep : ∀ (t : DState) (k : Nat), inv t →
      contiguousDecode gSep pc
          (fun i => (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + word k) :
    ∀ (s : DState), inv s →
      contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv (mulAddFold numWinE laB) s).1 (i + q))
        = contiguousDecode gSep pc (fun i => s.1 (i + q))
          + (((List.range (numWinE.eval env aenv)).map word).sum) := by
  -- ★ ONE CITATION, no induction — `Contract.Transfer` §4b's invariant-carrying accumulation rule,
  -- which is the shape this module's own header argues is the only usable one.
  have go : ∀ (ks : List Nat) (t : DState), inv t →
      contiguousDecode gSep pc
          (fun i => (ks.foldl (fun acc k =>
            Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + ((ks.map word).sum) :=
    FormalRV.Contract.accumulates_foldRun
      (step := fun k acc => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc)
      (inv := inv)
      (d := fun t : DState => contiguousDecode gSep pc (fun i => t.1 (i + q)))
      (word := word) (fun k t ht => hpres t k ht) (fun k t ht => hstep t k ht)
  intro s hs
  show contiguousDecode gSep pc
      (fun i => ((List.range (numWinE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
        (fun acc k => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) s).1 (i + q)) = _
  show contiguousDecode gSep pc
      (fun i => ((List.range (numWinE.eval env aenv - 0)).foldl
        (fun acc k => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) s).1 (i + q)) = _
  rw [Nat.sub_zero]
  exact go _ s hs

/-- **★★★★ THE BOUNDED WINDOW-FOLD ACCUMULATION** — `hpres`/`hstep` required only at `k < numWin`.

⚠ The unbounded rule above cannot be instantiated at the shipped loaded layout, and the reason is not
cosmetic: the loaded window geometry frames the sub-tree control at every window EXCEPT `k = 71`
(`TwoPass.ld_ctrl_frame_fails_at_window_71` — there the control IS window 71's high power-product base).
`numWin = 2`, so the fold never approaches it, but a ∀-`k` hypothesis is unsatisfiable regardless.

★ Built on `Contract.accumulates_foldRun_mem`, the bounded twin of the rule the unbounded version cites.
The invariant column already had `invariant_foldRun_mem`; the accumulation column did not, and that
asymmetry is what blocked the value ladder at the pass. -/
theorem mulAddFold_accumulates_inv_lt (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (gSep pc q : Nat) (word : Nat → Nat) (inv : DState → Prop)
    (hpres : ∀ (t : DState) (k : Nat), k < numWinE.eval env aenv → inv t →
      inv (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t))
    (hstep : ∀ (t : DState) (k : Nat), k < numWinE.eval env aenv → inv t →
      contiguousDecode gSep pc
          (fun i => (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + word k) :
    ∀ (s : DState), inv s →
      contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv (mulAddFold numWinE laB) s).1 (i + q))
        = contiguousDecode gSep pc (fun i => s.1 (i + q))
          + (((List.range (numWinE.eval env aenv)).map word).sum) := by
  have go : ∀ (ks : List Nat),
      (∀ k, k ∈ ks → ∀ t : DState, inv t →
        inv (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t)) →
      (∀ k, k ∈ ks → ∀ t : DState, inv t →
        contiguousDecode gSep pc
            (fun i => (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (i + q))
          = contiguousDecode gSep pc (fun i => t.1 (i + q)) + word k) →
      ∀ (t : DState), inv t →
        contiguousDecode gSep pc
            (fun i => (ks.foldl (fun acc k =>
              Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) t).1 (i + q))
          = contiguousDecode gSep pc (fun i => t.1 (i + q)) + ((ks.map word).sum) :=
    FormalRV.Contract.accumulates_foldRun_mem
      (step := fun k acc => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc)
      (inv := inv)
      (d := fun t : DState => contiguousDecode gSep pc (fun i => t.1 (i + q)))
      (word := word)
  intro s hs
  show contiguousDecode gSep pc
      (fun i => ((List.range (numWinE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
        (fun acc k => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) s).1 (i + q)) = _
  show contiguousDecode gSep pc
      (fun i => ((List.range (numWinE.eval env aenv - 0)).foldl
        (fun acc k => Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB acc) s).1 (i + q)) = _
  rw [Nat.sub_zero]
  exact go _ (fun k hk t ht => hpres t k (List.mem_range.mp hk) ht)
    (fun k hk t ht => hstep t k (List.mem_range.mp hk) ht) s hs

/-- **★ The ∀-state rule is the `inv = True` special case** — so §1 is not a separate theorem, it is
the degenerate instance, which is precisely why it forces `word ≡ 0` on any body whose value theorem
needs a precondition. -/
theorem accumulates_is_the_trivial_invariant (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (laB : Circ) (gSep pc q : Nat) (word : Nat → Nat)
    (hstep : ∀ (t : DState) (k : Nat),
      contiguousDecode gSep pc
          (fun i => (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + word k) :
    ∀ (s : DState),
      contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv (mulAddFold numWinE laB) s).1 (i + q))
        = contiguousDecode gSep pc (fun i => s.1 (i + q))
          + (((List.range (numWinE.eval env aenv)).map word).sum) :=
  fun s => mulAddFold_accumulates_inv env aenv numWinE laB gSep pc q word (fun _ => True)
    (fun _ _ _ => trivial) (fun t k _ => hstep t k) s trivial

/-- The `Nat`-indexed form, for a caller who prefers a `Finset`-free sum over `range n`. -/
theorem mulAddFold_accumulates_range (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (gSep pc q n : Nat) (word : Nat → Nat) (hn : numWinE.eval env aenv = n)
    (hstep : ∀ (t : DState) (k : Nat),
      contiguousDecode gSep pc
          (fun i => (Circ.denote (("k", (0 : Nat) + k) :: env) aenv laB t).1 (i + q))
        = contiguousDecode gSep pc (fun i => t.1 (i + q)) + word k) :
    ∀ (s : DState),
      contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv (mulAddFold numWinE laB) s).1 (i + q))
        = contiguousDecode gSep pc (fun i => s.1 (i + q))
          + (((List.range n).map word).sum) := by
  intro s
  rw [mulAddFold_accumulates env aenv numWinE laB gSep pc q word hstep s, hn]

/-! ## §2. ANTI-VACUITY — the rule is not about the identity circuit

`#verify_clean` cannot see that a fold rule was instantiated at a body that does nothing.  The two
theorems below pin both sides: the shipped (un-inlined) body makes the rule TRUE AND EMPTY, and a
real body makes it fire. -/

/-- **★ THE `.call` TRAP, in the value column.**  With the SHIPPED window body the fold's action is
the identity, so the rule holds at `word = fun _ => 0` — a true theorem about a circuit that moves
nothing.  Any non-vacuous instance must expand the body first. -/
theorem shipped_fold_accumulates_zero (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr)
    (wE WE bitsE gSepE pieceLenE qStartE mE tSizeE ctrlE cbE : GExpr) (gSep pc q : Nat) :
    ∀ (s : DState),
      contiguousDecode gSep pc
          (fun i => (Circ.denote env aenv (mulAddFold numWinE
            (laCall wE WE bitsE gSepE pieceLenE qStartE mE numWinE tSizeE ctrlE cbE)) s).1 (i + q))
        = contiguousDecode gSep pc (fun i => s.1 (i + q))
          + (((List.range (numWinE.eval env aenv)).map (fun _ => 0)).sum) := by
  refine mulAddFold_accumulates env aenv numWinE _ gSep pc q (fun _ => 0) (fun t k => ?_)
  show contiguousDecode gSep pc (fun i => t.1 (i + q))
    = contiguousDecode gSep pc (fun i => t.1 (i + q)) + 0
  omega

/-- **★ …and with a REAL body the rule fires and the sum is non-zero.**  One window that sets the
low segment's augend bit moves the contiguous decode from `0` to `1`, so `word` is not forced to be
the zero function and §1 is not an equation between two copies of the same number. -/
theorem accumulates_fires_on_a_real_body :
    contiguousDecode 1 1
        (fun i => (Circ.denote [] [] (Circ.X (.lit 1)) (fun _ => false, fun _ => false)).1 (i + 0))
      = contiguousDecode 1 1 (fun i => (fun _ : Nat => false) (i + 0)) + 1 := by decide

end FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional

-- ★ The `Contract.Transfer` §4b LOOP/FOLD rules are gated HERE, on the same principle
-- `CircEGateRail` uses for §2b and `CircEGateWeld` for §1b: `Contract/` may not import the verifier
-- (`Contract/README.md`), so the first consumer below the boundary carries the gates.  This module
-- is the consumer that motivated the accumulation rule.
#verify_clean FormalRV.Contract.foldRun_nil
#verify_clean FormalRV.Contract.foldRun_cons
#verify_clean FormalRV.Contract.invariant_foldRun_mem
#verify_clean FormalRV.Contract.invariant_foldRun
#verify_clean FormalRV.Contract.accumulates_foldRun
#verify_clean FormalRV.Contract.accumulates_foldRun_trivial

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.mulAddFold_accumulates
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.mulAddFold_accumulates_inv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.mulAddFold_accumulates_inv_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.accumulates_is_the_trivial_invariant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.mulAddFold_accumulates_range
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.shipped_fold_accumulates_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional.accumulates_fires_on_a_real_body
