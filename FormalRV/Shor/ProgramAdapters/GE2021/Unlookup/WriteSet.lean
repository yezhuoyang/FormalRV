/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WriteSet
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **What the power-product gadgets DRIVE** — as opposed to what they MENTION.

  ## Why this file exists rather than a corollary of `Unlookup/Footprint`

  `Footprint.lean` bounds `Circ.wires`, via `ppSet addrBase ppBase k`, which is

      (∃ j < k, w = addrBase + j)  ∨  (∃ m < 2^k, w = ppBase + m).

  That set is CORRECT and it is TIGHT — and it is still useless for the question Step 8 asks.  The
  fold needs *"window `n`'s address register is not disturbed"*, and `ppSet`'s FIRST disjunct is the
  address register.  The bound cannot be improved, because `ppBody` genuinely does mention every
  address wire: it reads them, as `CX`/`CCX` controls.

  So the gap was never a missing lemma about `wires`.  `Circ.wires` is the wrong observable — it
  identifies a control with a target — and no theorem stated in it can distinguish a read from a
  write.  `Circ.writeWires` can, and this module is the same footprint argument re-run in it.

  ## The result is much SHARPER than the `wires` one, not merely different

  | observable | ppBody's footprint |
  |---|---|
  | `Circ.wires` | the address block ∪ the power-product block |
  | `Circ.writeWires` | ★ the power-product block ALONE — **a half-space, `ppBase ≤ ·`** |

  Every driven wire is `ppBase`, `ppBase + 1`, `ppBase + 2^i`, or `ppBase + S + 2^i`.  The address
  register appears in `ppBody` exclusively in control position — which is the whole design of an
  unlookup, and now it is a theorem rather than a reading of the source.

  ## The side condition, and why it is the honest one

  `ppBaseE` must not mention the loop binders `"i"` and `"S"` (`hi`/`hS`).  Without it the base is
  captured and "above `ppBase`" means a different number in each iteration — `CircSubst`'s
  `wires_substE_needs_AvoidsB` already records that capture here is real, not hypothetical.  It is
  the same condition `Footprint.lean` discharges by `decide` at every shipped call site, and it is a
  property of the ARGUMENT EXPRESSION, never of the state.

  ## Scope

  `WritesAbove` is matched to `Circ.denote` (both send `.H` to the identity) and to nothing else.
  `relInnerBody`'s `H` and `CZ` are therefore invisible here — correctly for a `denote`-level frame,
  and NOT correctly for a phase-faithful one.  See `CircSyntax.WritesAbove`'s soundness note; the
  standing repo lesson is that five phase defects once survived 53 value guards.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Descent.CallInv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Descent.CallInv (eval_cons_notFree)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. `powerProduct`

All four leaf obligations are `b ≤ ppBase + …`, so they close by `Nat.le_add_right` alone.  That is
the payoff of `WritesAbove` bounding a HALF-SPACE: no set membership, and no `omega` — which cannot
see that `2 ^ x ≥ 0` once it casts the exponent, and silently fails on exactly these goals. -/

/-- `b ≤ x` lifts through two `+`, which is the shape of every `ppBase + S + 2^i` obligation. -/
private theorem le_add_add (b x y z : Nat) (h : b ≤ x) : b ≤ x + y + z :=
  Nat.le_trans (Nat.le_trans h (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

/-- The inner AND loop drives only `ppBase + S + 2^i`. -/
theorem ppInner_writesAbove (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) (b : Nat)
    (hS : "S" ∉ ppBaseE.freeVars []) (hb : b ≤ ppBaseE.eval env aenv) :
    WritesAbove env aenv b (ppInner addrBaseE ppBaseE) := by
  refine writesAbove_forRange env aenv b "S" (.lit 1) (.pow (.lit 2) (.var "i")) _ ?_
  intro m
  refine writesAbove_CCX _ aenv b _ _ _ ?_
  exact le_add_add b _ _ _ (Nat.le_trans hb (Nat.le_of_eq
    (eval_cons_notFree ppBaseE "S" hS ((GExpr.lit 1).eval env aenv + m) env aenv).symm))

/-- The outer body: a free `CX` into the block, then the AND loop. -/
theorem ppOuterBody_writesAbove (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr)
    (b : Nat) (hS : "S" ∉ ppBaseE.freeVars []) (hb : b ≤ ppBaseE.eval env aenv) :
    WritesAbove env aenv b (ppOuterBody addrBaseE ppBaseE) := by
  refine writesAbove_seq env aenv b _ _ ?_ (ppInner_writesAbove env aenv addrBaseE ppBaseE b hS hb)
  exact writesAbove_CX env aenv b _ _ (Nat.le_trans hb (Nat.le_add_right _ _))

/-- **★★★ `powerProduct` drives NOTHING below its own block.**

In particular it does not touch the address register — which it reads on every gate.  This is the
statement `Circ.wires` cannot make. -/
theorem ppBody_writesAbove (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (hi : "i" ∉ ppBaseE.freeVars []) (hS : "S" ∉ ppBaseE.freeVars []) :
    WritesAbove env aenv (ppBaseE.eval env aenv) (ppBody kE addrBaseE ppBaseE) := by
  refine writesAbove_seq env aenv _ _ _ (writesAbove_X env aenv _ _ (Nat.le_refl _)) ?_
  refine writesAbove_seq env aenv _ _ _ ?_ ?_
  · exact writesAbove_CX env aenv _ _ _ (Nat.le_add_right _ _)
  · refine writesAbove_forRange env aenv _ "i" (.lit 1) kE _ ?_
    intro k
    refine ppOuterBody_writesAbove _ aenv addrBaseE ppBaseE _ hS ?_
    exact Nat.le_of_eq
      (eval_cons_notFree ppBaseE "i" hi ((GExpr.lit 1).eval env aenv + k) env aenv).symm

/-! ## §2. `powerProductRelease`

The release is the interesting half: it MEASURES, and `writeWires`' `.measure q _` arm names the
QUBIT.  So the measured wires are in the write set — which is what we want, since a measurement does
disturb the qubit's classical readout.  Its `H` and `CZ` are not; see the header's scope note. -/

/-- One released ancilla.  Three of its four gates drive nothing (`H`, the `cif`'s `CZ`); the two
that do — the measure and the reset `X` — both sit at `ppBase + S + 2^i`. -/
theorem relInnerBody_writesAbove (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr)
    (b : Nat) (hb : b ≤ ppBaseE.eval env aenv) :
    WritesAbove env aenv b (relInnerBody addrBaseE ppBaseE) := by
  have hpos : b ≤ GExpr.eval env aenv
      (.add (.add ppBaseE (.var "S")) (.pow (.lit 2) (.var "i"))) := by
    exact le_add_add b _ _ _ hb
  refine writesAbove_seq env aenv b _ _ (writesAbove_of_nil env aenv b _ (writeWires_H _ _ _)) ?_
  refine writesAbove_seq env aenv b _ _ (writesAbove_measure env aenv b _ _ hpos) ?_
  refine writesAbove_cif env aenv b _ _ ?_
  exact writesAbove_seq env aenv b _ _
    (writesAbove_of_nil env aenv b _ (writeWires_CZ _ _ _ _))
    (writesAbove_X env aenv b _ hpos)

theorem relInner_writesAbove (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) (b : Nat)
    (hS : "S" ∉ ppBaseE.freeVars []) (hb : b ≤ ppBaseE.eval env aenv) :
    WritesAbove env aenv b (relInner addrBaseE ppBaseE) := by
  refine writesAbove_forRange env aenv b "S" (.lit 1) (.pow (.lit 2) (.var "i")) _ ?_
  intro m
  refine relInnerBody_writesAbove _ aenv addrBaseE ppBaseE b ?_
  exact le_trans hb
    (Nat.le_of_eq (eval_cons_notFree ppBaseE "S" hS ((GExpr.lit 1).eval env aenv + m) env aenv).symm)

/-- ★ The DESCENDING loop.  `forRangeDown` binds `("i", k)` with no `lo` offset — a different
binder shape from `forRange`, and the reason `writesAbove_forRangeDown` is a separate combinator. -/
theorem relOuter_writesAbove (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (b : Nat) (hi : "i" ∉ ppBaseE.freeVars []) (hS : "S" ∉ ppBaseE.freeVars [])
    (hb : b ≤ ppBaseE.eval env aenv) :
    WritesAbove env aenv b (relOuter kE addrBaseE ppBaseE) := by
  refine writesAbove_forRangeDown env aenv b "i" kE _ ?_
  intro k
  refine relInner_writesAbove _ aenv addrBaseE ppBaseE b hS ?_
  exact le_trans hb (Nat.le_of_eq (eval_cons_notFree ppBaseE "i" hi k env aenv).symm)

theorem relCopies_writesAbove (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (b : Nat) (hi : "i" ∉ ppBaseE.freeVars []) (hb : b ≤ ppBaseE.eval env aenv) :
    WritesAbove env aenv b (relCopies kE addrBaseE ppBaseE) := by
  refine writesAbove_forRange env aenv b "i" (.lit 0) kE _ ?_
  intro k
  refine writesAbove_CX _ aenv b _ _ ?_
  exact Nat.le_trans (Nat.le_trans hb (Nat.le_of_eq
    (eval_cons_notFree ppBaseE "i" hi ((GExpr.lit 0).eval env aenv + k) env aenv).symm))
    (Nat.le_add_right _ _)

/-- **★★★ `powerProductRelease` drives nothing below its own block either.** -/
theorem relBody_writesAbove (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (hi : "i" ∉ ppBaseE.freeVars []) (hS : "S" ∉ ppBaseE.freeVars []) :
    WritesAbove env aenv (ppBaseE.eval env aenv) (relBody kE addrBaseE ppBaseE) := by
  refine writesAbove_seq env aenv _ _ _
    (relOuter_writesAbove env aenv kE addrBaseE ppBaseE _ hi hS (Nat.le_refl _)) ?_
  exact writesAbove_seq env aenv _ _ _
    (relCopies_writesAbove env aenv kE addrBaseE ppBaseE _ hi (Nat.le_refl _))
    (writesAbove_X env aenv _ _ (Nat.le_refl _))

/-! ## §3. The consumer's form — anything below the block is untouched -/

/-- Both power-product gadgets, in the shape `denote_frame_qubit_of_writeWires` consumes. -/
theorem pp_stages_notMem_writeWires (env : VarEnv) (aenv : ArrEnv)
    (kE addrBaseE ppBaseE : GExpr) (p : Nat)
    (hi : "i" ∉ ppBaseE.freeVars []) (hS : "S" ∉ ppBaseE.freeVars [])
    (hp : p < ppBaseE.eval env aenv) :
    p ∉ (ppBody kE addrBaseE ppBaseE).writeWires env aenv
    ∧ p ∉ (relBody kE addrBaseE ppBaseE).writeWires env aenv :=
  ⟨notMem_writeWires_of_writesAbove env aenv _ _ p
      (ppBody_writesAbove env aenv kE addrBaseE ppBaseE hi hS) hp,
   notMem_writeWires_of_writesAbove env aenv _ _ p
      (relBody_writesAbove env aenv kE addrBaseE ppBaseE hi hS) hp⟩

/-! ## §4. ★ ANTI-VACUITY

Three controls: one that the side condition is load-bearing, one that the write set is non-empty,
one that the theorem answers the question Step 8 actually asks. -/

/-- ★ **A captured base breaks it, and the break is not subtle.**  Take `ppBaseE = .var "i"` — which
mentions the loop binder — and read it at an environment where `"i"` is `100`.  The OUTER reading of
the base is therefore `100`, but inside the loop the binder shadows it with `0`, so the gadget drives
wire `1`.  `1 < 100`, so `WritesAbove` is false.

This is the same capture `CircSubst.wires_substE_needs_AvoidsB` exhibits for `wires`; it is recorded
again here because `hi`/`hS` are the ONLY hypotheses of §1–§3 and a reader is entitled to ask
whether they do anything. -/
theorem writesAbove_needs_hi :
    ¬ WritesAbove [("i", 100)] [] ((GExpr.var "i").eval [("i", 100)] [])
        (relCopies (.lit 1) (.lit 40) (.var "i")) := by
  intro h
  have h1 : (1 : Nat) ∈ (relCopies (.lit 1) (.lit 40) (.var "i")).writeWires [("i", 100)] [] := by
    decide
  have := h 1 h1
  have h2 : (GExpr.var "i").eval [("i", 100)] [] = 100 := by decide
  omega

/-- ★ **The write set is not empty**, at BOTH shipped halves.

`w = 3`, so the low half is `ppBody (kLE 3 = 1) 19 25` and the high half is
`ppBody (kHE 3 = 2) (hiAddrE 3 19 = 20) 27`.  ⚠ Corrected 2026-07-29: this control first read
`ppBody 2 19 25`, which is neither — it pairs the HIGH half's `k` with the LOW half's bases, a term
the program never builds. -/
theorem ppBody_really_writes :
    (25 : Nat) ∈ (ppBody (.lit 1) (.lit 19) (.lit 25)).writeWires [] []
    ∧ (25 : Nat) ∈ (relBody (.lit 1) (.lit 19) (.lit 25)).writeWires [] []
    ∧ (27 : Nat) ∈ (ppBody (.lit 2) (.lit 20) (.lit 27)).writeWires [] []
    ∧ (27 : Nat) ∈ (relBody (.lit 2) (.lit 20) (.lit 27)).writeWires [] [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- ⚠★ **AND HERE IS WHAT THE CONTROL ABOVE WOULD HAVE HIDDEN.**

At the shipped LOW half (`kL = w/2 = 1`) the release's two nested loops are EMPTY:
`relOuter` is `forRangeDown "i" 1`, so `i = 0`; `relInner` is then `forRange "S" 1 (2^0) = [1,1)`.
So `relInnerBody`, `relInner` and `relOuter` all have write set `[]` at the shipped low half, and
§2's three theorems about them say nothing there.

They are not wrong and they are not useless — the HIGH half runs at `kH = 2` where the loops are
non-empty — but "`relBody` drives only its block" is carried at the low half entirely by
`relCopies` and the trailing `X`.  Recorded because a single-half control would have reported the
release as covered. -/
theorem shipped_low_half_release_loops_are_empty :
    (relOuter (.lit 1) (.lit 19) (.lit 25)).writeWires [] [] = []
    ∧ (relOuter (.lit 2) (.lit 20) (.lit 27)).writeWires [] [] ≠ [] := by
  refine ⟨by decide, by decide⟩

/-- ★★★ **The question Step 8 asks, answered.**  At the shipped window-0 layout
(`addrBase = 19`, `ppLow = 25`, `w = 3`) every address wire is BELOW the power-product base, so
neither power-product gadget disturbs any of them — even though all three appear in `Circ.wires`.

Compare `Unlookup/Footprint.ppBody_confinedIn_at`, which is true, tight, and cannot state this. -/
theorem shipped_addresses_untouched :
    ∀ j < 3, (19 + j) ∉ (ppBody (.lit 1) (.lit 19) (.lit 25)).writeWires [] []
             ∧ (19 + j) ∉ (relBody (.lit 1) (.lit 19) (.lit 25)).writeWires [] [] := by
  intro j hj
  refine pp_stages_notMem_writeWires [] [] (.lit 1) (.lit 19) (.lit 25) (19 + j)
    (by decide) (by decide) ?_
  have : (GExpr.lit 25).eval [] [] = 25 := by decide
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.ppInner_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.ppOuterBody_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.ppBody_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.relInnerBody_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.relInner_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.relOuter_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.relCopies_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.relBody_writesAbove
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.pp_stages_notMem_writeWires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.writesAbove_needs_hi
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.ppBody_really_writes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.shipped_low_half_release_loops_are_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet.shipped_addresses_untouched

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet
