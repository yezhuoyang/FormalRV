/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Footprint
  ═══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **The power-product footprints AT THE CALL SITE** — the instantiation that
  closes Steps 6, 7 and 8's last residual.

  ## What was stuck, and what unsticks it

  `Unlookup/Layout.lean` proves `ppBody_confinedIn` / `relBody_confinedIn` at every width, but at the
  BARE parameter names `ppBody (.var "k") (.var "addrBase") (.var "ppBase")`.  `unlkAt` applies the
  same bodies at COMPOUND arguments (`kLE wE = .div wE (.lit 2)`,
  `hiAddrE wE addrBaseE = .add addrBaseE (.div wE (.lit 2))`).  Those are different Lean terms, so
  the certificates did not apply and Steps 6–8 had to take their footprint facts as hypotheses,
  discharged only at the shipped configuration.

  `CircSubst.confinedIn_substE` removes that gap generically.  This module is the instantiation, and
  it is ONE `rfl` plus two decidable side conditions — no footprint reasoning is redone.

  ## The three ingredients, none of them new

  1. **Applying a body to arguments IS substituting them** (§1).  `ppBody kE aE pE` is
     `(ppBody (.var "k") (.var "addrBase") (.var "ppBase")).substE [("k",kE),("addrBase",aE),("ppBase",pE)]`
     by `rfl`, because the three parameter names are disjoint from the loop binders `"i"`/`"S"` and
     `Circ.substE`'s binder filter therefore keeps all three entries.
  2. **`CircSubst.confinedIn_substE`** transfers the certificate across that substitution.
  3. **`Unlookup/Layout`'s existing `ppBody_confinedIn` / `relBody_confinedIn`** supply the content,
     unchanged.

  ## The side conditions are about the ARGUMENTS, not the state

  That is the improvement.  What Steps 6–8 previously assumed was a fact about wires at one
  configuration; what they can now discharge is two DECIDABLE properties of the three argument
  expressions:

  * `AvoidsB` — no argument mentions `"i"` or `"S"`.  Measured for the shipped arguments: their free
    variables are `{w}`, `{addrBase}`, `{ppLow}` (low half) and `{w}`, `{addrBase, w}`, `{ppHigh}`
    (high half).  `CircSubst.wires_substE_needs_AvoidsB` shows capture is real without it.
  * array-freeness — no argument is a table read.  `CircSubst.wires_substE_needs_arrFree` shows the
    `sigmaEval` mismatch is real without it.

  Both hold by `decide` at every call site the frozen program contains, because a gadget argument is
  built from parameters and literals.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircSubst
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Layout
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Descent.CallInv (sigmaEval loopBinders AvoidsB)
open FormalRV.Shor.ProgramAdapters.CircSubst (confinedIn_substE)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupLayout (ppSet ppBody_confinedIn relBody_confinedIn)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★ APPLYING THE BODY IS SUBSTITUTING INTO IT

The two `rfl`s that make the whole transfer available.  They hold at EVERY argument tuple, not just
the shipped one: `Circ.substE`'s binder filter drops an entry only when its name equals the binder,
and `"k"`/`"addrBase"`/`"ppBase"` are none of `"i"`/`"S"`. -/

/-- The substitution a call site performs. -/
def sigmaPP (kE addrBaseE ppBaseE : GExpr) : List (String × GExpr) :=
  [("k", kE), ("addrBase", addrBaseE), ("ppBase", ppBaseE)]

/-- **★ The power-product COMPUTE at any arguments IS the bare body substituted.** -/
theorem ppBody_is_substE (kE addrBaseE ppBaseE : GExpr) :
    ppBody kE addrBaseE ppBaseE
      = (ppBody (.var "k") (.var "addrBase") (.var "ppBase")).substE
          (sigmaPP kE addrBaseE ppBaseE) := rfl

/-- **★ …and the RELEASE likewise.** -/
theorem relBody_is_substE (kE addrBaseE ppBaseE : GExpr) :
    relBody kE addrBaseE ppBaseE
      = (relBody (.var "k") (.var "addrBase") (.var "ppBase")).substE
          (sigmaPP kE addrBaseE ppBaseE) := rfl

/-- The binders each body introduces — the list `AvoidsB` must avoid. -/
theorem loopBinders_ppBody :
    loopBinders (ppBody (.var "k") (.var "addrBase") (.var "ppBase")) = ["i", "S"] := rfl

theorem loopBinders_relBody :
    loopBinders (relBody (.var "k") (.var "addrBase") (.var "ppBase")) = ["i", "S", "i"] := rfl

/-! ## §2. THE ENVIRONMENT LOOKUPS THE LEAF CERTIFICATE ASKS FOR

`ppBody_confinedIn` wants `(GExpr.var "k").eval env' aenv = k` and the two siblings.  At
`env' = sigmaEval σ env ++ env` those are the first three entries, so each is a one-step lookup —
which is exactly why the transfer costs nothing. -/

theorem eval_k (kE addrBaseE ppBaseE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var "k").eval (sigmaEval (sigmaPP kE addrBaseE ppBaseE) env ++ env) aenv
      = kE.eval env [] := rfl

theorem eval_addrBase (kE addrBaseE ppBaseE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var "addrBase").eval (sigmaEval (sigmaPP kE addrBaseE ppBaseE) env ++ env) aenv
      = addrBaseE.eval env [] := rfl

theorem eval_ppBase (kE addrBaseE ppBaseE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var "ppBase").eval (sigmaEval (sigmaPP kE addrBaseE ppBaseE) env ++ env) aenv
      = ppBaseE.eval env [] := rfl

/-! ## §3. ★★★ THE FOOTPRINTS, AT ANY ARGUMENTS -/

/-- **★★★ The power-product COMPUTE's footprint, at any argument expressions.**

Same conclusion as `ppBody_confinedIn`, now about the term the call site actually builds.  The two
hypotheses are decidable properties of the ARGUMENTS; the `1 ≤ k` is `Layout.lean`'s own, and its
header records that it is real (at `k = 0` the gadget's unconditional `CX addrBase (ppBase+1)`
escapes a one-wire block). -/
theorem ppBody_confinedIn_at (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (hA : AvoidsB (sigmaPP kE addrBaseE ppBaseE) ["i", "S"])
    (harr : ∀ p ∈ sigmaPP kE addrBaseE ppBaseE, p.2.arrSyms = [])
    (hk1 : 1 ≤ kE.eval env []) :
    confinedIn env aenv
      (ppSet (addrBaseE.eval env []) (ppBaseE.eval env []) (kE.eval env [])) ()
      (ppBody kE addrBaseE ppBaseE) := by
  rw [ppBody_is_substE kE addrBaseE ppBaseE]
  refine confinedIn_substE env aenv _ () _ _ ?_ harr ?_
  · rw [loopBinders_ppBody]; exact hA
  · exact ppBody_confinedIn _ aenv _ _ _
      (eval_k kE addrBaseE ppBaseE env aenv) (eval_addrBase kE addrBaseE ppBaseE env aenv)
      (eval_ppBase kE addrBaseE ppBaseE env aenv) hk1

/-- **★★★ The RELEASE's footprint, at any argument expressions.**  No `1 ≤ k` here — the release
touches nothing at `k = 0`, an asymmetry `Layout.lean` measured before either proof was written. -/
theorem relBody_confinedIn_at (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (hA : AvoidsB (sigmaPP kE addrBaseE ppBaseE) ["i", "S", "i"])
    (harr : ∀ p ∈ sigmaPP kE addrBaseE ppBaseE, p.2.arrSyms = []) :
    confinedIn env aenv
      (ppSet (addrBaseE.eval env []) (ppBaseE.eval env []) (kE.eval env [])) ()
      (relBody kE addrBaseE ppBaseE) := by
  rw [relBody_is_substE kE addrBaseE ppBaseE]
  refine confinedIn_substE env aenv _ () _ _ ?_ harr ?_
  · rw [loopBinders_relBody]; exact hA
  · exact relBody_confinedIn _ aenv _ _ _
      (eval_k kE addrBaseE ppBaseE env aenv) (eval_addrBase kE addrBaseE ppBaseE env aenv)
      (eval_ppBase kE addrBaseE ppBaseE env aenv)

/-! ## §4. ★★ THE FORM STEPS 6–8 CONSUME

Their hypotheses are `p ∉ … .wires env aenv`.  A footprint certificate gives exactly that for any
`p` outside the set, which is one function application. -/

/-- A position below the address zone is outside both blocks — the shape
`RunwayChain/Layout.pos_lt_addrBase` delivers. -/
theorem not_ppSet_of_lt (addrBase ppBase k p : Nat) (hp : p < addrBase) (hle : addrBase ≤ ppBase) :
    ¬ ppSet addrBase ppBase k () p := by
  rintro (⟨j, _, rfl⟩ | ⟨m, _, rfl⟩) <;> omega

/-- ★★★ **The UPWARD companion.**  `not_ppSet_of_lt` excludes everything below the address zone;
this excludes everything above the whole footprint.  Both are needed, and for a reason that only
became visible on 2026-07-29:

`Unlookup/WriteSet`'s `WritesAbove` bound is a HALF-SPACE (`ppBase ≤ ·`), which frames every wire
BELOW a window's power-product block — the accumulator, the word register, and every EARLIER
window's address block.  It says nothing about LATER windows.  Since the shipped layout gives each
exponent window its own address block at `addrBase + 12k` (all simultaneously live), window `m`'s
unlookup must also be shown not to disturb window `n`'s addresses for `n > m`, and those sit ABOVE
window `m`'s power products.

`ppSet` is bounded on both sides, so — unlike `writeWires` — it can supply that direction with no
new machinery at all.  That is why this is four lines and not a second combinator library. -/
theorem not_ppSet_of_ge (addrBase ppBase k p : Nat)
    (hA : addrBase + k ≤ p) (hP : ppBase + 2 ^ k ≤ p) :
    ¬ ppSet addrBase ppBase k () p := by
  rintro (⟨j, _, rfl⟩ | ⟨m, _, rfl⟩) <;> omega

/-- ★★★ **The THIRD region — the GAP between the two blocks.**

`ppSet` is a union of two intervals, so "outside it" has THREE cases, not two.  The middle one is not
a curiosity: at the shipped layout the AND-tree ancilla block sits exactly there
(`ppAddrTop = addrBase + w = ancBase`, `ppLow = addrBase + 2w`), so the RUNNING window's own ancillas
are reachable by neither `not_ppSet_of_lt` nor `not_ppSet_of_ge`.

★ A union of `k` intervals has `k+1` complement components.  Two directions felt exhaustive because
"outside an interval" has two sides; counting the components is what found the third. -/
theorem not_ppSet_of_between (addrBase ppBase k p : Nat)
    (hA : addrBase + k ≤ p) (hP : p < ppBase) :
    ¬ ppSet addrBase ppBase k () p := by
  rintro (⟨j, _, rfl⟩ | ⟨m, _, rfl⟩) <;> omega

/-! ### ♻ ONE wrapper per body, not one per REGION

There used to be six theorems here — `ppBody`/`relBody` × below/above/gap — each a three-line
application of a region lemma to a footprint certificate.  The region is not part of the transfer:
the certificate says `wires ⊆ ppSet`, so ANY proof that `p ∉ ppSet` gives `p ∉ wires`, and which
inequality produced it is the caller's business.

So the two below take `¬ ppSet …` directly and the three region lemmas above are their arguments.
Six theorems became two, and adding a fourth region now costs a call site rather than a pair of
theorems. -/

/-- **★★ The COMPUTE touches nothing outside `ppSet`** — at any argument expressions, for any reason
the caller has that `p` is outside. -/
theorem ppBody_notMem_wires_of (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (p : Nat)
    (hA : AvoidsB (sigmaPP kE addrBaseE ppBaseE) ["i", "S"])
    (harr : ∀ p ∈ sigmaPP kE addrBaseE ppBaseE, p.2.arrSyms = [])
    (hk1 : 1 ≤ kE.eval env [])
    (hoff : ¬ ppSet (addrBaseE.eval env []) (ppBaseE.eval env []) (kE.eval env []) () p) :
    p ∉ (ppBody kE addrBaseE ppBaseE).wires env aenv := fun hmem =>
  hoff (ppBody_confinedIn_at env aenv kE addrBaseE ppBaseE hA harr hk1 p hmem)

/-- **★★ …and so does the RELEASE.**  No `1 ≤ k`: the release touches nothing at `k = 0`. -/
theorem relBody_notMem_wires_of (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (p : Nat)
    (hA : AvoidsB (sigmaPP kE addrBaseE ppBaseE) ["i", "S", "i"])
    (harr : ∀ p ∈ sigmaPP kE addrBaseE ppBaseE, p.2.arrSyms = [])
    (hoff : ¬ ppSet (addrBaseE.eval env []) (ppBaseE.eval env []) (kE.eval env []) () p) :
    p ∉ (relBody kE addrBaseE ppBaseE).wires env aenv := fun hmem =>
  hoff (relBody_confinedIn_at env aenv kE addrBaseE ppBaseE hA harr p hmem)

/-! ## §5. THE SHIPPED SUBSTITUTIONS SATISFY THE SIDE CONDITIONS

Decidable, and discharged here so the ∀-parameter results above are known to be inhabited at the
frozen program's own call site. -/

/-- **★ `AvoidsB` and array-freeness both hold for the LOW half's arguments.** -/
theorem shipped_low_ok :
    AvoidsB (sigmaPP (kLE (.var "w")) (.var "addrBase") (.var "ppLow")) ["i", "S"]
    ∧ ∀ p ∈ sigmaPP (kLE (.var "w")) (.var "addrBase") (.var "ppLow"), p.2.arrSyms = [] := by
  refine ⟨?_, ?_⟩ <;>
  · intro p hp
    simp only [sigmaPP, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide

/-- **★ …and for the HIGH half's**, whose address argument is the compound
`hiAddrE w addrBase = addrBase + w/2`. -/
theorem shipped_high_ok :
    AvoidsB (sigmaPP (kHE (.var "w")) (hiAddrE (.var "w") (.var "addrBase")) (.var "ppHigh"))
        ["i", "S", "i"]
    ∧ ∀ p ∈ sigmaPP (kHE (.var "w")) (hiAddrE (.var "w") (.var "addrBase")) (.var "ppHigh"),
        p.2.arrSyms = [] := by
  refine ⟨?_, ?_⟩ <;>
  · intro p hp
    simp only [sigmaPP, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide

/-- **★ THE NEGATIVE CONTROL.**  An argument that mentions the inner loop binder `"S"` FAILS
`AvoidsB`, so §3's side condition excludes a real substitution rather than every substitution. -/
theorem captured_argument_is_rejected :
    ¬ AvoidsB (sigmaPP (.var "k") (.var "addrBase") (.add (.var "ppLow") (.var "S"))) ["i", "S"] := by
  intro h
  exact h ("ppBase", .add (.var "ppLow") (.var "S")) (by decide) "S" (by decide) (by decide)

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.ppBody_is_substE
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.relBody_is_substE
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.loopBinders_ppBody
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.loopBinders_relBody
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.ppBody_confinedIn_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.relBody_confinedIn_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.not_ppSet_of_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.ppBody_notMem_wires_of
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.relBody_notMem_wires_of
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.not_ppSet_of_between
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.not_ppSet_of_ge
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.shipped_low_ok
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.shipped_high_ok
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupFootprint.captured_argument_is_rejected
