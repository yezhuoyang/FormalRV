/-
  FormalRV.Audit.CainXu2026.Resource.Program — §20-§21: **THE WHOLE-PROGRAM COLUMN `cainxu2026`.**

  * §20  what the top column was blocked on, MEASURED, plus §20a's machine-checked half.
  * §21  §20's hand computation becomes a THEOREM: four generic bridges, the ℕ model (one `def`
         per `define`, in the association THE PARSE HAS), the `*_lookup` pins against `cxDefs`,
         the `define` values at ARBITRARY arguments, the Clifford/measurement Σ chains over both
         lookup tables, the spec half, and the WELD at §20's point.
  * §21i-§21j″  ⚠⚠ THE CONTROLS, INCLUDING THE ONE THAT REFUTES THE POINT, and the admissibility
         question measured on the `nA` and `wMul` axes separately after §21i was RETRACTED TWICE.
  * §21k  the anti-vacuity certificate this column never had (2026-08-25).

  Split out of `CainXu2026/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ §21j's two retractions are preserved verbatim.  They are the record of a point that was
  asserted admissible, refuted, and re-established on two isolated axes — deleting the superseded
  text would leave the current claim unfalsifiable by a reader.
-/
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.MulSigma

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- ⚠ `Binding` is the one that carries `ctxOf`; without it `cxCtx` below elaborates to an
--   `autoImplicit` and the whole file type-checks about nothing.  That is why
--   `autoImplicit` is OFF above — the same guard `FormalRV.Examples.MeasAdder.Gadgets.lean` sets, for the same reason.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ## §20 ⚠⚠ **THE WHOLE-PROGRAM COLUMN `cainxu2026` — WHAT IT IS BLOCKED ON, MEASURED**

★★ THE SUBJECT IS NOT A `Circ.call`.  `cainxu2026` is a `program` block, so it is **ABSENT from
`cxGadgets`** (`scripts/probes/ProbeCxProgramReach.lean`: 61 gadgets, and the program is not one of them).
`prog_env` binds GADGETS only — the memory hook is
`measadder-is-a-program-block-so-its-row-is-unstatable`.  ★ Here that does NOT block the row,
because `ProgramProof.lean` ALSO ships `prog_def cxProgC`, so the subject is
`elabAt cxGadgets aenv F env cxProgC` rather than `elabAt … (Circ.call "cainxu2026" …)`.  A future
agent must NOT reach for the `.call` shape: there is nothing to find.

★★★ AND THE CIRCUIT PRICES.  At `bits=3, cm=2, N=Ninv=3, gSep=4, pieceLen=5, lgPiece=2,
wExp=wMul=W=numMults=numWinMul=1, tSize=2, nA=1` and `aenv = []`, the whole program refuses at
30 peels and reads `{ t := 826, toff := 118, cliff := 321, rot := 0, meas := 20 }` at 40.
That is `§20a` below, and it is the machine-checked half.

⚠ THOSE NUMBERS MOVED at `00143407`: they were `910 / 130 / 349` before the coset-prep narrowing.
The program runs `cosetPrepFromZero` TWICE, each `−6` Toffoli and `−14` Clifford, so
`130 − 12 = 118` and `349 − 28 = 321`; `t` is `7·toffoli` here because the `Σ tIdealRead` term is
`0` at this point.

⚠⚠⚠ **AND THE `resource` LINE READS THE SAME FIVE NUMBERS AT THAT POINT** — `t = 826`,
`toffoli = 118`, `clifford = 321`, `rot = 0`, `meas = 20`, computed key by key from
`toffCosetPrep` / `toffLaChain` / `cliffCosetPrep` / `cliffLaChain` / `measLaChain` /
`tIdealRead` / `rotIdealRead` / `cliffIdealRead`.  ⚠ **THAT HALF IS A HAND COMPUTATION, NOT A
THEOREM** — `SExpr.evalF` is ℂ-valued and therefore `noncomputable`, so the line cannot be `#eval`'d
and `decide` cannot see it; it was reproduced independently outside Lean and is recorded here as a
SIGNAL, not as evidence.  `a-tally-is-not-a-text` applies: do not cite it as a proof.

⇒ **THE VERDICT FOR THE NEXT AGENT: `cainxu2026` IS BLOCKED ON BOOKKEEPING, NOT ON A DIVERGENCE.**
The line and the circuit agree on all five constrained keys at the point tested, so the remaining
work is symbolic pricing lemmas for the fourteen gadgets between `cxProgC` and the priced leaves,
NONE of which exists today at `cxGadgets`:

    cxModExp · cxMultiplication · cxMultiplyAdd · cxLaAt · cxLaRunwayAt · cxUnlookup ·
    cxPhaseFixup · unaryQROMSegCoh · powerProduct · powerProductRelease · maskedPhaseFlips ·
    copyWindowTo · cxIQFT · cxIQFTRead

⚠ THREE OF THOSE ARE PRICED IN `Audit/GidneyEkera2021/ResourceProof.lean` (`copyWindowTo`,
`powerProduct`, `maskedPhaseFlips`) — **but against `geGadgets`, a DIFFERENT `GadgetEnv`**, so they
are TEMPLATES and not lemmas that can be applied here.  Restating them at `cxGadgets` is three of
the fourteen.

⚠ TWO OF THE FOURTEEN ARE NOT MERE COMPOSITION AND SHOULD BE COSTED FIRST:
* `maskedPhaseFlips` / `cxPhaseFixup` — the cell's cost reads `Tbar[tOff + mL]`, an **`ArrEnv`**
  entry, so the `clifford` column is DATA-DEPENDENT and the column can only be stated at an `aenv`
  that binds `Tbar` (the `.prog` line agrees — `czMasked` is a `Σ` over `bit(Tbar[…], mH)`).  The
  numbers above are at `aenv = []`, where BOTH rails read the array as `0`; that is a consistent
  point but a DEGENERATE one, and a future column must not be validated only there.
* `cxIQFTRead` — the inner ladder runs `(m·wExp // nA)·nA ≤ u < m·wExp + i`, so the `rot` trip count
  is `ladderLen(wExp, nA, m, i)`, a `//`-valued bound.  At the point tested it is `0` for every
  `(m, i)`, which is why `rot = 0` above; that too is degenerate and the symbolic column needs
  `evalF_fdiv_nat` at the ladder, not the numeral.
  ⚠⚠⚠ **RETRACTED 2026-08-25 — THE `//`-VALUED TRIP COUNT WAS THE WRONG SUSPECT.**  This bullet is
  right that the point is degenerate and right that `evalF_fdiv_nat` is needed; it is WRONG in
  naming `ladderLen` as the HAZARD.  When the readout columns were later measured off the degenerate
  point they did diverge — but `ladderLen` was correct at every point, both rails compute the trip
  count with the SAME `ladderLen`, and `cliffIdealRead = wExp + 2·Σ L`, a pure function of that same
  count, AGREED on every row where `t` and `rot` diverged.  The defect was in the PER-TRIP PRICE
  (`3` where `crzCost` charges `2`, and the `d = 1` site double-billed under `rot` and `t`), and it
  was fixed in `CainXu2026.prog`.  See §21j and `ladderLen_was_never_the_hazard`. -/

/-! ### §20a THE MACHINE-CHECKED HALF — the program's own circuit, priced -/

/-- The point every number in §20 is measured at.  ⚠ It binds `dim` and `recSlots` as well: the
    program's own `for … measure` tail reads `recSlots`-many record slots. -/
def cxProgEnv : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 1), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 100), ("addBase", 110)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 300), ("recBase", 310), ("ctrlWire", 320)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 64) ]

/-- ⚠⚠ THE PROGRAM IS NOT A GADGET.  This is the control that stops a future agent spending a
    session looking for `Circ.call "cainxu2026"`: `cxGadgets` does not contain it, and
    `prog_def cxProgC` is the only handle on the program's circuit. -/
theorem cainxu2026_is_not_a_gadget :
    GadgetEnv.find cxGadgets "cainxu2026" = none := rfl

set_option maxHeartbeats 4000000 in
/-- ★★★★★ **THE WHOLE PROGRAM PRICES.**  Every `.call` in `cxProgC` — through `cxModExp`, the QROM,
    the unlookup and the inverse QFT — inlines at 40 peels and the cost walk returns a vector.  This
    is the evidence that the `cainxu2026` row is REACHABLE; what it is missing is the fourteen
    SYMBOLIC pricing lemmas §20 names, not a rule and not a circuit. -/
theorem cainxu2026_program_prices_at_forty_peels :
    Circ.cost? cxProgEnv []
      (elabAt cxGadgets [] 40 cxProgEnv cxProgC)
      = some { t := 826, toff := 118, cliff := 321, rot := 0, meas := 20 } := rfl

set_option maxHeartbeats 4000000 in
/-- ⚠ …AND THE FUEL IS REAL: at 30 peels a `.call` still survives and the walk REFUSES.  A
    `∀`-shaped whole-program claim would have been satisfied by this `none`. -/
theorem cainxu2026_program_at_thirty_peels_refuses :
    Circ.cost? cxProgEnv []
      (elabAt cxGadgets [] 30 cxProgEnv cxProgC) = none := rfl


/-! ## §21 ★★★★★★ **THE WHOLE-PROGRAM COLUMN — §20's HAND COMPUTATION BECOMES A THEOREM**

★★ WHAT §20 LEFT OPEN, PRECISELY.  §20a already proves the CIRCUIT half by `rfl`
(`cainxu2026_program_prices_at_forty_peels`).  What it did **not** have was the SPEC half: the
sentence *"and the `resource` line reads the same five numbers at that point"* was flagged there,
correctly, as **a hand computation, not a theorem** — `a-tally-is-not-a-text`.  This section
supplies it, and then welds the two.

★★★ AND THE SPEC HALF IS **NOT** PINNED TO THE POINT.  §21d states
`cainxu2026_R_count_parsed` at ARBITRARY `bits, cm, N, Ninv, gSep, pieceLen, lgPiece, wExp, wMul,
W, numMults, numWinMul, tSize, nA` **and at an ARBITRARY pair of lookup tables** `T`, `Tbar` — the
`aenv = []` reading §20 warned was DEGENERATE is one instantiation of it, not the statement.  Only
the WELD is at a point, because only there does `Circ.cost?` return a vector.

⚠⚠ **SO THE HONEST HEADLINE IS: the whole-program column is CLOSED AT ONE POINT, not for all
parameters.**  That is strictly weaker than the 31 gadget columns above, every one of which is
`∀`-quantified in its gadget's own arguments.  The gap is exactly §20's list of fourteen missing
SYMBOLIC pricing lemmas: nothing here prices `cxModExp`, `cxLaAt`, `cxUnlookup`, … at a symbolic
`n`, and this section does not pretend to.  What has moved is that the SPEC side of the whole
program is now general and machine-checked, so the remaining work is entirely on the CIRCUIT side.

⚠ AND THE POINT IS NOT ADMISSIBLE.  §21f measures `cainxu2026`'s own `requires` at `cxProgEnv` and
finds THREE conjuncts FALSE (`numWinMul·wMul ≥ pieceCount·pieceLen`, the `numWinMul = ceilDiv(…)`
equation, and the `recSlots` equation).  `specCostOK` is not conditioned on `requires`, so the
column is a true and non-trivial claim there — but it is NOT the anti-vacuity certificate the other
31 columns ship, and it must not be read as one.  §21f states the refutation rather than hiding it.

## ★ WHAT IS REUSED, AND WHAT IS NEW

`QParamEval`'s `evalF_{add,mul,sub,fdiv,mod,sum,pow_two_var,bit}_nat` do all the walking; §12a/§15f/
§18d/§19d's `evalF_app{1,2,3,4,5}_unfold` do the peeling.  New here: `evalF_app{6,8,9}_unfold` (the
`define`s in this chain take up to NINE parameters), `evalF_min_nat` (`tIdealRead` is the file's
first `SExpr.min`), `evalF_pow_two_at` (`2^halfLo(w)` — an exponent that is a `define` CALL, not a
`.var`) and `evalF_idx_nat` (the ARRAY read `T[…]` / `Tbar[…]`).  ⚠ Those four are GENERIC facts
about `SExpr.evalF` and belong in `QParamEval.lean`, not in an audit file; they are here only
because this agent owns one file.  Promoting them is owed and is recorded in the report. -/

/-! ### §21a THE FOUR GENERIC BRIDGES -/

/-- `2^A` where the exponent is an ARBITRARY sub-expression.  §4's `evalF_pow_two_var` is the
    `.var` instance; `czUnlookup` writes `2^halfLo(w)`, a `define` CALL in the exponent. -/
theorem evalF_pow_two_at (F : Nat) (c : Ctx) (A : SExpr) (e : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((e : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.pow (.lit 2) A) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, hA, toI_natCast, zpow_natCast]
  push_cast; ring

/-- ★ **`min` AT TWO ℕ-VALUED ARGUMENTS.**  ⚠ `SExpr.min` compares REAL PARTS, so the bridge is
    not `rfl`: it is `Nat.cast_le` in both directions. -/
theorem evalF_min_nat (F : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF cxDefs F c a = ((av : ℕ) : ℂ))
    (hb : SExpr.evalF cxDefs F c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.min a b) = ((min av bv : ℕ) : ℂ) := by
  rw [evalF_min_any, ha, hb]
  simp only [Complex.natCast_re]
  rcases le_total av bv with h | h
  · rw [if_pos (by exact_mod_cast h), min_eq_left h]
  · rcases eq_or_lt_of_le h with h2 | h2
    · subst h2; simp
    · rw [if_neg (by
        have : ((bv : ℕ) : ℝ) < ((av : ℕ) : ℝ) := by exact_mod_cast h2
        exact this.not_ge), min_eq_right h]

/-- ★★ **`max(A − 1, 0)` IS ℕ-MONUS — AND THE `max` IS WHAT MAKES IT SO.**  Without the `max` the
    two sides genuinely disagree at `A = 0` (ℂ gives `−1`, ℕ gives `0`), so `evalF_sub_nat` is the
    WRONG bridge for `rotIdealRead` and would need a `1 ≤ L` side condition the block's `requires`
    does not supply.  With the `max` they agree at EVERY `A` and nothing is assumed.
    ⚠ A restatement at `cxDefs` of `Audit/GidneyEkera2021/ResourceProof.lean` §18a's
    `evalF_max_sub_one`, which is `private` there and stated at `geDefs`.  Both belong in
    `QParamSpec/QParamEval.lean`; promoting them is owed. -/
theorem evalF_max_sub_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.max (.sub A (.lit 1)) (.lit 0)) = ((av - 1 : ℕ) : ℂ) := by
  rw [evalF_max_any, evalF_sub_any, hA, evalF_lit_any, evalF_lit_any]
  have hre : ((((av : ℕ) : ℂ) - (((1 : ℕ) : ℂ)))).re = (av : ℝ) - 1 := by simp
  have hre0 : (((0 : ℕ) : ℂ)).re = (0 : ℝ) := by simp
  rw [hre, hre0]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) - 1 ≤ 0 := by
      have : (av : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    rw [if_pos hr, show av - 1 = 0 from by omega]
  · have h1 : 1 ≤ av := by omega
    have hr : ¬ ((av : ℝ) - 1 ≤ 0) := by
      intro hc
      have : (av : ℝ) ≤ 1 := by linarith
      exact h (by exact_mod_cast this)
    rw [if_neg hr, Nat.cast_sub h1]

/-- ★★ **THE ARRAY READ.**  `T[E]` / `Tbar[E]` at a ctx whose `arrs` binds the name to a ℕ-valued
    table.  ⚠ This is what makes §21's `clifford` column general in the lookup DATA rather than
    true only where the table is all-zero. -/
theorem evalF_idx_nat (F : Nat) (c : Ctx) (nm : String) (E : SExpr) (f : ℕ → ℕ) (iv : Nat)
    (harr : c.lookupArr nm = fun i => ((f i : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs F c E = ((iv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.idx nm E) = ((f iv : ℕ) : ℂ) := by
  rw [evalF_idx_any, hE, harr]
  simp [toN, toI_natCast]

/-- Look a name up PAST one `Σ` binder. -/
private theorem look_under (c : Ctx) (v s : String) (w z : ℂ)
    (h : (v == s) = false) (hz : c.lookupVar s = z) :
    (c.withVar v w).lookupVar s = z := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, h]
  exact hz

theorem evalF_app6_unfold (nm p q r s t u : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun z => z.1 == nm)
      = some (nm, { params := [p, q, r, s, t, u], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E)
                        :: (u, SExpr.evalF cxDefs F c G) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E, G] _ hlk]; rfl

theorem evalF_app8_unfold (nm p q r s t u v w : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun z => z.1 == nm)
      = some (nm, { params := [p, q, r, s, t, u, v, w], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H I : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H, I])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E)
                        :: (u, SExpr.evalF cxDefs F c G)
                        :: (v, SExpr.evalF cxDefs F c H)
                        :: (w, SExpr.evalF cxDefs F c I) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E, G, H, I] _ hlk]; rfl

theorem evalF_app9_unfold (nm p q r s t u v w x : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun z => z.1 == nm)
      = some (nm, { params := [p, q, r, s, t, u, v, w, x], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H, I, J])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E)
                        :: (u, SExpr.evalF cxDefs F c G)
                        :: (v, SExpr.evalF cxDefs F c H)
                        :: (w, SExpr.evalF cxDefs F c I)
                        :: (x, SExpr.evalF cxDefs F c J) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E, G, H, I, J] _ hlk]; rfl

/-! ### §21b THE ℕ MODEL — one `def` per `define`, in the ASSOCIATION THE PARSE HAS

⚠ These are not a second semantics: each is the ℕ value a §21c lemma PROVES the parsed `SExpr`
reads to.  They are written left-associated exactly as the parser builds the tree, so the
`evalF_add_nat` chain lands on them syntactically. -/

def halfLoN (w : Nat) : Nat := w / 2
def halfHiN (w : Nat) : Nat := w - w / 2
def toffPPN (k : Nat) : Nat := 2 ^ k - k - 1
def cliffPPN (k : Nat) : Nat := k + 1
/-- ⚠⚠ `5`, NOT `3` — the release cell is `H ⨾ measure ⨾ when(CZ ⨾ X)` and `CZ` is THREE Cliffords
    (`crzCost 0 = { cliff := 3 }`, `CZ = H·CX·H`), so the cell is `1 + 3 + 1 = 5`.  The `.prog`
    line read `3*toffPP(k)` until 2026-08-25 and was refuted by its own circuit; `CainXu2026.prog`
    §`cliffPPRelease` records the five measured points. -/
def cliffPPReleaseN (k : Nat) : Nat := 5 * toffPPN k + k + 1
def measPPReleaseN (k : Nat) : Nat := toffPPN k
def qromN (d : Nat) : Nat := 2 ^ d - 1
def toffPhaseupN (w : Nat) : Nat := toffPPN (halfLoN w) + toffPPN (halfHiN w)
def pieceCountN (b sep : Nat) : Nat := (b + sep - 1) / sep

def toffLookupAddN (w b sep plen lg : Nat) : Nat :=
  (qromN w + pieceCountN b sep * ipToffN plen lg) + toffPhaseupN w

def toffLaChainN (we wm b sep plen lg nm nwm : Nat) : Nat :=
  2 * nm * nwm * toffLookupAddN (we + wm) b sep plen lg

def cliffQROMN (tf : ℕ → ℕ) (d ww base tOff : Nat) : Nat :=
  7 * (2 ^ d - 1)
    + ∑ a ∈ Finset.range (2 ^ d), ∑ j ∈ Finset.range ww,
        (if (tf (tOff + base + a)).testBit j then 1 else 0)

def czMaskedN (tbf : ℕ → ℕ) (kL kH tOff : Nat) : Nat :=
  ∑ mL ∈ Finset.range (2 ^ kL), ∑ mH ∈ Finset.range (2 ^ kH),
    (if (tbf (tOff + mL)).testBit mH then 1 else 0)

def czUnlookupN (tbf : ℕ → ℕ) (ww w tOff : Nat) : Nat :=
  ∑ i ∈ Finset.range ww,
    czMaskedN tbf (halfLoN w) (halfHiN w) (tOff * (ww * 2 ^ halfLoN w) + i * 2 ^ halfLoN w)

/-- ⚠⚠ THE `3 *` ON `czUnlookupN` IS THE SECOND HALF OF THE 2026-08-25 CZ CORRECTION, and it is
    **LATENT AT `Tbar ≡ 0`** — which is exactly where §20/§21h took their measurements, so it was
    invisible to every number in this file until the table was made non-zero on purpose.
    `czUnlookup` counts CZ GATES; the Clifford column must charge `crzCost 0 = 3` for each. -/
def cliffUnlookupN (tbf : ℕ → ℕ) (ww w tOff : Nat) : Nat :=
  ((((2 * ww + cliffPPN (halfLoN w)) + cliffPPN (halfHiN w)) + cliffPPReleaseN (halfLoN w))
      + cliffPPReleaseN (halfHiN w)) + 3 * czUnlookupN tbf ww w tOff

def cliffLookupAddN (tf tbf : ℕ → ℕ) (w ww b sep plen tOff : Nat) : Nat :=
  (cliffQROMN tf w ww 0 tOff + pieceCountN b sep * (6 * plen - 7))
    + cliffUnlookupN tbf ww w tOff

def cliffLaChainN (tf tbf : ℕ → ℕ) (we wm ww b sep plen nm nwm ts : Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    ((2 * we + 2 * wm)
      + cliffLookupAddN tf tbf (we + wm) ww b sep plen (((2 * m + p) * nwm + k) * ts))

def measUnlookupN (ww w : Nat) : Nat :=
  (ww + measPPReleaseN (halfLoN w)) + measPPReleaseN (halfHiN w)

def measLookupAddN (w ww : Nat) : Nat := qromN w + measUnlookupN ww w

def measLaChainN (we wm ww nm nwm : Nat) : Nat := 2 * nm * nwm * measLookupAddN (we + wm) ww

def regWidthN (b sep plen : Nat) : Nat := pieceCountN b sep * (2 * plen + 1)

def ladderLenN (we na m i : Nat) : Nat := (m * we + i) - (m * we / na) * na

/-! ⚠⚠ THE TWO READOUT COLUMNS MOVED AT 2026-08-25, THE TRIP COUNT DID NOT.  `cxIQFTRead`'s inner
trip `k` sits at `u = lo + k`, so its `Rz` index is `d = L − k` with `L = ladderLen(we, na, m, i)`:
the indices enumerate `L, L−1, …, 1` and **NEVER `0`**.  `crzCost` splits them in exactly one place —
`crzCost 1 = { t := 2, cliff := 2 }`, `crzCost (j+2) = { rot := 2, cliff := 2 }` — so per inner loop
`t = 2·min(L,1)`, `rot = 2·max(L−1,0)`, `cliff = 2·L`.

* `tIdealReadN`'s multiplier was `3`, transcribed from `GRAMMAR.md` §9.4's THREE-rotation ruling
  for a `ctrl Rz`; the frozen COST MODEL charges `2` (the filed defect
  `crzCost-undercounts-by-one-rotation`), and a `resource` line is an obligation about `Circ.cost?`.
* `rotIdealReadN` was `3 * Σ L`, which billed the `d = 1` site as a rotation — but `rzCost 2` files
  it under `t`, where `tIdealRead` ALSO charged it.  ★ That half is wrong under BOTH cost models.
  ⚠ ℕ-monus `L - 1` is the `max(L − 1, 0)` the parsed body writes; the `max` is load-bearing, since
  `L = 0` genuinely happens (at `i = 0` with `m·we % na = 0`).
* `cliffIdealReadN` is UNCHANGED — the Clifford column was right all along. -/

def tIdealReadN (we na m : Nat) : Nat := 2 * ∑ i ∈ Finset.range we, min (ladderLenN we na m i) 1
def rotIdealReadN (we na m : Nat) : Nat := 2 * ∑ i ∈ Finset.range we, (ladderLenN we na m i - 1)
def cliffIdealReadN (we na m : Nat) : Nat := we + 2 * ∑ i ∈ Finset.range we, ladderLenN we na m i

/-- `k + 1 ≤ 2^k` — the ONE arithmetic fact `toffPP`'s two ℕ subtractions need, at every `k`.
    ⚠ Without it `2^k − k − 1` in ℕ and in ℂ are different functions. -/
theorem toffPP_guard (k : Nat) : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self

/-! ### §21c THE `*_lookup` PINS — `rfl` AGAINST `cxDefs`

⚠ One per `define` this section depends on.  `a-pin-on-a-call-cannot-witness-its-callee`: an
`.app`-HEAD pin would survive a `.prog` edit that changed the body. -/

theorem halfLo_lookup :
    cxDefs.find? (fun p => p.1 == "halfLo")
      = some ("halfLo", { params := ["w"], body := SExpr.fdiv (.var "w") (.lit 2) }) := rfl

theorem halfHi_lookup :
    cxDefs.find? (fun p => p.1 == "halfHi")
      = some ("halfHi", ⟨["w"], [], SExpr.sub (.var "w") (.fdiv (.var "w") (.lit 2))⟩) := rfl

theorem toffPP_lookup :
    cxDefs.find? (fun p => p.1 == "toffPP")
      = some ("toffPP", ⟨["k"], [], SExpr.sub (.sub (.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1)⟩) := rfl

theorem cliffPP_lookup :
    cxDefs.find? (fun p => p.1 == "cliffPP")
      = some ("cliffPP", { params := ["k"], body := SExpr.add (.var "k") (.lit 1) }) := rfl

theorem cliffPPRelease_lookup :
    cxDefs.find? (fun p => p.1 == "cliffPPRelease")
      = some ("cliffPPRelease", ⟨["k"], [], SExpr.add (.add (.mul (.lit 5) (.app "toffPP" [.var "k"])) (.var "k"))
                            (.lit 1)⟩) := rfl

theorem measPPRelease_lookup :
    cxDefs.find? (fun p => p.1 == "measPPRelease")
      = some ("measPPRelease", ⟨["k"], [], SExpr.app "toffPP" [.var "k"]⟩) := rfl

theorem toffQROM_lookup :
    cxDefs.find? (fun p => p.1 == "toffQROM")
      = some ("toffQROM", ⟨["d"], [], SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1)⟩) := rfl

theorem measQROM_lookup :
    cxDefs.find? (fun p => p.1 == "measQROM")
      = some ("measQROM", ⟨["d"], [], SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1)⟩) := rfl

theorem toffPhaseup_lookup :
    cxDefs.find? (fun p => p.1 == "toffPhaseup")
      = some ("toffPhaseup", ⟨["w"], [], SExpr.add (.app "toffPP" [.app "halfLo" [.var "w"]])
                            (.app "toffPP" [.app "halfHi" [.var "w"]])⟩) := rfl

theorem toffLookupAdd_lookup :
    cxDefs.find? (fun p => p.1 == "toffLookupAdd")
      = some ("toffLookupAdd", ⟨["w", "b", "sep", "plen", "lg"], [], SExpr.add
            (.add (.app "toffQROM" [.var "w"])
                  (.app "toffRunwayQ" [.var "b", .var "sep", .var "plen", .var "lg"]))
            (.app "toffPhaseup" [.var "w"])⟩) := rfl

theorem toffLaChain_lookup :
    cxDefs.find? (fun p => p.1 == "toffLaChain")
      = some ("toffLaChain", ⟨["we", "wm", "b", "sep", "plen", "lg", "nm", "nwm"], [], SExpr.mul (.mul (.mul (.lit 2) (.var "nm")) (.var "nwm"))
            (.app "toffLookupAdd"
              [.add (.var "we") (.var "wm"), .var "b", .var "sep", .var "plen", .var "lg"])⟩)
      := rfl

theorem cliffQROM_lookup :
    cxDefs.find? (fun p => p.1 == "cliffQROM")
      = some ("cliffQROM", ⟨["d", "ww", "base", "tOff"], [], SExpr.add
            (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
            (.sum "a" (.pow (.lit 2) (.var "d"))
              (.sum "j" (.var "ww")
                (.app "bit"
                  [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")),
                   .var "j"])))⟩) := rfl

theorem czMasked_lookup :
    cxDefs.find? (fun p => p.1 == "czMasked")
      = some ("czMasked", ⟨["kL", "kH", "tOff"], [], SExpr.sum "mL" (.pow (.lit 2) (.var "kL"))
            (.sum "mH" (.pow (.lit 2) (.var "kH"))
              (.app "bit" [.idx "Tbar" (.add (.var "tOff") (.var "mL")), .var "mH"]))⟩) := rfl

theorem czUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "czUnlookup")
      = some ("czUnlookup", ⟨["ww", "w", "tOff"], [], SExpr.sum "i" (.var "ww")
            (.app "czMasked"
              [.app "halfLo" [.var "w"], .app "halfHi" [.var "w"],
               .add (.mul (.var "tOff")
                       (.mul (.var "ww") (.pow (.lit 2) (.app "halfLo" [.var "w"]))))
                    (.mul (.var "i") (.pow (.lit 2) (.app "halfLo" [.var "w"])))])⟩) := rfl

theorem cliffUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "cliffUnlookup")
      = some ("cliffUnlookup", ⟨["ww", "w", "tOff"], [], SExpr.add
            (.add (.add (.add (.add (.mul (.lit 2) (.var "ww"))
                                    (.app "cliffPP" [.app "halfLo" [.var "w"]]))
                              (.app "cliffPP" [.app "halfHi" [.var "w"]]))
                        (.app "cliffPPRelease" [.app "halfLo" [.var "w"]]))
                  (.app "cliffPPRelease" [.app "halfHi" [.var "w"]]))
            (.mul (.lit 3) (.app "czUnlookup" [.var "ww", .var "w", .var "tOff"]))⟩) := rfl

theorem cliffLookupAdd_lookup :
    cxDefs.find? (fun p => p.1 == "cliffLookupAdd")
      = some ("cliffLookupAdd", ⟨["w", "ww", "b", "sep", "plen", "tOff"], [], SExpr.add
            (.add (.app "cliffQROM" [.var "w", .var "ww", .lit 0, .var "tOff"])
                  (.app "cliffRunwayQ" [.var "b", .var "sep", .var "plen"]))
            (.app "cliffUnlookup" [.var "ww", .var "w", .var "tOff"])⟩) := rfl

theorem cliffLaChain_lookup :
    cxDefs.find? (fun p => p.1 == "cliffLaChain")
      = some ("cliffLaChain",
          ⟨["we", "wm", "ww", "b", "sep", "plen", "nm", "nwm", "ts"], [], SExpr.sum "m" (.var "nm")
              (.sum "p" (.lit 2)
                (.sum "k" (.var "nwm")
                  (.add (.add (.mul (.lit 2) (.var "we")) (.mul (.lit 2) (.var "wm")))
                    (.app "cliffLookupAdd"
                      [.add (.var "we") (.var "wm"), .var "ww", .var "b", .var "sep",
                       .var "plen",
                       .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p"))
                                        (.var "nwm"))
                                  (.var "k"))
                            (.var "ts")]))))⟩) := rfl

theorem measUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "measUnlookup")
      = some ("measUnlookup", ⟨["W", "w"], [], SExpr.add
            (.add (.var "W") (.app "measPPRelease" [.app "halfLo" [.var "w"]]))
            (.app "measPPRelease" [.app "halfHi" [.var "w"]])⟩) := rfl

theorem measLookupAdd_lookup :
    cxDefs.find? (fun p => p.1 == "measLookupAdd")
      = some ("measLookupAdd", ⟨["w", "W"], [], SExpr.add (.app "measQROM" [.var "w"])
                            (.app "measUnlookup" [.var "W", .var "w"])⟩) := rfl

theorem measLaChain_lookup :
    cxDefs.find? (fun p => p.1 == "measLaChain")
      = some ("measLaChain", ⟨["wExp", "wMul", "W", "numMults", "numWinMul"], [], SExpr.mul (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
            (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])⟩) := rfl

theorem regWidth_lookup :
    cxDefs.find? (fun p => p.1 == "regWidth")
      = some ("regWidth", ⟨["bits", "gSep", "pieceLen"], [], SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                            (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1))⟩) := rfl

theorem ladderLen_lookup :
    cxDefs.find? (fun p => p.1 == "ladderLen")
      = some ("ladderLen", ⟨["wExp", "nA", "m", "i"], [], SExpr.sub (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
            (.mul (.fdiv (.mul (.var "m") (.var "wExp")) (.var "nA")) (.var "nA"))⟩) := rfl

theorem tIdealRead_lookup :
    cxDefs.find? (fun p => p.1 == "tIdealRead")
      = some ("tIdealRead", ⟨["we", "na", "m"], [], SExpr.mul (.lit 2)
            (.sum "i" (.var "we")
              (.min (.app "ladderLen" [.var "we", .var "na", .var "m", .var "i"])
                    (.lit 1)))⟩) := rfl

/-- ⚠ THE `max` IS PART OF THE PIN.  The parsed body is `2*(Σ i < we . max(ladderLen(…) − 1, 0))`;
    a pin written `.sub` without the `.max` would be a pin on a DIFFERENT `define`. -/
theorem rotIdealRead_lookup :
    cxDefs.find? (fun p => p.1 == "rotIdealRead")
      = some ("rotIdealRead", ⟨["we", "na", "m"], [], SExpr.mul (.lit 2)
            (.sum "i" (.var "we")
              (.max (.sub (.app "ladderLen" [.var "we", .var "na", .var "m", .var "i"])
                          (.lit 1))
                    (.lit 0)))⟩) := rfl

theorem cliffIdealRead_lookup :
    cxDefs.find? (fun p => p.1 == "cliffIdealRead")
      = some ("cliffIdealRead", ⟨["we", "na", "m"], [], SExpr.add (.var "we")
            (.mul (.lit 2)
              (.sum "i" (.var "we")
                (.app "ladderLen" [.var "we", .var "na", .var "m", .var "i"])))⟩) := rfl


/-! ### §21d THE `define` VALUES — one lemma per `define`, at ARBITRARY arguments

⚠ THE FUEL OFFSET IS THE `define`'s CALL DEPTH, and it is not decoration: `evalF`'s `.app` arm
spends exactly one unit, so a lemma stated one short is FALSE, not merely weaker. -/

theorem evalF_sum_finset (F : Nat) (c : Ctx) (v : String) (bd bo : SExpr) (n : Nat)
    (g : Nat → Nat) (hn : toN (SExpr.evalF cxDefs F c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF cxDefs F (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.sum v bd bo) = (((∑ j ∈ Finset.range n, g j : ℕ)) : ℂ) := by
  rw [evalF_sum_nat cxDefs F c v bd bo n g hn hpt, list_map_sum_eq_finset_sum]

theorem halfLo_value_at (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "halfLo" [A]) = ((halfLoN wv : ℕ) : ℂ) := by
  simp only [halfLoN]
  rw [evalF_app1_unfold "halfLo" "w" _ halfLo_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_fdiv_nat cxDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any cxDefs F c1 2)

theorem halfHi_value_at (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "halfHi" [A]) = ((halfHiN wv : ℕ) : ℂ) := by
  simp only [halfHiN]
  rw [evalF_app1_unfold "halfHi" "w" _ halfHi_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat cxDefs F c1 _ _ wv (wv / 2) (Nat.div_le_self _ _)
    (by rw [evalF_var_any]; exact l1)
    (evalF_fdiv_nat cxDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
      (evalF_lit_any cxDefs F c1 2))

/-- ⚠ BOTH ℕ subtractions in `2^k − k − 1` are guarded by `toffPP_guard`; in ℂ they are not
    subtractions of the same thing at all. -/
theorem toffPP_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "toffPP" [A]) = ((toffPPN kv : ℕ) : ℂ) := by
  simp only [toffPPN]
  rw [evalF_app1_unfold "toffPP" "k" _ toffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hg := toffPP_guard kv
  exact evalF_sub_nat cxDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega)
    (evalF_sub_nat cxDefs F c1 _ _ (2 ^ kv) kv (by omega)
      (evalF_pow_two_at F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1))
      (by rw [evalF_var_any]; exact l1))
    (evalF_lit_any cxDefs F c1 1)

theorem cliffPP_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "cliffPP" [A]) = ((cliffPPN kv : ℕ) : ℂ) := by
  simp only [cliffPPN]
  rw [evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs F c1 _ _ kv 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any cxDefs F c1 1)

theorem cliffPPRelease_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffPPRelease" [A])
      = ((cliffPPReleaseN kv : ℕ) : ℂ) := by
  simp only [cliffPPReleaseN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "cliffPPRelease" "k" _ cliffPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 1) c1 _ _ (5 * toffPPN kv + kv) 1
    (evalF_add_nat cxDefs (F + 1) c1 _ _ (5 * toffPPN kv) kv
      (evalF_mul_nat cxDefs (F + 1) c1 _ _ 5 (toffPPN kv)
        (evalF_lit_any cxDefs (F + 1) c1 5)
        (toffPP_value_at F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)))
      (by rw [evalF_var_any]; exact l1))
    (evalF_lit_any cxDefs (F + 1) c1 1)

theorem measPPRelease_value_at (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "measPPRelease" [A])
      = ((measPPReleaseN kv : ℕ) : ℂ) := by
  simp only [measPPReleaseN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "measPPRelease" "k" _ measPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact toffPP_value_at F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)

/-- ★ ONE PROOF, TWO `define`s: `toffQROM` and `measQROM` have the SAME body `2^d − 1` — a unary
    QROM emits one Toffoli and one measurement per address above the first. -/
theorem qromLike_value_at (nm : String) (F : Nat) (c : Ctx) (A : SExpr) (dv : Nat)
    (hlk : cxDefs.find? (fun q => q.1 == nm)
      = some (nm, ⟨["d"], [], SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1)⟩))
    (hA : SExpr.evalF cxDefs F c A = ((dv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A]) = ((qromN dv : ℕ) : ℂ) := by
  simp only [qromN]
  rw [evalF_app1_unfold nm "d" _ hlk F c A, hA]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat cxDefs F c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_at F c1 (.var "d") dv (by rw [evalF_var_any]; exact l1))
    (evalF_lit_any cxDefs F c1 1)

theorem toffPhaseup_value_at (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "toffPhaseup" [A])
      = ((toffPhaseupN wv : ℕ) : ℂ) := by
  simp only [toffPhaseupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "toffPhaseup" "w" _ toffPhaseup_lookup (F + 2) c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (toffPPN (halfLoN wv)) (toffPPN (halfHiN wv))
    (toffPP_value_at (F + 1) c1 (.app "halfLo" [.var "w"]) (halfLoN wv)
      (halfLo_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact l1)))
    (toffPP_value_at (F + 1) c1 (.app "halfHi" [.var "w"]) (halfHiN wv)
      (halfHi_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact l1)))

/-- §18d's `toffRunwayQ_at_ctx` is this at `cxCtxRW` and at `.var` arguments; the lookup-addition
    chain calls it at `pieceLen` under two `define` peels, so it needs the general form. -/
theorem toffRunwayQ_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (bv sv pv lgv : Nat)
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((pv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((lgv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) (hlo : 2 ^ lgv ≤ pv) (hhi : pv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "toffRunwayQ" [A, B, C, D])
      = ((pieceCountN bv sv * ipToffN pv lgv : ℕ) : ℂ) := by
  simp only [pieceCountN]
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app4_unfold "toffRunwayQ" "b" "sep" "plen" "lg" _ toffRunwayQ_lookup (F + 5) c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: ("lg", ((lgv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "lg" = ((lgv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 5) c1 _ _ ((bv + sv - 1) / sv) (ipToffN pv lgv)
    (pieceCount_value_at (F + 3) c1 (.var "b") (.var "sep") bv sv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs)
    (ipToff_value_at F c1 (.var "plen") (.var "lg") pv lgv
      (by rw [evalF_var_any]; exact l3) (by rw [evalF_var_any]; exact l4) hgt hlo hhi)

theorem cliffRunwayQ_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv sv pv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((pv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "cliffRunwayQ" [A, B, C])
      = ((pieceCountN bv sv * (6 * pv - 7) : ℕ) : ℂ) := by
  simp only [pieceCountN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "cliffRunwayQ" "b" "sep" "plen" _ cliffRunwayQ_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ ((bv + sv - 1) / sv) (6 * pv - 7)
    (pieceCount_value_at F c1 (.var "b") (.var "sep") bv sv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2) hbs)
    (ipCliffD_value_at (F + 1) c1 (.var "plen") pv (by rw [evalF_var_any]; exact l3) hgt)

theorem toffLookupAdd_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (wv bv sv pv lgv : Nat)
    (hA : SExpr.evalF cxDefs (F + 6) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 6) c B = ((bv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 6) c C = ((sv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 6) c D = ((pv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 6) c E = ((lgv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) (hlo : 2 ^ lgv ≤ pv) (hhi : pv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 7) c (SExpr.app "toffLookupAdd" [A, B, C, D, E])
      = ((toffLookupAddN wv bv sv pv lgv : ℕ) : ℂ) := by
  simp only [toffLookupAddN]
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app5_unfold "toffLookupAdd" "w" "b" "sep" "plen" "lg" _ toffLookupAdd_lookup
        (F + 6) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("b", ((bv : ℕ) : ℂ))
      :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ)) :: ("lg", ((lgv : ℕ) : ℂ))
      :: c.vars } with hc1
  have l0 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "lg" = ((lgv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 6) c1 _ _
    (qromN wv + pieceCountN bv sv * ipToffN pv lgv) (toffPhaseupN wv)
    (evalF_add_nat cxDefs (F + 6) c1 _ _ (qromN wv) (pieceCountN bv sv * ipToffN pv lgv)
      (qromLike_value_at "toffQROM" (F + 5) c1 (.var "w") wv toffQROM_lookup
        (by rw [evalF_var_any]; exact l0))
      (toffRunwayQ_value_at F c1 (.var "b") (.var "sep") (.var "plen") (.var "lg") bv sv pv lgv
        (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2)
        (by rw [evalF_var_any]; exact l3) (by rw [evalF_var_any]; exact l4) hbs hgt hlo hhi))
    (toffPhaseup_value_at (F + 3) c1 (.var "w") wv (by rw [evalF_var_any]; exact l0))

theorem toffLaChain_value_at (F : Nat) (c : Ctx) (A B C D E G H I : SExpr)
    (wev wmv bv sv pv lgv nmv nwmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 7) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 7) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 7) c C = ((bv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 7) c D = ((sv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 7) c E = ((pv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 7) c G = ((lgv : ℕ) : ℂ))
    (hH : SExpr.evalF cxDefs (F + 7) c H = ((nmv : ℕ) : ℂ))
    (hI : SExpr.evalF cxDefs (F + 7) c I = ((nwmv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) (hlo : 2 ^ lgv ≤ pv) (hhi : pv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 8) c (SExpr.app "toffLaChain" [A, B, C, D, E, G, H, I])
      = ((toffLaChainN wev wmv bv sv pv lgv nmv nwmv : ℕ) : ℂ) := by
  simp only [toffLaChainN]
  rw [show F + 8 = (F + 7) + 1 from rfl,
      evalF_app8_unfold "toffLaChain" "we" "wm" "b" "sep" "plen" "lg" "nm" "nwm" _
        toffLaChain_lookup (F + 7) c A B C D E G H I, hA, hB, hC, hD, hE, hG, hH, hI]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("wm", ((wmv : ℕ) : ℂ))
      :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ))
      :: ("lg", ((lgv : ℕ) : ℂ)) :: ("nm", ((nmv : ℕ) : ℂ)) :: ("nwm", ((nwmv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wm" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have llg : c1.lookupVar "lg" = ((lgv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "nm" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "nwm" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 7) c1 _ _ (2 * nmv * nwmv)
    (toffLookupAddN (wev + wmv) bv sv pv lgv)
    (evalF_mul_nat cxDefs (F + 7) c1 _ _ (2 * nmv) nwmv
      (evalF_mul_nat cxDefs (F + 7) c1 _ _ 2 nmv (evalF_lit_any cxDefs (F + 7) c1 2)
        (by rw [evalF_var_any]; exact lnm))
      (by rw [evalF_var_any]; exact lnwm))
    (toffLookupAdd_value_at F c1 (.add (.var "we") (.var "wm")) (.var "b") (.var "sep")
      (.var "plen") (.var "lg") (wev + wmv) bv sv pv lgv
      (evalF_add_nat cxDefs (F + 6) c1 _ _ wev wmv (by rw [evalF_var_any]; exact lwe)
        (by rw [evalF_var_any]; exact lwm))
      (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep)
      (by rw [evalF_var_any]; exact lplen) (by rw [evalF_var_any]; exact llg)
      hbs hgt hlo hhi)

/-! ### §21e THE CLIFFORD AND MEASUREMENT CHAINS — the `Σ`s, and the two LOOKUP TABLES

⚠⚠ `cliffQROM` reads `T[…]` and `czMasked` reads `Tbar[…]`: the Clifford column is a function of
the lookup DATA, not of the parameters alone.  §20 flagged that the numbers it reported were taken
at `aenv = []`, where both tables read `0`, and warned that a future column "must not be validated
only there".  These lemmas are stated at an ARBITRARY `tf`/`tbf : ℕ → ℕ`, so that warning is
discharged for the SPEC side. -/

private theorem toN_of_natCast (n : Nat) : toN (((n : ℕ) : ℂ)) = n := by
  simp [toN, toI_natCast]

private theorem look_self (c : Ctx) (v : String) (w : ℂ) : (c.withVar v w).lookupVar v = w := by
  simp [Ctx.withVar, Ctx.lookupVar]

private theorem look_under2 (c : Ctx) (v1 v2 s : String) (w1 w2 z : ℂ)
    (h1 : (v1 == s) = false) (h2 : (v2 == s) = false) (hz : c.lookupVar s = z) :
    ((c.withVar v1 w1).withVar v2 w2).lookupVar s = z :=
  look_under _ v2 s w2 z h2 (look_under c v1 s w1 z h1 hz)

private theorem look_under3 (c : Ctx) (v1 v2 v3 s : String) (w1 w2 w3 z : ℂ)
    (h1 : (v1 == s) = false) (h2 : (v2 == s) = false) (h3 : (v3 == s) = false)
    (hz : c.lookupVar s = z) :
    (((c.withVar v1 w1).withVar v2 w2).withVar v3 w3).lookupVar s = z :=
  look_under _ v3 s w3 z h3 (look_under2 c v1 v2 s w1 w2 z h1 h2 hz)

/-- ★ A `Ctx` REBIND TOUCHES `vars` ONLY, so an array binding survives every `define` peel and
    every `Σ` binder.  ⚠ This is `rfl`, and saying so is the point: it is why the table can be
    carried as ONE hypothesis on the outermost context. -/
private theorem arr_set (c : Ctx) (vs : List (String × ℂ)) (nm : String) (f : ℕ → ℕ)
    (h : c.lookupArr nm = fun i => ((f i : ℕ) : ℂ)) :
    ({ c with vars := vs } : Ctx).lookupArr nm = fun i => ((f i : ℕ) : ℂ) := h

theorem cliffQROM_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (tf : ℕ → ℕ)
    (dv wwv basev tOffv : Nat)
    (harr : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((dv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((wwv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((basev : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 1) c D = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffQROM" [A, B, C, D])
      = ((cliffQROMN tf dv wwv basev tOffv : ℕ) : ℂ) := by
  simp only [cliffQROMN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app4_unfold "cliffQROM" "d" "ww" "base" "tOff" _ cliffQROM_lookup (F + 1) c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: ("base", ((basev : ℕ) : ℂ)) :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have ld : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lbase : c1.lookupVar "base" = ((basev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harr
  have hd2 : SExpr.evalF cxDefs (F + 1) c1 (.pow (.lit 2) (.var "d")) = ((2 ^ dv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) c1 (.var "d") dv (by rw [evalF_var_any]; exact ld)
  refine evalF_add_nat cxDefs (F + 1) c1 _ _ (7 * (2 ^ dv - 1))
    (∑ a ∈ Finset.range (2 ^ dv), ∑ j ∈ Finset.range wwv,
      (if (tf (tOffv + basev + a)).testBit j then 1 else 0)) ?_ ?_
  · exact evalF_mul_nat cxDefs (F + 1) c1 _ _ 7 (2 ^ dv - 1)
      (evalF_lit_any cxDefs (F + 1) c1 7)
      (evalF_sub_nat cxDefs (F + 1) c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow hd2
        (evalF_lit_any cxDefs (F + 1) c1 1))
  · refine evalF_sum_finset (F + 1) c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
      (fun a => ∑ j ∈ Finset.range wwv,
        (if (tf (tOffv + basev + a)).testBit j then 1 else 0))
      (by rw [hd2]; exact toN_of_natCast _) ?_
    intro a _
    have lwwa : (c1.withVar "a" ((a : ℕ) : ℂ)).lookupVar "ww" = ((wwv : ℕ) : ℂ) :=
      look_under c1 "a" "ww" _ _ (by decide) lww
    refine evalF_sum_finset (F + 1) (c1.withVar "a" ((a : ℕ) : ℂ)) "j" (.var "ww") _ wwv
      (fun j => if (tf (tOffv + basev + a)).testBit j then 1 else 0)
      (by rw [evalF_var_any, lwwa]; exact toN_of_natCast _) ?_
    intro j _
    have ltoff2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "tOff"
        = ((tOffv : ℕ) : ℂ) :=
      look_under2 c1 "a" "j" "tOff" _ _ _ (by decide) (by decide) ltoff
    have lbase2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "base"
        = ((basev : ℕ) : ℂ) :=
      look_under2 c1 "a" "j" "base" _ _ _ (by decide) (by decide) lbase
    have la2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "a"
        = ((a : ℕ) : ℂ) :=
      look_under _ "j" "a" _ _ (by decide) (look_self c1 "a" ((a : ℕ) : ℂ))
    have lj2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupVar "j"
        = ((j : ℕ) : ℂ) := look_self _ "j" ((j : ℕ) : ℂ)
    have harr2 : ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ)).lookupArr "T"
        = fun i => ((tf i : ℕ) : ℂ) := arr_set _ _ "T" tf (arr_set _ _ "T" tf harr1)
    refine bit_app_value F ((c1.withVar "a" ((a : ℕ) : ℂ)).withVar "j" ((j : ℕ) : ℂ))
      (.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a"))) (.var "j")
      (tf (tOffv + basev + a)) j ?_ (by rw [evalF_var_any]; exact lj2)
    refine evalF_idx_nat F _ "T" _ tf (tOffv + basev + a) harr2 ?_
    exact evalF_add_nat cxDefs F _ _ _ (tOffv + basev) a
      (evalF_add_nat cxDefs F _ _ _ tOffv basev
        (by rw [evalF_var_any]; exact ltoff2) (by rw [evalF_var_any]; exact lbase2))
      (by rw [evalF_var_any]; exact la2)

theorem czMasked_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (tbf : ℕ → ℕ)
    (kLv kHv tOffv : Nat)
    (harr : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((kLv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((kHv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "czMasked" [A, B, C])
      = ((czMaskedN tbf kLv kHv tOffv : ℕ) : ℂ) := by
  simp only [czMaskedN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "czMasked" "kL" "kH" "tOff" _ czMasked_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("kL", ((kLv : ℕ) : ℂ)) :: ("kH", ((kHv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lkL : c1.lookupVar "kL" = ((kLv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lkH : c1.lookupVar "kH" = ((kHv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harr
  have hpL : SExpr.evalF cxDefs (F + 1) c1 (.pow (.lit 2) (.var "kL")) = ((2 ^ kLv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) c1 (.var "kL") kLv (by rw [evalF_var_any]; exact lkL)
  refine evalF_sum_finset (F + 1) c1 "mL" (.pow (.lit 2) (.var "kL")) _ (2 ^ kLv)
    (fun mL => ∑ mH ∈ Finset.range (2 ^ kHv),
      (if (tbf (tOffv + mL)).testBit mH then 1 else 0))
    (by rw [hpL]; exact toN_of_natCast _) ?_
  intro mL _
  have lkH1 : (c1.withVar "mL" ((mL : ℕ) : ℂ)).lookupVar "kH" = ((kHv : ℕ) : ℂ) :=
    look_under c1 "mL" "kH" _ _ (by decide) lkH
  have hpH : SExpr.evalF cxDefs (F + 1) (c1.withVar "mL" ((mL : ℕ) : ℂ))
      (.pow (.lit 2) (.var "kH")) = ((2 ^ kHv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) _ (.var "kH") kHv (by rw [evalF_var_any]; exact lkH1)
  refine evalF_sum_finset (F + 1) (c1.withVar "mL" ((mL : ℕ) : ℂ)) "mH"
    (.pow (.lit 2) (.var "kH")) _ (2 ^ kHv)
    (fun mH => if (tbf (tOffv + mL)).testBit mH then 1 else 0)
    (by rw [hpH]; exact toN_of_natCast _) ?_
  intro mH _
  have ltoff2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupVar "tOff"
      = ((tOffv : ℕ) : ℂ) :=
    look_under2 c1 "mL" "mH" "tOff" _ _ _ (by decide) (by decide) ltoff
  have lmL2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupVar "mL"
      = ((mL : ℕ) : ℂ) :=
    look_under _ "mH" "mL" _ _ (by decide) (look_self c1 "mL" ((mL : ℕ) : ℂ))
  have lmH2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupVar "mH"
      = ((mH : ℕ) : ℂ) := look_self _ "mH" ((mH : ℕ) : ℂ)
  have harr2 : ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ)).lookupArr "Tbar"
      = fun i => ((tbf i : ℕ) : ℂ) := arr_set _ _ "Tbar" tbf (arr_set _ _ "Tbar" tbf harr1)
  refine bit_app_value F ((c1.withVar "mL" ((mL : ℕ) : ℂ)).withVar "mH" ((mH : ℕ) : ℂ))
    (.idx "Tbar" (.add (.var "tOff") (.var "mL"))) (.var "mH") (tbf (tOffv + mL)) mH ?_
    (by rw [evalF_var_any]; exact lmH2)
  refine evalF_idx_nat F _ "Tbar" _ tbf (tOffv + mL) harr2 ?_
  exact evalF_add_nat cxDefs F _ _ _ tOffv mL
    (by rw [evalF_var_any]; exact ltoff2) (by rw [evalF_var_any]; exact lmL2)

theorem czUnlookup_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (tbf : ℕ → ℕ)
    (wwv wv tOffv : Nat)
    (harr : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((wv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "czUnlookup" [A, B, C])
      = ((czUnlookupN tbf wwv wv tOffv : ℕ) : ℂ) := by
  simp only [czUnlookupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "czUnlookup" "ww" "w" "tOff" _ czUnlookup_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harr
  refine evalF_sum_finset (F + 2) c1 "i" (.var "ww") _ wwv
    (fun i => czMaskedN tbf (halfLoN wv) (halfHiN wv)
      (tOffv * (wwv * 2 ^ halfLoN wv) + i * 2 ^ halfLoN wv))
    (by rw [evalF_var_any, lww]; exact toN_of_natCast _) ?_
  intro i _
  have lw' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "w" = ((wv : ℕ) : ℂ) :=
    look_under c1 "i" "w" _ _ (by decide) lw
  have lww' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "ww" = ((wwv : ℕ) : ℂ) :=
    look_under c1 "i" "ww" _ _ (by decide) lww
  have ltoff' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tOffv : ℕ) : ℂ) :=
    look_under c1 "i" "tOff" _ _ (by decide) ltoff
  have li' : (c1.withVar "i" ((i : ℕ) : ℂ)).lookupVar "i" = ((i : ℕ) : ℂ) :=
    look_self c1 "i" ((i : ℕ) : ℂ)
  have hhalf : SExpr.evalF cxDefs (F + 1) (c1.withVar "i" ((i : ℕ) : ℂ))
      (SExpr.app "halfLo" [.var "w"]) = ((halfLoN wv : ℕ) : ℂ) :=
    halfLo_value_at F _ (.var "w") wv (by rw [evalF_var_any]; exact lw')
  have hpow : SExpr.evalF cxDefs (F + 1) (c1.withVar "i" ((i : ℕ) : ℂ))
      (.pow (.lit 2) (.app "halfLo" [.var "w"])) = ((2 ^ halfLoN wv : ℕ) : ℂ) :=
    evalF_pow_two_at (F + 1) _ (.app "halfLo" [.var "w"]) (halfLoN wv) hhalf
  refine czMasked_value_at F _ (.app "halfLo" [.var "w"]) (.app "halfHi" [.var "w"]) _
    tbf (halfLoN wv) (halfHiN wv)
    (tOffv * (wwv * 2 ^ halfLoN wv) + i * 2 ^ halfLoN wv)
    (arr_set _ _ "Tbar" tbf harr1) hhalf
    (halfHi_value_at F _ (.var "w") wv (by rw [evalF_var_any]; exact lw')) ?_
  refine evalF_add_nat cxDefs (F + 1) _ _ _ (tOffv * (wwv * 2 ^ halfLoN wv))
    (i * 2 ^ halfLoN wv) ?_ ?_
  · refine evalF_mul_nat cxDefs (F + 1) _ _ _ tOffv (wwv * 2 ^ halfLoN wv)
      (by rw [evalF_var_any]; exact ltoff') ?_
    exact evalF_mul_nat cxDefs (F + 1) _ _ _ wwv (2 ^ halfLoN wv)
      (by rw [evalF_var_any]; exact lww') hpow
  · exact evalF_mul_nat cxDefs (F + 1) _ _ _ i (2 ^ halfLoN wv)
      (by rw [evalF_var_any]; exact li') hpow

theorem cliffUnlookup_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (tbf : ℕ → ℕ)
    (wwv wv tOffv : Nat)
    (harr : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((wv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 3) c C = ((tOffv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffUnlookup" [A, B, C])
      = ((cliffUnlookupN tbf wwv wv tOffv : ℕ) : ℂ) := by
  simp only [cliffUnlookupN]
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app3_unfold "cliffUnlookup" "ww" "w" "tOff" _ cliffUnlookup_lookup (F + 3) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("ww", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harr1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harr
  have hlo2 : SExpr.evalF cxDefs (F + 2) c1 (SExpr.app "halfLo" [.var "w"])
      = ((halfLoN wv : ℕ) : ℂ) :=
    halfLo_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)
  have hhi2 : SExpr.evalF cxDefs (F + 2) c1 (SExpr.app "halfHi" [.var "w"])
      = ((halfHiN wv : ℕ) : ℂ) :=
    halfHi_value_at (F + 1) c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)
  refine evalF_add_nat cxDefs (F + 3) c1 _ _
    ((((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
        + cliffPPReleaseN (halfLoN wv)) + cliffPPReleaseN (halfHiN wv))
    (3 * czUnlookupN tbf wwv wv tOffv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 3) c1 _ _
      (((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
        + cliffPPReleaseN (halfLoN wv)) (cliffPPReleaseN (halfHiN wv)) ?_
      (cliffPPRelease_value_at (F + 1) c1 (.app "halfHi" [.var "w"]) (halfHiN wv) hhi2)
    refine evalF_add_nat cxDefs (F + 3) c1 _ _
      ((2 * wwv + cliffPPN (halfLoN wv)) + cliffPPN (halfHiN wv))
      (cliffPPReleaseN (halfLoN wv)) ?_
      (cliffPPRelease_value_at (F + 1) c1 (.app "halfLo" [.var "w"]) (halfLoN wv) hlo2)
    refine evalF_add_nat cxDefs (F + 3) c1 _ _ (2 * wwv + cliffPPN (halfLoN wv))
      (cliffPPN (halfHiN wv)) ?_
      (cliffPP_value_at (F + 2) c1 (.app "halfHi" [.var "w"]) (halfHiN wv) hhi2)
    exact evalF_add_nat cxDefs (F + 3) c1 _ _ (2 * wwv) (cliffPPN (halfLoN wv))
      (evalF_mul_nat cxDefs (F + 3) c1 _ _ 2 wwv (evalF_lit_any cxDefs (F + 3) c1 2)
        (by rw [evalF_var_any]; exact lww))
      (cliffPP_value_at (F + 2) c1 (.app "halfLo" [.var "w"]) (halfLoN wv) hlo2)
  · exact evalF_mul_nat cxDefs (F + 3) c1 _ _ 3 (czUnlookupN tbf wwv wv tOffv)
      (evalF_lit_any cxDefs (F + 3) c1 3)
      (czUnlookup_value_at F c1 (.var "ww") (.var "w") (.var "tOff") tbf wwv wv tOffv harr1
        (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw)
        (by rw [evalF_var_any]; exact ltoff))

theorem cliffLookupAdd_value_at (F : Nat) (c : Ctx) (A B C D E G : SExpr) (tf tbf : ℕ → ℕ)
    (wv wwv bv sv pv tOffv : Nat)
    (harrT : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (harrTb : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((wwv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((bv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 4) c D = ((sv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 4) c E = ((pv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 4) c G = ((tOffv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffLookupAdd" [A, B, C, D, E, G])
      = ((cliffLookupAddN tf tbf wv wwv bv sv pv tOffv : ℕ) : ℂ) := by
  simp only [cliffLookupAddN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app6_unfold "cliffLookupAdd" "w" "ww" "b" "sep" "plen" "tOff" _
        cliffLookupAdd_lookup (F + 4) c A B C D E G, hA, hB, hC, hD, hE, hG]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("ww", ((wwv : ℕ) : ℂ))
      :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ)) :: ("plen", ((pv : ℕ) : ℂ))
      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ltoff : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harrT1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harrT
  have harrTb1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harrTb
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    (cliffQROMN tf wv wwv 0 tOffv + pieceCountN bv sv * (6 * pv - 7))
    (cliffUnlookupN tbf wwv wv tOffv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ (cliffQROMN tf wv wwv 0 tOffv)
      (pieceCountN bv sv * (6 * pv - 7)) ?_
      (cliffRunwayQ_value_at (F + 1) c1 (.var "b") (.var "sep") (.var "plen") bv sv pv
        (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep)
        (by rw [evalF_var_any]; exact lplen) hbs hgt)
    exact cliffQROM_value_at (F + 2) c1 (.var "w") (.var "ww") (.lit 0) (.var "tOff") tf
      wv wwv 0 tOffv harrT1 (by rw [evalF_var_any]; exact lw)
      (by rw [evalF_var_any]; exact lww) (evalF_lit_any cxDefs (F + 3) c1 0)
      (by rw [evalF_var_any]; exact ltoff)
  · exact cliffUnlookup_value_at F c1 (.var "ww") (.var "w") (.var "tOff") tbf wwv wv tOffv
      harrTb1 (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw)
      (by rw [evalF_var_any]; exact ltoff)

/-- ★★★★★★ **THE TRIPLE `Σ`.**  `cliffLaChain` runs `m < numMults`, `p < 2` (the pair of
    half-window passes) and `k < numWinMul`, and its cell's `tOff` MOVES with all three —
    `((2m+p)·nwm + k)·ts` — so the summand is a different lookup table SLICE at every trip.  A
    constant-cell rule would have been about a different circuit. -/
theorem cliffLaChain_value_at (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) (tf tbf : ℕ → ℕ)
    (wev wmv wwv bv sv pv nmv nwmv tsv : Nat)
    (harrT : c.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (harrTb : c.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((wwv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((bv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 5) c E = ((sv : ℕ) : ℂ))
    (hG : SExpr.evalF cxDefs (F + 5) c G = ((pv : ℕ) : ℂ))
    (hH : SExpr.evalF cxDefs (F + 5) c H = ((nmv : ℕ) : ℂ))
    (hI : SExpr.evalF cxDefs (F + 5) c I = ((nwmv : ℕ) : ℂ))
    (hJ : SExpr.evalF cxDefs (F + 5) c J = ((tsv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) (hgt : 2 < pv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "cliffLaChain" [A, B, C, D, E, G, H, I, J])
      = ((cliffLaChainN tf tbf wev wmv wwv bv sv pv nmv nwmv tsv : ℕ) : ℂ) := by
  simp only [cliffLaChainN]
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app9_unfold "cliffLaChain" "we" "wm" "ww" "b" "sep" "plen" "nm" "nwm" "ts" _
        cliffLaChain_lookup (F + 5) c A B C D E G H I J, hA, hB, hC, hD, hE, hG, hH, hI, hJ]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("wm", ((wmv : ℕ) : ℂ))
      :: ("ww", ((wwv : ℕ) : ℂ)) :: ("b", ((bv : ℕ) : ℂ)) :: ("sep", ((sv : ℕ) : ℂ))
      :: ("plen", ((pv : ℕ) : ℂ)) :: ("nm", ((nmv : ℕ) : ℂ)) :: ("nwm", ((nwmv : ℕ) : ℂ))
      :: ("ts", ((tsv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wm" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "ww" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lb : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "sep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "plen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "nm" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "nwm" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lts : c1.lookupVar "ts" = ((tsv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have harrT1 : c1.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "T" tf harrT
  have harrTb1 : c1.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := by
    rw [hc1]; exact arr_set c _ "Tbar" tbf harrTb
  refine evalF_sum_finset (F + 5) c1 "m" (.var "nm") _ nmv
    (fun m => ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwmv,
      ((2 * wev + 2 * wmv)
        + cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)))
    (by rw [evalF_var_any, lnm]; exact toN_of_natCast _) ?_
  intro m _
  refine evalF_sum_finset (F + 5) _ "p" (.lit 2) _ 2
    (fun p => ∑ k ∈ Finset.range nwmv,
      ((2 * wev + 2 * wmv)
        + cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)))
    (by rw [evalF_lit_any]; exact toN_of_natCast _) ?_
  intro p _
  have lnwm2 : ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)).lookupVar "nwm"
      = ((nwmv : ℕ) : ℂ) :=
    look_under2 c1 "m" "p" "nwm" _ _ _ (by decide) (by decide) lnwm
  refine evalF_sum_finset (F + 5) _ "k" (.var "nwm") _ nwmv
    (fun k => (2 * wev + 2 * wmv)
      + cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv))
    (by rw [evalF_var_any, lnwm2]; exact toN_of_natCast _) ?_
  intro k _
  have lwe3 := look_under3 c1 "m" "p" "k" "we" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lwe
  have lwm3 := look_under3 c1 "m" "p" "k" "wm" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lwm
  have lww3 := look_under3 c1 "m" "p" "k" "ww" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lww
  have lb3 := look_under3 c1 "m" "p" "k" "b" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lb
  have lsep3 := look_under3 c1 "m" "p" "k" "sep" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lsep
  have lplen3 := look_under3 c1 "m" "p" "k" "plen" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lplen
  have lnwm3 := look_under3 c1 "m" "p" "k" "nwm" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lnwm
  have lts3 := look_under3 c1 "m" "p" "k" "ts" ((m : ℕ) : ℂ) ((p : ℕ) : ℂ) ((k : ℕ) : ℂ) _
    (by decide) (by decide) (by decide) lts
  have lm3 := look_under2 (c1.withVar "m" ((m : ℕ) : ℂ)) "p" "k" "m" ((p : ℕ) : ℂ)
    ((k : ℕ) : ℂ) _ (by decide) (by decide) (look_self c1 "m" ((m : ℕ) : ℂ))
  have lp3 := look_under ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)) "k" "p"
    ((k : ℕ) : ℂ) _ (by decide)
    (look_self (c1.withVar "m" ((m : ℕ) : ℂ)) "p" ((p : ℕ) : ℂ))
  have lk3 := look_self ((c1.withVar "m" ((m : ℕ) : ℂ)).withVar "p" ((p : ℕ) : ℂ)) "k"
    ((k : ℕ) : ℂ)
  refine evalF_add_nat cxDefs (F + 5) _ _ _ (2 * wev + 2 * wmv)
    (cliffLookupAddN tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)) ?_ ?_
  · exact evalF_add_nat cxDefs (F + 5) _ _ _ (2 * wev) (2 * wmv)
      (evalF_mul_nat cxDefs (F + 5) _ _ _ 2 wev (evalF_lit_any cxDefs (F + 5) _ 2)
        (by rw [evalF_var_any]; exact lwe3))
      (evalF_mul_nat cxDefs (F + 5) _ _ _ 2 wmv (evalF_lit_any cxDefs (F + 5) _ 2)
        (by rw [evalF_var_any]; exact lwm3))
  · refine cliffLookupAdd_value_at F _ (.add (.var "we") (.var "wm")) (.var "ww") (.var "b")
      (.var "sep") (.var "plen")
      (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p")) (.var "nwm")) (.var "k"))
        (.var "ts"))
      tf tbf (wev + wmv) wwv bv sv pv (((2 * m + p) * nwmv + k) * tsv)
      (arr_set _ _ "T" tf (arr_set _ _ "T" tf (arr_set _ _ "T" tf harrT1)))
      (arr_set _ _ "Tbar" tbf (arr_set _ _ "Tbar" tbf (arr_set _ _ "Tbar" tbf harrTb1)))
      (evalF_add_nat cxDefs (F + 4) _ _ _ wev wmv
        (by rw [evalF_var_any]; exact lwe3) (by rw [evalF_var_any]; exact lwm3))
      (by rw [evalF_var_any]; exact lww3)
      (by rw [evalF_var_any]; exact lb3)
      (by rw [evalF_var_any]; exact lsep3)
      (by rw [evalF_var_any]; exact lplen3)
      ?_ hbs hgt
    refine evalF_mul_nat cxDefs (F + 4) _ _ _ ((2 * m + p) * nwmv + k) tsv ?_
      (by rw [evalF_var_any]; exact lts3)
    refine evalF_add_nat cxDefs (F + 4) _ _ _ ((2 * m + p) * nwmv) k ?_
      (by rw [evalF_var_any]; exact lk3)
    refine evalF_mul_nat cxDefs (F + 4) _ _ _ (2 * m + p) nwmv ?_
      (by rw [evalF_var_any]; exact lnwm3)
    exact evalF_add_nat cxDefs (F + 4) _ _ _ (2 * m) p
      (evalF_mul_nat cxDefs (F + 4) _ _ _ 2 m (evalF_lit_any cxDefs (F + 4) _ 2)
        (by rw [evalF_var_any]; exact lm3))
      (by rw [evalF_var_any]; exact lp3)

theorem measUnlookup_value_at (F : Nat) (c : Ctx) (A B : SExpr) (wwv wv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((wwv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((wv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "measUnlookup" [A, B])
      = ((measUnlookupN wwv wv : ℕ) : ℂ) := by
  simp only [measUnlookupN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold "measUnlookup" "W" "w" _ measUnlookup_lookup (F + 2) c A B, hA, hB]
  set c1 : Ctx := { c with vars := ("W", ((wwv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lww : c1.lookupVar "W" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (wwv + measPPReleaseN (halfLoN wv))
    (measPPReleaseN (halfHiN wv))
    (evalF_add_nat cxDefs (F + 2) c1 _ _ wwv (measPPReleaseN (halfLoN wv))
      (by rw [evalF_var_any]; exact lww)
      (measPPRelease_value_at F c1 (.app "halfLo" [.var "w"]) (halfLoN wv)
        (halfLo_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact lw))))
    (measPPRelease_value_at F c1 (.app "halfHi" [.var "w"]) (halfHiN wv)
      (halfHi_value_at F c1 (.var "w") wv (by rw [evalF_var_any]; exact lw)))

theorem measLookupAdd_value_at (F : Nat) (c : Ctx) (A B : SExpr) (wv wwv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((wv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((wwv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "measLookupAdd" [A, B])
      = ((measLookupAddN wv wwv : ℕ) : ℂ) := by
  simp only [measLookupAddN]
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "measLookupAdd" "w" "W" _ measLookupAdd_lookup (F + 3) c A B, hA, hB]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("W", ((wwv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "W" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 3) c1 _ _ (qromN wv) (measUnlookupN wwv wv)
    (qromLike_value_at "measQROM" (F + 2) c1 (.var "w") wv measQROM_lookup
      (by rw [evalF_var_any]; exact lw))
    (measUnlookup_value_at F c1 (.var "W") (.var "w") wwv wv
      (by rw [evalF_var_any]; exact lww) (by rw [evalF_var_any]; exact lw))

theorem measLaChain_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (wev wmv wwv nmv nwmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((wmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((wwv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 4) c D = ((nmv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 4) c E = ((nwmv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "measLaChain" [A, B, C, D, E])
      = ((measLaChainN wev wmv wwv nmv nwmv : ℕ) : ℂ) := by
  simp only [measLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app5_unfold "measLaChain" "wExp" "wMul" "W" "numMults" "numWinMul" _ measLaChain_lookup
        (F + 4) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx := { c with vars := ("wExp", ((wev : ℕ) : ℂ)) :: ("wMul", ((wmv : ℕ) : ℂ))
      :: ("W", ((wwv : ℕ) : ℂ)) :: ("numMults", ((nmv : ℕ) : ℂ)) :: ("numWinMul", ((nwmv : ℕ) : ℂ))
      :: c.vars } with hc1
  have lwe : c1.lookupVar "wExp" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lwm : c1.lookupVar "wMul" = ((wmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lww : c1.lookupVar "W" = ((wwv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnm : c1.lookupVar "numMults" = ((nmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lnwm : c1.lookupVar "numWinMul" = ((nwmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 4) c1 _ _ (2 * nmv * nwmv) (measLookupAddN (wev + wmv) wwv)
    (evalF_mul_nat cxDefs (F + 4) c1 _ _ (2 * nmv) nwmv
      (evalF_mul_nat cxDefs (F + 4) c1 _ _ 2 nmv (evalF_lit_any cxDefs (F + 4) c1 2)
        (by rw [evalF_var_any]; exact lnm))
      (by rw [evalF_var_any]; exact lnwm))
    (measLookupAdd_value_at F c1 (.add (.var "wExp") (.var "wMul")) (.var "W") (wev + wmv) wwv
      (evalF_add_nat cxDefs (F + 3) c1 _ _ wev wmv (by rw [evalF_var_any]; exact lwe)
        (by rw [evalF_var_any]; exact lwm))
      (by rw [evalF_var_any]; exact lww))

theorem regWidth_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv sv pv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((sv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 2) c C = ((pv : ℕ) : ℂ))
    (hbs : 1 ≤ bv + sv) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "regWidth" [A, B, C])
      = ((regWidthN bv sv pv : ℕ) : ℂ) := by
  simp only [regWidthN, pieceCountN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup (F + 2) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("bits", ((bv : ℕ) : ℂ)) :: ("gSep", ((sv : ℕ) : ℂ))
      :: ("pieceLen", ((pv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : c1.lookupVar "bits" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lsep : c1.lookupVar "gSep" = ((sv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lplen : c1.lookupVar "pieceLen" = ((pv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ ((bv + sv - 1) / sv) (2 * pv + 1)
    (pieceCount_value_at F c1 (.var "bits") (.var "gSep") bv sv
      (by rw [evalF_var_any]; exact lb) (by rw [evalF_var_any]; exact lsep) hbs)
    (evalF_add_nat cxDefs (F + 2) c1 _ _ (2 * pv) 1
      (evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 pv (evalF_lit_any cxDefs (F + 2) c1 2)
        (by rw [evalF_var_any]; exact lplen))
      (evalF_lit_any cxDefs (F + 2) c1 1))

/-- ⚠ THE ℕ SUBTRACTION IS GUARDED BY `Nat.div_mul_le_self`, not by a hypothesis: `(m·we // na)·na`
    never exceeds `m·we`, so the ℂ and ℕ readings agree at EVERY point.  Had it needed a side
    condition, that condition would have had to be checked against the program's own `requires`. -/
theorem ladderLen_value_at (F : Nat) (c : Ctx) (A B C D : SExpr) (wev nav mv iv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs F c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs F c C = ((mv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs F c D = ((iv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ladderLen" [A, B, C, D])
      = ((ladderLenN wev nav mv iv : ℕ) : ℂ) := by
  simp only [ladderLenN]
  rw [evalF_app4_unfold "ladderLen" "wExp" "nA" "m" "i" _ ladderLen_lookup F c A B C D,
      hA, hB, hC, hD]
  set c1 : Ctx := { c with vars := ("wExp", ((wev : ℕ) : ℂ)) :: ("nA", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: ("i", ((iv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "wExp" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "nA" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have li : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hguard : mv * wev / nav * nav ≤ mv * wev + iv :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _)
  exact evalF_sub_nat cxDefs F c1 _ _ (mv * wev + iv) (mv * wev / nav * nav) hguard
    (evalF_add_nat cxDefs F c1 _ _ (mv * wev) iv
      (evalF_mul_nat cxDefs F c1 _ _ mv wev (by rw [evalF_var_any]; exact lm)
        (by rw [evalF_var_any]; exact lwe))
      (by rw [evalF_var_any]; exact li))
    (evalF_mul_nat cxDefs F c1 _ _ (mv * wev / nav) nav
      (evalF_fdiv_nat cxDefs F c1 _ _ (mv * wev) nav
        (evalF_mul_nat cxDefs F c1 _ _ mv wev (by rw [evalF_var_any]; exact lm)
          (by rw [evalF_var_any]; exact lwe))
        (by rw [evalF_var_any]; exact lna))
      (by rw [evalF_var_any]; exact lna))

theorem tIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "tIdealRead" [A, B, C])
      = ((tIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [tIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "tIdealRead" "we" "na" "m" _ tIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, min (ladderLenN wev nav mv i) 1)
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => min (ladderLenN wev nav mv i) 1)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  refine evalF_min_nat (F + 1) _ _ _ (ladderLenN wev nav mv i) 1 ?_
    (evalF_lit_any cxDefs (F + 1) _ 1)
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

theorem rotIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "rotIdealRead" [A, B, C])
      = ((rotIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [rotIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "rotIdealRead" "we" "na" "m" _ rotIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, (ladderLenN wev nav mv i - 1))
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => ladderLenN wev nav mv i - 1)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  -- ⚠ `evalF_max_sub_one`, NOT `evalF_sub_nat`: without the `max` the two sides disagree at `L = 0`.
  refine evalF_max_sub_one (F + 1) _ _ (ladderLenN wev nav mv i) ?_
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

theorem cliffIdealRead_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (wev nav mv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((wev : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((nav : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 1) c C = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "cliffIdealRead" [A, B, C])
      = ((cliffIdealReadN wev nav mv : ℕ) : ℂ) := by
  simp only [cliffIdealReadN]
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app3_unfold "cliffIdealRead" "we" "na" "m" _ cliffIdealRead_lookup (F + 1) c A B C,
      hA, hB, hC]
  set c1 : Ctx := { c with vars := ("we", ((wev : ℕ) : ℂ)) :: ("na", ((nav : ℕ) : ℂ))
      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : c1.lookupVar "we" = ((wev : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lna : c1.lookupVar "na" = ((nav : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 1) c1 _ _ wev
    (2 * ∑ i ∈ Finset.range wev, ladderLenN wev nav mv i)
    (by rw [evalF_var_any]; exact lwe) ?_
  refine evalF_mul_nat cxDefs (F + 1) c1 _ _ 2
    (∑ i ∈ Finset.range wev, ladderLenN wev nav mv i)
    (evalF_lit_any cxDefs (F + 1) c1 2) ?_
  refine evalF_sum_finset (F + 1) c1 "i" (.var "we") _ wev
    (fun i => ladderLenN wev nav mv i)
    (by rw [evalF_var_any, lwe]; exact toN_of_natCast _) ?_
  intro i _
  exact ladderLen_value_at F _ (.var "we") (.var "na") (.var "m") (.var "i") wev nav mv i
    (by rw [evalF_var_any]; exact look_under c1 "i" "we" _ _ (by decide) lwe)
    (by rw [evalF_var_any]; exact look_under c1 "i" "na" _ _ (by decide) lna)
    (by rw [evalF_var_any]; exact look_under c1 "i" "m" _ _ (by decide) lm)
    (by rw [evalF_var_any]; exact look_self c1 "i" ((i : ℕ) : ℂ))

/-! ### §21f THE CONTEXT, THE PARSE PIN AND THE COST WITNESS

⚠ `cxCtxTop` binds the FOURTEEN names the program's `resource` line mentions, and — unlike every
other context in this file — it also binds the two ARRAYS.  `ctxOf` cannot: it builds `arrs := []`,
which is exactly the all-zero table §20 measured at.  Carrying `tf`/`tbf` is what makes §21h's
column a statement about the lookup data rather than about one instance of it. -/

noncomputable def cxCtxTop (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) : Ctx :=
  { ctxOf cxTopReq dim
      [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
      , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul)
      , ("W", W), ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize)
      , ("nA", nA), ("ehL", ehL) ] with
    arrs := [("T", fun i => ((tf i : ℕ) : ℂ)), ("Tbar", fun i => ((tbf i : ℕ) : ℂ))] }

theorem cxCtxTop_vars (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ))
      , ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("gSep", ((gSep : ℕ) : ℂ))
      , ("pieceLen", ((pieceLen : ℕ) : ℂ)), ("lgPiece", ((lgPiece : ℕ) : ℂ))
      , ("wExp", ((wExp : ℕ) : ℂ)), ("wMul", ((wMul : ℕ) : ℂ)), ("W", ((W : ℕ) : ℂ))
      , ("numMults", ((numMults : ℕ) : ℂ)), ("numWinMul", ((numWinMul : ℕ) : ℂ))
      , ("tSize", ((tSize : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ)), ("ehL", ((ehL : ℕ) : ℂ)) ] := rfl

theorem cxCtxTop_T (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf).lookupArr "T" = fun i => ((tf i : ℕ) : ℂ) := rfl

theorem cxCtxTop_Tbar (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ) :
    (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf).lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ) := rfl

/-- ⚠ FIVE keys only — the program block writes no `depth`/`width`/`ops`/`qubits`, so unlike the
    gadget columns above there are no `True` entries to skip past.  Every key `specCostOK`
    constrains is constrained here. -/
theorem cainxu2026_resource_is_the_parse :
    cxTopReq.resource =
      [ (ResKey.toffoli,
          .add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
               (.app "toffLaChain"
                 [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                  .var "lgPiece", .var "numMults", .var "numWinMul"]))
      , (ResKey.t,
          .add (.mul (.lit 7)
                 (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                       (.app "toffLaChain"
                         [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                          .var "lgPiece", .var "numMults", .var "numWinMul"])))
               (.sum "p" (.add (.var "nA") (.var "ehL"))
                 (.app "tIdealRead" [.lit 1, .var "nA", .var "p"])))
      , (ResKey.clifford,
          .add (.add (.add (.add (.add (.add
            (.add (.app "cliffCosetPrep"
                    [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
                  (.app "cliffCosetPrep"
                    [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0]))
            (.var "nA"))
            (.var "ehL"))
            (.lit 1))
            (.app "cliffLaChain"
              [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
               .var "numMults", .var "numWinMul", .var "tSize"]))
            (.sum "p" (.add (.var "nA") (.var "ehL"))
              (.app "cliffIdealRead" [.lit 1, .var "nA", .var "p"])))
            (.mul (.lit 2) (.add (.var "nA") (.var "ehL"))))
      , (ResKey.rot,
          .sum "p" (.add (.var "nA") (.var "ehL"))
            (.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      , (ResKey.meas,
          .add (.add (.add (.app "measLaChain"
                       [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                     (.var "nA")) (.var "ehL"))
               (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])) ] := rfl

/-- The Toffoli column, which the `t` column repeats verbatim under a `7·`. -/
def cxTopToffN (bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul : Nat) : Nat :=
  2 * ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits)
    + toffLaChainN wExp wMul bits gSep pieceLen lgPiece numMults numWinMul

/-- The Clifford cost of one `cosetPrepFromZero` at offset `k`, as §19d's chain reads it.
    ⚠ `mulFromLowCost` at `low = cm`, NOT `mulInPlaceCost` — `00143407`. -/
def cxCosetCliffN (bits cm nn ninv k : Nat) : Nat :=
  (cm + (mulFromLowCost bits cm nn ninv).cliff) + (2 * popCount k bits + 4 * bits)

/-- ★★★★★ **THE WHOLE PROGRAM'S COST VECTOR, AS THE PARSED LINE READS IT.**  Every summand is a
    §21d/§21e closed form; nothing is a numeral, so this is the line at ARBITRARY parameters. -/
def cxTopCost (tf tbf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA ehL : Nat) :
    Cost :=
  { toff := cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul
  , t := 7 * cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul
           + ∑ p ∈ Finset.range (nA + ehL), tIdealReadN 1 nA p
  , cliff :=
      ((((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
            + nA) + ehL) + 1)
          + cliffLaChainN tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
        + ∑ p ∈ Finset.range (nA + ehL), cliffIdealReadN 1 nA p)
      + 2 * (nA + ehL)
  , rot := ∑ p ∈ Finset.range (nA + ehL), rotIdealReadN 1 nA p
  , meas := ((measLaChainN wExp wMul W numMults numWinMul + nA) + ehL)
              + regWidthN bits gSep pieceLen }

/-! ### §21g ★★★★★★ **THE SPEC HALF — `cainxu2026`'s `resource` LINE HOLDS OF `cxTopCost`**

★★ Stated at an ARBITRARY `Ctx` that binds the fourteen names and the two tables, so it is a fact
about the LINE, not about one instantiation.  ⚠ The five side conditions are exactly the ℕ-vs-ℂ
subtraction guards the chain needs — `ninv ≤ 2^bits` (`cliffMulInPlace` computes `2^bits − cstInv`),
`1 ≤ bits + gSep` (`ceilDiv`), and `ipToff`'s three at the PIECE width.  All five are implied by
`cainxu2026`'s own `requires` (`0 < cm ∧ … ∧ Ninv < 2^bits ∧ 0 < gSep ∧ 2 < pieceLen ∧
2^lgPiece ≤ pieceLen < 2·2^lgPiece`), so nothing has been assumed that the artifact does not
already demand. -/

set_option maxHeartbeats 1000000 in
theorem cainxu2026_R_count_at (C : Ctx) (tf tbf : ℕ → ℕ)
    (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA ehL : Nat)
    (LT : C.lookupArr "T" = fun i => ((tf i : ℕ) : ℂ))
    (LTb : C.lookupArr "Tbar" = fun i => ((tbf i : ℕ) : ℂ))
    (Lbits : C.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (Lcm : C.lookupVar "cm" = ((cm : ℕ) : ℂ))
    (LN : C.lookupVar "N" = ((nn : ℕ) : ℂ))
    (LNinv : C.lookupVar "Ninv" = ((ninv : ℕ) : ℂ))
    (LgSep : C.lookupVar "gSep" = ((gSep : ℕ) : ℂ))
    (LpieceLen : C.lookupVar "pieceLen" = ((pieceLen : ℕ) : ℂ))
    (LlgPiece : C.lookupVar "lgPiece" = ((lgPiece : ℕ) : ℂ))
    (LwExp : C.lookupVar "wExp" = ((wExp : ℕ) : ℂ))
    (LwMul : C.lookupVar "wMul" = ((wMul : ℕ) : ℂ))
    (LW : C.lookupVar "W" = ((W : ℕ) : ℂ))
    (LnumMults : C.lookupVar "numMults" = ((numMults : ℕ) : ℂ))
    (LnumWinMul : C.lookupVar "numWinMul" = ((numWinMul : ℕ) : ℂ))
    (LtSize : C.lookupVar "tSize" = ((tSize : ℕ) : ℂ))
    (LnA : C.lookupVar "nA" = ((nA : ℕ) : ℂ))
    (LehL : C.lookupVar "ehL" = ((ehL : ℕ) : ℂ))
    (hninv : ninv ≤ 2 ^ bits) (hbs : 1 ≤ bits + gSep) (hpl : 2 < pieceLen)
    (hlo : 2 ^ lgPiece ≤ pieceLen) (hhi : pieceLen < 2 * 2 ^ lgPiece) :
    specCostOK cxTopReq cxDefs 64 C
      (cxTopCost tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL) := by
  intro key val hmem
  rw [cainxu2026_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  -- ── the Toffoli column, which the `t` column repeats under a `7·`
  have htoff : SExpr.evalF cxDefs 64 C
      (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
            (.app "toffLaChain"
              [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
               .var "lgPiece", .var "numMults", .var "numWinMul"]))
      = ((cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul numMults numWinMul : ℕ) : ℂ) := by
    simp only [cxTopToffN]
    refine evalF_add_nat cxDefs 64 C _ _
      (2 * ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits))
      (toffLaChainN wExp wMul bits gSep pieceLen lgPiece numMults numWinMul) ?_ ?_
    · refine evalF_mul_nat cxDefs 64 C _ _ 2
        ((cm * (2 * bits) + bits * (2 * bits)) + 2 * bits)
        (evalF_lit_any cxDefs 64 C 2) ?_
      rw [show (64 : Nat) = 60 + 4 from rfl]
      exact toffCosetPrep_value_at 60 C (.var "bits") (.var "cm") bits cm
        (by rw [evalF_var_any]; exact Lbits) (by rw [evalF_var_any]; exact Lcm)
    · rw [show (64 : Nat) = 56 + 8 from rfl]
      exact toffLaChain_value_at 56 C (.var "wExp") (.var "wMul") (.var "bits") (.var "gSep")
        (.var "pieceLen") (.var "lgPiece") (.var "numMults") (.var "numWinMul")
        wExp wMul bits gSep pieceLen lgPiece numMults numWinMul
        (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
        (by rw [evalF_var_any]; exact Lbits) (by rw [evalF_var_any]; exact LgSep)
        (by rw [evalF_var_any]; exact LpieceLen) (by rw [evalF_var_any]; exact LlgPiece)
        (by rw [evalF_var_any]; exact LnumMults) (by rw [evalF_var_any]; exact LnumWinMul)
        hbs hpl hlo hhi
  -- ── the two coset preparations
  have hcp1 : SExpr.evalF cxDefs 64 C
      (.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
      = ((cxCosetCliffN bits cm nn ninv 1 : ℕ) : ℂ) := by
    simp only [cxCosetCliffN]
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 C (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.lit 1) bits cm nn ninv 1 (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact Lcm) (by rw [evalF_var_any]; exact LN)
      (by rw [evalF_var_any]; exact LNinv) (evalF_lit_any cxDefs 63 C 1) hninv
  have hcp0 : SExpr.evalF cxDefs 64 C
      (.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0])
      = ((cxCosetCliffN bits cm nn ninv 0 : ℕ) : ℂ) := by
    simp only [cxCosetCliffN]
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 C (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.lit 0) bits cm nn ninv 0 (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact Lcm) (by rw [evalF_var_any]; exact LN)
      (by rw [evalF_var_any]; exact LNinv) (evalF_lit_any cxDefs 63 C 0) hninv
  -- ── the lookup-addition chain
  have hla : SExpr.evalF cxDefs 64 C
      (.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((cliffLaChainN tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize
            : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffLaChain_value_at 58 C (.var "wExp") (.var "wMul") (.var "W") (.var "bits")
      (.var "gSep") (.var "pieceLen") (.var "numMults") (.var "numWinMul") (.var "tSize")
      tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize LT LTb
      (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
      (by rw [evalF_var_any]; exact LW) (by rw [evalF_var_any]; exact Lbits)
      (by rw [evalF_var_any]; exact LgSep) (by rw [evalF_var_any]; exact LpieceLen)
      (by rw [evalF_var_any]; exact LnumMults) (by rw [evalF_var_any]; exact LnumWinMul)
      (by rw [evalF_var_any]; exact LtSize) hbs hpl
  -- ── the three `Σ p < nA + ehL` per-bit read-out columns
  have hbound : toN (SExpr.evalF cxDefs 64 C (.add (.var "nA") (.var "ehL"))) = nA + ehL := by
    rw [evalF_add_nat cxDefs 64 C _ _ nA ehL (by rw [evalF_var_any]; exact LnA)
      (by rw [evalF_var_any]; exact LehL)]
    exact toN_of_natCast _
  have hsumT : SExpr.evalF cxDefs 64 C
      (.sum "p" (.add (.var "nA") (.var "ehL"))
        (.app "tIdealRead" [.lit 1, .var "nA", .var "p"]))
      = (((∑ p ∈ Finset.range (nA + ehL), tIdealReadN 1 nA p : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "p" (.add (.var "nA") (.var "ehL")) _ (nA + ehL)
      (fun p => tIdealReadN 1 nA p) hbound ?_
    intro p _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact tIdealRead_value_at 62 _ (.lit 1) (.var "nA") (.var "p") 1 nA p
      (evalF_lit_any cxDefs _ _ 1)
      (by rw [evalF_var_any]; exact look_under C "p" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "p" ((p : ℕ) : ℂ))
  have hsumRot : SExpr.evalF cxDefs 64 C
      (.sum "p" (.add (.var "nA") (.var "ehL"))
        (.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      = (((∑ p ∈ Finset.range (nA + ehL), rotIdealReadN 1 nA p : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "p" (.add (.var "nA") (.var "ehL")) _ (nA + ehL)
      (fun p => rotIdealReadN 1 nA p) hbound ?_
    intro p _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact rotIdealRead_value_at 62 _ (.lit 1) (.var "nA") (.var "p") 1 nA p
      (evalF_lit_any cxDefs _ _ 1)
      (by rw [evalF_var_any]; exact look_under C "p" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "p" ((p : ℕ) : ℂ))
  have hsumCl : SExpr.evalF cxDefs 64 C
      (.sum "p" (.add (.var "nA") (.var "ehL"))
        (.app "cliffIdealRead" [.lit 1, .var "nA", .var "p"]))
      = (((∑ p ∈ Finset.range (nA + ehL), cliffIdealReadN 1 nA p : ℕ)) : ℂ) := by
    refine evalF_sum_finset 64 C "p" (.add (.var "nA") (.var "ehL")) _ (nA + ehL)
      (fun p => cliffIdealReadN 1 nA p) hbound ?_
    intro p _
    rw [show (64 : Nat) = 62 + 2 from rfl]
    exact cliffIdealRead_value_at 62 _ (.lit 1) (.var "nA") (.var "p") 1 nA p
      (evalF_lit_any cxDefs _ _ 1)
      (by rw [evalF_var_any]; exact look_under C "p" "nA" _ _ (by decide) LnA)
      (by rw [evalF_var_any]; exact look_self C "p" ((p : ℕ) : ℂ))
  -- ── the measurement column
  have hmeas : SExpr.evalF cxDefs 64 C
      (.add (.add (.add (.app "measLaChain"
                    [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                  (.var "nA")) (.var "ehL"))
            (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
      = ((((measLaChainN wExp wMul W numMults numWinMul + nA) + ehL)
            + regWidthN bits gSep pieceLen : ℕ) : ℂ) := by
    refine evalF_add_nat cxDefs 64 C _ _
      ((measLaChainN wExp wMul W numMults numWinMul + nA) + ehL)
      (regWidthN bits gSep pieceLen) ?_ ?_
    · refine evalF_add_nat cxDefs 64 C _ _ (measLaChainN wExp wMul W numMults numWinMul + nA)
        ehL ?_ (by rw [evalF_var_any]; exact LehL)
      refine evalF_add_nat cxDefs 64 C _ _ (measLaChainN wExp wMul W numMults numWinMul)
        nA ?_ (by rw [evalF_var_any]; exact LnA)
      rw [show (64 : Nat) = 59 + 5 from rfl]
      exact measLaChain_value_at 59 C (.var "wExp") (.var "wMul") (.var "W") (.var "numMults")
        (.var "numWinMul") wExp wMul W numMults numWinMul
        (by rw [evalF_var_any]; exact LwExp) (by rw [evalF_var_any]; exact LwMul)
        (by rw [evalF_var_any]; exact LW) (by rw [evalF_var_any]; exact LnumMults)
        (by rw [evalF_var_any]; exact LnumWinMul)
    · rw [show (64 : Nat) = 61 + 3 from rfl]
      exact regWidth_value_at 61 C (.var "bits") (.var "gSep") (.var "pieceLen")
        bits gSep pieceLen (by rw [evalF_var_any]; exact Lbits)
        (by rw [evalF_var_any]; exact LgSep) (by rw [evalF_var_any]; exact LpieceLen) hbs
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq (m := 7 * cxTopToffN bits cm gSep pieceLen lgPiece wExp wMul
      numMults numWinMul + ∑ p ∈ Finset.range (nA + ehL), tIdealReadN 1 nA p) ?_
    exact evalF_add_nat cxDefs 64 C _ _ _ _
      (evalF_mul_nat cxDefs 64 C _ _ 7 _ (evalF_lit_any cxDefs 64 C 7) htoff) hsumT
  · refine toI_of_natCast_eq
      (m := ((((((cxCosetCliffN bits cm nn ninv 1 + cxCosetCliffN bits cm nn ninv 0)
                  + nA) + ehL) + 1)
              + cliffLaChainN tf tbf wExp wMul W bits gSep pieceLen numMults numWinMul tSize)
            + ∑ p ∈ Finset.range (nA + ehL), cliffIdealReadN 1 nA p)
            + 2 * (nA + ehL)) ?_
    refine evalF_add_nat cxDefs 64 C _ _ _ (2 * (nA + ehL)) ?_
      (evalF_mul_nat cxDefs 64 C _ _ 2 (nA + ehL) (evalF_lit_any cxDefs 64 C 2)
        (evalF_add_nat cxDefs 64 C _ _ nA ehL (by rw [evalF_var_any]; exact LnA)
          (by rw [evalF_var_any]; exact LehL)))
    refine evalF_add_nat cxDefs 64 C _ _ _ _ ?_ hsumCl
    refine evalF_add_nat cxDefs 64 C _ _ _ _ ?_ hla
    refine evalF_add_nat cxDefs 64 C _ _ _ 1 ?_ (evalF_lit_any cxDefs 64 C 1)
    refine evalF_add_nat cxDefs 64 C _ _ _ ehL ?_ (by rw [evalF_var_any]; exact LehL)
    refine evalF_add_nat cxDefs 64 C _ _ _ nA ?_ (by rw [evalF_var_any]; exact LnA)
    exact evalF_add_nat cxDefs 64 C _ _ _ _ hcp1 hcp0
  · exact toI_of_natCast_eq hsumRot
  · exact toI_of_natCast_eq hmeas

/-- The instance at `cxCtxTop` — the context §21h welds at. -/
theorem cainxu2026_R_count_parsed (dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
    numMults numWinMul tSize nA ehL : Nat) (tf tbf : ℕ → ℕ)
    (hninv : ninv ≤ 2 ^ bits) (hbs : 1 ≤ bits + gSep) (hpl : 2 < pieceLen)
    (hlo : 2 ^ lgPiece ≤ pieceLen) (hhi : pieceLen < 2 * 2 ^ lgPiece) :
    specCostOK cxTopReq cxDefs 64
      (cxCtxTop dim bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL tf tbf)
      (cxTopCost tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
        tSize nA ehL) :=
  cainxu2026_R_count_at _ tf tbf bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults
    numWinMul tSize nA ehL (cxCtxTop_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (cxCtxTop_Tbar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars]) (by simp [Ctx.lookupVar, cxCtxTop_vars])
    (by simp [Ctx.lookupVar, cxCtxTop_vars])
    hninv hbs hpl hlo hhi

/-! ### §21h ★★★★★★ **THE WELD — `cainxu2026`'s COLUMN, AT §20's POINT**

★ `SpecCost.intro` of §20a's `rfl` (the circuit prices) and §21g (the line reads the same five
numbers).  ⚠⚠ THE `∃` IS LOAD-BEARING and is doing work here: `cainxu2026_program_at_thirty_peels_refuses`
shows the same subject at 30 peels is `none`, so a `∀`-shaped wrapper would have been satisfied by a
program that refuses to price. -/

/-- The bridge from §21f's closed forms to the five numerals §20a measured.  ⚠ `decide`, not
    `rfl`: `binWeight` is `(Nat.digits 2 ·).sum` and the three `Σ`s are `Finset.range` folds. -/
theorem cxTopCost_at_the_point :
    cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0
      = { t := 826, toff := 118, cliff := 321, rot := 0, meas := 20 } := by decide

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `cainxu2026` COLUMN, WELDED.**  The subject is `prog_def cxProgC` — the whole
    program's own circuit, elaborated against `cxGadgets` — and the obligation is the artifact's own
    `resource` block, read off disk by `qparmspec_def`.

⚠⚠ AT ONE POINT, AND SAYING SO IS THE POINT.  The 31 gadget columns above are `∀`-quantified in
their gadget's arguments; this one is not, because `Circ.cost?` only returns a vector once every
`.call` has been peeled, and peeling them symbolically is §20's fourteen missing pricing lemmas.
What §21g adds is that the SPEC side is now general — §21e is stated at an arbitrary lookup table —
so the residue is entirely on the circuit side. -/
theorem cainxu2026_R_count_parsed_holds :
    SpecCost cxProgEnv [] (elabAt cxGadgets [] 40 cxProgEnv cxProgC) cxTopReq cxDefs 64
      (cxCtxTop 4096 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0 (fun _ => 0) (fun _ => 0)) := by
  refine Meaning.SpecCost.intro cainxu2026_program_prices_at_forty_peels ?_
  have h := cainxu2026_R_count_parsed 4096 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0
    (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [cxTopCost_at_the_point] at h

/-! ### §21i ⚠⚠ THE CONTROLS — INCLUDING THE ONE THAT REFUTES THE POINT

★ These are not decoration.  The first two show the column is not vacuous in the lookup DATA; the
third RETRACTS any reading of §21h as an anti-vacuity certificate. -/

/-- ⚠ THE LOOKUP TABLE IS LOAD-BEARING.  A `T ≡ 1` table adds one Clifford per address per output
    bit — `2^d · ww` of them — so the QROM column is genuinely a function of the data.
    ⚠ The `+8` is the invariant here; the BASE moved from `349` to `321` at `00143407`. -/
theorem cliffQROM_sees_the_table :
    cliffQROMN (fun _ => 0) 2 1 0 0 = 21 ∧ cliffQROMN (fun _ => 1) 2 1 0 0 = 25 :=
  ⟨by decide, by decide⟩

/-- …and it moves the WHOLE-PROGRAM Clifford column: the chain runs two lookup-additions at this
    point, so a `T ≡ 1` table costs `2 · 4 = 8` Cliffords more.  ⚠ §20 reported `321` at
    `aenv = []` and warned the reading was DEGENERATE; this is the measurement that says how. -/
theorem cxTopCost_sees_the_table :
    (cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0).cliff = 321
      ∧ (cxTopCost (fun _ => 1) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0).cliff = 329 :=
  ⟨by decide, by decide⟩

/-- ⚠⚠⚠ **THE POINT §21h WELDS AT DOES NOT SATISFY `cainxu2026`'s OWN `requires`.**  Three
    conjuncts are FALSE there, and they are stated rather than hidden:

* `numWinMul·wMul ≥ pieceCount(bits, gSep)·pieceLen` — `1 · 1 = 1` but `1 · 5 = 5`;
* `numWinMul = ceilDiv(pieceCount(bits, gSep)·pieceLen, wMul)` — the line demands `5`, the point
  supplies `1`;
* `recSlots = measLaChain(…) + numMults·wExp + regWidth(…)` — the line demands `20`, `cxProgEnv`
  binds `64`.

`specCostOK` is not conditioned on `requires`, so §21h is a true and non-trivial claim; but it is
NOT the `*_column_is_satisfiable` certificate the other 31 columns ship, and it must not be read as
one.  ⚠⚠⚠ **THE SENTENCE THAT USED TO STAND HERE — "making the point admissible needs `wMul ≥ 5`,
hence a `2^6`-address QROM, hence out of reach of `rfl`" — IS RETRACTED.  §21j measures it and it is
false in both halves: the count of failing conjuncts (five, not three) and the obstruction (none —
an admissible point exists at a `2^3`-address QROM and prices by `rfl` in ninety seconds).**  Read
§21j before citing anything in this docstring.
✅ **AND THE MISSING CERTIFICATE NOW EXISTS — §21k, `cainxu2026_column_is_satisfiable`**, welded at
that admissible point with every `requires` conjunct evaluated numerically
(`cainxu2026_admissible_point_satisfies_its_requires`) and a NONZERO cost on all five keys.  This
theorem is kept because it is still the honest reading of §21h's point, which remains
inadmissible. -/
theorem cainxu2026_point_violates_its_own_requires :
    (1 : Nat) * 1 < pieceCountN 3 4 * 5
      ∧ (1 : Nat) ≠ (pieceCountN 3 4 * 5 + 1 - 1) / 1
      ∧ (64 : Nat) ≠ (measLaChainN 1 1 1 1 1 + 1 * 1) + regWidthN 3 4 5 :=
  ⟨by decide, by decide, by decide⟩

/-- ★ …and the three sub-counts that verdict rests on, so the numbers above are not hearsay. -/
theorem cainxu2026_point_subcounts :
    pieceCountN 3 4 = 1 ∧ measLaChainN 1 1 1 1 1 = 8 ∧ regWidthN 3 4 5 = 11
      ∧ cxTopToffN 3 2 4 5 2 1 1 1 1 = 118 :=
  ⟨by decide, by decide, by decide, by decide⟩


/-! ### §21j ⚠⚠⚠ **THE ADMISSIBILITY QUESTION, MEASURED — §21i RETRACTED TWICE, TWO REAL
DIVERGENCES FOUND BY STEPPING OFF THE DEGENERATE POINT, AND BOTH SINCE DISCHARGED BY A `.prog` FIX**
(measured 2026-08-25 · discharged 2026-08-25)

⚠⚠⚠ **READ THIS PARAGRAPH BEFORE ANY TABLE BELOW.**  When this section was written, the whole-program
line and the whole-program circuit DISAGREED on three of five keys at the first admissible point.
That refutation was correct, it was load-bearing, and it is what found the defect.  Both divergences
have since been traced to two independent transcription errors in `CainXu2026.prog`'s `define`s
and FIXED THERE; the column now HOLDS at the admissible point on all five keys
(`cainxu2026_line_and_circuit_agree_at_the_admissible_point`).  **The measurement tables in this
header are kept AS HISTORY** — they are what the file read BEFORE the fix — and every theorem below
now states the post-fix number.  Nothing here has been deleted, because the trail is why the defect
was found at all.

★ §21i asserted two things about `cxProgEnv`: that THREE `requires` conjuncts are false there, and
that making the point admissible "forces `wMul ≥ 5`, hence a `2^6`-address QROM, hence a circuit out
of reach of `rfl`".  **Both are wrong.**  Both were settled by MEASUREMENT
(`scripts/probes/ProbeCxAdmissiblePoint.lean`, `scripts/probes/ProbeCxLayoutFail.lean`,
`scripts/probes/ProbeCxTopDivergence.lean`), not by argument — and the measurement then found something
neither §20 nor §21 had: the whole-program column's agreement at §21h's point was an ARTIFACT OF
THAT POINT, because §21h's point is exactly where BOTH defects happen to evaluate to zero.

## ⚠⚠⚠ RETRACTION 1 — FIVE CONJUNCTS FAIL AT `cxProgEnv`, NOT THREE

The two `cainxu2026_point_violates_its_own_requires` does not name:

* **`1 < ehFactorLow(ehD, N)`.**  `ehRootEq(p, d, nn)` is `p·p + nn = d·p`, i.e. `p·(d − p) = nn`,
  so `ehFactorLow`/`ehFactorHigh` are the two factors of `N` summing to `ehD`, and `1 < ehFactorLow`
  says BOTH are non-trivial: **`N` must be an odd COMPOSITE.**  `N = 3` is PRIME.  Swept over every
  `d < 64`, the set `{d | 4N ≤ d² ∧ ehRootEq(ehFactorLow(d,N), d, N) ∧ 1 < ehFactorLow(d,N)}` is
  **`∅` at `N = 3`**, `{6}` at `N = 9`, `{8}` at `N = 15`.  ⇒ the `eh` block ALONE forces `N ≥ 9`
  and hence `bits ≥ 4`, INDEPENDENTLY of the window parameters §21i blamed.
* **`cxLayout`'s fourth conjunct, `addrZone + numWinMul·zoneStride(wExp, wMul) ≤ accBase`.**  At
  `cxProgEnv` that reads `200 + 1·8 = 208 ≤ 100` — FALSE.  The other eight layout conjuncts hold;
  `scripts/probes/ProbeCxLayoutFail.lean` prints all nine one by one.

## ⚠⚠⚠ RETRACTION 2 — `wMul ≥ 5` IS NOT FORCED, AND THE ADMISSIBLE POINT IS *IN* `rfl` REACH

§21i's arithmetic held `(gSep, pieceLen) = (4, 5)` fixed; nothing requires that.  At `bits = 4`,
`gSep = pieceLen = 4` the demand is `numWinMul·wMul ≥ pieceCount(4,4)·4 = 4` with
`numWinMul = ceilDiv(4, wMul)`, met by `wMul = 2, numWinMul = 2` — a `2^(wExp+wMul) = 8`-address
QROM, not `2^6 = 64`.  The point

    bits=4, cm=2, N=Ninv=9, gSep=4, pieceLen=4, lgPiece=2, wExp=1, wMul=2, W=1,
    numMults=3, numWinMul=2, tSize=2, nA=3   (ehM=3, ehL=0, ehD=6),  recSlots=120,
    pBase=0 wBase=22 ancZone=44 addrZone=200 accBase=300 addBase=310 expWire=320
    recBase=330 ctrlWire=340 dim=4096

satisfies **every** conjunct of `spec cainxu2026`'s `requires` (arithmetic AND layout), and the
whole program still inlines at 40 peels and prices — `rfl`, ninety seconds, no `native_decide`.

## ⚠⚠⚠ THE COLUMN DID **NOT** HOLD THERE — TWO DIVERGENCES, SEPARATED BY A SWEEP  *(HISTORY)*

At the admissible point the CIRCUIT read `{t := 2300, toff := 328, cliff := 1389, rot := 2}` and
the LINE read `{t := 2302, toff := 328, cliff := 1365, rot := 9}`.  `toffoli` and `meas` agreed;
`t`, `clifford` and `rot` did not.  A one-parameter-at-a-time sweep separated them into **two
independent defects**, and BOTH turned out to be on the LINE:

**AXIS `nA` — the readout ladder (`tIdealRead` / `rotIdealRead`), the LINE OVER-COUNTED.**
At `bits=3, wMul=1, numWinMul=1, numMults=3` (circuit ‖ line, BEFORE the fix):

| `nA` | `t` | `rot` | `clifford` |
|---|---|---|---|
| 1 | 1470 ‖ 1470 | 0 ‖ 0 | 561 ‖ 561 |
| 2 | 1472 ‖ 1473 | 0 ‖ **3** | 563 ‖ 563 |
| 3 | 1474 ‖ 1476 | 2 ‖ **9** | 567 ‖ 567 |

…and AFTER (`cainxu2026_ladder_columns_agree_on_the_nA_axis` pins the two extreme rows):

| `nA` | `t` | `rot` | `clifford` |
|---|---|---|---|
| 1 | 1470 ‖ 1470 | 0 ‖ 0 | 561 ‖ 561 |
| 3 | 1474 ‖ **1474** | 2 ‖ **2** | 567 ‖ 567 |

⚠⚠ **RETRACTED — §20's DIAGNOSIS OF THIS AXIS NAMED THE WRONG SUSPECT.**  §20 (and the first
draft of this section) blamed `ladderLen`'s `//`-valued TRIP COUNT: "the inner ladder runs
`(m·wExp // nA)·nA ≤ u < m·wExp + i`, a `//`-valued bound".  **That was never the hazard.**  Both
rails compute the trip count with the SAME `ladderLen`, and `ladderLen` was correct at every point
measured; `cliffIdealRead = we + 2·Σ L` — which is a pure function of that same trip count —
AGREED on every row of the table above, including the ones where `t` and `rot` diverged.  A defect
in the trip count could not have produced that pattern.  What was wrong was the PER-TRIP PRICE:
`cxIQFTRead`'s inner trip `k` sits at `u = lo + k`, so its `Rz` index is `d = L − k`, running
`L, L−1, …, 1` and never `0`, and `crzCost` charges `{t := 2, cliff := 2}` at `d = 1` and
`{rot := 2, cliff := 2}` above it.  The line billed `3` per site (a transcription of
`GRAMMAR.md` §9.4's three-rotation ruling, where the frozen cost model charges two) and billed
the `d = 1` site under `rot` as well as under `t`.  Both halves are now
`2*(Σ min(L,1))` and `2*(Σ max(L−1,0))` in the artifact.

**AXIS `wMul` — the lookup-addition chain (`cliffLaChain`), the LINE UNDER-COUNTED.**
At `bits=4, numMults=1, numWinMul=2`, changing ONLY `wMul` (BEFORE ‖ AFTER on the line side):

| `wMul` | `clifford` circuit | line BEFORE | line AFTER |
|---|---|---|---|
| 1 | 515 | 515 | 515 |
| 2 | 663 | **655** | **663** |

`−8` per multiplication window at `wMul = 2`, `0` at `wMul = 1`; at `numMults = 3` that was the
`−24` seen above.  ⇒ the two axes were ORTHOGONAL and their gaps ADDED.  ★ The root cause is **the
CZ, for the third time in this campaign**: `CZ(a,b)` parses to `Circ.ctrl a (Circ.Rz b (.lit 0))`
and the frozen leaf price is `crzCost 0 = { cliff := 3 }` (`CZ = H·CX·H`), and TWO `define`s in
`CainXu2026.prog` charged it ONE — `cliffPPRelease(k) = 3*toffPP(k) + …` (now `5*`, since the
release cell is `H ⨾ measure ⨾ when(CZ ⨾ X)` = `1 + 3 + 1`) and `cliffUnlookup`'s
`czUnlookup(ww,w,tOff)` term (now `3*czUnlookup(…)`).  The `wMul` axis sees only the FIRST of the
two: `wMul : 1 → 2` moves `w = wExp + wMul` from `2` to `3`, and `toffPP(halfHi(3)) = toffPP(2) = 1`
is the first non-zero release trip.  ⚠⚠ **THE SECOND IS LATENT AT `Tbar ≡ 0`**, which is where every
number in §20/§21 was measured, so it contributed `0` to every table on this page and had to be
exercised on purpose — see `cliffUnlookup_charges_three_per_CZ`.

## ⇒ WHAT THIS MEANS FOR §21h

`cainxu2026_R_count_parsed_holds` was TRUE THROUGHOUT — but at the time it was written it held at a
point where **both** defects vanish (`nA = 1` kills the ladder gap, `wMul = 1` kills the chain gap,
`Tbar ≡ 0` kills the second CZ half), and that point is also INADMISSIBLE.  §20 wrote that `rot = 0`
there was "degenerate" and that a future column "must not be validated only there".  That warning was
right, and the divergence measured in this section is what proved it.  ⇒ **The verdict for
`cainxu2026` is now: the row is REACHED, and its whole-program column HOLDS on all five keys at the
first ADMISSIBLE point** (`cainxu2026_column_is_satisfiable`), not only at the degenerate one.  The
residue is again exactly the fourteen symbolic pricing lemmas §20 names — the two arithmetic
disagreements are gone, and they are gone because the artifact line moved, not because a `requires`
was narrowed to dodge them. -/

-- Migration 2026-09-04: the following is a historical cost witness. The current top
-- requires tSize = 2^(wExp+wMul), so its (1,2,2) values fail (the stride must be 8).
-- See Audit.TableLayout.cx_historical_witness_rejected; the counts remain historical.
/-- The ADMISSIBLE point.  Every `requires` conjunct holds here — see §21j's header and
    `scripts/probes/ProbeCxAdmissiblePoint.lean`, which prints the arithmetic and layout halves. -/
def cxProgEnvAdm : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 3), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 120) ]

set_option maxHeartbeats 8000000 in
/-- ★★★★★ **THE ADMISSIBLE POINT PRICES.**  This alone refutes §21i's "out of reach of `rfl`". -/
theorem cainxu2026_prices_at_the_admissible_point :
    Circ.cost? cxProgEnvAdm [] (elabAt cxGadgets [] 40 cxProgEnvAdm cxProgC)
      = some { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := rfl

/-- …and the LINE now reads THE SAME vector there.  ⚠ THIS NUMERAL MOVED at the 2026-08-25 `.prog`
    fix: it read `{ t := 2302, toff := 328, cliff := 1365, rot := 9, meas := 120 }` before, which is
    the divergence §21j's header records as history. -/
theorem cxTopCost_at_the_admissible_point :
    cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0
      = { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := by decide

/-- ⚠⚠⚠ **WHAT USED TO BE A REFUTATION, RESTATED AS THE EQUALITY IT HAS BECOME.**

★★ THE PREDECESSOR OF THIS THEOREM WAS `cainxu2026_line_and_circuit_disagree_at_the_admissible_point`,
and it was a TRUE, load-bearing refutation of a real defect.  It asserted, key by key:

    toff = 328   meas = 120   t = 2300 + 2   cliff + 24 = 1389   rot = 2 + 7
    ∧ cxTopCost … ≠ { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }

Three of those five keys were WRONG on the line side, the `.prog` was repaired, and the `≠` is now
FALSE.  It has been restated rather than deleted — the row's history is that the disagreement was
made, measured, localised to two `define`s on two orthogonal axes, and then discharged by a fix to
the artifact.  ⚠ Deleting it would delete the reason the defect was ever found.  (§9c did the same
when the FIRST CZ fix made its own `¬ SpecCost` theorem false.)

★ Stated key by key, exactly as its predecessor was, so the five agreements are not hearsay. -/
theorem cainxu2026_line_and_circuit_agree_at_the_admissible_point :
    (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).toff = 328
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).meas = 120
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).t = 2300
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).cliff = 1389
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).rot = 2
      ∧ cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0
          = { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠ …AND THE THREE OLD DELTAS ARE STILL RECORDED, as the arithmetic they were: `+2` on `t`,
    `−24` on `clifford`, `+7` on `rot`.  Keeping the numbers means a future reader can check that
    the fix moved the line by exactly the amount that was measured, rather than by "some amount". -/
theorem cainxu2026_the_deltas_the_fix_closed :
    (2302 : Nat) = 2300 + 2 ∧ (1365 : Nat) + 24 = 1389 ∧ (9 : Nat) = 2 + 7 :=
  ⟨by decide, by decide, by decide⟩

/-! #### §21j′ THE `nA` AXIS — the readout ladder, isolated

⚠ `numMults = 3` in BOTH rows; only `nA` moves.  This pair is what SEPARATED the readout defect from
the chain defect: at `nA = 1` the two rails agreed even before the fix, and at `nA = 3` the line read
`rot = 9` where the circuit lays down `2`, and `t = 1476` where the circuit reads `1474`.  **A column
validated only at `nA = 1` would never have seen it**, which is precisely why §20's warning about
the degenerate point mattered.

★ AFTER the `.prog` fix both rows AGREE, and the pair is kept as a REGRESSION PIN: the `nA = 3` row
is the only place in this file where `tIdealRead`'s `min` and `rotIdealRead`'s `max` are both
exercised at a NON-ZERO ladder length (`L` runs `0, 1, 2` over `m < 3`), so it is what would fail
first if either multiplier drifted back to `3`. -/

def cxProgEnvNAone : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 3), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("ehL", 2), ("recSlots", 64) ]

def cxProgEnvNAthree : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 3), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 64) ]

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_nA_one :
    Circ.cost? cxProgEnvNAone [] (elabAt cxGadgets [] 40 cxProgEnvNAone cxProgC)
      = some { t := 1470, toff := 210, cliff := 561, rot := 0, meas := 38 } := rfl

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_nA_three :
    Circ.cost? cxProgEnvNAthree [] (elabAt cxGadgets [] 40 cxProgEnvNAthree cxProgC)
      = some { t := 1474, toff := 210, cliff := 567, rot := 2, meas := 38 } := rfl

/-- ★★★★ **THE LADDER COLUMNS AGREE ON BOTH ROWS OF THE `nA` AXIS.**  Same `numMults`, same widths:
    the line matches `cainxu2026_prices_at_nA_one` and `cainxu2026_prices_at_nA_three` exactly.

⚠⚠ ITS PREDECESSOR WAS `cainxu2026_ladder_gap_opens_with_nA`, and it was TRUE when written: the
second row then read `{ t := 1476, toff := 210, cliff := 567, rot := 9, meas := 38 }` — `+2` on `t`
and `+7` on `rot` against the circuit.  That gap is what localised the defect to `tIdealRead` /
`rotIdealRead` and OFF `ladderLen`, because `clifford = 567` (a pure function of the same trip
count) agreed on BOTH rows even while `t` and `rot` diverged. -/
theorem cainxu2026_ladder_columns_agree_on_the_nA_axis :
    cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 3 1 2 1 2
        = { t := 1470, toff := 210, cliff := 561, rot := 0, meas := 38 }
      ∧ cxTopCost (fun _ => 0) (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 3 1 2 3 0
        = { t := 1474, toff := 210, cliff := 567, rot := 2, meas := 38 } :=
  ⟨by decide, by decide⟩

/-- ⚠⚠⚠ **AND THE `ladderLen` DIAGNOSIS IS RETRACTED, AS A NUMBER.**  §20 named the `//`-valued trip
    count as the hazard on this axis.  It is not: at `nA = 3, wExp = 1` the trip lengths over
    `m < 3` are `0, 1, 2` and BOTH the old (wrong) and the new (right) readout columns are computed
    from those same three numbers — the old ones as `3·Σ min(L,1) = 6` and `3·Σ L = 9`, the new as
    `2·Σ min(L,1) = 4` and `2·Σ max(L−1,0) = 2`.  A wrong trip count could not have left
    `cliffIdealRead = we + 2·Σ L` correct throughout, and it did. -/
theorem ladderLen_was_never_the_hazard :
    (List.range 3).map (fun m => ladderLenN 1 3 m 0) = [0, 1, 2]
      ∧ (∑ m ∈ Finset.range 3, cliffIdealReadN 1 3 m) = 9
      ∧ (∑ m ∈ Finset.range 3, tIdealReadN 1 3 m) = 4
      ∧ (∑ m ∈ Finset.range 3, rotIdealReadN 1 3 m) = 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! #### §21j″ THE `wMul` AXIS — the lookup-addition chain, isolated

⚠ ONE parameter moves (`wMul : 1 → 2`); `numMults = 1` throughout, so the readout ladder is
silent (`rot = 0` on both rails, both rows) and this pair sees ONLY the chain defect.  Before the
fix the Clifford column agreed at `wMul = 1` and the line was `8` SHORT at `wMul = 2`; after it,
both rows agree.

★ WHY `wMul` IS THE AXIS THAT EXPOSES IT: `w = wExp + wMul`, so `wMul : 1 → 2` moves `w` from `2`
to `3`, and `toffPP(halfHi(3)) = toffPP(2) = 1` is the FIRST non-zero release trip — at `w = 2` both
halves are `toffPP(1) = 0` and the `3 → 5` correction to `cliffPPRelease` multiplies zero. -/

def cxProgEnvWMone : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 1), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 64) ]

def cxProgEnvWMtwo : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 1), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 64) ]

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_wMul_one :
    Circ.cost? cxProgEnvWMone [] (elabAt cxGadgets [] 40 cxProgEnvWMone cxProgC)
      = some { t := 1148, toff := 164, cliff := 515, rot := 0, meas := 26 } := rfl

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_wMul_two :
    Circ.cost? cxProgEnvWMtwo [] (elabAt cxGadgets [] 40 cxProgEnvWMtwo cxProgC)
      = some { t := 1288, toff := 184, cliff := 663, rot := 0, meas := 46 } := rfl

/-- ★★★★ **THE CHAIN COLUMN AGREES ON BOTH ROWS OF THE `wMul` AXIS.**  `515` at `wMul = 1`,
    `663` at `wMul = 2` — matching `cainxu2026_prices_at_wMul_one` / `_two` exactly.

⚠⚠ ITS PREDECESSOR WAS `cainxu2026_chain_gap_opens_with_wMul`, whose second conjunct read
`… .cliff + 8 = 663` — i.e. the line was EIGHT SHORT of the circuit at `wMul = 2`.  That `+8` is
`4` lookup-additions (`m < 1`, `p < 2`, `k < 2`) × `2` Cliffords each, and the `2` is
`2·toffPP(halfHi(3)) = 2·toffPP(2)`, the `3 → 5` correction on `cliffPPRelease`.  Stated as an
equality now; the `+8` survives in `cliffPPRelease_costs_five_per_release_trip` below. -/
theorem cainxu2026_chain_column_agrees_on_the_wMul_axis :
    (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 1 1 1 2 2 1 0).cliff = 515
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 1 2 2 1 0).cliff = 663
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 1 1 1 2 2 1 0).rot = 0
      ∧ (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 1 2 2 1 0).rot = 0 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- ★ THE `+8`, DECOMPOSED — so the fix is not a number that happened to land.  `4` lookup-additions
    at this point, `2` extra Cliffords each, and the `2` is `2·toffPP(2)`.  ⚠ At `w = 2` (i.e.
    `wMul = 1`) BOTH halves are `toffPP(1) = 0`, which is exactly why that row never moved. -/
theorem cliffPPRelease_costs_five_per_release_trip :
    cliffPPReleaseN 1 = 2 ∧ cliffPPReleaseN 2 = 8
      ∧ (5 * toffPPN 2 + 2 + 1) - (3 * toffPPN 2 + 2 + 1) = 2
      ∧ 4 * ((5 * toffPPN (halfHiN 3) + halfHiN 3 + 1)
              - (3 * toffPPN (halfHiN 3) + halfHiN 3 + 1)) = 8 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **THE SECOND CZ HALF, EXERCISED ON PURPOSE — IT IS INVISIBLE AT `Tbar ≡ 0`.**
    `cliffUnlookup`'s `3*czUnlookup(…)` term contributes NOTHING at the all-zero table, which is
    where §20, §21h and every divergence table on this page were measured.  A verification run only
    at `Tbar ≡ 0` re-certifies that blindness instead of testing it, so the correction is exercised
    here at `Tbar ≡ 1` and `Tbar ≡ 3` as well.

★ At `(ww, w) = (1, 3)`: `halfLo(3) = 1`, `halfHi(3) = 2`, so `czMasked` sweeps `2^1 · 2^2 = 8`
    (mL, mH) pairs and counts set bits of `Tbar[…]`.  `Tbar ≡ 0` ⇒ `0` CZs; `Tbar ≡ 1` ⇒ `2`
    (bit 0 of each of the two `mL` rows); `Tbar ≡ 3` ⇒ `4`.  The Clifford column moves by `3` per
    CZ — `17 / 23 / 29` — where the old line moved by one, `15 / 17 / 19`. -/
theorem cliffUnlookup_charges_three_per_CZ :
    czUnlookupN (fun _ => 0) 1 3 0 = 0
      ∧ czUnlookupN (fun _ => 1) 1 3 0 = 2
      ∧ czUnlookupN (fun _ => 3) 1 3 0 = 4
      ∧ cliffUnlookupN (fun _ => 0) 1 3 0 = 17
      ∧ cliffUnlookupN (fun _ => 1) 1 3 0 = 23
      ∧ cliffUnlookupN (fun _ => 3) 1 3 0 = 29 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠ AND THE TWO GAPS ADDED: `3 × 8 = 24` was exactly the Clifford delta at the admissible point,
    where `numMults = 3` and `wMul = 2`.  Kept because it is the arithmetic that showed the two
    axes were ORTHOGONAL — one defect per axis, gaps composing by addition, not one defect seen
    twice. -/
theorem cainxu2026_the_two_gaps_added : (3 : Nat) * 8 = 24 := by decide

/-- ⚠⚠ `N = 3` CANNOT BE MADE ADMISSIBLE.  `ehRootEq(p,d,N) ∧ 1 < ehFactorLow(d,N)` says `N` has
    two factors both `> 1`; `3` has none.  ★ The sqrt-valued `ehFactorLow` is NOT reduced here —
    `decide` gets stuck on `Nat.sqrt` — so this states the arithmetic core, and the sweep over
    `d < 64` that closes the gap lives in `scripts/probes/ProbeCxAdmissiblePoint.lean`.  ⚠ That sweep is a
    MEASUREMENT, not a proof: `a-tally-is-not-a-text` applies to it exactly as §20 said of its own
    hand computation. -/
theorem three_has_no_nontrivial_factor_pair :
    ∀ p ∈ Finset.range 4, ∀ q ∈ Finset.range 4, p * q = 3 → p ≤ 1 ∨ q ≤ 1 := by decide

/-- …and `9` does, which is why the admissible point uses `N = 9` and `ehD = 3 + 3 = 6`. -/
theorem nine_has_a_nontrivial_factor_pair : (3 : Nat) * 3 = 9 ∧ (3 : Nat) + 3 = 6 := by decide


/-! ### §21k ★★★★★★ **THE ANTI-VACUITY CERTIFICATE THIS COLUMN NEVER HAD**  (2026-08-25)

⚠⚠⚠ THE OTHER 32 COLUMNS EACH SHIP A `*_column_is_satisfiable`; `cainxu2026` shipped none, and that
is not a bookkeeping omission — it is exactly how §21h read as CLOSED for hours while being welded at
a point that violates **FIVE conjuncts of the program's own `requires`** (§21i names three;
§21j found two more).  `specCostOK` is not conditioned on `requires`, so a weld at an inadmissible
point is a TRUE theorem about a point the artifact forbids, and `unsatisfiable-hypothesis-passes-
every-gate` is the failure mode it invites.

★ THIS SECTION CLOSES THAT.  The witness is §21j's admissible point, every `requires` conjunct is
evaluated NUMERICALLY below rather than asserted, and the resulting cost vector is NONZERO on all
five keys (`{ t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }` — in particular
`rot = 2 ≠ 0`, where §21h's point had `rot = 0` and §20 warned that reading was degenerate). -/

/-- `zoneStride(we, wm)`, the one `define` in `cxLayout` that §21b did not already need. -/
def zoneStrideN (we wm : Nat) : Nat :=
  2 * (we + wm) + 2 ^ halfLoN (we + wm) + 2 ^ halfHiN (we + wm)

/-- ⚠ `isqrt` at the ONE argument the admissible point needs.  `decide` cannot reduce `Nat.sqrt`
    (well-founded recursion), so the discriminant is settled as a lemma and the two `ehFactor*`
    values fall out by `norm_num`.  At `ehD = 6, N = 9` the discriminant is `36 − 36 = 0`, i.e. the
    admissible point sits exactly on the double root `p = q = 3` — which is why `N = 9` works and
    `N = 3` (`three_has_no_nontrivial_factor_pair`) cannot. -/
theorem ehDiscriminant_at_the_admissible_point : Nat.sqrt (6 * 6 - 4 * 9) = 0 := by norm_num

-- Migration 2026-09-04: the following theorem checks a historical transcription,
-- not the current parsed requires. Its old tSize equality omits wMul from the exponent.
-- The current parsed top rejects these values by Audit.TableLayout.cx_historical_witness_rejected.
/-- ★★★★★★ **EVERY CONJUNCT OF `spec cainxu2026`'s `requires`, AT THE ADMISSIBLE POINT, AS A
    NUMBER.**  Transcribed conjunct-for-conjunct from `CainXu2026.prog:315-333`, in the order
    written there, at

        bits=4 cm=2 N=Ninv=9 gSep=4 pieceLen=4 lgPiece=2 wExp=1 wMul=2 W=1
        numMults=3 numWinMul=2 tSize=2 nA=3  (ehM=3 ehL=0 ehD=6)  recSlots=120
        pBase=0 wBase=22 ancZone=44 addrZone=200 accBase=300 addBase=310
        expWire=320 recBase=330 ctrlWire=340 dim=4096

⚠ THE `define`-VALUED CONJUNCTS USE §21b's ℕ MODEL (`pieceCountN`, `regWidthN`, `measLaChainN`,
`zoneStrideN`), each of which a §21d lemma proves IS what the parsed body evaluates to — so this is
not a second transcription of the arithmetic, it is the same one the `resource` proof runs on.
★ The three that §21i proved FALSE at `cxProgEnv` are conjuncts 20, 21 and 22 here, and the two
§21j added are 28 (`1 < ehFactorLow`) and the fourth layout conjunct. -/
theorem cainxu2026_admissible_point_satisfies_its_requires :
    -- 1-5: the five positivity conjuncts
    (0 < 1) ∧ (0 < 2) ∧ (0 < 3) ∧ (0 < 2) ∧ (0 < 3)
    -- 6: nA % wExp = 0
    ∧ (3 % 1 = 0)
    -- 7-8: 0 < cm ∧ cm ≤ bits
    ∧ (0 < 2) ∧ (2 ≤ 4)
    -- 9-11: 0 < gSep ∧ 2 < pieceLen ∧ gSep ≤ pieceLen
    ∧ (0 < 4) ∧ (2 < 4) ∧ (4 ≤ 4)
    -- 12-13: 2^lgPiece ≤ pieceLen < 2·2^lgPiece
    ∧ (2 ^ 2 ≤ 4) ∧ (4 < 2 * 2 ^ 2)
    -- 14-17: N odd, N < 2^bits, N·Ninv ≡ 1, Ninv < 2^bits
    ∧ (9 % 2 = 1) ∧ (9 < 2 ^ 4) ∧ (9 * 9 % 2 ^ 4 = 1) ∧ (9 < 2 ^ 4)
    -- 18-19: tSize = 2^W ∧ 0 < W
    ∧ (2 = 2 ^ 1) ∧ (0 < 1)
    -- 20: numWinMul·wMul ≥ pieceCount(bits,gSep)·pieceLen   ⚠ FALSE at cxProgEnv
    ∧ (pieceCountN 4 4 * 4 ≤ 2 * 2)
    -- 21: numWinMul = ceilDiv(pieceCount·pieceLen, wMul)     ⚠ FALSE at cxProgEnv
    ∧ (2 = (pieceCountN 4 4 * 4 + 2 - 1) / 2)
    -- 22: recSlots = measLaChain + numMults·wExp + regWidth  ⚠ FALSE at cxProgEnv
    ∧ (120 = (measLaChainN 1 2 1 3 2 + 3 * 1) + regWidthN 4 4 4)
    -- 23-24: 2 ≤ ehM ∧ ehD < 2^ehM
    ∧ (2 ≤ 3) ∧ (6 < 2 ^ 3)
    -- 25-26: nA = ehL + ehM ∧ numMults·wExp − nA = ehL
    ∧ (3 = 0 + 3) ∧ (3 * 1 - 3 = 0)
    -- 27: 4N ≤ ehD²
    ∧ (4 * 9 ≤ 6 * 6)
    -- 28-30: the two ehRootEq roots and 1 < ehFactorLow  ⚠ FALSE at cxProgEnv (N = 3 is PRIME)
    ∧ ((6 + Nat.sqrt (6 * 6 - 4 * 9)) / 2 = 3) ∧ ((6 - Nat.sqrt (6 * 6 - 4 * 9)) / 2 = 3)
    ∧ (3 * 3 + 9 = 6 * 3) ∧ (1 < (3 : Nat))
    -- 31-39: cxLayout's nine conjuncts  ⚠ the FOURTH is FALSE at cxProgEnv (208 ≤ 100)
    ∧ (0 + regWidthN 4 4 4 ≤ 22) ∧ (22 + regWidthN 4 4 4 ≤ 44)
    ∧ (44 + regWidthN 4 4 4 ≤ 200) ∧ (200 + 2 * zoneStrideN 1 2 ≤ 300)
    ∧ (300 + 4 ≤ 310) ∧ (310 + 4 + 1 ≤ 320)
    ∧ (320 + 3 * 1 ≤ 330) ∧ (330 + 3 * 1 ≤ 340) ∧ (340 < 4096) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    by norm_num [ehDiscriminant_at_the_admissible_point],
    by norm_num [ehDiscriminant_at_the_admissible_point], by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- ★ AND THE SUB-COUNTS THE THREE `define`-VALUED CONJUNCTS REST ON, so they are not hearsay:
    one piece at `(bits, gSep) = (4, 4)`, a nine-wire runway register, a `108`-measurement lookup
    chain and a `12`-wire address zone stride. -/
theorem cainxu2026_admissible_point_subcounts :
    pieceCountN 4 4 = 1 ∧ regWidthN 4 4 4 = 9 ∧ measLaChainN 1 2 1 3 2 = 108
      ∧ zoneStrideN 1 2 = 12 ∧ measLookupAddN 3 1 = 9
      ∧ cxTopToffN 4 2 4 4 2 1 2 3 2 = 328 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`cainxu2026`'s COLUMN, WELDED AT AN ADMISSIBLE POINT WITH A NONZERO COST.**  This is
    the certificate the other 32 columns carry and this one never had.

⚠⚠ WHAT MAKES IT DIFFERENT FROM `cainxu2026_R_count_parsed_holds`, which is NOT superseded and is
kept: that weld is at `cxProgEnv`, where five `requires` conjuncts are FALSE
(`cainxu2026_point_violates_its_own_requires` + §21j) and where `rot = 0` because `nA = 1`,
`clifford` misses the release trips because `wMul = 1`, and the second CZ half is silenced by
`Tbar ≡ 0`.  THIS weld is at `cxProgEnvAdm`, where
`cainxu2026_admissible_point_satisfies_its_requires` evaluates every conjunct and all of them hold,
and where the priced vector is `{ t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }` —
nonzero on all five constrained keys, `rot` included.

★ THE `∃` IS STILL LOAD-BEARING: `cainxu2026_program_at_thirty_peels_refuses` shows the same shape
of subject is `none` at 30 peels, so a `∀`-shaped wrapper would have been satisfied by a program
that refuses to price. -/
theorem cainxu2026_column_is_satisfiable :
    SpecCost cxProgEnvAdm [] (elabAt cxGadgets [] 40 cxProgEnvAdm cxProgC) cxTopReq cxDefs 64
      (cxCtxTop 4096 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0 (fun _ => 0) (fun _ => 0)) := by
  refine Meaning.SpecCost.intro cainxu2026_prices_at_the_admissible_point ?_
  have h := cainxu2026_R_count_parsed 4096 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0
    (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [cxTopCost_at_the_admissible_point] at h

/-- ⚠ AND THE WITNESS IS NOT THE ZERO VECTOR ON ANY CONSTRAINED KEY.  `a-tally-is-not-a-text`: a
    column welded at a point where every key reads `0` would pass `specCostOK` and mean nothing. -/
theorem cainxu2026_admissible_cost_is_nonzero :
    0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).t
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).toff
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).cliff
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).rot
      ∧ 0 < (cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).meas :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end FormalRV.Audit.CainXu2026.ResourceProof

-- reparse-2026-08-29
