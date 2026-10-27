import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.MulSigma

/-!
# CainXu2026 resource proof: the whole-program column, its model

What the `cainxu2026` column was blocked on, measured: the program block is not in `cxGadgets`, so
the subject is the elaborated program `cxProgC`, which prices at forty peels and refuses at thirty
(`cainxu2026_program_prices_at_forty_peels`, `cainxu2026_program_at_thirty_peels_refuses`). Then
the start of the spec half: the generic `evalF` bridges (`evalF_pow_two_at`, `evalF_min_nat`,
`evalF_idx_nat`, `evalF_app{6,8,9}_unfold`), the ℕ model with one `def` per `define` in the
association the parse has, the `*_lookup` pins against `cxDefs`, and the `define` values at
arbitrary arguments.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` carries `ctxOf`; without it `cxCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ## §20 **THE WHOLE-PROGRAM COLUMN `cainxu2026` — WHAT IT IS BLOCKED ON, MEASURED**

THE SUBJECT IS NOT A `Circ.call`.  `cainxu2026` is a `program` block, so it is **ABSENT from
`cxGadgets`** (`scripts/probes/ProbeCxProgramReach.lean`: 61 gadgets, and the program is not one of them).
`prog_env` binds GADGETS only — the memory hook is
`measadder-is-a-program-block-so-its-row-is-unstatable`.  Here that does NOT block the row,
because `ProgramProof.lean` ALSO ships `prog_def cxProgC`, so the subject is
`elabAt cxGadgets aenv F env cxProgC` rather than `elabAt … (Circ.call "cainxu2026" …)`.  A future
agent must NOT reach for the `.call` shape: there is nothing to find.

AND THE CIRCUIT PRICES.  At `bits=3, cm=2, N=Ninv=3, gSep=4, pieceLen=5, lgPiece=2,
wExp=wMul=W=numMults=numWinMul=1, tSize=2, nA=1` and `aenv = []`, the whole program refuses at
30 peels and reads `{ t := 826, toff := 118, cliff := 361, rot := 0, meas := 20 }` at 40.
That is `§20a` below, and it is the machine-checked half.

THOSE NUMBERS MOVED at `00143407`: they were `910 / 130 / 349` before the coset-prep narrowing.
The program runs `cosetPrepFromZero` TWICE, each `−6` Toffoli and `−14` Clifford, so
`130 − 12 = 118` and `349 − 28 = 321`; `t` is `7·toffoli` here because the `Σ tIdealRead` term is
`0` at this point.

`clifford` MOVED AGAIN at S2 (2026-10-05): `cxPhaseFixup` applies its phase grid once, as
`maskedPhaseParity` (one record-parity-guarded `CZ` per cell, charged once), so each unlookup
charges `3·2^halfLo(w)·2^halfHi(w) = 12` Cliffords whatever `Tbar` holds; two unlookups here give
`321 + 24 = 345`.

AND AGAIN WITH THE DECODED LOOKUP (2026-10-11): `decodedQROMSegCoh` charges `9·(2^d − 1) + 2`
Cliffords besides the table bits, where the unary lookup it replaces charged `7·(2^d − 1)`:
`2^(d+1)` more per lookup, and nothing on the other four keys.  Two lookups at `d = 2` give
`345 + 16 = 361`.

**AND THE `resource` LINE READS THE SAME FIVE NUMBERS AT THAT POINT** — `t = 826`,
`toffoli = 118`, `clifford = 321` (`345` since S2, `361` with the decoded lookup), `rot = 0`,
`meas = 20`, computed key by key from
`toffCosetPrep` / `toffLaChain` / `cliffCosetPrep` / `cliffLaChain` / `measLaChain` /
`tIdealRead` / `rotIdealRead` / `cliffIdealRead`.  **THAT HALF IS A HAND COMPUTATION, NOT A
THEOREM** — `SExpr.evalF` is ℂ-valued and therefore `noncomputable`, so the line cannot be `#eval`'d
and `decide` cannot see it; it was reproduced independently outside Lean and is recorded here as a
SIGNAL, not as evidence.  `a-tally-is-not-a-text` applies: do not cite it as a proof.

⇒ **THE VERDICT FOR THE NEXT AGENT: `cainxu2026` IS BLOCKED ON BOOKKEEPING, NOT ON A DIVERGENCE.**
The line and the circuit agree on all five constrained keys at the point tested, so the remaining
work is symbolic pricing lemmas for the fourteen gadgets between `cxProgC` and the priced leaves,
NONE of which exists today at `cxGadgets`:

    cxModExp · cxMultiplication · cxMultiplyAdd · cxLaAt · cxLaRunwayAt · cxUnlookup ·
    cxPhaseFixup · decodedQROMSegCoh · powerProduct · powerProductRelease · maskedPhaseParity ·
    copyWindowTo · cxIQFT · cxIQFTRead

THREE OF THOSE ARE PRICED IN `Audit/GidneyEkera2021/ResourceProof.lean` (`copyWindowTo`,
`powerProduct`, `maskedPhaseParity`) — **but against `geGadgets`, a DIFFERENT `GadgetEnv`**, so they
are TEMPLATES and not lemmas that can be applied here.  Restating them at `cxGadgets` is three of
the fourteen.

TWO OF THE FOURTEEN ARE NOT MERE COMPOSITION AND SHOULD BE COSTED FIRST:
* `maskedPhaseParity` / `cxPhaseFixup` — until S2 (2026-10-05) the grid was the per-bit
  `maskedPhaseFlips`, whose cell cost read `Tbar[tOff + mL]`, so the `clifford` column was
  DATA-DEPENDENT and `aenv = []` (both rails reading `0`) was a DEGENERATE point.  The parity
  gadget's `cifPar` cell is charged once whatever the table holds, so neither rail reads `Tbar`
  now (`czUnlookup = 2^halfLo(w)·2^halfHi(w)`).
* `cxIQFTRead` — the inner ladder runs `(m·wExp // nA)·nA ≤ u < m·wExp + i`, so the `rot` trip count
  is `ladderLen(wExp, nA, m, i)`, a `//`-valued bound.  At the point tested it is `0` for every
  `(m, i)`, which is why `rot = 0` above; that too is degenerate and the symbolic column needs
  `evalF_fdiv_nat` at the ladder, not the numeral.
  **RETRACTED 2026-08-25 — THE `//`-VALUED TRIP COUNT WAS THE WRONG SUSPECT.**  This bullet is
  right that the point is degenerate and right that `evalF_fdiv_nat` is needed; it is WRONG in
  naming `ladderLen` as the HAZARD.  When the readout columns were later measured off the degenerate
  point they did diverge — but `ladderLen` was correct at every point, both rails compute the trip
  count with the SAME `ladderLen`, and `cliffIdealRead = wExp + 2·Σ L`, a pure function of that same
  count, AGREED on every row where `t` and `rot` diverged.  The defect was in the PER-TRIP PRICE
  (`3` where `crzCost` charges `2`, and the `d = 1` site double-billed under `rot` and `t`), and it
  was fixed in `CainXu2026.prog`.  See §21j and `ladderLen_was_never_the_hazard`. -/

/-! ### §20a THE MACHINE-CHECKED HALF — the program's own circuit, priced -/

/-- The point every number in §20 is measured at.  It binds `dim` and `recSlots` as well: the
    program's own `for … measure` tail reads `recSlots`-many record slots. -/
def cxProgEnv : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 1), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 100), ("addBase", 110)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 300), ("recBase", 310), ("ctrlWire", 320)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 64) ]

/-- THE PROGRAM IS NOT A GADGET.  This is the control that stops a future agent spending a
    session looking for `Circ.call "cainxu2026"`: `cxGadgets` does not contain it, and
    `prog_def cxProgC` is the only handle on the program's circuit. -/
theorem cainxu2026_is_not_a_gadget :
    GadgetEnv.find cxGadgets "cainxu2026" = none := rfl

set_option maxHeartbeats 4000000 in
/-- **THE WHOLE PROGRAM PRICES.**  Every `.call` in `cxProgC` — through `cxModExp`, the QROM,
    the unlookup and the inverse QFT — inlines at 40 peels and the cost walk returns a vector.  This
    is the evidence that the `cainxu2026` row is REACHABLE; what it is missing is the fourteen
    SYMBOLIC pricing lemmas §20 names, not a rule and not a circuit. -/
theorem cainxu2026_program_prices_at_forty_peels :
    Circ.cost? cxProgEnv []
      (elabAt cxGadgets [] 40 cxProgEnv cxProgC)
      = some { t := 826, toff := 118, cliff := 361, rot := 0, meas := 20 } := rfl

set_option maxHeartbeats 4000000 in
/-- …AND THE FUEL IS REAL: at 30 peels a `.call` still survives and the walk REFUSES.  A
    `∀`-shaped whole-program claim would have been satisfied by this `none`. -/
theorem cainxu2026_program_at_thirty_peels_refuses :
    Circ.cost? cxProgEnv []
      (elabAt cxGadgets [] 30 cxProgEnv cxProgC) = none := rfl


/-! ## §21 **THE WHOLE-PROGRAM COLUMN — §20's HAND COMPUTATION BECOMES A THEOREM**

WHAT §20 LEFT OPEN, PRECISELY.  §20a already proves the CIRCUIT half by `rfl`
(`cainxu2026_program_prices_at_forty_peels`).  What it did **not** have was the SPEC half: the
sentence *"and the `resource` line reads the same five numbers at that point"* was flagged there,
correctly, as **a hand computation, not a theorem** — `a-tally-is-not-a-text`.  This section
supplies it, and then welds the two.

AND THE SPEC HALF IS **NOT** PINNED TO THE POINT.  §21d states
`cainxu2026_R_count_parsed` at ARBITRARY `bits, cm, N, Ninv, gSep, pieceLen, lgPiece, wExp, wMul,
W, numMults, numWinMul, tSize, nA` **and at an ARBITRARY lookup table** `T` (no key reads `Tbar`
since S2) — the
`aenv = []` reading §20 warned was DEGENERATE is one instantiation of it, not the statement.  Only
the WELD is at a point, because only there does `Circ.cost?` return a vector.

**SO THE HONEST HEADLINE IS: the whole-program column is CLOSED AT ONE POINT, not for all
parameters.**  That is strictly weaker than the 31 gadget columns above, every one of which is
`∀`-quantified in its gadget's own arguments.  The gap is exactly §20's list of fourteen missing
SYMBOLIC pricing lemmas: nothing here prices `cxModExp`, `cxLaAt`, `cxUnlookup`, … at a symbolic
`n`, and this section does not pretend to.  What has moved is that the SPEC side of the whole
program is now general and machine-checked, so the remaining work is entirely on the CIRCUIT side.

AND THE POINT IS NOT ADMISSIBLE.  §21f measures `cainxu2026`'s own `requires` at `cxProgEnv` and
finds THREE conjuncts FALSE (`numWinMul·wMul ≥ pieceCount·pieceLen`, the `numWinMul = ceilDiv(…)`
equation, and the `recSlots` equation).  `specCostOK` is not conditioned on `requires`, so the
column is a true and non-trivial claim there — but it is NOT the anti-vacuity certificate the other
31 columns ship, and it must not be read as one.  §21f states the refutation rather than hiding it.

## WHAT IS REUSED, AND WHAT IS NEW

`QParamEval`'s `evalF_{add,mul,sub,fdiv,mod,sum,pow_two_var,bit}_nat` do all the walking; §12a/§15f/
§18d/§19d's `evalF_app{1,2,3,4,5}_unfold` do the peeling.  New here: `evalF_app{6,8,9}_unfold` (the
`define`s in this chain take up to NINE parameters), `evalF_min_nat` (`tIdealRead` is the file's
first `SExpr.min`), `evalF_pow_two_at` (`2^halfLo(w)` — an exponent that is a `define` CALL, not a
`.var`) and `evalF_idx_nat` (the ARRAY read `T[…]` / `Tbar[…]`).  Those four are GENERIC facts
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

/-- **`min` AT TWO ℕ-VALUED ARGUMENTS.**  `SExpr.min` compares REAL PARTS, so the bridge is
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

/-- **`max(A − 1, 0)` IS ℕ-MONUS — AND THE `max` IS WHAT MAKES IT SO.**  Without the `max` the
    two sides genuinely disagree at `A = 0` (ℂ gives `−1`, ℕ gives `0`), so `evalF_sub_nat` is the
    WRONG bridge for `rotIdealRead` and would need a `1 ≤ L` side condition the block's `requires`
    does not supply.  With the `max` they agree at EVERY `A` and nothing is assumed.
    A restatement at `cxDefs` of `Audit/GidneyEkera2021/ResourceProof.lean` §18a's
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

/-- **THE ARRAY READ.**  `T[E]` / `Tbar[E]` at a ctx whose `arrs` binds the name to a ℕ-valued
    table.  This is what makes §21's `clifford` column general in the lookup DATA rather than
    true only where the table is all-zero. -/
theorem evalF_idx_nat (F : Nat) (c : Ctx) (nm : String) (E : SExpr) (f : ℕ → ℕ) (iv : Nat)
    (harr : c.lookupArr nm = fun i => ((f i : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs F c E = ((iv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs F c (.idx nm E) = ((f iv : ℕ) : ℂ) := by
  rw [evalF_idx_any, hE, harr]
  simp [toN, toI_natCast]

/-- Look a name up PAST one `Σ` binder. -/
theorem look_under (c : Ctx) (v s : String) (w z : ℂ)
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

These are not a second semantics: each is the ℕ value a §21c lemma PROVES the parsed `SExpr`
reads to.  They are written left-associated exactly as the parser builds the tree, so the
`evalF_add_nat` chain lands on them syntactically. -/

def halfLoN (w : Nat) : Nat := w / 2
def halfHiN (w : Nat) : Nat := w - w / 2
def toffPPN (k : Nat) : Nat := 2 ^ k - k - 1
def cliffPPN (k : Nat) : Nat := k + 1
/-- `5`, NOT `3` — the release cell is `H ⨾ measure ⨾ when(CZ ⨾ X)` and `CZ` is THREE Cliffords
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

/-- the decoded lookup's Cliffords (`decodedQROMSegCoh`, 2026-10-11): two `CX` on the control
    flag, `2^d − 1` per copy fan and its inverse, `2^d − 1` in the levels, `6·(2^d − 1)` in the
    measured unlevels, and one `CX` per set table bit -/
def cliffDecQROMN (tf : ℕ → ℕ) (d ww base tOff : Nat) : Nat :=
  9 * (2 ^ d - 1) + 2
    + ∑ a ∈ Finset.range (2 ^ d), ∑ j ∈ Finset.range ww,
        (if (tf (tOff + base + a)).testBit j then 1 else 0)

/-- the phase grid's `CZ` count: one parity-guarded `CZ` per cell, no table (S2) -/
def czUnlookupN (w : Nat) : Nat := 2 ^ halfLoN w * 2 ^ halfHiN w

/-- THE `3 *` ON `czUnlookupN` IS THE SECOND HALF OF THE 2026-08-25 CZ CORRECTION.  It was
    **LATENT AT `Tbar ≡ 0`** while the grid read the table — exactly where §20/§21h took their
    measurements.  Since S2 the grid is table-free, so the term is charged at every point.
    `czUnlookup` counts CZ GATES; the Clifford column must charge `crzCost 0 = 3` for each. -/
def cliffUnlookupN (ww w : Nat) : Nat :=
  ((((2 * ww + cliffPPN (halfLoN w)) + cliffPPN (halfHiN w)) + cliffPPReleaseN (halfLoN w))
      + cliffPPReleaseN (halfHiN w)) + 3 * czUnlookupN w

def cliffLookupAddN (tf : ℕ → ℕ) (w ww b sep plen tOff : Nat) : Nat :=
  (cliffDecQROMN tf w ww 0 tOff + pieceCountN b sep * (6 * plen - 7))
    + cliffUnlookupN ww w

def cliffLaChainN (tf : ℕ → ℕ) (we wm ww b sep plen nm nwm ts : Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ p ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    ((2 * we + 2 * wm)
      + cliffLookupAddN tf (we + wm) ww b sep plen (((2 * m + p) * nwm + k) * ts))

def measUnlookupN (ww w : Nat) : Nat :=
  (ww + measPPReleaseN (halfLoN w)) + measPPReleaseN (halfHiN w)

def measLookupAddN (w ww : Nat) : Nat := qromN w + measUnlookupN ww w

def measLaChainN (we wm ww nm nwm : Nat) : Nat := 2 * nm * nwm * measLookupAddN (we + wm) ww

def regWidthN (b sep plen : Nat) : Nat := pieceCountN b sep * (2 * plen + 1)

def ladderLenN (we na m i : Nat) : Nat := (m * we + i) - (m * we / na) * na

/-! THE TWO READOUT COLUMNS MOVED AT 2026-08-25, THE TRIP COUNT DID NOT.  `cxIQFTRead`'s inner
trip `k` sits at `u = lo + k`, so its `Rz` index is `d = L − k` with `L = ladderLen(we, na, m, i)`:
the indices enumerate `L, L−1, …, 1` and **NEVER `0`**.  `crzCost` splits them in exactly one place —
`crzCost 1 = { t := 2, cliff := 2 }`, `crzCost (j+2) = { rot := 2, cliff := 2 }` — so per inner loop
`t = 2·min(L,1)`, `rot = 2·max(L−1,0)`, `cliff = 2·L`.

* `tIdealReadN`'s multiplier was `3`, transcribed from `GRAMMAR.md` §9.4's THREE-rotation ruling
  for a `ctrl Rz`; the frozen COST MODEL charges `2` (the filed defect
  `crzCost-undercounts-by-one-rotation`), and a `resource` line is an obligation about `Circ.cost?`.
* `rotIdealReadN` was `3 * Σ L`, which billed the `d = 1` site as a rotation — but `rzCost 2` files
  it under `t`, where `tIdealRead` ALSO charged it.  That half is wrong under BOTH cost models.
  ℕ-monus `L - 1` is the `max(L − 1, 0)` the parsed body writes; the `max` is load-bearing, since
  `L = 0` genuinely happens (at `i = 0` with `m·we % na = 0`).
* `cliffIdealReadN` is UNCHANGED — the Clifford column was right all along. -/

def tIdealReadN (we na m : Nat) : Nat := 2 * ∑ i ∈ Finset.range we, min (ladderLenN we na m i) 1
def rotIdealReadN (we na m : Nat) : Nat := 2 * ∑ i ∈ Finset.range we, (ladderLenN we na m i - 1)
def cliffIdealReadN (we na m : Nat) : Nat := we + 2 * ∑ i ∈ Finset.range we, ladderLenN we na m i

/-- `k + 1 ≤ 2^k` — the ONE arithmetic fact `toffPP`'s two ℕ subtractions need, at every `k`.
    Without it `2^k − k − 1` in ℕ and in ℂ are different functions. -/
theorem toffPP_guard (k : Nat) : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self

/-! ### §21c THE `*_lookup` PINS — `rfl` AGAINST `cxDefs`

One per `define` this section depends on.  `a-pin-on-a-call-cannot-witness-its-callee`: an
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

theorem cliffDecQROM_lookup :
    cxDefs.find? (fun p => p.1 == "cliffDecQROM")
      = some ("cliffDecQROM", ⟨["d", "ww", "base", "tOff"], [], SExpr.add
            (.add (.mul (.lit 9) (.sub (.pow (.lit 2) (.var "d")) (.lit 1))) (.lit 2))
            (.sum "a" (.pow (.lit 2) (.var "d"))
              (.sum "j" (.var "ww")
                (.app "bit"
                  [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")),
                   .var "j"])))⟩) := rfl

theorem czUnlookup_lookup :
    cxDefs.find? (fun p => p.1 == "czUnlookup")
      = some ("czUnlookup", ⟨["ww", "w", "tOff"], [],
            SExpr.mul (.pow (.lit 2) (.app "halfLo" [.var "w"]))
              (.pow (.lit 2) (.app "halfHi" [.var "w"]))⟩) := rfl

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
            (.add (.app "cliffDecQROM" [.var "w", .var "ww", .lit 0, .var "tOff"])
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

/-- THE `max` IS PART OF THE PIN.  The parsed body is `2*(Σ i < we . max(ladderLen(…) − 1, 0))`;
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

THE FUEL OFFSET IS THE `define`'s CALL DEPTH, and it is not decoration: `evalF`'s `.app` arm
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

/-- BOTH ℕ subtractions in `2^k − k − 1` are guarded by `toffPP_guard`; in ℂ they are not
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

/-- ONE PROOF, TWO `define`s: `toffQROM` and `measQROM` have the SAME body `2^d − 1` — the
    decoded lookup's level `j` emits `2^j` Toffolis and its unlevel measures `2^j` flags, `j < d`. -/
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

end FormalRV.Audit.CainXu2026.ResourceProof
