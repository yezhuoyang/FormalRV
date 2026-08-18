/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.TwoPass
  ═════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **STEP 9 — the two-pass multiplication's REGISTER TRADE, as a theorem.**

  ## What the paper does, and what the circuit does instead

  `main.tex:519-521` writes the modular multiplication as

      w += p·k (mod N) ;  p += w·(−k⁻¹) (mod N) ;  swap(w, p)

  A `swap` is a relabelling, so a STATIC circuit cannot perform it.  `gMultiplicationRwLoaded`
  (`GE2021Paper.lean:366-379`) instead runs `gMultiplyAddRwLoaded` twice at `pass = 0` and `pass = 1`,
  and each pass chooses its source and target by the PARITY of `m + pass`
  (`GE2021Paper.lean:361`):

      source = pBase + ((m + pass) % 2)·(wBase − pBase)
      target = pBase + ((m + pass + 1) % 2)·(wBase − pBase)

  ## ★★★ Why this is the whole difficulty of Step 9

  The handoff states it as a constraint on the STATEMENT, not on the proof:

  > **Pass 1's target holds `p`, which is non-zero — a zero-accumulator statement is UNINSTANTIABLE
  > there.**  Generalise the statement; do NOT insert a zeroing stage (that would edit the frozen
  > program, which is forbidden).

  §2 below proves why: **pass 1's TARGET is pass 0's SOURCE.**  Pass 0 reads `p` and writes `w`; pass 1
  reads `w` and writes `p`.  So at pass 1 the target register holds the running product, and any
  theorem of the form "the target ends holding `x`" — anything with a zero-target hypothesis — has no
  instance.  The accumulation must be stated on the INCREMENT.

  That is exactly the shape `Contract.CircIR.denote_two_pass_accumulates` provides, and
  `two_pass_zero_accumulator_is_contradictory` records the impossibility generically.  It is also the
  same correction `Fold/Functional.mulAddFold_accumulates_inv` made for the window fold after the
  ∀-state version was found degenerate — **the second time in this development that an absolute-value
  accumulation hypothesis turned out to be satisfiable only where the value happened to hold.**

  ## Scope

  §1–§3 are about the INDEX EXPRESSIONS and the term structure: which register each pass reads and
  writes, that the two really trade, and that the trade is non-trivial (the registers are distinct).
  The per-pass VALUE theorem is Step 8's `windowE_value_at` composed over `k`, and is not re-derived
  here.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Preservation
-- §11g's bounded loop rule.
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Workspace
-- §11c reuses `pos_lt_addrBase` rather than re-deciding the word positions (SYNTAX tier, downward).
import FormalRV.Shor.ProgramAdapters.GE2021.RunwayChain.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Functional
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpPerWindow
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation
open FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant (WindowInv)
open FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional (mulAddFold_accumulates_inv)
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies (mulAddFold)
open FormalRV.Shor.ProgramAdapters.GE2021FoldWorkspaceAt (windowBody)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE (qromXE)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate (rwEnvOf)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous (contiguousDecode)
open FormalRV.BQAlgo (decodeReg decodeReg_congr cuccaroAdder)
open FormalRV.Descent.CallInv (eval_cons_notFree)
open FormalRV.Shor.ProgramAdapters.Equiv (Represents)
open FormalRV.Shor.ProgramAdapters.CircGateBridge (applyNat_eq_of_toGate_eq)
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
  (copyWindowTo copyWindowTo_loads copyWindowTo_involutive)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (SegCfg SegPre SegLayoutOK)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional (LaPre rwAddIdx)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (pieceCount rwAccBase rwAddBase relocContigDecode)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase)
open FormalRV.Shor.RunwayWindowed.RunwayLayout (runwayAddendIdx)
-- §11c's geometry vocabulary: the workspace bounds, the word-position family, and the LIBRARY bridge
-- between the two spellings of a word position.
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt (ppTop ppAddrTop ppBlockLo)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddWorkspace (wAt_eq_posSeg)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. THE TWO REGISTER SELECTORS, as the program writes them

`Nat`-level, because the parity arithmetic is what carries the content; the `GExpr` forms are anchored
to the program in §3. -/

/-- The register a pass READS: `p` when `m + pass` is even, `w` when it is odd. -/
def srcBase (pBase wBase m pass : Nat) : Nat :=
  pBase + ((m + pass) % 2) * (wBase - pBase)

/-- The register a pass WRITES — the other one. -/
def tgtBase (pBase wBase m pass : Nat) : Nat :=
  pBase + ((m + pass + 1) % 2) * (wBase - pBase)

/-! ## §2. ★★★ THE TRADE -/

/-- **★★★ PASS 1 READS WHAT PASS 0 WROTE.**  Immediate — the two expressions are literally the same
parity. -/
theorem pass1_src_is_pass0_tgt (pBase wBase m : Nat) :
    srcBase pBase wBase m 1 = tgtBase pBase wBase m 0 := rfl

/-- **★★★ …AND PASS 1 WRITES WHAT PASS 0 READ.**  This one needs `(m + 2) % 2 = m % 2`, which is why
the trade is a theorem rather than a `rfl`: the parities coincide only modulo 2. -/
theorem pass1_tgt_is_pass0_src (pBase wBase m : Nat) :
    tgtBase pBase wBase m 1 = srcBase pBase wBase m 0 := by
  show pBase + ((m + 1 + 1) % 2) * (wBase - pBase)
      = pBase + ((m + 0) % 2) * (wBase - pBase)
  have h : (m + 1 + 1) % 2 = (m + 0) % 2 := by omega
  rw [h]

/-- **★★★ THE REGISTERS TRADE.**  Both directions, at every exponent window `m` and every layout. -/
theorem two_pass_trades_registers (pBase wBase m : Nat) :
    srcBase pBase wBase m 1 = tgtBase pBase wBase m 0
    ∧ tgtBase pBase wBase m 1 = srcBase pBase wBase m 0 :=
  ⟨pass1_src_is_pass0_tgt pBase wBase m, pass1_tgt_is_pass0_src pBase wBase m⟩

/-- **★★★ AND THIS IS WHY A ZERO-TARGET STATEMENT HAS NO INSTANCE.**

Pass 1's target IS pass 0's source.  Pass 0 reads that register — it holds the incoming product `p` —
so requiring it to be zero on entry to pass 1 is requiring the multiplication's input to be zero.
`Contract.CircIR.two_pass_zero_accumulator_is_contradictory` is the generic form; this is the
GE2021-specific reason it applies. -/
theorem pass1_target_holds_the_running_product (pBase wBase m : Nat) :
    tgtBase pBase wBase m 1 = srcBase pBase wBase m 0 :=
  pass1_tgt_is_pass0_src pBase wBase m

/-! ## §3. ★★ THE TRADE IS NON-TRIVIAL, AND IT IS THE SHIPPED ONE

A "trade" between a register and itself would satisfy §2 vacuously.  `fullEnvG` puts the product
register at `pBase = 0` and the workspace at `wBase = 20`, each `pieceCount·(2·pieceLen+1) = 18` wires
wide — so they are disjoint, and the trade moves a real distance. -/

/-- The shipped product- and workspace-register bases, read out of the program's own environment. -/
def shipPBase : Nat := (GExpr.var "pBase").eval shipEnv []
def shipWBase : Nat := (GExpr.var "wBase").eval shipEnv []

/-- ★★ **The two registers are DISTINCT at the shipped layout**, so §2 is a real trade.  `0` and `20`,
each `18` wires wide — adjacent with a two-wire gap, and the accumulator that Step 8 frames is the
`pBase` one. -/
theorem shipped_registers_distinct :
    shipPBase = 0 ∧ shipWBase = 20 ∧ shipPBase ≠ shipWBase := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★ **The trade actually swaps them**, at both parities of `m` — so neither pass is a no-op and the
two exponent-window parities are genuinely different circuits. -/
theorem shipped_trade_swaps :
    (srcBase shipPBase shipWBase 0 0 = shipPBase ∧ tgtBase shipPBase shipWBase 0 0 = shipWBase)
    ∧ (srcBase shipPBase shipWBase 0 1 = shipWBase ∧ tgtBase shipPBase shipWBase 0 1 = shipPBase)
    ∧ (srcBase shipPBase shipWBase 1 0 = shipWBase ∧ tgtBase shipPBase shipWBase 1 0 = shipPBase) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- ⚠★ **A degenerate layout would make §2 vacuous.**  At `pBase = wBase` the selector collapses —
both passes read and write the same wire, and every statement in §2 holds trivially.  Recorded because
`srcBase`/`tgtBase` are `Nat`-level and nothing in their types rules it out. -/
theorem trade_is_vacuous_at_equal_bases (pB m pass : Nat) :
    srcBase pB pB m pass = tgtBase pB pB m pass := by
  show pB + ((m + pass) % 2) * (pB - pB) = pB + ((m + pass + 1) % 2) * (pB - pB)
  simp


/-! ## §4. ★★★★★ ONE PASS ACCUMULATES — the invariant half, DISCHARGED

⚠⚠★★★ **SCOPE, CORRECTED BY A SKEPTIC PASS — read before citing.**

This section is about the **UNLOADED** window body, `windowBody = qromXE ⨾ rwAdder ⨾ unlkAt`, which is
the inlined `gLaRunwayAt` (`GE2021Paper.lean:143-159`).  The SHIPPED pass body is `gLaRwAtLoaded`
(`:339-347`), which is **five** factors:

    copyWindowTo(wExp) ⨾ copyWindowTo(wMul, srcBase) ⨾ gLaRunwayAt(…, tgtBase) ⨾
    copyWindowTo(wMul, srcBase) ⨾ copyWindowTo(wExp)

The four `copyWindowTo` address load/unload stages are **NOT covered here**, and they are the only place
`srcBase` occurs — `windowBody` has no `srcBase`/`tgtBase`/`addrZone` parameter at all.  So §1–§3 (the
register trade, which lives entirely in `gLaRwAtLoaded`'s ARGUMENT LIST) and §4 are about **different
terms**, and §4 cannot yet be composed over the two passes: nothing ties its `q` to
`tgtBase pBase wBase m pass`.

⚠ Two further gaps the same pass found, both real:

* **Empty-range vacuity.** §4 fixes the env to `rwEnvOf bits gSep (gSep+1) q`, which binds only
  `bits/gSep/pieceLen/q`.  `"numWin"`, `"W"` and `"ctrl"` are UNBOUND there, and `GExpr.eval`'s
  `.getD 0` makes them `0` — so instantiating §4 at the program's own `.var "numWin"` gives a fold over
  an empty range and the conclusion collapses to `dec = dec + 0`.  §4b records it.
* **The shipped witnesses do not fit.** `shipped_WindowArgs`/`shipped_WindowGeom` are at `j = 0`,
  `q = 0`, `addrBase = 19` — the `gLaRwAt` family.  The LOADED chain uses `addrZone = 40` and
  `q ∈ {0, 20}`, and at `q = 20` `WindowGeom.iter_lt` would demand `20 < 19`.  §4 needs ∀-`k` witnesses
  at the loaded numbers, and none exist.

What §4 DOES establish stands: for the unloaded window body, the fold rule's invariant obligation is
discharged.  That is worth having — it is the first use of the rule at the real invariant — but it is
not yet a statement about `gMultiplicationRwLoaded`.

One pass of `gMultiplyAddRw` (unloaded) is `forRange "k" 0 numWin (…)` — i.e. `mulAddFold` over the
source's `numWin` inner windows.  So the rule that governs it is
`Fold/Functional.mulAddFold_accumulates_inv`, whose two obligations are

* `hpres` — every window re-establishes the invariant for the next one, and
* `hstep` — every window raises the accumulator's decode by its own `word k`.

★★★ **`hpres` is now `windowBody_preserves_WindowInv`.**  That is the payoff of Step 8: the fold rule
has existed since early in this development and could not be instantiated at the GE2021 invariant,
because there was no theorem taking a `WindowInv`.  §21 supplied one, the `henv` weakening (D4) put the
two columns at the same environment, and this is where both cash out.

⚠ `hstep` remains a NAMED HYPOTHESIS — it is `Fold/FunctionalAt.windowE_value_at` composed at the
fold's environment, and threading its own obligation list (`hcfg`, `LaPre`, `hno`, `haug_lt`,
`haug_ne`) ∀-`k` is a separate bundle.  **The invariant half is discharged; the value half is one named
obligation.**  Saying which is which is the point of the shape. -/

/-- **★★★★★ One scaled addition accumulates, carrying `WindowInv` across its `numWin` windows.**

`hpres` discharged from Step 8; `hstep` named. -/
theorem onePass_accumulates_of_windowInv
    (bits gSep q W d numWin pcg m dd accTop ppTop ctrl base : Nat)
    (aenv : ArrEnv) (numWinE : GExpr) (posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (ctrlE : GExpr) (pos : Nat → Nat) (addrBase ancBase : Nat → Nat)
    (addrVal : Nat → Nat → Bool) (word : Nat → Nat)
    (D : WindowDict W pcg gSep q accTop pos bits (gSep + 1))
    (HA : ∀ k, WindowArgs (0 + k) bits gSep q wE addrBaseE ancBaseE tOffE ppLowE ppHighE ctrlE)
    (HG : ∀ k, WindowGeom (0 + k) bits gSep q W d numWin pcg m dd aenv posBase posStride segLen
      segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE
      ppHighE ctrlE base ctrl pos addrBase ancBase)
    (hstep : ∀ (t : DState) (k : Nat),
      WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal t →
      relocContigDecode (gSep + 1) q (pcg / gSep)
          (Circ.denote (("k", (0 : Nat) + k) :: rwEnvOf bits gSep (gSep + 1) q) aenv
            (windowBody
              (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
              WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) t).1
        = relocContigDecode (gSep + 1) q (pcg / gSep) t.1 + word k) :
    ∀ (s : DState),
      WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal s →
      relocContigDecode (gSep + 1) q (pcg / gSep)
          (Circ.denote (rwEnvOf bits gSep (gSep + 1) q) aenv
            (mulAddFold numWinE
              (windowBody
                (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
                WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)) s).1
        = relocContigDecode (gSep + 1) q (pcg / gSep) s.1
          + (((List.range (numWinE.eval (rwEnvOf bits gSep (gSep + 1) q) aenv)).map word).sum) :=
  mulAddFold_accumulates_inv (rwEnvOf bits gSep (gSep + 1) q) aenv numWinE _ gSep (pcg / gSep) q
    word (WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal)
    (fun t k ht => windowBody_preserves_WindowInv (0 + k) bits gSep q W d numWin pcg m dd accTop
      ppTop ctrl base aenv posBase posStride segLen segStride WE posBaseE posStrideE segLenE
      segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE ctrlE pos addrBase ancBase addrVal D
      (HA k) (HG k) t ht)
    hstep


/-- **★★★★★ THE BOUNDED PASS RULE — the one that is actually instantiable.**

Two changes from §4, both forced by the shipped layout rather than by taste:

1. **`HA`/`HG`/`hstep` are required only at `k < numWin`.**  §4's ∀-`k` form cannot be satisfied at the
   loaded layout: `ld_ctrl_frame_fails_at_window_71` shows the sub-tree control IS window 71's high
   power-product base, so `WindowGeom` is false there.  `numWin = 2`, so the fold never reaches it.
2. **The running window is `k`.**  §4 carries a FIXED `m` while quantifying the geometry over `k`; the
   geometry's `m` is the window whose ancillas the read CLEARS, which is the window being executed.  So
   `m := 0 + k`, which is also the shape `ldWindowGeom` supplies.

⇒ This is the rung the value ladder stopped at.  ⚠ **CORRECTED 2026-07-30:** an earlier version of
this line said "With `PassValue.ldWindow_adds` as `hstep`, one multiply-add pass of the loaded chain
accumulates the sum of its per-window table entries."  `ldWindow_adds` is NOT in `hstep`'s shape (its
increment reads the state; its seven hypotheses are not implied by `WindowInv`) and is applied
nowhere.  Worse, `hstep` as stated admits states with a full accumulator, where the adder's own
no-overflow precondition fails — `Fold/Witness` §7 proves both halves.  What this rule gives is the
fold COMPOSITION; the per-window arithmetic is open. -/
theorem onePass_accumulates_of_windowInv_lt
    (bits gSep q W d numWin pcg dd accTop ppTop ctrl base : Nat)
    (aenv : ArrEnv) (numWinE : GExpr) (posBase posStride segLen segStride : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE : GExpr)
    (ctrlE : GExpr) (pos : Nat → Nat) (addrBase ancBase : Nat → Nat)
    (addrVal : Nat → Nat → Bool) (word : Nat → Nat)
    (D : WindowDict W pcg gSep q accTop pos bits (gSep + 1))
    (HA : ∀ k, k < numWinE.eval (rwEnvOf bits gSep (gSep + 1) q) aenv →
      WindowArgs (0 + k) bits gSep q wE addrBaseE ancBaseE tOffE ppLowE ppHighE ctrlE)
    (HG : ∀ k, k < numWinE.eval (rwEnvOf bits gSep (gSep + 1) q) aenv →
      WindowGeom (0 + k) bits gSep q W d numWin pcg (0 + k) dd aenv posBase posStride segLen
        segStride WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ancBaseE tOffE ppLowE
        ppHighE ctrlE base ctrl pos addrBase ancBase)
    (hstep : ∀ (t : DState) (k : Nat),
      k < numWinE.eval (rwEnvOf bits gSep (gSep + 1) q) aenv →
      WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal t →
      relocContigDecode (gSep + 1) q (pcg / gSep)
          (Circ.denote (("k", (0 : Nat) + k) :: rwEnvOf bits gSep (gSep + 1) q) aenv
            (windowBody
              (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
              WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) t).1
        = relocContigDecode (gSep + 1) q (pcg / gSep) t.1 + word k) :
    ∀ (s : DState),
      WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal s →
      relocContigDecode (gSep + 1) q (pcg / gSep)
          (Circ.denote (rwEnvOf bits gSep (gSep + 1) q) aenv
            (mulAddFold numWinE
              (windowBody
                (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE dd ctrlE base)
                WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)) s).1
        = relocContigDecode (gSep + 1) q (pcg / gSep) s.1
          + (((List.range (numWinE.eval (rwEnvOf bits gSep (gSep + 1) q) aenv)).map word).sum) :=
  GE2021FoldFunctional.mulAddFold_accumulates_inv_lt (rwEnvOf bits gSep (gSep + 1) q) aenv numWinE _
    gSep (pcg / gSep) q word
    (WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal)
    (fun t k hk ht => windowBody_preserves_WindowInv (0 + k) bits gSep q W d numWin pcg (0 + k) dd
      accTop ppTop ctrl base aenv posBase posStride segLen segStride WE posBaseE posStrideE segLenE
      segStrideE wE addrBaseE ancBaseE tOffE ppLowE ppHighE ctrlE pos addrBase ancBase addrVal D
      (HA k hk) (HG k hk) t ht)
    (fun t k hk ht => hstep t k hk ht)

/-! ### §4b. ⚠★★ THE EMPTY-RANGE CONTROL

`rwEnvOf` binds four names.  The fold's loop bound, the word width and the control wire are not among
them, so at the program's own expressions they all evaluate to `0` via `GExpr.eval`'s `.getD 0`.  A
caller who instantiates §4 at `.var "numWin"` gets a theorem about a fold that runs zero times.

Recorded as a theorem because the repo's `silent-default-lookup` hazard has produced a degenerate
result before, and §4 shipped without a guard against it. -/

/-- ⚠★★ **`numWin`, `W` and `ctrl` are UNBOUND in `rwEnvOf` and therefore read as `0`.**  So §4 must be
instantiated with `numWinE` bound — or with an explicit `0 < numWinE.eval …` hypothesis. -/
theorem rwEnvOf_leaves_numWin_unbound :
    (GExpr.var "numWin").eval (rwEnvOf 6 3 4 0) [] = 0
    ∧ (GExpr.var "W").eval (rwEnvOf 6 3 4 0) [] = 0
    ∧ (GExpr.var "ctrl").eval (rwEnvOf 6 3 4 0) [] = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★ …and the four names it DOES bind, for contrast — so the control is about scope, not about
`GExpr.eval` being broken. -/
theorem rwEnvOf_binds_its_four :
    (GExpr.var "bits").eval (rwEnvOf 6 3 4 0) [] = 6
    ∧ (GExpr.var "gSep").eval (rwEnvOf 6 3 4 0) [] = 3
    ∧ (GExpr.var "pieceLen").eval (rwEnvOf 6 3 4 0) [] = 4
    ∧ (GExpr.var "q").eval (rwEnvOf 6 3 4 0) [] = 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §5. ★★★★★ WHY `addr_pinned` EXISTS — the increment is a function of the WINDOW INDEX ALONE

`Fold/Invariant.lean`'s header opens by stating the reason the bundle carries an invariant at all:

> `mulAddFold_accumulates_inv` needs its per-window increment to be a function of the WINDOW INDEX
> alone.  The increment is `T[tOff + base + addr]`, and `addr` is read out of the STATE
> (`SegCfg.addr`).  So the fold must carry, as an invariant, everything that makes the read produce the
> same number at window `n` no matter which windows ran before it.

That sentence has been the justification for `addr_pinned` since the bundle was written, and it was
never proved.  §5 proves it.

★★★ The content is `decodeReg_congr` (`Arithmetic/Adder/ContiguousTransport.lean:149`): **`decodeReg`
depends only on the read-out VALUES.**  So `addr_pinned` — which pins those values to `addrVal n` —
makes `SegCfg.addr` equal to a number computed from `addrVal n` with no reference to the state at all.
The increment `c.tab (c.base + c.addr)` is then a function of `n`, which is precisely what `hstep`'s
`word : Nat → Nat` demands.

This closes the conceptual loop of Steps 8–9: the invariant is not hygiene, and it is not a frame for
its own sake.  It exists so that a state-dependent quantity becomes state-independent, and that is now
a theorem rather than a paragraph. -/

/-- **★★★★★ `addr_pinned` MAKES THE ADDRESS STATE-INDEPENDENT.**

The left side reads window `n`'s address register out of the state; the right side computes the same
number from `addrVal n` alone.  One citation of `decodeReg_congr`. -/
theorem addr_is_window_determined (d numWin n : Nat) (hn : n < numWin)
    (addrBase : Nat → Nat) (addrVal : Nat → Nat → Bool) (t : DState)
    (hpin : ∀ n i, n < numWin → i < d → t.1 (addrBase n + i) = addrVal n i) :
    decodeReg (fun i => addrBase n + i) d t.1 = decodeReg id d (addrVal n) :=
  decodeReg_congr _ _ d t.1 (addrVal n) (fun i hi => hpin n i hn hi)

/-- **★★★★★ …HENCE THE INCREMENT IS A FUNCTION OF THE WINDOW INDEX ALONE.**

`tab` and `base` are layout data; `addrVal` is the invariant's pinned content.  So the whole increment
`T[tOff + base + addr]` is determined by `n`, with the state eliminated — the property
`mulAddFold_accumulates_inv`'s `word : Nat → Nat` requires and the reason `addr_pinned` is a field. -/
theorem increment_is_window_determined (d numWin n : Nat) (hn : n < numWin)
    (addrBase : Nat → Nat) (addrVal : Nat → Nat → Bool) (t : DState)
    (tab : Nat → Nat) (base : Nat)
    (hpin : ∀ n i, n < numWin → i < d → t.1 (addrBase n + i) = addrVal n i) :
    tab (base + decodeReg (fun i => addrBase n + i) d t.1)
      = tab (base + decodeReg id d (addrVal n)) := by
  rw [addr_is_window_determined d numWin n hn addrBase addrVal t hpin]

/-- ⚠★★ **AND WITHOUT `addr_pinned` IT IS FALSE.**  Two states that differ on window `n`'s address
register give DIFFERENT increments, so the invariant field is load-bearing and not hygiene.

`d = 1`, `addrBase 0 = 0`, `tab = id`, `base = 0`: the all-false state decodes to `0`, the state with
wire `0` set decodes to `1`. -/
theorem increment_needs_addr_pinned :
    decodeReg (fun i => 0 + i) 1 (fun _ => false) ≠ decodeReg (fun i => 0 + i) 1 (fun _ => true) := by
  decide


/-! ## §6. ★★★★★ THE LAYER BRIDGE — `LaPre` = LAYOUT ⊕ STATE, and `WindowInv` is the state half

`hstep` needs `LaPre c bits gSep pieceLen q` at every state the fold visits.  `LaPre` has TWELVE
fields, one of which (`seg`) is `SegPre`'s eight — **19 leaf obligations** — and the useful
observation is that they split cleanly in two:

| kind | fields |
|---|---|
| **LAYOUT** (15) — no `c.st` occurs | `gSep_pos`, `SegPre.{layout, anc_out, anc_addr, addr_out, ctrl_out, ctrl_anc}`, `pos_base`, `seg_stride`, `pos_stride`, `seg_len`, `seg_fits`, `w_le`, `anc_out_acc`, `anc_out_add` |
| **STATE** (4) — reads `c.st` | `SegPre.anc_clean`, `SegPre.word_clean`, `ctrl_set`, `high_clean` |

⚠ The counts moved with the contiguous relayout (`LaPre` gained `seg_fits` and `anc_out_add`); the
STATE half did not, which is the point — **the partition is stable under a layout change even though
the layout half is not.**

★★★ **`WindowInv` supplies exactly the four state fields** — as `anc_clean`, `word_clean`,
`ctrl_high`, `high_clean`.  That is not a coincidence: the fold invariant exists precisely to carry the
window gadget's state preconditions across windows, and this is the theorem that says so.

So the bridge is `CfgGeom` (pure layout, ∀-state) ⊕ `WindowInv` (pure state) ⊕ `CfgAt` (the
identification of the config with the invariant's parameters) ⇒ `LaPre`.  **The boundary between the
two obligation layers is a partition of `LaPre`'s fields**, which is a much sharper statement of the
relationship than "the fold needs the window's preconditions". -/

/-- `LaPre` MINUS its four state fields — everything about the configuration's LAYOUT.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT, AND IT GREW A PARAMETER AND A FIELD.**  Four of the
layout fields were the INTERLEAVED ones and are now the program's:

| field | interleaved | contiguous |
|---|---|---|
| `pos_base` | `q + 2` | `q + pieceCount·pieceLen` (`estimate_costs.py:166`'s `reg_len`) |
| `seg_stride` | `2·(gSep+1) + 1` | `pieceLen + 1` |
| `pos_stride` | `2` | `1` — addend bits within a piece are ADJACENT |
| `anc_out_acc` | `q + segBase gSep mm + o`, `o < 2·gSep+3` | `rwAccBase pieceLen q mm + o`, `o < pieceLen` |

`pieceLen` is now a parameter (it was implicit in the `2·(gSep+1)+1` spelling), and `LaPre` split
the old single accumulator-disjointness into TWO — the accumulator band `anc_out_acc` and the
addend band `anc_out_add`, which under the interleaved layout were the same interval and under the
contiguous one are `[q, q+pc·pieceLen)` and `[A, A+pc·(pieceLen+1))`.  `seg_fits` is `LaPre`'s
replacement for the old hard-wired `pieceLen = gSep + 1`. -/
structure CfgGeom (c : SegCfg) (bits gSep pieceLen q : Nat) : Prop where
  layout : SegLayoutOK c.W c.posStride c.segLen c.segStride
  anc_out : ∀ i j, i < c.d → j < c.W → c.ancBase + i ≠ c.pos j
  anc_addr : ∀ i i', i < c.d → i' < c.d → c.ancBase + i ≠ c.addrBase + i'
  addr_out : ∀ i j, i < c.d → j < c.W → c.addrBase + i ≠ c.pos j
  ctrl_out : ∀ j, j < c.W → c.ctrl ≠ c.pos j
  ctrl_anc : ∀ i, i < c.d → c.ctrl ≠ c.ancBase + i
  pos_base : c.posBase = q + pieceCount bits gSep * pieceLen
  seg_stride : c.segStride = pieceLen + 1
  pos_stride : c.posStride = 1
  seg_len : c.segLen = gSep
  seg_fits : gSep + 1 ≤ pieceLen
  w_le : c.W ≤ pieceCount bits gSep * gSep
  anc_out_acc : ∀ i mm o, i < c.d → mm < pieceCount bits gSep → o < pieceLen →
    c.ancBase + i ≠ rwAccBase pieceLen q mm + o
  anc_out_add : ∀ i mm o, i < c.d → mm < pieceCount bits gSep → o ≤ pieceLen →
    c.ancBase + i ≠ rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) mm + o

/-- The identification of a window-`m` configuration with the fold invariant's parameters. -/
structure CfgAt (c : SegCfg) (W d m ctrl : Nat) (pos : Nat → Nat)
    (addrBase ancBase : Nat → Nat) (t : DState) : Prop where
  W_eq : c.W = W
  d_eq : c.d = d
  ctrl_eq : c.ctrl = ctrl
  st_eq : c.st = t.1
  addr_eq : c.addrBase = addrBase m
  anc_eq : c.ancBase = ancBase m
  /-- ⚠★★★ **BOUNDED, and it must be.**  Written first as the total equality `c.pos = pos`, which is
  UNSATISFIABLE at the shipped configuration: `CfgGeom` forces `c.pos j = q + 2 + … ≥ 2` at every `j`,
  while the repo's only `WindowInv` instance uses a five-element list whose out-of-range default is `0`
  (`Fold/Witness.wPos 5 = 0`).  So the total form is false for every `gSep ≥ 1` and every `q` — the R1
  pattern again: true in the abstract (`pos := c.pos` makes it `rfl`), false at every configuration the
  program ships.

  The bound is sound because the only consumer, `SegPre.word_clean`, reads `c.pos` only at `j < c.W` —
  and `WindowDict.pos_eq` was already bounded for the same reason. -/
  pos_eq : ∀ j, j < W → c.pos j = pos j

/-- **★★★★★ `WindowInv` SUPPLIES `LaPre`'s STATE HALF.**

Layout in, invariant in, `LaPre` out.  This is the theorem `hstep` was blocked on, and it is the exact
statement of how the fold-level and window-level obligation layers relate.

⚠ **STATED AT `pieceLen = gSep + 1`, and that is forced, not chosen.**  `WindowInv.high_clean` and
`WindowInv.iter_ready` are themselves keyed at `gSep + 1` (`Fold/Invariant.lean:172-181`), so the
state half this theorem transports simply does not exist at any other piece length.  `CfgGeom` is
left parametric in `pieceLen` because its LAYOUT half does generalise — the asymmetry is real and is
where the paper's `gpad > 1` would enter. -/
theorem LaPre_of_WindowInv (c : SegCfg) (bits gSep q W d numWin pcg m accTop ppTop ctrl : Nat)
    (pos : Nat → Nat) (addrBase ancBase : Nat → Nat) (addrVal : Nat → Nat → Bool) (t : DState)
    (hg : 0 < gSep) (hm : m < numWin) (hpcg : pcg = pieceCount bits gSep * gSep)
    (L : CfgGeom c bits gSep (gSep + 1) q) (K : CfgAt c W d m ctrl pos addrBase ancBase t)
    (I : WindowInv W d numWin pcg gSep q accTop ppTop ctrl pos addrBase ancBase addrVal t) :
    LaPre c bits gSep (gSep + 1) q where
  gSep_pos := hg
  seg :=
    { layout := L.layout
      anc_out := L.anc_out
      anc_addr := L.anc_addr
      addr_out := L.addr_out
      ctrl_out := L.ctrl_out
      ctrl_anc := L.ctrl_anc
      -- ★ the two SegPre STATE fields, from the fold invariant
      anc_clean := by
        intro i hi
        rw [K.st_eq, K.anc_eq]
        exact I.anc_clean m i hm (by rw [← K.d_eq]; exact hi)
      word_clean := by
        intro jj hjj
        have hjj' : jj < W := by rw [← K.W_eq]; exact hjj
        rw [K.st_eq, K.pos_eq jj hjj']
        exact I.word_clean jj hjj' }
  -- ★ and the two LaPre STATE fields
  ctrl_set := by rw [K.st_eq, K.ctrl_eq]; exact I.ctrl_high
  pos_base := L.pos_base
  seg_stride := L.seg_stride
  pos_stride := L.pos_stride
  seg_len := L.seg_len
  seg_fits := L.seg_fits
  w_le := L.w_le
  high_clean := by
    intro x hx hx2
    rw [K.st_eq]
    -- ★ the SAME identification `WindowDict.pcg_div` makes elsewhere, here derived from `hpcg`
    have hdiv : pcg / gSep = pieceCount bits gSep := pcg_div_of_pcg_eq bits gSep pcg hg hpcg
    show t.1 (rwAddBase (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) (x / gSep) + x % gSep)
      = false
    rw [← hdiv]
    exact I.high_clean x (by rw [← K.W_eq]; exact hx) (by rw [hpcg]; exact hx2)
  anc_out_acc := L.anc_out_acc
  anc_out_add := L.anc_out_add

/-! ⚠ A theorem `laPre_state_fields_are_four : (4:Nat) = 4 ∧ (15:Nat) = 6 + 9` stood here and has been
DELETED.  It mentioned neither `LaPre`, `SegPre` nor `WindowInv`, so it could not fail when a field
moved — a count transcribed from prose and `#verify_clean`'d, which is the shape of a check that checks
nothing.  Its number was also wrong (see the corrected table above).  `LaPre_of_WindowInv` already
breaks if a field moves, which is the only regression test worth having here. -/


/-- **★★★ …AND THE COROLLARY THAT REACHES `SegCfg`.**

⚠ A skeptic pass found that the two theorems above stand on a RE-TYPED expression: they are about
`decodeReg (fun i => addrBase n + i) d t.1`, while `SegCfg.addr` is
`decodeReg (fun i => c.addrBase + i) c.d c.st`.  The identification is in `CfgAt` (§6) and was never
applied — so "§5 makes `SegCfg.addr` state-independent" was asserted, not proved.  This closes it. -/
theorem cfg_addr_is_window_determined (c : SegCfg) (W d numWin m ctrl : Nat) (pos : Nat → Nat)
    (addrBase ancBase : Nat → Nat) (addrVal : Nat → Nat → Bool) (t : DState)
    (hm : m < numWin) (K : CfgAt c W d m ctrl pos addrBase ancBase t)
    (hpin : ∀ n i, n < numWin → i < d → t.1 (addrBase n + i) = addrVal n i) :
    c.addr = decodeReg id d (addrVal m) := by
  show decodeReg (fun i => c.addrBase + i) c.d c.st = _
  rw [K.addr_eq, K.d_eq, K.st_eq]
  exact addr_is_window_determined d numWin m hm addrBase addrVal t hpin

/-! ## §7. ⚠★★★★★ AN OBJECT-FAITHFULNESS GAP, FOUND AND CLOSED

`Fold/Bodies.mulAddFold_is_library` anchors `mulAddFold` to **`gMultiplyAddRw`**, and
`mulSeq_is_library` anchors `mulSeq` to **`gMultiplicationRw`**.  Neither is what the shipped program
runs: `ge2021FullShor` (`GE2021Paper.lean:1114`) calls `gModExpRwLoaded`, which calls
`gMultiplicationRwLoaded` (`:429`), which calls **`gMultiplyAddRwLoaded`** (`:372,376`).

⚠ So §4's `onePass_accumulates_of_windowInv` was reasoning about a schema whose only anchor pointed at
a gadget the full program does not execute — the standing rule is *"weld only the paper's ACTUAL
circuit; verify object faithfulness BEFORE welding"*, and §1–§3 (which read the LOADED variant's
register selection at `:361`) and §4 (anchored to the non-Loaded one) were about different families.

★ The two families implement the SAME trade by different means:

| family | how the pass is encoded |
|---|---|
| `gMultiplicationRw` | as the `m` ARGUMENT: pass 0 gets `2m`, pass 1 gets `2m+1` (`mulSeq_is_library`) |
| `gMultiplicationRwLoaded` | as a separate `pass` PARAMETER, `0` and `1`, with `m` unchanged (`:372-379`) |

⚠ and they are **NOT** known to correspond — see §7b, which records that the obvious reindexing claim is
outright false.  §1–§3's parity reasoning is about the LOADED family, which is the one `ge2021FullShor`
runs; it does not transfer to the other without an argument nobody has made.

§7a anchors the shipped schema, which is what §4 should have been about. -/

/-- **★★★★★ THE SHIPPED FOLD, ANCHORED.**  `gMultiplyAddRwLoaded`'s body IS `mulAddFold` over the
`gLaRwAtLoaded` call — including the two register-selector expressions §1 models.

By `rfl`, so it also certifies that `srcBase`/`tgtBase` are the program's own subterms rather than a
transcription of them. -/
theorem mulAddFoldLoaded_is_library :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map (·.body))
      = some (mulAddFold (.var "numWinMul")
          (Circ.call "gLaRwAtLoaded"
            [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
            , .add (.var "pBase")
                (.mul (.mod (.add (.var "m") (.var "pass")) (.lit 2))
                  (.sub (.var "wBase") (.var "pBase")))
            , .add (.var "pBase")
                (.mul (.mod (.add (.add (.var "m") (.var "pass")) (.lit 1)) (.lit 2))
                  (.sub (.var "wBase") (.var "pBase")))
            , .var "addrZone", .var "eBase", .var "eWin", .var "m", .var "k", .var "ctrl"
            , .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass")) (.var "numWinMul"))
                (.var "k")) (.var "tSize")
            , .var "cb" ] MapExpr.idM)) := rfl

/-- ⚠★★★ **THE TWO ENCODINGS ARE *NOT* KNOWN TO CORRESPOND — and an earlier version of this section
claimed they did.**

The claim written here first was `(2m) % 2 = (m + 0) % 2`, offered as "the two families agree on the
parity".  It is FALSE: the left side is `0` (`Nat.mul_mod_right`) and the right is `m % 2`, so it fails
at every odd `m`.  The compiler refused it; `omega` was right and I was not.

What is actually true is only the inequality below.  The non-Loaded family passes `2m`/`2m+1` as its
WINDOW index, the Loaded family passes `pass = 0`/`1` with `m` unchanged, and **nothing in this
development establishes a correspondence between the two parametrisations.**  §1–§3's parity reasoning
is about the LOADED family — the one `ge2021FullShor` runs (§7a) — and does not transfer to the other
without an argument nobody has made.

Recorded rather than deleted, because the failure mode is the interesting part: a "the two are the same
up to reindexing" claim is exactly the kind that reads as bookkeeping and is not. -/
theorem encodings_do_not_agree_pointwise : ¬ (∀ m : Nat, (2 * m) % 2 = (m + 0) % 2) := by
  intro h
  have := h 1
  simp at this

/-- ⚠★ **AND THE NON-LOADED ANCHOR IS NOT ABOUT THE FULL PROGRAM.**  Recorded as the two distinct
gadget names, so the distinction cannot be lost again: `ge2021FullShor` reaches
`gMultiplyAddRwLoaded`, never `gMultiplyAddRw`. -/
theorem the_two_families_are_distinct_gadgets :
    (FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRw").map (·.name)
      ≠ (FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map
          (·.name) := by
  decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.mulAddFoldLoaded_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.encodings_do_not_agree_pointwise
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.the_two_families_are_distinct_gadgets
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.LaPre_of_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.rwEnvOf_leaves_numWin_unbound
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.rwEnvOf_binds_its_four
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.addr_is_window_determined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.increment_is_window_determined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.cfg_addr_is_window_determined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.increment_needs_addr_pinned
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.onePass_accumulates_of_windowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.onePass_accumulates_of_windowInv_lt

/-! ## §8. ★★★★★ THE LOADED WINDOW BODY — a LOAD/ACT/UNLOAD PALINDROME

§4's scope note records that the shipped pass body is `gLaRwAtLoaded`, five factors, while
`windowBody` is the middle one alone.  §8 closes that by naming the shipped body.

★★★ **Its shape is a palindrome:** `c₁ ⨾ c₂ ⨾ inner ⨾ c₂ ⨾ c₁`.  The two `copyWindowTo` calls that load
the exponent window and the multiplier window into the address zone are *the same terms* that unload
them afterwards — compute/uncompute around the lookup-add.  That is why `windowBody`'s three-factor
theorems are not wrong, only incomplete: they cover `inner`, and the wrapper is self-inverse in
structure.

★★★ **And it supplies the link §4 was missing.**  `inner`'s tenth argument — `gLaRunwayAt`'s
accumulator base `q` — is `.var "tgtBase"`, i.e. **the pass TARGET**.  So the accumulator §4 frames and
the register §2 trades are the same wire, which is exactly the `q ↔ tgtBase pBase wBase m pass` tie the
skeptic pass found absent.

⚠ The four copies are `copyWindowTo` calls and this section says nothing about their SEMANTICS — only
that the body has this shape and that the inner accumulator is the target.  Their value theorem (the
address zone is loaded and restored) is not here. -/

/-- The address-zone expression the loaded body spells out SEVEN times, named once.

`addrZone + k · (2(wExp+wMul) + 2^⌊(wExp+wMul)/2⌋ + 2^⌈(wExp+wMul)/2⌉)` — the per-`k` address block,
with its own base parameter rather than one derived from the accumulator, because the accumulators
alternate between passes and the address registers must not move when they do
(`GE2021Paper.lean:334-337`). -/
def loadedAddrE (wExpE wMulE addrZoneE kE : GExpr) : GExpr :=
  .add addrZoneE
    (.mul kE
      (.add (.add (.mul (.lit 2) (.add wExpE wMulE))
                  (.pow (.lit 2) (.div (.add wExpE wMulE) (.lit 2))))
            (.pow (.lit 2) (.sub (.add wExpE wMulE) (.div (.add wExpE wMulE) (.lit 2))))))

/-- **★★★ The LOAD/ACT/UNLOAD schema.**  `c₁`/`c₂` appear twice each — the wrapper is structurally
self-inverse. -/
def loadUnload (c₁ c₂ inner : Circ) : Circ :=
  Circ.seq c₁ (Circ.seq c₂ (Circ.seq inner (Circ.seq c₂ c₁)))

/-- **★★★★★ THE SHIPPED PASS BODY IS THAT PALINDROME**, by `rfl`.

Transcribes each factor ONCE — the palindrome is what makes that possible, and `rfl` is what makes it a
check rather than a reading. -/
theorem gLaRwAtLoaded_is_loadUnload :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gLaRwAtLoaded").map (·.body))
      = some (loadUnload
          (Circ.call "copyWindowTo"
            [ .var "wExp", .var "eBase", .var "eWin"
            , loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k") ] MapExpr.idM)
          (Circ.call "copyWindowTo"
            [ .var "wMul", .var "srcBase", .var "k"
            , .add (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k"))
                (.var "wExp") ] MapExpr.idM)
          (Circ.call "gLaRunwayAt"
            [ .add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep", .var "pieceLen"
            , loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k")
            , .add (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k"))
                (.add (.var "wExp") (.var "wMul"))
            , .add (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k"))
                (.mul (.lit 2) (.add (.var "wExp") (.var "wMul")))
            , .add (.add (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k"))
                  (.mul (.lit 2) (.add (.var "wExp") (.var "wMul"))))
                (.pow (.lit 2) (.div (.add (.var "wExp") (.var "wMul")) (.lit 2)))
            -- ★ position 10: the accumulator base IS the pass target
            , .var "tgtBase", .var "ctrl", .var "tOff", .var "cb" ] MapExpr.idM)) := rfl

/-- **★★★ THE LINK §4 WAS MISSING: the inner accumulator base is the pass TARGET.**

Extracted from the anchor above, so it is a fact about the shipped term rather than a reading of it.
Combined with §2's `tgtBase pBase wBase m pass`, this is what ties the accumulator the window theorems
frame to the register the two passes trade. -/
theorem loaded_inner_accumulator_is_tgtBase :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gLaRwAtLoaded").map (·.params))
      = some ["wExp","wMul","W","bits","gSep","pieceLen","srcBase","tgtBase","addrZone"
             ,"eBase","eWin","m","k","ctrl","tOff","cb"] := rfl

/-- ⚠★ **The palindrome is not vacuous: the wrapper is FOUR real calls, not zero.**  A body of the
shape `skip ⨾ skip ⨾ inner ⨾ skip ⨾ skip` would satisfy §8's schema too, so the two copy terms are
exhibited as non-`skip`. -/
theorem loaded_wrapper_is_not_skip :
    (Circ.call "copyWindowTo"
      [ .var "wExp", .var "eBase", .var "eWin"
      , loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.var "k") ] MapExpr.idM) ≠ Circ.skip := by
  intro h
  exact absurd h (by decide)


/-! ### §8b. ★★★ THE FRAME LIFT — Step 8's whole frame column, on the SHIPPED body

`Contract.CircIR.denote_frame_loadUnload` is the generic transfer.  Instantiated at `loadUnload`, it
says: a wire framed by each of the three factors is framed by the shipped five-factor body.  So every
frame theorem of Step 8 — which was about `inner` — lifts, given two cheap wrapper frames.

★ That is what makes §8's palindrome useful rather than merely pretty: the wrapper's structural
self-inverseness means the frame column does not have to be redone, only extended by two facts about
`copyWindowTo`. -/

/-- **★★★ A frame lifts from `inner` to the shipped LOADED body.**  One citation. -/
theorem loadUnload_frame (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ) (p : Nat)
    (h₁ : ∀ x : DState, (Circ.denote env aenv c₁ x).1 p = x.1 p)
    (h₂ : ∀ x : DState, (Circ.denote env aenv c₂ x).1 p = x.1 p)
    (hi : ∀ x : DState, (Circ.denote env aenv inner x).1 p = x.1 p)
    (s : DState) :
    (Circ.denote env aenv (loadUnload c₁ c₂ inner) s).1 p = s.1 p :=
  denote_frame_loadUnload env aenv c₁ c₂ inner p h₁ h₂ hi s

/-- **★★ …and a VALUE theorem reduces to `inner` at the loaded state.**  So the value column transports
too, once the caller knows what the two loads did to the address zone — which is the one `copyWindowTo`
obligation still open. -/
theorem loadUnload_reduces_to_inner (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ inner : Circ) (p : Nat)
    (h₁ : ∀ x : DState, (Circ.denote env aenv c₁ x).1 p = x.1 p)
    (h₂ : ∀ x : DState, (Circ.denote env aenv c₂ x).1 p = x.1 p)
    (s : DState) :
    (Circ.denote env aenv (loadUnload c₁ c₂ inner) s).1 p
      = (Circ.denote env aenv inner
          (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ s))).1 p :=
  denote_loadUnload_reduces_to_inner env aenv c₁ c₂ inner p h₁ h₂ s

/-- ⚠★ **The lift needs the wrapper frames ∀-STATE, and that is not free.**  The wrapper runs at FOUR
intermediate states (before/after each load and unload), so a `copyWindowTo` frame keyed to one entry
state could not be applied at all four.  Recorded because the ∀-state requirement is exactly what made
`iterReady_after_read` unusable one layer down, and it is the property to check first when the
`copyWindowTo` frames get written. -/
theorem loadUnload_visits_four_intermediate_states (env : VarEnv) (aenv : ArrEnv)
    (c₁ c₂ inner : Circ) (s : DState) :
    Circ.denote env aenv (loadUnload c₁ c₂ inner) s
      = Circ.denote env aenv c₁
          (Circ.denote env aenv c₂
            (Circ.denote env aenv inner
              (Circ.denote env aenv c₂ (Circ.denote env aenv c₁ s)))) := rfl


/-! ## §9. ★★★★ THE WRAPPER'S FRAME — the first of Step 9's two remaining `copyWindowTo` facts

`copyWindowTo` (`GidneyPrograms.lean:67-71`) is a CX CASCADE:

    forRange "i" 0 w (CX (yBase + j·w + i) (addrBase + i))

so its write set is the `w` address wires and nothing else — the source window is read as a CX CONTROL
and never driven.  That is the `writeWires`-vs-`wires` distinction again, in a third place: a
`Circ.wires` bound would contain the exponent/multiplier registers the cascade copies FROM.

★★ And the frame comes out **∀-STATE for free**, because `denote_frame_qubit_of_writeWires` is ∀-state.
That is exactly the property `loadUnload_visits_four_intermediate_states` says the lift requires, and it
is why the `writeWires` column was worth building: the ∀-state-ness is a property of the transfer, not
something to be re-established per gadget. -/

/-- `copyWindowTo`'s body at explicit arguments. -/
def copyBody (wE yBaseE jE addrBaseE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) wE
    (Circ.CX (.add (.add yBaseE (.mul jE wE)) (.var "i")) (.add addrBaseE (.var "i")))

/-- **★ THE ANCHOR.**  The schema at the bare parameter names IS the frozen library gadget. -/
theorem copyBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "copyWindowTo").map (·.body))
      = some (copyBody (.var "w") (.var "yBase") (.var "j") (.var "addrBase")) := rfl

/-- **★★★ THE COPY DRIVES ONLY THE ADDRESS WIRES.**

`hia` is the capture condition — the destination base must not mention the cascade's own binder, or
"the address wires" means a different set each iteration.  Decidable at every call site, and true at the
shipped ones (`loadedAddrE`'s free variables are `{addrZone, k, wExp, wMul}`). -/
theorem copyBody_writeWires_notMem (env : VarEnv) (aenv : ArrEnv)
    (wE yBaseE jE addrBaseE : GExpr) (p : Nat)
    (hia : "i" ∉ addrBaseE.freeVars [])
    (h : ∀ i, i < wE.eval env aenv → p ≠ addrBaseE.eval env aenv + i) :
    p ∉ (copyBody wE yBaseE jE addrBaseE).writeWires env aenv := by
  intro hmem
  obtain ⟨i, hi, h2⟩ :=
    (mem_writeWires_forRange env aenv "i" (.lit 0) wE
      (Circ.CX (.add (.add yBaseE (.mul jE wE)) (.var "i")) (.add addrBaseE (.var "i"))) p).mp hmem
  simp only [eval_lit, Nat.sub_zero] at hi
  rw [writeWires_CX] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  have hb : ((GExpr.lit 0).eval env aenv + i) = i := by show 0 + i = i; omega
  have hev : addrBaseE.eval (("i", (GExpr.lit 0).eval env aenv + i) :: env) aenv
      = addrBaseE.eval env aenv :=
    eval_cons_notFree addrBaseE "i" hia _ env aenv
  refine h i hi ?_
  show p = addrBaseE.eval env aenv + i
  rw [h2]
  show addrBaseE.eval (("i", (GExpr.lit 0).eval env aenv + i) :: env) aenv
      + (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env aenv + i) :: env) aenv
    = addrBaseE.eval env aenv + i
  rw [hev, eval_var_here, hb]

/-- **★★★★ THE ∀-STATE FRAME the lift needs.**  Same hypotheses, on `Circ.denote`, at EVERY state —
so it applies at all four of the wrapper's intermediate states. -/
theorem copyBody_denote_frame (env : VarEnv) (aenv : ArrEnv)
    (wE yBaseE jE addrBaseE : GExpr) (p : Nat)
    (hia : "i" ∉ addrBaseE.freeVars [])
    (h : ∀ i, i < wE.eval env aenv → p ≠ addrBaseE.eval env aenv + i) :
    ∀ x : DState, (Circ.denote env aenv (copyBody wE yBaseE jE addrBaseE) x).1 p = x.1 p :=
  fun x => denote_frame_qubit_of_writeWires _ env aenv x p
    (copyBody_writeWires_notMem env aenv wE yBaseE jE addrBaseE p hia h)

/-- ⚠★ **AND THE COPY REALLY DRIVES ITS DESTINATION.**  So §9 is not a frame about an inert gadget: at
`w = 3`, destination base `40`, the cascade writes `40`.  Pairs with the frame — one says which wires are
safe, this says the set it excludes is non-empty. -/
theorem copyBody_really_writes :
    (40 : Nat) ∈ (copyBody (.lit 3) (.lit 0) (.lit 0) (.lit 40)).writeWires [] [] := by decide

/-- ⚠★ **…and it does NOT drive its source.**  Wire `0` is the source window's first qubit, read as a CX
CONTROL.  A `Circ.wires` bound would contain it; `writeWires` does not — the third instance of that
distinction being load-bearing. -/
theorem copyBody_does_not_drive_its_source :
    (0 : Nat) ∉ (copyBody (.lit 3) (.lit 0) (.lit 0) (.lit 40)).writeWires [] []
    ∧ (0 : Nat) ∈ (copyBody (.lit 3) (.lit 0) (.lit 0) (.lit 40)).wires [] [] := by
  refine ⟨by decide, by decide⟩


/-! ## §10. ★★★★★ THE LOAD/RESTORE VALUE THEOREMS ALREADY EXIST — on the `Gate` rail

Step 9's last value obligation is that the wrapper LOADS the address zone and RESTORES it.  A reuse
search found it already proved, in full, for a `Gate`-level `copyWindowTo` with an arbitrary target-index
function (`Audit/Gidney2025/Modexp/Assembly/RealModexpPerWindow.lean`):

| lemma | line | content |
|---|---|---|
| `copyWindowTo_frame` | `:79` | drives only the target wires |
| `copyWindowTo_at` | `:88` | target wire `i` ends as `f (addr i) XOR f (src i)` |
| **`copyWindowTo_loads`** | `:100` | on a CLEAN target, the copy writes the source verbatim |
| **`copyWindowTo_involutive`** | `:130` | re-applying UNCOPIES — the palindrome's restore |

★ **Sixth time this session** a piece I would have called remaining work was an existing lemma nobody
had connected.  The pattern is stable enough to state as a rule: in a repo this size, *"needs a proof"*
should be the conclusion of a search, never its premise.

⚠ They are on `Gate`; GE2021's `copyWindowTo` is a `Circ` gadget.  §10 supplies the bridge — and the two
objects are the SAME cascade, which is why the bridge is a `foldl` congruence and not a re-derivation. -/

/-- **★★★★★ THE BRIDGE: GE2021's `copyBody` LOWERS to Gidney2025's `Gate`-level `copyWindowTo`.**

Both are a left fold of `Gate.CX (yBase + j·w + i) (addr i)` over `List.range w` — the same cascade,
written once per paper.  The proof is one `foldl` congruence plus the `0 + k` trap from the register
(`toGate` binds the loop variable as `lo + k`, and `0 + k` is not defeq to `k`).

⇒ With this, `copyWindowTo_loads` and `copyWindowTo_involutive` transport to the shipped `Circ` gadget,
and Step 9's last value obligation is a citation rather than a proof. -/
theorem copyBody_toGate (env : VarEnv) (w yBase j addrBase : Nat) :
    Circ.toGate env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase))
      = FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo w yBase j
          (fun i => addrBase + i) := by
  show (List.range (w - 0)).foldl _ _ = _
  simp only [FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo, GExpr.eval,
    Nat.zero_add, Nat.sub_zero]
  congr 1

/-- ★★ **The two objects are the same cascade at every width** — stated separately so the claim
"same cascade, written once per paper" is checkable rather than a remark. -/
theorem copyBody_is_the_same_cascade (env : VarEnv) (yBase j addrBase : Nat) :
    (∀ w, Circ.toGate env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase))
      = FormalRV.Audit.Gidney2025.RealModexpPerWindow.copyWindowTo w yBase j
          (fun i => addrBase + i)) :=
  fun w => copyBody_toGate env w yBase j addrBase


/-! ### §10b. ★★★★★ THE TRANSPORT — Step 9's last value obligation, DISCHARGED

`copyBody_toGate` plus `CircGateBridge.applyNat_eq_of_toGate_eq` moves the two `Gate` theorems onto the
shipped `Circ` gadget.  The bridge's three side conditions (`basisDefined`, `classicalFree`, `ctrlFree`)
are all `rfl` for a CX cascade — a copy has no `H`, no measurement and no quantum control, which is
exactly why this gadget was the cheap one to transport. -/

/-- **★★ `copyBody` REPRESENTS the `Gate`-level cascade.** -/
theorem copyBody_represents (env : VarEnv) (w yBase j addrBase : Nat) :
    Represents env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase))
      (copyWindowTo w yBase j (fun i => addrBase + i)) :=
  applyNat_eq_of_toGate_eq rfl rfl rfl (copyBody_toGate env w yBase j addrBase)

/-- **★★★★★ THE LOAD.**  On a clean address zone, the shipped copy writes the source window verbatim.

`haddr`/`hctrl` are the two disjointness conditions: the target wires are distinct, and no source wire
IS a target wire.  Both are layout facts about the shipped bases. -/
theorem copyBody_loads (env : VarEnv) (w yBase j addrBase : Nat) (f : Nat → Bool)
    (haddr : ∀ i k, i < w → k < w → i ≠ k → addrBase + i ≠ addrBase + k)
    (hctrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrBase + k)
    (hclean : ∀ i, i < w → f (addrBase + i) = false)
    (i : Nat) (hi : i < w) :
    Circ.applyNat env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)) f (addrBase + i)
      = f (yBase + j * w + i) := by
  rw [copyBody_represents env w yBase j addrBase f]
  exact copyWindowTo_loads w yBase j (fun i => addrBase + i) f haddr hctrl hclean i hi

/-- **★★★★★ THE RESTORE — the palindrome closes.**  Applying the shipped copy TWICE is the identity, so
the wrapper's two unloads undo its two loads exactly.

This is Step 9's last value obligation, and it is a citation of a `Gate` theorem across
`copyBody_toGate`. -/
theorem copyBody_involutive (env : VarEnv) (w yBase j addrBase : Nat) (f : Nat → Bool)
    (haddr : ∀ i k, i < w → k < w → i ≠ k → addrBase + i ≠ addrBase + k)
    (hctrl : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrBase + k) :
    Circ.applyNat env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase))
        (Circ.applyNat env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)) f) = f := by
  rw [copyBody_represents env w yBase j addrBase
        (Circ.applyNat env (copyBody (.lit w) (.lit yBase) (.lit j) (.lit addrBase)) f)]
  rw [funext (copyBody_represents env w yBase j addrBase)]
  exact copyWindowTo_involutive w yBase j (fun i => addrBase + i) f haddr hctrl

/-- ★★ **The two disjointness conditions hold at the shipped LOADED layout.**  `addrZone = 40`,
`wExp = 2`, `wMul = 1`, `eBase`/`srcBase` in `[0,38)` — so the address zone is above both registers and
`hctrl` is an interval fact.  `haddr` is injectivity of `+`, free. -/
theorem shipped_copy_disjointness (w : Nat) :
    (∀ i k, i < w → k < w → i ≠ k → (40 : Nat) + i ≠ 40 + k)
    ∧ (∀ i k, i < 3 → k < 3 → (0 : Nat) + 0 * 3 + i ≠ 40 + k) := by
  refine ⟨fun i k _ _ hne h => hne (by omega), fun i k hi hk => by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_represents
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_loads
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_involutive
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.shipped_copy_disjointness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_is_the_same_cascade
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_writeWires_notMem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_denote_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_really_writes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.copyBody_does_not_drive_its_source
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.loadUnload_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.loadUnload_reduces_to_inner
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.loadUnload_visits_four_intermediate_states

/-! ## §11. ★★★★★ THE LOADED LAYOUT WORKS AT **BOTH** PASSES

A skeptic pass (D3) found that Step 8's shipped witnesses sit at `q = 0, addrBase = 19` — the `gLaRwAt`
family — and CANNOT be moved to the other pass: at `q = wBase = 20`, `WindowGeom.iter_lt` would demand
`20 < 19`.  It concluded that ∀-`k` witnesses at the loaded numbers were needed and absent.

★★★ They are needed, and they are also **constructible** — which the objection left open.  The loaded
chain puts the address zone at its OWN parameter `addrZone = 40`, deliberately: `GE2021Paper.lean:334-337`
says *"the accumulators alternate between passes, and address registers must not move when they do."*
That is exactly the property §11 verifies.  With `addrZone = 40` the address zone is above BOTH
accumulators (`[0,18)` and `[20,38)`), so every geometric obligation holds at `q = 0` AND `q = 20`.

⚠ It is tight at the second pass: `accTop = 20 + 18 = 38` against `addrBase 0 = 40` — **two wires of
slack.**  The `gLaRwAt` family's `19` had none, which is why it could not move. -/

/-- The loaded chain's window stride: `2w + 2^⌊w/2⌋ + 2^⌈w/2⌉` at `w = wExp + wMul = 3`. -/
def ldStride : Nat := 12

/-- Window `k`'s address base in the LOADED chain — `addrZone + k·stride`.

⚠ The `40` is a literal here rather than `(GExpr.var "addrZone").eval shipEnv []`, and that is a
deliberate retreat from §0's derived style: `fullEnvG` is a long list, so the `List.find?` does not
reduce for `omega`, and every arithmetic obligation about the address family became unprovable.  §0's
discipline is preserved the other way — `ldAddrBase_is_program_anchored` is the single theorem tying the
literal to the program, and it is the one place this numeral is asserted. -/
def ldAddrBase (k : Nat) : Nat := 40 + k * ldStride

/-- ★ **The anchor for the literal above** — `fullEnvG`'s own `addrZone`. -/
theorem ldAddrBase_is_program_anchored :
    (GExpr.var "addrZone").eval shipEnv [] = 40 := by decide

/-! #### ★★★★★ THE FULL PROGRAM ANCHOR — width and stride, not just the zone base

⚠ **An audit found `ldAddrBase_is_program_anchored` above insufficient, and it was right.**  It anchors
`addrZone` alone; the window STRIDE `12` and the address WIDTH `3` were hand-typed, and reachable from
the program only through `shipW = (var "w").eval shipEnv []` — but **the loaded family has no parameter
`"w"` at all** (`GE2021Paper.lean:327-328`).  Its address width is `wExp + wMul` and its stride is
`2(wExp+wMul) + 2^⌊(wExp+wMul)/2⌋ + 2^⌈(wExp+wMul)/2⌉`, and `fullEnvG` binds `w = 3` INDEPENDENTLY of
`wExp = 2, wMul = 1` (`:1129`).  So the numbers agreed by coincidence of arithmetic, and
`ldLayout_numerals` proved `ldStride = 12` by `decide` from the `def` — a tautology with zero program
contact, unlike §0's `shipped_layout_numerals` where every numeral is an `.eval shipEnv []`.

That is the R5 failure mode (`Preservation.lean:115-124`): a certificate that stays green about a
circuit the program no longer builds.  `ldLayout_anchor_catches_a_width_change` is the control that was
missing, and the anchor object needed no invention — `loadedAddrE` (§8) is already `rfl`-tied to the
frozen body by `gLaRwAtLoaded_is_loadUnload`. -/

/-- The loaded family's address WIDTH, as the program spells it. -/
def ldWidthE : GExpr := .add (.var "wExp") (.var "wMul")

/-- The loaded family's window STRIDE, as the program spells it — character-for-character the
subexpression `loadedAddrE` multiplies `k` by. -/
def ldStrideE : GExpr :=
  .add (.add (.mul (.lit 2) ldWidthE) (.pow (.lit 2) (.div ldWidthE (.lit 2))))
       (.pow (.lit 2) (.sub ldWidthE (.div ldWidthE (.lit 2))))

/-- ★ `loadedAddrE` IS `addrZone + k · ldStrideE`, by `rfl` — so `ldStrideE` is the program's own
stride subexpression and not a re-derivation of it. -/
theorem loadedAddrE_eval (k : Nat) :
    (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.lit k)).eval shipEnv []
      = (GExpr.var "addrZone").eval shipEnv [] + k * ldStrideE.eval shipEnv [] := rfl

/-- **★★★ THE LOADED LAYOUT'S NUMERALS, READ OUT OF THE PROGRAM.**  This is the theorem that fails if
the frozen program's exponent or multiplier window width changes — which is what `ldLayout_numerals`
below could not do. -/
theorem ldLayout_is_program_anchored :
    (GExpr.var "addrZone").eval shipEnv [] = 40
    ∧ ldWidthE.eval shipEnv [] = 3
    ∧ ldStrideE.eval shipEnv [] = ldStride := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★ **…and the whole address family is the program's expression**, at every window. -/
theorem ldAddrBase_is_the_program_expression (k : Nat) :
    (loadedAddrE (.var "wExp") (.var "wMul") (.var "addrZone") (.lit k)).eval shipEnv []
      = ldAddrBase k := by
  rw [loadedAddrE_eval, ldAddrBase_is_program_anchored,
    (ldLayout_is_program_anchored.2).2, ldAddrBase]

/-- ⚠★★★★★ **THE CONTROL THE ANCHOR NEEDED.**  At `wMul = 2` the program's loaded stride is `16` and
its address width `4`, so `ldLayout_is_program_anchored` FAILS — as it must.

Two reasons this is the right mutation.  `wMul` is evaluated nowhere else in the repo, so nothing else
would catch it (`wExp` is caught incidentally by `GE2021Paper.lean:1188`'s `nExp = numMults · wExp`
`#guard`, which is an untrusted evaluator check in any case).  And width `4` is the layout
`Preservation.lean:1627-1635` records as internally BROKEN (`kL = kH = 2` makes the two power-product
blocks overlap) — so without this control the certificate would stay clean about a circuit that is
both not the program's and incoherent. -/
theorem ldLayout_anchor_catches_a_width_change :
    ldWidthE.eval (("wExp", 2) :: ("wMul", 2) :: shipEnv) [] = 4
    ∧ ldStrideE.eval (("wExp", 2) :: ("wMul", 2) :: shipEnv) [] = 16
    ∧ ldStrideE.eval (("wExp", 2) :: ("wMul", 2) :: shipEnv) [] ≠ ldStride := by
  refine ⟨by decide, by decide, by decide⟩

/-- The rest of window `k`'s loaded blocks, at `w = 3`. -/
def ldAncBase (k : Nat) : Nat := ldAddrBase k + 3
def ldPpLow (k : Nat) : Nat := ldAddrBase k + 2 * 3
def ldPpHigh (k : Nat) : Nat := ldPpLow k + 2 ^ 1

/-- **★★★ THE LOADED NUMERALS — the single point of contact, as in §0.** -/
theorem ldLayout_numerals :
    ldStride = 12
    ∧ ldAddrBase 0 = 40 ∧ ldAddrBase 1 = 52
    ∧ ldAncBase 0 = 43 ∧ ldPpLow 0 = 46 ∧ ldPpHigh 0 = 48 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **★★★★★ EVERY ACCUMULATOR-SIDE OBLIGATION HOLDS AT BOTH PASSES.**

`accTop q = q + pieceCount 6 3 · (2·4+1) = q + 18`.  Pass 0 accumulates into `pBase = 0`, pass 1 into
`wBase = 20` (§3), so the two accumulators are `[0,18)` and `[20,38)`.  Both sit strictly below
`addrBase 0 = 40`, and both windows' address and ancilla blocks clear both. -/
theorem ldLayout_works_at_both_passes :
    -- the two accumulator tops
    (0 + pieceCount 6 3 * (2 * 4 + 1) = 18 ∧ 20 + pieceCount 6 3 * (2 * 4 + 1) = 38)
    -- every window's address block is above both
    ∧ (∀ k < 2, ∀ i < 3, 18 ≤ ldAddrBase k + i ∧ 38 ≤ ldAddrBase k + i)
    -- …and so is every window's ancilla block
    ∧ (∀ k < 2, ∀ i < 3, 18 ≤ ldAncBase k + i ∧ 38 ≤ ldAncBase k + i)
    -- and the shipped control clears both
    ∧ (18 ≤ shipCtrl ∧ 38 ≤ shipCtrl) := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ⟨by decide, by decide⟩⟩

/-- **★★★ AND `iter_lt` — the obligation D3 showed FAILS at `19` — holds at `40`, at both passes.**

`WindowGeom.iter_lt` asks that piece `mm`'s addend-block CARRY-IN
`rwAddBase (gSep+1) A mm + (gSep+1)` and PAD `… + (gSep+1-1)` lie below `addrBase`, with
`A = q + pieceCount·pieceLen`.  At `gSep = 3, q = 0` that is `A = 8` and the wires are
`{11,12}` and `{16,17}`, so the largest is `17 < 40`; at `q = 20`, `A = 28` and the largest is
`37 < 40`.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT.**  Was `segBase 3 mm + q` and
`cuccaroAdder.addendIdx (segBase 3 mm) 3 + q` — the interleaved `{0,9}`/`{8,17}` families.  The
second pass is still the binding one and still has the same two-wire slack, so
`ldLayout_second_pass_slack_is_two` below is unaffected. -/
theorem ldLayout_iter_lt_holds_at_both_passes :
    (∀ mm < 2, rwAddBase (3 + 1) (0 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1) < ldAddrBase 0
      ∧ rwAddBase (3 + 1) (0 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1 - 1) < ldAddrBase 0)
    ∧ (∀ mm < 2, rwAddBase (3 + 1) (20 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1) < ldAddrBase 0
      ∧ rwAddBase (3 + 1) (20 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1 - 1) < ldAddrBase 0) := by
  refine ⟨by decide, by decide⟩

/-- ⚠★★ **AND IT IS TIGHT AT THE SECOND PASS.**  `accTop = 38` against `addrBase 0 = 40`: two wires.
The `gLaRwAt` family's `19` had NEGATIVE slack at `q = 20`, which is precisely why D3's objection was
right about that family and wrong about the loaded one.  Recorded so a layout change that widens the
accumulator by three wires fails here rather than silently. -/
theorem ldLayout_second_pass_slack_is_two :
    ldAddrBase 0 - (20 + pieceCount 6 3 * (2 * 4 + 1)) = 2
    ∧ ¬ (20 + pieceCount 6 3 * (2 * 4 + 1) < shipAddrBase 0) := by
  refine ⟨by decide, by decide⟩

/-- ★★ **The loaded regions TILE, as the `gLaRwAt` ones did** — `ppTop k = addrBase (k+1)`, so the
per-window zones are adjacent with no wire unaccounted for.  `ppTop = max(41, 42, 48, 52) = 52`. -/
theorem ldLayout_regions_tile :
    ldAncBase 0 = ldAddrBase 0 + 3
    ∧ ldPpLow 0 = ldAncBase 0 + 3
    ∧ ldPpHigh 0 + 2 ^ 2 = ldAddrBase 1 := by
  refine ⟨by decide, by decide, by decide⟩


/-! ### §11b. ★★★★★ THE ∀-`k` ARGUMENT WITNESS, AT THE LOADED NUMBERS

D3's second half: Step 8's `shipped_WindowArgs` is at `j = 0` with `.lit` arguments, so an ∀-`k`
instantiation from it would be *the same window repeated* — the wrong circuit
(`Fold/WorkspaceAt.qromX_is_window_independent` exists to record exactly that).

★ §11b is the ∀-`k` version, at `GExpr`s that MENTION `.var "k"`.  So the address family genuinely moves
with the window, and the witness is one theorem covering every `k` rather than a numeral. -/

/-- Window `k`'s loaded address base, as a `GExpr` that MENTIONS `k`. -/
def ldAddrBaseE : GExpr := .add (.lit 40) (.mul (.var "k") (.lit 12))
def ldAncBaseE : GExpr := .add ldAddrBaseE (.lit 3)
def ldPpLowE : GExpr := .add ldAddrBaseE (.lit 6)
def ldPpHighE : GExpr := .add ldPpLowE (.lit 2)

/-! #### The eval bridges — `rfl`, and that is the whole fix

The `omega` failure an earlier draft hit was asking `omega` to see through a `List.find?`.  It never had
to: the lookup reduces DEFINITIONALLY, so a `rfl` equation plus `rw` puts a numeral-shaped term in front
of it.  ★ Worth remembering: *`omega` cannot unfold, but `rfl` can* — when an atom is opaque to `omega`,
the question is which rewrite names it, not whether it reduces.

⚠★★ The environment TAIL and the `ArrEnv` are both variables.  Not generality for its own sake: two
later revisions needed exactly that.  `WindowGeom` builds its own environment as
`rwEnvOf bits gSep (gSep + 1) q`, so the tail arrives as `rwEnvOf 6 3 (3 + 1) q` — defeq to
`rwEnvOf 6 3 4 0` at the first pass but not syntactically equal, and every pinned `rw`/`simp only`
silently failed to fire.  **A bridge lemma should mention only what it depends on**, and these depend on
the HEAD binding alone. -/
theorem ldAddrBaseE_at (j : Nat) (E : VarEnv) (A : ArrEnv) :
    ldAddrBaseE.eval (("k", j) :: E) A = 40 + j * 12 := rfl

theorem ldAncBaseE_at (j : Nat) (E : VarEnv) (A : ArrEnv) :
    ldAncBaseE.eval (("k", j) :: E) A = 40 + j * 12 + 3 := rfl

theorem ldPpLowE_at (j : Nat) (E : VarEnv) (A : ArrEnv) :
    ldPpLowE.eval (("k", j) :: E) A = 40 + j * 12 + 6 := rfl

theorem ldPpHighE_at (j : Nat) (E : VarEnv) (A : ArrEnv) :
    ldPpHighE.eval (("k", j) :: E) A = 40 + j * 12 + 6 + 2 := rfl

/-! ⚠ A convenience lemma `ldAddrBaseE_eval` tying the `GExpr` family to §11's `Nat` family stood here
and was removed: `omega` cannot see through the `List.find?` of a `.var` lookup, so it needed either a
`show` at the reduced form or a rewrite chain, and neither earns its place.  §11b's obligations do not
need it — they are all of the form `x ≤ x + c` with the eval as an OPAQUE ATOM, which is the cheaper
route and the one below. -/

/-- **★★★★★ THE ARGUMENT CONDITIONS HOLD AT EVERY WINDOW, at the loaded layout.**

∀-`k`, at `GExpr`s mentioning `.var "k"` — not a numeral repeated.  The two `AvoidsB` fields use the
`Footprint.shipped_low_ok` pattern (`AvoidsB` is a `def` returning `Prop`, not `Decidable`), and the two
ordering fields are `omega` after the address family's eval. -/
theorem ldWindowArgs (k : Nat) (q : Nat) (tOffE : GExpr) (hjt : "j" ∉ tOffE.freeVars []) :
    WindowArgs k 6 3 q (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE ldPpHighE
      (.lit 900) where
  pp :=
    { avoidL := by
        intro pr hpr
        simp only [GE2021UnlookupFootprint.sigmaPP, List.mem_cons, List.not_mem_nil,
          or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> decide
      avoidH := by
        intro pr hpr
        simp only [GE2021UnlookupFootprint.sigmaPP, List.mem_cons, List.not_mem_nil,
          or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> decide
      arrL := by decide
      arrH := by decide
      -- `kLE (.lit 3) = 3/2 = 1` and `kHE (.lit 3) = 3 - 3/2 = 2`, independent of the env — but
      -- `decide` refuses while a free `k` sits in the environment, so give the reduced bounds directly.
      kL_pos := by simp only [GE2021UnlookupBodies.kLE, GExpr.eval]; decide
      kH_pos := by simp only [GE2021UnlookupBodies.kHE, GExpr.eval]; decide
      -- ⚠ Both orderings go through the §11c bridges rather than a `show` at the reduced form.  The
      -- `show` version pinned the environment tail to `q = 0` and had to be replaced when pass 1
      -- arrived — the same lesson as the bridges themselves: name only what you depend on.
      leL := by
        simp only [ldAddrBaseE_at, ldPpLowE_at]
        omega
      leH := by
        simp only [GE2021UnlookupBodies.hiAddrE, GExpr.eval, ldAddrBaseE_at, ldPpHighE_at]
        omega }
  lowI := by decide
  lowS := by decide
  highI := by decide
  highS := by decide
  ja := by decide
  jt := hjt
  jc := by decide

/-- ⚠★★ **AND THE FAMILY REALLY MOVES.**  `ldAddrBaseE` evaluates to a DIFFERENT base at `k = 0` and
`k = 1`, so §11b is not `shipped_WindowArgs` in disguise — which is the defect D3 warned about
(`qromX_is_window_independent` is the recorded instance of a witness that looked ∀-`k` and was not). -/
theorem ldWindowArgs_is_window_dependent :
    ldAddrBaseE.eval (("k", 0) :: rwEnvOf 6 3 4 0) []
      ≠ ldAddrBaseE.eval (("k", 1) :: rwEnvOf 6 3 4 0) [] := by decide

/-! ### §11c. ★★★★★ THE ∀-WINDOW WIRE FRAMES, AT THE LOADED LAYOUT

§11b gave the ARGUMENT conditions ∀-`k`, and those are syntactic (binder-freeness) plus two orderings.
The GEOMETRY conditions — `WireFramed`'s five fields, for every wire a window must not disturb — are
where the window index actually does arithmetic work, and they are what `WindowGeom` consumes.

★ Three families, and the result worth stating is that **two of the three hold at EVERY window with no
bound at all**, while the third does not:

| family | wires | ∀-window? |
|---|---|---|
| addresses | `ldAddrBase n + i`, `i < 3`, every `n` — including the running one | ✓ unconditional |
| other windows' ancillas | `ldAncBase n + i`, `n ≠ j` | ✓ unconditional |
| the sub-tree control | `900` | ✗ **needs `ppTop j ≤ 900`** |

`ld_ctrl_frame_fails_at_window_71` exhibits the failure and it is not marginal: at `j = 71` the control
wire IS window 71's high power-product base, so the release WRITES it.  The bound is load-bearing, not
decoration — the same shape as the R1 defect (`WindowInv.ctrl_below`) one level up, found the same way.

⚠ The layout numerals `5 2 2 3 9` (word width, `posBase`, `posStride`, `segLen`, `segStride`) are
`shipped_layout_numerals`'s, and `40`/`12` are `ldLayout_numerals`'s.  They are literals here because
`fullEnvG`'s `List.find?` does not reduce for `omega` — the anchoring is those two theorems. -/

/-! #### The eval bridges — `rfl`, and that is the whole fix

The `omega` failure that §11b's removed convenience lemma ran into was asking `omega` to see through a
`List.find?`.  It never had to: the lookup reduces DEFINITIONALLY, so a `rfl` equation plus `rw` puts a
numeral-shaped term in front of `omega`.  ★ Worth remembering: *`omega` cannot unfold, but `rfl` can* —
when an atom is opaque to `omega`, the question is which rewrite names it, not whether it reduces.

⚠★★ And the TAIL is a variable `E`, not `rwEnvOf 6 3 4 0`.  That is not generality for its own sake: the
first version pinned the tail, and `WindowGeom` builds its own environment as `rwEnvOf bits gSep
(gSep + 1) q` — so the tail arrives as `rwEnvOf 6 3 (3 + 1) 0`, which is DEFEQ to `rwEnvOf 6 3 4 0` but
not syntactically equal, and every `rw`/`simp only` silently failed to fire.  This is the third time in
this development that `gSep + 1` versus `4` has cost a build.  **A bridge lemma should mention only what
it depends on** — these depend on the HEAD binding alone. -/

/-- ★ **The window's whole workspace top** — the four-way `max` collapses to `addrBase + 12`, which is
exactly the stride.  So consecutive windows ABUT: `ppTop j = ldAddrBase (j+1)`, at every `j`.  §11's
`ldLayout_regions_tile` said this at `j = 0`; this says it at every window. -/
theorem ldPpTop_at (j : Nat) (E : VarEnv) :
    ppTop (("k", j) :: E) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE
      = 40 + j * 12 + 12 := by
  simp only [ppTop, GE2021UnlookupBodies.kLE, GE2021UnlookupBodies.kHE,
    GE2021UnlookupBodies.hiAddrE, GExpr.eval, ldAddrBaseE_at, ldPpLowE_at, ldPpHighE_at]
  -- `norm_num` resolves the two powers AND the four-way `max` in one pass; no `omega` is needed.
  norm_num

/-- ★★ **The consequence, as the tiling fact**: window `j`'s workspace ends exactly where window
`j+1`'s addresses begin.  This is what makes the address family unconditionally framed. -/
theorem ldPpTop_abuts_next (j : Nat) (E : VarEnv) :
    ppTop (("k", j) :: E) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE
      = ldAddrBase (j + 1) := by
  rw [ldPpTop_at]
  simp only [ldAddrBase, ldStride]
  omega

/-- The word register lives entirely BELOW the address zone.  One fact, and it discharges
`off_read_word` and `off_word` for every address-zone wire at every window.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT.**  The word family was `posSeg (q+2) 9 2 3`, i.e. the
INTERLEAVED `{q+2, q+4, q+6, q+11, q+13}`; the shipped read writes `posSeg (q + pieceCount·pieceLen)
(pieceLen+1) 1 gSep`, i.e. `{q+8, q+9, q+10, q+13, q+14}` at `q = 0`.  Both are below `40`, so the
CONCLUSION is unchanged — which is exactly why this lemma kept passing about the wrong register.

⚠ `RunwayChain/Layout.pos_lt_addrBase` can no longer be cited: it is itself stated at the
interleaved `posSeg (qStart + 2) (2·pieceLen + 1) 2 gSep` and is now stale.  Left alone (it is
outside this repair's blast radius) and REPORTED; the four-case arithmetic is done directly here. -/
theorem ld_word_lt_addrZone_at (q : Nat) (hq : q ≤ 20) (jj : Nat) (h : jj < 5) :
    posSeg (q + pieceCount 6 3 * 4) shipSegStride shipPosStride shipSegLen jj < 40 := by
  show posSeg (q + 2 * 4) 5 1 3 jj < 40
  simp only [posSeg]
  interval_cases jj <;> omega

/-- The first pass, as an instance — `q = 0`.  ★ This IS `shipPos`, definitionally: §0's word family
is the loaded chain's word family, which is the point of there being no `ldPos`. -/
theorem ld_word_lt_addrZone (jj : Nat) (h : jj < 5) :
    posSeg shipPosBase shipSegStride shipPosStride shipSegLen jj < 40 := by
  have := ld_word_lt_addrZone_at 0 (by omega) jj h
  show posSeg shipPosBase shipSegStride shipPosStride shipSegLen jj < 40
  exact this

/-- The literal-argument instance of the LIBRARY bridge `wAt_eq_posSeg` — reused, not reproved. -/
theorem ld_wAt_at (env : VarEnv) (aenv : ArrEnv) (a : Nat) (jj : Nat) :
    wAt env aenv (.lit a) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride) jj
      = posSeg a shipSegStride shipPosStride shipSegLen jj :=
  wAt_eq_posSeg env aenv _ _ _ _ a shipPosStride shipSegLen shipSegStride jj rfl rfl rfl rfl

/-- The accumulator's span, as a numeral `omega` can use: `pieceCount 6 3 * (2·4+1) = 18`. -/
theorem ld_acc_span : pieceCount 6 3 * (2 * 4 + 1) = 18 := shipped_adder_bound.1

/-- **★★★★★ EVERY WINDOW'S ADDRESS WIRES ARE FRAMED BY EVERY WINDOW'S BODY.**

At every `j` (the running window) and every `n` (the wire's window) — no bound, no `n ≠ j` side
condition.  The release's two routes split on `n ≤ j` versus `n > j`, and `ldPpTop_abuts_next` is why the
upper route has no slack to lose: window `j`'s workspace stops exactly at `ldAddrBase (j+1)`. -/
theorem ldWireFramed_addr (j n i : Nat) (hi : i < 3) (q : Nat) (hq : q ≤ 20) (aenv : ArrEnv)
    (tOffE : GExpr) :
    WireFramed j 6 3 4 q aenv 5 (q + pieceCount 6 3 * 4) shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit (q + pieceCount 6 3 * 4)) (.lit shipPosStride) (.lit shipSegLen)
      (.lit shipSegStride)
      (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE ldPpHighE 3 (.lit 900) 0
      (ldAddrBase n + i) where
  off_read_word := by
    intro jj hjj
    have hw := ld_word_lt_addrZone_at q hq jj hjj
    simp only [ldAddrBase, ldStride]
    omega
  off_read_anc := by
    intro ii hii
    rw [ldAncBaseE_at]
    simp only [ldAddrBase, ldStride]
    omega
  off_acc := by
    rw [ld_acc_span]
    simp only [ldAddrBase, ldStride]
    omega
  off_release := by
    rw [ldPpLowE_at, ldPpHighE_at, ldPpTop_at]
    simp only [ldAddrBase, ldStride]
    omega
  off_word := by
    intro jj hjj
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at]
    have hw := ld_word_lt_addrZone_at q hq jj hjj'
    simp only [ldAddrBase, ldStride]
    omega

/-- **★★★★★ THE OTHER WINDOWS' ANCILLAS ARE FRAMED, at every window.**

`n ≠ j` is the only side condition, and it is not slack: at `n = j` the read CLEARS the ancillas, so the
frame is FALSE there and the running window's ancillas go through §17's value route instead
(`windowBody_preserves_own_anc_clean`).  `ld_own_ancilla_is_not_framed` records that. -/
theorem ldWireFramed_anc (j n i : Nat) (hne : n ≠ j) (hi : i < 3) (q : Nat) (hq : q ≤ 20)
    (aenv : ArrEnv) (tOffE : GExpr) :
    WireFramed j 6 3 4 q aenv 5 (q + pieceCount 6 3 * 4) shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit (q + pieceCount 6 3 * 4)) (.lit shipPosStride) (.lit shipSegLen)
      (.lit shipSegStride)
      (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE ldPpHighE 3 (.lit 900) 0
      (ldAncBase n + i) where
  off_read_word := by
    intro jj hjj
    have hw := ld_word_lt_addrZone_at q hq jj hjj
    simp only [ldAncBase, ldAddrBase, ldStride]
    omega
  off_read_anc := by
    intro ii hii
    rw [ldAncBaseE_at]
    simp only [ldAncBase, ldAddrBase, ldStride]
    omega
  off_acc := by
    rw [ld_acc_span]
    simp only [ldAncBase, ldAddrBase, ldStride]
    omega
  off_release := by
    rw [ldPpLowE_at, ldPpHighE_at, ldPpTop_at]
    simp only [ldAncBase, ldAddrBase, ldStride]
    omega
  off_word := by
    intro jj hjj
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at]
    have hw := ld_word_lt_addrZone_at q hq jj hjj'
    simp only [ldAncBase, ldAddrBase, ldStride]
    omega

/-- **★★★ THE CONTROL WIRE IS FRAMED — under an explicit bound, taken as a HYPOTHESIS.**

⚠★★★ **CORRECTED after an audit.**  This first read `hj : 40 + j·12 + 12 ≤ 900` — i.e. `j ≤ 70` — with
prose saying the tree "has room for about `900/12` windows before that stops being true".  **That prose
was false and the hypothesis was correspondingly too strong.**  The frame fails at EXACTLY ONE window
index.  Below `71` the workspace top clears the control (`ppTop ≤ 892`); above `71` the workspace BASE
has passed it (`ppLow ≥ 910`), so the release's LOWER route applies again.  Only at `j = 71` is the
control strictly inside `[ppLow, ppTop)`.

So the honest hypothesis is `j ≠ 71`, and `ld_ctrl_frame_holds_everywhere_else` is the theorem that says
so.  Recorded because the shape of the error is the recurring one: the arithmetic was right, the
GENERALISATION from it ("so it fails for all large `j`") was invented, and the too-strong hypothesis
propagated into three downstream statements before an audit asked. -/
theorem ldWireFramed_ctrl (j : Nat) (hj : j ≠ 71) (q : Nat) (hq : q ≤ 20) (aenv : ArrEnv)
    (tOffE : GExpr) :
    WireFramed j 6 3 4 q aenv 5 (q + pieceCount 6 3 * 4) shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit (q + pieceCount 6 3 * 4)) (.lit shipPosStride) (.lit shipSegLen)
      (.lit shipSegStride)
      (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE ldPpHighE 3 (.lit 900) 0 900 where
  off_read_word := by
    intro jj hjj
    have hw := ld_word_lt_addrZone_at q hq jj hjj
    omega
  off_read_anc := by
    intro ii hii
    rw [ldAncBaseE_at]
    omega
  off_acc := by
    rw [ld_acc_span]
    omega
  off_release := by
    -- `j ≤ 70` takes the UPPER route (`ppTop ≤ 892`), `j ≥ 72` the LOWER one (`ppLow ≥ 910`).
    rw [ldPpLowE_at, ldPpHighE_at, ldPpTop_at]
    omega
  off_word := by
    intro jj hjj
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at]
    have hw := ld_word_lt_addrZone_at q hq jj hjj'
    omega

/-- ★ **The side condition holds at the shipped `numWin = 2`** — so `ldWireFramed_ctrl` is instantiable
where the program runs, and the hypothesis is not a way of avoiding the obligation. -/
theorem ld_ctrl_bound_holds_at_shipped (j : Nat) (hj : j < 2) : j ≠ 71 := by omega

/-- ★★★ **THE FRAME HOLDS AT EVERY WINDOW BUT ONE** — the accurate form of what the too-strong bound
used to assert.  Both of the release's routes are exercised: below `71` by the upper route, above `71`
by the lower one. -/
theorem ld_ctrl_frame_holds_everywhere_else (j : Nat) (hj : j ≠ 71) :
    (900 < ldPpLowE.eval (("k", j) :: rwEnvOf 6 3 4 0) []
       ∧ 900 < ldPpHighE.eval (("k", j) :: rwEnvOf 6 3 4 0) [])
    ∨ ppTop (("k", j) :: rwEnvOf 6 3 4 0) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE ≤ 900 := by
  rw [ldPpLowE_at, ldPpHighE_at, ldPpTop_at]
  omega

/-- ⚠★ **…and both routes are really used**, so the disjunction above is not one route in disguise:
at `j = 70` only the upper route holds, at `j = 72` only the lower. -/
theorem ld_ctrl_both_routes_are_live :
    ¬ (900 < ldPpLowE.eval (("k", 70) :: rwEnvOf 6 3 4 0) [])
    ∧ ¬ (ppTop (("k", 72) :: rwEnvOf 6 3 4 0) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE ≤ 900) := by
  refine ⟨by decide, by decide⟩

/-- ⚠★★★★★ **AND IT REALLY FAILS WITHOUT THE BOUND — the control wire IS window 71's high
power-product base.**

`ldPpHigh 71 = 46 + 852 + 2 = 900`.  So at `j = 71` the release's high block starts AT the control wire
and writes it: neither `off_release` route survives, because the wire is above `ppLow` and below `ppTop`.

★ This is the negative control the standing rule demands (pair every band assertion with a control on
the adjacent band).  Without it `ldWireFramed_ctrl`'s hypothesis reads as bookkeeping; with it, the
hypothesis IS the statement that the control sits outside a window's workspace.

⚠ **This control is EXACT, and an earlier version of the prose here was not.**  It said the tree "has
room for only about `900 / 12` windows before that stops being true" — false: `j = 71` is the ONLY
failing index, because at `j ≥ 72` the workspace base has passed the control and the lower route applies
again (`ld_ctrl_frame_holds_everywhere_else`).  A negative control paired with an over-general reading of
itself is still a claim stronger than its theorem. -/
theorem ld_ctrl_frame_fails_at_window_71 :
    ldPpHighE.eval (("k", 71) :: rwEnvOf 6 3 4 0) [] = 900
    ∧ ¬ ((900 < ldPpLowE.eval (("k", 71) :: rwEnvOf 6 3 4 0) []
            ∧ 900 < ldPpHighE.eval (("k", 71) :: rwEnvOf 6 3 4 0) [])
          ∨ ppTop (("k", 71) :: rwEnvOf 6 3 4 0) (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE ≤ 900) := by
  refine ⟨by decide, by decide⟩

/-- ⚠★★ **The running window's OWN ancillas are not framed** — `ldWireFramed_anc`'s `n ≠ j` is
load-bearing.  At `n = j` the wire lies strictly inside the gap between the address top and the
power-product blocks, which is exactly where the read's AND-tree ancillas live and get CLEARED. -/
theorem ld_own_ancilla_is_not_framed (j : Nat) :
    ppAddrTop (("k", j) :: rwEnvOf 6 3 4 0) (.lit 3) ldAddrBaseE ≤ ldAncBase j
    ∧ ldAncBase j < ppBlockLo (("k", j) :: rwEnvOf 6 3 4 0) ldPpLowE ldPpHighE := by
  constructor
  · simp only [ppAddrTop, GE2021UnlookupBodies.kLE, GE2021UnlookupBodies.kHE,
      GE2021UnlookupBodies.hiAddrE, GExpr.eval, ldAddrBaseE_at, ldAncBase, ldAddrBase, ldStride]
    omega
  · simp only [ppBlockLo, ldPpLowE_at, ldPpHighE_at, ldAncBase, ldAddrBase, ldStride]
    omega

/-! ### §11d. ★★★★★ THE ∀-WINDOW `WindowGeom` — the whole geometry bundle, at every window

Step 8's `shipped_WindowGeom` is at `j = 0` with seventeen `decide`s.  This is the same seventeen fields
at a SYMBOLIC window index, which is what an instantiation of `windowBody_preserves_WindowInv` over the
fold actually needs — and per D3 it is a different theorem, not a re-statement: a witness at one numeral
cannot be instantiated at `k` without becoming the same window repeated.

★ The three `WireFramed` fields come straight from §11c, so §11d is fourteen fields of arithmetic plus
three citations.  **That is the payoff of having factored `WireFramed` out**: at `j = 0` the frames were
`decide`; at symbolic `j` they are the only fields that need a real argument, and they were already
done once. -/

/-- The addend region's one out-of-word index, as a numeral.

⚠ **RE-KEYED**: was `runwayAddendIdx 3 0 5 = 15`, the interleaved spelling.  The value `15` is
UNCHANGED — the seam wire is the same qubit under both maps — so this is a case where only the
spelling was stale, and `shipped_high_clean_wire` still supplies it verbatim. -/
theorem ld_addend_idx : rwAddIdx (3 + 1) (0 + pieceCount 6 3 * (3 + 1)) 3 5 = 15 :=
  shipped_high_clean_wire.1

/-- The accumulator span in `WindowGeom`'s spelling (`2·(gSep+1)+1`) rather than `WireFramed`'s
(`2·pieceLen+1`).  ⚠ The two are the same number by different routes and `rw` does not identify them —
recording it because it cost a build. -/
theorem ld_acc_span' : pieceCount 6 3 * (2 * (3 + 1) + 1) = 18 := by decide

/-- The ACCUMULATOR's two carry-in and two addend-top wires also live below the address zone.  Same
shape as `ld_word_lt_addrZone`, and together those two lemmas are the entire content of `iter_anc`,
`iter_lt` and `word_lt`: **one half-space separates the arithmetic registers from the lookup tree.** -/
theorem ld_seg_lt_addrZone (mm : Nat) (hmm : mm < 2) :
    rwAddBase (3 + 1) (0 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1) < 40
    ∧ rwAddBase (3 + 1) (0 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1 - 1) < 40 :=
  -- ★ REUSED: this is `ldLayout_iter_lt_holds_at_both_passes`'s FIRST pass, 340 lines above, at
  -- `ldAddrBase 0 = 40`.  An audit found the `interval_cases` version was a duplicate of it.
  -- ⚠ RE-KEYED with it: the guarded wires are the addend block's carry-in and pad
  -- (`{11,12,16,17}`), not the interleaved `segBase`/`addendIdx` pair (`{0,9}` and `{8,17}`).
  ldLayout_iter_lt_holds_at_both_passes.1 mm hmm

/-! ★★ **No `ldPos`.**  The loaded chain moves only the ADDRESS ZONE (`19 → 40`); the word register and
the accumulator are at the same wires in both chains, so §0's `shipPos` is already the loaded word
family and `shipped_WindowDict` transfers verbatim.  Minting a second copy would have forced a second
dictionary witness for a function that is definitionally the first one. -/

/-- **★★★★ `AddendFramed` AT EVERY WINDOW.**  Only `x = 5` is in range (`Wc = 5 ≤ x < pcg = 6`), and
`rwAddIdx 4 8 3 5 = 15` sits inside the accumulator — below every window's workspace.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT — this was a SIXTH copy of the read's output layout.**
The four layout arguments were the interleaved `posBase = 2, posStride = 2, segLen = 3,
segStride = 9`; they are now §0's named `shipPosBase/shipPosStride/shipSegLen/shipSegStride`
(`= 8, 1, 3, 5`), which is what `gLaRunwayAt` actually passes.  Named rather than retyped so that a
seventh copy cannot drift. -/
theorem ldAddendFramed (j : Nat) (aenv : ArrEnv) :
    AddendFramed 6 3 0 5 6 aenv 5 shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      ldAncBaseE ldPpLowE ldPpHighE (("k", j) :: rwEnvOf 6 3 4 0) 3 where
  pcg_eq := by decide
  read_pos := by decide
  read_anc := by
    intro x hx hx' i hi
    have hx5 : x = 5 := by omega
    subst hx5
    rw [ldAncBaseE_at, ld_addend_idx]
    omega
  rel_word := by
    intro x hx hx' jj hjj
    have hjj' : jj < 5 := hjj
    have hx5 : x = 5 := by omega
    subst hx5
    rw [ld_wAt_at, ld_addend_idx]
    have hw := ld_word_lt_addrZone jj hjj'
    interval_cases jj <;> decide
  rel_below := by
    intro x hx hx'
    have hx5 : x = 5 := by omega
    subst hx5
    rw [ldPpLowE_at, ldPpHighE_at, ld_addend_idx]
    omega

/-- **★★★★★ THE WHOLE GEOMETRY BUNDLE, AT EVERY WINDOW.**

Seventeen fields at a symbolic `j`.  The running window is `m := j` — that identification is the point of
the bundle's `m` parameter, and `anc_at`/`anc_wire` are the two fields that see it (`anc_at` needs the
running window's ancilla base; `anc_wire` needs `n ≠ m`, i.e. the OTHER windows').

The single hypothesis is §11c's control side condition `j ≠ 71`.  ★ It is the only thing in the whole
geometry that is not ∀-window, it excludes exactly one index, and
`ld_ctrl_frame_fails_at_window_71` is why it has to be stated at all.

⚠★★ **`tOffE` carries NO hypothesis here, and the compiler is what established that.**  A draft passed
`"j" ∉ tOffE.freeVars []` through from `WindowArgs`; Lean reported it unused in all seventeen fields.
So the table offset is inert in the geometry *as a theorem*, not as my reading of the definitions —
which is a better form of the same claim, and the reason the generalisation over `tOffE` was free. -/
theorem ldWindowGeom (j : Nat) (hj : j ≠ 71) (aenv : ArrEnv) (tOffE : GExpr) :
    WindowGeom j 6 3 0 5 3 2 6 j 3 aenv shipPosBase shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE ldPpHighE (.lit 900) 0 900
      shipPos ldAddrBase ldAncBase where
  W_at := rfl
  d_at := rfl
  anc_at := by
    rw [ldAncBaseE_at]
    simp only [ldAncBase, ldAddrBase, ldStride]
  ctrl_wire := ldWireFramed_ctrl j hj 0 (by decide) aenv tOffE
  addr_wire := by
    intro pr hpr
    exact ldWireFramed_addr j pr.1 pr.2 hpr.2 0 (by decide) aenv tOffE
  anc_wire := by
    intro pr hpr
    exact ldWireFramed_anc j pr.1 pr.2 hpr.2.1 hpr.2.2 0 (by decide) aenv tOffE
  own_acc := by
    intro i hi
    right
    rw [ldAncBaseE_at, ld_acc_span']
    omega
  own_gap := by
    intro i hi
    rw [ldAncBaseE_at]
    refine ⟨?_, ?_⟩
    · simp only [ppAddrTop, GE2021UnlookupBodies.kLE, GE2021UnlookupBodies.kHE,
        GE2021UnlookupBodies.hiAddrE, GExpr.eval, ldAddrBaseE_at]
      omega
    · simp only [ppBlockLo, ldPpLowE_at, ldPpHighE_at]
      omega
  own_res := by
    -- ★ REUSED: `resetStage_notMem_wires` reduces "off the reset stage" to "not a word position",
    -- which is `ld_word_lt_addrZone` again.  No new wire-set reasoning.
    intro i hi
    refine GE2021UnlookupWorkspaceAt.resetStage_notMem_wires _ _ _ _ _ _ _ _ (fun kk hkk => ?_)
    have hkk' : kk < 5 := hkk
    rw [ld_wAt_at, ldAncBaseE_at]
    have hw := ld_word_lt_addrZone kk hkk'
    omega
  addend := ldAddendFramed j aenv
  iter_word := by decide
  iter_anc := by
    intro mm hmm i hi
    -- ⚠ `pieceCount 6 3` is not a literal to `interval_cases`; naming it `< 2` (defeq) unblocks it.
    have hmm' : mm < 2 := hmm
    have hs := ld_seg_lt_addrZone mm hmm'
    rw [ldAncBaseE_at]
    omega
  iter_lt := by
    intro mm hmm
    have hmm' : mm < 2 := hmm
    have hs := ld_seg_lt_addrZone mm hmm'
    rw [ldAddrBaseE_at]
    omega
  iter_relword := by
    intro mm hmm jj hjj
    have hmm' : mm < 2 := hmm
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at]
    interval_cases mm <;> interval_cases jj <;> refine ⟨by decide, by decide⟩
  word_inj := by
    intro a b ha hb
    have ha' : a < 5 := ha
    have hb' : b < 5 := hb
    rw [ld_wAt_at, ld_wAt_at]
    interval_cases a <;> interval_cases b <;> decide
  word_lt := by
    intro jj hjj
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at, ldAddrBaseE_at]
    have hw := ld_word_lt_addrZone jj hjj'
    omega
  word_eqs := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠★★ **AND IT IS NOT `shipped_WindowGeom` INSTANTIATED.**  The address family really moves with the
window, so `ldWindowGeom 0` and `ldWindowGeom 1` are conditions on DISJOINT wire sets — which is what D3
said a `j = 0` witness could not give.  §11's `ldLayout_regions_tile` and §11c's `ldPpTop_abuts_next`
supply the disjointness; this records that the two instances differ at all. -/
theorem ldWindowGeom_instances_are_disjoint :
    ldAddrBase 0 ≠ ldAddrBase 1 ∧ ldAncBase 0 ≠ ldAncBase 1
    ∧ (∀ i, i < 3 → ldAddrBase 0 + i < ldAddrBase 1) := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### §11e. ★★★★★ `hstep` — ONE WINDOW OF THE LOADED CHAIN PRESERVES `WindowInv`, AT EVERY WINDOW

The theorem the last four sections were for, and it is three citations wide:

    windowBody_preserves_WindowInv  ←  shipped_WindowDict   (§18, REUSED unchanged)
                                    ←  ldWindowArgs         (§11b)
                                    ←  ldWindowGeom         (§11d)

★ `shipped_WindowDict` is reused verbatim, at `pieceLen = gSep + 1` instead of `4` — the dictionary is
about the WORD and ACCUMULATOR, which the loaded chain does not move.  So of Step 8's three bundles,
exactly the two that mention the address zone needed loaded versions.  **That split is the design
working**: the bundles were cut along the layout boundary, so relayouting the circuit invalidated two
of three and left the third alone.

⚠ Scope, stated precisely.  This is the INDUCTIVE STEP of the window fold on the `Circ.denote` rail, at
the loaded layout, at every window index except `71`.  It is not the fold — composing
it over `k < numWin` is `mulAddFold_accumulates_inv`'s job and §7's `mulAddFoldLoaded_is_library`
records that the two families are distinct gadgets.  And `denote` sends `.H`/`.Rz` to the identity, so
nothing here sees a phase. -/
/-! #### ★★★★★ THE TABLE OFFSET, and why `.lit 0` was the wrong instance

⚠ An audit found §11b–§11e ran the read at `tOffE = .lit 0` and `aenv = []`.  The frozen program's
offset is `((2m + pass)·numWin + k)·tSize` (`GE2021Paper.lean:362-363`) — **the one argument of the
shipped read that genuinely moves with the window** — so a witness at `.lit 0` shares ONE table slice
across every window, and an empty `ArrEnv` erases the lookup table entirely.  Neither makes a theorem
false, and both make it a theorem about a circuit the program does not build: the R5 mode again, in the
two argument slots nobody had looked at.

★ The repair costs nothing, and that is the interesting part.  **`tOffE` is inert in the entire
geometry**: `WireFramed` never mentions it, and `WindowArgs`'s only condition on it is
`jt : "j" ∉ tOffE.freeVars []`.  Likewise every layout argument here is a `.lit`, so every `eval` is
`aenv`-independent.  So §11c–§11g are now stated ∀ `aenv` and ∀ `tOffE` satisfying that one condition —
strictly more general than the `.lit 0`/`[]` version, at the cost of threading two parameters. -/

/-- The program's own table-slice offset for the loaded chain: `((2m + pass)·numWinMul + k)·tSize`.
⚠ 2026-08-13: the stride is `numWinMul`, not `numWin` — see the parameter-split note at
`GE2021Paper.lean:385`.  With `k < numWinMul` a stride of `numWin < numWinMul` ALIASES table slices
across passes, so the stride had to move with the loop bound. -/
def ldTOffE : GExpr :=
  .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass")) (.var "numWinMul")) (.var "k"))
       (.var "tSize")

/-- **★★★ …and it IS the frozen program's subterm, by `rfl`** — §7's anchor with the offset named, so
`ldTOffE` is not a transcription of the program's expression but the expression itself. -/
theorem ldTOffE_is_the_program_offset :
    ((FormalRV.Shor.Program.GE2021Paper.ge2021Gadgets.find "gMultiplyAddRwLoaded").map (·.body))
      = some (mulAddFold (.var "numWinMul")
          (Circ.call "gLaRwAtLoaded"
            [ .var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen"
            , .add (.var "pBase")
                (.mul (.mod (.add (.var "m") (.var "pass")) (.lit 2))
                  (.sub (.var "wBase") (.var "pBase")))
            , .add (.var "pBase")
                (.mul (.mod (.add (.add (.var "m") (.var "pass")) (.lit 1)) (.lit 2))
                  (.sub (.var "wBase") (.var "pBase")))
            , .var "addrZone", .var "eBase", .var "eWin", .var "m", .var "k", .var "ctrl"
            , ldTOffE, .var "cb" ] MapExpr.idM)) := rfl

/-- ⚠★★★ **The offset really does move with the window** — it mentions `"k"`.  This is what `.lit 0`
did not, and it is the sharpest form of D3's objection: the read's table SLICE, not just its address
family, has to be window-dependent for the ∀-`k` object to be the program's. -/
theorem ldTOffE_is_window_dependent : "k" ∈ ldTOffE.freeVars [] := by decide

/-- …and it satisfies the single condition the geometry imposes on it. -/
theorem ldTOffE_is_j_free : "j" ∉ ldTOffE.freeVars [] := by decide

/-- ⚠★ **`.lit 0` satisfies `jt` too, and moves with nothing** — so `jt` alone never distinguished the
program's offset from the degenerate one.  That is why the fix is generality plus this control, not a
stronger field. -/
theorem lit_zero_offset_is_window_independent :
    "j" ∉ (GExpr.lit 0).freeVars [] ∧ "k" ∉ (GExpr.lit 0).freeVars [] := by
  refine ⟨by decide, by decide⟩

/-- ★ **The loaded window body, named once**, at an arbitrary table offset.  Ten arguments appearing in
four statements is four chances to mistype one; naming it also makes the fold in §11g readable. -/
def ldWindowBodyC (posBase : Nat) (tOffE : GExpr) : Circ :=
  windowBody
    (qromXE 5 posBase shipPosStride shipSegLen shipSegStride ldAddrBaseE ldAncBaseE tOffE 3
      (.lit 900) 0)
    (.lit 5) (.lit posBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
    (.lit 3) ldAddrBaseE ldPpLowE ldPpHighE tOffE

/-- The loaded chain's per-window invariant, named once for the same reason. -/
abbrev LdInv (addrVal : Nat → Nat → Bool) (s : DState) : Prop :=
  WindowInv 5 3 2 6 3 0 18 64 900 shipPos ldAddrBase ldAncBase addrVal s

theorem ldWindowBody_preserves_WindowInv (j : Nat) (hj : j ≠ 71) (aenv : ArrEnv) (tOffE : GExpr)
    (hjt : "j" ∉ tOffE.freeVars []) (addrVal : Nat → Nat → Bool) (s : DState)
    (I : LdInv addrVal s) :
    LdInv addrVal
      (Circ.denote (("k", j) :: rwEnvOf 6 3 (3 + 1) 0) aenv (ldWindowBodyC shipPosBase tOffE) s) :=
  windowBody_preserves_WindowInv j 6 3 0 5 3 2 6 j 3 18 64 900 0 aenv
    shipPosBase shipPosStride shipSegLen shipSegStride
    (.lit 5) (.lit shipPosBase) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
    (.lit 3) ldAddrBaseE ldAncBaseE tOffE
    ldPpLowE ldPpHighE (.lit 900) shipPos ldAddrBase ldAncBase addrVal
    shipped_WindowDict (ldWindowArgs j 0 tOffE hjt) (ldWindowGeom j hj aenv tOffE) s I

/-- **★★★★★ …AT THE PROGRAM'S OWN TABLE OFFSET.**  §11e instantiated at `ldTOffE`, which
`ldTOffE_is_the_program_offset` shows is the frozen program's expression and
`ldTOffE_is_window_dependent` shows really moves with `k`. -/
theorem ldWindowBody_preserves_WindowInv_at_program_offset (j : Nat) (hj : j ≠ 71) (aenv : ArrEnv)
    (addrVal : Nat → Nat → Bool) (s : DState) (I : LdInv addrVal s) :
    LdInv addrVal
      (Circ.denote (("k", j) :: rwEnvOf 6 3 (3 + 1) 0) aenv (ldWindowBodyC shipPosBase ldTOffE) s) :=
  ldWindowBody_preserves_WindowInv j hj aenv ldTOffE ldTOffE_is_j_free addrVal s I

/-- ★ **And it applies at both windows the program runs.**  `numWin = 2`, so `ld_ctrl_bound_holds_at_shipped`
discharges the one hypothesis and §11e's step is available at `k = 0` and `k = 1` — the two windows whose
address blocks `ldWindowGeom_instances_are_disjoint` shows are distinct. -/
theorem ldWindowBody_step_available_at_every_shipped_window (j : Nat) (hj : j < 2) (aenv : ArrEnv)
    (addrVal : Nat → Nat → Bool) (s : DState) (I : LdInv addrVal s) :
    LdInv addrVal
      (Circ.denote (("k", j) :: rwEnvOf 6 3 (3 + 1) 0) aenv (ldWindowBodyC shipPosBase ldTOffE) s) :=
  ldWindowBody_preserves_WindowInv_at_program_offset j
    (ld_ctrl_bound_holds_at_shipped j hj) aenv addrVal s I

/-! ### §11g. ★★★★★ THE WHOLE WINDOW FOLD PRESERVES `WindowInv`

§11e is the step; this is the loop.  It needs the BOUNDED loop rule
(`Fold/Workspace.mulAddFold_preserves_lt`, added for exactly this call) because §11e's step is not
available at every `k` — see `ld_ctrl_frame_fails_at_window_71`.

⚠★★ **`numWin` is `.lit 2`, NOT `.var "numWin"`, and that is load-bearing.**  §4b's
`rwEnvOf_leaves_numWin_unbound` shows `rwEnvOf` does not bind `"numWin"`, so `GExpr.eval`'s `.getD 0`
would make the trip count ZERO and the conclusion would hold for the empty fold — the F3 vacuity.
`ldFold_really_runs_twice` pins the trip count so that cannot be read back in. -/

/-- **★★★★★ THE WINDOW FOLD RE-ESTABLISHES `WindowInv`, at the loaded layout.**

Two windows, both distinct (`ldWindowGeom_instances_are_disjoint`), on the `Circ.denote` rail. -/
theorem ldMulAddFold_preserves_WindowInv (aenv : ArrEnv) (addrVal : Nat → Nat → Bool) :
    ∀ s, LdInv addrVal s →
      LdInv addrVal
        (Circ.denote (rwEnvOf 6 3 (3 + 1) 0) aenv
          (mulAddFold (.lit 2) (ldWindowBodyC shipPosBase ldTOffE)) s) := by
  refine GE2021FoldWorkspace.mulAddFold_preserves_lt _ aenv (.lit 2) (ldWindowBodyC shipPosBase ldTOffE) _ ?_
  intro s k hk hs
  have hk' : k < 2 := hk
  exact ldWindowBody_preserves_WindowInv_at_program_offset (0 + k) (by omega) aenv addrVal s hs

/-- ⚠★★ **The fold really runs twice.**  The trip count is `2`, so §11g is not the empty-fold
statement — the F3 defect that made an earlier version of §4 collapse to `dec = dec + 0`. -/
theorem ldFold_really_runs_twice :
    (GExpr.lit 2).eval (rwEnvOf 6 3 (3 + 1) 0) [] = 2
    ∧ (GExpr.var "numWin").eval (rwEnvOf 6 3 (3 + 1) 0) [] = 0 := by
  refine ⟨by decide, by decide⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBody_preserves_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldMulAddFold_preserves_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldTOffE_is_the_program_offset
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldTOffE_is_window_dependent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldTOffE_is_j_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.lit_zero_offset_is_window_independent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBody_preserves_WindowInv_at_program_offset
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldFold_really_runs_twice
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBody_step_available_at_every_shipped_window
/-! ### §11h. ★★★★★ THE SECOND PASS — `q = 20`, and the accumulator that alternates

The last audit item. §11b–§11g are at `q = 0`; the loaded chain runs `gMultiplyAddRwLoaded` at BOTH
passes, and pass 1 accumulates into the OTHER register (`§1`, `two_pass_trades_registers`), so its
accumulator base is `wBase = 20`.  §11's `ldLayout_works_at_both_passes` verified the LAYOUT there;
nothing verified the preservation column there.

★★★ **The split is the same one as everywhere else in this development, and it paid again.**  Of the
seventeen geometry fields, the ones that compare a wire to the ACCUMULATOR are `q`-dependent, and the
ones about the address zone are not — so §11c's three `WireFramed` families are now stated ∀ `q ≤ 20`
(one hypothesis, `omega`) and are cited unchanged at both passes.  What is genuinely per-pass is only
the WORD family (`q + 2`, so `{22,24,26,31,33}` instead of `{2,4,6,11,13}`), the addend index, and the
dictionary.

⚠ `q ≤ 20` is not a decoration: at `q = 23` the accumulator would end at `41`, above the loaded address
zone's `40`, and `off_acc` would be FALSE for every address wire.  `ld_second_pass_bound_is_tight`
records that the shipped `20` leaves exactly two wires of slack — the same two
`ldLayout_second_pass_slack_is_two` found from the layout side. -/

/-- Pass 1's addend-band origin, `A = q + pieceCount·pieceLen` at `q = 20`: `28`.

⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT** — was the interleaved `q + 2 = 22`. -/
def ldPosBase20 : Nat := 20 + pieceCount 6 3 * 4

/-- Pass 1's word family: the READ's own `posSeg` at pass 1's layout parameters, so `WindowDict`'s
`pos_eq` is a real check on the layout rather than a definition unfolded.

⚠ **RE-KEYED**: was `fun j => runwayAddendIdx 3 20 j`, which is both the interleaved family AND the
`pos_eq` right-hand side written out — so `pos_eq` was `rfl` and checked nothing.  Deriving it from
`posSeg` instead is the discipline §18 states for `shipPos`, and it now has to be PROVED. -/
def ldPos20 : Nat → Nat :=
  fun j => posSeg ldPosBase20 shipSegStride shipPosStride shipSegLen j

/-- Pass 1's out-of-word addend index.  ⚠ RE-KEYED; the VALUE `35` is unchanged. -/
theorem ld_addend_idx20 : rwAddIdx (3 + 1) (20 + pieceCount 6 3 * (3 + 1)) 3 5 = 35 := by decide

/-- Pass 1's accumulator wires, below the address zone — `ld_seg_lt_addrZone`'s second-pass twin, and
again `ldLayout_iter_lt_holds_at_both_passes` already had it. -/
theorem ld_seg_lt_addrZone20 (mm : Nat) (hmm : mm < 2) :
    rwAddBase (3 + 1) (20 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1) < 40
    ∧ rwAddBase (3 + 1) (20 + pieceCount 6 3 * (3 + 1)) mm + (3 + 1 - 1) < 40 :=
  ldLayout_iter_lt_holds_at_both_passes.2 mm hmm

/-- ⚠★★ **`q ≤ 20` is TIGHT.**  At `q = 20` the accumulator ends at `38` against the address zone's
`40`; at `q = 23` it would end at `41` and `off_acc` would be false for every address wire. -/
theorem ld_second_pass_bound_is_tight :
    20 + 18 < 40 ∧ ¬ (23 + 18 < 40) ∧ 40 - (20 + 18) = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **★★★ THE DICTIONARY AT PASS 1.**  `accTop = 20 + 18 = 38`.

⚠ `pos_eq` was `fun _ _ => rfl` and is now a `decide`: `ldPos20` used to BE the right-hand side, so
the field held by construction and checked nothing.  It now relates two independently-defined
families — the read's `posSeg 28 5 1 3` and the adder's `rwAddIdx 4 28 3` — and can fail. -/
theorem ldWindowDict20 : WindowDict 5 6 3 20 38 ldPos20 6 4 where
  gSep_pos := by decide
  pieceLen_eq := by decide
  pcg_eq := by decide
  pcg_div := by decide
  pos_eq := by decide
  accTop_eq := by decide

/-- **★★★★ `AddendFramed` AT PASS 1.**  Only `x = 5` is in range, and `runwayAddendIdx 3 20 5 = 35`
sits inside pass 1's accumulator `[20, 38)` — below every window's workspace. -/
theorem ldAddendFramed20 (j : Nat) (aenv : ArrEnv) :
    AddendFramed 6 3 20 5 6 aenv 5 ldPosBase20 shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit ldPosBase20) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      ldAncBaseE ldPpLowE ldPpHighE (("k", j) :: rwEnvOf 6 3 4 20) 3 where
  pcg_eq := by decide
  read_pos := by decide
  read_anc := by
    intro x hx hx' i hi
    have hx5 : x = 5 := by omega
    subst hx5
    rw [ldAncBaseE_at, ld_addend_idx20]
    omega
  rel_word := by
    intro x hx hx' jj hjj
    have hjj' : jj < 5 := hjj
    have hx5 : x = 5 := by omega
    subst hx5
    rw [ld_wAt_at, ld_addend_idx20]
    interval_cases jj <;> decide
  rel_below := by
    intro x hx hx'
    have hx5 : x = 5 := by omega
    subst hx5
    rw [ldPpLowE_at, ldPpHighE_at, ld_addend_idx20]
    omega

/-- **★★★★★ THE WHOLE GEOMETRY BUNDLE AT PASS 1.**  Seventeen fields at `q = 20`, with the three
`WireFramed` families cited from §11c at `q := 20` — unchanged, because they are now ∀-`q`. -/
theorem ldWindowGeom20 (j : Nat) (hj : j ≠ 71) (aenv : ArrEnv) (tOffE : GExpr) :
    WindowGeom j 6 3 20 5 3 2 6 j 3 aenv ldPosBase20 shipPosStride shipSegLen shipSegStride
      (.lit 5) (.lit ldPosBase20) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
      (.lit 3) ldAddrBaseE ldAncBaseE tOffE ldPpLowE ldPpHighE (.lit 900) 0 900
      ldPos20 ldAddrBase ldAncBase where
  W_at := rfl
  d_at := rfl
  anc_at := by
    rw [ldAncBaseE_at]
    simp only [ldAncBase, ldAddrBase, ldStride]
  ctrl_wire := ldWireFramed_ctrl j hj 20 (by decide) aenv tOffE
  addr_wire := by
    intro pr hpr
    exact ldWireFramed_addr j pr.1 pr.2 hpr.2 20 (by decide) aenv tOffE
  anc_wire := by
    intro pr hpr
    exact ldWireFramed_anc j pr.1 pr.2 hpr.2.1 hpr.2.2 20 (by decide) aenv tOffE
  own_acc := by
    intro i hi
    right
    rw [ldAncBaseE_at, ld_acc_span']
    omega
  own_gap := by
    intro i hi
    rw [ldAncBaseE_at]
    refine ⟨?_, ?_⟩
    · simp only [ppAddrTop, GE2021UnlookupBodies.kLE, GE2021UnlookupBodies.kHE,
        GE2021UnlookupBodies.hiAddrE, GExpr.eval, ldAddrBaseE_at]
      omega
    · simp only [ppBlockLo, ldPpLowE_at, ldPpHighE_at]
      omega
  own_res := by
    intro i hi
    refine GE2021UnlookupWorkspaceAt.resetStage_notMem_wires _ _ _ _ _ _ _ _ (fun kk hkk => ?_)
    have hkk' : kk < 5 := hkk
    rw [ld_wAt_at, ldAncBaseE_at]
    -- ⚠ ASCRIBED: `ld_word_lt_addrZone_at 20` concludes about `posSeg (20 + 2) …`, and `ld_wAt_at`
    -- produces `posSeg 22 …`.  Defeq, NOT syntactically equal, so `omega` sees two atoms — the same
    -- trap as `gSep + 1` versus `4`.  The ascription unifies them.
    have hw : posSeg ldPosBase20 shipSegStride shipPosStride shipSegLen kk < 40 :=
      ld_word_lt_addrZone_at 20 (by decide) kk hkk'
    omega
  addend := ldAddendFramed20 j aenv
  iter_word := by decide
  iter_anc := by
    intro mm hmm i hi
    have hmm' : mm < 2 := hmm
    have hs := ld_seg_lt_addrZone20 mm hmm'
    rw [ldAncBaseE_at]
    omega
  iter_lt := by
    intro mm hmm
    have hmm' : mm < 2 := hmm
    have hs := ld_seg_lt_addrZone20 mm hmm'
    rw [ldAddrBaseE_at]
    omega
  iter_relword := by
    intro mm hmm jj hjj
    have hmm' : mm < 2 := hmm
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at]
    interval_cases mm <;> interval_cases jj <;> refine ⟨by decide, by decide⟩
  word_inj := by
    intro a b ha hb
    have ha' : a < 5 := ha
    have hb' : b < 5 := hb
    rw [ld_wAt_at, ld_wAt_at]
    interval_cases a <;> interval_cases b <;> decide
  word_lt := by
    intro jj hjj
    have hjj' : jj < 5 := hjj
    rw [ld_wAt_at, ldAddrBaseE_at]
    have hw : posSeg ldPosBase20 shipSegStride shipPosStride shipSegLen jj < 40 :=
      ld_word_lt_addrZone_at 20 (by decide) jj hjj'
    omega
  word_eqs := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Pass 1's per-window invariant. -/
abbrev LdInv20 (addrVal : Nat → Nat → Bool) (s : DState) : Prop :=
  WindowInv 5 3 2 6 3 20 38 64 900 ldPos20 ldAddrBase ldAncBase addrVal s

/-- **★★★★★ ONE WINDOW BODY PRESERVES THE INVARIANT AT PASS 1 TOO**, at the program's own table
offset and at every `ArrEnv`.  Together with §11e this covers BOTH accumulators of the two-pass
multiplication — the gap `ldLayout_works_at_both_passes` had left on the preservation side. -/
theorem ldWindowBody20_preserves_WindowInv (j : Nat) (hj : j ≠ 71) (aenv : ArrEnv)
    (addrVal : Nat → Nat → Bool) (s : DState) (I : LdInv20 addrVal s) :
    LdInv20 addrVal
      (Circ.denote (("k", j) :: rwEnvOf 6 3 (3 + 1) 20) aenv (ldWindowBodyC ldPosBase20 ldTOffE) s) :=
  windowBody_preserves_WindowInv j 6 3 20 5 3 2 6 j 3 38 64 900 0 aenv
    ldPosBase20 shipPosStride shipSegLen shipSegStride
    (.lit 5) (.lit ldPosBase20) (.lit shipPosStride) (.lit shipSegLen) (.lit shipSegStride)
    (.lit 3) ldAddrBaseE ldAncBaseE ldTOffE
    ldPpLowE ldPpHighE (.lit 900) ldPos20 ldAddrBase ldAncBase addrVal
    ldWindowDict20 (ldWindowArgs j 20 ldTOffE ldTOffE_is_j_free)
    (ldWindowGeom20 j hj aenv ldTOffE) s I

/-- **★★★★★ AND THE WHOLE FOLD, AT PASS 1.** -/
theorem ldMulAddFold20_preserves_WindowInv (aenv : ArrEnv) (addrVal : Nat → Nat → Bool) :
    ∀ s, LdInv20 addrVal s →
      LdInv20 addrVal
        (Circ.denote (rwEnvOf 6 3 (3 + 1) 20) aenv
          (mulAddFold (.lit 2) (ldWindowBodyC ldPosBase20 ldTOffE)) s) := by
  refine GE2021FoldWorkspace.mulAddFold_preserves_lt _ aenv (.lit 2) (ldWindowBodyC ldPosBase20 ldTOffE) _ ?_
  intro s k hk hs
  have hk' : k < 2 := hk
  exact ldWindowBody20_preserves_WindowInv (0 + k) (by omega) aenv addrVal s hs

/-- ⚠★★ **The two passes are DIFFERENT circuits**, so §11h is not §11e relabelled: the word registers
are disjoint and the read's output layout argument differs. -/
theorem ld_two_passes_are_distinct :
    ldPos20 0 ≠ shipPos 0 ∧ (∀ j, j < 5 → 20 ≤ ldPos20 j) ∧ (∀ j, j < 5 → shipPos j < 20) := by
  refine ⟨by decide, by decide, by decide⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_addend_idx20
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_seg_lt_addrZone20
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_second_pass_bound_is_tight
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowDict20
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddendFramed20
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowGeom20
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowBody20_preserves_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldMulAddFold20_preserves_WindowInv
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_two_passes_are_distinct
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase_is_program_anchored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.loadedAddrE_eval
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_is_program_anchored
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBase_is_the_program_expression
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_anchor_catches_a_width_change
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_ctrl_frame_holds_everywhere_else
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_ctrl_both_routes_are_live
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_addend_idx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_acc_span'
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_seg_lt_addrZone
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddendFramed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowGeom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowGeom_instances_are_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAddrBaseE_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldAncBaseE_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpLowE_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpHighE_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpTop_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldPpTop_abuts_next
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_word_lt_addrZone_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_word_lt_addrZone
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_wAt_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_acc_span
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWireFramed_addr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWireFramed_anc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWireFramed_ctrl
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_ctrl_bound_holds_at_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_ctrl_frame_fails_at_window_71
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ld_own_ancilla_is_not_framed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowArgs
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldWindowArgs_is_window_dependent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_numerals
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_works_at_both_passes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_iter_lt_holds_at_both_passes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_second_pass_slack_is_two
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.ldLayout_regions_tile
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.gLaRwAtLoaded_is_loadUnload
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.loaded_inner_accumulator_is_tgtBase
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.loaded_wrapper_is_not_skip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.pass1_src_is_pass0_tgt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.pass1_tgt_is_pass0_src
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.two_pass_trades_registers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.pass1_target_holds_the_running_product
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.shipped_registers_distinct
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.shipped_trade_swaps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass.trade_is_vacuous_at_equal_bases

end FormalRV.Shor.ProgramAdapters.GE2021FoldTwoPass
