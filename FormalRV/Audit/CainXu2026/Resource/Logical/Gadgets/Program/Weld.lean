import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.SpecHalf

/-!
# CainXu2026 resource proof: the whole-program column, the weld and its controls

The weld (`cainxu2026_R_count_parsed_holds`): the circuit's price and the line's value agree at
the measured point (`cxTopCost_at_the_point`). The controls: the lookup table is load-bearing
(`cliffDecQROM_sees_the_table`), and the point violates the program's own `requires`
(`cainxu2026_point_violates_its_own_requires`). The admissibility question is measured at an
admissible point and on the `nA` and `wMul` axes separately
(`cainxu2026_line_and_circuit_agree_at_the_admissible_point`); the anti-vacuity certificate
(`cainxu2026_admissible_point_satisfies_its_requires`, `cainxu2026_column_is_satisfiable`,
`cainxu2026_admissible_cost_is_nonzero`) evaluates every `requires` conjunct at that point.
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

/-! ### §21h The weld — `cainxu2026`'s column, at §20's point

`SpecCost.intro` of §20a's `rfl` (the circuit prices) and §21g (the line reads the same five
numbers).  THE `∃` IS LOAD-BEARING and is doing work here: `cainxu2026_program_at_thirty_peels_refuses`
shows the same subject at 30 peels is `none`, so a `∀`-shaped wrapper would have been satisfied by a
program that refuses to price. -/

/-- The bridge from §21f's closed forms to the five numerals §20a measured.  `decide`, not
    `rfl`: `binWeight` is `(Nat.digits 2 ·).sum` and the three `Σ`s are `Finset.range` folds. -/
theorem cxTopCost_at_the_point :
    cxTopCost (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0
      = { t := 826, toff := 118, cliff := 361, rot := 0, meas := 20 } := by decide

set_option maxHeartbeats 4000000 in
/-- **THE `cainxu2026` COLUMN, WELDED.**  The subject is `prog_def cxProgC` — the whole
    program's own circuit, elaborated against `cxGadgets` — and the obligation is the artifact's own
    `resource` block, read off disk by `qparmspec_def`.

AT ONE POINT, AND SAYING SO IS THE POINT.  The 31 gadget columns above are `∀`-quantified in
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

/-! ### §21i The controls — including the one that refutes the point

These are not decoration.  The first two show the column is not vacuous in the lookup DATA; the
third RETRACTS any reading of §21h as an anti-vacuity certificate. -/

/-- THE LOOKUP TABLE IS LOAD-BEARING.  A `T ≡ 1` table adds one Clifford per address per output
    bit — `2^d · ww` of them — so the QROM column is genuinely a function of the data.
    The table's contribution is the invariant here (`+4` for this lookup, `+8` for the two
    of the whole program); the base is `29 = 9·3 + 2` with the decoded lookup. -/
theorem cliffDecQROM_sees_the_table :
    cliffDecQROMN (fun _ => 0) 2 1 0 0 = 29 ∧ cliffDecQROMN (fun _ => 1) 2 1 0 0 = 33 :=
  ⟨by decide, by decide⟩

/-- …and it moves the WHOLE-PROGRAM Clifford column: the chain runs two lookup-additions at this
    point, so a `T ≡ 1` table costs `2 · 4 = 8` Cliffords more.  §20 reported `321` at
    `aenv = []` and warned the reading was DEGENERATE; this is the measurement that says how.
    (The base is `345` since S2, which charges the phase grid at every table, and `361` with
    the decoded lookup.) -/
theorem cxTopCost_sees_the_table :
    (cxTopCost (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0).cliff = 361
      ∧ (cxTopCost (fun _ => 1) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0).cliff = 369 :=
  ⟨by decide, by decide⟩

/-- **THE POINT §21h WELDS AT DOES NOT SATISFY `cainxu2026`'s OWN `requires`.**  Three
    conjuncts are FALSE there, and they are stated rather than hidden:

* `numWinMul·wMul ≥ pieceCount(bits, gSep)·pieceLen` — `1 · 1 = 1` but `1 · 5 = 5`;
* `numWinMul = ceilDiv(pieceCount(bits, gSep)·pieceLen, wMul)` — the line demands `5`, the point
  supplies `1`;
* `recSlots = measLaChain(…) + numMults·wExp + regWidth(…)` — the line demands `20`, `cxProgEnv`
  binds `64`.

`specCostOK` is not conditioned on `requires`, so §21h is a true and non-trivial claim; but it is
NOT the `*_column_is_satisfiable` certificate the other 31 columns ship, and it must not be read as
one.  **THE SENTENCE THAT USED TO STAND HERE — "making the point admissible needs `wMul ≥ 5`,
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

/-- …and the three sub-counts that verdict rests on, so the numbers above are not hearsay. -/
theorem cainxu2026_point_subcounts :
    pieceCountN 3 4 = 1 ∧ measLaChainN 1 1 1 1 1 = 8 ∧ regWidthN 3 4 5 = 11
      ∧ cxTopToffN 3 2 4 5 2 1 1 1 1 = 118 :=
  ⟨by decide, by decide, by decide, by decide⟩


/-! ### §21j The admissible point

`cxProgEnv` fails five conjuncts of `spec cainxu2026`'s `requires`: the three that
`cainxu2026_point_violates_its_own_requires` names, and two more.

* `1 < ehFactorLow(ehD, N)`.  `ehRootEq(p, d, nn)` is `p·p + nn = d·p`, i.e. `p·(d − p) = nn`,
  so `ehFactorLow`/`ehFactorHigh` are the two factors of `N` summing to `ehD`, and `1 < ehFactorLow`
  says both are non-trivial: `N` must be an odd composite.  `N = 3` is prime.  Over every `d < 64`,
  the set `{d | 4N ≤ d² ∧ ehRootEq(ehFactorLow(d,N), d, N) ∧ 1 < ehFactorLow(d,N)}` is `∅` at
  `N = 3`, `{6}` at `N = 9`, `{8}` at `N = 15`, so the `eh` block alone forces `N ≥ 9` and hence
  `bits ≥ 4`.
* `cxLayout`'s fourth conjunct, `addrZone + numWinMul·zoneStride(wExp, wMul) ≤ accBase`, reads
  `200 + 1·8 = 208 ≤ 100` at `cxProgEnv`; the other eight layout conjuncts hold.

An admissible point does not need `wMul ≥ 5`.  With `(gSep, pieceLen)` free, at `bits = 4`,
`gSep = pieceLen = 4` the demand is `numWinMul·wMul ≥ pieceCount(4,4)·4 = 4` with
`numWinMul = ceilDiv(4, wMul)`, met by `wMul = 2, numWinMul = 2` — a `2^(wExp+wMul) = 8`-address
QROM.  The point `cxProgEnvAdm`

    bits=4, cm=2, N=Ninv=9, gSep=4, pieceLen=4, lgPiece=2, wExp=1, wMul=2, W=1,
    numMults=3, numWinMul=2, tSize=2, nA=3   (ehM=3, ehL=0, ehD=6),  recSlots=120,
    pBase=0 wBase=22 ancZone=44 addrZone=200 accBase=300 addBase=310 expWire=320
    recBase=330 ctrlWire=340 dim=4096

satisfies every conjunct of the transcribed `requires`
(`cainxu2026_admissible_point_satisfies_its_requires`, §21k), and the whole program inlines at
40 peels and prices by `rfl`.

The line and the circuit agree there on all five keys
(`cainxu2026_line_and_circuit_agree_at_the_admissible_point`).  `cxProgEnv` does not exercise two
parts of the line, which two parameter axes isolate:

* Axis `nA`, the readout ladder (`tIdealRead` / `rotIdealRead`, §21j′).  `cxIQFTRead`'s inner trip
  `k` sits at `u = lo + k`, so its `Rz` index is `d = L − k`, running `L, L−1, …, 1` and never `0`;
  `crzCost` charges `{t := 2, cliff := 2}` at `d = 1` and `{rot := 2, cliff := 2}` above it, and
  the line charges `2*(Σ min(L,1))` and `2*(Σ max(L−1,0))`.  `cliffIdealRead = we + 2·Σ L` is a
  function of the same trip count `ladderLen`, which both rails compute alike.
* Axis `wMul`, the lookup-addition chain (`cliffLaChain`, §21j″).  `CZ(a,b)` parses to
  `Circ.ctrl a (Circ.Rz b (.lit 0))` with the frozen leaf price `crzCost 0 = { cliff := 3 }`
  (`CZ = H·CX·H`); the line charges it in `cliffPPRelease(k) = 5*toffPP(k) + …` (the release cell
  `H ⨾ measure ⨾ when(CZ ⨾ X)` is `1 + 3 + 1`) and in `cliffUnlookup`'s `3*czUnlookup(…)` term
  (`cliffUnlookup_charges_three_per_CZ`).  `wMul : 1 → 2` moves `w = wExp + wMul` from `2` to `3`,
  where `toffPP(halfHi(3)) = toffPP(2) = 1` is the first non-zero release trip.

At `cxProgEnv`, `nA = 1` and `wMul = 1`, so neither axis is exercised there.  The column is welded
at the admissible point in §21k; what remains for a symbolic column is the fourteen pricing lemmas
§20 names. -/

-- The current parsed top `requires` sets `tSize = 2^(wExp+wMul)` (a stride of 8 here), so it
-- rejects this point's `(wExp, wMul, tSize) = (1, 2, 2)`
-- (`FormalRV.Audit.TableLayout.cx_historical_witness_rejected`); the costs below are priced at it.
/-- The admissible point of §21j: every conjunct of the transcribed `requires` holds here
    (`cainxu2026_admissible_point_satisfies_its_requires`). -/
def cxProgEnvAdm : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 3), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("ehL", 0), ("recSlots", 120) ]

set_option maxHeartbeats 8000000 in
/-- **THE ADMISSIBLE POINT PRICES.**  This alone refutes §21i's "out of reach of `rfl`". -/
theorem cainxu2026_prices_at_the_admissible_point :
    Circ.cost? cxProgEnvAdm [] (elabAt cxGadgets [] 40 cxProgEnvAdm cxProgC)
      = some { t := 2300, toff := 328, cliff := 1869, rot := 2, meas := 120 } := rfl

/-- …and the line reads the same vector there.  The `clifford` value includes, for each of the
    twelve lookup-additions, the phase grid's `8` parity-guarded `CZ`s (charged whatever `Tbar`
    holds) and the decoded lookup's `9·(2^d − 1) + 2` Cliffords besides the table bits. -/
theorem cxTopCost_at_the_admissible_point :
    cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0
      = { t := 2300, toff := 328, cliff := 1869, rot := 2, meas := 120 } := by decide

/-- **WHAT USED TO BE A REFUTATION, RESTATED AS THE EQUALITY IT HAS BECOME.**

THE PREDECESSOR OF THIS THEOREM WAS `cainxu2026_line_and_circuit_disagree_at_the_admissible_point`,
and it was a TRUE, load-bearing refutation of a real defect.  It asserted, key by key:

    toff = 328   meas = 120   t = 2300 + 2   cliff + 24 = 1389   rot = 2 + 7
    ∧ cxTopCost … ≠ { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 }

Three of those five keys were WRONG on the line side, the `.prog` was repaired, and the `≠` is now
FALSE.  It has been restated rather than deleted — the row's history is that the disagreement was
made, measured, localised to two `define`s on two orthogonal axes, and then discharged by a fix to
the artifact.  Deleting it would delete the reason the defect was ever found.  (§9c did the same
when the FIRST CZ fix made its own `¬ SpecCost` theorem false.)

Stated key by key, exactly as its predecessor was, so the five agreements are not hearsay.
The `clifford` value is `1869`: `1677` since S2 (both rails moved by the same `+288`), and
`+192` on both rails with the decoded lookup. -/
theorem cainxu2026_line_and_circuit_agree_at_the_admissible_point :
    (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).toff = 328
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).meas = 120
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).t = 2300
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).cliff = 1869
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).rot = 2
      ∧ cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0
          = { t := 2300, toff := 328, cliff := 1869, rot := 2, meas := 120 } := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- …AND THE THREE OLD DELTAS ARE STILL RECORDED, as the arithmetic they were: `+2` on `t`,
    `−24` on `clifford`, `+7` on `rot`.  Keeping the numbers means a future reader can check that
    the fix moved the line by exactly the amount that was measured, rather than by "some amount". -/
theorem cainxu2026_the_deltas_the_fix_closed :
    (2302 : Nat) = 2300 + 2 ∧ (1365 : Nat) + 24 = 1389 ∧ (9 : Nat) = 2 + 7 :=
  ⟨by decide, by decide, by decide⟩

/-! #### §21j′ THE `nA` AXIS — the readout ladder, isolated

`numMults = 3` in BOTH rows; only `nA` moves.  This pair is what SEPARATED the readout defect from
the chain defect: at `nA = 1` the two rails agreed even before the fix, and at `nA = 3` the line read
`rot = 9` where the circuit lays down `2`, and `t = 1476` where the circuit reads `1474`.  **A column
validated only at `nA = 1` would never have seen it**, which is precisely why §20's warning about
the degenerate point mattered.

AFTER the `.prog` fix both rows AGREE, and the pair is kept as a REGRESSION PIN: the `nA = 3` row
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
      = some { t := 1470, toff := 210, cliff := 681, rot := 0, meas := 38 } := rfl

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_nA_three :
    Circ.cost? cxProgEnvNAthree [] (elabAt cxGadgets [] 40 cxProgEnvNAthree cxProgC)
      = some { t := 1474, toff := 210, cliff := 687, rot := 2, meas := 38 } := rfl

/-- **THE LADDER COLUMNS AGREE ON BOTH ROWS OF THE `nA` AXIS.**  Same `numMults`, same widths:
    the line matches `cainxu2026_prices_at_nA_one` and `cainxu2026_prices_at_nA_three` exactly.

ITS PREDECESSOR WAS `cainxu2026_ladder_gap_opens_with_nA`, and it was TRUE when written: the
second row then read `{ t := 1476, toff := 210, cliff := 567, rot := 9, meas := 38 }` — `+2` on `t`
and `+7` on `rot` against the circuit.  That gap is what localised the defect to `tIdealRead` /
`rotIdealRead` and OFF `ladderLen`, because `clifford = 567` (a pure function of the same trip
count) agreed on BOTH rows even while `t` and `rot` diverged.  (Since S2 the `clifford` values
are `633` / `639`: `+72` on both rails, six lookup-additions at `3·2^1·2^1` each; with the
decoded lookup `681` / `687`, `+48` on both rails.) -/
theorem cainxu2026_ladder_columns_agree_on_the_nA_axis :
    cxTopCost (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 3 1 2 1 2
        = { t := 1470, toff := 210, cliff := 681, rot := 0, meas := 38 }
      ∧ cxTopCost (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 3 1 2 3 0
        = { t := 1474, toff := 210, cliff := 687, rot := 2, meas := 38 } :=
  ⟨by decide, by decide⟩

/-- **AND THE `ladderLen` DIAGNOSIS IS RETRACTED, AS A NUMBER.**  §20 named the `//`-valued trip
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

ONE parameter moves (`wMul : 1 → 2`); `numMults = 1` throughout, so the readout ladder is
silent (`rot = 0` on both rails, both rows) and this pair sees ONLY the chain defect.  Before the
fix the Clifford column agreed at `wMul = 1` and the line was `8` SHORT at `wMul = 2`; after it,
both rows agree.

WHY `wMul` IS THE AXIS THAT EXPOSES IT: `w = wExp + wMul`, so `wMul : 1 → 2` moves `w` from `2`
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
      = some { t := 1148, toff := 164, cliff := 595, rot := 0, meas := 26 } := rfl

set_option maxHeartbeats 8000000 in
theorem cainxu2026_prices_at_wMul_two :
    Circ.cost? cxProgEnvWMtwo [] (elabAt cxGadgets [] 40 cxProgEnvWMtwo cxProgC)
      = some { t := 1288, toff := 184, cliff := 823, rot := 0, meas := 46 } := rfl

/-- **THE CHAIN COLUMN AGREES ON BOTH ROWS OF THE `wMul` AXIS.**  `595` at `wMul = 1`,
    `823` at `wMul = 2` — matching `cainxu2026_prices_at_wMul_one` / `_two` exactly.  (They were
    `515` / `663` before S2, which adds `4·3·2^halfLo(w)·2^halfHi(w)` on both rails: `+48` / `+96`;
    the decoded lookup adds `4·2^(w+1)` on both rails: `+32` / `+64`.)

ITS PREDECESSOR WAS `cainxu2026_chain_gap_opens_with_wMul`, whose second conjunct read
`… .cliff + 8 = 663` — i.e. the line was EIGHT SHORT of the circuit at `wMul = 2`.  That `+8` is
`4` lookup-additions (`m < 1`, `p < 2`, `k < 2`) × `2` Cliffords each, and the `2` is
`2·toffPP(halfHi(3)) = 2·toffPP(2)`, the `3 → 5` correction on `cliffPPRelease`.  Stated as an
equality now; the `+8` survives in `cliffPPRelease_costs_five_per_release_trip` below. -/
theorem cainxu2026_chain_column_agrees_on_the_wMul_axis :
    (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 1 1 1 2 2 1 0).cliff = 595
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 1 2 2 1 0).cliff = 823
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 1 1 1 2 2 1 0).rot = 0
      ∧ (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 1 2 2 1 0).rot = 0 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- THE `+8`, DECOMPOSED — so the fix is not a number that happened to land.  `4` lookup-additions
    at this point, `2` extra Cliffords each, and the `2` is `2·toffPP(2)`.  At `w = 2` (i.e.
    `wMul = 1`) BOTH halves are `toffPP(1) = 0`, which is exactly why that row never moved. -/
theorem cliffPPRelease_costs_five_per_release_trip :
    cliffPPReleaseN 1 = 2 ∧ cliffPPReleaseN 2 = 8
      ∧ (5 * toffPPN 2 + 2 + 1) - (3 * toffPPN 2 + 2 + 1) = 2
      ∧ 4 * ((5 * toffPPN (halfHiN 3) + halfHiN 3 + 1)
              - (3 * toffPPN (halfHiN 3) + halfHiN 3 + 1)) = 8 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **THE SECOND CZ HALF, CHARGED AT EVERY POINT.**  `cliffUnlookup`'s `3*czUnlookup(…)` term
    contributed NOTHING at the all-zero table while the grid read `Tbar` (per-bit
    `maskedPhaseFlips`, `czMasked` a `Σ` over table bits), which is where §20, §21h and every
    divergence table on this page were measured; it was exercised then at `Tbar ≡ 1` and `Tbar ≡ 3`
    (`17 / 23 / 29`).  Since S2 the grid is one parity-guarded `CZ` per cell whatever the table
    holds, so the term is a function of `w` alone.

At `(ww, w) = (1, 3)`: `halfLo(3) = 1`, `halfHi(3) = 2`, so the grid has `2^1 · 2^2 = 8` cells and
    the Clifford column is `17 + 3·8 = 41`. -/
theorem cliffUnlookup_charges_three_per_CZ :
    czUnlookupN 3 = 8
      ∧ cliffUnlookupN 1 3 = 41
      ∧ cliffUnlookupN 1 3 = 17 + 3 * czUnlookupN 3 :=
  ⟨by decide, by decide, by decide⟩

/-- AND THE TWO GAPS ADDED: `3 × 8 = 24` was exactly the Clifford delta at the admissible point,
    where `numMults = 3` and `wMul = 2`.  Kept because it is the arithmetic that showed the two
    axes were ORTHOGONAL — one defect per axis, gaps composing by addition, not one defect seen
    twice. -/
theorem cainxu2026_the_two_gaps_added : (3 : Nat) * 8 = 24 := by decide

/-- `N = 3` CANNOT BE MADE ADMISSIBLE.  `ehRootEq(p,d,N) ∧ 1 < ehFactorLow(d,N)` says `N` has
    two factors both `> 1`; `3` has none.  The sqrt-valued `ehFactorLow` is NOT reduced here —
    `decide` gets stuck on `Nat.sqrt` — so this states the arithmetic core, and the sweep over
    `d < 64` that closes the gap lives in `scripts/probes/ProbeCxAdmissiblePoint.lean`.  That sweep is a
    MEASUREMENT, not a proof: `a-tally-is-not-a-text` applies to it exactly as §20 said of its own
    hand computation. -/
theorem three_has_no_nontrivial_factor_pair :
    ∀ p ∈ Finset.range 4, ∀ q ∈ Finset.range 4, p * q = 3 → p ≤ 1 ∨ q ≤ 1 := by decide

/-- …and `9` does, which is why the admissible point uses `N = 9` and `ehD = 3 + 3 = 6`. -/
theorem nine_has_a_nontrivial_factor_pair : (3 : Nat) * 3 = 9 ∧ (3 : Nat) + 3 = 6 := by decide


/-! ### §21k The anti-vacuity witness

`specCostOK` is not conditioned on `requires`, so a weld at an inadmissible point, such as §21h's
(five conjuncts false, §21i and §21j), is a true theorem about a point the artifact forbids.  The
other columns each ship a `*_column_is_satisfiable`; this section gives `cainxu2026` one at §21j's
admissible point.  Every `requires` conjunct is evaluated numerically below rather than asserted,
and the cost vector is nonzero on all five keys (`{ t := 2300, toff := 328, cliff := 1869, rot := 2,
meas := 120 }`; `rot = 2 ≠ 0`, where §21h's point reads `rot = 0`).

The `requires` evaluated here is a transcription whose `tSize` conjunct is `tSize = 2^W`.  The
current parsed `requires` sets `tSize = 2^(wExp+wMul)`, which this point (`tSize = 2`) fails
(`FormalRV.Audit.TableLayout.cx_historical_witness_rejected`). -/

/-- `zoneStride(we, wm)`, the one `define` in `cxLayout` that §21b did not already need. -/
def zoneStrideN (we wm : Nat) : Nat :=
  2 * (we + wm) + 2 ^ halfLoN (we + wm) + 2 ^ halfHiN (we + wm)

/-- `isqrt` at the ONE argument the admissible point needs.  `decide` cannot reduce `Nat.sqrt`
    (well-founded recursion), so the discriminant is settled as a lemma and the two `ehFactor*`
    values fall out by `norm_num`.  At `ehD = 6, N = 9` the discriminant is `36 − 36 = 0`, i.e. the
    admissible point sits exactly on the double root `p = q = 3` — which is why `N = 9` works and
    `N = 3` (`three_has_no_nontrivial_factor_pair`) cannot. -/
theorem ehDiscriminant_at_the_admissible_point : Nat.sqrt (6 * 6 - 4 * 9) = 0 := by norm_num

-- The theorem below checks a transcription of the `requires`, not the current parsed one: its
-- `tSize` equality omits `wMul` from the exponent.  The current parsed top rejects these values
-- (`FormalRV.Audit.TableLayout.cx_historical_witness_rejected`).
/-- **EVERY CONJUNCT OF `spec cainxu2026`'s `requires`, AT THE ADMISSIBLE POINT, AS A
    NUMBER.**  Transcribed conjunct-for-conjunct from `CainXu2026.prog:315-333`, in the order
    written there, at

        bits=4 cm=2 N=Ninv=9 gSep=4 pieceLen=4 lgPiece=2 wExp=1 wMul=2 W=1
        numMults=3 numWinMul=2 tSize=2 nA=3  (ehM=3 ehL=0 ehD=6)  recSlots=120
        pBase=0 wBase=22 ancZone=44 addrZone=200 accBase=300 addBase=310
        expWire=320 recBase=330 ctrlWire=340 dim=4096

THE `define`-VALUED CONJUNCTS USE §21b's ℕ MODEL (`pieceCountN`, `regWidthN`, `measLaChainN`,
`zoneStrideN`), each of which a §21d lemma proves IS what the parsed body evaluates to — so this is
not a second transcription of the arithmetic, it is the same one the `resource` proof runs on.
The three that §21i proved FALSE at `cxProgEnv` are conjuncts 20, 21 and 22 here, and the two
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
    -- 20: numWinMul·wMul ≥ pieceCount(bits,gSep)·pieceLen   FALSE at cxProgEnv
    ∧ (pieceCountN 4 4 * 4 ≤ 2 * 2)
    -- 21: numWinMul = ceilDiv(pieceCount·pieceLen, wMul)     FALSE at cxProgEnv
    ∧ (2 = (pieceCountN 4 4 * 4 + 2 - 1) / 2)
    -- 22: recSlots = measLaChain + numMults·wExp + regWidth  FALSE at cxProgEnv
    ∧ (120 = (measLaChainN 1 2 1 3 2 + 3 * 1) + regWidthN 4 4 4)
    -- 23-24: 2 ≤ ehM ∧ ehD < 2^ehM
    ∧ (2 ≤ 3) ∧ (6 < 2 ^ 3)
    -- 25-26: nA = ehL + ehM ∧ numMults·wExp − nA = ehL
    ∧ (3 = 0 + 3) ∧ (3 * 1 - 3 = 0)
    -- 27: 4N ≤ ehD²
    ∧ (4 * 9 ≤ 6 * 6)
    -- 28-30: the two ehRootEq roots and 1 < ehFactorLow  FALSE at cxProgEnv (N = 3 is PRIME)
    ∧ ((6 + Nat.sqrt (6 * 6 - 4 * 9)) / 2 = 3) ∧ ((6 - Nat.sqrt (6 * 6 - 4 * 9)) / 2 = 3)
    ∧ (3 * 3 + 9 = 6 * 3) ∧ (1 < (3 : Nat))
    -- 31-39: cxLayout's nine conjuncts  the FOURTH is FALSE at cxProgEnv (208 ≤ 100)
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

/-- AND THE SUB-COUNTS THE THREE `define`-VALUED CONJUNCTS REST ON, so they are not hearsay:
    one piece at `(bits, gSep) = (4, 4)`, a nine-wire runway register, a `108`-measurement lookup
    chain and a `12`-wire address zone stride. -/
theorem cainxu2026_admissible_point_subcounts :
    pieceCountN 4 4 = 1 ∧ regWidthN 4 4 4 = 9 ∧ measLaChainN 1 2 1 3 2 = 108
      ∧ zoneStrideN 1 2 = 12 ∧ measLookupAddN 3 1 = 9
      ∧ cxTopToffN 4 2 4 4 2 1 2 3 2 = 328 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 8000000 in
/-- **`cainxu2026`'s COLUMN, WELDED AT AN ADMISSIBLE POINT WITH A NONZERO COST.**  This is
    the certificate the other 32 columns carry and this one never had.

WHAT MAKES IT DIFFERENT FROM `cainxu2026_R_count_parsed_holds`, which is NOT superseded and is
kept: that weld is at `cxProgEnv`, where five `requires` conjuncts are FALSE
(`cainxu2026_point_violates_its_own_requires` + §21j) and where `rot = 0` because `nA = 1`,
`clifford` misses the release trips because `wMul = 1`, and (before S2) the second CZ half was
silenced by `Tbar ≡ 0`.  THIS weld is at `cxProgEnvAdm`, where
`cainxu2026_admissible_point_satisfies_its_requires` evaluates every conjunct and all of them hold,
and where the priced vector is `{ t := 2300, toff := 328, cliff := 1869, rot := 2, meas := 120 }` —
nonzero on all five constrained keys, `rot` included.

THE `∃` IS STILL LOAD-BEARING: `cainxu2026_program_at_thirty_peels_refuses` shows the same shape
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

/-- AND THE WITNESS IS NOT THE ZERO VECTOR ON ANY CONSTRAINED KEY.  `a-tally-is-not-a-text`: a
    column welded at a point where every key reads `0` would pass `specCostOK` and mean nothing. -/
theorem cainxu2026_admissible_cost_is_nonzero :
    0 < (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).t
      ∧ 0 < (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).toff
      ∧ 0 < (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).cliff
      ∧ 0 < (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).rot
      ∧ 0 < (cxTopCost (fun _ => 0) 4 2 9 9 4 4 2 1 2 1 3 2 2 3 0).meas :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

end FormalRV.Audit.CainXu2026.ResourceProof
