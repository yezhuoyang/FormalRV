import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain

/-!
# Whole-program resource material for `ge2021Ideal`

This module relates the general resource expressions of the top program `ge2021Ideal` to a concrete
elaborated program cost (§24). It pins that `ge2021Ideal` is a program block, not a gadget
(`ge2021Ideal_is_not_a_gadget`, `geProgC_has_calls`), gives the closed form `topCost` of the `define`s the
top resource line reads and the context `geCtxTop`, and keeps selected arithmetic and layout checks of a
historical numerical point (`ge2021Ideal_point_arithmetic_holds`, `ge2021Ideal_point_layout_holds`) with the
closed form evaluated there (`topCost_at_the_point`). That point is rejected by the current source
precondition, and `SpecCost` asserts neither that precondition nor a quantum outcome. The negative controls
show that one peel less of fuel refuses to price (`ge2021Ideal_program_at_fortyone_peels_refuses`) and that
the Clifford column depends on the lookup table (`ge2021Ideal_sees_the_table`). The module contains no
theorem pricing the elaborated whole program against the parsed top resource line: its spec-half section
(§24d) is empty, and its weld section (§24f) holds the historical point (`geTopTables`, `geTopEnv`) and the
two theorems above.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §24 `ge2021Ideal` — **THE WHOLE-PROGRAM RESOURCE COLUMN AT A HISTORICAL POINT**

PRE-FLIGHT FIRST.  `ge2021Ideal` is `UNPRICEABLE` on the bare grid — 14400 tries, 14400
discarded, refused most often by `nA % wExp = 0` — so it was seeded:

```
lake env lean --run scripts/lean_checks/ProbeSpecPreflight.lean FormalRV/Audit/GidneyEkera2021/GE2021.prog \
  --only ge2021Ideal --points 40 \
  --pin wExp=2,wMul=2,W=2,bits=4,gSep=2,pieceLen=2,numMults=2,numWinMul=2,numWin=2,tSize=4,\
nA=4,ehM=4,ehL=0,ehD=8,N=15,Ninv=15,cm=1,pBase=0,wBase=10,outBase=20,addBase=25,\
addrZone=26,expWire=58,ctrl=62
```
The historical probe reported agreement of the five resource keys on the earlier layout. On the
shared lookup-output layout the closed form below gives toffoli 296, t 2078, clifford 2029,
rot 6, meas 162 (`topCost_at_the_point`). The probe's precondition acceptance belongs to the
earlier source revision. The current source rejects the point: it has
tSize = 4 where 2^(wExp+wMul) = 16, and ehL = 0 where the success claim requires
1 ≤ ehL. The resource equalities below remain valid; they establish no current full
precondition witness.

## THE SUBJECT IS NOT A `Circ.call`

`ge2021Ideal` is a `program` block, so it is ABSENT from `geGadgets` (`ge2021Ideal_is_not_a_gadget`
below is that fact as a theorem).  The subject is `elabAt geGadgets aenv 42 env geProgC`, where
`geProgC` is `prog_def` — the file's own program circuit.  A future agent must NOT reach for the
`.call` shape: there is nothing to find.

AND `CainXu2026/PPMTransport.lean`'s CLAIM THAT GE2021 "does not come through `parseChecked`,
so there is no `Circ` for the left-hand side" IS **RETRACTED HERE**: `prog_env geGadgets` has always
gone through `parseChecked` (`FromProg.lean:elabProgEnv`), so the file parses, and `prog_def geProgC`
in `Resource/Bindings.lean` binds the `Circ`.

## THE FUEL FLOOR IS 42, FITTED AS `last-bad + 1` AT TWO WIDTHS

`scripts/probes/ge_probe_top.lean` sweeps 0…64 at `numMults = 2` and at `numMults = 3`: `none` at 41,
`some` at 42, **at both**, and the vector is unchanged at 42, 50, 55, 60, 70 and 96.  NOT "raise
it until it stops moving" (rule 2 — trustworthy fuel is not an up-set); the floor was located from
below at two points and the plateau checked afterwards.  And the elaborate is GROUND **and**
`freeVars`-clean at 42: the probe reads `(hasCall = false, freeVars = [])`, which is rule 1 — a
free loop variable prices as `0` and `hasCall` cannot see it.

## WHAT THIS COLUMN IS AND IS NOT

The SPEC half (§24d) is `∀`-quantified in all fourteen parameters and both tables.  The CIRCUIT half
is **at one point**, because `Circ.cost?` returns a vector only once every `.call` is peeled, and
the program's own top level is not a gadget so there is no `elab_call_idM` to peel it symbolically.
Which keys: `toffoli t clifford rot meas`.  The block also declares `qubits`; `specCostOK` reads it
as `True` and **this file does not prove the qubit column**. -/

/-- The program is NOT in the gadget environment — `prog_env` binds gadgets only.  This is the
`measadder-is-a-program-block-so-its-row-is-unstatable` shape; here `prog_def` supplies what is
missing, and this theorem says which door was used. -/
theorem ge2021Ideal_is_not_a_gadget : GadgetEnv.find geGadgets "ge2021Ideal" = none := rfl

/-- …and the program circuit is not already inlined: it still carries calls before elaboration. -/
theorem geProgC_has_calls : Circ.hasCall geProgC = true := rfl

/-! The generic width evaluator now lives in Resource.Chain, shared with gadget assertions.
The existing regWidthN and regWidth_value_gen names and proof are unchanged. -/

/-! ### §24b THE CLOSED FORM — the eight `define`s the top line reads, and nothing invented -/

def toffCosetPrepN (bits cm : Nat) : Nat := cm * (2 * bits) + bits * (2 * bits) + 2 * bits

def cliffCosetPrepN (bits cm nn ninv kv : Nat) : Nat :=
  cm + mulFromLowCliffN bits nn ninv cm
    + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)

def tIdealReadN (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, min (ladderLenN weV nA mv i) 1

def rotIdealReadN (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, (ladderLenN weV nA mv i - 1)

def cliffIdealReadN (weV nA mv : Nat) : Nat :=
  weV + 2 * ∑ i ∈ Finset.range weV, ladderLenN weV nA mv i

/-- THE WHOLE PROGRAM'S COST, spelled in the NESTING the artifact's own `resource` line parses
to — two coset preparations, the lookup-addition chain, the ideal-QFT readout ladder and the two
measurement bands. -/
def topCost (bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat) (tT : Nat → Nat) : Cost :=
  { toff := 2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm,
    t := 7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
         + ∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv,
    cliff := ((((cliffCosetPrepN bits cm nn ninv 1 + cliffCosetPrepN bits cm nn ninv 0
                  + nm * weV) + 1)
                + modExpCliffN weV wmV Wv bits g p nm nwm tsz tT)
               + ∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv)
             + nm * weV,
    rot := ∑ mv ∈ Finset.range nm, rotIdealReadN weV nA mv,
    meas := (measLaChainN weV wmV Wv nm nwm + nm * weV) + regWidthN bits g p }

/-! ### §24c THE CONTEXT AND THE PARSE PIN -/

/-- THIRTEEN names and TWO tables.  A name missing here reads as `0` (`specFreeName` vacuity) and
the column would be about a different number — `cliffLaChain` alone reads nine of them. -/
noncomputable def geCtxTop (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv),
                        ("wExp", weV), ("wMul", wmV), ("W", Wv), ("gSep", g), ("pieceLen", p),
                        ("numMults", nm), ("numWinMul", nwm), ("tSize", tsz), ("nA", nA)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxTop_vars (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) :
    (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ)),
       ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)),
       ("wMul", ((wmV : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("numMults", ((nm : ℕ) : ℂ)),
       ("numWinMul", ((nwm : ℕ) : ℂ)), ("tSize", ((tsz : ℕ) : ℂ)),
       ("nA", ((nA : ℕ) : ℂ))] := rfl

theorem geCtxTop_lookupT (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) (j : Nat) :
    (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB).lookupArr "T" j
      = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxTop]

theorem geCtxTop_lookupTbar (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) (j : Nat) :
    (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB).lookupArr "Tbar" j
      = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxTop]

/-! ### §24d THE SPEC HALF — ∀-QUANTIFIED IN ALL FOURTEEN PARAMETERS AND BOTH TABLES -/

/-! ### §24e Historical arithmetic and layout checks

The example uses bits = 4, cm = 1, N = Ninv = 15, wExp = wMul = W = gSep = pieceLen = 2,
numMults = numWinMul = 2, tSize = nA = 4, ehM = 4, ehL = 0, and ehD = 8.
Its data/layout values are retained below as concrete arithmetic and resource regressions.
They are selected checks of a historical point, not the current parsed requires.
In particular the stride, positive second exponent-register length, one-piece preparation,
and quantitative approximation requirements are not established by these propositions. -/

/-- Selected arithmetic identities for the historical resource point. They do not encode
the complete current source precondition. The two numerical roots are 3 and 5. -/

theorem ge2021Ideal_point_arithmetic_holds :
    (0 < 2 ∧ 0 < 2 ∧ 0 < 4 ∧ 4 % 2 = 0)
    ∧ (0 < 1 ∧ 1 ≤ 4)
    ∧ (15 % 2 = 1 ∧ 15 < 2 ^ 4 ∧ 15 * 15 % 2 ^ 4 = 1 ∧ 15 < 2 ^ 4)
    ∧ (4 = 2 ^ 2 ∧ 0 < 2)
    ∧ (2 * 2 ≥ ((4 + 2 - 1) / 2) * 2 ∧ 2 = ((4 + 2 - 1) / 2 * 2 + 2 - 1) / 2)
    ∧ (2 ≤ 4 ∧ 8 < 2 ^ 4)
    ∧ (4 = 0 + 4 ∧ 2 * 2 - 4 = 0)
    ∧ (4 * 15 ≤ 8 * 8)
    ∧ (5 * 5 + 15 = 8 * 5 ∧ 3 * 3 + 15 = 8 * 3 ∧ 1 < 3)
    ∧ (2 * 2 = 8 * 8 - 4 * 15 ∧ (8 + 2) / 2 = 5 ∧ (8 - 2) / 2 = 3) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

/-- …and the LAYOUT conjuncts, with `regWidth(4,2,2)` (equal to `outWidth(4,2,2)`) and
`zoneStride(2,2)` spelled out. -/
theorem ge2021Ideal_point_layout_holds :
    regWidthN 4 2 2 = 6
    ∧ 0 + regWidthN 4 2 2 ≤ 10 ∧ 10 + regWidthN 4 2 2 ≤ 20 ∧ 20 + regWidthN 4 2 2 ≤ 26
    ∧ 26 + 2 * (2 * (2 + 2) + 2 ^ ((2 + 2) / 2) + 2 ^ ((2 + 2) - (2 + 2) / 2)) ≤ 58
    ∧ 58 + 2 * 2 ≤ 62 ∧ 20 + 4 + 1 ≤ 25 ∧ 25 + 4 + 1 + 1 ≤ 62 ∧ 62 < 4096 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### §24f THE WELD -/

def geTopT : Nat → Nat := fun j => (7 * j + 3) % 8
def geTopB : Nat → Nat := fun j => (5 * j + 1) % 8
def geTopTables : ArrEnv := [("T", geTopT), ("Tbar", geTopB)]

-- Migration 2026-09-04: the following is a historical cost witness. The current top
-- requires tSize = 2^(wExp+wMul), so its (2,2,4) values fail (the stride must be 16).
-- See Audit.TableLayout.ge_historical_witness_rejected; the counts remain historical.
/-- The historical resource point, as the elaboration `VarEnv` — a `program` block's parameters arrive
this way, not as `Circ.call` arguments. -/
def geTopEnv : VarEnv :=
  [("dim", 4096), ("bits", 4), ("cm", 1), ("N", 15), ("Ninv", 15),
   ("pBase", 0), ("wBase", 10), ("outBase", 20), ("addBase", 25),
   ("wExp", 2), ("wMul", 2), ("W", 2), ("w", 4), ("gSep", 2), ("pieceLen", 2),
   ("addrZone", 26), ("expWire", 58),
   ("numMults", 2), ("numWin", 2), ("numWinMul", 2), ("tSize", 4),
   ("ctrl", 62), ("cb", 0), ("nA", 4), ("ehM", 4), ("ehL", 0), ("ehD", 8)]

/-- **THE FUEL FLOOR IS REAL, AND THE `∃` IN `SpecCost` IS LOAD-BEARING.**  One peel less and
the same subject refuses to price at all, so a `∀`-shaped wrapper would be satisfied by a program
that returns no vector. -/
theorem ge2021Ideal_program_at_fortyone_peels_refuses :
    (elabAt geGadgets geTopTables 41 geTopEnv geProgC).costN? 0 geTopEnv geTopTables = none := rfl

/-- The bridge from §24d's closed forms to the five numerals §24f measured.  `decide`, not `rfl`:
`popcN` is a bit fold and four of the five keys carry `Finset.range` sums. -/
theorem topCost_at_the_point :
    topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT
      = { t := 2078, toff := 296, cliff := 2029, rot := 6, meas := 162 } := by decide

/-! ### §24g THE NEGATIVE CONTROLS -/

/-- …and the TABLE is load-bearing at the top too: at `T ≡ 0` the whole program's Clifford
column drops from `2029` to `1901`, so the column is genuinely a function of the lookup DATA and
not of the parameters alone (the unlookup's parity grid is table-independent; the lookup's is
not). -/
theorem ge2021Ideal_sees_the_table :
    (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT).cliff = 2029
      ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 (fun _ => 0)).cliff = 1901 :=
  ⟨by decide, by decide⟩

-- §24 — the whole-program column (2026-08-25)
#print axioms ge2021Ideal_is_not_a_gadget
#print axioms geProgC_has_calls
#print axioms regWidth_value_gen
#print axioms ge2021Ideal_point_arithmetic_holds
#print axioms ge2021Ideal_point_layout_holds
#print axioms ge2021Ideal_program_at_fortyone_peels_refuses
#print axioms topCost_at_the_point
#print axioms ge2021Ideal_sees_the_table

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
