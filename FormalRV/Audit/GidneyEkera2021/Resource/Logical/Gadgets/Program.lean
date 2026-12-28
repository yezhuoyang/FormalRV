import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain

/-!
# Whole-program resource material for `ge2021Ideal`

This module relates the general resource expressions of the top program `ge2021Ideal` to a concrete
elaborated program cost (§24). It pins that `ge2021Ideal` is a program block, not a gadget
(`ge2021Ideal_is_not_a_gadget`, `geProgC_has_calls`), gives the closed form `topCost` for the
program without runway preparation and runway folding, gives the context `geCtxTop`, and checks
selected arithmetic and layout facts of a numerical example (`ge2021Ideal_point_arithmetic_holds`,
`ge2021Ideal_point_layout_holds`) with the closed form evaluated there (`topCost_at_the_point`).
That point does not meet the source precondition, and `SpecCost` asserts neither that precondition
nor a quantum outcome. The negative controls show that one peel less of fuel refuses to price
(`ge2021Ideal_program_at_fortyone_peels_refuses`) and that the Clifford column depends on the lookup
table (`ge2021Ideal_sees_the_table`). The module does not price the elaborated program against the
parsed top resource line. `rw_top_R_count_parsed_holds` in `Resource/Logical/Runway/TopColumn.lean`
does.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is off above.
open FormalRV.Audit.SharedGadgets.ResourceProof
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)

/-! ## §24 `ge2021Ideal` — a closed form and a numerical example

`topCost` gives toffoli 296, t 2078, clifford 2029, rot 6, meas 162 at the example point
(`topCost_at_the_point`). It leaves out the runway insertions of `gePrepareRunways` and the fold
pairs of `gMultiplyAddRwLoaded`, so it is not the cost of the present program. That cost is
`Runway.rwTopCost`, and `rw_top_R_count_parsed_holds` in `Resource/Logical/Runway/TopColumn.lean`
proves the resource column with it at every parameter point that meets its side conditions.

The source rejects the example point: it has `tSize = 4` where `2^(wExp+wMul) = 16`, and `ehL = 0`
where the success claim requires `1 ≤ ehL`.

`ge2021Ideal` is a `program` block, so it is absent from `geGadgets`
(`ge2021Ideal_is_not_a_gadget`). Its circuit is `geProgC`, bound by `prog_def` in
`FormalRV/Audit/GidneyEkera2021/Resource/Logical/Gadgets/Bindings.lean`, and there is no `.call` to
unfold. -/

/-- `prog_env` binds gadgets only, so the program block `ge2021Ideal` is not in the gadget
environment. `prog_def` supplies its circuit. -/
theorem ge2021Ideal_is_not_a_gadget : GadgetEnv.find geGadgets "ge2021Ideal" = none := rfl

/-- The program circuit still contains calls before elaboration. -/
theorem geProgC_has_calls : Circ.hasCall geProgC = true := rfl

/-! The generic width evaluator `regWidth_value_gen` is in Resource.Chain, shared with the gadget
assertions. -/

/-! ### §24b The closed form without runway preparation and folding -/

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

/-- The cost of the program without runway preparation and folding: two coset preparations, the
lookup-addition chain, the ideal-QFT readout ladder and the two measurement bands. -/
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

/-! ### §24c The context and the parse pin -/

/-- Thirteen names and two tables. A name missing here reads as `0`, and `cliffLaChain` alone reads
nine of them. -/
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

/-! ### §24e Arithmetic and layout checks of the example point

The example uses bits = 4, cm = 1, N = Ninv = 15, wExp = wMul = W = gSep = pieceLen = 2,
numMults = numWinMul = 2, tSize = nA = 4, ehM = 4, ehL = 0, and ehD = 8.
The propositions below check selected arithmetic and layout facts of this point, not the parsed
`requires`. In particular they do not establish the stride, the positive second exponent-register
length, the piece length `pieceLen = gSep + cm` or the approximation bound. -/

/-- Selected arithmetic identities for the example point. They do not encode the complete source
precondition. The two numerical roots are 3 and 5. -/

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

/-- …and the layout conjuncts, with `regWidth(4,2,2)` (equal to `outWidth(4,2,2)`) and
`zoneStride(2,2)` spelled out. -/
theorem ge2021Ideal_point_layout_holds :
    regWidthN 4 2 2 = 6
    ∧ 0 + regWidthN 4 2 2 ≤ 10 ∧ 10 + regWidthN 4 2 2 ≤ 20 ∧ 20 + regWidthN 4 2 2 ≤ 26
    ∧ 26 + 2 * (2 * (2 + 2) + 2 ^ ((2 + 2) / 2) + 2 ^ ((2 + 2) - (2 + 2) / 2)) ≤ 58
    ∧ 58 + 2 * 2 ≤ 62 ∧ 20 + 4 + 1 ≤ 25 ∧ 25 + 4 + 1 + 1 ≤ 62 ∧ 62 < 4096 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### §24f The weld -/

def geTopT : Nat → Nat := fun j => (7 * j + 3) % 8
def geTopB : Nat → Nat := fun j => (5 * j + 1) % 8
def geTopTables : ArrEnv := [("T", geTopT), ("Tbar", geTopB)]

-- The following point does not meet the top `requires`, which demands
-- tSize = 2^(wExp+wMul), so its (2,2,4) values fail (the stride must be 16); see
-- Audit.TableLayout.ge_historical_witness_rejected.
/-- The example point, as the elaboration `VarEnv`: a `program` block's parameters
arrive this way, not as `Circ.call` arguments. -/
def geTopEnv : VarEnv :=
  [("dim", 4096), ("bits", 4), ("cm", 1), ("N", 15), ("Ninv", 15),
   ("pBase", 0), ("wBase", 10), ("outBase", 20), ("addBase", 25),
   ("wExp", 2), ("wMul", 2), ("W", 2), ("w", 4), ("gSep", 2), ("pieceLen", 2),
   ("addrZone", 26), ("expWire", 58),
   ("numMults", 2), ("numWin", 2), ("numWinMul", 2), ("tSize", 4),
   ("ctrl", 62), ("cb", 0), ("nA", 4), ("ehM", 4), ("ehL", 0), ("ehD", 8)]

/-- At fuel 41 the elaborated program still has no price. The `∃` in `SpecCost` excludes this case,
and a `∀`-shaped statement would hold of a program that does not price. -/
theorem ge2021Ideal_program_at_fortyone_peels_refuses :
    (elabAt geGadgets geTopTables 41 geTopEnv geProgC).costN? 0 geTopEnv geTopTables = none := rfl

/-- The value of `topCost` at the example point. `decide`, not `rfl`:
`popcN` is a bit fold and four of the five keys carry `Finset.range` sums. -/
theorem topCost_at_the_point :
    topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT
      = { t := 2078, toff := 296, cliff := 2029, rot := 6, meas := 162 } := by decide

/-! ### §24g The negative controls -/

/-- The Clifford count of `topCost` depends on the table: at `T ≡ 0` it drops from `2029` to `1901`.
The unlookup's parity grid does not depend on the table, the lookup does. -/
theorem ge2021Ideal_sees_the_table :
    (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT).cliff = 2029
      ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 (fun _ => 0)).cliff = 1901 :=
  ⟨by decide, by decide⟩

end FormalRV.Audit.GidneyEkera2021.ResourceProof
