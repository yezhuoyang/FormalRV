import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.Weld
import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.RequiresExact
import FormalRV.Shor.Witness.Tables
import FormalRV.QParamSpec.Basis.CostPieces

/-!
# CainXu2026 resource proof: the whole-program column at an admissible point

The point `cxProgEnvAdm` satisfies the program's own parsed top `requires`
(`cainxu2026_admissible_point_satisfies_its_requires`, through `RequiresExact.cx_requires_of_req`):
`bits = 15`, `N = 111 = 3·37`, `g = 2`, windows `wExp = wMul = 2` (`tSize = 2^4 = 16`), `nA = 5`,
`ehL = 1`, `numMults = 3`, `numWinMul = 8`, and the lookup table `cxAdmT` and phase table
`cxAdmTbar` the `requires` prescribes. The whole program inlines at 40 peels and prices there
(`cainxu2026_prices_at_the_admissible_point`). The kernel prices it in 103 parts, one evaluation
each (`cost?_of_pieces` over the gadgets `cxOpened`), because one evaluation of the whole
program exceeds its limits of memory and time. The parsed `resource` line reads the same vector
(`cxTopCost_at_the_admissible_point`), and `cainxu2026_column_is_satisfiable` states the
`requires` and the welded column at one context. The readout ladder and the lookup-addition chain
are checked on one-parameter perturbations of the point
(`cainxu2026_ladder_columns_agree_on_the_nA_axis`,
`cainxu2026_chain_column_agrees_on_the_wMul_axis`). `Gadgets/Status.lean` imports this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostPieces (cost?_of_pieces)
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.CainXu2026.RequiresExact (CxTopReq cxP cx_requires_of_req)
open FormalRV.Audit.CainXu2026.HoareStraddledRecoverBound (tableValueSN)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (phaseWordN)
open FormalRV.Shor.Witness (decodeTable decodePhase decodeTable_clause decodePhase_clause
  mod_lt_pow)

/-! ## The point

`N = 111 = 3 · 37` with `3 + 37 = 2(ehD + 2^ehM + 1)` at `ehD = 3`, `ehM = 4`, and `g = 2` has
order `36` modulo `111`, above the period guard's `2^nA + ehD·(2^ehL − 1) = 35`; `111` is the
smallest `N` the factor and period clauses admit (`5 ≤ nA` puts the guard at `32` or more). The
padding clauses `4^(ehB+1)·(2·numMults·numWinMul) ≤ 2^cm` and `N·2^cm ≤ 2^bits` then need
`bits ≥ 15`, and at `bits = 15` the windows `wExp = wMul = 2` give the fewest lookup-additions,
`2·numMults·numWinMul = 48` (`4·48 = 192 ≤ 2^8`, `111·2^8 = 28,416 ≤ 2^15`). The registers are
packed without gaps in the order `cxLayout` lists them, each runway register `regWidth = 31`
wires wide, and `dim = ctrlWire + 1 + recSlots`. -/

/-- Every parameter of `cainxu2026` that its `requires` reads, at the admissible point. -/
def cxAdmParams : List (String × Nat) :=
  [ ("dim", 1454), ("bits", 15), ("cm", 8), ("N", 111), ("Ninv", 24207), ("g", 2), ("gInv", 56)
  , ("pBase", 0), ("wBase", 31), ("accBase", 221), ("addBase", 236), ("wExp", 2), ("wMul", 2)
  , ("W", 7), ("gSep", 15), ("pieceLen", 15), ("lgPiece", 3), ("addrZone", 93), ("ancZone", 62)
  , ("expWire", 252), ("recBase", 258), ("numMults", 3), ("numWinMul", 8), ("tSize", 16)
  , ("ctrlWire", 264), ("nA", 5), ("recSlots", 1189), ("ehM", 4), ("ehL", 1), ("ehD", 3)
  , ("ehA", 1), ("ehR0", 1), ("ehB", 0) ]

/-- A parameter's value at the admissible point (`0` for a name the point does not bind). -/
def cxAdmV (s : String) : Nat := ((cxAdmParams.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0

/-- The table formula the `requires`' table clause reads, at the point. -/
def cxAdmTableF : ℕ → ℕ → ℕ → ℕ → ℕ := tableValueSN 15 111 2 56 2 2 15 15 5 (5 + 1)

/-- The lookup table: entry `((2m + pass)·numWinMul + k)·tSize + a` is `cxAdmTableF m pass k a`. -/
def cxAdmT : ℕ → ℕ := decodeTable 8 16 cxAdmTableF

/-- The packed phase word the `requires`' phase clause reads, at the point. -/
def cxAdmPhaseF (b i lo : ℕ) : ℕ :=
  phaseWordN ((2 + 2) / 2) ((2 + 2) - (2 + 2) / 2) (fun a ↦ bitN (cxAdmT (b * 16 + a)) i) lo

/-- The phase table: entry `(b·tSize)·(W·2^h) + i·2^h + lo` is `cxAdmPhaseF b i lo`. -/
def cxAdmTbar : ℕ → ℕ := decodePhase 16 7 ((2 + 2) / 2) cxAdmPhaseF

/-- The admissible point as the circuit's environment. -/
def cxProgEnvAdm : VarEnv := cxAdmParams

/-- The two tables as the circuit's array environment. -/
def cxAdmArrs : ArrEnv := [("T", cxAdmT), ("Tbar", cxAdmTbar)]

/-- The admissible point as the context the parsed blocks are read in. -/
noncomputable def cxAdmCtx : Ctx :=
  { vars := natEnv cxAdmParams
  , arrs := [("T", fun j ↦ (cxAdmT j : ℂ)), ("Tbar", fun j ↦ (cxAdmTbar j : ℂ))] }

theorem cxAdmCtx_var (s : String) : cxAdmCtx.lookupVar s = (cxAdmV s : ℂ) := by
  simp only [cxAdmCtx, Ctx.lookupVar, natEnv, cxAdmV, List.find?_map, Option.map_map]
  cases h : cxAdmParams.find? (fun p ↦ p.1 == s) <;> simp [h, Function.comp_def]

theorem cxAdmCtx_T (j : Nat) : cxAdmCtx.lookupArr "T" j = (cxAdmT j : ℂ) := rfl

theorem cxAdmCtx_Tbar (j : Nat) : cxAdmCtx.lookupArr "Tbar" j = (cxAdmTbar j : ℂ) := rfl

theorem cxAdmV_eq : cxAdmV "dim" = 1454 ∧ cxAdmV "bits" = 15 ∧ cxAdmV "cm" = 8 ∧
    cxAdmV "N" = 111 ∧ cxAdmV "Ninv" = 24207 ∧ cxAdmV "g" = 2 ∧ cxAdmV "gInv" = 56 ∧
    cxAdmV "pBase" = 0 ∧ cxAdmV "wBase" = 31 ∧ cxAdmV "accBase" = 221 ∧ cxAdmV "addBase" = 236 ∧
    cxAdmV "wExp" = 2 ∧ cxAdmV "wMul" = 2 ∧ cxAdmV "W" = 7 ∧ cxAdmV "gSep" = 15 ∧
    cxAdmV "pieceLen" = 15 ∧ cxAdmV "lgPiece" = 3 ∧ cxAdmV "addrZone" = 93 ∧
    cxAdmV "ancZone" = 62 ∧ cxAdmV "expWire" = 252 ∧ cxAdmV "recBase" = 258 ∧
    cxAdmV "numMults" = 3 ∧ cxAdmV "numWinMul" = 8 ∧ cxAdmV "tSize" = 16 ∧
    cxAdmV "ctrlWire" = 264 ∧ cxAdmV "nA" = 5 ∧ cxAdmV "recSlots" = 1189 ∧ cxAdmV "ehM" = 4 ∧
    cxAdmV "ehL" = 1 ∧ cxAdmV "ehD" = 3 ∧ cxAdmV "ehA" = 1 ∧ cxAdmV "ehR0" = 1 ∧
    cxAdmV "ehB" = 0 := by
  simp [cxAdmV, cxAdmParams]

/-- The point meets every field of the decoded top `requires`; the table and phase clauses hold
    for every index because the two tables are their decoders. -/
theorem cxAdm_req : CxTopReq cxAdmV cxAdmT cxAdmTbar := by
  obtain ⟨vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vacc, vadd, vwE, vwM, vW, vG, vL,
    vlg, vaz, vanz, vxw, vrb, vnM, vnW, vts, vctrl, vnA, vrs, vehM, vehL, vehD, vehA, vehR0,
    vehB⟩ := cxAdmV_eq
  refine
    { wE := ?_, wM := ?_, nM := ?_, nW := ?_, nA0 := ?_, cm := ?_, cmb := ?_, pad := ?_,
      budget := ?_, gS := ?_, pl2 := ?_, gpl := ?_, lg1 := ?_, lg2 := ?_, odd := ?_,
      Nbits := ?_, inv := ?_, Ninv := ?_, g1 := ?_, gN := ?_, gi0 := ?_, giN := ?_,
      ginv := ?_, ts := ?_, W0 := ?_, NW := ?_,
      tbound := fun j _ ↦ by
        unfold cxAdmT decodeTable cxAdmTableF tableValueSN
        rw [vW]
        exact mod_lt_pow (by norm_num) (by norm_num),
      table := ?table, phase := ?phase,
      WP := ?_, cover := ?_, nwr := ?_, fit := ?_, nWc := ?_, recS := ?_, fitR := ?_, ehL := ?_,
      ehM := ?_, ehD := ?_, nA5 := ?_, ehA := ?_, ehR0 := ?_, ehR0M := ?_, nAeq := ?_,
      nMc := ?_, guard := ?guard, factors := ?factors, pw := ?_, wa := ?_, az := ?_, zs := ?_,
      sa := ?_, ax := ?_, xr := ?_, rc := ?_, cd := ?_, gb := ?_, pb := ?_ }
  case table =>
    rw [vnM, vnW, vts, vbits, vN, vg, vgInv, vwE, vwM, vG, vL, vnA, vehL]
    exact decodeTable_clause 3 8 16 cxAdmTableF
  case phase =>
    rw [vnM, vnW, vW, vwE, vwM, vts]
    exact decodePhase_clause (2 * 3 * 8) 7 ((2 + 2) / 2) 16 (by norm_num) cxAdmPhaseF
  case factors =>
    refine ⟨3, 37, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num [vN]
    · norm_num [vehD, vehM]
  all_goals simp only [vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vacc, vadd, vwE, vwM,
    vW, vG, vL, vlg, vaz, vanz, vxw, vrb, vnM, vnW, vts, vctrl, vnA, vrs, vehM, vehL, vehD, vehA,
    vehR0, vehB, cxP]
  all_goals decide +kernel

/-- **The admissible point satisfies the program's parsed top `requires`.**  Every conjunct of
    `cxTopReq.requires`, the `requires` parsed from `CainXu2026.prog` itself, holds at
    `cxAdmCtx`. -/
theorem cainxu2026_admissible_point_satisfies_its_requires (F : Nat) :
    SProp'.holds cxDefs (F + 6) cxAdmCtx cxTopReq.requires :=
  cx_requires_of_req F cxAdmCtx cxAdmV cxAdmT cxAdmTbar cxAdmCtx_var cxAdmCtx_T cxAdmCtx_Tbar
    cxAdm_req

/-- The sub-counts the point's `requires` and cost rest on: one piece at `bits = gSep = 15`, a
    `31`-wire runway register, a `1,152`-measurement lookup chain of `48` lookup-additions of `24`
    measurements each, a `16`-wire address zone stride, and `7,152` Toffolis. -/
theorem cainxu2026_admissible_point_subcounts :
    pieceCountN 15 15 = 1 ∧ regWidthN 15 15 15 = 31 ∧ measLaChainN 2 2 7 3 8 = 1152
      ∧ measLookupAddN 4 7 = 24 ∧ zoneStrideN 2 2 = 16
      ∧ cxTopToffN 15 8 15 15 3 2 2 3 8 = 7152 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## The column at the point -/

/-- The gadgets whose calls the priced rows open (`BasisCostPieces.pieces`): the route from the
    program to its lookup-additions, and from the coset preparation to its constant additions. -/
def cxOpened : List String :=
  ["cxModExp", "cxMultiplication", "cxMultiplyAdd", "cxLaAt",
   "cosetPrepFromZero", "mulFromLowConst", "mulAccConstLow", "mulAccConst", "ctrlAddConst"]

/-- The costs of the 103 parts of the program at the admissible point, in program order: the two
    coset preparations (26 parts each: a Hadamard layer, 8 then 15 controlled constant additions
    around a swap, and one constant addition), the Hadamards of the exponent, the control's `X`,
    the 48 lookup-additions, and the readout as one part. -/
def cxAdmPartCosts : List Cost :=
  [⟨0, 0, 8, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨0, 0, 45, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 66, 0, 0⟩,
   ⟨210, 30, 64, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩,
   ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨0, 0, 8, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨0, 0, 45, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩,
   ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 66, 0, 0⟩, ⟨210, 30, 64, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩,
   ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 60, 0, 0⟩,
   ⟨0, 0, 6, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨833, 119, 344, 0, 24⟩, ⟨833, 119, 342, 0, 24⟩,
   ⟨833, 119, 346, 0, 24⟩, ⟨833, 119, 352, 0, 24⟩, ⟨833, 119, 349, 0, 24⟩, ⟨833, 119, 347, 0, 24⟩,
   ⟨833, 119, 346, 0, 24⟩, ⟨833, 119, 336, 0, 24⟩, ⟨833, 119, 354, 0, 24⟩, ⟨833, 119, 355, 0, 24⟩,
   ⟨833, 119, 359, 0, 24⟩, ⟨833, 119, 360, 0, 24⟩, ⟨833, 119, 356, 0, 24⟩, ⟨833, 119, 357, 0, 24⟩,
   ⟨833, 119, 359, 0, 24⟩, ⟨833, 119, 344, 0, 24⟩, ⟨833, 119, 330, 0, 24⟩, ⟨833, 119, 334, 0, 24⟩,
   ⟨833, 119, 340, 0, 24⟩, ⟨833, 119, 347, 0, 24⟩, ⟨833, 119, 352, 0, 24⟩, ⟨833, 119, 356, 0, 24⟩,
   ⟨833, 119, 356, 0, 24⟩, ⟨833, 119, 338, 0, 24⟩, ⟨833, 119, 359, 0, 24⟩, ⟨833, 119, 363, 0, 24⟩,
   ⟨833, 119, 370, 0, 24⟩, ⟨833, 119, 371, 0, 24⟩, ⟨833, 119, 367, 0, 24⟩, ⟨833, 119, 364, 0, 24⟩,
   ⟨833, 119, 355, 0, 24⟩, ⟨833, 119, 340, 0, 24⟩, ⟨833, 119, 338, 0, 24⟩, ⟨833, 119, 332, 0, 24⟩,
   ⟨833, 119, 328, 0, 24⟩, ⟨833, 119, 334, 0, 24⟩, ⟨833, 119, 340, 0, 24⟩, ⟨833, 119, 348, 0, 24⟩,
   ⟨833, 119, 354, 0, 24⟩, ⟨833, 119, 338, 0, 24⟩, ⟨833, 119, 370, 0, 24⟩, ⟨833, 119, 371, 0, 24⟩,
   ⟨833, 119, 372, 0, 24⟩, ⟨833, 119, 360, 0, 24⟩, ⟨833, 119, 356, 0, 24⟩, ⟨833, 119, 349, 0, 24⟩,
   ⟨833, 119, 347, 0, 24⟩, ⟨833, 119, 334, 0, 24⟩, ⟨8, 0, 38, 12, 37⟩]

set_option maxHeartbeats 4000000 in
/-- **The whole program prices at the admissible point.**  Every `.call` of `cxProgC` inlines at
    40 peels with the point's tables bound, and the cost walk returns this vector. -/
theorem cainxu2026_prices_at_the_admissible_point :
    Circ.cost? cxProgEnvAdm cxAdmArrs (elabAt cxGadgets cxAdmArrs 40 cxProgEnvAdm cxProgC)
      = some { t := 50072, toff := 7152, cliff := 20260, rot := 12, meas := 1189 } := by
  have h := cost?_of_pieces (genv := cxGadgets) (aenv := cxAdmArrs) cxOpened 20
    (cenv := cxProgEnvAdm) (f := 40) (env := cxProgEnvAdm) (c := cxProgC) cxAdmPartCosts
    (by decide +kernel)
    (by
      intro i hi
      replace hi : i < 103 := hi
      interval_cases i <;> decide +kernel)
  exact h.trans (by decide)

/-- The `resource` line's ℕ model reads the same vector at the point, with the point's table. -/
theorem cxTopCost_at_the_admissible_point :
    cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1
      = { t := 50072, toff := 7152, cliff := 20260, rot := 12, meas := 1189 } := by
  decide +kernel

/-- **The line and the circuit agree at the admissible point, key by key.**

    toff = 7152   meas = 1189   t = 50072   cliff = 20260   rot = 12

`t = 7·7152 + 8`, the `8` being the readout ladder's `d = 1` sites; `rot = 12` is its `d ≥ 2`
sites (trip lengths `0, 1, 2, 3, 4, 0` over the `nA + ehL = 6` exponent bits). -/
theorem cainxu2026_line_and_circuit_agree_at_the_admissible_point :
    (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).toff = 7152
      ∧ (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).meas = 1189
      ∧ (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).t = 50072
      ∧ (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).cliff = 20260
      ∧ (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).rot = 12 := by
  rw [cxTopCost_at_the_admissible_point]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cxAdm_look (s : String) (n : Nat) (h : cxAdmV s = n) :
    cxAdmCtx.lookupVar s = ((n : ℕ) : ℂ) := by
  rw [cxAdmCtx_var, h]

/-- **`cainxu2026`'s column at an admissible point.**  At one context, `cxAdmCtx`, the program's
    parsed top `requires` holds and the whole program's circuit, elaborated with the point's
    tables, prices to what its parsed `resource` block reads. -/
theorem cainxu2026_column_is_satisfiable :
    SProp'.holds cxDefs 64 cxAdmCtx cxTopReq.requires
      ∧ SpecCost cxProgEnvAdm cxAdmArrs (elabAt cxGadgets cxAdmArrs 40 cxProgEnvAdm cxProgC)
          cxTopReq cxDefs 64 cxAdmCtx := by
  refine ⟨cainxu2026_admissible_point_satisfies_its_requires 58, ?_⟩
  refine Meaning.SpecCost.intro cainxu2026_prices_at_the_admissible_point ?_
  obtain ⟨-, vbits, vcm, vN, vNinv, -, -, -, -, -, -, vwE, vwM, vW, vG, vL, vlg, -, -, -, -,
    vnM, vnW, vts, -, vnA, -, -, vehL, -, -, -, -⟩ := cxAdmV_eq
  have h := cainxu2026_R_count_at cxAdmCtx cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1
    (funext cxAdmCtx_T) (cxAdm_look _ _ vbits) (cxAdm_look _ _ vcm) (cxAdm_look _ _ vN)
    (cxAdm_look _ _ vNinv) (cxAdm_look _ _ vG) (cxAdm_look _ _ vL) (cxAdm_look _ _ vlg)
    (cxAdm_look _ _ vwE) (cxAdm_look _ _ vwM) (cxAdm_look _ _ vW) (cxAdm_look _ _ vnM)
    (cxAdm_look _ _ vnW) (cxAdm_look _ _ vts) (cxAdm_look _ _ vnA) (cxAdm_look _ _ vehL)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [cxTopCost_at_the_admissible_point] at h

/-- The priced vector is nonzero on every constrained key: a column welded where every key reads
    `0` would satisfy `specCostOK` and say nothing. -/
theorem cainxu2026_admissible_cost_is_nonzero :
    0 < (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).t
      ∧ 0 < (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).toff
      ∧ 0 < (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).cliff
      ∧ 0 < (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).rot
      ∧ 0 < (cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1).meas := by
  rw [cxTopCost_at_the_admissible_point]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## The two parameter axes at the point

Two parts of the line are exercised at the admissible point and silent at §21h's `cxProgEnv`
(`nA = 1`, `wMul = 1`); a one-parameter perturbation of the point isolates each, and the line and
the circuit agree on both rows of each axis.  The perturbed rows are not admissible; they move one
parameter and keep the point's tables.

* Axis `nA`, the readout ladder.  `cxIQFTRead`'s inner trip `k` sits at `u = lo + k`, so its `Rz`
  index is `d = L − k`, running `L, L−1, …, 1`; `crzCost` charges `{t := 2, cliff := 2}` at
  `d = 1` and `{rot := 2, cliff := 2}` above it, and the line charges `2*(Σ min(L,1))` and
  `2*(Σ max(L−1,0))` over the trip lengths `L = ladderLen(1, nA, p, 0)`.  At `nA = 5` these are
  `0, 1, 2, 3, 4, 0`; at `nA = 1` they are all `0`.
* Axis `wMul`, the lookup-addition chain.  `w = wExp + wMul` moves from `4` to `3`; the
  power-product release trips (`cliffPPRelease`) and the unlookup's phase grid (`czUnlookup`) are
  functions of the halves `halfLo(w)`, `halfHi(w)`. -/

/-- The point with one parameter moved: `nA = 1`. -/
def cxProgEnvAdmNA1 : VarEnv := cxAdmParams.map (fun p ↦ if p.1 == "nA" then ("nA", 1) else p)

/-- The point with one parameter moved: `wMul = 1`. -/
def cxProgEnvAdmWM1 : VarEnv := cxAdmParams.map (fun p ↦ if p.1 == "wMul" then ("wMul", 1) else p)

/-- The costs of the same 103 parts at `nA = 1`. Only the Hadamards of the exponent and the
    readout move. -/
def cxNA1PartCosts : List Cost :=
  [⟨0, 0, 8, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨0, 0, 45, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 66, 0, 0⟩,
   ⟨210, 30, 64, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩,
   ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨0, 0, 8, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨0, 0, 45, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩,
   ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 66, 0, 0⟩, ⟨210, 30, 64, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩,
   ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 60, 0, 0⟩,
   ⟨0, 0, 2, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨833, 119, 344, 0, 24⟩, ⟨833, 119, 342, 0, 24⟩,
   ⟨833, 119, 346, 0, 24⟩, ⟨833, 119, 352, 0, 24⟩, ⟨833, 119, 349, 0, 24⟩, ⟨833, 119, 347, 0, 24⟩,
   ⟨833, 119, 346, 0, 24⟩, ⟨833, 119, 336, 0, 24⟩, ⟨833, 119, 354, 0, 24⟩, ⟨833, 119, 355, 0, 24⟩,
   ⟨833, 119, 359, 0, 24⟩, ⟨833, 119, 360, 0, 24⟩, ⟨833, 119, 356, 0, 24⟩, ⟨833, 119, 357, 0, 24⟩,
   ⟨833, 119, 359, 0, 24⟩, ⟨833, 119, 344, 0, 24⟩, ⟨833, 119, 330, 0, 24⟩, ⟨833, 119, 334, 0, 24⟩,
   ⟨833, 119, 340, 0, 24⟩, ⟨833, 119, 347, 0, 24⟩, ⟨833, 119, 352, 0, 24⟩, ⟨833, 119, 356, 0, 24⟩,
   ⟨833, 119, 356, 0, 24⟩, ⟨833, 119, 338, 0, 24⟩, ⟨833, 119, 359, 0, 24⟩, ⟨833, 119, 363, 0, 24⟩,
   ⟨833, 119, 370, 0, 24⟩, ⟨833, 119, 371, 0, 24⟩, ⟨833, 119, 367, 0, 24⟩, ⟨833, 119, 364, 0, 24⟩,
   ⟨833, 119, 355, 0, 24⟩, ⟨833, 119, 340, 0, 24⟩, ⟨833, 119, 338, 0, 24⟩, ⟨833, 119, 332, 0, 24⟩,
   ⟨833, 119, 328, 0, 24⟩, ⟨833, 119, 334, 0, 24⟩, ⟨833, 119, 340, 0, 24⟩, ⟨833, 119, 348, 0, 24⟩,
   ⟨833, 119, 354, 0, 24⟩, ⟨833, 119, 338, 0, 24⟩, ⟨833, 119, 370, 0, 24⟩, ⟨833, 119, 371, 0, 24⟩,
   ⟨833, 119, 372, 0, 24⟩, ⟨833, 119, 360, 0, 24⟩, ⟨833, 119, 356, 0, 24⟩, ⟨833, 119, 349, 0, 24⟩,
   ⟨833, 119, 347, 0, 24⟩, ⟨833, 119, 334, 0, 24⟩, ⟨0, 0, 6, 0, 33⟩]

set_option maxHeartbeats 4000000 in
/-- The `nA = 1` row prices. -/
theorem cainxu2026_prices_at_nA_one :
    Circ.cost? cxProgEnvAdmNA1 cxAdmArrs (elabAt cxGadgets cxAdmArrs 40 cxProgEnvAdmNA1 cxProgC)
      = some { t := 50064, toff := 7152, cliff := 20224, rot := 0, meas := 1185 } := by
  have h := cost?_of_pieces (genv := cxGadgets) (aenv := cxAdmArrs) cxOpened 20
    (cenv := cxProgEnvAdmNA1) (f := 40) (env := cxProgEnvAdmNA1) (c := cxProgC) cxNA1PartCosts
    (by decide +kernel)
    (by
      intro i hi
      replace hi : i < 103 := hi
      interval_cases i <;> decide +kernel)
  exact h.trans (by decide)

/-- **The ladder columns agree on both rows of the `nA` axis.**  The line matches
    `cainxu2026_prices_at_nA_one` and `cainxu2026_prices_at_the_admissible_point`: from `nA = 1`
    to `nA = 5` the ladder adds `t + 8` (its `d = 1` sites) and `rot + 12`, and the four extra
    exponent bits add `4` measurements; `toff` does not move. -/
theorem cainxu2026_ladder_columns_agree_on_the_nA_axis :
    cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 1 1
        = { t := 50064, toff := 7152, cliff := 20224, rot := 0, meas := 1185 }
      ∧ cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1
        = { t := 50072, toff := 7152, cliff := 20260, rot := 12, meas := 1189 } :=
  ⟨by decide +kernel, cxTopCost_at_the_admissible_point⟩

/-- The readout ladder's trip lengths at the admissible point and the three read-out columns
    they give: `t` gets `2` per nonzero trip, `rot` gets `2·(L − 1)`, `clifford` gets `1 + 2·L`. -/
theorem cainxu2026_ladder_trip_lengths_at_the_admissible_point :
    (List.range 6).map (fun p => ladderLenN 1 5 p 0) = [0, 1, 2, 3, 4, 0]
      ∧ (∑ p ∈ Finset.range 6, tIdealReadN 1 5 p) = 8
      ∧ (∑ p ∈ Finset.range 6, rotIdealReadN 1 5 p) = 12
      ∧ (∑ p ∈ Finset.range 6, cliffIdealReadN 1 5 p) = 26 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The costs of the same 103 parts at `wMul = 1`. The 48 lookup-additions move. -/
def cxWM1PartCosts : List Cost :=
  [⟨0, 0, 8, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨0, 0, 45, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 66, 0, 0⟩,
   ⟨210, 30, 64, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩,
   ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨0, 0, 8, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨0, 0, 45, 0, 0⟩,
   ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 72, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩,
   ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 70, 0, 0⟩, ⟨210, 30, 68, 0, 0⟩,
   ⟨210, 30, 68, 0, 0⟩, ⟨210, 30, 66, 0, 0⟩, ⟨210, 30, 64, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩,
   ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 62, 0, 0⟩, ⟨210, 30, 60, 0, 0⟩,
   ⟨0, 0, 6, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨770, 110, 216, 0, 15⟩, ⟨770, 110, 216, 0, 15⟩,
   ⟨770, 110, 217, 0, 15⟩, ⟨770, 110, 219, 0, 15⟩, ⟨770, 110, 218, 0, 15⟩, ⟨770, 110, 218, 0, 15⟩,
   ⟨770, 110, 217, 0, 15⟩, ⟨770, 110, 219, 0, 15⟩, ⟨770, 110, 223, 0, 15⟩, ⟨770, 110, 222, 0, 15⟩,
   ⟨770, 110, 222, 0, 15⟩, ⟨770, 110, 223, 0, 15⟩, ⟨770, 110, 224, 0, 15⟩, ⟨770, 110, 223, 0, 15⟩,
   ⟨770, 110, 223, 0, 15⟩, ⟨770, 110, 223, 0, 15⟩, ⟨770, 110, 211, 0, 15⟩, ⟨770, 110, 212, 0, 15⟩,
   ⟨770, 110, 214, 0, 15⟩, ⟨770, 110, 216, 0, 15⟩, ⟨770, 110, 218, 0, 15⟩, ⟨770, 110, 220, 0, 15⟩,
   ⟨770, 110, 220, 0, 15⟩, ⟨770, 110, 220, 0, 15⟩, ⟨770, 110, 222, 0, 15⟩, ⟨770, 110, 224, 0, 15⟩,
   ⟨770, 110, 227, 0, 15⟩, ⟨770, 110, 228, 0, 15⟩, ⟨770, 110, 227, 0, 15⟩, ⟨770, 110, 226, 0, 15⟩,
   ⟨770, 110, 223, 0, 15⟩, ⟨770, 110, 221, 0, 15⟩, ⟨770, 110, 215, 0, 15⟩, ⟨770, 110, 213, 0, 15⟩,
   ⟨770, 110, 211, 0, 15⟩, ⟨770, 110, 212, 0, 15⟩, ⟨770, 110, 213, 0, 15⟩, ⟨770, 110, 217, 0, 15⟩,
   ⟨770, 110, 219, 0, 15⟩, ⟨770, 110, 220, 0, 15⟩, ⟨770, 110, 227, 0, 15⟩, ⟨770, 110, 228, 0, 15⟩,
   ⟨770, 110, 228, 0, 15⟩, ⟨770, 110, 225, 0, 15⟩, ⟨770, 110, 225, 0, 15⟩, ⟨770, 110, 221, 0, 15⟩,
   ⟨770, 110, 221, 0, 15⟩, ⟨770, 110, 218, 0, 15⟩, ⟨8, 0, 38, 12, 37⟩]

set_option maxHeartbeats 4000000 in
/-- The `wMul = 1` row prices. -/
theorem cainxu2026_prices_at_wMul_one :
    Circ.cost? cxProgEnvAdmWM1 cxAdmArrs (elabAt cxGadgets cxAdmArrs 40 cxProgEnvAdmWM1 cxProgC)
      = some { t := 47048, toff := 6720, cliff := 14006, rot := 12, meas := 757 } := by
  have h := cost?_of_pieces (genv := cxGadgets) (aenv := cxAdmArrs) cxOpened 20
    (cenv := cxProgEnvAdmWM1) (f := 40) (env := cxProgEnvAdmWM1) (c := cxProgC) cxWM1PartCosts
    (by decide +kernel)
    (by
      intro i hi
      replace hi : i < 103 := hi
      interval_cases i <;> decide +kernel)
  exact h.trans (by decide)

/-- **The chain columns agree on both rows of the `wMul` axis.**  The line matches
    `cainxu2026_prices_at_wMul_one` and `cainxu2026_prices_at_the_admissible_point`: from
    `w = 3` to `w = 4` each of the `48` lookup-additions gains `9` Toffolis (`2^4 − 2^3` in the
    QROM and `1` in the phase-up), and the readout column, a function of `nA` alone, stays at
    `rot = 12`. -/
theorem cainxu2026_chain_column_agrees_on_the_wMul_axis :
    cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 1 7 3 8 16 5 1
        = { t := 47048, toff := 6720, cliff := 14006, rot := 12, meas := 757 }
      ∧ cxTopCost cxAdmT 15 8 111 24207 15 15 3 2 2 7 3 8 16 5 1
        = { t := 50072, toff := 7152, cliff := 20260, rot := 12, meas := 1189 } :=
  ⟨by decide +kernel, cxTopCost_at_the_admissible_point⟩

/-- A power-product release trip at half-width `k` charges `cliffPPRelease(k) = 5·toffPP(k) + k + 1`
    Cliffords (the release cell `H ⨾ measure ⨾ when(CZ ⨾ X)` is `1 + 3 + 1` per Toffoli of the
    power product).  At `w = 3` the halves are `(1, 2)`, at `w = 4` both are `2`, and
    `toffPP(1) = 0`, `toffPP(2) = 1`. -/
theorem cliffPPRelease_costs_five_per_release_trip :
    cliffPPReleaseN 1 = 2 ∧ cliffPPReleaseN 2 = 8 ∧ toffPPN 1 = 0 ∧ toffPPN 2 = 1
      ∧ (halfLoN 3, halfHiN 3) = (1, 2) ∧ (halfLoN 4, halfHiN 4) = (2, 2) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `cliffUnlookup`'s `3*czUnlookup(…)` term: the phase grid is one parity-guarded `CZ` per cell,
    `CZ = H·CX·H` priced `crzCost 0 = { cliff := 3 }`, whatever the table holds.  At the point,
    `(ww, w) = (7, 4)`: `2^2 · 2^2 = 16` cells, so the term is `48` of the unlookup's `84`. -/
theorem cliffUnlookup_charges_three_per_CZ :
    czUnlookupN 4 = 16
      ∧ cliffUnlookupN 7 4 = 84
      ∧ cliffUnlookupN 7 4 = 36 + 3 * czUnlookupN 4 :=
  ⟨by decide, by decide, by decide⟩

end FormalRV.Audit.CainXu2026.ResourceProof
