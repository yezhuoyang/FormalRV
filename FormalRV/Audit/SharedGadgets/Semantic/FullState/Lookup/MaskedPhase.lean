import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.UnlookPhaseup

/-!
# Full-state phase rows of the masked-phase leaves: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.MaskedPhase` that read no
program: `mpfCount`, `mpfParams`, `mpfPhaseBody`, `parN`, `mppBinds`. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.MaskedPhase` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The masked-phase leaves under their full-state phase rows

`maskedPhaseParity` (GE2021, §3–§6): cell `(mL, mH)` applies `CZ(ppLow + mL, ppHigh + mH)` once
for every selected record that reads `1`. On a word pair whose records agree, each cell multiplies
the pair by the sign of its `CZ` on each word, so the grid multiplies a word with record band `r`
by `(-1)^parityPhase(…, r, z)`.

`maskedPhaseFlips` (Gidney2025, CainXu2026, §1–§2): each `CZ` of the masked grid multiplies a word
by `-1` when both of its wires hold `1`; the row keeps every word and records the sign
`(-1)^maskedPhase(…, z)`. The lemmas take the gadget table, the define table and the spec block,
so each paper instantiates them with its own parse. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisAsc (ascCom ascCom_succ ascCom_zero)
open FormalRV.QParamSpec.BasisCZ (czGridMat c_eval_czGridCom czGridMat_on_basis czCom czUCom
  f_to_vec_cz)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf cif_pair_channel cifKappa cifSem)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (mpfCom tripOff)
open GEWordContract
open Matrix
open FormalRV.Shor.ProgramAdapters.ParityGridPair (parCell mppCom ind ite_sign czCom_pair parCell_pair
  ascCom_sign mppCount mpp_pair)

/-! ### §1 `maskedPhaseFlips`: the grid, its lowering and its sign -/

/-- the masked grid's sign count on a word -/
def mpfCount (kL kH ppLow ppHigh tOff : Nat) (tb : Nat → Nat) (z : Nat) : Nat :=
  ∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH),
    bitN (tb (tOff + i)) j * bitN z (ppLow + i) * bitN z (ppHigh + j)

/-! ### §2 `maskedPhaseFlips`: the phase define and the row -/

def mpfParams : List String := ["kL", "kH", "ppLow", "ppHigh", "tOff", "z"]

def mpfPhaseBody : SExpr :=
  .sum "mL" ((SExpr.lit 2).pow (.var "kL")) (.sum "mH" ((SExpr.lit 2).pow (.var "kH"))
    (((SExpr.app "bit" [SExpr.idx "Tbar" ((SExpr.var "tOff").add (.var "mL")), .var "mH"]).mul
      (SExpr.app "bit" [.var "z", (SExpr.var "ppLow").add (.var "mL")])).mul
      (SExpr.app "bit" [.var "z", (SExpr.var "ppHigh").add (.var "mH")])))

structure MpfLk (c : Ctx) (kL kH ppLow ppHigh tOff : Nat) (tb : Nat → Nat) : Prop where
  kL : c.lookupVar "kL" = (kL : ℂ)
  kH : c.lookupVar "kH" = (kH : ℂ)
  lo : c.lookupVar "ppLow" = (ppLow : ℂ)
  hi : c.lookupVar "ppHigh" = (ppHigh : ℂ)
  off : c.lookupVar "tOff" = (tOff : ℂ)
  arr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)

theorem MpfLk.bind {c : Ctx} {kL kH ppLow ppHigh tOff : Nat} {tb : Nat → Nat}
    (h : MpfLk c kL kH ppLow ppHigh tOff tb) (v : String)
    (hv : v ∉ ["kL", "kH", "ppLow", "ppHigh", "tOff"]) (x : ℂ) :
    MpfLk (c.withVar v x) kL kH ppLow ppHigh tOff tb := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.kL, lk_ne _ hv.2.1 h.kH, lk_ne _ hv.2.2.1 h.lo,
    lk_ne _ hv.2.2.2.1 h.hi, lk_ne _ hv.2.2.2.2 h.off, h.arr⟩

/-! ### §4 The sign on words: `parityPhase` -/

/-- `parityPhase(W, kL, kH, ppLow, ppHigh, tOff, r, z)` -/
def parN (W kL kH pl ph tv : Nat) (tb : Nat → Nat) (r z : Nat) : Nat :=
  ((List.range W).map (fun i ↦ bitN r i * mpfCount kL kH pl ph (tripOff W kL tv i) tb z)).sum

/-! ### §6 The row, and the parsed call -/

abbrev mppBinds (dim W kL kH pl ph tv cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("W", W), ("kL", kL), ("kH", kH), ("ppLow", pl), ("ppHigh", ph), ("tOff", tv),
    ("cb", cb)]

end GEFullStatePilot
