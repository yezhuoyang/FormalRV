/-
  FormalRV.Audit.GidneyEkera2021.Semantic.Readout — the two MEASURING rows, `readout` and
  `gExpAllMeasure`.

  ⚠ Both were FALSE as written until `02893ce9`: neither `requires` mentioned `cb`.  The
  separation conjuncts are what makes either provable.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings
-- for `kb_measureBandAt` / `BitAt` — the BIT-GENERAL transport `readout` needs.
import FormalRV.Examples.Grover.Readout
-- for `specTriple_of_expMeasure` — `gExpAllMeasure` is BYTE-IDENTICAL to
-- `80_CainXu2026.prog`'s `cxExpMeasure`, so the row is an INSTANTIATION of the shared
-- driver, not a second proof.
import FormalRV.QParamSpec.Basis.MeasBasis
open FormalRV.QParamSpec.BasisAncillaFreshness
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisAncillaFreshness (BitAt bitAt_pureOf)
open FormalRV.Examples.Grover.Readout (kb_measureBandAt)
open FormalRV.QParamSpec.BasisMeasBasis

qparmspec_def geReadoutReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "readout"
qparmspec_def geEMReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gExpAllMeasure"

/-! ## §4 ★★★★★★ `readout` — A MEASUREMENT THAT CHANGES NOTHING

The gadget is `for 0 ≤ i < regWidth: measure B+i ↦ c[cb+i]` with **no fixup at all**, and its
`ensures` is its `assumes`: `|u⟩` on the same band.  That is TRUE and it is not a triviality —
a Z-measurement of a Z-eigenstate has a determinate outcome and does not disturb it — but until
2026-08-26 nothing in the tree could STATE it:

  * the basis rail (`specTriple_of_basis_relabel`, §12c's transplant) needs `Gate.applyNat` and
    cannot see a `measure`;
  * the stabilisation rail went through `satisfiesWriter_ketConst_of_support`, which fixes ONE bit
    for the whole band — right for `|0⟩_band`, useless for `|u⟩_band` at a SYMBOLIC `u`;
  * the release calculus (`PZ`/`KZ`/`EZ`) is about ZERO-ness, and `pz_meas` demands `q ≠ m` — but
    here the tracked wire is one the loop MEASURES, at every trip.

★ THREE PIECES CLOSED IT, all of them general and none of them about this lane:
  `FormalRV.Examples.Grover.Ancilla.BitAt`/`PB`/`KB` (the transport at a GENERAL bit, with `ZeroAt = BitAt … false`
  pinned by `rfl`), `FormalRV.Examples.Grover.Ancilla.bitAt_meas_self` (measuring the tracked wire keeps its bit),
  and Rail §12g `specTriple_of_ketE_stabilises` (the value-band driver).

⚠⚠⚠ THIS BLOCK'S `requires` WAS FALSE AS WRITTEN and was repaired the same day — it never
constrained `cb`, so `cb = B` was admitted and the cell became `Com.meas w (X w) cskip`,
measure-and-RESET.  `hsep` below IS the repaired conjunct.  See the ⚠ note above `spec readout`
in `60_GE2021.prog`.
⚠⚠ SCOPE: this block also carries `outcomes Pr[c[cb,cb+regWidth) = u] = 1`, which `specTriple`
does not see.  The row below is the STATE half only. -/

/-- the spec's base expression `pBase + (numMults%2)*(wBase − pBase)`, named once. -/
def roLO : SExpr :=
  (SExpr.var "pBase").add
    ((SExpr.mod (.var "numMults") (.lit 2)).mul ((SExpr.var "wBase").sub (.var "pBase")))

def roNE : SExpr := SExpr.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]

def roBand : Band := .range .q roLO (roLO.add roNE)

theorem ro_binders : geReadoutReq.binders = [("u", some ((SExpr.lit 2).pow roNE))] := rfl

theorem ro_assumes : geReadoutReq.assumes
    = some { ket := .w (.ketE (.var "u") roBand) } := rfl

/-- the RECORD band the measurement writes.  ⚠ It is named by an EQUATION in the `ensures`, not by
a ket — a classical register is not a quantum state (`Assertion.creg`). -/
def roCBand : Band := .range .c (SExpr.var "cb") ((SExpr.var "cb").add roNE)

/-- ★★ the `ensures`' QUANTUM half — unchanged, and still equal to the `assumes`: a measurement
does not move the qubits. -/
theorem ro_ensures : geReadoutReq.ensures
    = some { ket := .w (.ketE (.var "u") roBand), creg := [(roCBand, .var "u")] } := rfl

/-- ★★★★★ **AND THE `ensures` NOW SAYS WHAT THE RECORD HOLDS — AS AN EQUATION.**

⚠⚠ Until 2026-08-31 no `ensures` in ANY of the three papers mentioned the classical register, so
the post-condition could not determine what `outcomes` reads and the Born column was independent
information.  The grammar had only one way to say it — `|v⟩_c[…]` — and a ket is the wrong notation
for a record: it denotes the right projector but signals a superposition a classical register
cannot be in.  `Assertion.creg` is the separate equational column, and this is `readout`'s. -/
theorem ro_ensures_names_the_record :
    (geReadoutReq.ensures.map (·.creg)) = some [(roCBand, SExpr.var "u")] := rfl

/-- ⚠ …and the `assumes` names none — the record is what the unit PRODUCES. -/
theorem ro_assumes_names_no_record : (geReadoutReq.assumes.map (·.creg)) = some [] := rfl

/-! ### §4a THE PARSE PINS — the gadget body -/

def roBEg : GExpr :=
  (GExpr.var "pBase").add
    ((GExpr.mod (.var "numMults") (.lit 2)).mul ((GExpr.var "wBase").sub (.var "pBase")))

def roNEg : GExpr :=
  ((((GExpr.var "bits").add (.var "gSep")).sub (.lit 1)).div (.var "gSep")).mul
    (((GExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

/-- the parsed body, verbatim. -/
def roLoop : Circ :=
  Circ.forRange "i" (.lit 0) roNEg
    (Circ.measure (roBEg.add (.var "i")) ((GExpr.var "cb").add (.var "i")))

theorem ro_is_the_parse :
    (GadgetEnv.find geGadgets "readout").map (·.body) = some roLoop := rfl

theorem ro_params :
    (GadgetEnv.find geGadgets "readout").map (·.params)
      = some ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults", "cb"] := rfl

/-! ### §4b THE ROW — RELOCATED 2026-08-31

⚠ `readout_correct` proved the OLD `ensures` (quantum band only) through a `BitAt` route whose
hypothesis EXCLUDED the record slots (`hq : q ≠ cb + x`) — so it cannot be extended to the repaired
column, by construction.  The row is now proved in
`FormalRV/Audit/GidneyEkera2021/Semantic/ReadoutOutcomes.lean` from the loop's CHANNEL, which
carries the record slots as ordinary wires; and the Born column falls out of the SAME support fact.
-/

/-- ★ THE LOWERING, AT LITERAL PARAMETERS — COMPUTED by `rfl`, not assumed.

⚠ It cannot be `⟨_, rfl⟩` at SYMBOLIC parameters: `Circ.toBaseCom` walks `unrollAsc` at the trip
count `roNEg.eval env []`, which does not reduce until the count is a NUMERAL.  That is why
`readout_correct` takes `C`/`hC` rather than producing them.

★ THE POINT: `bits=1, gSep=1, pieceLen=1` gives `regWidth = 3`, and `numMults = 1` makes
`(numMults%2)*(wBase-pBase)` FIRE — at `numMults = 0` the base collapses to `pBase` and the
modular half of the expression goes untested. -/
theorem readout_lower_3 :
    ∃ C : BaseCom 12,
      (elabAt geGadgets [] (0 + 2)
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)]
          roLoop).toBaseCom [] 12
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] 0
        = some C := ⟨_, rfl⟩

/-- ⚠⚠ the ELABORATION-side numbers at that point, CHECKED rather than asserted: the band base is
`4` and the trip count is `3`. -/
theorem readout_env_numbers :
    roBEg.eval
        [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] []
      = 4
  ∧ roNEg.eval
        [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] []
      = 3 := ⟨rfl, rfl⟩
/-! ### §4c THE THREE `define`s `regWidth` STANDS ON

★ `regWidth`, `pieceCount` and `ceilDiv` — and their three `rfl` lookup pins — live in
`Semantic.Bindings`.  They moved there when `gRunwayAdd` became the second row to read them, which
is the rule that file's header states: a pin more than one row needs belongs with the binding.
They are rewritten into the evaluations below exactly as before. -/

/-- the witness context: `bits=1, gSep=1, pieceLen=1, pBase=0, wBase=4, numMults=1, cb=8`. -/
noncomputable def roCtx : Ctx :=
  { vars := [("bits", ((1 : Nat) : ℂ)), ("gSep", ((1 : Nat) : ℂ)), ("pieceLen", ((1 : Nat) : ℂ)),
             ("pBase", ((0 : Nat) : ℂ)), ("wBase", ((4 : Nat) : ℂ)),
             ("numMults", ((1 : Nat) : ℂ)), ("cb", ((8 : Nat) : ℂ)),
             ("dim", ((12 : Nat) : ℂ))] }

/-- ⚠ the `define` REALLY EVALUATES: `regWidth(1,1,1) = 3`, at fuel `8`.  ★ Worth pinning on its
own — a `define` that fails to resolve evaluates to `0`, and a band of width `0` would make every
cell obligation below VACUOUSLY true. -/
theorem ro_regWidth_is_three : toN (SExpr.evalF geDefs 8 roCtx roNE) = 3 := by
  simp [roCtx, roNE, SExpr.evalF, Ctx.lookupVar, toN, toI,
        ge_regWidth_lookup, ge_pieceCount_lookup, ge_ceilDiv_lookup,
        geRegWidthBody, gePieceCountBody, geCeilDivBody]

/-! ⚠ `readout_is_satisfiable` (the anti-vacuity witness at `bits=1, gSep=1, pieceLen=1`,
`numMults=1`) instantiated the OLD row and moved with it — see `ReadoutOutcomes.lean`. -/

/-! ## §5 ★★★★★★ `gExpAllMeasure` — THE SAME BLOCK AS CAIN–XU's, SO THE SAME PROOF

★★ `60_GE2021.prog`'s `gExpAllMeasure` and `80_CainXu2026.prog`'s `cxExpMeasure` are
BYTE-IDENTICAL — gadget body AND spec — and the five `rfl`s below PROVE that rather than assert it:
the body IS `MeasBasis.emLoop` and the three assertion pins are the same terms.  So this row costs
one application of `specTriple_of_expMeasure`; the measurement semantics, the cell's classical map,
the loop fold and the band invariant are all shared.

⚠⚠ A MEASURING BLOCK ON THE **BASIS** RAIL.  `c_eval_loop_basis` asks only that a cell map basis
states to basis states, which a `Com.meas` does — so no release calculus and no density-matrix
algebra enters.  See `Corpus/MeasBasis.lean`'s header.

⚠ THIS BLOCK'S `requires` WAS FALSE AS WRITTEN (`02893ce9`): it never mentioned `cb`. -/

theorem geEM_binders : geEMReq.binders = [("e", some ((SExpr.lit 2).pow emNE))] := rfl

theorem geEM_assumes : geEMReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand)) } := rfl

theorem geEM_ensures : geEMReq.ensures
    = some { ket := .w (.tensor (.ketConst false emExpBand) (.ketE (.var "e") emRecBand)) } := rfl

/-- ★★★ **THE BODY IS THE SHARED TERM.**  If either paper's text drifts, this `rfl` breaks first. -/
theorem geEM_is_the_parse :
    (GadgetEnv.find geGadgets "gExpAllMeasure").map (·.body) = some emLoop := rfl

theorem geEM_params :
    (GadgetEnv.find geGadgets "gExpAllMeasure").map (·.params)
      = some ["wExp", "expWire", "recBase", "numMults", "cb"] := rfl

/-- ★★★★★★ **`60_GE2021`'s `gExpAllMeasure` MEETS ITS SPEC.** -/
theorem gExpAllMeasure_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim EW CB RB N gf : Nat)
    (env : VarEnv)
    (hEW : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "expWire") = (EW : ℂ))
    (hEWH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "expWire").add emNE)
              = ((EW + N : Nat) : ℂ))
    (hRB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "recBase") = (RB : ℂ))
    (hRBH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "recBase").add emNE)
              = ((RB + N : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "e" (j : ℂ)) (SExpr.var "e")) = j)
    (hNg : emNEg.eval env [] = N)
    (hEWg : ∀ k : Nat, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
    (hCBg : ∀ k : Nat, (GExpr.var "cb").eval (("g", k) :: env) [] = CB)
    (hRBg : ∀ k : Nat, (GExpr.var "recBase").eval (("g", k) :: env) [] = RB)
    (hEd : ∀ k : Nat, k < N → EW + k < dim) (hRd : ∀ k : Nat, k < N → RB + k < dim)
    (hCd : ∀ k : Nat, k < N → CB + k < dim)
    (hER : ∀ a b : Nat, a < N → b < N → EW + a ≠ RB + b)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b : Nat, a < N → b < N → RB + a ≠ CB + b)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets [] (gf + 6) env emLoop).toBaseCom [] dim env 0 = some C) :
    specTriple geEMReq de F c dim C :=
  specTriple_of_expMeasure geEMReq geGadgets de F c dim EW CB RB N gf env
    geEM_binders geEM_assumes geEM_ensures
    hEW hEWH hRB hRBH hX hNg hEWg hCBg hRBg hEd hRd hCd hER hEC hRC C hC

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS** at `numMults = 2, wExp = 1` (so `N = 2`), `expWire = 0`,
`recBase = 2`, `cb = 4`, `dim = 6` — a point the block's REPAIRED `requires` admits.

★ NON-DEGENERACY: `N = 2`, not `1`, so the loop's later trip must not disturb the earlier one;
`expWire + N = 2 = recBase` makes the exp/rec separation TIGHT; `cb = 4 > recBase + N = 4`… is
exactly tight too, so neither disjointness conjunct has slack to hide behind; and `dim = 6` leaves
the top record slot below the register top. -/
theorem gExpAllMeasure_is_satisfiable :
    ∃ C : BaseCom 6,
      (elabAt geGadgets [] (0 + 6)
          [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] emLoop).toBaseCom
          [] 6 [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] 0 = some C
      ∧ specTriple geEMReq geDefs 8
          { vars := [("numMults", ((2 : Nat) : ℂ)), ("wExp", ((1 : Nat) : ℂ)),
                     ("expWire", ((0 : Nat) : ℂ)), ("recBase", ((2 : Nat) : ℂ)),
                     ("cb", ((4 : Nat) : ℂ)), ("dim", ((6 : Nat) : ℂ))] } 6 C := by
  obtain ⟨C, hC⟩ : ∃ C : BaseCom 6,
      (elabAt geGadgets [] (0 + 6)
          [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] emLoop).toBaseCom
          [] 6 [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] 0 = some C :=
    ⟨_, rfl⟩
  refine ⟨C, hC, gExpAllMeasure_correct geDefs 8 _ 6 0 4 2 2 0 _ ?_ ?_ ?_ ?_ ?_ rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by intro k hk; omega) (by intro k hk; omega) (by intro k hk; omega)
    (by intro a b ha hb; omega) (by intro a b ha hb; omega) (by intro a b ha hb; omega) C hC⟩
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]; norm_num
  · intro j; simp [Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]


end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
