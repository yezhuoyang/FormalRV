/-
  FormalRV.Audit.GidneyEkera2021.Semantic.Readout — the two MEASURING rows, `readout` and
  `gExpAllMeasure`.

  ⚠ Both were FALSE as written until `02893ce9`: neither `requires` mentioned `cb`.  The
  separation conjuncts are what makes either provable.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings
-- for `kb_measureBandAt` / `BitAt` — the BIT-GENERAL transport `readout` needs.
import FormalRV.QParamSpec.GroverReadout
-- for `specTriple_of_expMeasure` — `gExpAllMeasure` is BYTE-IDENTICAL to
-- `80_CainXu2026.prog`'s `cxExpMeasure`, so the row is an INSTANTIATION of the shared
-- driver, not a second proof.
import FormalRV.QParamSpec.Corpus.MeasBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.GroverAncilla (BitAt bitAt_pureOf)
open FormalRV.QParamSpec.GroverReadout (kb_measureBandAt)
open FormalRV.QParamSpec.CorpusMeasBasis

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
  `GroverAncilla.BitAt`/`PB`/`KB` (the transport at a GENERAL bit, with `ZeroAt = BitAt … false`
  pinned by `rfl`), `GroverAncilla.bitAt_meas_self` (measuring the tracked wire keeps its bit),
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

/-- ★★ `assumes` AND `ensures` ARE THE SAME TERM — one `rfl`, and it is the whole content of the
block: the measurement is claimed to change nothing. -/
theorem ro_ensures_eq_assumes : geReadoutReq.ensures = geReadoutReq.assumes := rfl

theorem ro_ensures : geReadoutReq.ensures
    = some { ket := .w (.ketE (.var "u") roBand) } := rfl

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

/-! ### §4b THE ROW -/

/-- ★★★★★★ **`60_GE2021`'s `readout` MEETS ITS SPEC** — the band comes back holding `u`, at every
`u` the `assumes` can carry. -/
theorem readout_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N B cb g : Nat) (env : VarEnv)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) roLO = (B : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) (roLO.add roNE) = ((B + N : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "u" (j : ℂ)) (SExpr.var "u")) = j)
    -- ★ the ELABORATION environment agrees with the same three numbers
    (hBg : roBEg.eval env [] = B)
    (hNg : roNEg.eval env [] = N)
    (hcbg : ∀ x : Nat, (GExpr.var "cb").eval (("i", x) :: env) [] = cb)
    -- ★ THE `requires` CONJUNCTS.  `hwd` is the band fitting; `hsep` is the record/data
    --   separation added when this block was repaired — without it the row is FALSE.
    (hwd : ∀ k : Nat, k < N → B + k < dim)
    (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets [] (g + 2) env roLoop).toBaseCom [] dim env 0 = some C) :
    specTriple geReadoutReq de F c dim C := by
  refine specTriple_of_ketE_stabilises geReadoutReq de F c dim C
    (.ketE (.var "u") roBand) (.var "u") roBand ro_assumes ro_ensures ?_
  rw [ro_binders]
  intro j _hj
  set cx : Ctx := c.withVar "u" ((j : Nat) : ℂ) with hcx
  have hwires : Band.wires de F cx roBand = strideWires B 1 N := by
    rw [roBand, wires_range_q de F cx _ _ B (B + N) (hB _) (hH _)]
    congr 1
    omega
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "u")) = j := by rw [hcx]; exact hX j
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "u") roBand))
      = f_to_vec dim (writeBits (strideWires B 1 N) j (fun _ => false)) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, hXc]
  -- ★ THE LOOP FACT, once: the circuit preserves EVERY wire's bit, tracked wire included.
  have hKB : ∀ (q : Nat) (b : Bool), (∀ x : Nat, x < N → q ≠ cb + x) →
      ∀ rho : DensityMat dim, BitAt dim q b rho → BitAt dim q b (c_eval C rho) := by
    intro q b hq rho hrho
    refine kb_measureBandAt (genv := geGadgets) (dim := dim) [] env env g 0
      "i" roNEg (roBEg.add (.var "i")) ((GExpr.var "cb").add (.var "i")) q b ?_ C hC rho hrho
    intro x hx
    have he : GExpr.eval (("i", x) :: env) [] ((GExpr.var "cb").add (GExpr.var "i")) = cb + x := by
      show GExpr.eval (("i", x) :: env) [] (GExpr.var "cb")
             + GExpr.eval (("i", x) :: env) [] (GExpr.var "i") = cb + x
      rw [hcbg x]
      -- the loop variable's own lookup: the cons head matches, so this is a `List.find?` step.
      simp [GExpr.eval]
    rw [he]
    exact hq x (by rwa [hNg] at hx)
  -- ⚠ `intro` FIRST, not `rw`: `underBinders … [] cx k` IS `k cx` definitionally but NOT
  --   syntactically, and `intro` works up to whnf where `rw` matches syntactically (Rail §12c's
  --   trap, third time in this lane).
  intro p hp
  rw [hwires] at hp
  obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem B 1 N p hp
  rw [hvec, hXc]
  have hbit : writeBits (strideWires B 1 N) j (fun _ => false) p.1 = Nat.testBit j p.2 := by
    rw [hqe]; exact writeBits_stride_at B 1 j (by omega) N _ p.2 hlt
  refine hKB p.1 (Nat.testBit j p.2)
    (fun x hx => by rw [hqe]; exact fun he => hsep p.2 x hlt hx (by omega))
    _ ?_
  rw [← hbit]
  exact bitAt_pureOf dim p.1 _ (by rw [hqe]; have := hwd p.2 hlt; omega)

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
/-! ### §4c THE THREE `define`s `regWidth` STANDS ON, PINNED

⚠⚠ **`simp [geDefs]` CANNOT BE USED INSIDE THE FILE THAT DECLARES `geDefs`** — a `qparmspec_defs`
constant has no equation lemmas yet at that point and Lean answers
`enableRealizationsForConst must be called first`.  From a DOWNSTREAM module the same `simp` works,
which is exactly the trap: the tactic that works in a probe fails in the lane.

★ `rfl` HAS NO SUCH PROBLEM — the kernel computes `List.find?` on the concrete `geDefs` directly.
So the three lookups are pinned here and REWRITTEN into the evaluation below, and the pins double
as drift detectors: if `60_GE2021.prog` re-spells any of these `define`s, this breaks first. -/

/-- the three `define` bodies, named so each structure instance fits on ONE line.
⚠ A multi-line `{ params := …,` / `body := … }` inside a tuple ENDS AT THE LINE BREAK — Lean 4
reads the continuation as a new term and reports `unexpected identifier; expected '}'`. -/
def geRegWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

def gePieceCountBody : SExpr := SExpr.app "ceilDiv" [.var "bits", .var "gSep"]

def geCeilDivBody : SExpr := (((SExpr.var "x").add (.var "y")).sub (.lit 1)).fdiv (.var "y")

theorem ge_regWidth_lookup : geDefs.find? (fun p => p.1 == "regWidth")
    = some ("regWidth", { params := ["bits", "gSep", "pieceLen"], body := geRegWidthBody }) := rfl

theorem ge_pieceCount_lookup : geDefs.find? (fun p => p.1 == "pieceCount")
    = some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }) := rfl

theorem ge_ceilDiv_lookup : geDefs.find? (fun p => p.1 == "ceilDiv")
    = some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }) := rfl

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

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS** — `readout`'s row, RUN, at a point where the block's repaired
`requires` holds and every coordinate is non-degenerate:

  * `numMults = 1`, not `0` — at `0` the base `pBase + (numMults%2)*(wBase−pBase)` collapses to
    `pBase` and the modular half of the expression goes untested.  Here it FIRES: `B = 4 ≠ pBase`.
  * `regWidth = 3`, not `1` — at width `1` a band has one cell and the `zipIdx` walk is trivial.
  * `cb = 8 > B + N = 7` — the record band is separated but ADJACENT, so `hsep` has no slack.
  * `dim = 12 > cb + N = 11`, so the projector is not at the last wire.

★ AND THE CIRCUIT IS SUPPLIED, not assumed: `readout_lower_3` computes it by `rfl`. -/
theorem readout_is_satisfiable :
    ∃ C : BaseCom 12,
      (elabAt geGadgets [] (0 + 2)
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)]
          roLoop).toBaseCom [] 12
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] 0
        = some C
      ∧ specTriple geReadoutReq geDefs 8 roCtx 12 C := by
  obtain ⟨C, hC⟩ := readout_lower_3
  refine ⟨C, hC, readout_correct geDefs 8 roCtx 12 3 4 8 0 _ ?_ ?_ ?_ rfl rfl (fun _ => rfl)
    (by intro k hk; omega) (by intro a b ha hb; omega) C hC⟩
  · intro z
    simp [roCtx, roLO, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toI]
    norm_num
  · intro z
    simp [roCtx, roLO, roNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toI,
          ge_regWidth_lookup, ge_pieceCount_lookup, ge_ceilDiv_lookup,
        geRegWidthBody, gePieceCountBody, geCeilDivBody]
    norm_num
  · intro j
    simp [roCtx, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]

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
