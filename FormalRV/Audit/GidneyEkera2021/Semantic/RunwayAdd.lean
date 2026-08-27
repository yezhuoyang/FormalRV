/-
  FormalRV.Audit.GidneyEkera2021.Semantic.RunwayAdd — `gRunwayAdd`, the piece-parallel adder.

  The whole block, as parsed:

      gadget gRunwayAdd[q: runBase + pieceCount*(2*pieceLen + 1)](bits, gSep, pieceLen, runBase):
        for 0 ≤ p < pieceCount:
          relocAdder(pieceLen, runBase + p*pieceLen,
                     runBase + pieceCount*pieceLen + p*(pieceLen + 1)) @ id()

  ⚠⚠ **THE SPEC QUANTIFIES ONE PIECE AND THE CIRCUIT RUNS ALL OF THEM.**  That is the whole
  difficulty of the row and none of it is here: `Corpus.RunwayAddBasis` carries the layout, the
  cross-piece frame and the fold invariant, because `80_CainXu2026.prog`'s `qclaRunwayAddC` has the
  SAME layout with a different per-piece adder.  This file is the two things that are GE2021's:
  the lowering at `geGadgets`, and the row.

  ★ THE PER-PIECE ADDER IS `relocAdder`, whose body is BYTE-IDENTICAL in the two papers — see
  `Corpus.RelocAdderBasis`.  Nothing about Cain–Xu is imported here, and nothing can be.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings
import FormalRV.QParamSpec.Corpus.RunwayAddBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder
open FormalRV.QParamSpec.CorpusRunwayAdd
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def geRunwayReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gRunwayAdd"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem geRunwayReq_is_a_full_triple :
    (geRunwayReq.assumes.isSome && geRunwayReq.ensures.isSome) = true := rfl

/-! ## §1 THE LOWERING — the `for p` loop, at `geGadgets`

⚠ `elab_forRange` RE-INDEXES from zero, so the trip variable is `0 + s` and the count is
`pieceCount - 0`.  Both are visible in the `rfl` below rather than hidden by a `simp`. -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gRunwayAdd`'s PARSE IS `ascGate (raGt …) P`.**  The `rfl` is the check that
`60_GE2021.prog` really does define this gadget with this body and calls `relocAdder` with these
three arguments; everything after it is `RunwayAddBasis`. -/
theorem gRunwayAdd_lower (dim bits gSep pieceLen runBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F + 11) env
        (Circ.call "gRunwayAdd"
          [GExpr.lit bits, GExpr.lit gSep, GExpr.lit pieceLen, GExpr.lit runBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim
          (ascGate (raGt runBase ((bits + gSep - 1) / gSep) pieceLen)
            ((bits + gSep - 1) / gSep))) := by
  have hcall : elabAt geGadgets [] (F + 11) env
      (Circ.call "gRunwayAdd"
        [GExpr.lit bits, GExpr.lit gSep, GExpr.lit pieceLen, GExpr.lit runBase] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun s => elabAt geGadgets [] (F + 9) (("p", 0 + s) :: env)
          (Circ.call "relocAdder"
            [GExpr.lit pieceLen,
             GExpr.add (GExpr.lit runBase) (GExpr.mul (GExpr.var "p") (GExpr.lit pieceLen)),
             GExpr.add
               (GExpr.add (GExpr.lit runBase)
                 (GExpr.mul
                   (GExpr.div
                     (GExpr.sub (GExpr.add (GExpr.lit bits) (GExpr.lit gSep)) (GExpr.lit 1))
                     (GExpr.lit gSep))
                   (GExpr.lit pieceLen)))
               (GExpr.mul (GExpr.var "p")
                 (GExpr.add (GExpr.lit pieceLen) (GExpr.lit 1)))]
            MapExpr.idM))
        ((bits + gSep - 1) / gSep - 0) := rfl
  rw [hcall, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _
    (raGt runBase ((bits + gSep - 1) / gSep) pieceLen) ?_ _
  intro s
  -- ★ the cell's three ARGUMENT EXPRESSIONS evaluate to the piece bases; `elabAt` literalises
  --   arguments before substituting, so the two calls are the SAME elaboration.
  have hbridge : elabAt geGadgets [] (F + 9) (("p", 0 + s) :: env)
      (Circ.call "relocAdder"
        [GExpr.lit pieceLen,
         GExpr.add (GExpr.lit runBase) (GExpr.mul (GExpr.var "p") (GExpr.lit pieceLen)),
         GExpr.add
           (GExpr.add (GExpr.lit runBase)
             (GExpr.mul
               (GExpr.div (GExpr.sub (GExpr.add (GExpr.lit bits) (GExpr.lit gSep)) (GExpr.lit 1))
                 (GExpr.lit gSep))
               (GExpr.lit pieceLen)))
           (GExpr.mul (GExpr.var "p") (GExpr.add (GExpr.lit pieceLen) (GExpr.lit 1)))]
        MapExpr.idM)
    = elabAt geGadgets [] (F + 9) (("p", 0 + s) :: env)
      (Circ.call "relocAdder"
        [GExpr.lit pieceLen,
         GExpr.lit (raAcc runBase pieceLen (0 + s)),
         GExpr.lit (raAdd runBase ((bits + gSep - 1) / gSep) pieceLen (0 + s))]
        MapExpr.idM) := rfl
  rw [hbridge,
    relocAdder_lower_gen geGadgets dim pieceLen (raAcc runBase pieceLen (0 + s))
      (raAdd runBase ((bits + gSep - 1) / gSep) pieceLen (0 + s)) F
      (("p", 0 + s) :: env) venv rfl
      (relocMajChain_lower_gen geGadgets dim pieceLen _ _ F _ venv rfl rfl (fun _ => rfl))
      (relocUmaChainRev_lower_gen geGadgets dim pieceLen _ _ F _ venv rfl
        (fun _ => rfl) (fun _ => rfl))]
  simp only [Nat.zero_add, raGt]

/-! ## §2 THE BANDS, AS PARSED

★ Named separately so each `rfl` below reads as a check on ONE clause of `60_GE2021.prog` rather
than as one opaque wall of constructors. -/

def graCarryLo : SExpr :=
  .add (.add (.var "runBase")
        (.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "pieceLen")))
    (.var "pieceLen")
def graCarryHi : SExpr :=
  .add (.var "runBase") (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
def graCarrySt : SExpr := .add (.var "pieceLen") (.lit 1)
def graAccLo : SExpr := .add (.var "runBase") (.mul (.var "p") (.var "pieceLen"))
def graAccHi : SExpr :=
  .add (.var "runBase") (.mul (.add (.var "p") (.lit 1)) (.var "pieceLen"))
def graAddLo : SExpr :=
  .add (.add (.var "runBase")
        (.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "pieceLen")))
    (.mul (.var "p") (.add (.var "pieceLen") (.lit 1)))
def graAddHi : SExpr := .add graAddLo (.var "pieceLen")
def graSum : SExpr := .mod (.add (.var "x") (.var "y")) (.pow (.lit 2) (.var "pieceLen"))

def graCarry : Band := .strided .q graCarryLo graCarryHi graCarrySt
def graAcc : Band := .range .q graAccLo graAccHi
def graAdd : Band := .range .q graAddLo graAddHi

theorem gra_binders : geRunwayReq.binders
    = [("p", some (SExpr.app "pieceCount" [.var "bits", .var "gSep"])),
       ("x", some ((SExpr.lit 2).pow (.var "pieceLen"))),
       ("y", some ((SExpr.lit 2).pow (.var "pieceLen")))] := rfl

theorem gra_assumes : geRunwayReq.assumes
    = some { ket := .w (.tensor (.tensor (.ketConst false graCarry) (.ketE (.var "x") graAcc))
        (.ketE (.var "y") graAdd)) } := rfl

theorem gra_ensures : geRunwayReq.ensures
    = some { ket := .w (.tensor (.ketE graSum graAcc) (.ketConst false graCarry)) } := rfl

/-! ## §3 THE ROW

★ Everything is quoted.  The circuit comes from §1, the layout and the fold from
`Corpus.RunwayAddBasis`, and the per-piece arithmetic from `RelocatedTransport` — this file proves
no arithmetic of its own, which is the point. -/

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`60_GE2021`'s `gRunwayAdd` MEETS ITS SPEC** — at EVERY piece `p`, that piece's
accumulator ends holding `(x + y) % 2^pieceLen` and EVERY piece's carry ancilla is returned clean,
even though the circuit runs all `P` adders and the spec names only one of them.

⚠ THE `requires` IS LOAD-BEARING TWICE: `0 < pieceCount` is what makes the carry band have `P`
cells (at `P = 0` the `Nat` subtraction in `Band.wires` collapses), and
`runBase + regWidth ≤ dim` is what bounds every wire of every piece. -/
theorem gRunwayAdd_correct (F : Nat) (c : Ctx) (dim runBase P pieceLen : Nat)
    -- the carry band's three ENDPOINTS, pinned
    (hCLo : ∀ u v w : ℂ, SExpr.evalF geDefs F (((c.withVar "p" u).withVar "x" v).withVar "y" w)
        graCarryLo = ((runBase + P * pieceLen + pieceLen : Nat) : ℂ))
    (hCHi : ∀ u v w : ℂ, SExpr.evalF geDefs F (((c.withVar "p" u).withVar "x" v).withVar "y" w)
        graCarryHi = ((runBase + P * (2 * pieceLen + 1) : Nat) : ℂ))
    (hCSt : ∀ u v w : ℂ, SExpr.evalF geDefs F (((c.withVar "p" u).withVar "x" v).withVar "y" w)
        graCarrySt = ((pieceLen + 1 : Nat) : ℂ))
    -- piece `p`'s two bands, pinned AT THE BINDER VALUE
    (hALo : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAccLo
          = ((raAcc runBase pieceLen a : Nat) : ℂ))
    (hAHi : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAccHi
          = ((raAcc runBase pieceLen a + pieceLen : Nat) : ℂ))
    (hDLo : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAddLo
          = ((raAdd runBase P pieceLen a : Nat) : ℂ))
    (hDHi : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAddHi
          = ((raAdd runBase P pieceLen a + pieceLen : Nat) : ℂ))
    -- the three BINDER bounds, and the three binder values read back
    (hPB : toN (SExpr.evalF geDefs F c (SExpr.app "pieceCount" [.var "bits", .var "gSep"])) = P)
    (hXB : ∀ a : Nat, toN (SExpr.evalF geDefs F (c.withVar "p" ((a : Nat) : ℂ))
        ((SExpr.lit 2).pow (.var "pieceLen"))) = 2 ^ pieceLen)
    (hYB : ∀ a b : Nat, toN (SExpr.evalF geDefs F
        ((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ))
        ((SExpr.lit 2).pow (.var "pieceLen"))) = 2 ^ pieceLen)
    (hxN : ∀ a b d : Nat, toN (SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ)).withVar "y"
          ((d : Nat) : ℂ)) (SExpr.var "x")) = b)
    (hyN : ∀ a b d : Nat, toN (SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ)).withVar "y"
          ((d : Nat) : ℂ)) (SExpr.var "y")) = d)
    (hSum : ∀ a b d : Nat, toN (SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ)).withVar "y"
          ((d : Nat) : ℂ)) graSum) = (b + d) % 2 ^ pieceLen)
    -- the `requires`, VERBATIM
    (hP : 0 < P) (hdim : runBase + P * (2 * pieceLen + 1) ≤ dim) (h0 : 0 < dim) :
    specTriple geRunwayReq geDefs F c dim
      (gateCom dim (ascGate (raGt runBase P pieceLen) P)) := by
  refine specTriple_of_gate_transplant geRunwayReq geDefs F c dim _ _ _
    (fun c' => raEnc runBase P pieceLen
        (toN (SExpr.evalF geDefs F c' (.var "p")))
        (toN (SExpr.evalF geDefs F c' (.var "x")))
        (toN (SExpr.evalF geDefs F c' (.var "y"))))
    gra_assumes gra_ensures rfl rfl (raWellTyped dim runBase P pieceLen h0 hdim) ?_
  rw [gra_binders]
  intro i hi j hj k hk
  rw [hPB] at hi
  rw [hXB i] at hj
  rw [hYB i j] at hk
  set cx : Ctx := ((c.withVar "p" ((i : Nat) : ℂ)).withVar "x" ((j : Nat) : ℂ)).withVar "y"
    ((k : Nat) : ℂ) with hcx
  -- ★ the three bands' WIRE LISTS, each through `Rail` §11's reader
  have hCw : Band.wires geDefs F cx graCarry
      = strideWires (runBase + P * pieceLen + pieceLen) (pieceLen + 1) P := by
    rw [graCarry, wires_strided_q geDefs F cx _ _ _ _ _ (pieceLen + 1)
      (hCLo _ _ _) (hCHi _ _ _) (hCSt _ _ _) (by omega)]
    rw [raCarryCount runBase P pieceLen hP]
  have hAw : Band.wires geDefs F cx graAcc
      = strideWires (raAcc runBase pieceLen i) 1 pieceLen := by
    rw [graAcc, wires_range_q geDefs F cx _ _ _ _ (hALo i _ _) (hAHi i _ _)]
    congr 1; omega
  have hDw : Band.wires geDefs F cx graAdd
      = strideWires (raAdd runBase P pieceLen i) 1 pieceLen := by
    rw [graAdd, wires_range_q geDefs F cx _ _ _ _ (hDLo i _ _) (hDHi i _ _)]
    congr 1; omega
  have hpN : toN (SExpr.evalF geDefs F cx (SExpr.var "p")) = i := by
    rw [hcx]
    exact valN_toN (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
  have hxi : toN (SExpr.evalF geDefs F cx (SExpr.var "x")) = j := by rw [hcx]; exact hxN i j k
  have hyi : toN (SExpr.evalF geDefs F cx (SExpr.var "y")) = k := by rw [hcx]; exact hyN i j k
  obtain ⟨hRacc, hRcar⟩ := raRun runBase P pieceLen i j k hi hj hk
  -- ★ the driver's `enc` is a FUNCTION OF THE CONTEXT; normalise it once, before `cx` is unfolded.
  have henc : raEnc runBase P pieceLen
      (toN (SExpr.evalF geDefs F cx (SExpr.var "p")))
      (toN (SExpr.evalF geDefs F cx (SExpr.var "x")))
      (toN (SExpr.evalF geDefs F cx (SExpr.var "y")))
      = raEnc runBase P pieceLen i j k := by rw [hpN, hxi, hyi]
  refine ⟨?_, ?_⟩
  · -- (A) THE ENCODING BRIDGE — `basisOf` on the parsed tensor, left to right
    simp only [basisOf, hCw, hAw, hDw, hpN, hxi, hyi, raEnc]
  · -- (B) THE TWO `ensures` BANDS
    intro q hq
    simp only [writerCells, hCw, hAw, List.mem_append] at hq
    rcases hq with hq | hq
    · -- the SUM band
      simp only [List.mem_map] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      obtain ⟨hlt, hwe⟩ := stride_zipIdx_mem (raAcc runBase pieceLen i) 1 pieceLen w hw
      refine ⟨by rw [hwe]; have := raAcc_lt_top runBase P pieceLen i (1 * w.2)
                  hi (by omega); omega, ?_⟩
      dsimp only
      rw [henc]
      simp only [hwe, hcx, hSum i j k]
      rw [show raAcc runBase pieceLen i + 1 * w.2 = raAcc runBase pieceLen i + w.2 from by omega]
      exact hRacc w.2 hlt
    · -- the CARRY band, every piece
      simp only [List.mem_map] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      obtain ⟨hlt, hwe⟩ := stride_zipIdx_mem (runBase + P * pieceLen + pieceLen) (pieceLen + 1) P
        w hw
      have hwc : w.1 = raAdd runBase P pieceLen w.2 + pieceLen := by
        rw [hwe]; simp only [raAdd]; ring
      refine ⟨by rw [hwc]; have := raCar_lt_top runBase P pieceLen w.2 hlt; omega, ?_⟩
      dsimp only
      rw [hwc, henc]
      exact hRcar w.2 hlt


/-! ## §4 THE TWO HALVES MEET, AND THE WITNESS -/

/-- ★★★★★★ **THE `Gate` IS THE PARSE.**  §1 lowers the call; §3 is about that same `Gate` — so the
row is a statement about `60_GE2021.prog`, not about a hand-built circuit. -/
theorem gRunwayAdd_spec_is_about_the_parsed_call
    (F : Nat) (c : Ctx) (dim bits gSep pieceLen runBase P : Nat)
    (hPdef : (bits + gSep - 1) / gSep = P)
    (hCLo : ∀ u v w : ℂ, SExpr.evalF geDefs F (((c.withVar "p" u).withVar "x" v).withVar "y" w)
        graCarryLo = ((runBase + P * pieceLen + pieceLen : Nat) : ℂ))
    (hCHi : ∀ u v w : ℂ, SExpr.evalF geDefs F (((c.withVar "p" u).withVar "x" v).withVar "y" w)
        graCarryHi = ((runBase + P * (2 * pieceLen + 1) : Nat) : ℂ))
    (hCSt : ∀ u v w : ℂ, SExpr.evalF geDefs F (((c.withVar "p" u).withVar "x" v).withVar "y" w)
        graCarrySt = ((pieceLen + 1 : Nat) : ℂ))
    (hALo : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAccLo
          = ((raAcc runBase pieceLen a : Nat) : ℂ))
    (hAHi : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAccHi
          = ((raAcc runBase pieceLen a + pieceLen : Nat) : ℂ))
    (hDLo : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAddLo
          = ((raAdd runBase P pieceLen a : Nat) : ℂ))
    (hDHi : ∀ (a : Nat) (v w : ℂ), SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" v).withVar "y" w) graAddHi
          = ((raAdd runBase P pieceLen a + pieceLen : Nat) : ℂ))
    (hPB : toN (SExpr.evalF geDefs F c (SExpr.app "pieceCount" [.var "bits", .var "gSep"])) = P)
    (hXB : ∀ a : Nat, toN (SExpr.evalF geDefs F (c.withVar "p" ((a : Nat) : ℂ))
        ((SExpr.lit 2).pow (.var "pieceLen"))) = 2 ^ pieceLen)
    (hYB : ∀ a b : Nat, toN (SExpr.evalF geDefs F
        ((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ))
        ((SExpr.lit 2).pow (.var "pieceLen"))) = 2 ^ pieceLen)
    (hxN : ∀ a b d : Nat, toN (SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ)).withVar "y"
          ((d : Nat) : ℂ)) (SExpr.var "x")) = b)
    (hyN : ∀ a b d : Nat, toN (SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ)).withVar "y"
          ((d : Nat) : ℂ)) (SExpr.var "y")) = d)
    (hSum : ∀ a b d : Nat, toN (SExpr.evalF geDefs F
        (((c.withVar "p" ((a : Nat) : ℂ)).withVar "x" ((b : Nat) : ℂ)).withVar "y"
          ((d : Nat) : ℂ)) graSum) = (b + d) % 2 ^ pieceLen)
    (hP : 0 < P) (hdim : runBase + P * (2 * pieceLen + 1) ≤ dim) (h0 : 0 < dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets [] (G + 11) env
          (Circ.call "gRunwayAdd"
            [GExpr.lit bits, GExpr.lit gSep, GExpr.lit pieceLen, GExpr.lit runBase]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple geRunwayReq geDefs F c dim C := by
  subst hPdef
  exact ⟨_, gRunwayAdd_lower dim bits gSep pieceLen runBase G env venv,
    gRunwayAdd_correct F c dim runBase _ pieceLen hCLo hCHi hCSt hALo hAHi hDLo hDHi
      hPB hXB hYB hxN hyN hSum hP hdim h0⟩


/-! ## §5 THE ANTI-VACUITY POINT

★ The three `define` pins this witness rewrites with (`regWidth`, `pieceCount`, `ceilDiv`) live in
`Semantic.Bindings`; `readout` reads the same three. -/

/-- the anti-vacuity point: `bits = 3, gSep = 2` (so `pieceCount = 2` — TWO pieces, the smallest
count at which the cross-piece frame does any work), `pieceLen = 2`, `runBase = 0`,
`dim = 10 = regWidth`. -/
noncomputable def graCtx : Ctx :=
  ctxOf geRunwayReq 10 [("bits", 3), ("gSep", 2), ("pieceLen", 2), ("runBase", 0)]

set_option maxHeartbeats 4000000 in
/-- ⚠⚠ **ANTI-VACUITY.**  Every hypothesis of the row above is discharged at ONE concrete point the
block itself admits, so none of them can be secretly unsatisfiable.  Two pieces of width two: acc
bands `[0,2)` and `[2,4)`, add bands `[4,6)` and `[7,9)`, carries at `6` and `9`.

⚠ THE SPEC FUEL IS A NUMERAL (`8`) AND MUST BE.  `SExpr.evalF`'s `.app` arm consumes fuel, so at a
symbolic `F` the three `define`s above never resolve and every pin is unprovable — the same trap
`under-fuelled-elabat-prices-a-plausible-wrong-number` records on the circuit side.  `regWidth →
pieceCount → ceilDiv` is three levels deep, so `8` is comfortable rather than tight. -/
theorem gRunwayAdd_is_satisfiable :
    ∃ C : BaseCom 10,
      (elabAt geGadgets [] (0 + 11) []
          (Circ.call "gRunwayAdd" [GExpr.lit 3, GExpr.lit 2, GExpr.lit 2, GExpr.lit 0]
            MapExpr.idM)).toBaseCom [] 10 [] 0 = some C
      ∧ specTriple geRunwayReq geDefs 8 graCtx 10 C := by
  refine gRunwayAdd_spec_is_about_the_parsed_call 8 graCtx 10 3 2 2 0 2 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) 0 [] [] <;>
  intros <;>
  simp [graCtx, ctxOf, natEnv, Ctx.withVar, Ctx.lookupVar, graCarryLo, graCarryHi, graCarrySt,
    graAccLo, graAccHi, graAddLo, graAddHi, graSum, raAcc, raAdd,
    ge_ceilDiv_lookup, ge_pieceCount_lookup, ge_regWidth_lookup,
    geCeilDivBody, gePieceCountBody, geRegWidthBody,
    SExpr.evalF, toN, toI] <;>
  (try norm_num) <;>
  first
    | rfl
    | omega
    | ring

end FormalRV.Audit.GidneyEkera2021.SemanticProof
