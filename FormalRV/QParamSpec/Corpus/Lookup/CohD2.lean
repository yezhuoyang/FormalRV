/-
  FormalRV.QParamSpec.Corpus.Lookup.CohD2 — ★★★★★★ **THE `unaryQROMCoh` ROW OF `40_Lookup.prog`,
  AT `d = 2`, AGAINST THE REAL LOWERING.**

  ⚠⚠ NOTHING HERE IS NAMED `*_correct`: `scripts/survey_basis_rows.py` keys a row on that stem and
  never inspects hypotheses.  Every theorem below that concludes `specTriple lkCohReq …` carries an
  explicit hypothesis and says so in its name (`_of_lkSeg_row`, `_of_run_bounded`, `_of_residual`).

  ★★★★★★ **THE FINDING.**  `unaryQROMCoh`'s body is ONE call to `unaryQROMSegCoh`, and at the
  `d = 2` separated point the two ELABORATE TO THE SAME TERM — `lkCoh_elab_is_lkSeg_elab`, by `rfl`.
  So the `unaryQROMCoh` row is not a second circuit obligation: it is the `u = 1` slice of the
  sibling row, and §4 proves that as an implication valid for EVERY channel `C`
  (`lkCoh_row_at_d2_of_lkSeg_row`).  Whatever closes `unaryQROMSegCoh` at `d = 2` closes this row
  with no new circuit content.

  ★ **MEASURED, NOT ARGUED** (this session, against the lowering dumped from Lean — the op list of
  `elabAt lkGadgets aenvT 20 env2 lkCohBody`, `dim = 10`, `c_eval` per `Core/DensitySem.lean:46`,
  `.measure q c ↦ Com.meas q (X c) cskip` and `.cif c b ↦ Com.meas c b' cskip` per
  `GateLangLower.lean:108/112`):

    exact branch-sum residual  (the §5 `lkCohResidual`)   1.804e-16   over y<4 × 5 α
                                                          2.443e-15   over y<4 × 60 random complex α
    marginal (`satisfiesKetStab`, the arm actually owed)   8.882e-16 / 1.243e-14
    record-band diagonal of the run                       [0.125]×8   — MAXIMALLY MIXED
    OLD full-`dim` density equality (the arm before the fix)          8.750e-01   ⇒ FALSE

  ⇒ **THIS ROW IS TRUE, AND IT IS TRUE ONLY BECAUSE THE `| none =>` ARM WAS CORRECTED.**  The
  8.75e-01 gap is exactly the record band the corrected arm forgets.

  ★ CONTROLS (each must BREAK the marginal, and each does):
    drop the whole `when` block            7.500e-01
    drop only its CZ (`H;CX;H`)            6.896e-01
    drop only its `X(ancBase+(d-1))`       7.500e-01
    drop the `CCX`                         6.896e-01
    swap the table (target at `T ≡ 2`)     1.000e+00
    `assumes` at `|0⟩_q[ctlW]` not `|1⟩`   1.000e+00
    drop ONE table `CX`                    1.000e+00
    top record slot 9 → data wire 0        1.000e+00
    ── and the one that must NOT break ──
    relabel record slots 7 ↔ 9             8.882e-16   (the band is forgotten, so a permutation of
                                                        it is invisible — the driver is not blind
                                                        to everything, see the eight lines above)

  ⚠⚠ **WHAT IS *NOT* PROVED, STATED PLAINLY.**  Every theorem concluding `specTriple lkCohReq …`
  below is CONDITIONAL, and the residual is a statement about the CONCRETE channel `lkSegC`, never
  `∀ C`.  So it cannot be vacuous — it is true or it is false — but the evidence that it is true is
  NUMERICAL (the table above), not a proof.  The one hypothesis of `lkCoh_row_at_d2_of_lkSeg_row`
  is the sibling row itself, and that is satisfiable at the real channel: sweeping
  `elabAt lkGadgets aenvT 19 env2 lkSegBody` (which §1 proves is THE SAME TERM) over BOTH values of
  the sibling's `u` binder gives `exact branchSum = 1.804e-16, marginal = 8.882e-16` at `u = 0` and
  at `u = 1` alike.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohD2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.CohD2

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohD2
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §1 THE BODY, THE FUEL, AND THE CHANNEL — pinned without a `.getD` default -/

/-- the body of `unaryQROMCoh`, as the file parses it: ONE `call`. -/
def lkCohBody : Circ :=
  ((lkGadgets.find? (fun g => g.name == "unaryQROMCoh")).map (·.body)).getD Circ.skip

/-- ★ the body really is a single call, and its `segLen`/`segStride` arguments are `W` and `0` —
    which is why `env2` (`segLen = 2 = W`, `segStride = 0`) is the RIGHT circuit environment. -/
theorem lkCohBody_is_one_call :
    lkCohBody =
      Circ.call "unaryQROMSegCoh"
        [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
         .var "W", .lit 0, .var "ctlW", .var "base", .var "tOff", .var "cb"]
        (MapExpr.gen (.var "#i")) := rfl

/-- ✅ **THE GROUND FUEL, PINNED BOTH WAYS.**  One more than the callee's (`lkSeg_ground_fuel`:
    18/19), because the outer `call` costs one level. -/
theorem lkCoh_ground_fuel :
    isGround (elabAt lkGadgets aenvT 19 env2 lkCohBody) = false
      ∧ isGround (elabAt lkGadgets aenvT 20 env2 lkCohBody) = true := ⟨rfl, rfl⟩

/-- ★★★★★★★ **THE ELABORATED TERMS ARE THE SAME TERM.**  `unaryQROMCoh` supplies
    `segLen := W`, `segStride := 0` and passes `ctlW`, `base`, `tOff`, `cb` straight through, so at
    `env2` its elaborate is the callee's elaborate ON THE NOSE — not "equivalent", EQUAL.
    ⚠ This is what makes the whole row a corollary rather than a second proof. -/
theorem lkCoh_elab_is_lkSeg_elab :
    elabAt lkGadgets aenvT 20 env2 lkCohBody = elabAt lkGadgets aenvT 19 env2 lkSegBody := rfl

/-- **THE LOWERING IS TOTAL AT THE GROUND FUEL.**  Stated as `isSome`, so no `.getD Com.cskip` can
    turn a refusal into a true theorem about the identity. -/
theorem lkCoh_lowering_is_total :
    ((elabAt lkGadgets aenvT 20 env2 lkCohBody).toBaseCom aenvT 10 env2 0).isSome = true := rfl

/-- ★★★★★★ **THE CHANNEL — AND IT IS THE SIBLING'S CHANNEL, `lkSegC`.**
    ⚠ THIS IS THE SHARED PIN.  `lookup` calls `unaryQROMCoh` at `cb = ctlW + 1` (`lkProgC_pin`),
    which at this layout is `6 + 1 = 7` — i.e. `env2` — so the `lookup` row may cite `lkSegC` as the
    channel of its callee without elaborating anything of its own. -/
theorem lkCohC_is_lkSegC :
    (elabAt lkGadgets aenvT 20 env2 lkCohBody).toBaseCom aenvT 10 env2 0 = some lkSegC := by
  rw [lkCoh_elab_is_lkSeg_elab]; exact lkSegC_is_the_lowering

/-- ★ …and the CIRCUIT's record band is the three wires `[7,8,9]`, written and read.
    ⚠ At the GROUND fuel 20, not at 19 (`comReady`'s window — `lkSeg_comReady_is_not_ground`). -/
theorem lkCoh_recLits_at_d2 : recLits (elabAt lkGadgets aenvT 20 env2 lkCohBody) = [7, 8, 9] := by
  decide

theorem lkCoh_cifLits_at_d2 : cifLits (elabAt lkGadgets aenvT 20 env2 lkCohBody) = [7, 8, 9] := by
  decide

/-! ## §2 THE TWO ASSERTIONS, OFF THE PARSE

⚠ `unaryQROMCoh`'s kets are NOT `lkSegKet` at `u = 1` syntactically: the `ctlW` wire is a
`Writer.ketConst true` (a CONSTANT), and the `ensures` reads `T[tOff+base+k]` with no `u *` factor.
§4 proves they DENOTE the same states; here they are pinned to the file. -/

noncomputable def lkCohKet : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k"))
      (Ket.w
        (Writer.tensor
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (.var "k")
                (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
              (Writer.ketE
                (SExpr.app "xorLow"
                  [.var "W", .var "y",
                   SExpr.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "k"))])
                (Band.strided .q (.var "posBase")
                  (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                  (.var "posStride"))))
            (Writer.ketConst false
              (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
          (Writer.ketConst true (Band.one .q (.var "ctlW"))))))

theorem lkCohKet_is_the_parse : lkCohReq.ensures = some { ket := lkCohKet } := rfl

noncomputable def lkCohPreKet : Ket :=
  Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
    (Ket.smul (SExpr.amp "α" (.var "k"))
      (Ket.w
        (Writer.tensor
          (Writer.tensor
            (Writer.tensor
              (Writer.ketE (.var "k")
                (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
              (Writer.ketE (.var "y")
                (Band.strided .q (.var "posBase")
                  (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                  (.var "posStride"))))
            (Writer.ketConst false
              (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
          (Writer.ketConst true (Band.one .q (.var "ctlW"))))))

theorem lkCohPreKet_is_the_parse : lkCohReq.assumes = some { ket := lkCohPreKet } := rfl

/-- the context `underBinders` hands the body — `∀ y < 2^W . ∀α .`, in that order.
    ⚠ TWO binders, not three: `unaryQROMCoh` has no `u`. -/
noncomputable def cohCtxAt (jy : Nat) (g : ℕ → ℂ) : Ctx :=
  { (ctx2.withVar "y" ((jy : Nat) : ℂ)) with
      amps := ("α", g) :: (ctx2.withVar "y" ((jy : Nat) : ℂ)).amps }

noncomputable def cohInVec (jy : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ :=
  Ket.toVec lkDefs 64 (cohCtxAt jy g) 10 lkCohPreKet

noncomputable def cohOutVec (jy : Nat) (g : ℕ → ℂ) : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ :=
  Ket.toVec lkDefs 64 (cohCtxAt jy g) 10 lkCohKet

/-! ## §3 THE BAND, FROM BOTH SIDES, AT THE SAME POINT

★ §1 computed the record slots the ELABORATED CIRCUIT writes (`[7,8,9]`); here is the set of wires
the `ensures` does NOT name, and it is the same list. -/

/-- ⚠ `Ket.wires` reads the BANDS, and no band of this block mentions `y` or `α` — so the named set
    is the same at every point of the `∀` prefix, which is what lets ONE `rs` serve the whole row. -/
theorem lkCoh_wires_at_d2 (jy : Nat) (g : ℕ → ℂ) :
    Ket.wires lkDefs 64 (cohCtxAt jy g) lkCohKet
      = [0,1,4,5,2,3,6, 0,1,4,5,2,3,6, 0,1,4,5,2,3,6, 0,1,4,5,2,3,6] := by
  simp [lkCohKet, cohCtxAt, ctx2, Ctx.withVar, Ket.wires, Writer.wires, Band.wires, SExpr.evalF,
    Ctx.lookupVar, toN, toI]
  norm_num
  decide

theorem lkCoh_restWires_at_d2 (jy : Nat) (g : ℕ → ℂ) :
    restWires 10 (Ket.wires lkDefs 64 (cohCtxAt jy g) lkCohKet) = [7, 8, 9] := by
  rw [lkCoh_wires_at_d2]; decide

/-- ★ the SPEC-side band of the two rows coincides, wire for wire. -/
theorem lkCoh_wires_eq_lkSeg_wires (jy : Nat) (g : ℕ → ℂ) :
    Ket.wires lkDefs 64 (cohCtxAt jy g) lkCohKet
      = Ket.wires lkDefs 64 (ctxAt jy 1 g) lkSegKet := by
  rw [lkCoh_wires_at_d2, lkSeg_wires_at_d2]

/-! ## §4 ★★★★★★ THE TWO ASSERTIONS DENOTE THE SIBLING'S, AT `u = 1`

`Writer.ketConst true` on the ONE-wire band `q[ctlW]` and `Writer.ketE (.var "u")` at `u = 1` write
the same bit (`writeBits [6] 1 = setAt · 6 (Nat.testBit 1 0)`); and `xorLow(W, y, u * T[…])` at
`u = 1` is `xorLow(W, y, T[…])` by `one_mul` inside `SExpr.evalF`. -/

theorem cohInVec_eq (jy : Nat) (g : ℕ → ℂ) : cohInVec jy g = inVec jy 1 g := by
  rw [inVec_eq, cohInVec]
  unfold Ket.toVec
  simp [lkCohPreKet, lkSegPreKet, cohCtxAt, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote,
    Band.wires, SExpr.evalF, Ctx.lookupVar, Ctx.lookupAmp, toN, toI, writeBits, setAt]

theorem cohOutVec_eq (jy : Nat) (g : ℕ → ℂ) : cohOutVec jy g = outVec jy 1 g := by
  rw [outVec, cohOutVec]
  unfold Ket.toVec
  simp [lkCohKet, lkSegKet, cohCtxAt, ctxAt, ctx2, Ctx.withVar, Ket.denote, Writer.denote,
    Band.wires, SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr, Ctx.lookupAmp, toN, toI, writeBits,
    setAt, find_bit, find_xorLow, cmpHolds]

/-! ## §5 ★★★★★★★ THE ROW, THREE WAYS — and none of them hides an unbounded binder

⚠⚠ **THE BOUND IS PART OF THE CLAIM.**  `specTriple`'s prefix here is `∀ y < 2^W . ∀α`; the sibling
lane shipped, and then deleted, a reduction whose proof opened that prefix with `intro jy _ …` and
THREW THE BOUND AWAY — at which point no channel satisfied the hypothesis
(`SegCohD2.lkSeg_run_hypothesis_is_unsatisfiable`).  Every `intro` below keeps its bound. -/

/-- ★★★★★★★ **THE ROW IS A COROLLARY OF THE SIBLING ROW — FOR EVERY CHANNEL.**
    No circuit fact, no numerics, no extra hypothesis: `unaryQROMCoh` at `d = 2` is exactly the
    `u = 1` slice of `unaryQROMSegCoh` at `d = 2`. -/
theorem lkCoh_row_at_d2_of_lkSeg_row (C : BaseCom 10)
    (h : specTriple lkSegReq lkDefs 64 ctx2 10 C) :
    specTriple lkCohReq lkDefs 64 ctx2 10 C := by
  intro jy hjy g
  rw [lkSeg_ybound] at hjy
  have hs := h jy (by rw [lkSeg_ybound]; exact hjy) 1 (by rw [lkSeg_ubound jy]; omega) g
  have hs' : forgetRest 10 (restWires 10 (Ket.wires lkDefs 64 (ctxAt jy 1 g) lkSegKet))
                 (c_eval C (inVec jy 1 g * (inVec jy 1 g)ᴴ))
             = forgetRest 10 (restWires 10 (Ket.wires lkDefs 64 (ctxAt jy 1 g) lkSegKet))
                 (outVec jy 1 g * (outVec jy 1 g)ᴴ) := hs
  rw [lkSeg_restWires_at_d2 jy 1 g] at hs'
  show forgetRest 10 (restWires 10 (Ket.wires lkDefs 64 (cohCtxAt jy g) lkCohKet))
        (c_eval C (cohInVec jy g * (cohInVec jy g)ᴴ))
      = forgetRest 10 (restWires 10 (Ket.wires lkDefs 64 (cohCtxAt jy g) lkCohKet))
        (cohOutVec jy g * (cohOutVec jy g)ᴴ)
  rw [lkCoh_restWires_at_d2 jy g, cohInVec_eq, cohOutVec_eq]
  exact hs'

/-- ★★★★★★ **THE DIRECT REDUCTION**, for a lane that would rather discharge the circuit fact than
    the sibling row.  Identical to `SegCohD2.lkSeg_row_at_d2_of_run_bounded` with the `u` binder
    dropped.  ⚠ `h`'s `jy` is BOUNDED. -/
theorem lkCoh_row_at_d2_of_run_bounded (C : BaseCom 10)
    (h : ∀ jy < 4, ∀ g : ℕ → ℂ,
      c_eval C (cohInVec jy g * (cohInVec jy g)ᴴ)
        = branchSum 10 (allMasks [7, 8, 9])
            ((8 : ℂ)⁻¹ • (cohOutVec jy g * (cohOutVec jy g)ᴴ))) :
    specTriple lkCohReq lkDefs 64 ctx2 10 C := by
  intro jy hjy g
  rw [lkSeg_ybound] at hjy
  refine satisfiesKetStab_of_branches lkDefs 64 (cohCtxAt jy g) 10 lkCohKet
    (allMasks [7, 8, 9]) ((8 : ℂ)⁻¹ • (cohOutVec jy g * (cohOutVec jy g)ᴴ)) _ ?_
    (h jy hjy g) ?_
  · rw [lkCoh_restWires_at_d2 jy g]; exact allMasks_sub [7, 8, 9]
  · rw [allMasks_length]
    show (2 ^ 3 : Nat) • _ = _
    rw [show (2 ^ 3 : Nat) = 8 from rfl]
    exact lkSeg_branch_core_always_exists _

/-- ★★★★★★★ **THE EXACT REMAINING OBLIGATION for `unaryQROMCoh` at `d = 2`**, against the block's
    OWN channel `lkSegC` (`lkCohC_is_lkSegC`) — not `∀ C`.
    Numerically true: worst residual `1.804e-16` over `jy < 4` and five `α`, `2.443e-15` over 60
    random complex `α`. -/
noncomputable def lkCohResidual : Prop :=
  ∀ jy < 4, ∀ g : ℕ → ℂ,
    c_eval lkSegC (cohInVec jy g * (cohInVec jy g)ᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • (cohOutVec jy g * (cohOutVec jy g)ᴴ))

theorem lkCoh_row_at_d2_of_residual (h : lkCohResidual) :
    specTriple lkCohReq lkDefs 64 ctx2 10 lkSegC :=
  lkCoh_row_at_d2_of_run_bounded lkSegC h

/-- ★★★★★ **AND IT IS THE `ju = 1` SLICE OF THE SIBLING'S RESIDUAL** — literally, by the two
    denotation bridges.  So `SegCohD2.lkSegResidual` discharges BOTH rows. -/
theorem lkCohResidual_of_lkSegResidual (h : lkSegResidual) : lkCohResidual := by
  intro jy hjy g
  rw [cohInVec_eq, cohOutVec_eq]
  exact h jy hjy 1 (by omega) g

theorem lkCoh_row_at_d2_of_lkSeg_residual (h : lkSegResidual) :
    specTriple lkCohReq lkDefs 64 ctx2 10 lkSegC :=
  lkCoh_row_at_d2_of_residual (lkCohResidual_of_lkSegResidual h)

/-- ★★★★★★ **THE SAME RESIDUAL IN THE SIBLING LANE'S OWN VOCABULARY** — not one name from §2
    occurs, so this is the form the `unaryQROMSegCoh` lane (and, through `lkProgC_pin`'s
    `cb = ctlW + 1`, the `lookup` lane) can paste without importing this file's definitions. -/
noncomputable def lkCohResidualShared : Prop :=
  ∀ jy < 4, ∀ g : ℕ → ℂ,
    c_eval lkSegC (inVec jy 1 g * (inVec jy 1 g)ᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • (outVec jy 1 g * (outVec jy 1 g)ᴴ))

theorem lkCohResidual_iff_shared : lkCohResidual ↔ lkCohResidualShared := by
  constructor
  · intro h jy hjy g
    rw [← cohInVec_eq, ← cohOutVec_eq]
    exact h jy hjy g
  · intro h jy hjy g
    rw [cohInVec_eq, cohOutVec_eq]
    exact h jy hjy g

theorem lkCoh_row_at_d2_of_shared_residual (h : lkCohResidualShared) :
    specTriple lkCohReq lkDefs 64 ctx2 10 lkSegC :=
  lkCoh_row_at_d2_of_residual (lkCohResidual_iff_shared.mpr h)

/-! ## §6 ★★★★★★ THE POINT IS ADMITTED, AND THE BINDER CANNOT OVERFLOW ITS BAND

⚠⚠ **THE FIRST HALF IS THE ANTI-VACUITY CHECK THE SIBLING LANE LEARNED THE HARD WAY.**  A reduction
stated at a parameter point the block's own `requires` REFUSES is worth nothing; `lkCollideCtx` and
`lkOverflowCtx` (`Proof.lean` §4) are two such points on this very file.  `ctx2` is not one. -/

/-- ★★★★★★ **EVERY CONJUNCT OF `unaryQROMCoh`'s `requires` HOLDS AT `ctx2`.**
    `d=2, W=2, addr [0,1], anc [2,3], pos [4,5], ctl 6, cb 7, records [7,8,9], dim 10`. -/
theorem lkCoh_requires_holds_at_d2 : SProp'.holds lkDefs 64 ctx2 lkCohReq.requires := by
  have hd : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "d") = ((2:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hW : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "W") = ((2:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hab : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "addrBase") = ((0:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hanc : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "ancBase") = ((2:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hpb : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "posBase") = ((4:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hps : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "posStride") = ((1:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hcw : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "ctlW") = ((6:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hcb : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "cb") = ((7:Nat):ℂ) := valN_var _ _ _ _ _ rfl
  have hdim : SExpr.evalF lkDefs 64 ctx2 (SExpr.var "dim") = ((10:Nat):ℂ) :=
    valN_var _ _ _ _ _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holds_le _ _ _ _ _ 1 2 (valN_lit _ _ _ _) hd (by omega)
  · exact holds_le _ _ _ _ _ 1 2 (valN_lit _ _ _ _) hW (by omega)
  · exact holds_le _ _ _ _ _ 1 1 (valN_lit _ _ _ _) hps (by omega)
  · intro k _
    refine holds_lt _ _ _ _ _ 1 4 ?_ ?_ (by omega)
    · refine valN_idx _ _ _ _ _ (0 + 0 + k) ?_
      refine valN_add _ _ _ _ _ (0 + 0) k ?_ (valN_var _ _ _ _ _ rfl)
      exact valN_add _ _ _ _ _ 0 0 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
    · exact valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)
  · exact holds_le _ _ _ _ _ 2 2 (valN_add _ _ _ _ _ 0 2 hab hd) hanc (by omega)
  · exact holds_le _ _ _ _ _ 4 4 (valN_add _ _ _ _ _ 2 2 hanc hd) hpb (by omega)
  · exact holds_le _ _ _ _ _ 6 6
      (valN_add _ _ _ _ _ 4 2 hpb (valN_mul _ _ _ _ _ 1 2 hps hW)) hcw (by omega)
  · exact holds_lt _ _ _ _ _ 6 10 hcw hdim (by omega)
  -- ✅ the `ctlW < cb` repair: `6 < 7`, i.e. `cb = ctlW + 1`, which is what `lkProgC_pin` shows
  --    the reader injects.  Before the repair this clause was absent and `cb = 0` was admissible.
  · exact holds_lt _ _ _ _ _ 6 7 hcw hcb (by omega)
  · exact holds_le _ _ _ _ _ 10 10
      (valN_sub _ _ _ _ _ 11 1 (valN_add _ _ _ _ _ 7 4 hcb
        (valN_pow _ _ _ _ _ 2 2 (valN_lit _ _ _ _) hd)) (valN_lit _ _ _ _) (by omega))
      hdim (by omega)

/-- ★★★★★ **THE BINDER CANNOT OVERFLOW THE BAND ITS VALUE IS WRITTEN INTO.**
    `y` ranges over `[0, 2^W)` and the `assumes` writes it into the `posStride`-strided band, which
    has exactly `W` wires — so `writeBits` loses no bit of `y` and two distinct binder points never
    share an input state.  ⚠ THAT IS THE EXACT PROPERTY the deleted `lkSeg_row_at_d2_of_run` broke:
    its `∀ ju : Nat` reached `ju = 2` while `|u⟩_q[ctlW]` is ONE wire (`2^1 = 2 ≤ 2`), so
    `inVec jy 0 = inVec jy 2` with two different targets and NO channel satisfied it
    (`SegCohD2.lkSeg_inVec_collides_u0_u2`). -/
theorem lkCoh_binder_fits_its_band :
    toN (SExpr.evalF lkDefs 64 ctx2 ((SExpr.lit 2).pow (SExpr.var "W")))
      = 2 ^ (Band.wires lkDefs 64 ctx2
              (Band.strided .q (.var "posBase")
                (.add (.var "posBase") (.mul (.var "posStride") (.var "W")))
                (.var "posStride"))).length := by
  rw [lkSeg_ybound]
  simp [ctx2, Band.wires, SExpr.evalF, Ctx.lookupVar, toN, toI]

#print axioms lkCohBody_is_one_call
#print axioms lkCoh_ground_fuel
#print axioms lkCoh_elab_is_lkSeg_elab
#print axioms lkCoh_lowering_is_total
#print axioms lkCohC_is_lkSegC
#print axioms lkCoh_recLits_at_d2
#print axioms lkCoh_cifLits_at_d2
#print axioms lkCohKet_is_the_parse
#print axioms lkCohPreKet_is_the_parse
#print axioms lkCoh_wires_at_d2
#print axioms lkCoh_restWires_at_d2
#print axioms lkCoh_wires_eq_lkSeg_wires
#print axioms cohInVec_eq
#print axioms cohOutVec_eq
#print axioms lkCoh_row_at_d2_of_lkSeg_row
#print axioms lkCoh_row_at_d2_of_run_bounded
#print axioms lkCoh_row_at_d2_of_residual
#print axioms lkCohResidual_of_lkSegResidual
#print axioms lkCoh_row_at_d2_of_lkSeg_residual
#print axioms lkCohResidual_iff_shared
#print axioms lkCoh_row_at_d2_of_shared_residual
#print axioms lkCoh_requires_holds_at_d2
#print axioms lkCoh_binder_fits_its_band

end FormalRV.QParamSpec.CorpusLookup.CohD2
