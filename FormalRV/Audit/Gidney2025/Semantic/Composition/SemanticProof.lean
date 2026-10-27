/-
  `Gidney2025.prog` — THE SEMANTIC COLUMN

★★★★★★ **THIS FILE OPENS GIDNEY 2025's SEMANTIC LANE.**  Until it existed the paper had a resource
column (`ResourceProof.lean`) and a PPM column, and **no row anywhere said what a single one of its
gadgets COMPUTES.**  `scripts/surveys/survey_basis_rows.py` reported the paper as `25 blocks, 0 basis,
0 proved` — a whole paper of `phase/sum/meas` rows.

⚠⚠ **AND THAT "0 basis" IS CORRECT BUT WAS READ WRONG ONCE, SO READ IT RIGHT HERE.**  The survey's
`basis` column means *reachable by `BasisRail.specTriple_of_basis_relabel`* — the `Gate.applyNat`
rail — and it excludes any gadget that transitively `measure`s, `H`s or `Rz`s.  `mzDescending`
measures, so it is correctly OFF that rail.  **It does not follow that the row is unreachable.**
`ShorLegacy.prog`'s `measurePhase` measures too, and its row is CLOSED (`Shor/Proof.lean` §17) through
`specTriple`'s band-STABILISATION arm.  What decides reachability is the shape of the `ensures`, not
the presence of a measurement — and `mzDescending`'s `ensures` is the bare writer `|0⟩_band`.

★ EVERY THEOREM HERE IS BOUND TO `FormalRV/Audit/Gidney2025/Gidney2025.prog` BY A
`qparmspec_def` / `prog_env` CONSTANT READ OFF THE FILE BY THE ELABORATOR.  Nothing is restated as a
Lean `def`; the obligation IS the parse.

## What is closed here

  `mzDescending`  §1–§2 — the parse pins of its body and `requires`, and the clean-record input.
  Since 2026-09-28 its row is spectator-framed: the row is `HoareMzFramedRow.block`, its Born
  column `HoareReadoutContracts.mz_semantic`; the prepared-input row was removed here.
  `mxDescending`  §4 — source bindings only. Its complete current semantic row is proved in
  `HoareXReadoutOutcomes`; the universal reset interface is in `HoareReadoutContracts`.

## What this file deliberately does NOT claim

⚠⚠⚠ **`mzDescending` CARRIES AN `outcomes` LINE AND `specTriple` CANNOT SEE IT.**  The block says

    outcomes  Pr[ c[cb, cb + W) = x ] = 1

and a `specTriple` row proves the STATE half only.  That the
record band reads back `x` with probability 1 is a *separate* obligation — `Meaning.specOutcomes`
exists and is NOT folded into `specTriple` (the same gap `survey_basis_rows.py` reports for
`groverProgram`, `mz` and `measurePhase`).  `HoareReadoutContracts.mz_semantic` proves both
columns on one run.
-/

import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
-- for `ez_recordBandAtWires`, the readout-band release at an ARBITRARY wire family.  ⚠ The
-- contiguous `ez_recordBandAt` that Shor's `measurePhase` uses cannot serve here: its `hQ` is
-- `qE.eval … = B + x`, and `base + stride*k` is not of that form at any `B` unless `stride = 1`.
import FormalRV.Examples.Grover.Readout
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Examples.Grover.Readout (ez_recordBandAtWires ez_recordBandAtWiresH)
open Matrix

/-! ## §0 THE BINDING — the `.prog` file, read by the elaborator -/

-- Share the canonical parse owner with the arithmetic contracts. Separate IO readers can
-- otherwise retain different source revisions in the incremental build cache.
abbrev gGadgets := ResourceProof.gGadgets
abbrev gDefs := ResourceProof.gDefs

qparmspec_def gMzDescendingReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "mzDescending"
qparmspec_def gMxDescendingReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "mxDescending"

/-- ⚠ THE CENSUS, PINNED.  A `.prog` edit that adds or drops a gadget breaks HERE, loudly, rather
than silently re-pointing every theorem below at a different circuit.  ⚠⚠ And this line is only a
real test under `lake env lean` — a stale olean will replay the OLD number without complaint
(`a-mid-inductive-constructor-shifts-stale-olean-reads`). -/
theorem gGadgets_count : gGadgets.length = 52 := rfl


/-! ## §1 THE PARSE PINS — `mzDescending`'s body, binders and the two assertions -/

/-- the parsed body of `mzDescending`, verbatim — pinned by `mz_is_the_parse`.
⚠ NOTE THE LOOP VARIABLE IS `k`, NOT `i`.  Shor's `measurePhase` loops on `i`; that difference is
why `ez_recordBandAtWires` takes the binder name as a parameter instead of hard-coding it. -/
def mzLoop : Circ :=
  Circ.forRange "k" (.lit 0) (.var "W")
    (Circ.mzInto ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k")))
      ((GExpr.var "cb").add (.var "k")))

/-- ★★★ **THE BODY PIN — `mzLoop` IS WHAT THE FILE PARSES TO**, not a hand-built lookalike.
⚠ `Circ.mzInto q c` is `seq (measure q c) (cif c (X q))`; this `rfl` is what says the `.prog`'s
`measure … ↦ c[…]` / `when c[…]: X(…)` pair really is that combinator. -/
theorem mz_is_the_parse :
    (GadgetEnv.find gGadgets "mzDescending").map (·.body) = some mzLoop := rfl

theorem mz_params :
    (GadgetEnv.find gGadgets "mzDescending").map (·.params)
      = some ["W", "base", "stride", "cb"] := rfl

/-- the `.prog`'s band, named once: `q[base, base + stride*W : stride)`. -/
def mzBand : Band :=
  .strided .q (.var "base")
    ((SExpr.var "base").add ((SExpr.var "stride").mul (SExpr.var "W"))) (.var "stride")

def measureRecordBand : Band := .range .q (.var "cb") (.add (.var "cb") (.var "W"))

def measureInput : Writer :=
  .tensor (.ketConst false measureRecordBand) (.ketE (.var "x") mzBand)

/-- Explicit fresh records preserve the historical prepared input, whose background is zero. -/
theorem measureInput_toVec (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) :
    Ket.toVec de F c dim (.w measureInput) =
      Ket.toVec de F c dim (.w (.ketE (.var "x") mzBand)) := by
  rw [toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl]
  congr 1
  change basisOf de F c (.ketE (.var "x") mzBand)
    (basisOf de F c (.ketConst false measureRecordBand) (fun _ ↦ false)) = _
  rw [basisOf_ketConst_of_agrees de F c false
    measureRecordBand _ (fun _ _ ↦ rfl)]

/-! ## §2 ★★★★★★ THE ROW — the measure-and-release band, AT A STRIDE

★ THE ROUTE, ALL BORROWED FROM `Shor/Proof.lean` §17 EXCEPT THE STRIDE:
  * `FormalRV.Examples.Grover.Readout.ez_recordBandAtWires` releases wire `base + stride*k` from slot `cb + k`;
  * the input is clean at every `cb + k` because that slot lies OFF the `assumes` band
    (`writeBits_stride_off`, fed by the `requires`' own separation conjunct);
  * `Meaning.satisfiesWriter_ketConst_of_support` turns the per-wire facts into the writer;
  * `Meaning.outer_conjTranspose` discharges Hermiticity of the input.

⚠ WHAT IS **NOT** BORROWED: Shor's row converts the parsed band write into `Ex1.bandAssign`
through `writeBits_range_base`.  That object is CONTIGUOUS and there is no strided counterpart, so
this row keeps the `writeBits` form throughout — which costs nothing, because every fact it needs
(`_stride_at`, `_stride_off`) is stated on `writeBits` directly. -/

/-- ★ the `assumes` assignment, named: the `W` bits of `x` on the strided band, `false` elsewhere. -/
def mzEnc (base stride W x : Nat) : BasisFn :=
  writeBits (strideWires base stride W) x (fun _ => false)

/-- a record slot is CLEAN on the input — it lies off the qubit band.  ⚠ This is the ONLY place
the `requires`' separation conjunct is spent, and without it the release is FALSE, not vacuous
(`FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_cell`). -/
theorem mzEnc_offBand (base stride W x cb i : Nat) (hi : i < W)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b) :
    mzEnc base stride W x (cb + i) = false := by
  unfold mzEnc
  rw [writeBits_stride_off base stride x W _ (cb + i)
    (fun k hk he => hsep k i hk hi he.symm)]

/-! The prepared-input row `mzDescending_correct` and its witness `mzDescending_is_satisfiable`
were removed on 2026-09-28 with the approved spectator-framed row, whose `assumes` names the whole
register: `HoareMzFramedRow.block` proves that row from `mzChain`, and
`HoareReadoutContracts.mz_semantic` adds its Born column. -/

/-! The parsed X-readout body and columns. Its universal reset proof lives in
`HoareReadoutContracts`; the outcome-complete contract lives in `HoareXReadoutOutcomes`.
The old prepared-input-only correctness wrapper was removed when the Born row was added. -/

theorem mx_is_the_parse :
    (GadgetEnv.find gGadgets "mxDescending").map (·.body)
      = some (Circ.forRange "k" (.lit 0) (.var "W")
          (Circ.seq (Circ.H ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k"))))
            (Circ.mzInto ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k")))
              ((GExpr.var "cb").add (.var "k"))))) := rfl

/-- the parsed body of `mxDescending`, verbatim. -/
def mxLoop : Circ :=
  Circ.forRange "k" (.lit 0) (.var "W")
    (Circ.seq (Circ.H ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k"))))
      (Circ.mzInto ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k")))
        ((GExpr.var "cb").add (.var "k"))))

/-! ## §5 ★★★★★★ THE SEPARATION HYPOTHESIS IS THE BLOCK'S OWN `requires` — NOT THIS LANE'S INVENTION

⚠⚠⚠ **A DEFECT THIS LANE FOUND IN ITS OWN ROW, 2026-08-26.** The historical prepared-input
wrappers for both readouts assumed

    hsep : ∀ a b, a < W → b < W → base + stride*a ≠ cb + b

and when they were first written **the `.prog`'s `requires` did not say it.**  A row whose
hypotheses exceed its block's `requires` is not a proof of that block: it is a proof of a
*different*, stronger statement wearing the block's name.  The block was in fact FALSE as written —
the counterexample is recorded in `Gidney2025.prog` above `spec mxDescending` and was
kernel-checked at `W = 3, base = 0, stride = 2, cb = 0, dim = 8`, where 4 of the 8 inputs violate
the `ensures`.

★ THE `.prog` IS REPAIRED (the conjunct is now in both blocks and mirrored into the `.qppm`), and
the two theorems below are what make that repair LOAD-BEARING rather than a comment:
`mz_requires_is_the_parse` pins the conjunct as part of the parsed block, and
`mz_requires_gives_hsep` derives the rows' hypothesis FROM it.  ⇒ the rows now assume exactly what
`Gidney2025.prog` says. -/

/-- ★★★ **THE `requires`, PINNED** — the separation conjunct is the last one, and it is IN THE
PARSE.  ⚠ Only `lake env lean` runs this line; a stale olean replays the old text
(`prog-edit-does-not-invalidate-the-olean`). -/
theorem mz_requires_is_the_parse : gMzDescendingReq.requires
    = .and (.cmp .lt (.lit 0) (.var "stride"))
       (.and (.allLt "k" (.var "W")
                (.cmp .lt ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "k")))
                  (.var "dim")))
         (.and (.cmp .le ((SExpr.var "cb").add (.var "W")) (.var "dim"))
           (.allLt "i" (.var "W")
             (.allLt "j" (.var "W")
               (.cmp .ne ((SExpr.var "base").add ((SExpr.var "stride").mul (.var "i")))
                 ((SExpr.var "cb").add (.var "j"))))))) := rfl

/-- ★★★★★★ **THE ROWS' `hsep` IS THE BLOCK'S FOURTH `requires` CONJUNCT.**

⚠ The two value hypotheses are stated at the context the `∀ i . ∀ j .` OPENS, not at `c` — a
`requires`' inner bound and body are evaluated in the EXTENDED context, and a pin stated at `c`
simply does not match (the `_at`-vs-`_gen` trap, in its `SProp'` form). -/
theorem mz_requires_gives_hsep (de : DefEnv) (F : Nat) (c : Ctx) (W base stride cb : Nat)
    (hWc : toN (SExpr.evalF de F c (SExpr.var "W")) = W)
    (hWi : ∀ z : ℂ, toN (SExpr.evalF de F (c.withVar "i" z) (SExpr.var "W")) = W)
    (hL : ∀ a b : Nat, toI (SExpr.evalF de F
            ((c.withVar "i" ((a : Nat) : ℂ)).withVar "j" ((b : Nat) : ℂ))
            ((SExpr.var "base").add ((SExpr.var "stride").mul (SExpr.var "i"))))
          = ((base + stride * a : Nat) : ℤ))
    (hR : ∀ a b : Nat, toI (SExpr.evalF de F
            ((c.withVar "i" ((a : Nat) : ℂ)).withVar "j" ((b : Nat) : ℂ))
            ((SExpr.var "cb").add (SExpr.var "j")))
          = ((cb + b : Nat) : ℤ))
    (hpre : SProp'.holds de F c gMzDescendingReq.requires) :
    ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b := by
  rw [mz_requires_is_the_parse] at hpre
  obtain ⟨-, -, -, hsep⟩ := hpre
  intro a b ha hb hcontra
  have h := hsep a (by rw [hWc]; exact ha) b (by rw [hWi]; exact hb)
  simp only [SProp'.holds, CmpOp.rel, hL a b, hR a b] at h
  exact h (by exact_mod_cast congrArg (fun n : Nat => (n : ℤ)) hcontra)

/-- ⚠⚠⚠ **THE DUAL CHECK, AND IT IS NOT OPTIONAL.**  Adding a conjunct to a `requires` STRENGTHENS
the hypothesis, which WEAKENS the obligation — and a `requires` strengthened until it is
UNSATISFIABLE makes the block vacuous while every gate stays green
(`unsatisfiable-hypothesis-passes-every-gate`).  So the repair owes a witness that the REPAIRED
`requires` is still inhabited.

★ At `W = 2, base = 1, stride = 3, cb = 8, dim = 12`: band wires `1, 4`, record slots `8, 9`,
disjoint. -/
theorem mz_repaired_requires_is_satisfiable (de : DefEnv) (F : Nat) :
    SProp'.holds de F
      { vars := [("W", ((2 : Nat) : ℂ)), ("base", ((1 : Nat) : ℂ)),
                 ("stride", ((3 : Nat) : ℂ)), ("cb", ((8 : Nat) : ℂ)),
                 ("dim", ((12 : Nat) : ℂ))] }
      gMzDescendingReq.requires := by
  rw [mz_requires_is_the_parse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SProp'.holds, SExpr.evalF, Ctx.lookupVar, toI, CmpOp.rel]
  · intro k hk
    simp [SProp'.holds, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI, toN, CmpOp.rel] at hk ⊢
    -- ⚠ `omega` cannot see through `⌊·⌋`: the band index arrives as a REAL `1 + 3*↑k`, and the
    --   floor of a natural cast is the only step that turns it back into an ℤ linear term.
    rw [show ((1:ℝ) + 3 * (k:ℝ)) = ((1 + 3*k : ℕ) : ℝ) from by push_cast; ring,
        Int.floor_natCast]
    omega
  · simp [SProp'.holds, SExpr.evalF, Ctx.lookupVar, toI, CmpOp.rel]
  · intro i hi j hj
    simp [SProp'.holds, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI, toN, CmpOp.rel] at hi hj ⊢
    rw [show ((1:ℝ) + 3 * (i:ℝ)) = ((1 + 3*i : ℕ) : ℝ) from by push_cast; ring,
        Int.floor_natCast]
    omega
end FormalRV.Audit.Gidney2025.SemanticProof
