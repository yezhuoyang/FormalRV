/-
  `70_Gidney2025.prog` — THE SEMANTIC COLUMN

★★★★★★ **THIS FILE OPENS GIDNEY 2025's SEMANTIC LANE.**  Until it existed the paper had a resource
column (`ResourceProof.lean`) and a PPM column, and **no row anywhere said what a single one of its
gadgets COMPUTES.**  `scripts/survey_basis_rows.py` reported the paper as `25 blocks, 0 basis,
0 proved` — a whole paper of `phase/sum/meas` rows.

⚠⚠ **AND THAT "0 basis" IS CORRECT BUT WAS READ WRONG ONCE, SO READ IT RIGHT HERE.**  The survey's
`basis` column means *reachable by `BasisRail.specTriple_of_basis_relabel`* — the `Gate.applyNat`
rail — and it excludes any gadget that transitively `measure`s, `H`s or `Rz`s.  `mzDescending`
measures, so it is correctly OFF that rail.  **It does not follow that the row is unreachable.**
`50_Shor.prog`'s `measurePhase` measures too, and its row is CLOSED (`Shor/Proof.lean` §17) through
`specTriple`'s band-STABILISATION arm.  What decides reachability is the shape of the `ensures`, not
the presence of a measurement — and `mzDescending`'s `ensures` is the bare writer `|0⟩_band`.

★ EVERY THEOREM HERE IS BOUND TO `FormalRV/Audit/Gidney2025/70_Gidney2025.prog` BY A
`qparmspec_def` / `prog_env` CONSTANT READ OFF THE FILE BY THE ELABORATOR.  Nothing is restated as a
Lean `def`; the obligation IS the parse.

## What is closed here

  `mzDescending`  §2 — the measure-and-release band, AT A STRIDE.
  `mxDescending`  §4 — the SAME band with an `H` before every measurement (X-basis release).

## What this file deliberately does NOT claim

⚠⚠⚠ **`mzDescending` CARRIES AN `outcomes` LINE AND `specTriple` CANNOT SEE IT.**  The block says

    outcomes  Pr[ c[cb, cb + W) = x ] = 1

and the row below proves the STATE half only: every measured wire returns to `|0⟩`.  That the
record band reads back `x` with probability 1 is a *separate* obligation — `Meaning.specOutcomes`
exists and is NOT folded into `specTriple` (the same gap `survey_basis_rows.py` reports for
`groverProgram`, `mz` and `measurePhase`).  Do not read the green row as covering it.
-/

import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding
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

prog_env gGadgets from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
qparmspec_defs gDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

qparmspec_def gMzDescendingReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  for "mzDescending"
qparmspec_def gMxDescendingReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  for "mxDescending"

/-- ⚠ THE CENSUS, PINNED.  A `.prog` edit that adds or drops a gadget breaks HERE, loudly, rather
than silently re-pointing every theorem below at a different circuit.  ⚠⚠ And this line is only a
real test under `lake env lean` — a stale olean will replay the OLD number without complaint
(`a-mid-inductive-constructor-shifts-stale-olean-reads`). -/
theorem gGadgets_count : gGadgets.length = 53 := rfl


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

theorem mz_binders : gMzDescendingReq.binders
    = [("x", some ((SExpr.lit 2).pow (SExpr.var "W")))] := rfl

theorem mz_assumes : gMzDescendingReq.assumes
    = some { ket := .w (.ketE (.var "x") mzBand) } := rfl

theorem mz_ensures : gMzDescendingReq.ensures
    = some { ket := .w (.ketConst false mzBand) } := rfl

/-- ★★★★★ **THE OBLIGATION, UNFOLDED — and this `rfl` IS the shape of the row.**
⚠ Stated as a top-level `rfl` rather than an inline `show` for the reason `Shor/Proof.lean` §17a
records: the unifier will not simultaneously reduce the `underBinders` arm, unfold the
`qparmspec_def` constant and iota-reduce the two nested matches.  The KERNEL does it without
complaint, and the statement is then a READABLE account of exactly what this block demands. -/
theorem mz_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple gMzDescendingReq de F c dim C
      = ∀ j : Nat, j < toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "W"))) →
          satisfiesWriter de F (c.withVar "x" ((j : Nat) : ℂ)) dim
            (Writer.ketConst false mzBand)
            (c_eval C
              (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x") mzBand))
                * (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x") mzBand)))ᴴ)) := rfl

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

/-- ★★★★★★ **`70_Gidney2025`'s `mzDescending` MEETS ITS SPEC** — every measured wire of the
strided band returns to `|0⟩`, at EVERY input value `x` the `assumes` can carry.

⚠⚠ THE STATE HALF ONLY.  This block's `outcomes` line (`Pr[c[cb,cb+W) = x] = 1`) is a SEPARATE
obligation that `specTriple` does not see; see this file's header. -/
theorem mzDescending_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim W base stride cb g : Nat)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.var "base").add ((SExpr.var "stride").mul (SExpr.var "W")))
              = ((base + stride * W : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "stride") = (stride : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "x" (j : ℂ)) (SExpr.var "x")) = j)
    -- ★ THE `requires` CONJUNCTS.  `hst` is `0 < stride`; `hwd` is `∀ k < W . base+stride*k < dim`;
    --   `hcd` is `cb + W ≤ dim`.  `hsep` is the qubit/record separation the language's own
    --   "records live above the qubits" rule supplies.
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (C : BaseCom dim)
    (hC : (elabAt gGadgets [] (g + 5)
              [("W", W), ("base", base), ("stride", stride), ("cb", cb)] mzLoop).toBaseCom
            [] dim [("W", W), ("base", base), ("stride", stride), ("cb", cb)] 0 = some C) :
    specTriple gMzDescendingReq de F c dim C := by
  rw [mz_obligation]
  intro j _hj
  set cx : Ctx := c.withVar "x" ((j : Nat) : ℂ) with hcx
  set gA : BasisFn := mzEnc base stride W j with hgA
  -- the parsed band IS `strideWires base stride W` — `stride_cells` supplies the count, which a
  -- row must never re-derive (`Band.wires` computes ⌈(hi−lo)/st⌉ as `(b − a + st − 1) / st`).
  have hwires : Band.wires de F cx mzBand = strideWires base stride W := by
    rw [mzBand,
      wires_strided_q de F cx _ _ _ base (base + stride * W) stride (hB _) (hHi _) (hSt _) hst,
      Nat.add_sub_cancel_left, stride_cells W stride hst]
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "x")) = j := by rw [hcx]; exact hX j
  -- the parsed `assumes` IS the basis state `mzEnc base stride W j`
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "x") mzBand)) = f_to_vec dim gA := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, hgA, hXc, mzEnc]
  -- every record slot `cb + i` is CLEAN on the input.
  have hzin : ∀ i : Nat, i < W →
      ZeroAt dim (cb + i) (f_to_vec dim gA * (f_to_vec dim gA)ᴴ) := by
    intro i hi
    have hv : BaseUCom.proj (cb + i) dim false * f_to_vec dim gA = f_to_vec dim gA := by
      rw [proj_false_on_f_to_vec dim (cb + i) (by omega) _,
        hgA, mzEnc_offBand base stride W j cb i hi hsep]
      simp
    show BaseUCom.proj (cb + i) dim false * _ = _
    rw [← Matrix.mul_assoc, hv]
  rw [hvec]
  refine satisfiesWriter_ketConst_of_support de F cx dim mzBand false C _
    (outer_conjTranspose _) (fun q hq => ?_)
  rw [hwires] at hq
  simp only [strideWires, List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  have hq0 : q = 0 + (base + stride * i) := by omega
  subst hq0
  exact ez_recordBandAtWires (genv := gGadgets) (dim := dim) []
    [("W", W), ("base", base), ("stride", stride), ("cb", cb)]
    [("W", W), ("base", base), ("stride", stride), ("cb", cb)] g 0
    "k" (.var "W") ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k")))
    ((GExpr.var "cb").add (.var "k")) (fun k => base + stride * k) cb
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    -- ⚠⚠ `hinj` is where `0 < stride` is spent, and NEITHER step can be `omega`.  (1) `hh` is the
    --   BETA-REDEX `(fun k => base + stride*k) a = … b`, which `omega` does not reduce — so it
    --   sees two opaque atoms; `Nat.add_left_cancel` unifies up to defeq instead.  (2) Even
    --   reduced, `stride * a = stride * b` with BOTH factors variable is NONLINEAR and outside
    --   `omega` — `Nat.eq_of_mul_eq_mul_left` is the step, and it is the only place the
    --   `requires`' `0 < stride` is used.
    (fun _ _ _ _ hne hh =>
      hne (Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel hh)))
    (fun a b ha hb => by
      have ha' : a < W := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using ha
      have hb' : b < W := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hb
      simpa using hsep a b ha' hb')
    i (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi) C hC _ (hzin i hi)

/-! ## §3 ANTI-VACUITY — and the lowering is SUPPLIED, not assumed -/

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, at `W = 2, base = 1, stride = 3, cb = 8, dim = 12`.

★ **WHY EACH COORDINATE IS NON-DEGENERATE**, since a witness at a degenerate point proves nothing:
  * `W = 2`, not `1`.  At `W = 1` BOTH preserver premises of `ez_unrollAsc_release` are VACUOUSLY
    true, so a single-trip witness never exercises a preserver cell at all.
  * `stride = 3`, not `1`.  At `stride = 1` this row collapses to Shor's contiguous `measurePhase`
    and the entire point of `ez_recordBandAtWires` goes untested — `hinj` would be an `omega`.
  * `base = 1`, not `0`, so the band base is not absorbed by the `off` shift.
  * `cb = 8 > base + stride*W = 7`, so the two bands are separated but ADJACENT — `hsep` has no
    slack to hide behind.
  * `dim = 12 > cb + W = 10`, so the projector is not at the last wire. -/
theorem mzDescending_is_satisfiable (de : DefEnv) (F : Nat) :
    ∃ C : BaseCom 12,
      (elabAt gGadgets [] (0 + 5)
          [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] mzLoop).toBaseCom
          [] 12 [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] 0 = some C
      ∧ specTriple gMzDescendingReq de F
          { vars := [("base", ((1 : Nat) : ℂ)), ("stride", ((3 : Nat) : ℂ)),
                     ("W", ((2 : Nat) : ℂ))] } 12 C := by
  obtain ⟨C, hC⟩ : ∃ C : BaseCom 12,
      (elabAt gGadgets [] (0 + 5)
          [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] mzLoop).toBaseCom
          [] 12 [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] 0 = some C := ⟨_, rfl⟩
  refine ⟨C, hC, mzDescending_correct de F _ 12 2 1 3 8 0 ?_ ?_ ?_ ?_ (by omega)
    (by intro k hk; omega) (by omega) (by intro a b ha hb; omega) C hC⟩
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 1 6 ?_ ?_
    · refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
    · refine valN_mul _ _ _ _ _ 3 2 ?_ ?_ <;>
        (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro j
    refine valN_toN ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]

/-! ## §4 ★★★★★★ `mxDescending` — THE X-BASIS RELEASE, AND IT COSTS ONE WRAPPER

The gadget is `mzDescending` with `H(base + stride*k)` in front of each cell.  The `ensures` is the
same bare writer `|0⟩_band`, and it is still TRUE for the same reason: measure-then-conditionally-X
drives the measured wire to `|0⟩` whatever basis it was measured in.

★ THE ONLY NEW FACT is that the `H` cannot spoil the argument — it acts on the wire being released,
never on that wire's RECORD slot.  `FormalRV.Examples.Grover.Ancilla.ez_seq_left` is exactly that statement, and
`FormalRV.Examples.Grover.Readout.ez_recordBandAtWiresH` is this cell shape's instantiation of the SAME loop rule
(`ez_unrollAsc_release`) the `mz` band uses.  No second induction exists.

⚠ NOTE `mxDescending`'s `outcomes` is `none`, unlike `mzDescending`'s.  So for THIS block the row
below is the whole obligation minus `resource` — there is no uncovered Born column. -/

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

theorem mx_binders : gMxDescendingReq.binders
    = [("x", some ((SExpr.lit 2).pow (SExpr.var "W")))] := rfl

/-- ★★ THE TWO BLOCKS SHARE THEIR BAND **AS A TERM** — this `rfl` is why `mzBand` is reused below
rather than a second copy being written.  If either `.prog` band ever drifts, this breaks first. -/
theorem mx_assumes : gMxDescendingReq.assumes
    = some { ket := .w (.ketE (.var "x") mzBand) } := rfl

theorem mx_ensures : gMxDescendingReq.ensures
    = some { ket := .w (.ketConst false mzBand) } := rfl

theorem mx_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple gMxDescendingReq de F c dim C
      = ∀ j : Nat, j < toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "W"))) →
          satisfiesWriter de F (c.withVar "x" ((j : Nat) : ℂ)) dim
            (Writer.ketConst false mzBand)
            (c_eval C
              (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x") mzBand))
                * (Ket.toVec de F (c.withVar "x" ((j : Nat) : ℂ)) dim
                  (.w (.ketE (.var "x") mzBand)))ᴴ)) := rfl

/-- ★★★★★★ **`70_Gidney2025`'s `mxDescending` MEETS ITS SPEC.**  Hypotheses identical to
`mzDescending_correct`'s — the two blocks have the same `requires` and the same bands. -/
theorem mxDescending_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim W base stride cb g : Nat)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "base") = (base : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
            ((SExpr.var "base").add ((SExpr.var "stride").mul (SExpr.var "W")))
              = ((base + stride * W : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "stride") = (stride : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "x" (j : ℂ)) (SExpr.var "x")) = j)
    (hst : 0 < stride)
    (hwd : ∀ k : Nat, k < W → base + stride * k < dim)
    (hcd : cb + W ≤ dim)
    (hsep : ∀ a b : Nat, a < W → b < W → base + stride * a ≠ cb + b)
    (C : BaseCom dim)
    (hC : (elabAt gGadgets [] (g + 5)
              [("W", W), ("base", base), ("stride", stride), ("cb", cb)] mxLoop).toBaseCom
            [] dim [("W", W), ("base", base), ("stride", stride), ("cb", cb)] 0 = some C) :
    specTriple gMxDescendingReq de F c dim C := by
  rw [mx_obligation]
  intro j _hj
  set cx : Ctx := c.withVar "x" ((j : Nat) : ℂ) with hcx
  set gA : BasisFn := mzEnc base stride W j with hgA
  have hwires : Band.wires de F cx mzBand = strideWires base stride W := by
    rw [mzBand,
      wires_strided_q de F cx _ _ _ base (base + stride * W) stride (hB _) (hHi _) (hSt _) hst,
      Nat.add_sub_cancel_left, stride_cells W stride hst]
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "x")) = j := by rw [hcx]; exact hX j
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "x") mzBand)) = f_to_vec dim gA := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, hgA, hXc, mzEnc]
  have hzin : ∀ i : Nat, i < W →
      ZeroAt dim (cb + i) (f_to_vec dim gA * (f_to_vec dim gA)ᴴ) := by
    intro i hi
    have hv : BaseUCom.proj (cb + i) dim false * f_to_vec dim gA = f_to_vec dim gA := by
      rw [proj_false_on_f_to_vec dim (cb + i) (by omega) _,
        hgA, mzEnc_offBand base stride W j cb i hi hsep]
      simp
    show BaseUCom.proj (cb + i) dim false * _ = _
    rw [← Matrix.mul_assoc, hv]
  rw [hvec]
  refine satisfiesWriter_ketConst_of_support de F cx dim mzBand false C _
    (outer_conjTranspose _) (fun q hq => ?_)
  rw [hwires] at hq
  simp only [strideWires, List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  have hq0 : q = 0 + (base + stride * i) := by omega
  subst hq0
  exact ez_recordBandAtWiresH (genv := gGadgets) (dim := dim) []
    [("W", W), ("base", base), ("stride", stride), ("cb", cb)]
    [("W", W), ("base", base), ("stride", stride), ("cb", cb)] g 0
    "k" (.var "W") ((GExpr.var "base").add ((GExpr.var "stride").mul (.var "k")))
    ((GExpr.var "cb").add (.var "k")) (fun k => base + stride * k) cb
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun x => by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand])
    (fun _ _ _ _ hne hh =>
      hne (Nat.eq_of_mul_eq_mul_left hst (Nat.add_left_cancel hh)))
    (fun a b ha hb => by
      have ha' : a < W := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using ha
      have hb' : b < W := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hb
      simpa using hsep a b ha' hb')
    i (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hi) C hC _ (hzin i hi)

/-- ⚠⚠ ANTI-VACUITY at the same non-degenerate point as `mzDescending_is_satisfiable`; see that
docstring for why each coordinate is chosen. -/
theorem mxDescending_is_satisfiable (de : DefEnv) (F : Nat) :
    ∃ C : BaseCom 12,
      (elabAt gGadgets [] (0 + 5)
          [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] mxLoop).toBaseCom
          [] 12 [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] 0 = some C
      ∧ specTriple gMxDescendingReq de F
          { vars := [("base", ((1 : Nat) : ℂ)), ("stride", ((3 : Nat) : ℂ)),
                     ("W", ((2 : Nat) : ℂ))] } 12 C := by
  obtain ⟨C, hC⟩ : ∃ C : BaseCom 12,
      (elabAt gGadgets [] (0 + 5)
          [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] mxLoop).toBaseCom
          [] 12 [("W", 2), ("base", 1), ("stride", 3), ("cb", 8)] 0 = some C := ⟨_, rfl⟩
  refine ⟨C, hC, mxDescending_correct de F _ 12 2 1 3 8 0 ?_ ?_ ?_ ?_ (by omega)
    (by intro k hk; omega) (by omega) (by intro a b ha hb; omega) C hC⟩
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 1 6 ?_ ?_
    · refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
    · refine valN_mul _ _ _ _ _ 3 2 ?_ ?_ <;>
        (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro j
    refine valN_toN ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]

/-! ## §5 ★★★★★★ THE SEPARATION HYPOTHESIS IS THE BLOCK'S OWN `requires` — NOT THIS LANE'S INVENTION

⚠⚠⚠ **A DEFECT THIS LANE FOUND IN ITS OWN ROW, 2026-08-26.**  `mzDescending_correct` and
`mxDescending_correct` take

    hsep : ∀ a b, a < W → b < W → base + stride*a ≠ cb + b

and when they were first written **the `.prog`'s `requires` did not say it.**  A row whose
hypotheses exceed its block's `requires` is not a proof of that block: it is a proof of a
*different*, stronger statement wearing the block's name.  The block was in fact FALSE as written —
the counterexample is recorded in `70_Gidney2025.prog` above `spec mxDescending` and was
kernel-checked at `W = 3, base = 0, stride = 2, cb = 0, dim = 8`, where 4 of the 8 inputs violate
the `ensures`.

★ THE `.prog` IS REPAIRED (the conjunct is now in both blocks and mirrored into the `.qppm`), and
the two theorems below are what make that repair LOAD-BEARING rather than a comment:
`mz_requires_is_the_parse` pins the conjunct as part of the parsed block, and
`mz_requires_gives_hsep` derives the rows' hypothesis FROM it.  ⇒ the rows now assume exactly what
`70_Gidney2025.prog` says. -/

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

/-- ★★ `mxDescending` CARRIES THE SAME `requires` **AS A TERM** — one `rfl`, so the repair cannot
drift between the two blocks. -/
theorem mx_requires_eq_mz : gMxDescendingReq.requires = gMzDescendingReq.requires := rfl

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

★ At `W = 2, base = 1, stride = 3, cb = 8, dim = 12` — the same point `mzDescending_is_satisfiable`
runs the row at, so the two witnesses agree: band wires `1, 4`, record slots `8, 9`, disjoint. -/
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
