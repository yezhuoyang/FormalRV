import FormalRV.Examples.Primer.NparHPin
import FormalRV.Examples.Primer.NparHSpecReads
import FormalRV.Examples.Primer.NparHClean
import FormalRV.QParamSpecPPM.KetStabTransport
import FormalRV.QParamPPM.JunkForget
import FormalRV.QParamSpecPPM.WriterArmVacuity

/-!
# THE `.qppm` Σ-ROW OF `nparH` IS PROVED — AND THE ARTIFACT'S `requires` WAS CORRECTED TO MAKE IT
# TRUE

★★★★★★ **THE HEADLINE.**  `nparH_ppmSpecSat_canonical` (§5): the gadget `nparH(n, base)` of
`01_primer.qppm` — byte for byte `10_DJ.qppm`'s — compiled to Pauli-product-measurement form
(three magic-state ancillas, nine records and one shared ladder wire per Hadamard) satisfies its
own parsed spec, `ppmSpecSat`, with NO hypothesis: at every point the parsed `requires` admits,
the compiled body denotes a circuit and that circuit satisfies the parsed block.

⚠⚠⚠ **AND IT WAS FALSE UNTIL 2026-09-03 — PROVED FALSE, THEN FIXED AT THE SOURCE.**  The
artifact's third `requires` conjunct read `base + 10·n + 2 ≤ dim`.  That admits `dim = 12,
n = 1, base = 0`, where the compiled loop needs FOURTEEN pairwise-distinct wires below `12`
(`loopWires_12_1_is_false`, kept in §3 as the record).  There the ninth record wire was measured
off-device, `meas` out of range made the channel the ZERO channel, and no state satisfied the
`ensures` — while the `.prog` row exhibited one of trace `1`.  This file carried that refutation
(`nparH_ppmSpecSat_canonical_is_false`) and the two `_is_unsat` theorems saying the ∀-forms of the
room and placement hypotheses were false.  ★ THE FIX WENT IN THE SOURCE, not in Lean:
`01_primer.prog:61` now reads `base + 13*n + 1 ≤ dim`, and `qppmc progc --write` regenerated
`01_primer.qppm:530` and `10_DJ.qppm:598` from it (one line each; `20 byte-identical, 0 differ`).
A `.qppm`-only edit would have been overwritten by the next compile — the artifact IS the
compilation.  The three refutations were then DELETED rather than kept beside their negations:
each was a statement about a parse that no longer exists.

★★★★★ **WHAT IS PROVED, IN ORDER.**

* §1 `specTriple_nparHBody_of_block_loopWires` — THE ROW, POINTWISE.  At any ONE point
  `(dim, env)` where the compiled loop FITS (`LoopWires` at the placement), the compiled body
  denotes a circuit (`nparH_lowers`) and that circuit satisfies the parsed block.  The proof is
  the junk-forgetting transport of the `.prog` row and nothing else: `nparH_lowersUpToJunk`
  (the fold is `n` Hadamards up to the loop's junk on clean inputs), `hLoopClean_clean_zero`
  (the `assumes` ket is `|0…0⟩`, hence clean), `nparH_prog_row` (the `.prog` row of the SAME
  block at the SAME context), `forgetRest_hLoopJunk` (the junk lives on wires the `ensures`
  never names), fed to `specTriple_of_junk_forgotten`.  NOTHING about the state is re-proved;
  the `ensures` ket is never unfolded.  Stated for any block sharing `nparH`'s three semantic
  columns — a rail that fits only one file is a proof about a file.
* §2 `nparH_canonical_row_holds_at_dim14` — the non-vacuity witness at `dim = 14, n = 1,
  base = 0`, now the LEAST admitted point (it was `12` before the correction, which is precisely
  why the old witness witnessed the defect — see `SpecTargets.nparH_is_satisfiable`).
* §3 `nparH_room_of_pre` / `nparH_loopWires_of_pre` — the parsed `requires` yields the room bound
  and hence the loop's whole wire discipline AT EVERY ADMITTED POINT.  These two are the exact
  negations of what this file proved before the correction.
* §4 `ppmSpecSat_nparHBody_of_block_room` — the rail: any block with `nparH`'s three semantic
  columns whose `requires` bounds the band gets the full `ppmSpecSat`.
* §5 `nparH_ppmSpecSat_canonical` — the artifact's own row, one line from §3 + §4.

★ **THE WIRE CENSUS, WHICH IS WHERE THE BOUND COMES FROM.**  ANY placement needs `13·n + 1 ≤ dim`:
`n` data + `3n` magic-state ancillas + `9n` records (records are WIRES in the compiled `BaseCom`:
one per source `measure` — six per trip — PLUS one per `prepare`, because the emitter's `mzInto`
reset consumes a record slot; `NparHPin.wGE`) + `1` shared ladder wire, pairwise distinct under
`LoopWires`.  The CANONICAL placement `(base+n, base+4n, base+13n)` FITS under
`base + 13·n + 1 ≤ dim` (`loopWires_canonical`) and, for `0 < n`, NEEDS it
(`room_of_loopWires_canonical`); a placement below `base` (`NparHPin.loopWires_of_bands`) fits
under different band separations, which is why §1 keeps the placement free and only §5 fixes it.

⚠ `10_DJ.prog`'s own bound `12*n + 8 ≤ dim` is a DIFFERENT number for a different body (DJ inlines
its H layers and never calls this gadget) — REPORTED, not checked here.

⚠⚠ **A KERNEL TRAP, PAID FOR ONCE.**  `simp only [c_eval_useq]` (or any `simp only` carrying the
`rfl`-lemmas `List.range_one`/`List.foldl_cons`) on the compiled 18-atom cell hands the KERNEL a
definitional-unfolding proof — `(kernel) deterministic timeout`, or a hang.  Fourteen explicit
`rw [c_eval_useq]` plus a `show` compile in seconds.  The falsity proof needed this; nothing in
the current file does, and that is the only reason it is not visible below.

⚠⚠ **AND A BUILD TRAP.**  Lake hashes SOURCE CONTENT, so editing a `.prog`/`.qppm` does not
invalidate the olean of the module that PARSES it, and `touch` does not either — Lake REPLAYS the
cached parse.  After an artifact edit, delete the build products of every module carrying a
`qppm_spec_def`/`prog_def` for it (here: both `SpecTargets`, `NparHPin`, both
`ArtifactIsTheCompilation`, `DJ/PPMProof`, …) or you will compare a fresh parse against a stale
one — the symptom is `djNparH = nparH` failing by `rfl` when the two artifact lines are
byte-identical.

★ THE GOVERNING RULE — NO REASONING ABOUT `2^(9n)` BRANCHES: the cell was proved locally ONCE
(`hCell_encapsulates`), the loop folded ONCE (`hLoop_lowers_affine`), the junk forgotten ONCE
(`forgetRest_hLoopJunk`); this file CITES the `.prog` row for the state.

Verify: `lake build FormalRV.Examples.Primer.NparHPPMSpecSat` (no warnings; the three
`#print axioms` at the end list `propext`, `Classical.choice`, `Quot.sound` — no `sorryAx`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Primer.NparHPPMSpecSat

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.HLoopEncapsulation
open FormalRV.QParamPPM.JunkForget
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.KetStabTransport
open FormalRV.QParamSpecPPM.WriterArmVacuity (meas_out_of_range_is_zero
  satisfiesKetStab_zero_false_of_trace_ne_zero)
open FormalRV.QParamSpec.BasisForget (trace_hBandCom)
open FormalRV.Examples.Primer.NparHPin
open FormalRV.Examples.Primer.NparHSpecReads
open FormalRV.Examples.Primer.NparHClean
open FormalRV.Examples.Primer.SpecTargets (nparH nparH_defs)
open Matrix

/-! ## §1 ★★★★★ THE ROW, POINTWISE -/

/-- ★★★★★ **THE `.qppm` ROW OF `nparH`'S BODY, AT ONE POINT.**  For any block `b` with no
binders and `nparH`'s `assumes`/`ensures` (`hbind`/`hA`/`hE`), and any placement triple that does
not mention the loop variable AT THE ROW'S OWN `env` (`hab`/`hmb`/`hma`, pointwise — the form
`nparH_lowersUpToJunk` takes): at a point `(dim, env)` where `0 < n`, the
data band fits (`hfit`) and the compiled loop's fourteen wires per trip are in range and
disjoint (`H : LoopWires …`), the compiled body `nparHBodyP` denotes a circuit (`nparH_lowers`)
and that circuit satisfies `b` — because it is `Ex1.hBandCom dim base n` up to the H-loop's junk
on the block's own all-zero input, the `.prog` row holds of `hBandCom` (`nparH_prog_row`,
transported to `b` by the rail's `Obligation.specTriple_congr_fields` — `specTriple` reads only
`binders`/`assumes`/`ensures`), and the junk is erased by forgetting the wires the `ensures`
does not name (`forgetRest_hLoopJunk`).

⚠ The hypotheses are POINTWISE.  Whether they follow from `b.pre` at every admitted point is a
property of `b`'s `requires` — true of the corrected block (§4), FALSE of the artifact's (§3). -/
theorem specTriple_nparHBody_of_block_loopWires (b : SpecBlock) (de : DefEnv) (F : Nat)
    (genv : PPMGadgetEnv) (aenv : ArrEnv) (ab mb ma : GExpr)
    (hbind : b.binders = []) (hA : b.assumes = nparH.assumes) (hE : b.ensures = nparH.ensures)
    (dim : Nat) (env : VarEnv)
    (hab : ∀ k : Nat, ab.eval (("i", k) :: env) aenv = ab.eval env aenv)
    (hmb : ∀ k : Nat, mb.eval (("i", k) :: env) aenv = mb.eval env aenv)
    (hma : ∀ k : Nat, ma.eval (("i", k) :: env) aenv = ma.eval env aenv)
    (hn : 0 < (GExpr.var "n").eval env aenv)
    (hfit : (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv ≤ dim)
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
      (fun i => (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
      (fun i j => ab.eval env aenv + 3 * i + j) (fun i m => mb.eval env aenv + 9 * i + m)) :
    ∃ C : BaseCom dim,
      ppmDenote genv 8 aenv dim ab mb ma env nparHBodyP = some C
        ∧ specTriple b de F (ctxOfEnv dim env) dim C := by
  refine ⟨_, nparH_lowers genv aenv dim env ab mb ma, ?_⟩
  -- the block's input is the all-zero ket
  have hρ : Ket.toVec de F (ctxOfEnv dim env) dim nparHPreKet = f_to_vec dim (fun _ => false) :=
    FormalRV.QParamSpec.QParamSpec.Meaning.toVec_ketConst_false de F (ctxOfEnv dim env) dim _
  have hlow0 := nparH_lowersUpToJunk dim env aenv ab mb ma hab hmb hma H
  rw [← hBandCom_eq_foldl dim ((GExpr.var "base").eval env aenv)
        ((GExpr.var "n").eval env aenv)] at hlow0
  -- the `.prog` row of `nparH`, read as a row of `b`
  have hCs : specTriple b de F (ctxOfEnv dim env) dim
      (FormalRV.QParam.Ex1.hBandCom dim ((GExpr.var "base").eval env aenv)
        ((GExpr.var "n").eval env aenv)) :=
    specTriple_congr_fields (hbind.trans nparH_binders_pin.symm).symm hA.symm hE.symm
      (nparH_prog_row de F dim env aenv hfit)
  refine specTriple_of_junk_forgotten b de F (ctxOfEnv dim env) dim _
    (FormalRV.QParam.Ex1.hBandCom dim ((GExpr.var "base").eval env aenv)
      ((GExpr.var "n").eval env aenv))
    (junkFoldL (hCellJ dim (fun i j => ab.eval env aenv + 3 * i + j)
                  (fun i m => mb.eval env aenv + 9 * i + m))
      (List.range ((GExpr.var "n").eval env aenv)) id)
    hbind nparHPreKet nparHPostKet (hA.trans nparH_assumes_pin) (hE.trans nparH_ensures_pin)
    nparH_asWriter_none hCs ?_ ?_
  · -- `hlow`: the junk-lowering read at the block's input, which is clean on the loop's clean
    -- set because it is the all-zero state
    rw [hρ]
    exact hlow0 _ (hLoopClean_clean_zero H hn)
  · -- `hJ`: the junk is invisible after forgetting the unnamed wires
    rw [hρ]
    exact forgetRest_hLoopJunk dim _ _ _ _ _ H _
      (priv_mem_restWires H _ (nparH_post_wires_in_band de F dim env aenv)) _
      (fun i hi => hCellPriv_clean_after_hBandCom H hi)

/-- ★★★★ **THE ROW OF `nparH` AT ONE ADMITTED POINT WHERE THE LOOP FITS.**  `hpre` is the parsed
`requires` at `(dim, env)` (it supplies `0 < n` and `base + n ≤ dim` through `nparH_pre_reads`);
`H` is the loop's wire discipline at the placement, carried POINTWISE so that the placement stays
free.  ⚠ For the CANONICAL placement `H` now follows from `hpre` (`nparH_loopWires_of_pre`, §3) —
it did not before the 2026-09-03 source correction, which is why this shape exists. -/
theorem nparH_specTriple_of_loopWires (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) (ab mb ma : GExpr) (dim : Nat) (env : VarEnv)
    (hab : ∀ k : Nat, ab.eval (("i", k) :: env) aenv = ab.eval env aenv)
    (hmb : ∀ k : Nat, mb.eval (("i", k) :: env) aenv = mb.eval env aenv)
    (hma : ∀ k : Nat, ma.eval (("i", k) :: env) aenv = ma.eval env aenv)
    (hpre : nparH.pre de F (ctxOfEnv dim env))
    (H : LoopWires dim ((GExpr.var "n").eval env aenv)
      (fun i => (GExpr.var "base").eval env aenv + i) (ma.eval env aenv)
      (fun i j => ab.eval env aenv + 3 * i + j) (fun i m => mb.eval env aenv + 9 * i + m)) :
    ∃ C : BaseCom dim,
      ppmDenote genv 8 aenv dim ab mb ma env nparHBodyP = some C
        ∧ specTriple nparH de F (ctxOfEnv dim env) dim C := by
  obtain ⟨hn, hfit, -⟩ := nparH_pre_reads de F dim env aenv hpre
  exact specTriple_nparHBody_of_block_loopWires nparH de F genv aenv ab mb ma
    nparH_binders_pin rfl rfl dim env hab hmb hma hn hfit H

/-- `n` is not `i`: binding the loop variable does not change the trip count — the twin of
`NparHPin.eval_var_base`. -/
theorem eval_var_n (env : VarEnv) (aenv : ArrEnv) (k : Nat) :
    (GExpr.var "n").eval (("i", k) :: env) aenv = (GExpr.var "n").eval env aenv := rfl

/-- ★★★★ **THE ROW AT THE CANONICAL PLACEMENT, AT ONE POINT WITH ROOM.**  Ancillas right after
the data band (`base + n`), records after the ancillas (`base + 4·n`), the ladder wire last
(`base + 13·n`); for any block `b` with `nparH`'s three semantic columns, at a point where
`0 < n` and `base + 13·n + 1 ≤ dim`.  The three loop-variable hypotheses are `rfl` on
`GExpr.eval`'s `add`/`mul`/`lit`/`var` arms; `LoopWires` is `loopWires_canonical`; `hfit` is
`omega` from the room bound. -/
theorem specTriple_nparHBody_canonical_of_block_room (b : SpecBlock) (de : DefEnv) (F : Nat)
    (genv : PPMGadgetEnv) (aenv : ArrEnv)
    (hbind : b.binders = []) (hA : b.assumes = nparH.assumes) (hE : b.ensures = nparH.ensures)
    (dim : Nat) (env : VarEnv)
    (hn : 0 < (GExpr.var "n").eval env aenv)
    (hroom : (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim) :
    ∃ C : BaseCom dim,
      ppmDenote genv 8 aenv dim
        (GExpr.add (.var "base") (.var "n"))
        (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
        (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
        env nparHBodyP = some C
        ∧ specTriple b de F (ctxOfEnv dim env) dim C :=
  specTriple_nparHBody_of_block_loopWires b de F genv aenv _ _ _ hbind hA hE dim env
    (fun k => by simp only [eval_add, eval_var_base, eval_var_n])
    (fun k => by simp only [eval_add, eval_mul, lit_eval, eval_var_base, eval_var_n])
    (fun k => by simp only [eval_add, eval_mul, lit_eval, eval_var_base, eval_var_n])
    hn (by omega)
    (by
      have h := loopWires_canonical dim ((GExpr.var "n").eval env aenv)
        ((GExpr.var "base").eval env aenv) hroom
      simp only [eval_add, eval_mul, lit_eval]
      exact h)

/-- ★★★★ **THE ROW OF `nparH` AT THE CANONICAL PLACEMENT, AT ONE ADMITTED POINT WITH ROOM.**
`hpre` is the parsed `requires` at `(dim, env)`; `hroom` is the room bound AT THAT POINT.
⚠ `hroom` now FOLLOWS from `hpre` (`nparH_room_of_pre`, §3) — it did not before the 2026-09-03
source correction.  §5 is this theorem with `hroom` discharged. -/
theorem nparH_specTriple_canonical_of_room (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (hpre : nparH.pre de F (ctxOfEnv dim env))
    (hroom : (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim) :
    ∃ C : BaseCom dim,
      ppmDenote genv 8 aenv dim
        (GExpr.add (.var "base") (.var "n"))
        (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
        (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
        env nparHBodyP = some C
        ∧ specTriple nparH de F (ctxOfEnv dim env) dim C :=
  specTriple_nparHBody_canonical_of_block_room nparH de F genv aenv nparH_binders_pin rfl rfl
    dim env (nparH_pre_reads de F dim env aenv hpre).1 hroom

/-! ## §2 THE NON-VACUITY WITNESS -/

/-- ★★★ **THE ROW HOLDS AT `dim = 14`, `n = 1`, `base = 0`** — a point the parsed `requires`
admits (`nparH_pre_of_bounds`: `0 + 10 + 2 ≤ 14`) AND where the canonical loop fits
(`0 + 13 + 1 ≤ 14`).  The two evaluations of `n` and `base` are `rfl`. -/
theorem nparH_canonical_row_holds_at_dim14 (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) :
    ∃ C : BaseCom 14,
      ppmDenote genv 8 aenv 14
        (GExpr.add (.var "base") (.var "n"))
        (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
        (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
        [("n", 1), ("base", 0)] nparHBodyP = some C
        ∧ specTriple nparH de F (ctxOfEnv 14 [("n", 1), ("base", 0)]) 14 C := by
  refine nparH_specTriple_canonical_of_room de F genv aenv 14 [("n", 1), ("base", 0)]
    (nparH_pre_of_bounds de F 14 1 0 (by omega) (by omega) (by omega)) ?_
  have hb : (GExpr.var "base").eval [("n", 1), ("base", 0)] aenv = 0 := rfl
  have hn : (GExpr.var "n").eval [("n", 1), ("base", 0)] aenv = 1 := rfl
  rw [hb, hn]

/-! ## §3 ★★★★ THE `requires` DELIVERS THE LOOP'S WIRE DISCIPLINE — AT EVERY ADMITTED POINT

⚠⚠ **THESE TWO THEOREMS WERE THEIR OWN NEGATIONS UNTIL 2026-09-03.**  While the artifact's third
`requires` conjunct read `base + 10·n + 2 ≤ dim`, both were FALSE — this file carried
`nparH_room_forall_is_unsat` and `nparH_placement_forall_is_unsat` instead, and the row could only
be stated POINTWISE (§1).  The source line was corrected and the artifacts regenerated; the
arithmetic that convicted the old bound is `loopWires_12_1_is_false`, kept below. -/

/-- ★★★★ **THE ROOM BOUND HOLDS AT EVERY ADMITTED POINT** — it IS the third parsed conjunct
(`NparHSpecReads.nparH_requires_bounds_band`). -/
theorem nparH_room_of_pre (de : DefEnv) (F : Nat) (aenv : ArrEnv) :
    ∀ (dim : Nat) (env : VarEnv), nparH.pre de F (ctxOfEnv dim env) →
      (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim :=
  nparH_requires_bounds_band de F aenv

/-- A `LoopWires` at one trip needs fourteen pairwise-distinct wires below `dim`; below `12`
there are none (pigeonhole: a `Nodup` sublist of `range 12` has length `≤ 12`). -/
theorem loopWires_12_1_is_false (Q : Nat → Nat) (M : Nat) (A R : Nat → Nat → Nat)
    (H : LoopWires 12 1 Q M A R) : False := by
  have hnd := H.nd 0 (by omega)
  have hlt := H.lt 0 (by omega)
  have hsub : hCellWires Q M A R 0 ⊆ List.range 12 :=
    fun w hw => List.mem_range.2 (hlt w hw)
  have hlen := (List.subperm_of_subset hnd hsub).length_le
  simp [hCellWires, hCellPriv] at hlen

/-- ★★★★★ **THE CANONICAL PLACEMENT FITS AT EVERY ADMITTED POINT.**  The `requires` gives the
room bound (`nparH_room_of_pre`) and `loopWires_canonical` turns it into the loop's full wire
discipline.  ⚠ This is the theorem whose NEGATION this file used to carry: under the artifact's
old `10·n + 2` bound the point `dim = 12, n = 1, base = 0` was admitted and no placement fitted
(`loopWires_12_1_is_false`). -/
theorem nparH_loopWires_of_pre (de : DefEnv) (F : Nat) (aenv : ArrEnv) :
    ∀ (dim : Nat) (env : VarEnv), nparH.pre de F (ctxOfEnv dim env) →
      LoopWires dim ((GExpr.var "n").eval env aenv)
        (fun i => (GExpr.var "base").eval env aenv + i)
        ((GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv)
        (fun i j => (GExpr.var "base").eval env aenv + (GExpr.var "n").eval env aenv + 3 * i + j)
        (fun i m => (GExpr.var "base").eval env aenv
          + 4 * (GExpr.var "n").eval env aenv + 9 * i + m) :=
  fun dim env hpre =>
    loopWires_canonical dim _ _ (nparH_room_of_pre de F aenv dim env hpre)

/-- ★★★ **AND THE CANONICAL PLACEMENT REALLY NEEDS THE ROOM** — the converse of
`loopWires_canonical` at `0 < n`: trip `0`'s wire list contains the ladder wire `base + 13·n`
(`hCellWires` is `Q i :: M :: …`), and `LoopWires.lt` puts every trip's wire below `dim`.  So the
room bound of §1's canonical instances is not an artefact of how the placement was written. -/
theorem room_of_loopWires_canonical (dim n base : Nat) (hn : 0 < n)
    (H : LoopWires dim n (fun i => base + i) (base + 13 * n)
      (fun i j => base + n + 3 * i + j) (fun i m => base + 4 * n + 9 * i + m)) :
    base + 13 * n + 1 ≤ dim :=
  H.lt 0 hn (base + 13 * n) (by simp [hCellWires])

/-! ## §4 ★★★★ THE RAIL FOR A BLOCK WHOSE `requires` BOUNDS THE BAND -/

/-- ★★★★ **`ppmSpecSat` AT THE CANONICAL PLACEMENT, FOR ANY BLOCK WHOSE `requires` YIELDS
`0 < n` AND THE ROOM BOUND AT EVERY ADMITTED POINT.**  `b` shares `nparH`'s binders (none),
`assumes` and `ensures`; `hpre` is the one property of `b.requires` the row needs.  ★ SINCE THE
2026-09-03 SOURCE CORRECTION THIS APPLIES TO `nparH` ITSELF — `nparH_ppmSpecSat_canonical` (§5) is
that one line.  It is stated for a general `b` because the correction was made by editing the
artifact, and a rail that only ever fits one block is a proof about a file, not about a shape. -/
theorem ppmSpecSat_nparHBody_of_block_room (b : SpecBlock) (de : DefEnv) (F : Nat)
    (genv : PPMGadgetEnv) (aenv : ArrEnv)
    (hbind : b.binders = []) (hA : b.assumes = nparH.assumes) (hE : b.ensures = nparH.ensures)
    (hpre : ∀ (dim : Nat) (env : VarEnv), b.pre de F (ctxOfEnv dim env) →
      0 < (GExpr.var "n").eval env aenv
        ∧ (GExpr.var "base").eval env aenv + 13 * (GExpr.var "n").eval env aenv + 1 ≤ dim) :
    ppmSpecSat b de F genv 8 aenv
      (GExpr.add (.var "base") (.var "n"))
      (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
      (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
      nparHBodyP := by
  intro dim env hb
  obtain ⟨hn, hroom⟩ := hpre dim env hb
  exact specTriple_nparHBody_canonical_of_block_room b de F genv aenv hbind hA hE dim env hn hroom

/-! ⚠ **`nparHRoomed` IS GONE.**  Until 2026-09-03 this section carried a hand-built block —
`nparH` with `13*n + 1` in place of `10*n + 2` — as a DRY RUN for the correction, together with
`nparHRoomed_ppmSpecSat_holds`, `nparHRoomed_is_satisfiable` and `nparHRoomed_ne_nparH`.  The
correction was made in the source (`01_primer.prog:61`) and the artifacts regenerated, so the
parse IS that block: the dry run became §5's row of the artifact itself and the hand-built copy
was deleted rather than left beside it, which is the repo's rule — the obligation of record is
the parse, and a Lean transcription of it standing alongside is a second, unchecked artifact. -/

/-! ## §5 ★★★★★★ THE ROW OF THE ARTIFACT — `ppmSpecSat`, UNCONDITIONALLY

⚠⚠ **THIS SECTION USED TO PROVE THE OPPOSITE.**  Until 2026-09-03 it carried
`nparH_ppmSpecSat_canonical_is_false`: at `dim = 12, n = 1, base = 0` the artifact's own
`requires` (`base + 10·n + 2 ≤ dim`) admitted the point, the compiled loop's ninth record wire
landed on wire `12 ≥ dim`, `meas` off-device made the channel the ZERO channel, and no state
satisfied the `ensures` — while the `.prog` row exhibited one of trace `1`.  The proof went by
TRACE, never opening a ket.

★ THE FIX WAS IN THE SOURCE, AND THE ROW THEN CLOSED IN ONE LINE, exactly as §4 predicted:
`01_primer.prog:61` now reads `base + 13*n + 1 ≤ dim`; `qppmc progc --write` regenerated
`01_primer.qppm:530` and `10_DJ.qppm:598` (one line each, `20 byte-identical, 0 differ`); the
falsity theorem was deleted because its subject — that parse — no longer exists.  What survives
is the arithmetic (`loopWires_12_1_is_false`) and the census in `NparHSpecReads`. -/

/-- ★★★★★★ **`10_DJ.qppm`'s AND `01_primer.qppm`'s `nparH` GADGET SATISFIES ITS PARSED SPEC.**

`ppmSpecSat nparH` at the canonical placement — ancillas at `base + n`, records at `base + 4·n`,
the shared ladder wire at `base + 13·n` — with NO hypothesis at all: the parsed `requires`
delivers `0 < n` and the room bound at every point it admits (`nparH_pre_reads`), the room bound
delivers the loop's wire discipline (`loopWires_canonical`), and §1's pointwise row does the rest
by citing the `.prog` row (`nparH_prog_row`) through the junk-forgetting transport.

★ NO BRANCH OF THE `2^(9n)` MEASUREMENT OUTCOMES IS EVER NAMED: the cell was proved once, the
loop folded once, the junk forgotten once, and the state comes from the `.prog` proof. -/
theorem nparH_ppmSpecSat_canonical (de : DefEnv) (F : Nat) (genv : PPMGadgetEnv)
    (aenv : ArrEnv) :
    ppmSpecSat nparH de F genv 8 aenv
      (GExpr.add (.var "base") (.var "n"))
      (GExpr.add (.var "base") (GExpr.mul (.lit 4) (.var "n")))
      (GExpr.add (.var "base") (GExpr.mul (.lit 13) (.var "n")))
      nparHBodyP :=
  ppmSpecSat_nparHBody_of_block_room nparH de F genv aenv nparH_binders_pin rfl rfl
    (fun dim env h =>
      ⟨(nparH_pre_reads de F dim env aenv h).1, nparH_room_of_pre de F aenv dim env h⟩)

/-- ★★★ **AND THE ROW IS NOT VACUOUS** — the `requires` is inhabited (`dim = 14, n = 1, base = 0`),
so `nparH_ppmSpecSat_canonical` is a statement about points that exist. -/
theorem nparH_ppmSpecSat_canonical_is_nonvacuous (de : DefEnv) (F : Nat) :
    ppmSpecSat_nonvacuous nparH de F :=
  nparH_is_satisfiable de F

/-! ## §6 AXIOMS -/

#print axioms nparH_specTriple_of_loopWires
#print axioms nparH_loopWires_of_pre
#print axioms nparH_ppmSpecSat_canonical

end FormalRV.Examples.Primer.NparHPPMSpecSat
