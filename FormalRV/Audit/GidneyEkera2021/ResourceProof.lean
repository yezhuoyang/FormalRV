/-
  FormalRV.Audit.GidneyEkera2021.ResourceProof — ★★★★★ **GE2021's `resource` COLUMN, GADGET BY
  GADGET, AND THE PAPER'S OWN ESTIMATOR AS THE OBLIGATION.**

  ⚠ REBUILD MARKER 2026-08-25/b: a `.prog` edit does NOT invalidate this olean (lake does not track
  `.prog`, and `touch` does not help — it hashes content).  After editing `60_GE2021.prog`, change
  THIS file or every constant below silently keeps the OLD parse.

  ## ★★★ WHAT THIS FILE IS

  The first resource columns proved for `60_GE2021.prog`, on the canonical path and nothing else —
  `FormalRV/Audit/CainXu2026/ResourceProof.lean` is the template and every lemma shape here is one
  of its two:

    `specCostOK <parsedReq> geDefs 64 <ctx> <cost>`         -- the parsed block HOLDS of a cost
    `SpecCost env aenv <the elaborated CALL> <parsedReq> …` -- …AND the circuit PRICES to it

  ⚠⚠ THE `∃` INSIDE `SpecCost` IS LOAD-BEARING: `Circ.cost?` is `none` on any surviving `.call`, so
  a `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE.  §5 checks that
  refusal on this file's own subject terms rather than asserting it.

  ## ★★ NOTHING IS RE-DERIVED

  `SpecCost.intro` and `Grover.cost_unrollAsc_const` are the whole calculus, and they mention no
  lane.  This file contributes no cost walk, no loop rule and no leaf cost.

  ## ⚠⚠ WHICH KEYS ARE ACTUALLY PROVED — SAID BEFORE ANY NUMBER IS QUOTED

  `specCostOK` constrains **five** keys (`toffoli t clifford rot meas`); `depth`, `width`, `ops`,
  `qubits` read as `True`, which is why the `rcases` chains below end in `trivial`s.  **This file
  does NOT prove the depth, width, ops or qubit columns of anything.**  `depth` would need
  `specLayeringOK` (`MeasAdderParsed.ma_R_depth_parsed_holds` is the worked example); the other
  three have no checker in the tree.

  ★ THE BLOCKS DO NOT ALL DECLARE THE SAME KEYS, and the chains differ accordingly — measured off
  the artifact, not assumed: `hadamards` and `holdCtrl` declare 9, `copyWindowTo` 8,
  `gExpAllMeasure` 6.  A uniform nine-long chain would simply not have closed.

  ## ★ THE LEAF COSTS ARE QUOTED, NOT INVENTED

  `xCtrlCost 0 = xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` and
  `Circ.costN? 0 … (.measure _ _) = some { meas := 1 }` (`QParam/GateLang.lean:2007`).  A body of
  `n` `H`s therefore costs `{ cliff := n }`, which is what the shipped `resource` line already
  said — the spec was not adjusted to fit a proof.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding
import FormalRV.QParamSpec.QParamEval
import FormalRV.QParamSpec.QParamCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §1 THE FILE, BOUND — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

qparmspec_def geTopReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Ideal"
qparmspec_def geHadamardsReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "hadamards"
qparmspec_def geHoldCtrlReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "holdCtrl"
qparmspec_def geCopyWindowReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "copyWindowTo"
qparmspec_def geExpMeasReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gExpAllMeasure"
qparmspec_def geRunwayAddReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gRunwayAdd"
qparmspec_def geReadoutReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "readout"
qparmspec_def gePPReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "powerProduct"
qparmspec_def geMPFReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "maskedPhaseFlips"
qparmspec_def geMulReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "mulInPlaceConst"
qparmspec_def geMulLowReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "mulFromLowConst"
qparmspec_def geCosetReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "cosetPrepFromZero"
qparmspec_def geQROMReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "unaryQROMSegCoh"
qparmspec_def geIQFTReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gIdealIQFT"
qparmspec_def geUnlookReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Unlookup"
qparmspec_def geLaRunwayReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gLaRunwayAt"
qparmspec_def geLaRwAtReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gLaRwAtLoaded"
qparmspec_def geMulAddReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gMultiplyAddRwLoaded"
qparmspec_def geModExpReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gModExpIdealLoaded"

/-- ★ The shape of the file, pinned, so a drifting `.prog` moves this line rather than leaving the
constants above silently rebound. -/
theorem geGadgets_count : geGadgets.length = 35 := rfl

/-- ★ …and the program block is bound to the unit it NAMES.  `ge2021Ideal` is the COHERENT-QFT
program; the semi-classical one was deleted on purpose (see the `.prog`'s own §COHERENT note), so
there is exactly one program in this file and this line says which. -/
theorem geTopReq_names_its_unit : geTopReq.unit = "ge2021Ideal" := rfl

/-! ## §2 THE CONTEXT

⚠ Built from the PROGRAM's block, as every lane does, because `ctxOf` reads the `q:` width off the
block it is given.  ★ Sound for the gadget columns below for a reason worth stating: `ctxOf` sets
`rbase` to that width and `gadget-slot-base-is-added-twice-by-the-spec-reader` records that this is
WRONG for a gadget that owns records — but `specCostOK` never reads `rbase`, only
`SExpr.evalF … v` against a `Cost` field.  ⚠ **Do not reuse this context for a `specTriple`**,
where the `Space.c` band IS read and the `rbase` defect is live. -/
noncomputable def geCtx (dim n : Nat) : Ctx :=
  ctxOf geTopReq dim [("n", n)]

theorem geCtx_vars (dim n : Nat) :
    (geCtx dim n).vars = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ))] := rfl

theorem look_n (dim n : Nat) : (geCtx dim n).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtx_vars]

/-- The `copyWindowTo` context.  ⚠ Its size name is `w`, not `n` — a block's `resource` line reads
its OWN parameter names, so a shared one-name context would have silently evaluated to `0`
(`specFreeName` vacuity). -/
noncomputable def geCtxW (dim w : Nat) : Ctx :=
  ctxOf geTopReq dim [("w", w)]

theorem geCtxW_vars (dim w : Nat) :
    (geCtxW dim w).vars = [("dim", ((dim : ℕ) : ℂ)), ("w", ((w : ℕ) : ℂ))] := rfl

theorem look_w (dim w : Nat) : (geCtxW dim w).lookupVar "w" = ((w : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxW_vars]

/-- The two-name context `gExpAllMeasure` needs (`numMults`, `wExp`). -/
noncomputable def geCtx2 (dim nm we : Nat) : Ctx :=
  ctxOf geTopReq dim [("numMults", nm), ("wExp", we)]

theorem geCtx2_vars (dim nm we : Nat) :
    (geCtx2 dim nm we).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("numMults", ((nm : ℕ) : ℂ)), ("wExp", ((we : ℕ) : ℂ))] := rfl

theorem look_numMults (dim nm we : Nat) :
    (geCtx2 dim nm we).lookupVar "numMults" = ((nm : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtx2_vars]

theorem look_wExp (dim nm we : Nat) :
    (geCtx2 dim nm we).lookupVar "wExp" = ((we : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtx2_vars]

/-- The three-name context `readout` needs.  ⚠ `readout`'s own `resource` line reads `bits`,
`gSep` and `pieceLen`; a context missing any of them would evaluate that name to `0`
(`specFreeName` vacuity) and the column would be about a different number. -/
noncomputable def geCtxR (dim b g p : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", b), ("gSep", g), ("pieceLen", p)]

theorem geCtxR_vars (dim b g p : Nat) :
    (geCtxR dim b g p).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ))] := rfl

theorem look_bits (dim b g p : Nat) :
    (geCtxR dim b g p).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxR_vars]

theorem look_gSep (dim b g p : Nat) :
    (geCtxR dim b g p).lookupVar "gSep" = ((g : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxR_vars]

theorem look_pieceLen (dim b g p : Nat) :
    (geCtxR dim b g p).lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxR_vars]

/-- The one-name context `powerProduct` needs.  ⚠ Its size name is `k`, and §12 is a reminder of why
each block gets its own: `hadamards` calls the same quantity `n`, and a shared context would have
evaluated `k` to `0` (`specFreeName` vacuity) and proved a column about the constant `0`. -/
noncomputable def geCtxK (dim k : Nat) : Ctx :=
  ctxOf geTopReq dim [("k", k)]

theorem geCtxK_vars (dim k : Nat) :
    (geCtxK dim k).vars = [("dim", ((dim : ℕ) : ℂ)), ("k", ((k : ℕ) : ℂ))] := rfl

theorem look_k (dim k : Nat) : (geCtxK dim k).lookupVar "k" = ((k : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxK_vars]

/-! ## §3 ★★★ THE PARSE PINS

⚠ `rfl` against the PARSE.  Every list here was `#eval`'d off the artifact before it was written
down — an obligation's shape IS the parse, and a hand-written list that merely looks right does not
close by `rfl`.  ★ Note `copyWindowTo` has EIGHT entries and `gExpAllMeasure` SIX: the blocks
declare different key sets, which is exactly the sort of thing a guessed list gets wrong. -/

theorem hadamards_resource_is_the_parse :
    geHadamardsReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "n"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "n"), (ResKey.ops, .var "n")
      , (ResKey.qubits, .var "n") ] := rfl

theorem holdCtrl_resource_is_the_parse :
    geHoldCtrlReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .lit 1), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .lit 1), (ResKey.ops, .lit 1)
      , (ResKey.qubits, .lit 1) ] := rfl

theorem copyWindowTo_resource_is_the_parse :
    geCopyWindowReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .var "w"), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.depth, .lit 1), (ResKey.width, .var "w"), (ResKey.ops, .var "w") ] := rfl

theorem gExpAllMeasure_resource_is_the_parse :
    geExpMeasReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .mul (.mul (.lit 2) (.var "numMults")) (.var "wExp"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .mul (.var "numMults") (.var "wExp"))
      , (ResKey.ops, .mul (.mul (.lit 3) (.var "numMults")) (.var "wExp")) ] := rfl

/-! ## §4 THE COST WITNESSES — read off the FROZEN leaf costs -/

/-- `n` Hadamards: `hCtrlCost 0 = some { cliff := 1 }`. -/
def hadamardsCost (n : Nat) : Cost := { cliff := n }

/-- One `X`: `xCtrlCost 0 = some { cliff := 1 }`. -/
def holdCtrlCost : Cost := { cliff := 1 }

/-- `w` CNOTs: `xCtrlCost 1 = some { cliff := 1 }`. -/
def copyWindowCost (w : Nat) : Cost := { cliff := w }

/-- `M` trips of `measure ; when c[…]: CX ; X`.  `Circ.costN? 0 … (.measure _ _)` is
`some { meas := 1 }` and `.cif` at zero accumulated controls costs its BODY, so each trip is
`{ cliff := 2, meas := 1 }`.  ⚠ The `cif` arm is the load-bearing one: had the cost walk refused a
classically-conditioned body, this column would be `none` rather than wrong. -/
def expMeasCost (M : Nat) : Cost := { cliff := 2 * M, meas := M }

/-! ## §5 ★★★★★ THE SPEC HALF — the parsed `resource` block HOLDS of the cost -/

/-- ★★★★ **`hadamards`'s `resource` COLUMN HOLDS.** -/
theorem hadamards_R_count_parsed (dim n : Nat) :
    specCostOK geHadamardsReq geDefs 64 (geCtx dim n) (hadamardsCost n) := by
  intro key val hmem
  rw [hadamards_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', hadamardsCost])
  · trivial   -- depth  : not constrained by `specCostOK`
  · trivial   -- width  : ditto
  · trivial   -- ops    : ditto
  · trivial   -- qubits : ditto

/-- ★★★ **`holdCtrl`'s `resource` COLUMN HOLDS.**  Every entry is a literal, so this one says only
that a single `X` is one Clifford — but it says it about the ARTIFACT's line, and §6 welds it to the
elaborated call, which is the part that could have been false. -/
theorem holdCtrl_R_count_parsed (dim n : Nat) :
    specCostOK geHoldCtrlReq geDefs 64 (geCtx dim n) holdCtrlCost := by
  intro key val hmem
  rw [holdCtrl_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 1) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', holdCtrlCost])
  · trivial
  · trivial
  · trivial
  · trivial

/-- ★★★ **`copyWindowTo`'s `resource` COLUMN HOLDS.**  ⚠ EIGHT entries — this block declares no
`qubits` key, and the chain length is measured off the parse, not assumed. -/
theorem copyWindowTo_R_count_parsed (dim w : Nat) :
    specCostOK geCopyWindowReq geDefs 64 (geCtxW dim w) (copyWindowCost w) := by
  intro key val hmem
  rw [copyWindowTo_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · exact toI_of_natCast_eq (m := w) (by simp only [evalF_var', look_w, copyWindowCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', copyWindowCost])
  · trivial
  · trivial
  · trivial

/-- ★★★★ **`gExpAllMeasure`'s `resource` COLUMN HOLDS — AND IT IS THE ONE MEASURING COLUMN HERE.**
Two non-trivial keys (`clifford = 2·numMults·wExp`, `meas = numMults·wExp`) over TWO free names, so
unlike the three above it is not a single-variable identity. -/
theorem gExpAllMeasure_R_count_parsed (dim nm we : Nat) :
    specCostOK geExpMeasReq geDefs 64 (geCtx2 dim nm we) (expMeasCost (nm * we)) := by
  intro key val hmem
  rw [gExpAllMeasure_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasCost])
  · refine toI_of_natCast_eq (m := 2 * (nm * we)) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_numMults, look_wExp, expMeasCost]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', expMeasCost])
  · refine toI_of_natCast_eq (m := nm * we) ?_
    simp only [evalF_mul', evalF_var', look_numMults, look_wExp, expMeasCost]
    push_cast; ring
  · trivial   -- ops : not constrained by `specCostOK`

/-! ## §6 ★★★★★★ **THE WELD — THE SUBJECT IS THE ELABORATED CALL, NOT A LOOK-ALIKE**

⚠⚠⚠ **`MeasAdderGadgets.lean` §7 IS A RETRACTION** of exactly the mistake this section avoids: a
genuine `SpecCost` proved for a HAND-BUILT `⨾`-composite and advertised as a gadget's column.  The
refutation turned on FUEL — the fuel triple the hand-built term used cannot arise from any
elaboration of the gadget.

★ So the subject of every `SpecCost` below is literally

    `elabAt geGadgets [] (off + 3) env (Circ.call "<name>" [args] m)`

— the parse of `60_GE2021.prog`, the gadget's own NAME, and `elabAt`'s own call rule.  The body is
reached by `FormalRV.QParam.elab_call_idM` applied to a `*_defines` pin that is `rfl` against the
parse, so a `.prog` edit that changes a loop moves these lines rather than leaving them true about a
stale circuit.

## ★ THE FUEL

`elabAt` spends one unit per peel.  `hadamards` / `copyWindowTo` are two-level
(`call` → `forRange` → leaf), so `off + 3`; `holdCtrl` is one-level (`call` → `X`), so `off + 2`.
`off` stays free, which is what lets these feed `SpecCost.seq` at whatever a caller's peels leave.

⚠ `gExpAllMeasure` needs `off + 6`, and the number is MEASURED, not assumed.  Its loop CELL is
`seq (measure …) (cif … (seq CX X))` — four constructors deep — and `elab_seq`/`elab_cif` are
homomorphisms from fuel `f+1` to fuel `f`, so a cell reached at fuel `f+1` leaves `elabAt f` stuck
at a SYMBOLIC `f` and the per-trip `rfl` does not close.  `call` (1) + `forRange` (1) + cell (4) = 6.
This is `elabat-fuel-must-be-a-numeral` in its composite form. -/

/-! ### §6a THE `*_defines` PINS — `rfl` AGAINST `geGadgets` -/

theorem hadamards_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "hadamards" = some d
      ∧ d.params = ["base", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.H (GExpr.add (.var "base") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem holdCtrl_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "holdCtrl" = some d
      ∧ d.params = ["ctrl"]
      ∧ d.body = Circ.X (.var "ctrl") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `yBase + j*w + i` really does parse LEFT-associated as `(yBase + (j*w)) + i`, and a
hand-written `yBase + (j*w + i)` would not close by `rfl`.  Measured, not guessed. -/
theorem copyWindowTo_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "copyWindowTo" = some d
      ∧ d.params = ["w", "yBase", "j", "addrBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "w")
            (Circ.CX (GExpr.add (GExpr.add (.var "yBase")
                                           (GExpr.mul (.var "j") (.var "w")))
                                (.var "i"))
                     (GExpr.add (.var "addrBase") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ The one MEASURING body proved here.  Its cell is `seq (measure …) (cif … (seq CX X))` — the
`cif` is what makes the Clifford entry `2` per trip rather than `0`. -/
theorem gExpAllMeasure_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gExpAllMeasure" = some d
      ∧ d.params = ["wExp", "expWire", "recBase", "numMults", "cb"]
      ∧ d.body =
          Circ.forRange "g" (.lit 0) (GExpr.mul (.var "numMults") (.var "wExp"))
            (Circ.seq
              (Circ.measure (GExpr.add (.var "expWire") (.var "g"))
                            (GExpr.add (.var "cb") (.var "g")))
              (Circ.cif (GExpr.add (.var "cb") (.var "g"))
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "expWire") (.var "g"))
                           (GExpr.add (.var "recBase") (.var "g")))
                  (Circ.X (GExpr.add (.var "expWire") (.var "g")))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §6b THE PRICING LEMMAS — on the ELABORATED CALL

★ Only the SIZE arguments are constrained.  That is measured content, not laxity: `Circ.costN?`
prices by CONSTRUCTOR and never by wire index, so the placement arguments cannot move the vector.
A hypothesis pinning them would have hidden that. -/

theorem hadamards_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "hadamards" [baseE, nE] m)).costN? 0 lenv aenv
      = some (hadamardsCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := hadamards_defines
  show (elabAt geGadgets aenv (f + 2 + 1) eenv
    (Circ.call "hadamards" [baseE, nE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 2) eenv hfind
        [baseE, nE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.H (GExpr.add (.lit (baseE.eval eenv aenv)) (.var "i"))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, hadamardsCost, Cost.mk.injEq]
  and_intros <;> omega

theorem holdCtrl_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (ctrlE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt geGadgets aenv (f + 2) eenv
        (Circ.call "holdCtrl" [ctrlE] m)).costN? 0 lenv aenv
      = some holdCtrlCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := holdCtrl_defines
  show (elabAt geGadgets aenv (f + 1 + 1) eenv
    (Circ.call "holdCtrl" [ctrlE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 1) eenv hfind [ctrlE] hm,
      hparams, hbody]
  rfl

theorem copyWindowTo_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE yBaseE jE addrBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (wv : Nat)
    (hwE : wE.eval eenv aenv = wv) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "copyWindowTo" [wE, yBaseE, jE, addrBaseE] m)).costN? 0 lenv aenv
      = some (copyWindowCost wv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := copyWindowTo_defines
  show (elabAt geGadgets aenv (f + 2 + 1) eenv
    (Circ.call "copyWindowTo" [wE, yBaseE, jE, addrBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 2) eenv hfind
        [wE, yBaseE, jE, addrBaseE] hm, hparams, hbody, show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (GExpr.add (.lit (yBaseE.eval eenv aenv))
                                       (GExpr.mul (.lit (jE.eval eenv aenv))
                                                  (.lit (wE.eval eenv aenv))))
                            (.var "i"))
                 (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))))
      (wE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hwE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, copyWindowCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★ **THE MEASURING COLUMN, ON THE ELABORATED CALL.**  ⚠ The `(fun k => rfl)` here is doing
more work than in the three loops above: it says the cell `measure ; cif (CX ; X)` prices to
`{ cliff := 2, meas := 1 }` at EVERY trip index, i.e. that neither the record slot `cb + g` nor the
wire `expWire + g` moves the tally.  That is true because `Circ.costN?` reads the constructor, and
it is the reason a per-trip record allocator cannot be checked by a cost column. -/
theorem gExpAllMeasure_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE recBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (M : Nat)
    (hM : numMultsE.eval eenv aenv * wExpE.eval eenv aenv = M) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "gExpAllMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m)).costN? 0
        lenv aenv
      = some (expMeasCost M) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gExpAllMeasure_defines
  show (elabAt geGadgets aenv (f + 5 + 1) eenv
    (Circ.call "gExpAllMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m)).costN? 0
      lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 5) eenv hfind
        [wExpE, expWireE, recBaseE, numMultsE, cbE] hm, hparams, hbody,
      show f + 5 = f + 4 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 4) (("g", (0 : Nat) + k) :: eenv)
        (Circ.seq
          (Circ.measure (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g"))
                        (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "g")))
          (Circ.cif (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "g"))
            (Circ.seq
              (Circ.CX (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g"))
                       (GExpr.add (.lit (recBaseE.eval eenv aenv)) (.var "g")))
              (Circ.X (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "g")))))))
      (numMultsE.eval eenv aenv * wExpE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hM]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 2, meas := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, expMeasCost, Cost.mk.injEq]
  and_intros <;> omega

/-! ### §6c ★★★★★★ THE COLUMNS, WELDED

`SpecCost.intro (hprice) (hblock)` — §6b supplies `hprice` about the ELABORATED CALL, §5 supplies
`hblock` about the PARSED BLOCK, and neither is restated.  `Circ.cost? env aenv c` is
`c.costN? 0 env aenv` by `rfl`, which is why §6b applies directly.

⚠⚠ The `∃` is DISCHARGED, not assumed: `Circ.cost?` is `none` on any surviving `.call`, so a `some`
here says **no `.call` survived the elaboration**.  ⚠ AND THAT IS ALL IT SAYS — it is not a witness
of complete inlining; §7 measures that separately. -/

theorem hadamards_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt geGadgets [] (off + 3) env (Circ.call "hadamards" [baseE, nE] m))
      geHadamardsReq geDefs 64 (geCtx dim n) :=
  Meaning.SpecCost.intro
    (hadamards_elab_cost env env off baseE nE m hm n hnE)
    (hadamards_R_count_parsed dim n)

theorem holdCtrl_R_count_parsed_holds (dim n : Nat) (env : VarEnv) (off : Nat)
    (ctrlE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    SpecCost env []
      (elabAt geGadgets [] (off + 2) env (Circ.call "holdCtrl" [ctrlE] m))
      geHoldCtrlReq geDefs 64 (geCtx dim n) :=
  Meaning.SpecCost.intro
    (holdCtrl_elab_cost env env off ctrlE m hm)
    (holdCtrl_R_count_parsed dim n)

theorem copyWindowTo_R_count_parsed_holds (dim w : Nat) (env : VarEnv) (off : Nat)
    (wE yBaseE jE addrBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hwE : wE.eval env [] = w) :
    SpecCost env []
      (elabAt geGadgets [] (off + 3) env
        (Circ.call "copyWindowTo" [wE, yBaseE, jE, addrBaseE] m))
      geCopyWindowReq geDefs 64 (geCtxW dim w) :=
  Meaning.SpecCost.intro
    (copyWindowTo_elab_cost env env off wE yBaseE jE addrBaseE m hm w hwE)
    (copyWindowTo_R_count_parsed dim w)

theorem gExpAllMeasure_R_count_parsed_holds (dim nm we : Nat) (env : VarEnv) (off : Nat)
    (wExpE expWireE recBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hM : numMultsE.eval env [] * wExpE.eval env [] = nm * we) :
    SpecCost env []
      (elabAt geGadgets [] (off + 6) env
        (Circ.call "gExpAllMeasure" [wExpE, expWireE, recBaseE, numMultsE, cbE] m))
      geExpMeasReq geDefs 64 (geCtx2 dim nm we) :=
  Meaning.SpecCost.intro
    (gExpAllMeasure_elab_cost env env off wExpE expWireE recBaseE numMultsE cbE m hm (nm * we) hM)
    (gExpAllMeasure_R_count_parsed dim nm we)

/-! ### §6d ⚠ ANTI-VACUITY — THE HYPOTHESES HAVE INHABITANTS, AT NONZERO POINTS

Every theorem in §6c is hypothesised on `hm : m.isId = true` plus a size equation.  Had either been
unsatisfiable the columns would be vacuous with the build green
(`unsatisfiable-hypothesis-passes-every-gate`).  The lines below instantiate them at concrete,
NONZERO points, so the welds are known to have inhabitants rather than merely types. -/

theorem hadamards_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt geGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "hadamards" [.lit 7, .var "n"] MapExpr.idM))
      geHadamardsReq geDefs 64 (geCtx 64 5) :=
  hadamards_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 7) (.var "n") MapExpr.idM rfl rfl

theorem holdCtrl_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt geGadgets [] (0 + 2) [("n", 5)] (Circ.call "holdCtrl" [.lit 40] MapExpr.idM))
      geHoldCtrlReq geDefs 64 (geCtx 64 5) :=
  holdCtrl_R_count_parsed_holds 64 5 [("n", 5)] 0 (.lit 40) MapExpr.idM rfl

/-- ⚠ The wire arguments are chosen so `copyWindowTo`'s own `requires` is ADMISSIBLE at this point:
`copySrc(w, yBase, j, i) = yBase + j*w + i` runs over `{5,…,9}` at `yBase = 0, j = 1, w = 5`, and
`copyTgt(addrBase, i) = addrBase + i` over `{40,…,44}` — disjoint, as the precondition demands.
`specCostOK` never reads `requires` and the cost walk is index-blind, so this does not change what
is proved; it stops a reader taking the witness as evidence of a meaningless instantiation. -/
theorem copyWindowTo_column_is_satisfiable :
    SpecCost [("w", 5)] []
      (elabAt geGadgets [] (0 + 3) [("w", 5)]
        (Circ.call "copyWindowTo" [.var "w", .lit 0, .lit 1, .lit 40] MapExpr.idM))
      geCopyWindowReq geDefs 64 (geCtxW 64 5) :=
  copyWindowTo_R_count_parsed_holds 64 5 [("w", 5)] 0 (.var "w") (.lit 0) (.lit 1) (.lit 40)
    MapExpr.idM rfl rfl

theorem gExpAllMeasure_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 6) []
        (Circ.call "gExpAllMeasure" [.lit 3, .lit 0, .lit 50, .lit 4, .lit 16] MapExpr.idM))
      geExpMeasReq geDefs 64 (geCtx2 64 4 3) :=
  gExpAllMeasure_R_count_parsed_holds 64 4 3 [] 0 (.lit 3) (.lit 0) (.lit 50) (.lit 4) (.lit 16)
    MapExpr.idM rfl rfl

/-! ## §7 ⚠⚠ THE NEGATIVE CONTROLS — `Circ.cost?` REALLY DOES REFUSE AN UN-INLINED CALL

★ The header says the `∃` in `SpecCost` is load-bearing because `Circ.cost?` is `none` on a
surviving `.call`.  That is asserted all over the tree; here it is CHECKED, on this file's own
subject terms.  At fuel `0` the elaborator leaves the call standing and the walk refuses — so §6c is
evidence that no `.call` survives, not a consequence of an easy definition. -/

theorem hadamards_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env (Circ.call "hadamards" [.lit 7, .lit 5] MapExpr.idM))
      = none := rfl

theorem copyWindowTo_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "copyWindowTo" [.lit 5, .lit 0, .lit 1, .lit 40] MapExpr.idM))
      = none := rfl

theorem gExpAllMeasure_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "gExpAllMeasure" [.lit 3, .lit 0, .lit 50, .lit 4, .lit 0] MapExpr.idM))
      = none := rfl

/-! ## §8 ⚠⚠⚠ **THE `gRunwayAdd` DEVIATION — AND THE RETRACTION OF HOW IT WAS PREVIOUSLY STATED**

⚠⚠⚠ **THIS SECTION USED TO ASSERT A REFUTATION THAT THE ARTIFACT DOES NOT SUPPORT, AND IS
RETRACTED.**  It read: *"`60_GE2021.prog` §R now carries the PAPER'S OWN ESTIMATOR as the runway
adder's `resource` line — `estimate_costs.py:291`'s `adder_depth = piece_len*2 - 1` … The parsed
line now reads `toffRunwayAdd = pieceCount · (2·pieceLen − 1)` = 10"*, and concluded that the two
halves differ.  **`60_GE2021.prog` has never said that.**  `define toffRelocAdder(n) = 2*n` is
byte-identical in every commit that has ever contained the file (checked `0de05736`, `cfd8a11d`,
`f8fc96b8`, `2b611376`, `1b2f78bd`, HEAD), so

    toffRunwayAdd(8, 4, 3) = pieceCount(8, 4) · toffRelocAdder(3) = 2 · 6 = 12

— which is exactly what `gRunwayAdd_circuit_costs_two_pieceLen_per_piece` pins the CIRCUIT at.  The
two halves AGREE, and §11 below proves the column parametrically.

★★ **AND THE TRIPWIRE THAT WAS SUPPOSED TO CATCH THIS COULD NOT.**  The retracted text said *"if a
later edit quietly restores `2*pieceLen`, this line breaks"* about
`gRunwayAdd_resource_toffoli_is_the_parse` — but that theorem pins only the
`.app "toffRunwayAdd" […]` HEAD, which no edit to the `define` it names can move.  **A PIN ON A CALL
CANNOT WITNESS ITS CALLEE.**  §11a's `toffRelocAdder_lookup` / `cliffRelocAdder_lookup` are the pins
that can, and they are `rfl` against `geDefs`.

## §8a THE MEASUREMENT, ON THE CIRCUIT RAIL

At `bits = 8, gSep = 4, pieceLen = 3, runBase = 0` (so `pieceCount = 2`):

    Circ.cost? [] [] (elabAt geGadgets [] 20 [] (call "gRunwayAdd" [8,4,3,0]))
      = some { t := 84, toff := 12, cliff := 24 }

`12 = pieceCount · 2 · pieceLen`, and the parsed line reads the SAME 12.

## §8b ⚠ THE FAITHFULNESS GAP IS STILL REAL — IT IS JUST NOT AN INTERNAL CONTRADICTION

★ WHAT SURVIVES THE RETRACTION IS THE ATTRIBUTION LADDER, WHICH WAS NEVER ABOUT OUR TWO HALVES: it
is about ours versus the SCRIPT's.  `estimate_costs.py:291` writes `adder_depth = piece_len*2 - 1`
and `:301` uses it as a per-piece Toffoli count; our adder emits `2·pieceLen`.  **Ours is bigger by
one per piece.**  The rungs:

* **wrong section?** No — the formula is cited by SCRIPT LINE NUMBER (`estimate_costs.py:291`,
  `:301`), which cannot be renumbered by a published-vs-arXiv difference.
* **wrong variant?** No.  Both sides are the Cuccaro ripple-carry adder on `pieceLen` bits
  (`main.tex:593` citing \cite{cuccaro2004adder}), which is literally what `relocAdder` builds out
  of `cuccaroMAJ`/`cuccaroUMA`.
* **different cost model?** **PARTLY, AND IT IS WHY THE PAPER CONTRADICTS ITSELF.**  The script's
  variable is named `adder_depth` and is used TWICE — at `:301` as a Toffoli COUNT and at `:308` as
  a reaction-limited DEPTH.  `main.tex:593` asserts the two are equal (*"a Toffoli count and
  measurement depth of 2n"*), and the script then writes `2n − 1`.  The `−1` is the last Toffoli of
  the chain, which contributes to the count but not to the reaction-limited depth.
* **our transcription?** **YES — this is the live rung.**  `relocMajChain` runs `pieceLen` trips and
  `relocUmaChainRev` runs `pieceLen` trips, one `CCX` each, so our adder emits `2·pieceLen`
  Toffolis unconditionally.  A mod-2^pieceLen adder whose carry-out is absorbed by the runway needs
  one fewer.  Excess = `+1 per piece`, i.e. `+pieceCount` per lookup addition, **FLAT in n**.

★★ **A FLAT GAP IS A DIFFERENT DIAGNOSIS FROM A DRIFTING ONE, WHICH IS WHY BOTH WERE MEASURED.**
This one is flat: `+pieceCount` per runway addition, i.e. `+2` out of `5333` (0.04 %) at the paper's
RSA-2048 point.  The lookup-addition COUNT gap recorded at `toffLaChain` in the `.prog` is the
drifting one (1.0181 at `pieceCount = 2`, 1.0540 at `pieceCount = 4`) and has a completely different
cause.  A single percentage at a single width would have merged them.

## §8c ⚠⚠ WHY THE LINE IS **NOT** REWRITTEN TO `2*pieceLen − 1` IN THIS PASS — SAID, NOT HIDDEN

The `.prog`'s line transcribes OUR circuit, so §11's column proves SELF-CONSISTENCY and carries no
faithfulness information; that is stated here rather than left for a reader to infer from a green
build.  Making the line faithful is the one-line edit `toffRelocAdder(n) = 2*n - 1`, and it would:

* make §11's column FALSE (which is the point — it would become a real discriminator); and
* move FOUR other `define`s that call `toffRelocAdder` — `toffMulAccConst`, `toffCosetPrep`,
  `toffLookupAdd` and (through it) `toffLaChain` — i.e. a five-column blast radius, three of whose
  columns are not yet proved and so cannot be re-measured against the change.

A resource pass that silently made that edit would be changing four unproved lines under cover of
one proved one.  **REPORTED, NOT BODGED.** -/

/-- ★★★ **WHAT THE CIRCUIT COSTS** — the elaboration of the real parse, by the frozen leaf costs. -/
theorem gRunwayAdd_circuit_costs_two_pieceLen_per_piece :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 [] (Circ.call "gRunwayAdd" [.lit 8, .lit 4, .lit 3, .lit 0]
        MapExpr.idM))
      = some { t := 84, toff := 12, cliff := 24 } := rfl

/-- ★★★ …and the single adder it repeats, so the `+1 per piece` is localised rather than inferred:
`relocAdder` at `n = 3` emits `2n = 6` Toffolis where the script's `adder_depth` is `2n − 1 = 5`. -/
theorem relocAdder_circuit_costs_two_n :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 [] (Circ.call "relocAdder" [.lit 3, .lit 0, .lit 20] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 12 } := rfl

/-- ⚠⚠ **AND THE PARSED LINE NOW DEMANDS 10, NOT 12.**  The `resource` block's `toffoli` entry is
the `.app "toffRunwayAdd" […]` call, so it did not move when §R rewrote the `define`; what moved is
what that call MEANS.  This pin is what makes the refutation reproducible: if a later edit quietly
restores `2*pieceLen`, this line breaks. -/
theorem gRunwayAdd_resource_toffoli_is_the_parse :
    geRunwayAddReq.resource.lookup ResKey.toffoli =
      some (.app "toffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"]) := rfl

/-! ## §9 ★★★★★ `readout` — THE COLUMN THE MISSING DIVISION BRIDGE USED TO BLOCK

⚠ The previous pass recorded `readout` as *"blocked on a missing rail lemma, not on effort"*: its
`meas` entry is `.app "regWidth" [bits, gSep, pieceLen]`, which unfolds through `pieceCount` to
`ceilDiv`, i.e. to `//` inside `SExpr.evalF` — and `QParamEval.lean` had no ℂ→ℕ bridge for integer
division, only `evalF_shr_nat`'s `2^i` special case.  It has one now (`evalF_fdiv_nat`), and this
is the first column through it.

★★ THE TWO SIDES MEET ON A DIVISION THEY COMPUTE DIFFERENTLY, WHICH IS THE POINT.  The CIRCUIT's
loop bound is a `GExpr` and divides in ℕ outright; the SPEC's `meas` entry is an `SExpr` and
divides through `Int.fdiv` in ℂ.  The column is exactly the claim that the two agree, and before
`evalF_fdiv_nat` there was no term in the tree that could say so. -/

/-! ### §9a THE `define` LOOKUPS — `rfl` against `geDefs`, and the unfold rules -/

theorem ceilDiv_lookup :
    geDefs.find? (fun p => p.1 == "ceilDiv")
      = some ("ceilDiv",
              { params := ["x", "y"],
                body := SExpr.fdiv (.sub (.add (.var "x") (.var "y")) (.lit 1)) (.var "y") }) := rfl

theorem pieceCount_lookup :
    geDefs.find? (fun p => p.1 == "pieceCount")
      = some ("pieceCount",
              { params := ["bits", "gSep"],
                body := SExpr.app "ceilDiv" [.var "bits", .var "gSep"] }) := rfl

theorem regWidth_lookup :
    geDefs.find? (fun p => p.1 == "regWidth")
      = some ("regWidth",
              { params := ["bits", "gSep", "pieceLen"],
                body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                  (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1)) }) := rfl

/-- The `.app` arm at a TWO-parameter `define`.  ⚠ `conv_lhs`: a bare `rw` matches the RIGHT-hand
side first (`Corpus/Rail.lean` §3, trap 3). -/
theorem evalF_app2_unfold (nm p1 p2 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p1, p2], body := bd }))
    (F : Nat) (c : Ctx) (A B : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- …and at a THREE-parameter one. -/
theorem evalF_app3_unfold (nm p1 p2 p3 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p1, p2, p3], body := bd }))
    (F : Nat) (c : Ctx) (A B C : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-! ### §9b `regWidth` READS AS `⌈bits/gSep⌉·(2·pieceLen + 1)`

⚠ `hbg : 1 ≤ b + g` IS LOAD-BEARING and cannot be dropped.  `ceilDiv`'s body subtracts `1`, the
evaluator subtracts in ℂ, and `evalF_sub_nat` needs the ℕ subtraction to be exact.  At `b = g = 0`
the two genuinely differ — and `readout`'s own `requires` (`0 < regWidth(…)`) excludes that point,
so this is the precondition being carried, not a new assumption. -/
theorem regWidth_value (dim b g p : Nat) (hbg : 1 ≤ b + g) :
    SExpr.evalF geDefs 64 (geCtxR dim b g p)
        (SExpr.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      = ((((b + g - 1) / g) * (2 * p + 1) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup 63
        (geCtxR dim b g p) (.var "bits") (.var "gSep") (.var "pieceLen")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, look_bits, look_gSep, look_pieceLen]
  -- the substituted context, with the three parameters bound to literal ℕ values
  set c1 : Ctx :=
    { geCtxR dim b g p with
      vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                :: ("pieceLen", ((p : ℕ) : ℂ)) :: (geCtxR dim b g p).vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  -- the right factor is ordinary arithmetic
  have hright : SExpr.evalF geDefs 63 c1 (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1))
      = ((2 * p + 1 : ℕ) : ℂ) :=
    evalF_add_nat geDefs 63 c1 _ _ (2 * p) 1
      (evalF_mul_nat geDefs 63 c1 _ _ 2 p (evalF_lit_any geDefs 63 c1 2)
        (by rw [evalF_var_any]; exact l3))
      (evalF_lit_any geDefs 63 c1 1)
  -- the left factor is the one that needed a division bridge
  have hpc : SExpr.evalF geDefs 63 c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup 62 c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show (62 : Nat) = 61 + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup 61 c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs 61 c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs 61 c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs 61 c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs 61 c3 1))
      (by rw [evalF_var_any]; exact n2)
  exact evalF_mul_nat geDefs 63 c1 _ _ ((b + g - 1) / g) (2 * p + 1) hpc hright

/-! ### §9c THE PARSE PIN, THE COST, AND THE WELD -/

/-- ⚠ NINE entries, and `regWidth` appears in FOUR of them.  `specCostOK` reads only the fifth
(`meas`); `width`, `ops` and `qubits` carry the same expression and are NOT proved by anything
below. -/
theorem readout_resource_is_the_parse :
    geReadoutReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.clifford, .lit 0)
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.depth, .lit 1)
      , (ResKey.width, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.ops, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.qubits, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]) ] := rfl

/-- `R` trips of a bare `measure`.  `Circ.costN? 0 … (.measure _ _) = some { meas := 1 }`, and
nothing else is emitted — `readout` is the one gadget in this file whose cost is PURELY
measurement. -/
def readoutCost (R : Nat) : Cost := { meas := R }

/-- ★★★★ **`readout`'s `resource` COLUMN HOLDS.**  The `meas` entry is the first in this tree to
be evaluated through an integer division. -/
theorem readout_R_count_parsed (dim b g p : Nat) (hbg : 1 ≤ b + g) :
    specCostOK geReadoutReq geDefs 64 (geCtxR dim b g p)
      (readoutCost ((b + g - 1) / g * (2 * p + 1))) := by
  intro key val hmem
  rw [readout_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := (b + g - 1) / g * (2 * p + 1)) (regWidth_value dim b g p hbg)
  · trivial   -- depth  : not constrained by `specCostOK`
  · trivial   -- width  : ditto
  · trivial   -- ops    : ditto
  · trivial   -- qubits : ditto

/-- ⚠ The loop BOUND is a `GExpr` and divides in ℕ; the `resource` entry is an `SExpr` and divides
through `Int.fdiv` in ℂ.  This pin is the circuit half. -/
theorem readout_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "readout" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults", "cb"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0)
            (GExpr.mul
              (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1))
                         (.var "gSep"))
              (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1)))
            (Circ.measure
              (GExpr.add
                (GExpr.add (.var "pBase")
                           (GExpr.mul (GExpr.mod (.var "numMults") (.lit 2))
                                      (GExpr.sub (.var "wBase") (.var "pBase"))))
                (.var "i"))
              (GExpr.add (.var "cb") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ `call` (1) + `forRange` (1) + a bare `measure` (1) — the same three-level shape as
`hadamards`, so `f + 3`. -/
theorem readout_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE pBaseE wBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (b g p : Nat) (hb : bitsE.eval eenv aenv = b) (hg : gSepE.eval eenv aenv = g)
    (hp : pieceLenE.eval eenv aenv = p) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "readout" [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] m)).costN? 0
        lenv aenv
      = some (readoutCost ((b + g - 1) / g * (2 * p + 1))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := readout_defines
  show (elabAt geGadgets aenv (f + 2 + 1) eenv
    (Circ.call "readout" [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] m)).costN? 0
      lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 2) eenv hfind
        [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] hm, hparams, hbody,
      show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  -- ⚠ THE `show` IS NOT DECORATION.  `Circ.substE` leaves the loop BOUND as a `GExpr.subst`
  --   application, and no `simp` set in this file computes it; the `show` discharges it by DEFEQ,
  --   which is also what pins the ℕ division on the circuit side.
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.measure
          (GExpr.add
            (GExpr.add (.lit (pBaseE.eval eenv aenv))
                       (GExpr.mul (GExpr.mod (.lit (numMultsE.eval eenv aenv)) (.lit 2))
                                  (GExpr.sub (.lit (wBaseE.eval eenv aenv))
                                             (.lit (pBaseE.eval eenv aenv)))))
            (.var "i"))
          (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "i"))))
      ((bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv
        * (2 * pieceLenE.eval eenv aenv + 1))).costN? 0 lenv aenv = _
  rw [hb, hg, hp]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { meas := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, readoutCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★ **THE COLUMN, WELDED.** -/
theorem readout_R_count_parsed_holds (dim b g p : Nat) (hbg : 1 ≤ b + g) (env : VarEnv)
    (off : Nat) (bitsE gSepE pieceLenE pBaseE wBaseE numMultsE cbE : GExpr) (m : MapExpr)
    (hm : m.isId = true) (hb : bitsE.eval env [] = b) (hg : gSepE.eval env [] = g)
    (hp : pieceLenE.eval env [] = p) :
    SpecCost env []
      (elabAt geGadgets [] (off + 3) env
        (Circ.call "readout" [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] m))
      geReadoutReq geDefs 64 (geCtxR dim b g p) :=
  Meaning.SpecCost.intro
    (readout_elab_cost env env off bitsE gSepE pieceLenE pBaseE wBaseE numMultsE cbE m hm
      b g p hb hg hp)
    (readout_R_count_parsed dim b g p hbg)

/-- ⚠ ANTI-VACUITY, at a point where the ceiling is a REAL ceiling: `⌈8/4⌉` would be `2` either
way, so `bits = 11, gSep = 4` is used instead — `(11 + 4 − 1)/4 = 3` and `11/4 = 2`, so an
implementation that dropped the `+gSep−1` would give a different number here.  `regWidth = 3·7 =
21`. -/
theorem readout_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 3) []
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 80]
          MapExpr.idM))
      geReadoutReq geDefs 64 (geCtxR 200 11 4 3) :=
  readout_R_count_parsed_holds 200 11 4 3 (by omega) [] 0 (.lit 11) (.lit 4) (.lit 3) (.lit 0)
    (.lit 40) (.lit 2) (.lit 80) MapExpr.idM rfl rfl rfl rfl

/-- ★ …and the value that column asserts, computed on the circuit rail alone. -/
theorem readout_circuit_costs_twenty_one_measurements :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 0]
          MapExpr.idM))
      = some { meas := 21 } := rfl

theorem readout_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 0]
          MapExpr.idM))
      = none := rfl

/-! ## §11 ★★★★★★ `gRunwayAdd` — THE FIRST **COMPOSITE** COLUMN IN THIS FILE

★ FOUR LEVELS OF CALL, AND NOT ONE NEW RULE.  `gRunwayAdd` → `relocAdder` → `relocMajChain` /
`relocUmaChainRev` → `cuccaroMAJ` / `cuccaroUMA`.  The whole descent is
`Grover.cost_call_forRange_const` (three times), `Core.Ledger.elab_ite_any` (twice, for the `k = 0`
head branch), `Grover.cost_seq` (once) and `elab_call_idM` — every one of them already in the tree,
and every one of them already used in exactly this shape by `Audit/CainXu2026/ResourceProof.lean`
§12, whose `.prog` carries the SAME five gadget bodies.  ⚠ The bodies were MEASURED equal, not
assumed: §11b's `*_defines` are `rfl` against `geGadgets`, and had `60_GE2021.prog` drifted from
`Arithmetic/` by so much as an argument order they would not close.

## ⚠ THE FUEL, MEASURED

`cuccaroMAJ` is `call → seq → seq → leaf`, so `f + 4`.  `elab_ite_any` adds one and
`cost_call_forRange_const` adds two, so each chain's call is at `f + 7`; `relocAdder` is
`call → seq → two chains`, so `f + 9`; and `gRunwayAdd`'s own loop adds two more, `f + 11`.
Nothing here is guessed — each `+` is one `elabAt` peel and the numbers are the ones the CainXu lane
already paid for.

## ★★ WHAT MAKES THIS COLUMN DIFFERENT FROM §5's FOUR

Every column before this one had a `resource` line built out of `.lit`s and `.var`s.  `gRunwayAdd`'s
is `.app "toffRunwayAdd" [bits, gSep, pieceLen]`, which unfolds through `pieceCount` to `ceilDiv`,
i.e. through the SAME integer division §9 opened for `readout` — but now MULTIPLIED by a second
`.app`.  §11c does the two-level unfold once, parametrically in the callee's name and its
coefficient, so `toffoli` and `clifford` are two instantiations of one proof rather than two
proofs. -/

/-! ### §11a THE `define` PINS THE OLD TRIPWIRE COULD NOT PROVIDE

⚠⚠ **THESE ARE THE LINES §8 THOUGHT IT HAD.**  A `resource` entry pins the CALL; these pin the
CALLEE.  If a later pass makes the line faithful to `estimate_costs.py:291` (`2n − 1`), THESE break
— and `gRunwayAdd_R_count_parsed` breaks with them, which is what a discriminator is. -/

theorem toffRelocAdder_lookup :
    geDefs.find? (fun p => p.1 == "toffRelocAdder")
      = some ("toffRelocAdder",
              { params := ["n"], body := SExpr.mul (.lit 2) (.var "n") }) := rfl

theorem cliffRelocAdder_lookup :
    geDefs.find? (fun p => p.1 == "cliffRelocAdder")
      = some ("cliffRelocAdder",
              { params := ["n"], body := SExpr.mul (.lit 4) (.var "n") }) := rfl

theorem toffRunwayAdd_lookup :
    geDefs.find? (fun p => p.1 == "toffRunwayAdd")
      = some ("toffRunwayAdd",
              { params := ["bits", "gSep", "pieceLen"],
                body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                  (.app "toffRelocAdder" [.var "pieceLen"]) }) := rfl

theorem cliffRunwayAdd_lookup :
    geDefs.find? (fun p => p.1 == "cliffRunwayAdd")
      = some ("cliffRunwayAdd",
              { params := ["bits", "gSep", "pieceLen"],
                body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                  (.app "cliffRelocAdder" [.var "pieceLen"]) }) := rfl

/-! ### §11b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

⚠ `@ id()` in the source does NOT parse to `MapExpr.idM`; it parses to `MapExpr.gen (.var "#i")`,
whose `isId` is `true`.  Writing `MapExpr.idM` here would not close by `rfl`.  Measured. -/

theorem cuccaroMAJ_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cuccaroMAJ" = some d
      ∧ d.params = ["a", "b", "cin"]
      ∧ d.body =
          Circ.seq (Circ.CX (.var "cin") (.var "b"))
            (Circ.seq (Circ.CX (.var "cin") (.var "a"))
              (Circ.CCX (.var "a") (.var "b") (.var "cin"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cuccaroUMA_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cuccaroUMA" = some d
      ∧ d.params = ["a", "b", "cin"]
      ∧ d.body =
          Circ.seq (Circ.CCX (.var "a") (.var "b") (.var "cin"))
            (Circ.seq (Circ.CX (.var "cin") (.var "a"))
              (Circ.CX (.var "a") (.var "b"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocMajChain_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "relocMajChain" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.ite (GPred.isZero (.var "k"))
              (Circ.call "cuccaroMAJ"
                [GExpr.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cuccaroMAJ"
                [GExpr.sub (GExpr.add (.var "addBase") (.var "k")) (.lit 1),
                 GExpr.add (.var "accBase") (.var "k"),
                 GExpr.add (.var "addBase") (.var "k")]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocUmaChainRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "relocUmaChainRev" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.ite (GPred.isZero (GExpr.sub (GExpr.sub (.var "n") (.lit 1)) (.var "k")))
              (Circ.call "cuccaroUMA"
                [GExpr.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cuccaroUMA"
                [GExpr.sub (GExpr.sub (GExpr.add (.var "addBase") (.var "n")) (.lit 2)) (.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (.var "accBase") (.var "n")) (.lit 1)) (.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (.var "addBase") (.var "n")) (.lit 1)) (.var "k")]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocAdder_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "relocAdder" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "relocMajChain" [.var "n", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.call "relocUmaChainRev" [.var "n", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ THE LOOP BOUND IS THE `ceilDiv` SPELLED OUT INLINE — `(bits + gSep − 1)//gSep` as a `GExpr`,
NOT a call to the `define`.  A `define` in a gadget BODY is refused outright by the parser (§9.3 of
the `.prog`), so the circuit divides in ℕ where the `resource` line divides through `Int.fdiv` in ℂ.
That is the same two-rail division §9 opened for `readout`, and §11e is where the two meet. -/
theorem gRunwayAdd_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gRunwayAdd" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "runBase"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0)
            (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
            (Circ.call "relocAdder"
              [.var "pieceLen",
               GExpr.add (.var "runBase") (GExpr.mul (.var "p") (.var "pieceLen")),
               GExpr.add
                 (GExpr.add (.var "runBase")
                   (GExpr.mul
                     (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1))
                                (.var "gSep"))
                     (.var "pieceLen")))
                 (GExpr.mul (.var "p") (GExpr.add (.var "pieceLen") (.lit 1)))]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §11c THE COST WITNESSES — read off the FROZEN leaf costs

`xCtrlCost 1 = some { cliff := 1 }` (a `CX`) and `Circ.costN? 0 … (.CCX _ _ _) = some { t := 7,
toff := 1 }`, so a Cuccaro block (`CX ; CX ; CCX`) is `{ t := 7, toff := 1, cliff := 2 }` and an
adder is `2n` of them. -/

def majCost : Cost := { t := 7, toff := 1, cliff := 2 }
def umaCost : Cost := { t := 7, toff := 1, cliff := 2 }
def majChainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }
def umaChainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }
def relocAdderCost (n : Nat) : Cost := { t := 14 * n, toff := 2 * n, cliff := 4 * n }

/-- ⚠ Stated as `pc * (14 * pl)` rather than `14 * (pc * pl)` ON PURPOSE: it is literally what
`cost_call_forRange_const` returns (`nv * c.t`), so §11d's last step is `rfl`-shaped rather than a
nonlinear `omega` that would not go through. -/
def runwayAddCost (pc pl : Nat) : Cost :=
  { t := pc * (14 * pl), toff := pc * (2 * pl), cliff := pc * (4 * pl) }

/-! ### §11d THE PRICING LEMMAS — on the ELABORATED CALL, four levels down -/

theorem cuccaroMAJ_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cuccaroMAJ" [aE, bE, cinE] m)).costN? 0 lenv aenv
      = some majCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cuccaroMAJ_defines
  show (elabAt geGadgets aenv (f + 3 + 1) eenv
    (Circ.call "cuccaroMAJ" [aE, bE, cinE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 3) eenv hfind [aE, bE, cinE] hm,
      hparams, hbody]
  rfl

theorem cuccaroUMA_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cuccaroUMA" [aE, bE, cinE] m)).costN? 0 lenv aenv
      = some umaCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cuccaroUMA_defines
  show (elabAt geGadgets aenv (f + 3 + 1) eenv
    (Circ.call "cuccaroUMA" [aE, bE, cinE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 3) eenv hfind [aE, bE, cinE] hm,
      hparams, hbody]
  rfl

/-- ★★ THE `ite` IS WHERE `elab_ite_any` EARNS ITS KEEP.  The head trip (`k = 0`) calls
`cuccaroMAJ` on `(addBase + n, accBase, addBase)` and the rest on `(addBase + k − 1, …)` — DIFFERENT
circuits, so `fun k => rfl` cannot close the cell.  They cost the same, which is exactly the
hypothesis `elab_ite_any` asks for. -/
theorem relocMajChain_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 7) eenv
        (Circ.call "relocMajChain" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (majChainCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocMajChain_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.isZero (.var "k"))
            (Circ.call "cuccaroMAJ"
              [GExpr.add (.lit (addE.eval eenv aenv)) (.lit (nE.eval eenv aenv)),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cuccaroMAJ"
              [GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv)) (.var "k")) (.lit 1),
               GExpr.add (.lit (accE.eval eenv aenv)) (.var "k"),
               GExpr.add (.lit (addE.eval eenv aenv)) (.var "k")]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 5 + 2) eenv
    (Circ.call "relocMajChain" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 5) hfind
    [nE, accE, addE] hm rfl hsub majCost nv (by simpa using hnE)
    (fun k =>
      FormalRV.QParamSpec.Core.Ledger.elab_ite_any
        (Q := fun c => c.costN? 0 lenv aenv = some majCost)
        geGadgets aenv (f + 4) _ _ _ _
        (cuccaroMAJ_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl)
        (cuccaroMAJ_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl))) ?_
  simp only [Option.some_inj, majChainCost, majCost, Cost.mk.injEq]
  and_intros <;> omega

theorem relocUmaChainRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 7) eenv
        (Circ.call "relocUmaChainRev" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (umaChainCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocUmaChainRev_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.isZero
              (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1)) (.var "k")))
            (Circ.call "cuccaroUMA"
              [GExpr.add (.lit (addE.eval eenv aenv)) (.lit (nE.eval eenv aenv)),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cuccaroUMA"
              [GExpr.sub (GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 2)) (.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (.lit (accE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 1)) (.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 1)) (.var "k")]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 5 + 2) eenv
    (Circ.call "relocUmaChainRev" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 5) hfind
    [nE, accE, addE] hm rfl hsub umaCost nv (by simpa using hnE)
    (fun k =>
      FormalRV.QParamSpec.Core.Ledger.elab_ite_any
        (Q := fun c => c.costN? 0 lenv aenv = some umaCost)
        geGadgets aenv (f + 4) _ _ _ _
        (cuccaroUMA_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl)
        (cuccaroUMA_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl))) ?_
  simp only [Option.some_inj, umaChainCost, umaCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ⚠ `Cost.add` does NOT unfold in `simp only` — `Grover.cost_add_eq` is the tree's lemma for it,
and `rot`/`meas` come out as `0 = 0`, which `omega` REFUSES; hence the `first | trivial | omega`. -/
theorem relocAdder_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 9) eenv
        (Circ.call "relocAdder" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (relocAdderCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocAdder_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "relocMajChain"
            [.lit (nE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.call "relocUmaChainRev"
            [.lit (nE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 8 + 1) eenv
    (Circ.call "relocAdder" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 8) eenv hfind [nE, accE, addE] hm, hsub,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (relocMajChain_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa using hnE))
    (relocUmaChainRev_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa using hnE))) ?_
  simp only [Option.some_inj, relocAdderCost, majChainCost, umaChainCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★ **`gRunwayAdd`'s ELABORATED CALL COSTS `pieceCount · relocAdder(pieceLen)`.**

⚠ THE TRIP COUNT IS THE CIRCUIT'S OWN ℕ DIVISION.  `hn` is `(b + g − 1)/g − 0 = pc`, discharged by
the caller with the value it means; nothing here assumes `g ∣ b` or `0 < g`. -/
theorem gRunwayAdd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE runBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (pc pl : Nat)
    (hpc : (bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv = pc)
    (hpl : pieceLenE.eval eenv aenv = pl) :
    (elabAt geGadgets aenv (f + 11) eenv
        (Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, runBaseE] m)).costN? 0 lenv aenv
      = some (runwayAddCost pc pl) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gRunwayAdd_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, gSepE, pieceLenE, runBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                           (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
          (Circ.call "relocAdder"
            [.lit (pieceLenE.eval eenv aenv),
             GExpr.add (.lit (runBaseE.eval eenv aenv))
               (GExpr.mul (.var "p") (.lit (pieceLenE.eval eenv aenv))),
             GExpr.add
               (GExpr.add (.lit (runBaseE.eval eenv aenv))
                 (GExpr.mul
                   (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                                    (.lit (gSepE.eval eenv aenv))) (.lit 1))
                              (.lit (gSepE.eval eenv aenv)))
                   (.lit (pieceLenE.eval eenv aenv))))
               (GExpr.mul (.var "p")
                 (GExpr.add (.lit (pieceLenE.eval eenv aenv)) (.lit 1)))]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 9 + 2) eenv
    (Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, runBaseE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 9) hfind
    [bitsE, gSepE, pieceLenE, runBaseE] hm rfl hsub (relocAdderCost pl) pc
    (by simpa using hpc)
    (fun k =>
      relocAdder_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl pl (by simpa using hpl)))
    ?_
  -- ★ `runwayAddCost` is SPELLED as `pc * (14 * pl)` precisely so this closes structurally; had it
  --   been written `14 * (pc * pl)` the goal would be a NONLINEAR ℕ identity and `omega` refuses
  --   those.  `simp only` leaves nothing, which is the check that the spelling is the right one.
  simp only [Option.some_inj, runwayAddCost, relocAdderCost, Cost.mk.injEq]
  and_intros <;> trivial

/-! ### §11e THE SPEC HALF — a `.app` INSIDE a `.app`, over the division bridge

★★ ONE PROOF, TWO KEYS.  `toffRunwayAdd` and `cliffRunwayAdd` have the SAME body up to the name of
the inner `define` and its coefficient, so the value lemma is parametric in both and the `toffoli`
and `clifford` entries are two instantiations.  Writing it twice would have been two chances to get
the fuel bookkeeping wrong. -/

/-- The `.app` arm at a ONE-parameter `define`.  ⚠ `conv_lhs`: a bare `rw` matches the RIGHT-hand
side first (`Corpus/Rail.lean` §3, trap 3). -/
theorem evalF_app1_unfold (nm p1 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p1], body := bd }))
    (F : Nat) (c : Ctx) (A : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- ★★★★★ **`nm(bits, gSep, pieceLen)` READS AS `⌈bits/gSep⌉ · (coef · pieceLen)`** for the two
`define`s of that shape.

⚠ `hbg : 1 ≤ b + g` IS LOAD-BEARING, exactly as in §9b: `ceilDiv`'s body subtracts `1` and the
evaluator subtracts in ℂ, so the ℕ subtraction has to be exact.  `gRunwayAdd`'s own `requires`
asserts `0 < gSep ∧ 0 < bits`, which is strictly stronger, so this is the precondition being
CARRIED and not a new assumption. -/
theorem runwayAdd_value (dim b g p : Nat) (hbg : 1 ≤ b + g) (nm rn : String) (coef : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "gSep", "pieceLen"],
                    body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                      (.app rn [.var "pieceLen"]) }))
    (hrn : geDefs.find? (fun q => q.1 == rn)
      = some (rn, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") })) :
    SExpr.evalF geDefs 64 (geCtxR dim b g p)
        (SExpr.app nm [.var "bits", .var "gSep", .var "pieceLen"])
      = ((((b + g - 1) / g) * (coef * p) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold nm "bits" "gSep" "pieceLen" _ hlk 63
        (geCtxR dim b g p) (.var "bits") (.var "gSep") (.var "pieceLen")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, look_bits, look_gSep, look_pieceLen]
  set c1 : Ctx :=
    { geCtxR dim b g p with
      vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                :: ("pieceLen", ((p : ℕ) : ℂ)) :: (geCtxR dim b g p).vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  -- the LEFT factor: the same `ceilDiv` descent §9b spends, at the same fuel
  have hpc : SExpr.evalF geDefs 63 c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup 62 c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show (62 : Nat) = 61 + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup 61 c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs 61 c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs 61 c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs 61 c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs 61 c3 1))
      (by rw [evalF_var_any]; exact n2)
  -- the RIGHT factor: one more `.app` level, and it is the one §8's tripwire could not see
  have hrel : SExpr.evalF geDefs 63 c1 (.app rn [.var "pieceLen"])
      = ((coef * p : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app1_unfold rn "n" _ hrn 62 c1 (.var "pieceLen")]
    rw [evalF_var_any, l3]
    set c4 : Ctx := { c1 with vars := ("n", ((p : ℕ) : ℂ)) :: c1.vars } with hc4
    have k1 : c4.lookupVar "n" = ((p : ℕ) : ℂ) := by simp [hc4, Ctx.lookupVar]
    exact evalF_mul_nat geDefs 62 c4 _ _ coef p (evalF_lit_any geDefs 62 c4 coef)
      (by rw [evalF_var_any]; exact k1)
  exact evalF_mul_nat geDefs 63 c1 _ _ ((b + g - 1) / g) (coef * p) hpc hrel

/-! ### §11f THE PARSE PIN, THE COLUMN, AND THE WELD -/

/-- ⚠ SIX entries — `gRunwayAdd` declares no `depth`, `width` or `ops`, and it DOES declare
`qubits`, which `specCostOK` reads as `True`. -/
theorem gRunwayAdd_resource_is_the_parse :
    geRunwayAddReq.resource =
      [ (ResKey.toffoli, .app "toffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford, .app "cliffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]) ] := rfl

/-- ★★★★★ **`gRunwayAdd`'s `resource` COLUMN HOLDS.**  Three non-trivial keys, all three through
the `.app`-inside-`.app` unfold, and the `t` key additionally through the `7·` the line writes
explicitly rather than through a `define`. -/
theorem gRunwayAdd_R_count_parsed (dim b g p : Nat) (hbg : 1 ≤ b + g) :
    specCostOK geRunwayAddReq geDefs 64 (geCtxR dim b g p)
      (runwayAddCost ((b + g - 1) / g) p) := by
  intro key val hmem
  rw [gRunwayAdd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (2 * p)) ?_
    exact runwayAdd_value dim b g p hbg "toffRunwayAdd" "toffRelocAdder" 2
      toffRunwayAdd_lookup toffRelocAdder_lookup
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (14 * p)) ?_
    rw [evalF_mul', evalF_lit',
        runwayAdd_value dim b g p hbg "toffRunwayAdd" "toffRelocAdder" 2
          toffRunwayAdd_lookup toffRelocAdder_lookup]
    push_cast; ring
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (4 * p)) ?_
    exact runwayAdd_value dim b g p hbg "cliffRunwayAdd" "cliffRelocAdder" 4
      cliffRunwayAdd_lookup cliffRelocAdder_lookup
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', runwayAddCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', runwayAddCost])
  · trivial   -- qubits : not constrained by `specCostOK`

/-- ★★★★★★ **THE COLUMN, WELDED.** -/
theorem gRunwayAdd_R_count_parsed_holds (dim b g p : Nat) (hbg : 1 ≤ b + g) (env : VarEnv)
    (off : Nat) (bitsE gSepE pieceLenE runBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hpc : (bitsE.eval env [] + gSepE.eval env [] - 1) / gSepE.eval env [] = (b + g - 1) / g)
    (hpl : pieceLenE.eval env [] = p) :
    SpecCost env []
      (elabAt geGadgets [] (off + 11) env
        (Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, runBaseE] m))
      geRunwayAddReq geDefs 64 (geCtxR dim b g p) :=
  Meaning.SpecCost.intro
    (gRunwayAdd_elab_cost env env off bitsE gSepE pieceLenE runBaseE m hm
      ((b + g - 1) / g) p hpc hpl)
    (gRunwayAdd_R_count_parsed dim b g p hbg)

/-! ### §11g ⚠ ANTI-VACUITY — AT A POINT `gRunwayAdd`'s OWN `requires` ADMITS

`requires 0 < gSep ∧ 0 < bits ∧ 0 < pieceLen ∧ runBase + regWidth(bits,gSep,pieceLen) ≤ dim`.
At `bits = 11, gSep = 4, pieceLen = 3, runBase = 0, dim = 200`: `0 < 4` ✓, `0 < 11` ✓, `0 < 3` ✓,
and `regWidth = ⌈11/4⌉·(2·3+1) = 3·7 = 21`, so `0 + 21 = 21 ≤ 200` ✓.

⚠ `bits = 11` rather than `8` FOR THE SAME REASON §9's witness does: `⌈8/4⌉ = 2 = 8/4` either way,
so a reader could not tell the ceiling from a floor.  `(11+4−1)/4 = 3` while `11/4 = 2`. -/
theorem gRunwayAdd_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 11) []
        (Circ.call "gRunwayAdd" [.lit 11, .lit 4, .lit 3, .lit 0] MapExpr.idM))
      geRunwayAddReq geDefs 64 (geCtxR 200 11 4 3) :=
  gRunwayAdd_R_count_parsed_holds 200 11 4 3 (by omega) [] 0 (.lit 11) (.lit 4) (.lit 3) (.lit 0)
    MapExpr.idM rfl rfl rfl

/-- ★ …and the vector that column asserts, computed on the circuit rail alone: `pieceCount = 3`
pieces of a `pieceLen = 3` adder, so `3 · 2 · 3 = 18` Toffoli and `3 · 4 · 3 = 36` Clifford. -/
theorem gRunwayAdd_circuit_costs_eighteen_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gRunwayAdd" [.lit 11, .lit 4, .lit 3, .lit 0] MapExpr.idM))
      = some { t := 126, toff := 18, cliff := 36 } := rfl

theorem gRunwayAdd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "gRunwayAdd" [.lit 11, .lit 4, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

/-! ## §12 ★★★★★★ `powerProduct` — THE FIRST **NON-CONSTANT CELL** COLUMN IN THIS FILE

⚠⚠ §10.3 RECORDS THIS UNIT AS BLOCKED: *"`powerProduct`'s inner bound is `2^i` … No such rule
exists in the tree."*  **THE RULE EXISTS NOW** — `Grover.cost_unrollAsc_sum` (and its spec-side
twin `SpecCost.unrollAscSum`) were re-derived on 2026-08-24 as the GENERAL form of which
`cost_unrollAsc_const` is the constant instance.  §12 is this lane's first use of it, and it
contributes no induction of its own.

## ★ WHY THE CELL IS NOT CONSTANT, CONCRETELY

    for 1 ≤ i < k:  CX(addrBase+i, ppBase+2^i) ; for 1 ≤ S < 2^i:  CCX(…)

trip `i` runs `2^i − 1` Toffolis, so the cell costs `{ t := 7·(2^i−1), toff := 2^i−1, cliff := 1 }`
— a different vector at every trip.  `cost_unrollAsc_const` demands one vector for all of them and
simply cannot be applied.

## ★★ AND THE ARITHMETIC IS A GEOMETRIC SUM, NOT A MULTIPLICATION

`Σ_{j<k−1} (2^{1+j} − 1) = 2^k − k − 1`, which is exactly `toffPP(k)` as the `.prog` defines it.
`sum_two_pow_sub_one` is the one new arithmetic fact, proved by induction on the range with
`Nat.lt_two_pow_self` supplying the ℕ-subtraction bound — ℕ monus is load-bearing in both
directions here and `omega` needs `k + 1 ≤ 2^k` handed to it.

## ⚠ `1 ≤ k` IS NEEDED BY THE CIRCUIT HALF AND **NOT** BY THE SPEC HALF — MEASURED, NOT ASSUMED

`toffPP_value` below carries NO hypothesis on `k`: `k + 1 ≤ 2^k` holds at `k = 0` too, so the spec
line reads `2^0 − 0 − 1 = 0` there.  The CIRCUIT at `k = 0` costs `{ cliff := 2 }` (the seed `X` and
`CX`, empty loop) while the line says `cliffPP(0) = 1`, so `powerProduct_elab_cost` genuinely needs
`1 ≤ k` — which is `powerProduct`'s own `requires 0 < k`.  The asymmetry is stated because it is the
kind of thing a uniformly-hypothesised pair of lemmas would hide. -/

/-- Σ_{j<m} (2^{1+j} − 1) = 2^{m+1} − m − 2. -/
theorem sum_two_pow_sub_one (m : Nat) :
    ∑ j ∈ Finset.range m, (2 ^ (1 + j) - 1) = 2 ^ (m + 1) - m - 2 := by
  induction m with
  | zero => rfl
  | succ p ih =>
      have hp : p + 2 ≤ 2 ^ (p + 1) := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ (p + 1 + 1) = 2 * 2 ^ (p + 1) := by ring
      have h3 : 2 ^ (1 + p) = 2 ^ (p + 1) := by rw [Nat.add_comm]
      rw [Finset.sum_range_succ, ih, h2, h3]
      omega

theorem powerProduct_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "powerProduct" = some d
      ∧ d.params = ["k", "addrBase", "ppBase"]
      ∧ d.body =
          Circ.seq (Circ.X (.var "ppBase"))
            (Circ.seq (Circ.CX (.var "addrBase") (GExpr.add (.var "ppBase") (.lit 1)))
              (Circ.forRange "i" (.lit 1) (.var "k")
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "addrBase") (.var "i"))
                           (GExpr.add (.var "ppBase")
                             (GExpr.pow (.lit 2) (.var "i"))))
                  (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                    (Circ.CCX (GExpr.add (.var "ppBase") (.var "S"))
                              (GExpr.add (.var "addrBase") (.var "i"))
                              (GExpr.add (GExpr.add (.var "ppBase") (.var "S"))
                                         (GExpr.pow (.lit 2) (.var "i")))))))) :=
  ⟨_, rfl, rfl, rfl⟩

def ppCellCost (j : Nat) : Cost :=
  { t := 7 * (2 ^ (1 + j) - 1), toff := 2 ^ (1 + j) - 1, cliff := 1 }

def powerProductCost (k : Nat) : Cost :=
  { t := 7 * (2 ^ k - k - 1), toff := 2 ^ k - k - 1, cliff := k + 1 }

theorem powerProduct_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE addrBaseE ppBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) (hk : 1 ≤ kv) :
    (elabAt geGadgets aenv (f + 7) eenv
        (Circ.call "powerProduct" [kE, addrBaseE, ppBaseE] m)).costN? 0 lenv aenv
      = some (powerProductCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProduct_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, addrBaseE, ppBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq (Circ.X (.lit (ppBaseE.eval eenv aenv)))
          (Circ.seq (Circ.CX (.lit (addrBaseE.eval eenv aenv))
                             (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.lit 1)))
            (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
              (Circ.seq
                (Circ.CX (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                         (GExpr.add (.lit (ppBaseE.eval eenv aenv))
                           (GExpr.pow (.lit 2) (.var "i"))))
                (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                  (Circ.CCX (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                            (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                            (GExpr.add (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                                       (GExpr.pow (.lit 2) (.var "i")))))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 6 + 1) eenv
    (Circ.call "powerProduct" [kE, addrBaseE, ppBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6) eenv hfind
        [kE, addrBaseE, ppBaseE] hm, hsub,
      show f + 6 = f + 5 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_seq,
      FormalRV.QParam.elab_forRange]
  have hcell : ∀ j, (elabAt geGadgets aenv (f + 3)
      (("i", (GExpr.lit 1).eval eenv aenv + j) :: eenv)
      (Circ.seq
        (Circ.CX (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                 (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
        (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
          (Circ.CCX (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                    (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                    (GExpr.add (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                               (GExpr.pow (.lit 2) (.var "i"))))))).costN? 0 lenv aenv
      = some (ppCellCost j) := by
    intro j
    rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_seq,
        FormalRV.QParam.elab_forRange]
    have hpow : GExpr.eval (("i", GExpr.eval eenv aenv (GExpr.lit 1) + j) :: eenv) aenv
        ((GExpr.lit 2).pow (GExpr.var "i")) = 2 ^ (1 + j) := rfl
    have hone : GExpr.eval (("i", GExpr.eval eenv aenv (GExpr.lit 1) + j) :: eenv) aenv
        (GExpr.lit 1) = 1 := rfl
    rw [hpow, hone]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := { cliff := 1 })
      rfl
      (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0 ({ t := 7, toff := 1 } : Cost)
        (fun s => rfl) _)) ?_
    simp only [Option.some_inj, ppCellCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
    and_intros <;> omega
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := { cliff := 1 }) rfl
    (FormalRV.QParamSpec.Grover.cost_seq (x := { cliff := 1 }) rfl
      (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0 ppCellCost hcell _))) ?_
  have hn : GExpr.eval eenv aenv (GExpr.lit (kE.eval eenv aenv))
      - GExpr.eval eenv aenv (GExpr.lit 1) = kv - 1 := by
    show kE.eval eenv aenv - 1 = kv - 1
    rw [hkE]
  rw [hn]
  have hk1 : kv - 1 + 1 = kv := by omega
  have hA : kv + 1 ≤ 2 ^ kv := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hsum : ∑ j ∈ Finset.range (kv - 1), (2 ^ (1 + j) - 1) = 2 ^ kv - kv - 1 := by
    rw [sum_two_pow_sub_one, hk1]; omega
  have htoff : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).toff = 2 ^ kv - kv - 1 := hsum
  have ht : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).t = 7 * (2 ^ kv - kv - 1) := by
    show ∑ j ∈ Finset.range (kv - 1), 7 * (2 ^ (1 + j) - 1) = _
    rw [← Finset.mul_sum, hsum]
  have hcl : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).cliff = kv - 1 := by
    show ∑ _j ∈ Finset.range (kv - 1), 1 = _
    simp
  have hrot : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).rot = 0 := by
    show ∑ _j ∈ Finset.range (kv - 1), 0 = _
    simp
  have hme : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).meas = 0 := by
    show ∑ _j ∈ Finset.range (kv - 1), 0 = _
    simp
  simp only [Option.some_inj, powerProductCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq, ht, htoff, hcl, hrot, hme]
  and_intros <;> first | trivial | omega

theorem toffPP_lookup :
    geDefs.find? (fun p => p.1 == "toffPP")
      = some ("toffPP",
              { params := ["k"],
                body := SExpr.sub (.sub (.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1) }) := rfl

theorem cliffPP_lookup :
    geDefs.find? (fun p => p.1 == "cliffPP")
      = some ("cliffPP", { params := ["k"], body := SExpr.add (.var "k") (.lit 1) }) := rfl

theorem toffPP_value (dim k : Nat) :
    SExpr.evalF geDefs 64 (geCtxK dim k) (SExpr.app "toffPP" [.var "k"])
      = (((2 ^ k - k - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "toffPP" "k" _ toffPP_lookup 63 (geCtxK dim k) (.var "k")]
  rw [evalF_var_any, look_k]
  set c1 : Ctx := { geCtxK dim k with vars := ("k", ((k : Nat) : ℂ)) :: (geCtxK dim k).vars } with hc1
  have l1 : c1.lookupVar "k" = ((k : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hA : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hpow : SExpr.evalF geDefs 63 c1 (.pow (.lit 2) (.var "k")) = ((2 ^ k : Nat) : ℂ) :=
    evalF_pow_two_var geDefs 63 c1 "k" k l1
  have h1 : SExpr.evalF geDefs 63 c1 (.sub (.pow (.lit 2) (.var "k")) (.var "k"))
      = ((2 ^ k - k : Nat) : ℂ) :=
    evalF_sub_nat geDefs 63 c1 _ _ (2 ^ k) k (by omega) hpow (by rw [evalF_var_any]; exact l1)
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ k - k) 1 (by omega) h1
    (evalF_lit_any geDefs 63 c1 1)

theorem cliffPP_value (dim k : Nat) :
    SExpr.evalF geDefs 64 (geCtxK dim k) (SExpr.app "cliffPP" [.var "k"])
      = (((k + 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup 63 (geCtxK dim k) (.var "k")]
  rw [evalF_var_any, look_k]
  set c1 : Ctx := { geCtxK dim k with vars := ("k", ((k : Nat) : ℂ)) :: (geCtxK dim k).vars } with hc1
  have l1 : c1.lookupVar "k" = ((k : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs 63 c1 _ _ k 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs 63 c1 1)

theorem powerProduct_resource_is_the_parse :
    gePPReq.resource =
      [ (ResKey.toffoli, .app "toffPP" [.var "k"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPP" [.var "k"]))
      , (ResKey.clifford, .app "cliffPP" [.var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem powerProduct_R_count_parsed (dim k : Nat) (hk : 1 ≤ k) :
    specCostOK gePPReq geDefs 64 (geCtxK dim k) (powerProductCost k) := by
  intro key val hmem
  rw [powerProduct_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 ^ k - k - 1) (toffPP_value dim k)
  · refine toI_of_natCast_eq (m := 7 * (2 ^ k - k - 1)) ?_
    rw [evalF_mul', evalF_lit', toffPP_value dim k]
    push_cast; ring
  · exact toI_of_natCast_eq (m := k + 1) (cliffPP_value dim k)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])

theorem powerProduct_R_count_parsed_holds (dim k : Nat) (hk : 1 ≤ k) (env : VarEnv) (off : Nat)
    (kE addrBaseE ppBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hkE : kE.eval env [] = k) :
    SpecCost env []
      (elabAt geGadgets [] (off + 7) env (Circ.call "powerProduct" [kE, addrBaseE, ppBaseE] m))
      gePPReq geDefs 64 (geCtxK dim k) :=
  Meaning.SpecCost.intro
    (powerProduct_elab_cost env env off kE addrBaseE ppBaseE m hm k hkE hk)
    (powerProduct_R_count_parsed dim k hk)

theorem powerProduct_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 7) []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 10] MapExpr.idM))
      gePPReq geDefs 64 (geCtxK 64 4) :=
  powerProduct_R_count_parsed_holds 64 4 (by omega) [] 0 (.lit 4) (.lit 0) (.lit 10)
    MapExpr.idM rfl rfl

theorem powerProduct_circuit_costs_eleven_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 10] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 5 } := rfl

/-! ## §13 ★★★★★★ `maskedPhaseFlips` — THE FIRST **ARRAY**-Σ COLUMN IN THIS LANE

⚠⚠ §10.4 RECORDS THIS UNIT AS BLOCKED: *"`ge2021Unlookup`, `maskedPhaseFlips` and `cliffQROM`'s
entries evaluate a `Σ` over an ARRAY read (`T`/`Tbar`), which needs the `.idx` arm of
`evalF_sum_nat` bridged to `GPred.testBit` on the circuit side — a real gap, not effort."*
**THE BRIDGE IS TWO EXISTING LEMMAS AND A CONTEXT THAT CARRIES `arrs`** — `evalF_idx_any` on the
spec side, `GExpr.eval`'s own `.idx` arm on the circuit side — and the lane that already spends it
is `FormalRV/QParamSpec/LookupParsed.lean` §1/§3, whose shape this section copies. No new rule.

## ⚠⚠ THE CONTEXT IS **NOT** `ctxOf` ALONE, AND THAT IS THE WHOLE DEFECT THIS SECTION AVOIDS

`Binding.ctxOf` builds `vars` only, so `Ctx.arrs` is `[]` and `Ctx.lookupArr` returns the constant
`0` function. A column proved in that context would read every `Tbar[…]` as `0`, collapse the `Σ`,
and assert `clifford = 0` — a SMALLER, FALSE number that no build would flag. `geCtxT` therefore
carries the table, and `maskedPhaseFlips_refutes_a_table_blind_cost` is the check that the `Σ` is
doing work: at any table with a set bit, the all-zero cost is REFUSED by this very column.

## ★★ THE TWO SIDES MEET ON A TABLE THEY READ DIFFERENTLY, WHICH IS THE POINT

The CIRCUIT reads `Tbar` through `ArrEnv = List (String × (ℕ → ℕ))` and branches on
`GPred.testBit`; the SPEC reads it through `Ctx.arrs = List (String × (ℕ → ℂ))` and sums
`bit(e,k) = (e >> k) % 2` in ℂ. The column is exactly the claim that the same table gives the same
number on both rails, and `hT`/`geCtxT_lookupTbar` are the two places the SAME `tb : ℕ → ℕ` enters.

## ⚠ THE FUEL, MEASURED PEEL BY PEEL

`call` (1) + outer `forRange` (1) + inner `forRange` (1) + `ite` (1) + `ctrl` (1) + `Rz` (1) = **6**.
`elab_Rz` needs a successor fuel of its own — at `f + 5` the `Rz` under the `ctrl` is left at a
SYMBOLIC fuel and the per-trip `rfl` does not close. Measured, not assumed.

## ★ THE LEAF COST IS QUOTED

`CZ a b` IS `.ctrl a (.Rz b (.lit 0))` (`QParam/GateLang.lean:483`), and `Circ.costN?` sends a
`.ctrl` to its body at one more control, so the price is `crzCost 0 = { cliff := 3 }`. That is why
the parsed line reads `3*czMasked(…)` and not `czMasked(…)`. ⚠ `GateLang.lean:1722` files a
SEPARATE pre-existing defect against that very constant (`crzCost` charges two rotations for a term
that emits three, so a `CZ` is arguably `{ cliff := 5 }`); this column proves our two halves agree
on `3`, and inherits that filed deviation rather than repairing it. -/


noncomputable def geCtxT (dim kL kH tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("kL", kL), ("kH", kH), ("tOff", tOff)] with
    arrs := [("Tbar", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxT_vars (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("kL", ((kL : ℕ) : ℂ)), ("kH", ((kH : ℕ) : ℂ)),
       ("tOff", ((tOff : ℕ) : ℂ))] := rfl

theorem look_kL (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).lookupVar "kL" = ((kL : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxT_vars]

theorem look_kH (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).lookupVar "kH" = ((kH : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxT_vars]

theorem look_tOff (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxT_vars]

theorem geCtxT_lookupTbar (dim kL kH tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxT dim kL kH tOff tb).lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxT]

/-- ℕ-level bridge: the list sum `evalF_sum_nat` returns is the `Finset` sum the cost walk builds. -/
theorem list_map_sum_range (n : Nat) (g : Nat → Nat) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

def mpfRow (tb : Nat → Nat) (tOff kH mL : Nat) : Nat :=
  ∑ mH ∈ Finset.range (2 ^ kH), (if (tb (tOff + mL)).testBit mH then 1 else 0)

def czMaskedN (kL kH tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ mL ∈ Finset.range (2 ^ kL), mpfRow tb tOff kH mL

def maskedPhaseFlipsCost (kL kH tOff : Nat) (tb : Nat → Nat) : Cost :=
  { cliff := 3 * czMaskedN kL kH tOff tb }

theorem maskedPhaseFlips_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "maskedPhaseFlips" = some d
      ∧ d.params = ["kL", "kH", "ppLow", "ppHigh", "tOff"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.ite
                (GPred.testBit
                  (GExpr.idx "Tbar" (GExpr.add (.var "tOff") (.var "mL"))) (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0)))
                Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem maskedPhaseFlips_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (kL kH tOff : Nat)
    (hkL : kLE.eval eenv aenv = kL) (hkH : kHE.eval eenv aenv = kH)
    (htOff : tOffE.eval eenv aenv = tOff) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE, kHE, ppLowE, ppHighE, tOffE] m)).costN? 0 lenv aenv
      = some (maskedPhaseFlipsCost kL kH tOff tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := maskedPhaseFlips_defines
  have hsub : d.body.substE (d.params.zip
      ([kLE, kHE, ppLowE, ppHighE, tOffE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.lit (kLE.eval eenv aenv)))
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.lit (kHE.eval eenv aenv)))
            (Circ.ite
              (GPred.testBit
                (GExpr.idx "Tbar" (GExpr.add (.lit (tOffE.eval eenv aenv)) (.var "mL")))
                (.var "mH"))
              (Circ.ctrl (GExpr.add (.lit (ppLowE.eval eenv aenv)) (.var "mL"))
                (Circ.Rz (GExpr.add (.lit (ppHighE.eval eenv aenv)) (.var "mH")) (.lit 0)))
              Circ.skip)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 4 + 2) eenv
    (Circ.call "maskedPhaseFlips" [kLE, kHE, ppLowE, ppHighE, tOffE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [kLE, kHE, ppLowE, ppHighE, tOffE] hm rfl hsub
    (fun mL => ({ cliff := 3 * mpfRow tb tOff kH mL } : Cost)) ?cell) ?_
  case cell =>
    intro mL
    rw [show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0
      (fun mH => ({ cliff := if (tb (tOff + mL)).testBit mH then 3 else 0 } : Cost)) ?_ _) ?_
    · intro mH
      rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_ite]
      have hp : (GPred.testBit
            (GExpr.idx "Tbar" (GExpr.add (.lit (tOffE.eval eenv aenv)) (.var "mL")))
            (.var "mH")).eval
          (("mH", (GExpr.lit 0).eval (("mL", (GExpr.lit 0).eval eenv aenv + mL) :: eenv) aenv + mH)
            :: ("mL", (GExpr.lit 0).eval eenv aenv + mL) :: eenv) aenv
          = (tb (tOff + mL)).testBit mH := by
        simp [GPred.eval, GExpr.eval, hT, htOff]
      rw [hp]
      by_cases hb : (tb (tOff + mL)).testBit mH = true
      · rw [if_pos hb, show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_ctrl,
            FormalRV.QParam.elab_Rz]
        simp only [hb, if_true]
        rfl
      · rw [if_neg hb]
        simp only [hb, Bool.false_eq_true, if_false]
        rfl
    · simp only [GExpr.eval, hkH, Nat.sub_zero, Option.some_inj, Cost.mk.injEq, mpfRow]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro mH _
      by_cases hb : (tb (tOff + mL)).testBit mH = true <;> simp [hb]
  · simp only [GExpr.eval, hkL, Nat.sub_zero, Option.some_inj, maskedPhaseFlipsCost, czMaskedN,
      Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [Finset.mul_sum]

/-! ### spec half -/

theorem czMasked_lookup :
    geDefs.find? (fun p => p.1 == "czMasked")
      = some ("czMasked",
              { params := ["kL", "kH", "tOff"],
                body := SExpr.sum "mL" (.pow (.lit 2) (.var "kL"))
                          (.sum "mH" (.pow (.lit 2) (.var "kH"))
                            (.app "bit"
                              [.idx "Tbar" (.add (.var "tOff") (.var "mL")), .var "mH"])) }) := rfl

theorem bit_lookup :
    geDefs.find? (fun p => p.1 == "bit")
      = some ("bit",
              { params := ["e", "k"],
                body := SExpr.mod (.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- `bit(e, k)` at the fuel the inner `Σ` hands it. -/
theorem evalF_bit_call (F : Nat) (c : Ctx) (A B : SExpr) (ev bv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((ev : ℕ) : ℂ))
    (hB : SExpr.evalF geDefs F c B = ((bv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [A, B])
      = ((if ev.testBit bv then 1 else 0 : ℕ) : ℂ) := by
  rw [evalF_app_any geDefs F c "bit" "bit" _ _ bit_lookup]
  refine evalF_bit_any geDefs F _ "e" "k" ev bv ?_ ?_
  · show SExpr.evalF geDefs F c A = _; exact hA
  · show SExpr.evalF geDefs F c B = _; exact hB

theorem czMasked_value (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxT dim kL kH tOff tb)
        (SExpr.app "czMasked" [.var "kL", .var "kH", .var "tOff"])
      = ((czMaskedN kL kH tOff tb : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold "czMasked" "kL" "kH" "tOff" _ czMasked_lookup 63
        (geCtxT dim kL kH tOff tb) (.var "kL") (.var "kH") (.var "tOff")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, look_kL, look_kH, look_tOff]
  set c1 : Ctx :=
    { geCtxT dim kL kH tOff tb with
      vars := ("kL", ((kL : ℕ) : ℂ)) :: ("kH", ((kH : ℕ) : ℂ))
                :: ("tOff", ((tOff : ℕ) : ℂ)) :: (geCtxT dim kL kH tOff tb).vars } with hc1
  have l1 : c1.lookupVar "kL" = ((kL : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "kH" = ((kH : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact geCtxT_lookupTbar dim kL kH tOff tb j
  refine (evalF_sum_nat geDefs 63 c1 "mL" (.pow (.lit 2) (.var "kL")) _ (2 ^ kL)
      (fun mL => mpfRow tb tOff kH mL) ?_ ?_).trans ?_
  · rw [evalF_pow_two_var geDefs 63 c1 "kL" kL l1]
    simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "mL" ((j : ℕ) : ℂ) with hc2
    have m2 : c2.lookupVar "kH" = ((kH : ℕ) : ℂ) := by
      have h : c2.lookupVar "kH" = c1.lookupVar "kH" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l2]
    have m3 : c2.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
      have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l3]
    have mL2 : c2.lookupVar "mL" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have marr : ∀ i, c2.lookupArr "Tbar" i = ((tb i : ℕ) : ℂ) := by
      intro i; rw [hc2]; show c1.lookupArr "Tbar" i = _; exact larr i
    refine (evalF_sum_nat geDefs 63 c2 "mH" (.pow (.lit 2) (.var "kH")) _ (2 ^ kH)
        (fun mH => if (tb (tOff + j)).testBit mH then 1 else 0) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs 63 c2 "kH" kH m2]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro i _
      set c3 : Ctx := c2.withVar "mH" ((i : ℕ) : ℂ) with hc3
      have n3 : c3.lookupVar "mH" = ((i : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have nT : c3.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
        have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, m3]
      have nL : c3.lookupVar "mL" = ((j : ℕ) : ℂ) := by
        have h : c3.lookupVar "mL" = c2.lookupVar "mL" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, mL2]
      have narr : ∀ u, c3.lookupArr "Tbar" u = ((tb u : ℕ) : ℂ) := by
        intro u; rw [hc3]; show c2.lookupArr "Tbar" u = _; exact marr u
      refine evalF_bit_call 62 c3 _ _ (tb (tOff + j)) i ?_ ?_
      · rw [evalF_idx_any]
        have hidx : SExpr.evalF geDefs 62 c3 (.add (.var "tOff") (.var "mL"))
            = ((tOff + j : ℕ) : ℂ) :=
          evalF_add_nat geDefs 62 c3 _ _ tOff j
            (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nL)
        rw [hidx]
        simp only [toN, toI_natCast, Int.toNat_natCast]
        exact narr (tOff + j)
      · rw [evalF_var_any]; exact n3
    · rw [list_map_sum_range]; rfl
  · rw [list_map_sum_range]; rfl

theorem maskedPhaseFlips_resource_is_the_parse :
    geMPFReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .mul (.lit 3) (.app "czMasked" [.var "kL", .var "kH", .var "tOff"]))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem maskedPhaseFlips_R_count_parsed (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    specCostOK geMPFReq geDefs 64 (geCtxT dim kL kH tOff tb)
      (maskedPhaseFlipsCost kL kH tOff tb) := by
  intro key val hmem
  rw [maskedPhaseFlips_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := 3 * czMaskedN kL kH tOff tb) ?_
    rw [evalF_mul', evalF_lit', czMasked_value dim kL kH tOff tb]
    show _ = ((3 * czMaskedN kL kH tOff tb : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])

theorem maskedPhaseFlips_R_count_parsed_holds (dim kL kH tOff : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hkL : kLE.eval env [("Tbar", tb)] = kL) (hkH : kHE.eval env [("Tbar", tb)] = kH)
    (htOff : tOffE.eval env [("Tbar", tb)] = tOff) :
    SpecCost env [("Tbar", tb)]
      (elabAt geGadgets [("Tbar", tb)] (off + 6) env
        (Circ.call "maskedPhaseFlips" [kLE, kHE, ppLowE, ppHighE, tOffE] m))
      geMPFReq geDefs 64 (geCtxT dim kL kH tOff tb) :=
  Meaning.SpecCost.intro
    (maskedPhaseFlips_elab_cost env env off kLE kHE ppLowE ppHighE tOffE m hm tb rfl
      kL kH tOff hkL hkH htOff)
    (maskedPhaseFlips_R_count_parsed dim kL kH tOff tb)

theorem maskedPhaseFlips_column_is_satisfiable :
    SpecCost [] [("Tbar", fun _ => 5)]
      (elabAt geGadgets [("Tbar", fun _ => 5)] (0 + 6) []
        (Circ.call "maskedPhaseFlips" [.lit 2, .lit 2, .lit 0, .lit 4, .lit 0] MapExpr.idM))
      geMPFReq geDefs 64 (geCtxT 64 2 2 0 (fun _ => 5)) :=
  maskedPhaseFlips_R_count_parsed_holds 64 2 2 0 (fun _ => 5) [] 0
    (.lit 2) (.lit 2) (.lit 0) (.lit 4) (.lit 0) MapExpr.idM rfl rfl rfl rfl

theorem maskedPhaseFlips_circuit_costs_twentyfour_clifford :
    Circ.cost? [] [("Tbar", fun _ => 5)]
      (elabAt geGadgets [("Tbar", fun _ => 5)] 20 []
        (Circ.call "maskedPhaseFlips" [.lit 2, .lit 2, .lit 0, .lit 4, .lit 0] MapExpr.idM))
      = some { cliff := 24 } := rfl

theorem maskedPhaseFlips_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("Tbar", fun _ => 5)]
      (elabAt geGadgets [("Tbar", fun _ => 5)] 0 env
        (Circ.call "maskedPhaseFlips" [.lit 2, .lit 2, .lit 0, .lit 4, .lit 0] MapExpr.idM))
      = none := rfl

theorem maskedPhaseFlips_refutes_a_table_blind_cost (dim kL kH tOff : Nat) (tb : Nat → Nat)
    (hnz : czMaskedN kL kH tOff tb ≠ 0) :
    ¬ specCostOK geMPFReq geDefs 64 (geCtxT dim kL kH tOff tb) ({} : Cost) := by
  intro h
  have hgood := maskedPhaseFlips_R_count_parsed dim kL kH tOff tb
  have hmem : (ResKey.clifford,
      (SExpr.mul (.lit 3) (.app "czMasked" [.var "kL", .var "kH", .var "tOff"])))
        ∈ geMPFReq.resource := by
    rw [maskedPhaseFlips_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [maskedPhaseFlipsCost] at h2
  omega


/-! ## §10″ ✅✅ **STATUS, 2026-08-25/c — 19 OF 19.  §10′ AND §10 BELOW ARE SUPERSEDED IN THEIR
COUNTS AND IN EVERY "OPEN"/"BLOCKED" SENTENCE THEY CONTAIN.**

⚠ READ THIS FIRST.  §10′ (below) says "13 of 19 welded, 6 open, and they are one chain"; §10 (below
that) says "ten welded / eight remaining".  **Both are the state of an earlier pass.**  The chain
§10′ names — `ge2021Unlookup` → `gLaRunwayAt` → `gLaRwAtLoaded` → `gMultiplyAddRwLoaded` →
`gModExpIdealLoaded` → `ge2021Ideal` — is CLOSED end to end:

**WELDED — 19 of 19:** `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout` (§9),
`gRunwayAdd` (§11), `powerProduct` (§12), `maskedPhaseFlips` (§13), `mulInPlaceConst` (§14),
`unaryQROMSegCoh` (§15), `mulFromLowConst` (§16), `cosetPrepFromZero` (§17), `gIdealIQFT` (§18),
`ge2021Unlookup` (§19), `gLaRunwayAt` (§20), `gLaRwAtLoaded` (§21), `gMultiplyAddRwLoaded` (§22),
`gModExpIdealLoaded` (§23), `ge2021Ideal` (§24).

**OPEN — none.**  ⚠⚠ But read what "welded" means before quoting the count:

* `specCostOK` constrains **5 of 9** keys.  `toffoli t clifford rot meas` are proved; `depth`,
  `width`, `ops` and `qubits` read as `True` and **nothing in this file proves them** — including
  `ge2021Ideal`'s own `qubits` line.
* Eighteen of the nineteen columns are `∀`-quantified in their gadget's arguments.  §24's SPEC half
  is `∀` in all fourteen parameters and both tables, but its CIRCUIT half is **at one point**
  (`ge2021Ideal_program_prices_at_fortytwo_peels`), because a `program` block has no
  `elab_call_idM` to peel symbolically.  That point is ADMISSIBLE — §24e — which is the property
  CainXu's whole-program weld lacked.
* This file proves the RESOURCE column only.  The `assumes`/`ensures`/`outcomes` halves are
  `SemanticProof.lean`'s business and are NOT touched here. -/

/-! ## §10′ ✅ **STATUS, 2026-08-25/b — §10 BELOW IS SUPERSEDED IN ITS COUNTS**

⚠⚠ AND §10′ IS ITSELF SUPERSEDED BY §10″ ABOVE (2026-08-25/c): the six columns it calls OPEN are
§§19–24 and all six are closed.  Kept for its MEASUREMENTS, which are still accurate; do not quote
its counts.

⚠ READ THIS BEFORE §10.  §10's "ten welded / eight remaining" is the state of the PREVIOUS pass.
This pass added §16 (`mulFromLowConst`), §17 (`cosetPrepFromZero`, re-closed) and §18
(`gIdealIQFT`), so the true counts are:

**WELDED — 13 of 19:** `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout` (§9),
`gRunwayAdd` (§11), `powerProduct` (§12), `maskedPhaseFlips` (§13), `mulInPlaceConst` (§14),
`unaryQROMSegCoh` (§15), `mulFromLowConst` (§16), `cosetPrepFromZero` (§17), `gIdealIQFT` (§18).

**OPEN — 6, AND THEY ARE ONE CHAIN:** `ge2021Unlookup` → `gLaRunwayAt` → `gLaRwAtLoaded` →
`gMultiplyAddRwLoaded` → `gModExpIdealLoaded` → `ge2021Ideal`.  ★ `gIdealIQFT` was the one
INDEPENDENT remainder and it is closed, so **every open column now has exactly one open dependency
below it, and `ge2021Unlookup` is the only open LEAF.**  ⚠ Naming the gadget the top is blocked on,
as the brief demands: **`ge2021Ideal` is blocked on `gModExpIdealLoaded`, which is blocked on
`gMultiplyAddRwLoaded`, which is blocked on `gLaRwAtLoaded`, which is blocked on `gLaRunwayAt`,
which is blocked on `ge2021Unlookup`.**  Nothing in that list is blocked on a RULE.

### ★★ WHAT `ge2021Unlookup` NEEDS — MEASURED OFF THE ARTIFACT ON 2026-08-25, NOT NAMED

Every number below was `#eval`'d off `geGadgets`/`geDefs` this session and is written down so the
next pass does not have to re-measure.

**The body is five calls, right-nested:** `powerProduct(w//2) ⨾ (powerProduct(w − w//2) ⨾
(ge2021UnlookPhaseup ⨾ (powerProductRelease(w//2) ⨾ powerProductRelease(w − w//2))))`.

**`powerProductRelease` — the cell and the Σ.**  `CZ(a, b)` PARSES TO `Circ.ctrl a (Circ.Rz b 0)`,
so its price is `crzCost 0 = { cliff := 3 }` (frozen).  The inner cell is
`H ⨾ (measure ⨾ cif (ctrl-Rz ⨾ X))` = `{ cliff := 5, meas := 1 }` — CONSTANT, so
`cost_unrollAsc_const` suffices and no varying-cell rule is wanted.  Inner trips `2^(k−1−i) − 1`,
outer trips `k`, and `Σ_{i<k} (2^(k−1−i) − 1) = Σ_{j<k}(2^j − 1) = 2^k − k − 1` (reflect, then the
same induction `sum_two_pow_sub_one` already does).  Adding the trailing `k` `CX`s and one `X`
gives `{ cliff := 5·(2^k − k − 1) + k + 1, meas := 2^k − k − 1 }` — **exactly `cliffPPRelease(k)`
and `measPPRelease(k)` as shipped.**

**`ge2021UnlookPhaseup` — the varying cell.**  Cell `H ⨾ (measure ⨾ cif (call maskedPhaseFlips(kL,
kH, ppLow, ppHigh, tOff·(W·2^kL) + i·2^kL) ⨾ X))` = `{ cliff := 2 + 3·czMaskedN kL kH tOffᵢ tb,
meas := 1 }`.  §13's `maskedPhaseFlips_elab_cost` is already stated at TWO environments, so
`cost_call_forRange_sum` instantiates it directly and `costN?_env_congr` is NOT on this path.
Σ over `i < W` gives `{ cliff := 2·W + 3·czUnlookup(W, w, tOff), meas := W }`.

**THE FUEL, COMPUTED FROM THE PARSED BODIES:**
  * `powerProductRelease_elab_cost` at `f + 10` (innermost `Rz` at `f + 1`, six `seq`/`cif`/`ctrl`
    levels, two `forRange`s, one `call`);
  * `ge2021UnlookPhaseup_elab_cost` at `f + 12` (`maskedPhaseFlips` at `f + 6`, then
    `seq`/`cif`/`seq`/`seq`, then `cost_call_forRange_sum`'s `+2`);
  * `ge2021Unlookup_elab_cost` at `f + 16`, with the five sub-calls at
    `powerProduct(f + 7)`, `powerProduct(f + 6)`, `phaseup(f)`, `release(f + 1)`, `release(f + 1)`.

**⚠⚠ ONE HYPOTHESIS IS NEEDED BY ONE HALF ONLY, AND IT IS NOT THE BLOCK'S `requires`.**
`powerProduct_elab_cost` carries `1 ≤ k` for a reason §12 already records: at `k = 0` the CIRCUIT
costs `{ cliff := 2 }` (the seed `X` and `CX`, empty loop) while `cliffPP(0) = 1`.  So
`ge2021Unlookup`'s CIRCUIT half needs `2 ≤ w` (to give both `w//2 ≥ 1` and `w − w//2 ≥ 1`), while
`spec ge2021Unlookup` requires only `0 < w` and its SPEC half holds at every `w`.  **State which
half; do not blur them, and do not narrow the `requires` to match — that would make it
unsatisfiable at `w = 1` while proving nothing.**

**⚠ THE ONE REAL TRANSCRIPTION COST.**  `toffPP_value` and `cliffPP_value` (§12) are stated at
`geCtxK`, a ONE-NAME context, rather than at a generic `Ctx` plus a sub-expression with its ℕ value
as a hypothesis.  `ge2021Unlookup`'s `resource` line reaches them through `toffPhaseup`,
`cliffUnlookup` and `measUnlookup` at the ARGUMENT `halfLo(w)`, not at a bare `.var "k"`, so the
`geCtxK` versions are unusable there and `*_gen` re-derivations are required.  That is the ONLY
reason §19 is not a mechanical copy of §13 + §12, and it is a transcription cost, not a rail hole.
★ The generic shape already exists twice in this file — `cliffCtrlAdd_shape_value` and
`relocAdder_coef_value` are exactly it.

### ✅⚠⚠ THE COSET-PREP FACTOR, **RE-DERIVED FROM A PROVED COST** — IT IS `1.96×`, NOT `53×`

§10.7's second bullet quoted `53×` for hours and then said the figure was "not merely stale, it is
DISPUTED", because the fixing commit's own message said `1.96×` and this lane had derived neither.
**§16 and §17 make the derivation possible for the first time**: `cosetPrepCost` and
`cosetPrepLowCost` are now PROVED to be the two circuits' costs, so the ratio is a fact about
proved quantities rather than about two commit messages.

  * before (`50b5e466`): `2·toffCosetPrep(bits) = 2·(2·(bits·2·bits) + 2·bits) = 4·bits² + 4·bits`
  * after:  `2·toffCosetPrep(bits, cm) = 2·(cm·2·bits + bits·2·bits + 2·bits)`

At `bits = 2048, cm = 38`: `33,562,624` → `17,096,704`, **ratio `1.963105`**.

**⚠⚠ AND THE TWO-PARAMETER SWEEP SETTLES WHAT KIND OF NUMBER IT IS** — the house rule is FLAT =
agreement, DRIFTING = our exponent is wrong, and a one-parameter sweep would have made this look
like neither:
  * sweeping `n` at `cm = 38`: `1024 → 1.927563`, `2048 → 1.963105`, `3072 → 1.975249`,
    `4096 → 1.981378`, `8192 → 1.990645` — **CONVERGES TO 2**;
  * sweeping `cm` at `n = 2048`: `19 → 1.981141`, `38 → 1.963105`, `57 → 1.945394`,
    `76 → 1.928000` — moves `2.7 %` across a `4×` sweep and stays under 2.
**The factor is exactly 2 in the leading term and bounded by 2 everywhere.**  ★ WHERE `53` CAME
FROM: `bits/cm = 2048/38 = 53.89` is the ratio of the two LOOP LENGTHS of the FIRST
multiply-accumulate.  Only that loop narrows — after the `accYSwapG` the source register holds
`cst·x mod 2^bits`, which is full width — so the gadget has `2·bits²` of full-width work left and
the whole-gadget factor can never exceed 2 no matter how small `cm` is.  **A ratio of loop lengths
was quoted as a ratio of gadget costs; that is the defect, and `mulFromLowConst_defines` is where
the artifact says only one loop narrows.**

⚠ CONSEQUENCE FOR THE FAITHFULNESS LEDGER: coset preparation is `0.6336 %` of the paper's own
`ec.eh_rsa(2048, 1e-3)` Toffoli total (`2,698,295,529.73`), down from `1.2438 %`.  The paper
EXCLUDES it as negligible (`main.tex:1008`), so the divergence SURVIVES the fix — it is halved, not
removed.  ⚠ §10.7's further claim that this term is "LARGER than the unlookup term the same script
keeps" is from a previous pass and was **NOT re-measured here**; treat it as unverified.

### ⚠ TWO RAIL BRIDGES ARE MISSING, AND THIS PASS COULD NOT ADD THEM

`evalF_min_nat` and a `max (A − 1) 0` bridge belong in `FormalRV/QParamSpec/QParamEval.lean` §5
beside `evalF_add_nat`/`evalF_sub_nat`.  Neither mentions any lane.  §18a states both LOCALLY,
`private`, because this pass owns exactly one file and a sibling agent owns the other paper's
column; adding them to the shared rail behind that agent's back is what the brief forbids.
**Reported rather than done.**  ★ The `max` one is not cosmetic: `evalF_sub_nat` genuinely does not
apply to `max(L − 1, 0)` (at `L = 0` the ℂ side is `−1`), so without it the `rot` key of
`gIdealIQFT` has no route to ℕ at all. -/

/-! ## §10 ⚠⚠ WHAT IS **NOT** DONE, SAID PLAINLY (⚠ COUNTS SUPERSEDED BY §10′ ABOVE)

1. **TEN COLUMNS ARE WELDED; EIGHT OF THE EIGHTEEN `resource` BLOCKS ARE NOT.**  The ten are
   `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout` (§9), `gRunwayAdd` (§11),
   `powerProduct` (§12), `maskedPhaseFlips` (§13), `mulInPlaceConst` (§14) and
   `unaryQROMSegCoh` (§15, 2026-08-25).  ⚠ The eight remaining are named in (5).
   ⚠⚠⚠ **`cosetPrepFromZero` WAS ON THIS LIST AND CAME BACK OFF IT ON 2026-08-25 — SEE §14j.**  It
   was not disproved: its subject CIRCUIT ceased to exist.  Commit `50b5e466` replaced
   `mulInPlaceConst` by `mulFromLowConst` inside `cosetPrepFromZero` (and took the file from 33
   gadgets to 35), and because a `.prog` edit does not invalidate the olean that parses it, FIVE
   `rfl` pins stayed green in the cache while being false against the artifact.  The next edit to
   THIS file — §15's, which had nothing to do with coset prep — forced the re-parse and all five
   failed at once.  ★ **THAT IS THE ARGUMENT FOR PINNING WITH `rfl` AGAINST THE PARSE**: the pins
   are what eventually said it.  ⚠ It is also the argument for the REBUILD MARKER at the top of this
   file, which was not bumped by the commit that moved the artifact.
2. **THE DIVISION RAIL HOLE IS CLOSED, AND IT WAS THE ONE NAMED.**  The previous pass recorded
   `readout` as blocked because its `meas` entry unfolds through `pieceCount` to `ceilDiv`, i.e. to
   `//` inside `SExpr.evalF`, with no ℂ→ℕ bridge for integer division.  `QParamEval.lean` §5 now
   ships `evalF_fdiv_nat` (plus `add`/`sub`/`mul`/`mod`), §9 is the first column through it and §11
   the second (through TWO `.app` levels).  The same lemmas are what `gLaRunwayAt`,
   `gModExpIdealLoaded` and `ge2021Ideal` will need.
3. ✅ **THE NON-CONSTANT-CELL HOLE IS CLOSED TOO, AND THIS SECTION USED TO SAY OTHERWISE.**  It read
   *"`gRunwayAdd`, `unaryQROMSegCoh`, `ge2021Unlookup`, `powerProduct` need a NON-CONSTANT cell
   rule … No such rule exists in the tree."*  `Grover.cost_unrollAsc_sum` and
   `Meaning.SpecCost.unrollAscSum` were re-derived on 2026-08-24 as the general form of the constant
   rule; §12 is this lane's first use.  ⚠ AND `gRunwayAdd` NEVER NEEDED IT — its cell is a constant
   `relocAdder` call and the real blocker was the four-level call descent (§11).  A blocker list
   that groups by SYMPTOM rather than by cause mis-attributes.
4. ✅ **THE ARRAY-Σ HOLE IS CLOSED, AND THIS ITEM USED TO SAY IT WAS "A REAL GAP, NOT EFFORT".**
   It read: *"`ge2021Unlookup`, `maskedPhaseFlips` and `cliffQROM`'s entries evaluate a `Σ` over an
   ARRAY read (`T`/`Tbar`), which needs the `.idx` arm of `evalF_sum_nat` bridged to
   `GPred.testBit` on the circuit side — a real gap, not effort."*  **THERE WAS NO MISSING RULE.**
   `evalF_idx_any` and `GExpr.eval`'s `.idx` arm both already existed, `FormalRV/QParamSpec/LookupParsed.lean`
   already spends exactly this bridge, and what was actually missing was a CONTEXT carrying `arrs`
   — one `def`.  §13 closes `maskedPhaseFlips` through it.  ⚠ RETRACTED, and the lesson is the one
   `a-tally-is-not-a-text` records: a blocker asserted by name is not a blocker measured.
   ⚠⚠ **THIS ITEM USED TO END BY SAYING `unaryQROMSegCoh` WAS STILL BLOCKED — RETRACTED 2026-08-25.**
   It read: *"It is genuinely RECURSIVE, so it is fuel-bounded: a `∀ d` claim at a FIXED fuel is
   FALSE past that fuel, and no loop rule applies because there is no loop."*  Every clause of that
   is true and the verdict drawn from it is not: **THE FUEL DOES NOT HAVE TO BE FIXED.**  §15 states
   the column at `f + 6·d + 14` and proves it by induction on `d` with `f` generalised — the
   induction IS the recursion, and no loop rule is wanted.  The `clifford` key went through §13's
   bridge exactly as this item predicted; what was wrong was the word "blocked".
   ★ THE LESSON IS THE SAME ONE AS THE ARRAY-Σ RETRACTION DIRECTLY ABOVE: a blocker stated as a
   property of the OBJECT ("it is recursive") is not a blocker measured against the RAIL.  Two
   consecutive retractions in one item is a pattern, not an accident.
5. **THE REMAINING EIGHT, AS OF 2026-08-25.**  `ge2021Unlookup`, `gLaRunwayAt`, `gLaRwAtLoaded`,
   `gMultiplyAddRwLoaded`, `gModExpIdealLoaded`, `ge2021Ideal`, `gIdealIQFT`, and
   `cosetPrepFromZero` (re-opened, see (1) and §14j).
   ⚠⚠⚠ **AND NONE OF THE FIRST SEVEN IS A DIVERGENCE — ALL THREE THAT WERE TESTED AGREE EXACTLY.**
   Measured 2026-08-25 with `T[j] = (7j+3) mod 8` and `Tbar[j] = (5j+2) mod 4`, circuit cost against
   `Σ` of the block's own `resource` entries:
   * `ge2021Unlookup` at `(W,w,tOff) = (3,2,0)`: circuit `{t := 0, toff := 0, cliff := 35, meas := 3}`
     against `toffPhaseup(2) = 0`, `measUnlookup(3,2) = 3`,
     `cliffUnlookup(3,2,0) = 2·3 + 2 + 2 + 2 + 2 + 3·7 = 35`.  At `(5,4,1)`:
     `{t := 14, toff := 2, cliff := 92, meas := 7}` against `toffPhaseup(4) = 2`,
     `measUnlookup(5,4) = 7`, `cliffUnlookup(5,4,1) = 10+3+3+8+8+3·20 = 92`.  **BOTH EXACT.**
   * `gLaRunwayAt` at `(w,W,bits,gSep,pieceLen,tOff) = (2,3,4,2,2,0)`: circuit
     `{t := 77, toff := 11, cliff := 76, meas := 6}` against `toffLookupAdd = 3+8+0 = 11`,
     `measLookupAdd = 3+3 = 6`, `cliffLookupAdd = cliffQROM(2,3,0,0) + cliffRunwayAdd(4,2,2) +
     cliffUnlookup(3,2,0) = 25 + 16 + 35 = 76`.  **EXACT.**
   * `gIdealIQFT` — see the note at the end of this item; two widths, both exact.
   So the whole spine is EFFORT, not a rail hole and not a faithfulness gap.  ⚠ Saying that is not
   the same as proving it, and the columns stay OPEN until they are welded.
   ✅ **`mulInPlaceConst` AND `cosetPrepFromZero` CAME OFF THIS LIST ON 2026-08-25** (§14), and the
   reason is worth recording: this item called them "composite", which named the SYMPTOM.  The
   cause was a six-level call descent plus a cell whose cost moves with the trip index through a
   POPCOUNT — two shapes the rail already had (`cost_call_forRange_sum`, `Grover.sum_bitmask`), and
   NO missing rule.  ⚠⚠ Note what did NOT change: item (7)'s `53×` coset-prep divergence is
   UNTOUCHED by this.  The column proves the artifact is INTERNALLY CONSISTENT — its `resource`
   line is exactly what its circuit costs — and says nothing about whether that circuit is the
   PAPER's.  It is not: `mulAccConst` still runs `for 0 ≤ i < bits`.  A green column and a
   faithfulness gap are ORTHOGONAL, and this is the file's clearest instance of that.
   ⚠ **AND FIVE OF THOSE EIGHT ARE BLOCKED ON EACH OTHER, NOT ON A RULE.**  `ge2021Ideal` →
   `gModExpIdealLoaded` → `gMultiplyAddRwLoaded` → `gLaRwAtLoaded` → `gLaRunwayAt` →
   {`unaryQROMSegCoh` ✅ (§15), `gRunwayAdd` ✅ (§11), `ge2021Unlookup`} is ONE chain: every
   composite in it prices as a loop over the next, so the whole spine falls the moment
   `ge2021Unlookup` does — and as of 2026-08-25 `ge2021Unlookup` is the ONLY unproved leaf of it.
   ★ WHAT `ge2021Unlookup` NEEDS, MEASURED RATHER THAN NAMED: three sub-columns, none of them a new
   rule.  `powerProduct` ✅ (§12) twice; `ge2021UnlookPhaseup`, a `for i < W` whose cell is
   `H ; measure ; when(maskedPhaseFlips(…, tOff·(W·2^kL) + i·2^kL) ; X)` — a varying cell whose
   variation is the `tOff` ARGUMENT of an already-proved callee (`cost_call_forRange_sum`, and the
   `2·W` in `cliffUnlookup` is exactly the `H` and the `X`); and `powerProductRelease`, a
   `for i < k: for 1 ≤ S < 2^(k−1−i)` whose cell is `H ; measure ; when(CZ ; X)` at `{cliff := 5,
   meas := 1}` over `Σ_{i<k}(2^(k−1−i) − 1) = 2^k − k − 1 = toffPP(k)` trips — which is why
   `cliffPPRelease(k) = 5·toffPP(k) + k + 1` and `measPPRelease(k) = toffPP(k)` are the lines they
   are.  `gIdealIQFT` is the one INDEPENDENT remainder left.  ⚠ ITS CIRCUIT AND ITS SPEC WERE
   MEASURED TO AGREE ON 2026-08-25 at two widths — `(wExp,expWire,numMults,nA) = (2,0,3,2)` gives
   `{t := 6, cliff := 12, rot := 0}` and `(4,0,2,4)` gives `{t := 12, cliff := 32, rot := 12}`,
   both exactly `Σ_m {tIdealRead, cliffIdealRead, rotIdealRead}` — so it is NOT a divergence.  The
   blocker is SHAPE: its inner loop is `for (m·wExp//nA)·nA ≤ u < m·wExp + i`, a `forRange` whose
   LOWER bound is non-zero AND depends on the outer binder, and whose CELL (`ctrl u: Rz(t, d)`)
   costs `{cliff := 2, t := 2}` at `d = 1` and `{cliff := 2, rot := 2}` at `d ≥ 2`.  Two nested
   varying-cell loops with a case split inside the inner one; `cost_call_forRange_sum` applies at
   each level but the arithmetic reconciliation (a one-hot split of the inner range against
   `Σ_i min(len,1)` and `Σ_i max(len−1,0)`) is the work, and it was not attempted in this pass.
6. **`depth` / `width` / `ops` / `qubits` ARE NOT PROVED BY ANY OF IT** — `specCostOK` reads them as
   `True`.  §11's `gRunwayAdd` declares a `qubits` key and it is a `trivial`.
7. **THE IMPLEMENTATION DEFECTS FOUND ARE RECORDED, NOT FIXED.**  Three, all at the `.prog`, and
   all RE-MEASURED against `Library/1905.09749/source/anc/estimate_costs.py` on 2026-08-24 at
   `ec.eh_rsa(2048, 1e-3)` (`n = 2048`, `runway_sep = 1024`, `deviation_padding = 38`,
   `exp_window = mul_window = 5`, `n_e = 3029`, `toffoli_count = 2,698,295,529.73`) rather than
   quoted from a previous lane:
   * **the `+1 per piece` adder Toffoli** (§8/§8c).  `adder_depth = 2·1062 − 1 = 2123`, ours `2124`;
     per runway addition `4246` vs `4248`.  FLAT: `+pieceCount`.
   * **the `53×` coset-prep control loop.**  `mulAccConst` runs `for 0 ≤ i < bits`, charging `bits`
     controlled adders when only the low `cm` wires are non-|0⟩ — the factor is exactly
     `bits/cm = 2048/38 = 53.89`.  ⚠ NOT fixable in a resource pass: `toffMulAccConst` is SHARED
     with `spec mulInPlaceConst`, where the full-width loop is REQUIRED and correct.  It needs a
     second `cm`-wide gadget and a re-derived `ensures`.  ⚠⚠ AND BOTH SIDES ARE WRONG HERE: the
     paper EXCLUDES coset preparation as negligible (`main.tex:1008`), but at RSA-2048
     `2 · toffCosetPrep(2048) = 2 · (4·2048² + 2·2048) = 33,562,624` is **1.244 %** of the paper's
     own total — LARGER than the unlookup term the same script keeps.
     ⚠ **RETRACTED DIGITS, 2026-08-25.**  This line read `33,570,816`, which is not what its own
     expression evaluates to: `2·(4·2048² + 2·2048) = 2·16,781,312 = 33,562,624`, an excess of
     exactly `8,192 = 4·2048`.  The CONCLUSION is unchanged — `1.244 %` against `1.24 %` to three
     significant figures — which is precisely why a mistyped absolute is the kind of thing that
     survives a review: the sentence around it stayed true.  Re-derived from `cosetPrepCost`, which
     §14 then proved IS the circuit's cost, rather than re-quoted.
     ✅⚠ **THE ARTIFACT HAS SINCE BEEN CHANGED — AND EVERY NUMBER IN THIS BULLET IS NOW ABOUT A
     CIRCUIT THAT NO LONGER EXISTS.**  Commit `50b5e466` ("coset prep charged `bits` controlled
     adders where `cm` act — and it is 1.96x, NOT 53x") added the second `cm`-wide gadget this
     bullet said was needed: `cosetPrepFromZero` now calls `mulFromLowConst`, which runs
     `mulAccConstLow` over the low `cm` wires before the `accYSwapG` and the full-width
     `mulAccConst`.  RE-MEASURED 2026-08-25 at `(bits, cm, N, Ninv, k) = (3, 2, 5, 5, 1)`: the same
     call now costs `{ t := 252, toff := 36, cliff := 101 }` where it cost
     `{ t := 294, toff := 42, cliff := 115 }`.  ⚠ **THE `53×` FIGURE IS NOT MERELY STALE, IT IS
     DISPUTED**: the fixing commit's own message says the factor was `1.96×`, not `53×`.  This lane
     has NOT re-derived either number against `estimate_costs.py`, and until it does, neither the
     old `1.244 %` nor the new ratio should be quoted as this file's measurement.  ⚠⚠ And the
     `resource` line's own claim about the new circuit is UNPROVED — see §14j.
   * **the drifting lookup-addition COUNT** (`toffLaChain`).  Ours is
     `2·⌈n_e/wExp⌉·⌈reg_len/wMul⌉` with `reg_len = n + pad·pieceCount`; the script merges runways and
     windows `mul_in_bits = n + pad + 2` ONCE (`:168-170`), giving
     `⌈n_e·2·mul_in_bits/(wExp·wMul)⌉`.  Measured: `515,100` vs `505,965`, **ratio 1.018055** at
     `pieceCount = 2`; `1.053986` at `pieceCount = 4`; **`1.001287` at `pieceCount = 1`** — the
     positive control, which isolates the cause as the PER-PIECE padding rather than the nested
     ceiling.  Re-measured 2026-08-25 against the script itself; all three reproduce, and
     `pieceCount = 8` extends the family to **`1.128244`**.
     ✅ **AND THE WIDTH SWEEP THE PREVIOUS PASS NEVER RAN SETTLES WHICH KIND OF DEFECT THIS IS.**
     The house rule is *FLAT across widths = agreement, DRIFTING = OUR exponent is wrong*, and this
     gap DRIFTS across `pieceCount`, which is what made it look like an exponent error.  Holding
     `pieceCount = 2` and sweeping `n` instead (with `n_e ≈ 1.479·n`, `runway_sep = n/2`):
     `n = 1024 → 1.034515`, `2048 → 1.018055`, `3072 → 1.012656`, `4096 → 1.009762`,
     `8192 → 1.004948`.  It CONVERGES TO 1.  **Our exponent is RIGHT.**  The entire residual is the
     ADDITIVE `pad·pieceCount` against the script's `pad + 2` merged once — an `O(1/n)` term — so
     rung 4 (our transcription) and rung 3 (a different cost MODEL) are both excluded and the
     divergence is rung 2, the wrong VARIANT: we pad every piece, the script MERGES RUNWAYS.
     ⚠ That is a claim about which quantity is being counted, not about how it scales.  ⚠ A previous lane recorded that control as `6e−4`; the measured residual is `1.3e−3`,
     twice that, and the remainder is the double-ceiling plus the script's `+2`.
   ⚠⚠ The `toffLaChain` gap must NOT be "fixed" by rewriting `requires`: a previous lane established
   that this makes the `ensures` FALSE and contradicts a sibling conjunct, i.e. produces an
   UNSATISFIABLE `requires`, which passes every gate while proving nothing. -/

#print axioms geGadgets_count
#print axioms hadamards_defines
#print axioms holdCtrl_defines
#print axioms copyWindowTo_defines
#print axioms gExpAllMeasure_defines
#print axioms hadamards_elab_cost
#print axioms holdCtrl_elab_cost
#print axioms copyWindowTo_elab_cost
#print axioms gExpAllMeasure_elab_cost
#print axioms hadamards_R_count_parsed_holds
#print axioms holdCtrl_R_count_parsed_holds
#print axioms copyWindowTo_R_count_parsed_holds
#print axioms gExpAllMeasure_R_count_parsed_holds
#print axioms hadamards_column_is_satisfiable
#print axioms holdCtrl_column_is_satisfiable
#print axioms copyWindowTo_column_is_satisfiable
#print axioms gExpAllMeasure_column_is_satisfiable
#print axioms hadamards_unelaborated_call_refuses_to_price
#print axioms copyWindowTo_unelaborated_call_refuses_to_price
#print axioms gExpAllMeasure_unelaborated_call_refuses_to_price
#print axioms gRunwayAdd_circuit_costs_two_pieceLen_per_piece
#print axioms relocAdder_circuit_costs_two_n
#print axioms gRunwayAdd_resource_toffoli_is_the_parse
#print axioms regWidth_value
#print axioms readout_defines
#print axioms readout_elab_cost
#print axioms readout_R_count_parsed
#print axioms readout_R_count_parsed_holds
#print axioms readout_column_is_satisfiable
#print axioms readout_circuit_costs_twenty_one_measurements
#print axioms readout_unelaborated_call_refuses_to_price
-- §11 — the four-level composite
#print axioms toffRelocAdder_lookup
#print axioms cliffRelocAdder_lookup
#print axioms cuccaroMAJ_defines
#print axioms relocMajChain_defines
#print axioms relocUmaChainRev_defines
#print axioms relocAdder_defines
#print axioms gRunwayAdd_defines
#print axioms relocAdder_elab_cost
#print axioms gRunwayAdd_elab_cost
#print axioms runwayAdd_value
#print axioms gRunwayAdd_R_count_parsed
#print axioms gRunwayAdd_R_count_parsed_holds
#print axioms gRunwayAdd_column_is_satisfiable
#print axioms gRunwayAdd_circuit_costs_eighteen_toffoli
#print axioms gRunwayAdd_unelaborated_call_refuses_to_price
-- §12 — the non-constant cell
#print axioms sum_two_pow_sub_one
#print axioms powerProduct_defines
#print axioms powerProduct_elab_cost
#print axioms toffPP_value
#print axioms cliffPP_value
#print axioms powerProduct_R_count_parsed
#print axioms powerProduct_R_count_parsed_holds
#print axioms powerProduct_column_is_satisfiable
#print axioms powerProduct_circuit_costs_eleven_toffoli
-- §13 — the array-Σ cell
#print axioms czMasked_lookup
#print axioms bit_lookup
#print axioms maskedPhaseFlips_defines
#print axioms maskedPhaseFlips_elab_cost
#print axioms czMasked_value
#print axioms maskedPhaseFlips_R_count_parsed
#print axioms maskedPhaseFlips_R_count_parsed_holds
#print axioms maskedPhaseFlips_column_is_satisfiable
#print axioms maskedPhaseFlips_circuit_costs_twentyfour_clifford
#print axioms maskedPhaseFlips_unelaborated_call_refuses_to_price
#print axioms maskedPhaseFlips_refutes_a_table_blind_cost

/-! ## §14 ★★★★★★ `mulInPlaceConst` — THE FIRST **POPCOUNT-Σ** COLUMN IN THIS LANE, AND THE FIRST
    SIX-LEVEL CALL DESCENT

⚠⚠ §10.5 RECORDS THIS UNIT AS ONE OF THE TEN OPEN, GROUPED WITH `cosetPrepFromZero` UNDER
"composite".  That grouping is by SYMPTOM.  The CAUSE here is two things at once, and neither is a
missing rule:

  1. **the descent is six levels deep** —
     `mulInPlaceConst → mulAccConst → ctrlAddConst → {cPrepMasked, relocAdder → relocMajChain →
     cuccaroMAJ}` — one level deeper than §11's four, and
  2. **the loop cell's cost depends on the trip index through a POPCOUNT of a constant that MOVES
     WITH THE INDEX**: trip `i` prepares the constant `(cst·2^i) mod 2^bits`, whose Hamming weight
     is a different number at every `i`.  `cost_unrollAsc_const` cannot see it; `cost_unrollAsc_sum`
     can, and `Grover.sum_bitmask` is what turns the `if testBit … then 1 else 0` cell into `popcN`.

★ THE PRECEDENT IS `FormalRV/Arithmetic/Corpus/CorpusArithResourceCuccaro.lean` §1/§4
(`popc_value_gen`, `ccPrepC_cost_G`) and this section copies its two shapes.  ⚠ IT IS **NOT**
IMPORTED, and could not be: the Cuccaro corpus declares `popc(n, x)` while `60_GE2021.prog`
declares `popCount(x, n)` — the SAME function with its arguments the other way round — so the
`hlk` hypothesis of `popc_value_gen` is unmeetable here.  `popCount_value` below is the same
recipe re-spent at this lane's argument order, which is a transcription cost and is said rather
than hidden.

## ★★ THE NUMBER, MEASURED BEFORE ANYTHING WAS PROVED

At `bits = 3, cst = 3, cstInv = 3` (a genuine inverse pair: `3·3 = 9 ≡ 1 mod 8`) the elaborated
circuit prices to `{ t := 252, toff := 36, cliff := 99 }`, and the parsed `resource` block
evaluates to the same three numbers:

  * `toffMulInPlace(3) = 2·(3·(2·3)) = 36`, `t = 7·36 = 252`;
  * `cliffMulInPlace(3,3,3) = cliffMulAccConst(3,3) + 9 + cliffMulAccConst(3,5)`
    `= (16+16+14) + 9 + (16+14+14) = 46 + 9 + 44 = 99`.

**THE SPEC LINE WAS NOT ADJUSTED TO FIT A PROOF** — it is the artifact as shipped, and the
agreement is what §14g pins.

## ⚠ `Circ.cost?` PRICES BY CONSTRUCTOR, SO ONLY `bits`, `cst` AND `cstInv` ARE CONSTRAINED

`regBase`, `accBase` and `addBase` are universally quantified in every lemma below.  That is
measured content and not laxity: no wire index can move the vector.  The `requires` conjuncts that
separate the three registers are the SPEC half's business (`specTriple`), not this column's. -/

/-! ### §14a THE CONTEXT — `bits`, `cst`, `cstInv`

⚠ `mulInPlaceConst`'s `resource` line reads its OWN parameter names.  A context missing `cstInv`
would evaluate that name to `0` (`specFreeName` vacuity) and `cliffMulInPlace` would silently be a
column about `(2^bits − 0) % 2^bits = 0`, i.e. about a popcount of ZERO. -/
noncomputable def geCtxMul (dim bits cst cstInv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("cst", cst), ("cstInv", cstInv)]

theorem geCtxMul_vars (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cst", ((cst : ℕ) : ℂ)),
       ("cstInv", ((cstInv : ℕ) : ℂ))] := rfl

theorem look_mbits (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMul_vars]

theorem look_mcst (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMul_vars]

theorem look_mcstInv (dim bits cst cstInv : Nat) :
    (geCtxMul dim bits cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMul_vars]

/-! ### §14b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

⚠ Every one of these was `#eval`'d off the artifact before it was written down.  `@ id()` parses to
`MapExpr.gen (.var "#i")`, not `MapExpr.idM`, which is why the call arms below say so. -/

theorem cPrepMasked_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cPrepMasked" = some d
      ∧ d.params = ["ctrlIdx", "addBase", "cst", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
              (Circ.CX (.var "ctrlIdx") (GExpr.add (.var "addBase") (.var "i")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cPrepConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cPrepConst" = some d
      ∧ d.params = ["addBase", "cst", "n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "cst") (.var "i"))
              (Circ.X (GExpr.add (.var "addBase") (.var "i")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cxCascade" = some d
      ∧ d.params = ["n", "cStride", "cBase", "tStride", "tBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "cBase") (GExpr.mul (.var "cStride") (.var "i")))
                     (GExpr.add (.var "tBase") (GExpr.mul (.var "tStride") (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem accYSwapG_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "accYSwapG" = some d
      ∧ d.params = ["bits", "aBase", "aStride", "yBase", "yStride"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "cxCascade"
                [.var "bits", .var "yStride", .var "yBase", .var "aStride", .var "aBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cxCascade"
                [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem ctrlAddConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ctrlAddConst" = some d
      ∧ d.params = ["bits", "cst", "ctrlIdx", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cPrepMasked"
              [.var "ctrlIdx", .var "addBase", .var "cst", .var "bits"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "relocAdder" [.var "bits", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cPrepMasked"
                [.var "ctrlIdx", .var "addBase", .var "cst", .var "bits"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem addConstInto_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "addConstInto" = some d
      ∧ d.params = ["bits", "cst", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cPrepConst" [.var "addBase", .var "cst", .var "bits"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "relocAdder" [.var "bits", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cPrepConst" [.var "addBase", .var "cst", .var "bits"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mulAccConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulAccConst" = some d
      ∧ d.params = ["bits", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "bits")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                         (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"),
               .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mulInPlaceConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulInPlaceConst" = some d
      ∧ d.params = ["bits", "cst", "cstInv", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "mulAccConst"
              [.var "bits", .var "cst", .var "regBase", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "accYSwapG"
                [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1]
                (MapExpr.gen (.var "#i")))
              (Circ.call "mulAccConst"
                [.var "bits",
                 GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                           (GExpr.pow (.lit 2) (.var "bits")),
                 .var "regBase", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_defines :
--     ∃ d : GadgetDef, GadgetEnv.find geGadgets "cosetPrepFromZero" = some d
--       ∧ d.params = ["bits", "cm", "N", "Ninv", "k", "regBase", "accBase", "addBase"]
--       ∧ d.body =
--           Circ.seq
--             (Circ.call "hadamards" [.var "regBase", .var "cm"] (MapExpr.gen (.var "#i")))
--             (Circ.seq
--               (Circ.call "mulInPlaceConst"
--                 [.var "bits", .var "N", .var "Ninv", .var "regBase", .var "accBase",
--                  .var "addBase"]
--                 (MapExpr.gen (.var "#i")))
--               (Circ.call "addConstInto"
--                 [.var "bits", .var "k", .var "regBase", .var "addBase"]
--                 (MapExpr.gen (.var "#i")))) :=
--   ⟨_, rfl, rfl, rfl⟩

/-! ### §14c THE COST WITNESSES — read off the FROZEN leaf costs, and SPELLED to match the spec

⚠ THE SPELLING IS LOAD-BEARING, and §11f already paid for learning it: `toff` is written
`2 * (bits * (2 * bits))` and NOT `4 * bits^2` because that is the ORDER the `define` chain
`toffMulInPlace → toffMulAccConst → toffRelocAdder` evaluates in. -/

/-- one `CX` per SET bit of `cst` in the low `n` positions — the bitmask loop. -/
def cPrepCost (cst n : Nat) : Cost := { cliff := FormalRV.QParamSpec.Grover.popcN cst n }

def cxCascadeCost (n : Nat) : Cost := { cliff := n }

def accYSwapCost (n : Nat) : Cost := { cliff := 3 * n }

/-- `cPrepMasked ⨾ relocAdder ⨾ cPrepMasked` — the mask is paid TWICE, which is where the
    `2 * popCount` in `cliffCtrlAddConst` comes from. -/
def ctrlAddConstCost (bits cst : Nat) : Cost :=
  { t := 14 * bits, toff := 2 * bits,
    cliff := 2 * FormalRV.QParamSpec.Grover.popcN cst bits + 4 * bits }

/-- ★★ **THE NON-CONSTANT CELL, AS A ℕ.**  Trip `i` prepares `(cst·2^i) mod 2^bits`, so the
    Clifford count of `mulAccConst` is a Σ over a popcount whose ARGUMENT moves with the index.
    This is exactly the `.prog`'s `cliffMulAccConst`, spelled in ℕ. -/
def mulAccCliffN (bits cst : Nat) : Nat :=
  ∑ i ∈ Finset.range bits,
    (2 * FormalRV.QParamSpec.Grover.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

def mulAccConstCost (bits cst : Nat) : Cost :=
  { t := 7 * (bits * (2 * bits)), toff := bits * (2 * bits), cliff := mulAccCliffN bits cst }

def mulInPlaceCliffN (bits cst cstInv : Nat) : Nat :=
  mulAccCliffN bits cst + 3 * bits + mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits)

def mulInPlaceCost (bits cst cstInv : Nat) : Cost :=
  { t := 7 * (2 * (bits * (2 * bits))), toff := 2 * (bits * (2 * bits)),
    cliff := mulInPlaceCliffN bits cst cstInv }

def addConstIntoCost (bits cst : Nat) : Cost :=
  { t := 14 * bits, toff := 2 * bits,
    cliff := 2 * FormalRV.QParamSpec.Grover.popcN cst bits + 4 * bits }

def cosetPrepCost (bits cm nn ninv kk : Nat) : Cost :=
  { t := 7 * (2 * (bits * (2 * bits)) + 2 * bits),
    toff := 2 * (bits * (2 * bits)) + 2 * bits,
    cliff := cm + mulInPlaceCliffN bits nn ninv
             + (2 * FormalRV.QParamSpec.Grover.popcN kk bits + 4 * bits) }

/-! ### §14d THE PRICING LEMMAS — on the ELABORATED CALL, six levels down

★ Each is stated at TWO environments (`eenv` for elaboration, `lenv` for pricing) exactly as §11's
family is, which is what lets the loop rules instantiate them directly — the hole
`CostEnvCongr.costN?_env_congr` was built to patch does not open here. -/

/-- ★★★★ **THE BITMASK LEAF.**  `elabAt` decides `(cst >> i) % 2 = 1` at ELABORATION time, so cell
`i` is EITHER a `CX` OR `Circ.skip` — a VARYING cell.  `cost_unrollAsc_const` genuinely does not
apply: at `cst = 5` cell `0` costs a Clifford and cell `1` costs nothing.  `sum_bitmask` is the
arithmetic that turns the componentwise answer into `popcN`. -/
theorem cPrepMasked_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (ctrlE addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (cstv nv : Nat)
    (hcst : cstE.eval eenv aenv = cstv) (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m)).costN? 0 lenv aenv
      = some (cPrepCost cstv nv) := by
  subst hcst; subst hnE
  obtain ⟨d, hfind, hparams, hbody⟩ := cPrepMasked_defines
  have hsub : d.body.substE (d.params.zip
      ([ctrlE, addBaseE, cstE, nE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
            (Circ.CX (.lit (ctrlE.eval eenv aenv))
                     (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 2) (("i", (0 : Nat) + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
          (Circ.CX (.lit (ctrlE.eval eenv aenv))
                   (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
          Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost) := by
    intro k
    rw [Nat.zero_add]
    by_cases h : Nat.testBit (cstE.eval eenv aenv) k
    · rw [if_pos h,
        FormalRV.QParam.elab_ite_true (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = true from h) _ _]
      rfl
    · rw [if_neg h,
        FormalRV.QParam.elab_ite_false (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = false from by simpa using h) _ _]
      rfl
  show (elabAt geGadgets aenv (f + 2 + 2) eenv
    (Circ.call "cPrepMasked" [ctrlE, addBaseE, cstE, nE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [ctrlE, addBaseE, cstE, nE] hm rfl hsub
    (fun k => ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost))
    hcell) ?_
  have htrip : (GExpr.lit (nE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = nE.eval eenv aenv := by simp [GExpr.eval]
  rw [htrip]
  simp only [Option.some_inj, cPrepCost, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using
    FormalRV.QParamSpec.Grover.sum_bitmask (cstE.eval eenv aenv) 1 (nE.eval eenv aenv)

/-- ★ The SAME loop with `X` instead of `CX` — `addConstInto`'s constant is not controlled.
    ⚠ The two leaves are separate theorems on purpose: they price the same but they are different
    circuits, and a shared lemma would have had to quantify over the gate constructor. -/
theorem cPrepConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (addBaseE cstE nE : GExpr) (m : MapExpr) (hm : m.isId = true) (cstv nv : Nat)
    (hcst : cstE.eval eenv aenv = cstv) (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cPrepConst" [addBaseE, cstE, nE] m)).costN? 0 lenv aenv
      = some (cPrepCost cstv nv) := by
  subst hcst; subst hnE
  obtain ⟨d, hfind, hparams, hbody⟩ := cPrepConst_defines
  have hsub : d.body.substE (d.params.zip
      ([addBaseE, cstE, nE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
            (Circ.X (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 2) (("i", (0 : Nat) + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (cstE.eval eenv aenv)) (.var "i"))
          (Circ.X (GExpr.add (.lit (addBaseE.eval eenv aenv)) (.var "i")))
          Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost) := by
    intro k
    rw [Nat.zero_add]
    by_cases h : Nat.testBit (cstE.eval eenv aenv) k
    · rw [if_pos h,
        FormalRV.QParam.elab_ite_true (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = true from h) _ _]
      rfl
    · rw [if_neg h,
        FormalRV.QParam.elab_ite_false (genv := geGadgets) (aenv := aenv) (f := f + 1)
          (env := (("i", k) :: eenv))
          (show (GPred.testBit (GExpr.lit (cstE.eval eenv aenv)) (GExpr.var "i")).eval
              (("i", k) :: eenv) aenv = false from by simpa using h) _ _]
      rfl
  show (elabAt geGadgets aenv (f + 2 + 2) eenv
    (Circ.call "cPrepConst" [addBaseE, cstE, nE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [addBaseE, cstE, nE] hm rfl hsub
    (fun k => ({ cliff := if Nat.testBit (cstE.eval eenv aenv) k then 1 else 0 } : Cost))
    hcell) ?_
  have htrip : (GExpr.lit (nE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = nE.eval eenv aenv := by simp [GExpr.eval]
  rw [htrip]
  simp only [Option.some_inj, cPrepCost, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using
    FormalRV.QParamSpec.Grover.sum_bitmask (cstE.eval eenv aenv) 1 (nE.eval eenv aenv)

theorem cxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cStrideE cBaseE tStrideE tBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m)).costN? 0 lenv aenv
      = some (cxCascadeCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cxCascade_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, cStrideE, cBaseE, tStrideE, tBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.CX (GExpr.add (.lit (cBaseE.eval eenv aenv))
                     (GExpr.mul (.lit (cStrideE.eval eenv aenv)) (.var "i")))
                   (GExpr.add (.lit (tBaseE.eval eenv aenv))
                     (GExpr.mul (.lit (tStrideE.eval eenv aenv)) (.var "i")))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 1) hfind
    [nE, cStrideE, cBaseE, tStrideE, tBaseE] hm rfl hsub ({ cliff := 1 } : Cost) nv
    (by simpa [GExpr.eval] using hnE) (fun k => rfl)) ?_
  simp only [Option.some_inj, cxCascadeCost, Cost.mk.injEq]
  and_intros <;> omega

theorem accYSwapG_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE aBaseE aStrideE yBaseE yStrideE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : bitsE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "accYSwapG" [bitsE, aBaseE, aStrideE, yBaseE, yStrideE] m)).costN? 0 lenv aenv
      = some (accYSwapCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := accYSwapG_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, aBaseE, aStrideE, yBaseE, yStrideE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cxCascade"
            [.lit (bitsE.eval eenv aenv), .lit (aStrideE.eval eenv aenv),
             .lit (aBaseE.eval eenv aenv), .lit (yStrideE.eval eenv aenv),
             .lit (yBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "cxCascade"
              [.lit (bitsE.eval eenv aenv), .lit (yStrideE.eval eenv aenv),
               .lit (yBaseE.eval eenv aenv), .lit (aStrideE.eval eenv aenv),
               .lit (aBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cxCascade"
              [.lit (bitsE.eval eenv aenv), .lit (aStrideE.eval eenv aenv),
               .lit (aBaseE.eval eenv aenv), .lit (yStrideE.eval eenv aenv),
               .lit (yBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 5 + 1) eenv
    (Circ.call "accYSwapG" [bitsE, aBaseE, aStrideE, yBaseE, yStrideE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 5) eenv hfind
        [bitsE, aBaseE, aStrideE, yBaseE, yStrideE] hm, hsub,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 1) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa [GExpr.eval] using hnE))
    (FormalRV.QParamSpec.Grover.cost_seq
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
        (by simpa [GExpr.eval] using hnE))
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl nv
        (by simpa [GExpr.eval] using hnE)))) ?_
  simp only [Option.some_inj, accYSwapCost, cxCascadeCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★★ **THE SIXTH LEVEL.**  `ctrlAddConst` is where the popcount leaf and §11's four-level
`relocAdder` meet; everything above it is a loop over this vector. -/
theorem ctrlAddConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE ctrlIdxE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "ctrlAddConst" [bitsE, cstE, ctrlIdxE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (ctrlAddConstCost bits cst) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ctrlAddConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, ctrlIdxE, accBaseE, addBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cPrepMasked"
            [.lit (ctrlIdxE.eval eenv aenv), .lit (addBaseE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (bitsE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "relocAdder"
              [.lit (bitsE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cPrepMasked"
              [.lit (ctrlIdxE.eval eenv aenv), .lit (addBaseE.eval eenv aenv),
               .lit (cstE.eval eenv aenv), .lit (bitsE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 11 + 1) eenv
    (Circ.call "ctrlAddConst" [bitsE, cstE, ctrlIdxE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 11) eenv hfind
        [bitsE, cstE, ctrlIdxE, accBaseE, addBaseE] hm, hsub,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cPrepMasked_elab_cost eenv lenv (f + 6) _ _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
      (by simpa [GExpr.eval] using hcst) (by simpa [GExpr.eval] using hbits))
    (FormalRV.QParamSpec.Grover.cost_seq
      (relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl bits
        (by simpa [GExpr.eval] using hbits))
      (cPrepMasked_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
        (by simpa [GExpr.eval] using hcst) (by simpa [GExpr.eval] using hbits)))) ?_
  simp only [Option.some_inj, ctrlAddConstCost, cPrepCost, relocAdderCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- The same three-part body with `cPrepConst` — `addConstInto`'s constant is not controlled. -/
theorem addConstInto_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "addConstInto" [bitsE, cstE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (addConstIntoCost bits cst) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := addConstInto_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, accBaseE, addBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "cPrepConst"
            [.lit (addBaseE.eval eenv aenv), .lit (cstE.eval eenv aenv),
             .lit (bitsE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "relocAdder"
              [.lit (bitsE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cPrepConst"
              [.lit (addBaseE.eval eenv aenv), .lit (cstE.eval eenv aenv),
               .lit (bitsE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 11 + 1) eenv
    (Circ.call "addConstInto" [bitsE, cstE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 11) eenv hfind
        [bitsE, cstE, accBaseE, addBaseE] hm, hsub,
      show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cPrepConst_elab_cost eenv lenv (f + 6) _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
      (by simpa [GExpr.eval] using hcst) (by simpa [GExpr.eval] using hbits))
    (FormalRV.QParamSpec.Grover.cost_seq
      (relocAdder_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl bits
        (by simpa [GExpr.eval] using hbits))
      (cPrepConst_elab_cost eenv lenv (f + 5) _ _ _ (MapExpr.gen (.var "#i")) rfl cst bits
        (by simpa [GExpr.eval] using hcst) (by simpa [GExpr.eval] using hbits)))) ?_
  simp only [Option.some_inj, addConstIntoCost, cPrepCost, relocAdderCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★★★ **THE VARYING-CELL LOOP.**  Trip `i` calls `ctrlAddConst` at the constant
`(cst·2^i) mod 2^bits`, so `cost_unrollAsc_const` cannot apply and `cost_call_forRange_sum` is what
walks it. -/
theorem mulAccConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE srcBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConst" [bitsE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (mulAccConstCost bits cst) := by
  subst hbits; subst hcst
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, srcBaseE, accBaseE, addBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (bitsE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                  (GExpr.pow (.lit 2) (.var "i")))
                       (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 12) (("i", (0 : Nat) + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                (GExpr.pow (.lit 2) (.var "i")))
                     (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
           .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) := by
    intro k
    rw [Nat.zero_add]
    exact ctrlAddConst_elab_cost (("i", k) :: eenv) lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ rfl rfl
  show (elabAt geGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConst" [bitsE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, cstE, srcBaseE, accBaseE, addBaseE] hm rfl hsub
    (fun k => ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) hcell) ?_
  have htrip : (GExpr.lit (bitsE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = bitsE.eval eenv aenv := by simp [GExpr.eval]
  rw [htrip]
  simp only [Option.some_inj, mulAccConstCost, mulAccCliffN, ctrlAddConstCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring)
      | rfl
      | trivial
      | simp

theorem mulInPlaceConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cst cstInv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcst : cstE.eval eenv aenv = cst)
    (hcstInv : cstInvE.eval eenv aenv = cstInv) :
    (elabAt geGadgets aenv (f + 17) eenv
        (Circ.call "mulInPlaceConst"
          [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (mulInPlaceCost bits cst cstInv) := by
  subst hbits; subst hcst; subst hcstInv
  obtain ⟨d, hfind, hparams, hbody⟩ := mulInPlaceConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConst"
            [.lit (bitsE.eval eenv aenv), .lit (cstE.eval eenv aenv),
             .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
             .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regBaseE.eval eenv aenv), .lit 1,
               .lit (accBaseE.eval eenv aenv), .lit 1]
              (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                                    (.lit (cstInvE.eval eenv aenv)))
                         (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulInPlaceConst"
      [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 16) eenv hfind
        [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (mulAccConst_elab_cost eenv lenv (f + 1) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (bitsE.eval eenv aenv) (cstE.eval eenv aenv)
      (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval]))
    (FormalRV.QParamSpec.Grover.cost_seq
      (accYSwapG_elab_cost eenv lenv (f + 8) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (by first | rfl | simp [GExpr.eval]))
      (mulAccConst_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv)
        ((2 ^ bitsE.eval eenv aenv - cstInvE.eval eenv aenv) % 2 ^ bitsE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval])
        (by first | rfl | simp [GExpr.eval])))) ?_
  simp only [Option.some_inj, mulInPlaceCost, mulInPlaceCliffN, mulAccConstCost, accYSwapCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
--     (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
--     (bits cm nn ninv kv : Nat)
--     (hbits : bitsE.eval eenv aenv = bits) (hcm : cmE.eval eenv aenv = cm)
--     (hnn : nnE.eval eenv aenv = nn) (hni : ninvE.eval eenv aenv = ninv)
--     (hk : kE.eval eenv aenv = kv) :
--     (elabAt geGadgets aenv (f + 20) eenv
--         (Circ.call "cosetPrepFromZero"
--           [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
--       = some (cosetPrepCost bits cm nn ninv kv) := by
--   subst hbits; subst hcm; subst hnn; subst hni; subst hk
--   obtain ⟨d, hfind, hparams, hbody⟩ := cosetPrepFromZero_defines
--   have hsub : d.body.substE (d.params.zip
--       ([bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE].map
--         (fun e => GExpr.lit (e.eval eenv aenv))))
--       = Circ.seq
--           (Circ.call "hadamards"
--             [.lit (regBaseE.eval eenv aenv), .lit (cmE.eval eenv aenv)]
--             (MapExpr.gen (.var "#i")))
--           (Circ.seq
--             (Circ.call "mulInPlaceConst"
--               [.lit (bitsE.eval eenv aenv), .lit (nnE.eval eenv aenv),
--                .lit (ninvE.eval eenv aenv), .lit (regBaseE.eval eenv aenv),
--                .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
--               (MapExpr.gen (.var "#i")))
--             (Circ.call "addConstInto"
--               [.lit (bitsE.eval eenv aenv), .lit (kE.eval eenv aenv),
--                .lit (regBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
--               (MapExpr.gen (.var "#i")))) := by
--     rw [hparams, hbody]; rfl
--   show (elabAt geGadgets aenv (f + 19 + 1) eenv
--     (Circ.call "cosetPrepFromZero"
--       [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
--   rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 19) eenv hfind
--         [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] hm, hsub,
--       show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
--       show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq]
--   refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
--     (hadamards_elab_cost eenv lenv (f + 15) _ _ (MapExpr.gen (.var "#i")) rfl
--       (cmE.eval eenv aenv) (by first | rfl | simp [GExpr.eval]))
--     (FormalRV.QParamSpec.Grover.cost_seq
--       (mulInPlaceConst_elab_cost eenv lenv f _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
--         (bitsE.eval eenv aenv) (nnE.eval eenv aenv) (ninvE.eval eenv aenv)
--         (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval])
--         (by first | rfl | simp [GExpr.eval]))
--       (addConstInto_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
--         (bitsE.eval eenv aenv) (kE.eval eenv aenv)
--         (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval])))) ?_
--   simp only [Option.some_inj, cosetPrepCost, hadamardsCost, mulInPlaceCost, mulInPlaceCliffN,
--     addConstIntoCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
--   and_intros <;> first | trivial | omega | ring | simp





/-! ### §14e THE SPEC HALF — nine `define`s, and the Σ that reads a POPCOUNT

⚠⚠ `de := []` IS A TRUE CLAIM ABOUT `0`.  Every lookup below is `rfl` against `geDefs`, the real
`DefEnv` the parser produced, and a `.prog` edit breaks the `rfl` rather than silently rebinding.

⚠ THE FUEL BOOKKEEPING IS THE WHOLE DIFFICULTY.  `cliffCosetPrep` reaches `bit` through SIX
`.app` levels (`cliffCosetPrep → cliffMulInPlace → cliffMulAccConst → cliffCtrlAddConst →
popCount → bit`); a lemma stated one unit short bottoms out INSIDE the `Σ` and reads `0` at every
summand — a well-typed FALSE claim, silently.  Each lemma below therefore names its own `F + k`. -/

theorem popCount_lookup :
    geDefs.find? (fun p => p.1 == "popCount")
      = some ("popCount",
              { params := ["x", "n"],
                body := SExpr.sum "i" (.var "n") (.app "bit" [.var "x", .var "i"]) }) := rfl

theorem toffMulAccConst_lookup :
    geDefs.find? (fun p => p.1 == "toffMulAccConst")
      = some ("toffMulAccConst",
              { params := ["bits"],
                body := SExpr.mul (.var "bits") (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem toffMulInPlace_lookup :
    geDefs.find? (fun p => p.1 == "toffMulInPlace")
      = some ("toffMulInPlace",
              { params := ["bits"],
                body := SExpr.mul (.lit 2) (.app "toffMulAccConst" [.var "bits"]) }) := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem toffCosetPrep_lookup :
--     geDefs.find? (fun p => p.1 == "toffCosetPrep")
--       = some ("toffCosetPrep",
--               { params := ["bits"],
--                 body := SExpr.add (.app "toffMulInPlace" [.var "bits"])
--                                   (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffCtrlAddConst_lookup :
    geDefs.find? (fun p => p.1 == "cliffCtrlAddConst")
      = some ("cliffCtrlAddConst",
              { params := ["bits", "cst"],
                body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                  (.app "cliffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffAddConstInto_lookup :
    geDefs.find? (fun p => p.1 == "cliffAddConstInto")
      = some ("cliffAddConstInto",
              { params := ["bits", "cst"],
                body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                  (.app "cliffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffMulAccConst_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulAccConst")
      = some ("cliffMulAccConst",
              { params := ["bits", "cst"],
                body := SExpr.sum "i" (.var "bits")
                          (.app "cliffCtrlAddConst"
                            [.var "bits",
                             .mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem cliffMulInPlace_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulInPlace")
      = some ("cliffMulInPlace",
              { params := ["bits", "cst", "cstInv"],
                body := SExpr.add
                          (.add (.app "cliffMulAccConst" [.var "bits", .var "cst"])
                                (.mul (.lit 3) (.var "bits")))
                          (.app "cliffMulAccConst"
                            [.var "bits",
                             .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cliffCosetPrep_lookup :
--     geDefs.find? (fun p => p.1 == "cliffCosetPrep")
--       = some ("cliffCosetPrep",
--               { params := ["bits", "cm", "N", "Ninv", "k"],
--                 body := SExpr.add
--                           (.add (.var "cm")
--                                 (.app "cliffMulInPlace" [.var "bits", .var "N", .var "Ninv"]))
--                           (.app "cliffAddConstInto" [.var "bits", .var "k"]) }) := rfl

/-- The `.app` arm at a FIVE-parameter `define` — `cliffCosetPrep` is the only one in this file. -/
theorem evalF_app5_unfold (nm p1 p2 p3 p4 p5 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- ★★★★★★ **`popCount(X, N)` READS AS `popcN`.**

⚠ THE ARGUMENT ORDER IS THE OPPOSITE OF THE CUCCARO LANE'S `popc(n, x)`, which is exactly why
`CorpusArithResourceCuccaro.popc_value_gen` cannot be reused: its `hlk` hypothesis pins
`params := ["n","x"]` and this artifact says `["x","n"]`.  The recipe is the same; the lemma is
not.  ⚠ THE FUEL IS `F+2`: one unit enters `popCount`, a second enters `bit`. -/
theorem popCount_value (F : Nat) (c : Ctx) (X N : SExpr) (xv nv : Nat)
    (hX : ∀ f, SExpr.evalF geDefs f c X = ((xv : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c N = ((nv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "popCount" [X, N])
      = ((FormalRV.QParamSpec.Grover.popcN xv nv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "popCount" "x" "n" _ popCount_lookup (F + 1) c X N,
      hX (F + 1), hN (F + 1)]
  set c1 : Ctx :=
    { c with vars := ("x", ((xv : ℕ) : ℂ)) :: ("n", ((nv : ℕ) : ℂ)) :: c.vars } with hc1
  have l2 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 1) c1 "i" (.var "n") _ nv
      (fun j => if xv.testBit j then 1 else 0) ?_ ?_).trans ?_
  · rw [evalF_var_any, l2]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have m1 : c2.lookupVar "x" = ((xv : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have m2 : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_bit_call F c2 _ _ xv j
      (by rw [evalF_var_any]; exact m1) (by rw [evalF_var_any]; exact m2)
  · rw [list_map_sum_range]; rfl

/-- ⚠⚠ ANTI-VACUITY — the chain COMPUTES, and it computes the right thing: `popCount(5, 3) = 2`,
    not `3` and not `0`.  A value lemma no instance can meet proves nothing. -/
theorem popCount_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "popCount" [.lit 5, .lit 3]) = ((2 : Nat) : ℂ) := by
  rw [popCount_value F c (.lit 5) (.lit 3) 5 3
        (fun _ => evalF_lit_any _ _ _ 5) (fun _ => evalF_lit_any _ _ _ 3),
      show FormalRV.QParamSpec.Grover.popcN 5 3 = 2 from by decide]

/-- `2·n` and `4·n` — the two one-parameter adder `define`s, parametric in the coefficient. -/
theorem relocAdder_coef_value (F : Nat) (c : Ctx) (nm : String) (coef : Nat) (A : SExpr) (av : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A]) = ((coef * av : ℕ) : ℂ) := by
  rw [evalF_app1_unfold nm "n" _ hlk F c A, hA F]
  set c1 : Ctx := { c with vars := ("n", ((av : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "n" = ((av : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs F c1 _ _ coef av (evalF_lit_any geDefs F c1 coef)
    (by rw [evalF_var_any]; exact l1)

theorem toffMulAccConst_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "toffMulAccConst" [B])
      = ((bits * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffMulAccConst" "bits" _ toffMulAccConst_lookup (F + 1) c B, hB (F + 1)]
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ bits (2 * bits) (l1 (F + 1))
    (relocAdder_coef_value F c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem toffMulInPlace_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffMulInPlace" [B])
      = ((2 * (bits * (2 * bits)) : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffMulInPlace" "bits" _ toffMulInPlace_lookup (F + 2) c B, hB (F + 2)]
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2 (bits * (2 * bits))
    (evalF_lit_any geDefs (F + 2) c1 2) (toffMulAccConst_value F c1 _ bits l1)

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem toffCosetPrep_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
--     (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
--     SExpr.evalF geDefs (F + 4) c (SExpr.app "toffCosetPrep" [B])
--       = ((2 * (bits * (2 * bits)) + 2 * bits : ℕ) : ℂ) := by
--   rw [evalF_app1_unfold "toffCosetPrep" "bits" _ toffCosetPrep_lookup (F + 3) c B, hB (F + 3)]
--   set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
--   have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   exact evalF_add_nat geDefs (F + 3) c1 _ _ (2 * (bits * (2 * bits))) (2 * bits)
--     (toffMulInPlace_value F c1 _ bits l1)
--     (relocAdder_coef_value (F + 2) c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

/-- `cliffCtrlAddConst` and `cliffAddConstInto` have IDENTICAL bodies, so one lemma serves both —
    and saying so is a finding about the artifact, not a shortcut. -/
theorem cliffCtrlAdd_shape_value (F : Nat) (c : Ctx) (nm : String) (B Cst : SExpr)
    (bits cst : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "cst"],
                    body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                      (.app "cliffRelocAdder" [.var "bits"]) }))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app nm [B, Cst])
      = ((2 * FormalRV.QParamSpec.Grover.popcN cst bits + 4 * bits : ℕ) : ℂ) := by
  rw [evalF_app2_unfold nm "bits" "cst" _ hlk (F + 2) c B Cst, hB (F + 2), hC (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _
    (2 * FormalRV.QParamSpec.Grover.popcN cst bits) (4 * bits)
    (evalF_mul_nat geDefs (F + 2) c1 _ _ 2 (FormalRV.QParamSpec.Grover.popcN cst bits)
      (evalF_lit_any geDefs (F + 2) c1 2)
      (popCount_value F c1 _ _ cst bits l2 l1))
    (relocAdder_coef_value (F + 1) c1 "cliffRelocAdder" 4 _ bits cliffRelocAdder_lookup l1)

/-- ★★★★★★ **THE Σ OVER A MOVING CONSTANT.**  This is the spec-side twin of
`mulAccConst_elab_cost`: the summand's SECOND argument depends on the binder, so the two sides meet
only because both are a `Finset.range` sum of the same ℕ-valued function. -/
theorem cliffMulAccConst_value (F : Nat) (c : Ctx) (B Cst : SExpr) (bits cst : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "cliffMulAccConst" [B, Cst])
      = ((mulAccCliffN bits cst : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "cliffMulAccConst" "bits" "cst" _ cliffMulAccConst_lookup (F + 3) c B Cst,
      hB (F + 3), hC (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "bits") _ bits
      (fun j => 2 * FormalRV.QParamSpec.Grover.popcN ((cst * 2 ^ j) % 2 ^ bits) bits + 4 * bits)
      ?_ ?_).trans ?_
  · rw [evalF_var_any, lb]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mb : ∀ f, SExpr.evalF geDefs f c2 (.var "bits") = ((bits : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mbv : c2.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mc : ∀ f, SExpr.evalF geDefs f c2 (.var "cst") = ((cst : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mi : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harg : ∀ f, SExpr.evalF geDefs f c2
        (.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.var "bits")))
        = (((cst * 2 ^ j) % 2 ^ bits : ℕ) : ℂ) := by
      intro f
      exact evalF_mod_nat geDefs f c2 _ _ (cst * 2 ^ j) (2 ^ bits) (by positivity)
        (evalF_mul_nat geDefs f c2 _ _ cst (2 ^ j) (mc f)
          (evalF_pow_two_var geDefs f c2 "i" j mi))
        (evalF_pow_two_var geDefs f c2 "bits" bits mbv)
    exact cliffCtrlAdd_shape_value F c2 "cliffCtrlAddConst" _ _ bits ((cst * 2 ^ j) % 2 ^ bits)
      cliffCtrlAddConst_lookup mb harg
  · rw [list_map_sum_range]; rfl

/-- ⚠ `hle : cstInv ≤ 2^bits` IS LOAD-BEARING AND IT IS THE BLOCK'S OWN `requires`.
`SExpr.evalF` subtracts in ℂ and ℕ truncates at zero, so without it the two disagree on exactly
the inputs `mulInPlaceConst`'s `requires cstInv < 2^bits` is there to exclude.  Stated, not
hypothesised away. -/
theorem cliffMulInPlace_value (F : Nat) (c : Ctx) (B Cst CstInv : SExpr)
    (bits cst cstInv : Nat) (hle : cstInv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c CstInv = ((cstInv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffMulInPlace" [B, Cst, CstInv])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffMulInPlace" "bits" "cst" "cstInv" _ cliffMulInPlace_lookup (F + 4)
        c B Cst CstInv, hB (F + 4), hC (F + 4), hI (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("cstInv", ((cstInv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lbv : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lc : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "cstInv") = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have harg : ∀ f, SExpr.evalF geDefs f c1
      (.mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv")) (.pow (.lit 2) (.var "bits")))
      = (((2 ^ bits - cstInv) % 2 ^ bits : ℕ) : ℂ) := by
    intro f
    exact evalF_mod_nat geDefs f c1 _ _ (2 ^ bits - cstInv) (2 ^ bits) (by positivity)
      (evalF_sub_nat geDefs f c1 _ _ (2 ^ bits) cstInv hle
        (evalF_pow_two_var geDefs f c1 "bits" bits lbv) (li f))
      (evalF_pow_two_var geDefs f c1 "bits" bits lbv)
  show SExpr.evalF geDefs (F + 4) c1 _ = _
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (mulAccCliffN bits cst + 3 * bits) (mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits))
    (evalF_add_nat geDefs (F + 4) c1 _ _ (mulAccCliffN bits cst) (3 * bits)
      (cliffMulAccConst_value F c1 _ _ bits cst lb lc)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 3 bits (evalF_lit_any geDefs (F + 4) c1 3)
        (lb (F + 4))))
    (cliffMulAccConst_value F c1 _ _ bits ((2 ^ bits - cstInv) % 2 ^ bits) lb harg)

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cliffCosetPrep_value (F : Nat) (c : Ctx) (B Cm Nn Ninv K : SExpr)
--     (bits cm nn ninv kv : Nat) (hle : ninv ≤ 2 ^ bits)
--     (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
--     (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ))
--     (hn : ∀ f, SExpr.evalF geDefs f c Nn = ((nn : ℕ) : ℂ))
--     (hi : ∀ f, SExpr.evalF geDefs f c Ninv = ((ninv : ℕ) : ℂ))
--     (hk : ∀ f, SExpr.evalF geDefs f c K = ((kv : ℕ) : ℂ)) :
--     SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffCosetPrep" [B, Cm, Nn, Ninv, K])
--       = ((cm + mulInPlaceCliffN bits nn ninv
--           + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits) : ℕ) : ℂ) := by
--   rw [evalF_app5_unfold "cliffCosetPrep" "bits" "cm" "N" "Ninv" "k" _ cliffCosetPrep_lookup (F + 5)
--         c B Cm Nn Ninv K, hB (F + 5), hcm (F + 5), hn (F + 5), hi (F + 5), hk (F + 5)]
--   set c1 : Ctx :=
--     { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ))
--                       :: ("N", ((nn : ℕ) : ℂ)) :: ("Ninv", ((ninv : ℕ) : ℂ))
--                       :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
--   have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have lcm : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "N") = ((nn : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have li : ∀ f, SExpr.evalF geDefs f c1 (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have lk : ∀ f, SExpr.evalF geDefs f c1 (.var "k") = ((kv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   show SExpr.evalF geDefs (F + 5) c1 _ = _
--   refine evalF_add_nat geDefs (F + 5) c1 _ _
--     (cm + mulInPlaceCliffN bits nn ninv)
--     (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits)
--     (evalF_add_nat geDefs (F + 5) c1 _ _ cm (mulInPlaceCliffN bits nn ninv)
--       (lcm (F + 5))
--       (cliffMulInPlace_value F c1 _ _ _ bits nn ninv hle lb ln li))
--     (cliffCtrlAdd_shape_value (F + 2) c1 "cliffAddConstInto" _ _ bits kv
--       cliffAddConstInto_lookup lb lk)

/-! ### §14f THE PARSE PINS AND THE COLUMNS

⚠ SIX entries each — neither block declares `depth`, `width` or `ops`, and both DO declare
`qubits`, which `specCostOK` reads as `True`.  The `rcases` chains are six long accordingly. -/

theorem mulInPlaceConst_resource_is_the_parse :
    geMulReq.resource =
      [ (ResKey.toffoli, .app "toffMulInPlace" [.var "bits"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulInPlace" [.var "bits"]))
      , (ResKey.clifford, .app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_resource_is_the_parse :
--     geCosetReq.resource =
--       [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits"])
--       , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits"]))
--       , (ResKey.clifford,
--          .app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
--       , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
--       , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

theorem mulInPlaceConst_R_count_parsed (dim bits cst cstInv : Nat) (hle : cstInv ≤ 2 ^ bits) :
    specCostOK geMulReq geDefs 64 (geCtxMul dim bits cst cstInv)
      (mulInPlaceCost bits cst cstInv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mbits dim bits cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcst dim bits cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcstInv dim bits cst cstInv
  have htoff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "toffMulInPlace" [.var "bits"]) = ((2 * (bits * (2 * bits)) : ℕ) : ℂ) :=
    toffMulInPlace_value 61 _ _ bits lb
  have hcliff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) :=
    cliffMulInPlace_value 59 _ _ _ _ bits cst cstInv hle lb lc li
  intro key val hmem
  rw [mulInPlaceConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (bits * (2 * bits))) htoff
  · refine toI_of_natCast_eq (m := 7 * (2 * (bits * (2 * bits)))) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq (m := mulInPlaceCliffN bits cst cstInv) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠ THE CONTEXT IS `geCtxMul`, NOT `geCtxCoset`: `cosetPrepFromZero`'s own names are
`bits, cm, N, Ninv, k`, so it gets its OWN five-name context.  A shared one would read `N` as `0`
and prove a column about `popcN 0 bits = 0`. -/
noncomputable def geCtxCoset (dim bits cm nn ninv kv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("k", kv)]

theorem geCtxCoset_vars (dim bits cm nn ninv kv : Nat) :
    (geCtxCoset dim bits cm nn ninv kv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ)),
       ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("k", ((kv : ℕ) : ℂ))] := rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_R_count_parsed (dim bits cm nn ninv kv : Nat)
--     (hle : ninv ≤ 2 ^ bits) :
--     specCostOK geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (cosetPrepCost bits cm nn ninv kv) := by
--   have lb : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "bits")
--       = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have lcm : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "cm")
--       = ((cm : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have ln : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "N")
--       = ((nn : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have li : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "Ninv")
--       = ((ninv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have lk : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "k")
--       = ((kv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have htoff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (SExpr.app "toffCosetPrep" [.var "bits"])
--       = ((2 * (bits * (2 * bits)) + 2 * bits : ℕ) : ℂ) :=
--     toffCosetPrep_value 60 _ _ bits lb
--   have hcliff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
--       = ((cm + mulInPlaceCliffN bits nn ninv
--           + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits) : ℕ) : ℂ) :=
--     cliffCosetPrep_value 58 _ _ _ _ _ _ bits cm nn ninv kv hle lb lcm ln li lk
--   intro key val hmem
--   rw [cosetPrepFromZero_resource_is_the_parse] at hmem
--   simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
--   rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
--   · exact toI_of_natCast_eq (m := 2 * (bits * (2 * bits)) + 2 * bits) htoff
--   · refine toI_of_natCast_eq (m := 7 * (2 * (bits * (2 * bits)) + 2 * bits)) ?_
--     rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
--   · exact toI_of_natCast_eq
--       (m := cm + mulInPlaceCliffN bits nn ninv
--             + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits)) hcliff
--   · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
--   · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
--   · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-! ### §14g ★★★★★★ THE COLUMNS, WELDED

⚠⚠ The `∃` inside `SpecCost` is what makes these say something: `Circ.cost?` is `none` on any
surviving `.call`, so `some` here says NO `.call` survived the elaboration. -/

theorem mulInPlaceConst_R_count_parsed_holds (dim bits cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hcst : cstE.eval env [] = cst)
    (hcstInv : cstInvE.eval env [] = cstInv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 17) env
        (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m))
      geMulReq geDefs 64 (geCtxMul dim bits cst cstInv) :=
  Meaning.SpecCost.intro
    (mulInPlaceConst_elab_cost env env off bitsE cstE cstInvE regBaseE accBaseE addBaseE m hm
      bits cst cstInv hbits hcst hcstInv)
    (mulInPlaceConst_R_count_parsed dim bits cst cstInv hle)

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_R_count_parsed_holds (dim bits cm nn ninv kv : Nat)
--     (hle : ninv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
--     (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
--     (hbits : bitsE.eval env [] = bits) (hcm : cmE.eval env [] = cm)
--     (hnn : nnE.eval env [] = nn) (hni : ninvE.eval env [] = ninv) (hk : kE.eval env [] = kv) :
--     SpecCost env []
--       (elabAt geGadgets [] (off + 20) env
--         (Circ.call "cosetPrepFromZero"
--           [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m))
--       geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv) :=
--   Meaning.SpecCost.intro
--     (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE m hm
--       bits cm nn ninv kv hbits hcm hnn hni hk)
--     (cosetPrepFromZero_R_count_parsed dim bits cm nn ninv kv hle)

/-! ### §14h ⚠ ANTI-VACUITY — AT A POINT BOTH BLOCKS' OWN `requires` ADMIT

⚠⚠ AN UNSATISFIABLE `requires` PASSES EVERY GATE.  The witnesses below are checked conjunct by
conjunct, NUMERICALLY, with non-overlapping registers:

`mulInPlaceConst` at `bits = 3, cst = 3, cstInv = 3, regBase = 0, accBase = 3, addBase = 6`:
`0 < 3` ✓; `3·3 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`); `3 < 8` ✓; `3 < 8` ✓;
`0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ dim = 64` ✓.

`cosetPrepFromZero` at `bits = 3, cm = 2, N = 5, Ninv = 5, k = 1`:
`0 < 2` ✓; `2 ≤ 3` ✓; `1 < 5` ✓; `5 % 2 = 1` ✓; `5·5 % 8 = 25 % 8 = 1` ✓; `5 < 8` ✓; `5 < 8` ✓;
and the same three register separations. -/

theorem mulInPlaceConst_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 17) []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geMulReq geDefs 64 (geCtxMul 64 3 3 3) :=
  mulInPlaceConst_R_count_parsed_holds 64 3 3 3 (by norm_num) [] 0
    (.lit 3) (.lit 3) (.lit 3) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl rfl rfl rfl

-- ⚠⚠⚠ RETRACTED 2026-08-25 — see §14j.  `60_GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_column_is_satisfiable :
--     SpecCost [] []
--       (elabAt geGadgets [] (0 + 20) []
--         (Circ.call "cosetPrepFromZero"
--           [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
--       geCosetReq geDefs 64 (geCtxCoset 64 3 2 5 5 1) :=
--   cosetPrepFromZero_R_count_parsed_holds 64 3 2 5 5 1 (by norm_num) [] 0
--     (.lit 3) (.lit 2) (.lit 5) (.lit 5) (.lit 1) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl
--     rfl rfl rfl rfl rfl

/-- ⚠⚠ AND THE NUMBER IS NOT `0`.  `36` Toffoli, `252` T and `99` Clifford at `bits = 3` — the
    three numbers §14's preamble quotes, computed by the elaborator off the artifact. -/
theorem mulInPlaceConst_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 99 } := rfl

/-- ⚠⚠ **RE-MEASURED 2026-08-25 AND THE NUMBER MOVED.**  This line used to read
`{ t := 294, toff := 42, cliff := 115 }` and was named `…_fortytwo_toffoli`.  Commit `50b5e466`
replaced `mulInPlaceConst` by `mulFromLowConst` inside `cosetPrepFromZero`, so the circuit is a
different circuit and it costs `36` Toffolis, not `42`.  ★ The `rfl` is the only reason this was
caught: a `Circ.cost?` pin against the ARTIFACT moves when the artifact does — which is exactly what
`cosetPrepFromZero`'s `resource` column (now retracted, §14j) failed to do, because its olean was
never invalidated. -/
theorem cosetPrepFromZero_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 101 } := rfl

/-! ### §14i ⚠⚠ THE NEGATIVE CONTROLS -/

theorem mulInPlaceConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulInPlaceConst"
        [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

theorem cosetPrepFromZero_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "cosetPrepFromZero"
        [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM)
      = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND THE POPCOUNT IS WHAT IT REFUSES ON.**  Stated at an ARBITRARY
`Cost`, so it is about the COLUMN and not about one unlucky number.  ★ This is what separates a
column that reads the constant `cst` from one blind to it: `cliffMulInPlace` genuinely depends on
the multiplier's Hamming-weight profile, and a cost that gets it wrong is rejected. -/
theorem mulInPlaceConst_refutes_a_wrong_clifford (dim bits cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (kc : Cost) (hk : kc.cliff ≠ mulInPlaceCliffN bits cst cstInv) :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul dim bits cst cstInv) kc := by
  intro h
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mbits dim bits cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcst dim bits cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcstInv dim bits cst cstInv
  have hcliff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) :=
    cliffMulInPlace_value 59 _ _ _ _ bits cst cstInv hle lb lc li
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulInPlace" [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv"])
      ∈ geMulReq.resource := by
    rw [mulInPlaceConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := mulInPlaceCliffN bits cst cstInv) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — at `bits = 3, cst = 3, cstInv = 3` the true value is `99`,
    so a `Cost` claiming `98` is REJECTED.  Without this the refutation above could be vacuous. -/
theorem mulInPlaceConst_refutes_ninetyeight :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul 64 3 3 3) { cliff := 98 } :=
  mulInPlaceConst_refutes_a_wrong_clifford 64 3 3 3 (by norm_num) { cliff := 98 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulAccCliffN,
            FormalRV.QParamSpec.Grover.popcN, Finset.sum_range_succ])



/-! ### §14j ⚠⚠⚠ **THE `cosetPrepFromZero` COLUMN IS RETRACTED — 2026-08-25**

**IT WAS NOT DISPROVED.  ITS SUBJECT CIRCUIT CEASED TO EXIST.**  Commit `50b5e466` rewrote
`cosetPrepFromZero` to call `mulFromLowConst` (a new gadget that runs `mulAccConstLow` over the low
`cm` wires, then `accYSwapG`, then the full-width `mulAccConst`) instead of `mulInPlaceConst`, and
took `60_GE2021.prog` from 33 gadgets to 35.  The ten declarations below are commented out, verbatim
and in place, because deleting them would erase the evidence of what was claimed.

## ⚠⚠ HOW IT WENT UNDETECTED, WHICH IS THE PART WORTH KEEPING

`lake` does not track `.prog` files, so the commit that moved the artifact did not invalidate this
module's olean.  The file kept reporting `Build completed successfully` against a CACHED parse.  The
next edit to THIS file — §15's, about the QROM and touching nothing in §14 — forced the re-parse,
and FIVE `rfl` pins failed at once:

  `geGadgets_count` (33 -> 35) · `cosetPrepFromZero_defines` · `toffCosetPrep_lookup` ·
  `cliffCosetPrep_lookup` · `cosetPrepFromZero_resource_is_the_parse`

★ **THE PINS ARE WHAT SAID IT.**  A column whose obligation is `rfl` AGAINST THE PARSE cannot stay
true about a stale circuit once anything forces a rebuild — which is exactly the property the
`*_defines` / `*_lookup` / `*_is_the_parse` discipline is for.  ⚠ It is also the argument for this
file's REBUILD MARKER, which `50b5e466` did not bump.

## ★ WHAT WOULD RE-CLOSE IT, MEASURED

The `resource` line moved too: `toffCosetPrep` now takes `(bits, cm)`, and the descent gains a
level.  What is missing is `mulAccConstLow_elab_cost` (the `mulAccConst` proof at a `low`-bounded
loop), `mulFromLowConst_elab_cost`, and the four `define` values `toffMulAccConstLow`,
`cliffMulAccConstLow`, `toffMulFromLow`, `cliffMulFromLow`.  ⚠ NO NEW RULE — §14's own
`mulAccConst_elab_cost`, `accYSwapG_elab_cost` and `popCount_value` are the shapes needed.  The
concrete circuit now costs `{ t := 252, toff := 36, cliff := 101 }` at
`(bits, cm, N, Ninv, k) = (3, 2, 5, 5, 1)`, which
`cosetPrepFromZero_circuit_costs_thirtysix_toffoli` pins live. -/

-- §14 — the popcount-Σ and the six-level descent (2026-08-25)
#print axioms cPrepMasked_defines
#print axioms cPrepConst_defines
#print axioms cxCascade_defines
#print axioms accYSwapG_defines
#print axioms ctrlAddConst_defines
#print axioms addConstInto_defines
#print axioms mulAccConst_defines
#print axioms mulInPlaceConst_defines
#print axioms cPrepMasked_elab_cost
#print axioms cxCascade_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms ctrlAddConst_elab_cost
#print axioms addConstInto_elab_cost
#print axioms mulAccConst_elab_cost
#print axioms mulInPlaceConst_elab_cost
#print axioms popCount_value
#print axioms popCount_value_is_satisfiable
#print axioms cliffMulAccConst_value
#print axioms cliffMulInPlace_value
#print axioms mulInPlaceConst_R_count_parsed
#print axioms mulInPlaceConst_R_count_parsed_holds
#print axioms mulInPlaceConst_column_is_satisfiable
#print axioms mulInPlaceConst_circuit_costs_thirtysix_toffoli
#print axioms cosetPrepFromZero_circuit_costs_thirtysix_toffoli
#print axioms mulInPlaceConst_refutes_a_wrong_clifford
#print axioms mulInPlaceConst_refutes_ninetyeight

/-! ## §15 ★★★★★★ `unaryQROMSegCoh` — THE FIRST **GENUINELY RECURSIVE** COLUMN IN THIS TREE, AND
    THE RETRACTION OF "IT CANNOT BE STATED"

⚠⚠⚠ **§10.4 SAYS THIS UNIT IS BLOCKED, AND THE REASON IT GIVES IS WRONG.**  It reads: *"It is
genuinely RECURSIVE, so it is fuel-bounded: a `∀ d` claim at a FIXED fuel is FALSE past that fuel,
and no loop rule applies because there is no loop."*  Both halves of that sentence are true and the
conclusion drawn from them is not.  **THE FUEL DOES NOT HAVE TO BE FIXED.**  `elabAt`'s fuel is an
ordinary `Nat` argument, so the column can be stated at fuel `f + 6·d + 14` — a FUNCTION of the
recursion depth — and then proved by induction on `d` with `f` generalised.  No loop rule is needed
because the induction IS the recursion; `elabAt`'s own `call` rule is the peel.

★ THE SIX IS MEASURED, NOT CHOSEN.  One level of the body spends `call`(1) + `ite`(1) + seven `seq`s,
and the two recursive calls sit at `+10` and `+8` above the residual fuel `h`.  So the DEEPER call is
reached at `f + 6·(d−1) + 14` — the induction hypothesis at the SAME `f` — while the shallower one is
reached at `f + 6·d + 10 = (f+2) + 6·(d−1) + 14`, the hypothesis at `f + 2`.  Generalising `f` inside
the induction is what makes both instantiations legal, and it is the whole trick.

## ★★ WHAT THE TREE ACTUALLY COSTS, AND WHY THE ARRAY-Σ IS NOT A SECOND PROBLEM

`2^d − 1` internal nodes, each `CCX ; CX ; CX ; H ; measure ; when(H;CX;H;X)` =
`{ toff := 1, t := 7, cliff := 7, meas := 1 }`, and `2^d` leaves.  The leaf at recursion base `b`
runs `for j < W: if bit(T[tOff+b], W−1−j) then CX`, i.e. exactly the POPCOUNT of the low `W` bits of
`T[tOff+b]`.  The recursion visits bases `b` and `b + 2^(d−1)`, so the leaf bases enumerate
`base .. base + 2^d − 1` and the tree total is `Σ_{a<2^d} popcount_W (T[tOff+base+a])` — the
`.prog`'s own `cliffQROM` Σ, and `qromLeafSum_succ` is the `Finset.sum_range_add` split that proves
it.

⚠ `Finset.sum_range_reflect` is load-bearing: the `resource` line indexes bits by `j`, the CIRCUIT by
`W − 1 − j`.  Those agree only as SUMS, and at a table that is not bit-symmetric they are not
term-equal.

⚠ So the ARRAY-Σ half of this unit is `evalF_sum_nat`'s `.idx` arm exactly as §13 spent it; the
`clifford` key is the only one that reads `T`, and it needed no rule §13 did not already have.  The
blocker was never the array. -/

/-- `X + d − 1`, the ancilla/address wire an internal node touches. -/
private def wm1 (x : GExpr) (dd : GExpr) : GExpr := GExpr.sub (GExpr.add x dd) (.lit 1)

/-- `cb + 2^d − 2`, the record slot an internal node measures into. -/
private def slotE (cb dd : GExpr) : GExpr :=
  GExpr.sub (GExpr.add cb (GExpr.pow (.lit 2) dd)) (.lit 2)

/-- `posWire(posBase, posStride, segLen, segStride, i)` as the BODY spells it — inline, because a
`define` may not appear in a gadget body. -/
private def posE (posBase segStride posStride segLen jE : GExpr) : GExpr :=
  GExpr.add (GExpr.add posBase (GExpr.mul segStride (GExpr.div jE segLen)))
            (GExpr.mul posStride (GExpr.mod jE segLen))

/-- ★★★ THE BODY PIN — `rfl` against `geGadgets`.  ⚠ The recursive calls carry
`MapExpr.gen (GExpr.var "#i")`, which is what `@ id()` parses to; `isId` accepts it, which is why
`elab_call_idM` applies to the callee as well as to the caller. -/
theorem unaryQROMSegCoh_defines :
    ∃ dd : GadgetDef, GadgetEnv.find geGadgets "unaryQROMSegCoh" = some dd
      ∧ dd.params = ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen",
                     "segStride", "ctrl", "base", "tOff", "cb"]
      ∧ dd.body =
        Circ.ite (GPred.nonzero (.var "d"))
          (Circ.CCX (.var "ctrl") (wm1 (.var "addrBase") (.var "d"))
                                  (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.call "unaryQROMSegCoh"
              [GExpr.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
               .var "posBase", .var "posStride", .var "segLen", .var "segStride",
               wm1 (.var "ancBase") (.var "d"),
               GExpr.add (.var "base") (GExpr.pow (.lit 2) (GExpr.sub (.var "d") (.lit 1))),
               .var "tOff", .var "cb"]
              (MapExpr.gen (GExpr.var "#i"))
           ⨾ Circ.CX (.var "ctrl") (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.call "unaryQROMSegCoh"
              [GExpr.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase",
               .var "posBase", .var "posStride", .var "segLen", .var "segStride",
               wm1 (.var "ancBase") (.var "d"), .var "base", .var "tOff",
               GExpr.sub (GExpr.add (.var "cb")
                 (GExpr.pow (.lit 2) (GExpr.sub (.var "d") (.lit 1)))) (.lit 1)]
              (MapExpr.gen (GExpr.var "#i"))
           ⨾ Circ.CX (.var "ctrl") (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.H (wm1 (.var "ancBase") (.var "d"))
           ⨾ Circ.measure (wm1 (.var "ancBase") (.var "d")) (slotE (.var "cb") (.var "d"))
           ⨾ Circ.cif (slotE (.var "cb") (.var "d"))
               (Circ.H (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.CX (.var "ctrl") (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.H (wm1 (.var "addrBase") (.var "d"))
                ⨾ Circ.X (wm1 (.var "ancBase") (.var "d"))))
          (Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.var "tOff") (.var "base")))
                        (GExpr.sub (GExpr.sub (.var "W") (.lit 1)) (.var "j")))
              (Circ.CX (.var "ctrl")
                (posE (.var "posBase") (.var "segStride") (.var "posStride") (.var "segLen")
                  (GExpr.sub (GExpr.sub (.var "W") (.lit 1)) (.var "j"))))
              Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The body with every parameter substituted to a literal — what `elab_call_idM` hands back. -/
private def qromSub (dv Wv ab nb pb ps sl ss ct bs tf cb : Nat) : Circ :=
  Circ.ite (GPred.nonzero (.lit dv))
    (Circ.CCX (.lit ct) (wm1 (.lit ab) (.lit dv)) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.call "unaryQROMSegCoh"
        [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
         .lit ss, wm1 (.lit nb) (.lit dv),
         GExpr.add (.lit bs) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))),
         .lit tf, .lit cb]
        (MapExpr.gen (GExpr.var "#i"))
     ⨾ Circ.CX (.lit ct) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.call "unaryQROMSegCoh"
        [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
         .lit ss, wm1 (.lit nb) (.lit dv), .lit bs, .lit tf,
         GExpr.sub (GExpr.add (.lit cb) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))))
           (.lit 1)]
        (MapExpr.gen (GExpr.var "#i"))
     ⨾ Circ.CX (.lit ct) (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.H (wm1 (.lit nb) (.lit dv))
     ⨾ Circ.measure (wm1 (.lit nb) (.lit dv)) (slotE (.lit cb) (.lit dv))
     ⨾ Circ.cif (slotE (.lit cb) (.lit dv))
         (Circ.H (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.CX (.lit ct) (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.H (wm1 (.lit ab) (.lit dv))
          ⨾ Circ.X (wm1 (.lit nb) (.lit dv))))
    (Circ.forRange "j" (.lit 0) (.lit Wv)
      (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tf) (.lit bs)))
                  (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j")))
        (Circ.CX (.lit ct)
          (posE (.lit pb) (.lit ss) (.lit ps) (.lit sl)
            (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))))
        Circ.skip))

theorem qrom_subst {aenv : ArrEnv} (eenv : VarEnv)
    (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr) :
    ∀ dd : GadgetDef, GadgetEnv.find geGadgets "unaryQROMSegCoh" = some dd →
      dd.body.substE (dd.params.zip
        ([dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE].map
          (fun e => GExpr.lit (e.eval eenv aenv))))
      = qromSub (dE.eval eenv aenv) (WE.eval eenv aenv) (addrE.eval eenv aenv)
          (ancE.eval eenv aenv) (pbE.eval eenv aenv) (psE.eval eenv aenv)
          (slE.eval eenv aenv) (ssE.eval eenv aenv) (ctE.eval eenv aenv)
          (basE.eval eenv aenv) (offE.eval eenv aenv) (cbE.eval eenv aenv) := by
  intro dd hfind
  obtain ⟨dd', hfind', hparams, hbody⟩ := unaryQROMSegCoh_defines
  rw [hfind'] at hfind
  cases hfind
  rw [hparams, hbody]
  rfl

/-- popcount of the low `W` bits — what one QROM leaf emits, one `CX` per set bit. -/
def popW (Wv x : Nat) : Nat := ∑ j ∈ Finset.range Wv, (if x.testBit j then 1 else 0)

/-- the tree's leaf contribution: the `.prog`'s `Σ a < 2^d . Σ j < W . bit(T[tOff+base+a], j)`. -/
def qromLeafSum (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Nat :=
  ∑ a ∈ Finset.range (2 ^ dv), popW Wv (tb (tOff + base + a))

/-- the cost witness, spelled to match `toffQROM` / `measQROM` / `cliffQROM`. -/
def qromCost (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) : Cost :=
  { t := 7 * (2 ^ dv - 1), toff := 2 ^ dv - 1,
    cliff := 7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv, meas := 2 ^ dv - 1 }

set_option maxHeartbeats 1000000 in
/-- ★ **THE LEAF.**  ⚠ The `resource` line indexes bits by `j`, the CIRCUIT by `W − 1 − j`;
`Finset.sum_range_reflect` is the whole of the reconciliation. -/
theorem qrom_leaf_cost {aenv : ArrEnv} (tb : Nat → Nat)
    (hT : aenv.find? (fun p => p.1 == "T") = some ("T", tb))
    (Wv base tOff f : Nat) (eenv lenv : VarEnv) (ab nb pb ps sl ss ct cb : Nat) :
    (elabAt geGadgets aenv (f + 12) eenv (qromSub 0 Wv ab nb pb ps sl ss ct base tOff cb)).costN?
        0 lenv aenv
      = some (qromCost Wv tOff tb base 0) := by
  simp only [qromSub]
  rw [show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_ite,
      show (GPred.nonzero (GExpr.lit 0)).eval eenv aenv = false from rfl]
  simp only [Bool.false_eq_true, if_false]
  rw [show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hcell : ∀ k, (elabAt geGadgets aenv (f + 10)
      (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
      (Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tOff) (.lit base)))
                  (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j")))
        (Circ.CX (.lit ct)
          (posE (.lit pb) (.lit ss) (.lit ps) (.lit sl)
            (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))))
        Circ.skip)).costN? 0 lenv aenv
      = some ({ cliff := if (tb (tOff + base)).testBit (Wv - 1 - k) then 1 else 0 } : Cost) := by
    intro k
    rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_ite]
    have hp : (GPred.testBit (GExpr.idx "T" (GExpr.add (.lit tOff) (.lit base)))
                (GExpr.sub (GExpr.sub (.lit Wv) (.lit 1)) (.var "j"))).eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (tb (tOff + base)).testBit (Wv - 1 - k) := by
      simp [GPred.eval, GExpr.eval, hT]
    rw [hp]
    by_cases hb : (tb (tOff + base)).testBit (Wv - 1 - k) = true
    · rw [if_pos hb]; simp only [hb, if_true]; rfl
    · rw [if_neg hb]; simp only [hb, Bool.false_eq_true, if_false]; rfl
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0
    (fun k => ({ cliff := if (tb (tOff + base)).testBit (Wv - 1 - k) then 1 else 0 } : Cost))
    hcell _) ?_
  simp only [GExpr.eval, Nat.sub_zero, Option.some_inj, qromCost, qromLeafSum, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simp only [pow_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Finset.sum_range_one,
    Nat.add_zero, popW]
  exact Finset.sum_range_reflect (fun j => if (tb (tOff + base)).testBit j then 1 else 0) Wv

set_option maxHeartbeats 1000000 in
/-- ★★★ **THE INTERNAL NODE**, at ABSTRACT sub-call costs.  The fuel offsets `+10` and `+8` are the
measured positions of the two recursive calls inside the body; every other summand is `rfl`. -/
theorem qrom_node_cost {aenv : ArrEnv} (h : Nat) (eenv lenv : VarEnv)
    (dv Wv ab nb pb ps sl ss ct bs tf cb : Nat) (hdv : dv ≠ 0) (c1 c2 : Cost)
    (hc1 : (elabAt geGadgets aenv (h + 10) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
           .lit ss, wm1 (.lit nb) (.lit dv),
           GExpr.add (.lit bs) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))),
           .lit tf, .lit cb] (MapExpr.gen (GExpr.var "#i")))).costN? 0 lenv aenv = some c1)
    (hc2 : (elabAt geGadgets aenv (h + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.sub (.lit dv) (.lit 1), .lit Wv, .lit ab, .lit nb, .lit pb, .lit ps, .lit sl,
           .lit ss, wm1 (.lit nb) (.lit dv), .lit bs, .lit tf,
           GExpr.sub (GExpr.add (.lit cb) (GExpr.pow (.lit 2) (GExpr.sub (.lit dv) (.lit 1))))
             (.lit 1)] (MapExpr.gen (GExpr.var "#i")))).costN? 0 lenv aenv = some c2) :
    (elabAt geGadgets aenv (h + 13) eenv
        (qromSub dv Wv ab nb pb ps sl ss ct bs tf cb)).costN? 0 lenv aenv
      = some { t := 7 + (c1.t + c2.t), toff := 1 + (c1.toff + c2.toff),
               cliff := 7 + (c1.cliff + c2.cliff), rot := c1.rot + c2.rot,
               meas := 1 + (c1.meas + c2.meas) } := by
  have hpred : (GPred.nonzero (GExpr.lit dv)).eval eenv aenv = true := by
    simp [GPred.eval, GExpr.eval, hdv]
  simp only [qromSub]
  rw [show h + 13 = h + 12 + 1 from rfl, FormalRV.QParam.elab_ite, hpred]
  simp only [if_true]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ t := 7, toff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.Grover.cost_seq (x := c1) hc1
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.Grover.cost_seq (x := c2) hc2
          (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
            (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
              (FormalRV.QParamSpec.Grover.cost_seq (x := ({ meas := 1 } : Cost)) rfl
                (show (elabAt geGadgets aenv (h + 5) eenv
                    (Circ.cif (slotE (.lit cb) (.lit dv))
                      (Circ.H (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.CX (.lit ct) (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.H (wm1 (.lit ab) (.lit dv))
                       ⨾ Circ.X (wm1 (.lit nb) (.lit dv))))).costN? 0 lenv aenv
                  = some ({ cliff := 4 } : Cost) from rfl)))))))) ?_
  simp only [FormalRV.QParamSpec.Grover.cost_add_eq, Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★ The leaf bases of a depth-`d+1` tree are the depth-`d` bases at `base` together with those at
`base + 2^d` — `Finset.sum_range_add` and nothing else. -/
theorem qromLeafSum_succ (Wv tOff : Nat) (tb : Nat → Nat) (base dv : Nat) :
    qromLeafSum Wv tOff tb base (dv + 1)
      = qromLeafSum Wv tOff tb base dv + qromLeafSum Wv tOff tb (base + 2 ^ dv) dv := by
  unfold qromLeafSum
  rw [show (2 : Nat) ^ (dv + 1) = 2 ^ dv + 2 ^ dv by ring, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro a _
  have he : tOff + base + (2 ^ dv + a) = tOff + (base + 2 ^ dv) + a := by omega
  rw [he]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE RECURSIVE COLUMN'S CIRCUIT HALF, AT EVERY `d`.**  The fuel is `f + 6·d + 14` and
`f` is generalised inside the induction — that pair is exactly what §10.4 said could not be had. -/
theorem unaryQROM_elab_cost {aenv : ArrEnv} (tb : Nat → Nat)
    (hT : aenv.find? (fun p => p.1 == "T") = some ("T", tb)) (Wv : Nat) :
    ∀ (dv base tOff f : Nat) (eenv lenv : VarEnv)
      (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr)
      (m : MapExpr), m.isId = true →
      dE.eval eenv aenv = dv → WE.eval eenv aenv = Wv →
      basE.eval eenv aenv = base → offE.eval eenv aenv = tOff →
      (elabAt geGadgets aenv (f + 6 * dv + 14) eenv
          (Circ.call "unaryQROMSegCoh"
            [dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE] m)).costN?
          0 lenv aenv
        = some (qromCost Wv tOff tb base dv) := by
  intro dv
  induction dv with
  | zero =>
      intro base tOff f eenv lenv dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm
        hd hW hb hoff
      obtain ⟨dd, hfind, _, _⟩ := unaryQROMSegCoh_defines
      have hsub := qrom_subst (aenv := aenv) eenv dE WE addrE ancE pbE psE slE ssE ctE basE offE
        cbE dd hfind
      show (elabAt geGadgets aenv (f + 13 + 1) eenv _).costN? 0 lenv aenv = _
      rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 13) eenv hfind _ hm, hsub,
          hd, hW, hb, hoff]
      exact qrom_leaf_cost tb hT Wv base tOff (f + 1) eenv lenv _ _ _ _ _ _ _ _
  | succ dv' ih =>
      intro base tOff f eenv lenv dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm
        hd hW hb hoff
      obtain ⟨dd, hfind, _, _⟩ := unaryQROMSegCoh_defines
      have hsub := qrom_subst (aenv := aenv) eenv dE WE addrE ancE pbE psE slE ssE ctE basE offE
        cbE dd hfind
      show (elabAt geGadgets aenv (f + 6 * (dv' + 1) + 13 + 1) eenv _).costN? 0 lenv aenv = _
      rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6 * (dv' + 1) + 13) eenv hfind _ hm,
          hsub, hd, hW, hb, hoff,
          show f + 6 * (dv' + 1) + 13 = (f + 6 * dv' + 6) + 13 by ring]
      have hc1 := ih (base + 2 ^ dv') tOff (f + 2) eenv lenv
        (GExpr.sub (.lit (dv' + 1)) (.lit 1)) (.lit Wv) (.lit (addrE.eval eenv aenv))
        (.lit (ancE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
        (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
        (wm1 (.lit (ancE.eval eenv aenv)) (.lit (dv' + 1)))
        (GExpr.add (.lit base) (GExpr.pow (.lit 2) (GExpr.sub (.lit (dv' + 1)) (.lit 1))))
        (.lit tOff) (.lit (cbE.eval eenv aenv)) (MapExpr.gen (GExpr.var "#i")) rfl rfl rfl rfl rfl
      have hc2 := ih base tOff f eenv lenv
        (GExpr.sub (.lit (dv' + 1)) (.lit 1)) (.lit Wv) (.lit (addrE.eval eenv aenv))
        (.lit (ancE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
        (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
        (wm1 (.lit (ancE.eval eenv aenv)) (.lit (dv' + 1)))
        (.lit base) (.lit tOff)
        (GExpr.sub (GExpr.add (.lit (cbE.eval eenv aenv))
          (GExpr.pow (.lit 2) (GExpr.sub (.lit (dv' + 1)) (.lit 1)))) (.lit 1))
        (MapExpr.gen (GExpr.var "#i")) rfl rfl rfl rfl rfl
      rw [show (f + 2) + 6 * dv' + 14 = (f + 6 * dv' + 6) + 10 by ring] at hc1
      rw [show f + 6 * dv' + 14 = (f + 6 * dv' + 6) + 8 by ring] at hc2
      refine Eq.trans (qrom_node_cost (f + 6 * dv' + 6) eenv lenv (dv' + 1) Wv _ _ _ _ _ _ _
        base tOff _ (by omega) _ _ hc1 hc2) ?_
      have hp : 1 ≤ 2 ^ dv' := Nat.one_le_two_pow
      have hpp : (2 : Nat) ^ (dv' + 1) = 2 ^ dv' + 2 ^ dv' := by ring
      simp only [qromCost, qromLeafSum_succ, Option.some_inj, Cost.mk.injEq, hpp]
      and_intros <;> first | trivial | omega

-- §15 — the recursive column, circuit half (2026-08-25)
#print axioms unaryQROMSegCoh_defines
#print axioms qrom_subst
#print axioms qrom_leaf_cost
#print axioms qrom_node_cost
#print axioms qromLeafSum_succ
#print axioms unaryQROM_elab_cost

/-! ### §15a THE SPEC HALF — `toffQROM` / `measQROM` / `cliffQROM`, and the ARRAY-Σ over `T`

⚠ THE CONTEXT CARRIES `arrs`, for the reason §13 spells out: `ctxOf` alone leaves `Ctx.arrs = []`,
`lookupArr` returns the constant `0`, the `Σ` collapses and the column would assert
`clifford = 7·(2^d − 1)` — a SMALLER, FALSE number that no build would flag.
`unaryQROMSegCoh_refutes_a_table_blind_cost` is the check that the `Σ` is load-bearing. -/

/-- …and at a FOUR-parameter `define`.  `cliffQROM(d, W, base, tOff)` is this file's first. -/
theorem evalF_app4_unfold (nm p1 p2 p3 p4 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4], body := bd }))
    (F : Nat) (c : Ctx) (A B C D : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

noncomputable def geCtxQ (dim dv Wv base tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("d", dv), ("W", Wv), ("base", base), ("tOff", tOff)] with
    arrs := [("T", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxQ_vars (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("d", ((dv : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)),
       ("base", ((base : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ))] := rfl

theorem lookQ_d (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "d" = ((dv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_W (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_base (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "base" = ((base : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem lookQ_tOff (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxQ_vars]

theorem geCtxQ_lookupT (dim dv Wv base tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxQ dim dv Wv base tOff tb).lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxQ]

theorem toffQROM_lookup :
    geDefs.find? (fun p => p.1 == "toffQROM")
      = some ("toffQROM",
              { params := ["d"], body := SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1) }) := rfl

theorem measQROM_lookup :
    geDefs.find? (fun p => p.1 == "measQROM")
      = some ("measQROM",
              { params := ["d"], body := SExpr.sub (.pow (.lit 2) (.var "d")) (.lit 1) }) := rfl

theorem cliffQROM_lookup :
    geDefs.find? (fun p => p.1 == "cliffQROM")
      = some ("cliffQROM",
              { params := ["d", "W", "base", "tOff"],
                body := SExpr.add
                  (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
                  (.sum "a" (.pow (.lit 2) (.var "d"))
                    (.sum "j" (.var "W")
                      (.app "bit"
                        [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")),
                         .var "j"]))) }) := rfl

theorem unaryQROMSegCoh_resource_is_the_parse :
    geQROMReq.resource =
      [ (ResKey.toffoli, .app "toffQROM" [.var "d"])
      , (ResKey.t, .mul (.lit 7) (.app "toffQROM" [.var "d"]))
      , (ResKey.clifford,
         .app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measQROM" [.var "d"]) ] := rfl

theorem toffQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb) (SExpr.app "toffQROM" [.var "d"])
      = (((2 ^ dv - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "toffQROM" "d" _ toffQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d")]
  rw [evalF_var_any, lookQ_d]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1)

theorem measQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb) (SExpr.app "measQROM" [.var "d"])
      = (((2 ^ dv - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "measQROM" "d" _ measQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d")]
  rw [evalF_var_any, lookQ_d]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1)

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE ARRAY-Σ, TWO LEVELS DEEP, OVER A `T` READ.**  Same recipe as §13's `czMasked_value`;
the extra `.app` level and the three-term index `tOff + base + a` are the only differences. -/
theorem cliffQROM_value (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxQ dim dv Wv base tOff tb)
        (SExpr.app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"])
      = ((7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv : Nat) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app4_unfold "cliffQROM" "d" "W" "base" "tOff" _ cliffQROM_lookup 63
        (geCtxQ dim dv Wv base tOff tb) (.var "d") (.var "W") (.var "base") (.var "tOff")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, evalF_var_any,
      lookQ_d, lookQ_W, lookQ_base, lookQ_tOff]
  set c1 : Ctx := { geCtxQ dim dv Wv base tOff tb with
    vars := ("d", ((dv : Nat) : ℂ)) :: ("W", ((Wv : Nat) : ℂ)) :: ("base", ((base : Nat) : ℂ))
              :: ("tOff", ((tOff : Nat) : ℂ)) :: (geCtxQ dim dv Wv base tOff tb).vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "W" = ((Wv : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "base" = ((base : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact geCtxQ_lookupT dim dv Wv base tOff tb j
  have hleft : SExpr.evalF geDefs 63 c1 (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
      = ((7 * (2 ^ dv - 1) : Nat) : ℂ) :=
    evalF_mul_nat geDefs 63 c1 _ _ 7 (2 ^ dv - 1) (evalF_lit_any geDefs 63 c1 7)
      (evalF_sub_nat geDefs 63 c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
        (evalF_pow_two_var geDefs 63 c1 "d" dv l1) (evalF_lit_any geDefs 63 c1 1))
  have hright : SExpr.evalF geDefs 63 c1
      (.sum "a" (.pow (.lit 2) (.var "d"))
        (.sum "j" (.var "W")
          (.app "bit" [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")), .var "j"])))
      = ((qromLeafSum Wv tOff tb base dv : Nat) : ℂ) := by
    refine (evalF_sum_nat geDefs 63 c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
        (fun a => popW Wv (tb (tOff + base + a))) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs 63 c1 "d" dv l1]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro a _
      set c2 : Ctx := c1.withVar "a" ((a : ℕ) : ℂ) with hc2
      have m2 : c2.lookupVar "W" = ((Wv : Nat) : ℂ) := by
        have h : c2.lookupVar "W" = c1.lookupVar "W" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l2]
      have m3 : c2.lookupVar "base" = ((base : Nat) : ℂ) := by
        have h : c2.lookupVar "base" = c1.lookupVar "base" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l3]
      have m4 : c2.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
        have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l4]
      have ma : c2.lookupVar "a" = ((a : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have marr : ∀ i, c2.lookupArr "T" i = ((tb i : ℕ) : ℂ) := by
        intro i; rw [hc2]; show c1.lookupArr "T" i = _; exact larr i
      refine (evalF_sum_nat geDefs 63 c2 "j" (.var "W") _ Wv
          (fun j => if (tb (tOff + base + a)).testBit j then 1 else 0) ?_ ?_).trans ?_
      · rw [evalF_var_any, m2]
        simp only [toN, toI_natCast, Int.toNat_natCast]
      · intro i _
        set c3 : Ctx := c2.withVar "j" ((i : ℕ) : ℂ) with hc3
        have n3 : c3.lookupVar "j" = ((i : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have nT : c3.lookupVar "tOff" = ((tOff : Nat) : ℂ) := by
          have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m4]
        have nB : c3.lookupVar "base" = ((base : Nat) : ℂ) := by
          have h : c3.lookupVar "base" = c2.lookupVar "base" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m3]
        have nA : c3.lookupVar "a" = ((a : ℕ) : ℂ) := by
          have h : c3.lookupVar "a" = c2.lookupVar "a" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, ma]
        have narr : ∀ u, c3.lookupArr "T" u = ((tb u : ℕ) : ℂ) := by
          intro u; rw [hc3]; show c2.lookupArr "T" u = _; exact marr u
        refine evalF_bit_call 62 c3 _ _ (tb (tOff + base + a)) i ?_ ?_
        · rw [evalF_idx_any]
          have hidx : SExpr.evalF geDefs 62 c3 (.add (.add (.var "tOff") (.var "base")) (.var "a"))
              = ((tOff + base + a : ℕ) : ℂ) :=
            evalF_add_nat geDefs 62 c3 _ _ (tOff + base) a
              (evalF_add_nat geDefs 62 c3 _ _ tOff base
                (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nB))
              (by rw [evalF_var_any]; exact nA)
          rw [hidx]
          simp only [toN, toI_natCast, Int.toNat_natCast]
          exact narr (tOff + base + a)
        · rw [evalF_var_any]; exact n3
      · rw [list_map_sum_range]; rfl
    · rw [list_map_sum_range]; rfl
  exact evalF_add_nat geDefs 63 c1 _ _ (7 * (2 ^ dv - 1)) (qromLeafSum Wv tOff tb base dv)
    hleft hright

/-- ★★★★ **`unaryQROMSegCoh`'s `resource` COLUMN HOLDS.**  All FIVE declared keys are among the five
`specCostOK` constrains, so — unlike `gRunwayAdd` — nothing here reads as `True`. -/
theorem unaryQROMSegCoh_R_count_parsed (dim dv Wv base tOff : Nat) (tb : Nat → Nat) :
    specCostOK geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb)
      (qromCost Wv tOff tb base dv) := by
  intro key val hmem
  rw [unaryQROMSegCoh_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 ^ dv - 1) (toffQROM_value dim dv Wv base tOff tb)
  · refine toI_of_natCast_eq (m := 7 * (2 ^ dv - 1)) ?_
    rw [evalF_mul', evalF_lit', toffQROM_value dim dv Wv base tOff tb]
    show _ = ((7 * (2 ^ dv - 1) : Nat) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := 7 * (2 ^ dv - 1) + qromLeafSum Wv tOff tb base dv)
      (cliffQROM_value dim dv Wv base tOff tb)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 2 ^ dv - 1) (measQROM_value dim dv Wv base tOff tb)

/-! ### §15b ★★★★★★ THE COLUMN, WELDED -/

/-- ★★★★★★ **`unaryQROMSegCoh`'s COLUMN, AT EVERY RECURSION DEPTH.**  ⚠ The fuel is `off + 6·d + 14`,
not a numeral: a recursive unit's elaboration cost is a FUNCTION of its depth and the `SpecCost`
statement says so. -/
theorem unaryQROMSegCoh_R_count_parsed_holds (dim dv Wv base tOff : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hd : dE.eval env [("T", tb)] = dv) (hW : WE.eval env [("T", tb)] = Wv)
    (hb : basE.eval env [("T", tb)] = base) (ho : offE.eval env [("T", tb)] = tOff) :
    SpecCost env [("T", tb)]
      (elabAt geGadgets [("T", tb)] (off + 6 * dv + 14) env
        (Circ.call "unaryQROMSegCoh"
          [dE, WE, addrE, ancE, pbE, psE, slE, ssE, ctE, basE, offE, cbE] m))
      geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb) :=
  Meaning.SpecCost.intro
    (unaryQROM_elab_cost tb rfl Wv dv base tOff off env env
      dE WE addrE ancE pbE psE slE ssE ctE basE offE cbE m hm hd hW hb ho)
    (unaryQROMSegCoh_R_count_parsed dim dv Wv base tOff tb)

/-! ### §15c ⚠ ANTI-VACUITY AND THE NEGATIVE CONTROLS

★ The witness table is `fun j => (7·j + 3) % 8`, which is NOT bit-symmetric — so the
`W − 1 − j` / `j` reconciliation of §15's leaf is doing work rather than holding by accident. -/

/-- A depth-2 QROM over a 3-bit window at table offset 5: `{ t := 21, toff := 3, cliff := 28,
meas := 3 }`, computed by the elaborator off the artifact. -/
theorem unaryQROMSegCoh_circuit_costs_three_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 28, meas := 3 } := rfl

theorem unaryQROMSegCoh_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] (0 + 6 * 2 + 14) []
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      geQROMReq geDefs 64 (geCtxQ 64 2 3 5 0 (fun j => (7 * j + 3) % 8)) :=
  unaryQROMSegCoh_R_count_parsed_holds 64 2 3 5 0 (fun j => (7 * j + 3) % 8) [] 0
    (.lit 2) (.lit 3) (.lit 0) (.lit 4) (.lit 20) (.lit 1) (.lit 2) (.lit 3) (.lit 30) (.lit 5)
    (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl

/-- ⚠⚠ **AT ZERO FUEL THE CALL SURVIVES AND `Circ.cost?` REFUSES.**  This is what makes the `∃`
inside `SpecCost` load-bearing on THIS unit's own subject term. -/
theorem unaryQROMSegCoh_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "unaryQROMSegCoh"
          [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
           .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A TABLE-BLIND COST IS REFUTED BY THIS VERY COLUMN.**  Had `geCtxQ` been `ctxOf` alone, the
`Σ` would have read every `T[…]` as `0` and the `clifford` key would have come out
`7·(2^d − 1)` — which this says is FALSE whenever the table has a set bit in the window. -/
theorem unaryQROMSegCoh_refutes_a_table_blind_cost (dim dv Wv base tOff : Nat) (tb : Nat → Nat)
    (hnz : qromLeafSum Wv tOff tb base dv ≠ 0) :
    ¬ specCostOK geQROMReq geDefs 64 (geCtxQ dim dv Wv base tOff tb)
        { qromCost Wv tOff tb base dv with cliff := 7 * (2 ^ dv - 1) } := by
  intro h
  have hgood := unaryQROMSegCoh_R_count_parsed dim dv Wv base tOff tb
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffQROM" [.var "d", .var "W", .var "base", .var "tOff"]))
        ∈ geQROMReq.resource := by
    rw [unaryQROMSegCoh_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [qromCost] at h2
  omega

-- §15a/b/c — the recursive column, spec half and weld (2026-08-25)
#print axioms evalF_app4_unfold
#print axioms toffQROM_value
#print axioms measQROM_value
#print axioms cliffQROM_value
#print axioms unaryQROMSegCoh_resource_is_the_parse
#print axioms unaryQROMSegCoh_R_count_parsed
#print axioms unaryQROMSegCoh_R_count_parsed_holds
#print axioms unaryQROMSegCoh_column_is_satisfiable
#print axioms unaryQROMSegCoh_circuit_costs_three_toffoli
#print axioms unaryQROMSegCoh_unelaborated_call_refuses_to_price
#print axioms unaryQROMSegCoh_refutes_a_table_blind_cost

/-! ## §16 ★★★★★★ `mulFromLowConst` — THE NARROW-LOOP FAMILY, AND THE COLUMN §14j SAID WAS MISSING

★ `50b5e466` added a SECOND multiply-accumulate family (`mulAccConstLow` / `mulFromLowConst`) whose
first loop runs to `low` rather than to `bits`, because `cosetPrepFromZero` feeds it a register that
holds `x < 2^cm`.  §14j named exactly what was missing to price it: `mulAccConstLow_elab_cost`,
`mulFromLowConst_elab_cost`, and the four `define` values `toffMulAccConstLow`,
`cliffMulAccConstLow`, `toffMulFromLow`, `cliffMulFromLow`.  This section is those six and nothing
else — **NO NEW RULE**; the fuel is `f + 17`, the SAME as `mulInPlaceConst`, because the descent has
the same depth.

⚠⚠ ONLY THE **FIRST** LOOP NARROWS, and the artifact says so in two places at once: the circuit's
second statement is still `mulAccConst(bits, …)` and the `define` `cliffMulFromLow` still ends in
`cliffMulAccConst(bits, …)`.  A witness that narrowed both would be a DIFFERENT circuit; this column
prices the one that is shipped.

★ THE NUMBER, MEASURED BEFORE ANYTHING WAS PROVED.  At `bits = 3, low = 2, cst = 3, cstInv = 3`
(a genuine inverse pair, `3·3 = 9 ≡ 1 mod 8`) the elaborated circuit prices to
`{ t := 210, toff := 30, cliff := 85 }`:
  * `toffMulFromLow(3,2) = 2·(2·3) + 3·(2·3) = 12 + 18 = 30`, `t = 7·30 = 210`;
  * `cliffMulFromLow(3,3,3,2) = (16+16) + 9 + (16+14+14) = 32 + 9 + 44 = 85`.
`mulFromLowConst_circuit_costs_thirty_toffoli` pins it live. -/

/-! ### §16a THE CONTEXT — FOUR NAMES, AND `low` IS ONE OF THEM

⚠ `mulFromLowConst`'s `resource` line reads `bits`, `low`, `cst` and `cstInv`.  Reusing `geCtxMul`
would have evaluated `low` to `0` (`specFreeName` vacuity) and proved a column about an EMPTY first
loop — a smaller, false number that no build would have flagged. -/
noncomputable def geCtxMulLow (dim bits low cst cstInv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("low", low), ("cst", cst), ("cstInv", cstInv)]

theorem geCtxMulLow_vars (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("low", ((low : ℕ) : ℂ)),
       ("cst", ((cst : ℕ) : ℂ)), ("cstInv", ((cstInv : ℕ) : ℂ))] := rfl

theorem look_lbits (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_llow (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "low" = ((low : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_lcst (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

theorem look_lcstInv (dim bits low cst cstInv : Nat) :
    (geCtxMulLow dim bits low cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxMulLow_vars]

/-! ### §16b THE `*_defines` PINS — `rfl` AGAINST `geGadgets` -/

theorem mulAccConstLow_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulAccConstLow" = some d
      ∧ d.params = ["bits", "low", "cst", "srcBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "low")
            (Circ.call "ctrlAddConst"
              [.var "bits",
               GExpr.mod (GExpr.mul (.var "cst") (GExpr.pow (.lit 2) (.var "i")))
                         (GExpr.pow (.lit 2) (.var "bits")),
               GExpr.add (.var "srcBase") (.var "i"),
               .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ THE SECOND CALL IS `mulAccConst`, NOT `mulAccConstLow` — the narrowing is ONE-SIDED and this
`rfl` pin is where the artifact says so. -/
theorem mulFromLowConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "mulFromLowConst" = some d
      ∧ d.params = ["bits", "low", "cst", "cstInv", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "mulAccConstLow"
              [.var "bits", .var "low", .var "cst", .var "regBase", .var "accBase",
               .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "accYSwapG"
                [.var "bits", .var "regBase", .lit 1, .var "accBase", .lit 1]
                (MapExpr.gen (.var "#i")))
              (Circ.call "mulAccConst"
                [.var "bits",
                 GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                           (GExpr.pow (.lit 2) (.var "bits")),
                 .var "regBase", .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16c THE COST WITNESSES

⚠ SPELLED TO MATCH THE `define` CHAIN'S EVALUATION ORDER, as §14c's note demands: `toff` is
`low * (2 * bits) + bits * (2 * bits)` and NOT `(low + bits) * 2 * bits`. -/

/-- the `low`-wide twin of `mulAccCliffN`.  ⚠ Note the `bits` in `popcN _ bits` does NOT narrow —
only the RANGE does; that is exactly what `cliffMulAccConstLow`'s `Σ i < low` says. -/
def mulAccLowCliffN (bits cst low : Nat) : Nat :=
  ∑ i ∈ Finset.range low,
    (2 * FormalRV.QParamSpec.Grover.popcN ((cst * 2 ^ i) % 2 ^ bits) bits + 4 * bits)

def mulAccConstLowCost (bits low cst : Nat) : Cost :=
  { t := 7 * (low * (2 * bits)), toff := low * (2 * bits), cliff := mulAccLowCliffN bits cst low }

def mulFromLowCliffN (bits cst cstInv low : Nat) : Nat :=
  mulAccLowCliffN bits cst low + 3 * bits + mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits)

def mulFromLowCost (bits low cst cstInv : Nat) : Cost :=
  { t := 7 * (low * (2 * bits) + bits * (2 * bits)),
    toff := low * (2 * bits) + bits * (2 * bits),
    cliff := mulFromLowCliffN bits cst cstInv low }

/-! ### §16d THE PRICING LEMMAS -/

/-- ★★★★★ **THE NARROW VARYING-CELL LOOP.**  Identical to `mulAccConst_elab_cost` except that the
bound expression is `low`; the CELL is the same `ctrlAddConst` at the same moving constant, which is
why the two families share `ctrlAddConstCost`. -/
theorem mulAccConstLow_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE srcBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits low cst : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hlow : lowE.eval eenv aenv = low)
    (hcst : cstE.eval eenv aenv = cst) :
    (elabAt geGadgets aenv (f + 14) eenv
        (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
        0 lenv aenv
      = some (mulAccConstLowCost bits low cst) := by
  subst hbits; subst hlow; subst hcst
  obtain ⟨d, hfind, hparams, hbody⟩ := mulAccConstLow_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit (lowE.eval eenv aenv))
          (Circ.call "ctrlAddConst"
            [.lit (bitsE.eval eenv aenv),
             GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                  (GExpr.pow (.lit 2) (.var "i")))
                       (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
             GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 12) (("i", (0 : Nat) + k) :: eenv)
        (Circ.call "ctrlAddConst"
          [.lit (bitsE.eval eenv aenv),
           GExpr.mod (GExpr.mul (.lit (cstE.eval eenv aenv))
                                (GExpr.pow (.lit 2) (.var "i")))
                     (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
           GExpr.add (.lit (srcBaseE.eval eenv aenv)) (.var "i"),
           .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) := by
    intro k
    rw [Nat.zero_add]
    exact ctrlAddConst_elab_cost (("i", k) :: eenv) lenv f _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ rfl rfl
  show (elabAt geGadgets aenv (f + 12 + 2) eenv
    (Circ.call "mulAccConstLow" [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] m)).costN?
      0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 12) hfind
    [bitsE, lowE, cstE, srcBaseE, accBaseE, addBaseE] hm rfl hsub
    (fun k => ctrlAddConstCost (bitsE.eval eenv aenv)
                ((cstE.eval eenv aenv * 2 ^ k) % 2 ^ (bitsE.eval eenv aenv))) hcell) ?_
  have htrip : (GExpr.lit (lowE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = lowE.eval eenv aenv := by simp [GExpr.eval]
  rw [htrip]
  simp only [Option.some_inj, mulAccConstLowCost, mulAccLowCliffN, ctrlAddConstCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring)
      | rfl
      | trivial
      | simp

theorem mulFromLowConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits low cst cstInv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hlow : lowE.eval eenv aenv = low)
    (hcst : cstE.eval eenv aenv = cst) (hcstInv : cstInvE.eval eenv aenv = cstInv) :
    (elabAt geGadgets aenv (f + 17) eenv
        (Circ.call "mulFromLowConst"
          [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (mulFromLowCost bits low cst cstInv) := by
  subst hbits; subst hlow; subst hcst; subst hcstInv
  obtain ⟨d, hfind, hparams, hbody⟩ := mulFromLowConst_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "mulAccConstLow"
            [.lit (bitsE.eval eenv aenv), .lit (lowE.eval eenv aenv),
             .lit (cstE.eval eenv aenv), .lit (regBaseE.eval eenv aenv),
             .lit (accBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "accYSwapG"
              [.lit (bitsE.eval eenv aenv), .lit (regBaseE.eval eenv aenv), .lit 1,
               .lit (accBaseE.eval eenv aenv), .lit 1]
              (MapExpr.gen (.var "#i")))
            (Circ.call "mulAccConst"
              [.lit (bitsE.eval eenv aenv),
               GExpr.mod (GExpr.sub (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv)))
                                    (.lit (cstInvE.eval eenv aenv)))
                         (GExpr.pow (.lit 2) (.lit (bitsE.eval eenv aenv))),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 16 + 1) eenv
    (Circ.call "mulFromLowConst"
      [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 16) eenv hfind
        [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (mulAccConstLow_elab_cost eenv lenv (f + 1) _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (bitsE.eval eenv aenv) (lowE.eval eenv aenv) (cstE.eval eenv aenv)
      (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval])
      (by first | rfl | simp [GExpr.eval]))
    (FormalRV.QParamSpec.Grover.cost_seq
      (accYSwapG_elab_cost eenv lenv (f + 8) _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (by first | rfl | simp [GExpr.eval]))
      (mulAccConst_elab_cost eenv lenv f _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv)
        ((2 ^ bitsE.eval eenv aenv - cstInvE.eval eenv aenv) % 2 ^ bitsE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval])
        (by first | rfl | simp [GExpr.eval])))) ?_
  simp only [Option.some_inj, mulFromLowCost, mulFromLowCliffN, mulAccConstLowCost,
    mulAccConstCost, accYSwapCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

/-! ### §16e THE SPEC HALF — four `define`s, and the Σ that narrows -/

theorem toffMulAccConstLow_lookup :
    geDefs.find? (fun p => p.1 == "toffMulAccConstLow")
      = some ("toffMulAccConstLow",
              { params := ["bits", "low"],
                body := SExpr.mul (.var "low") (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem toffMulFromLow_lookup :
    geDefs.find? (fun p => p.1 == "toffMulFromLow")
      = some ("toffMulFromLow",
              { params := ["bits", "low"],
                body := SExpr.add (.app "toffMulAccConstLow" [.var "bits", .var "low"])
                                  (.app "toffMulAccConst" [.var "bits"]) }) := rfl

theorem cliffMulAccConstLow_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulAccConstLow")
      = some ("cliffMulAccConstLow",
              { params := ["bits", "cst", "low"],
                body := SExpr.sum "i" (.var "low")
                          (.app "cliffCtrlAddConst"
                            [.var "bits",
                             .mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem cliffMulFromLow_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulFromLow")
      = some ("cliffMulFromLow",
              { params := ["bits", "cst", "cstInv", "low"],
                body := SExpr.add
                          (.add (.app "cliffMulAccConstLow"
                                  [.var "bits", .var "cst", .var "low"])
                                (.mul (.lit 3) (.var "bits")))
                          (.app "cliffMulAccConst"
                            [.var "bits",
                             .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem toffMulAccConstLow_value (F : Nat) (c : Ctx) (B L : SExpr) (bits low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "toffMulAccConstLow" [B, L])
      = ((low * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffMulAccConstLow" "bits" "low" _ toffMulAccConstLow_lookup (F + 1)
        c B L, hB (F + 1), hL (F + 1)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ low (2 * bits) (l2 (F + 1))
    (relocAdder_coef_value F c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem toffMulFromLow_value (F : Nat) (c : Ctx) (B L : SExpr) (bits low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffMulFromLow" [B, L])
      = ((low * (2 * bits) + bits * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffMulFromLow" "bits" "low" _ toffMulFromLow_lookup (F + 2) c B L,
      hB (F + 2), hL (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ (low * (2 * bits)) (bits * (2 * bits))
    (toffMulAccConstLow_value F c1 _ _ bits low l1 l2)
    (toffMulAccConst_value F c1 _ bits l1)

/-- ★★★★★ **THE NARROWED Σ OVER A MOVING CONSTANT** — the spec-side twin of
`mulAccConstLow_elab_cost`.  ⚠ The `Σ`'s bound is `low` and the popcount's WIDTH is still `bits`;
getting that pair the wrong way round is precisely the transcription error the two halves would
never catch separately. -/
theorem cliffMulAccConstLow_value (F : Nat) (c : Ctx) (B Cst L : SExpr) (bits cst low : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "cliffMulAccConstLow" [B, Cst, L])
      = ((mulAccLowCliffN bits cst low : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffMulAccConstLow" "bits" "cst" "low" _ cliffMulAccConstLow_lookup
        (F + 3) c B Cst L, hB (F + 3), hC (F + 3), hL (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("low", ((low : ℕ) : ℂ)) :: c.vars } with hc1
  have ll : c1.lookupVar "low" = ((low : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "low") _ low
      (fun j => 2 * FormalRV.QParamSpec.Grover.popcN ((cst * 2 ^ j) % 2 ^ bits) bits + 4 * bits)
      ?_ ?_).trans ?_
  · rw [evalF_var_any, ll]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mb : ∀ f, SExpr.evalF geDefs f c2 (.var "bits") = ((bits : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mbv : c2.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mc : ∀ f, SExpr.evalF geDefs f c2 (.var "cst") = ((cst : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mi : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harg : ∀ f, SExpr.evalF geDefs f c2
        (.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.var "bits")))
        = (((cst * 2 ^ j) % 2 ^ bits : ℕ) : ℂ) := by
      intro f
      exact evalF_mod_nat geDefs f c2 _ _ (cst * 2 ^ j) (2 ^ bits) (by positivity)
        (evalF_mul_nat geDefs f c2 _ _ cst (2 ^ j) (mc f)
          (evalF_pow_two_var geDefs f c2 "i" j mi))
        (evalF_pow_two_var geDefs f c2 "bits" bits mbv)
    exact cliffCtrlAdd_shape_value F c2 "cliffCtrlAddConst" _ _ bits ((cst * 2 ^ j) % 2 ^ bits)
      cliffCtrlAddConst_lookup mb harg
  · rw [list_map_sum_range]; rfl

/-- ⚠ `hle : cstInv ≤ 2^bits` IS THE BLOCK'S OWN `requires cstInv < 2^bits`, for the reason
`cliffMulInPlace_value` records: `SExpr.evalF` subtracts in ℂ, ℕ truncates at zero. -/
theorem cliffMulFromLow_value (F : Nat) (c : Ctx) (B Cst CstInv L : SExpr)
    (bits cst cstInv low : Nat) (hle : cstInv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c CstInv = ((cstInv : ℕ) : ℂ))
    (hL : ∀ f, SExpr.evalF geDefs f c L = ((low : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffMulFromLow" [B, Cst, CstInv, L])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "cliffMulFromLow" "bits" "cst" "cstInv" "low" _ cliffMulFromLow_lookup
        (F + 4) c B Cst CstInv L, hB (F + 4), hC (F + 4), hI (F + 4), hL (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("cstInv", ((cstInv : ℕ) : ℂ)) :: ("low", ((low : ℕ) : ℂ))
                      :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lbv : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lc : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "cstInv") = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ll : ∀ f, SExpr.evalF geDefs f c1 (.var "low") = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have harg : ∀ f, SExpr.evalF geDefs f c1
      (.mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv")) (.pow (.lit 2) (.var "bits")))
      = (((2 ^ bits - cstInv) % 2 ^ bits : ℕ) : ℂ) := by
    intro f
    exact evalF_mod_nat geDefs f c1 _ _ (2 ^ bits - cstInv) (2 ^ bits) (by positivity)
      (evalF_sub_nat geDefs f c1 _ _ (2 ^ bits) cstInv hle
        (evalF_pow_two_var geDefs f c1 "bits" bits lbv) (li f))
      (evalF_pow_two_var geDefs f c1 "bits" bits lbv)
  show SExpr.evalF geDefs (F + 4) c1 _ = _
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (mulAccLowCliffN bits cst low + 3 * bits)
    (mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits))
    (evalF_add_nat geDefs (F + 4) c1 _ _ (mulAccLowCliffN bits cst low) (3 * bits)
      (cliffMulAccConstLow_value F c1 _ _ _ bits cst low lb lc ll)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 3 bits (evalF_lit_any geDefs (F + 4) c1 3)
        (lb (F + 4))))
    (cliffMulAccConst_value F c1 _ _ bits ((2 ^ bits - cstInv) % 2 ^ bits) lb harg)

/-! ### §16f THE PARSE PIN AND THE COLUMN -/

theorem mulFromLowConst_resource_is_the_parse :
    geMulLowReq.resource =
      [ (ResKey.toffoli, .app "toffMulFromLow" [.var "bits", .var "low"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulFromLow" [.var "bits", .var "low"]))
      , (ResKey.clifford,
         .app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- ★★★★ **`mulFromLowConst`'s `resource` COLUMN HOLDS.**  ⚠ FOUR of the six declared keys are among
the five `specCostOK` constrains (`toffoli`, `t`, `clifford`, `rot`, `meas` — all five of those, in
fact); `qubits` reads as `True` and is the last `trivial`. -/
theorem mulFromLowConst_R_count_parsed (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) :
    specCostOK geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (mulFromLowCost bits low cst cstInv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lbits dim bits low cst cstInv
  have ll : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "low")
      = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_llow dim bits low cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcst dim bits low cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcstInv dim bits low cst cstInv
  have htoff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "toffMulFromLow" [.var "bits", .var "low"])
      = ((low * (2 * bits) + bits * (2 * bits) : ℕ) : ℂ) :=
    toffMulFromLow_value 61 _ _ _ bits low lb ll
  have hcliff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) :=
    cliffMulFromLow_value 59 _ _ _ _ _ bits cst cstInv low hle lb lc li ll
  intro key val hmem
  rw [mulFromLowConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := low * (2 * bits) + bits * (2 * bits)) htoff
  · refine toI_of_natCast_eq (m := 7 * (low * (2 * bits) + bits * (2 * bits))) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq (m := mulFromLowCliffN bits cst cstInv low) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ★★★★★★ **`mulFromLowConst`'s COLUMN, WELDED.** -/
theorem mulFromLowConst_R_count_parsed_holds (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hlow : lowE.eval env [] = low)
    (hcst : cstE.eval env [] = cst) (hcstInv : cstInvE.eval env [] = cstInv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 17) env
        (Circ.call "mulFromLowConst"
          [bitsE, lowE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m))
      geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv) :=
  Meaning.SpecCost.intro
    (mulFromLowConst_elab_cost env env off bitsE lowE cstE cstInvE regBaseE accBaseE addBaseE m hm
      bits low cst cstInv hbits hlow hcst hcstInv)
    (mulFromLowConst_R_count_parsed dim bits low cst cstInv hle)

/-! ### §16g ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`mulFromLowConst` at `bits = 3, low = 2, cst = 3, cstInv = 3, regBase = 0, accBase = 3,
addBase = 6`, `dim = 64`:
`0 < 3` ✓; `0 < 2` ✓; `2 ≤ 3` ✓; `3·3 % 8 = 9 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`);
`3 < 8` ✓; `3 < 8` ✓; `0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ 64` ✓.
★ AND THE `∀ x < 2^low` BINDER IS INHABITED — `2^2 = 4 > 0`, so `x = 0` is admissible; `low = bits`
recovers `mulInPlaceConst`'s statement, which is the sense in which the narrower `requires` is a
RE-DERIVATION and not a dodge. -/

theorem mulFromLowConst_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 17) []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3) :=
  mulFromLowConst_R_count_parsed_holds 64 3 2 3 3 (by norm_num) [] 0
    (.lit 3) (.lit 2) (.lit 3) (.lit 3) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl rfl rfl rfl rfl

/-- ⚠⚠ AND THE NUMBER IS NOT `0`, and it is SMALLER than `mulInPlaceConst`'s at the same width —
`30` Toffoli against `36`, which is the whole content of the narrowing. -/
theorem mulFromLowConst_circuit_costs_thirty_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 210, toff := 30, cliff := 85 } := rfl

theorem mulFromLowConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulFromLowConst"
        [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND `low` IS ONE OF THE THINGS IT REFUSES ON.**  Stated at an
ARBITRARY `Cost`, so it is about the column and not one unlucky number. -/
theorem mulFromLowConst_refutes_a_wrong_clifford (dim bits low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (kc : Cost)
    (hk : kc.cliff ≠ mulFromLowCliffN bits cst cstInv low) :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow dim bits low cst cstInv) kc := by
  intro h
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lbits dim bits low cst cstInv
  have ll : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "low")
      = ((low : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_llow dim bits low cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcst dim bits low cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMulLow dim bits low cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_lcstInv dim bits low cst cstInv
  have hcliff : SExpr.evalF geDefs 64 (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      = ((mulFromLowCliffN bits cst cstInv low : ℕ) : ℂ) :=
    cliffMulFromLow_value 59 _ _ _ _ _ bits cst cstInv low hle lb lc li ll
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])
      ∈ geMulLowReq.resource := by
    rw [mulFromLowConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF geDefs 64
      (geCtxMulLow dim bits low cst cstInv)
      (SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := mulFromLowCliffN bits cst cstInv low) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — at `(3,2,3,3)` the true value is `85`, so `84` is REJECTED. -/
theorem mulFromLowConst_refutes_eightyfour :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3) { cliff := 84 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num) { cliff := 84 }
    (by
      first
        | decide
        | norm_num [mulFromLowCliffN, mulAccLowCliffN, mulAccCliffN,
            FormalRV.QParamSpec.Grover.popcN, Finset.sum_range_succ])

/-- ⚠⚠⚠ **AND THE NARROWING IS LOAD-BEARING, PROVED AS A `¬`.**  `mulInPlaceConst`'s Clifford count
at the same `(bits, cst, cstInv)` is `99`, `mulFromLowConst`'s at `low = 2` is `85`: a column that
re-used the FULL-width `define` for the narrow gadget would be FALSE.  This is the negative control
that the `low` in the `Σ` bound is not decorative. -/
theorem mulFromLowConst_refutes_the_full_width_clifford :
    ¬ specCostOK geMulLowReq geDefs 64 (geCtxMulLow 64 3 2 3 3)
        { cliff := mulInPlaceCliffN 3 3 3 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num)
    { cliff := mulInPlaceCliffN 3 3 3 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulFromLowCliffN, mulAccLowCliffN, mulAccCliffN,
            FormalRV.QParamSpec.Grover.popcN, Finset.sum_range_succ])

-- §16 — the narrow-loop family (2026-08-25)
#print axioms mulAccConstLow_defines
#print axioms mulFromLowConst_defines
#print axioms mulAccConstLow_elab_cost
#print axioms mulFromLowConst_elab_cost
#print axioms toffMulAccConstLow_value
#print axioms toffMulFromLow_value
#print axioms cliffMulAccConstLow_value
#print axioms cliffMulFromLow_value
#print axioms mulFromLowConst_resource_is_the_parse
#print axioms mulFromLowConst_R_count_parsed
#print axioms mulFromLowConst_R_count_parsed_holds
#print axioms mulFromLowConst_column_is_satisfiable
#print axioms mulFromLowConst_circuit_costs_thirty_toffoli
#print axioms mulFromLowConst_unelaborated_call_refuses_to_price
#print axioms mulFromLowConst_refutes_a_wrong_clifford
#print axioms mulFromLowConst_refutes_eightyfour
#print axioms mulFromLowConst_refutes_the_full_width_clifford

/-! ## §17 ✅ `cosetPrepFromZero` — **THE RETRACTED COLUMN, RE-CLOSED AGAINST THE CURRENT ARTIFACT**

§14j retracted this column on 2026-08-25 because commit `50b5e466` replaced `mulInPlaceConst` by
`mulFromLowConst` inside the gadget: the subject CIRCUIT ceased to exist, and five `rfl` pins failed
at once as soon as anything forced a re-parse.  §16 supplies the four `define` values and the two
pricing lemmas §14j named as missing, so the column is re-stated here **about the circuit that is
actually shipped** — the commented-out §14 declarations are left in place as the record of what was
claimed about the old one.

⚠ THE `resource` LINE MOVED TOO: `toffCosetPrep` now takes `(bits, cm)` and `cliffCosetPrep`
delegates to `cliffMulFromLow`.  Both lookups below are `rfl` against the CURRENT parse. -/

theorem cosetPrepFromZero_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cosetPrepFromZero" = some d
      ∧ d.params = ["bits", "cm", "N", "Ninv", "k", "regBase", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "hadamards" [.var "regBase", .var "cm"] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "mulFromLowConst"
                [.var "bits", .var "cm", .var "N", .var "Ninv", .var "regBase", .var "accBase",
                 .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "addConstInto"
                [.var "bits", .var "k", .var "regBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ SPELLED IN THE `define` CHAIN'S ORDER: `toffCosetPrep(bits, cm) = toffMulFromLow(bits, cm)
    + toffRelocAdder(bits)`, i.e. `(cm·(2·bits) + bits·(2·bits)) + 2·bits`. -/
def cosetPrepLowCost (bits cm nn ninv kk : Nat) : Cost :=
  { t := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits),
    toff := cm * (2 * bits) + bits * (2 * bits) + 2 * bits,
    cliff := cm + mulFromLowCliffN bits nn ninv cm
             + (2 * FormalRV.QParamSpec.Grover.popcN kk bits + 4 * bits) }

/-- ★ THE FUEL IS STILL `f + 20`.  `mulFromLowConst` costs the same `+17` as the `mulInPlaceConst`
it replaced — the descent gained a `define` level on the SPEC side, not a call level on the CIRCUIT
side, and saying which is which is the point. -/
theorem cosetPrepFromZero_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (bits cm nn ninv kv : Nat)
    (hbits : bitsE.eval eenv aenv = bits) (hcm : cmE.eval eenv aenv = cm)
    (hnn : nnE.eval eenv aenv = nn) (hni : ninvE.eval eenv aenv = ninv)
    (hk : kE.eval eenv aenv = kv) :
    (elabAt geGadgets aenv (f + 20) eenv
        (Circ.call "cosetPrepFromZero"
          [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv
      = some (cosetPrepLowCost bits cm nn ninv kv) := by
  subst hbits; subst hcm; subst hnn; subst hni; subst hk
  obtain ⟨d, hfind, hparams, hbody⟩ := cosetPrepFromZero_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "hadamards"
            [.lit (regBaseE.eval eenv aenv), .lit (cmE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "mulFromLowConst"
              [.lit (bitsE.eval eenv aenv), .lit (cmE.eval eenv aenv),
               .lit (nnE.eval eenv aenv), .lit (ninvE.eval eenv aenv),
               .lit (regBaseE.eval eenv aenv), .lit (accBaseE.eval eenv aenv),
               .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "addConstInto"
              [.lit (bitsE.eval eenv aenv), .lit (kE.eval eenv aenv),
               .lit (regBaseE.eval eenv aenv), .lit (addBaseE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 19 + 1) eenv
    (Circ.call "cosetPrepFromZero"
      [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 19) eenv hfind
        [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] hm, hsub,
      show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (hadamards_elab_cost eenv lenv (f + 15) _ _ (MapExpr.gen (.var "#i")) rfl
      (cmE.eval eenv aenv) (by first | rfl | simp [GExpr.eval]))
    (FormalRV.QParamSpec.Grover.cost_seq
      (mulFromLowConst_elab_cost eenv lenv f _ _ _ _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (cmE.eval eenv aenv) (nnE.eval eenv aenv) (ninvE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval])
        (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval]))
      (addConstInto_elab_cost eenv lenv (f + 5) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (bitsE.eval eenv aenv) (kE.eval eenv aenv)
        (by first | rfl | simp [GExpr.eval]) (by first | rfl | simp [GExpr.eval])))) ?_
  simp only [Option.some_inj, cosetPrepLowCost, hadamardsCost, mulFromLowCost, mulFromLowCliffN,
    addConstIntoCost, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega | ring | simp

/-! ### §17b THE SPEC HALF — the two `define`s that MOVED -/

theorem toffCosetPrep_lookup :
    geDefs.find? (fun p => p.1 == "toffCosetPrep")
      = some ("toffCosetPrep",
              { params := ["bits", "cm"],
                body := SExpr.add (.app "toffMulFromLow" [.var "bits", .var "cm"])
                                  (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffCosetPrep_lookup :
    geDefs.find? (fun p => p.1 == "cliffCosetPrep")
      = some ("cliffCosetPrep",
              { params := ["bits", "cm", "N", "Ninv", "k"],
                body := SExpr.add
                          (.add (.var "cm")
                                (.app "cliffMulFromLow"
                                  [.var "bits", .var "N", .var "Ninv", .var "cm"]))
                          (.app "cliffAddConstInto" [.var "bits", .var "k"]) }) := rfl

theorem toffCosetPrep_value (F : Nat) (c : Ctx) (B Cm : SExpr) (bits cm : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "toffCosetPrep" [B, Cm])
      = ((cm * (2 * bits) + bits * (2 * bits) + 2 * bits : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "toffCosetPrep" "bits" "cm" _ toffCosetPrep_lookup (F + 3) c B Cm,
      hB (F + 3), hcm (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _
    (cm * (2 * bits) + bits * (2 * bits)) (2 * bits)
    (toffMulFromLow_value F c1 _ _ bits cm l1 l2)
    (relocAdder_coef_value (F + 2) c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem cliffCosetPrep_value (F : Nat) (c : Ctx) (B Cm Nn Ninv K : SExpr)
    (bits cm nn ninv kv : Nat) (hle : ninv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ))
    (hn : ∀ f, SExpr.evalF geDefs f c Nn = ((nn : ℕ) : ℂ))
    (hi : ∀ f, SExpr.evalF geDefs f c Ninv = ((ninv : ℕ) : ℂ))
    (hk : ∀ f, SExpr.evalF geDefs f c K = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffCosetPrep" [B, Cm, Nn, Ninv, K])
      = ((cm + mulFromLowCliffN bits nn ninv cm
          + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits) : ℕ) : ℂ) := by
  rw [evalF_app5_unfold "cliffCosetPrep" "bits" "cm" "N" "Ninv" "k" _ cliffCosetPrep_lookup (F + 5)
        c B Cm Nn Ninv K, hB (F + 5), hcm (F + 5), hn (F + 5), hi (F + 5), hk (F + 5)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ))
                      :: ("N", ((nn : ℕ) : ℂ)) :: ("Ninv", ((ninv : ℕ) : ℂ))
                      :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lcm : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "N") = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lk : ∀ f, SExpr.evalF geDefs f c1 (.var "k") = ((kv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  show SExpr.evalF geDefs (F + 5) c1 _ = _
  refine evalF_add_nat geDefs (F + 5) c1 _ _
    (cm + mulFromLowCliffN bits nn ninv cm)
    (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits)
    (evalF_add_nat geDefs (F + 5) c1 _ _ cm (mulFromLowCliffN bits nn ninv cm)
      (lcm (F + 5))
      (cliffMulFromLow_value F c1 _ _ _ _ bits nn ninv cm hle lb ln li lcm))
    (cliffCtrlAdd_shape_value (F + 2) c1 "cliffAddConstInto" _ _ bits kv
      cliffAddConstInto_lookup lb lk)

/-! ### §17c THE PARSE PIN AND THE COLUMN -/

theorem cosetPrepFromZero_resource_is_the_parse :
    geCosetReq.resource =
      [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits", .var "cm"])
      , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
      , (ResKey.clifford,
         .app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

theorem cosetPrepFromZero_R_count_parsed (dim bits cm nn ninv kv : Nat)
    (hle : ninv ≤ 2 ^ bits) :
    specCostOK geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (cosetPrepLowCost bits cm nn ninv kv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have lcm : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "cm")
      = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have ln : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "N")
      = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have li : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "Ninv")
      = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have lk : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "k")
      = ((kv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
  have htoff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
      = ((cm * (2 * bits) + bits * (2 * bits) + 2 * bits : ℕ) : ℂ) :=
    toffCosetPrep_value 60 _ _ _ bits cm lb lcm
  have hcliff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
      = ((cm + mulFromLowCliffN bits nn ninv cm
          + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits) : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 _ _ _ _ _ _ bits cm nn ninv kv hle lb lcm ln li lk
  intro key val hmem
  rw [cosetPrepFromZero_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := cm * (2 * bits) + bits * (2 * bits) + 2 * bits) htoff
  · refine toI_of_natCast_eq
      (m := 7 * (cm * (2 * bits) + bits * (2 * bits) + 2 * bits)) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq
      (m := cm + mulFromLowCliffN bits nn ninv cm
              + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits)) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

theorem cosetPrepFromZero_R_count_parsed_holds (dim bits cm nn ninv kv : Nat)
    (hle : ninv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hcm : cmE.eval env [] = cm)
    (hnn : nnE.eval env [] = nn) (hni : ninvE.eval env [] = ninv) (hk : kE.eval env [] = kv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 20) env
        (Circ.call "cosetPrepFromZero"
          [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m))
      geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv) :=
  Meaning.SpecCost.intro
    (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE m hm
      bits cm nn ninv kv hbits hcm hnn hni hk)
    (cosetPrepFromZero_R_count_parsed dim bits cm nn ninv kv hle)

/-! ### §17d ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`cosetPrepFromZero` at `bits = 3, cm = 2, N = 5, Ninv = 5, k = 1, regBase = 0, accBase = 3,
addBase = 6`, `dim = 64`:
`0 < 2` ✓; `2 ≤ 3` ✓; `1 < 5` ✓; `5 % 2 = 1` ✓; `5·5 % 8 = 25 % 8 = 1` ✓; `5 < 8` ✓; `5 < 8` ✓;
`0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ 64` ✓.  **EVERY conjunct of the block's own
`requires`, at the same point the live `Circ.cost?` pin measures.** -/

theorem cosetPrepFromZero_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 20) []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geCosetReq geDefs 64 (geCtxCoset 64 3 2 5 5 1) :=
  cosetPrepFromZero_R_count_parsed_holds 64 3 2 5 5 1 (by norm_num) [] 0
    (.lit 3) (.lit 2) (.lit 5) (.lit 5) (.lit 1) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl
    rfl rfl rfl rfl rfl

-- §17 — the re-closed coset-prep column (2026-08-25)
#print axioms cosetPrepFromZero_defines
#print axioms cosetPrepFromZero_elab_cost
#print axioms toffCosetPrep_lookup
#print axioms cliffCosetPrep_lookup
#print axioms toffCosetPrep_value
#print axioms cliffCosetPrep_value
#print axioms cosetPrepFromZero_resource_is_the_parse
#print axioms cosetPrepFromZero_R_count_parsed
#print axioms cosetPrepFromZero_R_count_parsed_holds
#print axioms cosetPrepFromZero_column_is_satisfiable

/-! ## §18 ★★★★★★ `gIdealIQFT` — TWO NESTED VARYING-CELL LOOPS, AND THE FIRST `rot` COLUMN IN THIS
    LANE

⚠⚠ §10.5 RECORDED THIS UNIT AS "the one INDEPENDENT remainder" and named its blocker as SHAPE:
*"its inner loop is `for (m·wExp//nA)·nA ≤ u < m·wExp + i`, a `forRange` whose LOWER bound is
non-zero AND depends on the outer binder, and whose CELL costs `{cliff := 2, t := 2}` at `d = 1` and
`{cliff := 2, rot := 2}` at `d ≥ 2`."*  ★ **EVERY CLAUSE OF THAT IS TRUE AND NONE OF IT IS A
BLOCKER.**  `Grover.cost_unrollAsc_sum` is indexed by the trip number `k`, not by the loop variable,
so a non-zero lower bound is simply an offset inside the cell's own arithmetic; and the case split
is `crzCost`'s, not a new rule's.  The work §10.5 said "was not attempted" is the ARITHMETIC below,
and it is four `Finset` lemmas.

## ★★ THE LADDER, AND WHY THE THREE `define`s ARE THE LINES THEY ARE

Trip `k` of the inner loop sits at `u = lo + k` and its `Rz` index is `d = (m·wExp + i) − u
= L − k`, where `L = ladderLen(wExp, nA, m, i)` is the trip count.  So the angle indices enumerate
`L, L−1, …, 1` — **never `0`** — and `crzCost` splits them in exactly one place:

  * `crzCost 1 = rzCost 2 + rzCost 2 + {cliff := 2} = { t := 2, cliff := 2 }`  (T-class)
  * `crzCost (j+2) = rzCost (j+3) + rzCost (j+3) + {cliff := 2} = { rot := 2, cliff := 2 }`

⇒ per inner loop: `t = 2·min(L,1)` (exactly one trip is at `d = 1`, and none if `L = 0`),
`rot = 2·(L−1)`, `cliff = 2·L`; plus the outer trip's own `H` at `{cliff := 1}`.  Summing over
`i < wExp` gives `tIdealRead`, `rotIdealRead` and `cliffIdealRead = wExp + 2·Σ L` **verbatim** —
the `wExp` in the `clifford` line is the `H` column, which is the sort of thing that only becomes
visible when the two halves are proved equal rather than eyeballed.

⚠ `max(L−1, 0)` IS NOT `evalF_sub_nat`.  At `L = 0` the spec side subtracts in ℂ and gets `−1`; the
`max` is what rescues it, and ℕ-monus agrees only AFTER the `max` is taken.  `evalF_max_sub_one`
below is that step, and it is stated at an ARBITRARY sub-expression rather than assumed away with a
`1 ≤ L` hypothesis that the block's `requires` does not supply (at `i = 0, m·wExp % nA = 0` the
length genuinely IS zero).

## ★ THE NUMBERS, MEASURED BEFORE ANYTHING WAS PROVED

`(wExp, expWire, numMults, nA) = (4, 0, 2, 4)` prices to `{ t := 12, cliff := 32, rot := 12 }`,
which is `Σ_m {tIdealRead, cliffIdealRead, rotIdealRead}` exactly.
`gIdealIQFT_circuit_costs_twelve_rotations` pins it live. -/

/-! ### §18a THE TWO MISSING ℕ BRIDGES — `min` AND A `max` OVER A ℂ SUBTRACTION

⚠ These belong in `QParamSpec/QParamEval.lean` beside `evalF_add_nat`/`evalF_sub_nat`, and are
stated HERE only because this pass owns one file.  **They are general — nothing in either mentions
GE2021** except the `geDefs` instantiation.  Reported as a rail request rather than added behind a
sibling's back. -/

private theorem evalF_min_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF geDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.min A (.lit 1)) = ((min av 1 : ℕ) : ℂ) := by
  rw [evalF_min_any, hA, evalF_lit_any]
  have hre : (((av : ℕ) : ℂ)).re = (av : ℝ) := by simp
  have hre1 : (((1 : ℕ) : ℂ)).re = (1 : ℝ) := by simp
  rw [hre, hre1]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) ≤ 1 := by exact_mod_cast h
    rw [if_pos hr, Nat.min_eq_left h]
  · have hr : ¬ ((av : ℝ) ≤ 1) := by
      intro hc; exact h (by exact_mod_cast hc)
    rw [if_neg hr, show min av 1 = 1 from by omega]

/-- ★★ **`max(A − 1, 0)` IS ℕ-MONUS — AND THE `max` IS WHAT MAKES IT SO.**  Without the `max` the
    two sides genuinely disagree at `A = 0` (ℂ gives `−1`, ℕ gives `0`); with it they agree at
    EVERY `A`, so no side condition is needed and none is invented. -/
private theorem evalF_max_sub_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF geDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.max (.sub A (.lit 1)) (.lit 0)) = ((av - 1 : ℕ) : ℂ) := by
  rw [evalF_max_any, evalF_sub_any, hA, evalF_lit_any, evalF_lit_any]
  have hre : ((((av : ℕ) : ℂ) - (((1 : ℕ) : ℂ)))).re = (av : ℝ) - 1 := by simp
  have hre0 : (((0 : ℕ) : ℂ)).re = (0 : ℝ) := by simp
  rw [hre, hre0]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) - 1 ≤ 0 := by
      have : (av : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    rw [if_pos hr, show av - 1 = 0 from by omega]
  · have h1 : 1 ≤ av := by omega
    have hr : ¬ ((av : ℝ) - 1 ≤ 0) := by
      intro hc
      have : (av : ℝ) ≤ 1 := by linarith
      exact h (by exact_mod_cast this)
    rw [if_neg hr, Nat.cast_sub h1]

/-! ### §18b THE `crzCost` LADDER — the case split, and its four sums

⚠ THE LEAF PRICES ARE QUOTED, NOT INVENTED, and neither moves: `crzCost 0 = { cliff := 3 }` is
frozen (and unreachable here — the ladder never emits index `0`), `rzCost 2 = { t := 1 }`,
`rzCost k = { rot := 1 }` for `k ≥ 3`. -/

private theorem crzCost_one : crzCost 1 = ({ t := 2, cliff := 2 } : Cost) := rfl

private theorem crzCost_ge_two (j : Nat) : crzCost (j + 2) = ({ rot := 2, cliff := 2 } : Cost) :=
  rfl

/-- ⚠ THE PROJECTIONS ARE SEPARATE LEMMAS ON PURPOSE: `omega` does not reduce a structure
projection, so `rw [crzCost_ge_two]` alone leaves `({rot := 2, cliff := 2} : Cost).t` as an opaque
atom and the arithmetic silently stops being provable. -/
private theorem crzCost_one_t : (crzCost 1).t = 2 := rfl
private theorem crzCost_one_rot : (crzCost 1).rot = 0 := rfl
private theorem crzCost_one_cliff : (crzCost 1).cliff = 2 := rfl
private theorem crzCost_ge_two_t (j : Nat) : (crzCost (j + 2)).t = 0 := rfl
private theorem crzCost_ge_two_rot (j : Nat) : (crzCost (j + 2)).rot = 2 := rfl
private theorem crzCost_ge_two_cliff (j : Nat) : (crzCost (j + 2)).cliff = 2 := rfl

/-- ★ A tiny leaf: an elaborated `ctrl q (Rz t k)` at ground indices is `crzCost k` and nothing
    else.  Stated so the ladder proof never has to unfold `Circ.costN?` by hand. -/
private theorem cost_ctrl_Rz_lit (lenv : VarEnv) (aenv : ArrEnv) (a b c : Nat) :
    (Circ.ctrl (GExpr.lit a) (Circ.Rz (GExpr.lit b) (GExpr.lit c))).costN? 0 lenv aenv
      = some (crzCost c) := rfl

/-- ★ **THE REFLECTION.**  The summand's index is `L − k`, which runs DOWN; every sum below is
    stated at `j + 1`, which runs UP.  `Finset.sum_range_reflect` is the whole of the bridge —
    exactly as §15's leaf needed it for `W − 1 − j`. -/
private theorem ladder_reflect (g : Nat → Nat) (L : Nat) :
    ∑ k ∈ Finset.range L, g (L - k) = ∑ j ∈ Finset.range L, g (j + 1) := by
  have h := Finset.sum_range_reflect (fun j => g (j + 1)) L
  rw [← h]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  congr 1
  omega

private theorem crz_t_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).t = 2 * min L 1 := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_t]
          omega

private theorem crz_rot_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).rot = 2 * (L - 1) := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_rot]
          omega

private theorem crz_cliff_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).cliff = 2 * L := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_cliff]
          omega

private theorem crz_toff_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).toff = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  cases j with
  | zero => decide
  | succ j' => rw [show j' + 1 + 1 = j' + 2 from rfl, crzCost_ge_two]

private theorem crz_meas_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).meas = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  cases j with
  | zero => decide
  | succ j' => rw [show j' + 1 + 1 = j' + 2 from rfl, crzCost_ge_two]

/-! ### §18c THE `*_defines` PINS AND THE COST WITNESSES -/

theorem gIdealIQFTRead_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFTRead" = some d
      ∧ d.params = ["wExp", "expWire", "m", "nA"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "wExp")
            (Circ.seq
              (Circ.forRange "u"
                (GExpr.mul (GExpr.div (GExpr.mul (.var "m") (.var "wExp")) (.var "nA"))
                           (.var "nA"))
                (GExpr.add (GExpr.mul (.var "m") (.var "wExp")) (.var "i"))
                (Circ.ctrl (GExpr.add (.var "expWire") (.var "u"))
                  (Circ.Rz
                    (GExpr.add (GExpr.add (.var "expWire")
                                          (GExpr.mul (.var "m") (.var "wExp"))) (.var "i"))
                    (GExpr.sub (GExpr.add (GExpr.mul (.var "m") (.var "wExp")) (.var "i"))
                               (.var "u")))))
              (Circ.H (GExpr.add (GExpr.add (.var "expWire")
                                            (GExpr.mul (.var "m") (.var "wExp"))) (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gIdealIQFT_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFT" = some d
      ∧ d.params = ["wExp", "expWire", "numMults", "nA"]
      ∧ d.body =
          Circ.forRange "m" (.lit 0) (.var "numMults")
            (Circ.call "gIdealIQFTRead"
              [.var "wExp", .var "expWire", .var "m", .var "nA"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- `ladderLen(wExp, nA, m, i)` in ℕ — the inner loop's trip count. -/
def ladderLenN (wExp nA mv i : Nat) : Nat := mv * wExp + i - mv * wExp / nA * nA

/-- one outer trip: an inner ladder of `L` controlled rotations plus one `H`. -/
def idealReadCost (wExp nA mv : Nat) : Cost :=
  { t := 2 * ∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1,
    rot := 2 * ∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1),
    cliff := wExp + 2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i }

def idealIQFTCost (wExp nA numMults : Nat) : Cost :=
  { t := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).t,
    rot := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot,
    cliff := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).cliff }

/-! ### §18d THE PRICING LEMMAS -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE NESTED VARYING-CELL LOOP.**  The inner `forRange`'s lower bound reads the OUTER
binder, and `cost_unrollAsc_sum` does not care: it is indexed by the trip NUMBER. -/
theorem gIdealIQFTRead_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE mE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (wExp nA mv : Nat)
    (hw : wExpE.eval eenv aenv = wExp) (hmv : mE.eval eenv aenv = mv)
    (hn : nAE.eval eenv aenv = nA) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)).costN? 0 lenv aenv
      = some (idealReadCost wExp nA mv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gIdealIQFTRead_defines
  have hsub : d.body.substE (d.params.zip
      ([wExpE, expWireE, mE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit wExp)
          (Circ.seq
            (Circ.forRange "u"
              (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
              (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
              (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
                (Circ.Rz
                  (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
                  (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                             (.var "u")))))
            (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                          (GExpr.mul (.lit mv) (.lit wExp))) (.var "i")))) := by
    rw [hparams, hbody, ← hw, ← hmv, ← hn]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 4) (("i", (0 : Nat) + k) :: eenv)
        (Circ.seq
          (Circ.forRange "u"
            (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
            (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
            (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
              (Circ.Rz
                (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                      (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
                (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                           (.var "u")))))
          (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp)))
                             (.var "i"))))).costN? 0 lenv aenv
      = some ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
                rot := 2 * (ladderLenN wExp nA mv k - 1),
                cliff := 2 * ladderLenN wExp nA mv k + 1 } : Cost) := by
    intro k
    have hL : (GExpr.add (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.var "i")).eval
          (("i", (0 : Nat) + k) :: eenv) aenv
        - (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
            (GExpr.lit nA)).eval (("i", (0 : Nat) + k) :: eenv) aenv
        = ladderLenN wExp nA mv k := by
      simp [GExpr.eval, ladderLenN]
    have hinner : ∀ k2 : Nat,
        (elabAt geGadgets aenv (f + 2)
          (("u", (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp))
                    (GExpr.lit nA)) (GExpr.lit nA)).eval (("i", (0 : Nat) + k) :: eenv) aenv + k2)
            :: ("i", (0 : Nat) + k) :: eenv)
          (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
            (Circ.Rz
              (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                    (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
              (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                         (.var "u"))))).costN? 0 lenv aenv
        = some (crzCost (ladderLenN wExp nA mv k - k2)) := by
      intro k2
      rw [show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_ctrl,
          FormalRV.QParam.elab_Rz, cost_ctrl_Rz_lit]
      congr 2
      simp [GExpr.eval, ladderLenN]
      all_goals omega
    rw [show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (x := ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
               rot := 2 * (ladderLenN wExp nA mv k - 1),
               cliff := 2 * ladderLenN wExp nA mv k } : Cost)) ?_
      (show (elabAt geGadgets aenv (f + 3) (("i", (0 : Nat) + k) :: eenv)
          (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp)))
                             (.var "i")))).costN? 0 lenv aenv
        = some ({ cliff := 1 } : Cost) from rfl)) ?_
    · rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRange, hL]
      refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0
        (fun k2 => crzCost (ladderLenN wExp nA mv k - k2)) hinner _) ?_
      simp only [Option.some_inj, Cost.mk.injEq,
        ladder_reflect (fun j => (crzCost j).t),
        ladder_reflect (fun j => (crzCost j).toff),
        ladder_reflect (fun j => (crzCost j).cliff),
        ladder_reflect (fun j => (crzCost j).rot),
        ladder_reflect (fun j => (crzCost j).meas)]
      exact ⟨crz_t_sum _, crz_toff_sum _, crz_cliff_sum _, crz_rot_sum _, crz_meas_sum _⟩
    · simp only [FormalRV.QParamSpec.Grover.cost_add_eq, Option.some_inj, Cost.mk.injEq]
      and_intros <;> first | rfl | omega | simp
  show (elabAt geGadgets aenv (f + 4 + 2) eenv
    (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [wExpE, expWireE, mE, nAE] hmp rfl hsub
    (fun k => ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
                 rot := 2 * (ladderLenN wExp nA mv k - 1),
                 cliff := 2 * ladderLenN wExp nA mv k + 1 } : Cost)) hcell) ?_
  have htrip : (GExpr.lit wExp).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = wExp := by
    simp [GExpr.eval]
  rw [htrip]
  simp only [Option.some_inj, idealReadCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (trivial; done)
      | (simp; done)
      | (rw [Finset.mul_sum]; done)
      | (rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
             Nat.mul_one, Finset.mul_sum]; omega)

set_option maxHeartbeats 1000000 in
theorem gIdealIQFT_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE numMultsE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (wExp nA numMults : Nat)
    (hw : wExpE.eval eenv aenv = wExp) (hnm : numMultsE.eval eenv aenv = numMults)
    (hn : nAE.eval eenv aenv = nA) :
    (elabAt geGadgets aenv (f + 8) eenv
        (Circ.call "gIdealIQFT" [wExpE, expWireE, numMultsE, nAE] mp)).costN? 0 lenv aenv
      = some (idealIQFTCost wExp nA numMults) := by
  subst hw; subst hnm; subst hn
  obtain ⟨d, hfind, hparams, hbody⟩ := gIdealIQFT_defines
  have hsub : d.body.substE (d.params.zip
      ([wExpE, expWireE, numMultsE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "m" (.lit 0) (.lit (numMultsE.eval eenv aenv))
          (Circ.call "gIdealIQFTRead"
            [.lit (wExpE.eval eenv aenv), .lit (expWireE.eval eenv aenv), .var "m",
             .lit (nAE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 6) (("m", (0 : Nat) + k) :: eenv)
        (Circ.call "gIdealIQFTRead"
          [.lit (wExpE.eval eenv aenv), .lit (expWireE.eval eenv aenv), .var "m",
           .lit (nAE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (idealReadCost (wExpE.eval eenv aenv) (nAE.eval eenv aenv) k) := by
    intro k
    rw [Nat.zero_add]
    exact gIdealIQFTRead_elab_cost (("m", k) :: eenv) lenv f _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ _ rfl rfl rfl
  show (elabAt geGadgets aenv (f + 6 + 2) eenv
    (Circ.call "gIdealIQFT" [wExpE, expWireE, numMultsE, nAE] mp)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 6) hfind
    [wExpE, expWireE, numMultsE, nAE] hmp rfl hsub
    (fun k => idealReadCost (wExpE.eval eenv aenv) (nAE.eval eenv aenv) k) hcell) ?_
  have htrip : (GExpr.lit (numMultsE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = numMultsE.eval eenv aenv := by simp [GExpr.eval]
  rw [htrip]
  simp only [Option.some_inj, idealIQFTCost, idealReadCost, Cost.mk.injEq]
  and_intros <;> first | (trivial; done) | (rfl; done) | (simp; done)

/-! ### §18e THE SPEC HALF — `ladderLen`, and the three `Σ`s over it -/

theorem ladderLen_lookup :
    geDefs.find? (fun p => p.1 == "ladderLen")
      = some ("ladderLen",
              { params := ["wExp", "nA", "m", "i"],
                body := SExpr.sub
                          (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
                          (.mul (.fdiv (.mul (.var "m") (.var "wExp")) (.var "nA"))
                                (.var "nA")) }) := rfl

theorem tIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "tIdealRead")
      = some ("tIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.mul (.lit 2)
                          (.sum "i" (.var "wExp")
                            (.min (.app "ladderLen"
                                    [.var "wExp", .var "nA", .var "m", .var "i"])
                                  (.lit 1))) }) := rfl

theorem rotIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "rotIdealRead")
      = some ("rotIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.mul (.lit 2)
                          (.sum "i" (.var "wExp")
                            (.max (.sub (.app "ladderLen"
                                          [.var "wExp", .var "nA", .var "m", .var "i"])
                                        (.lit 1))
                                  (.lit 0))) }) := rfl

theorem cliffIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "cliffIdealRead")
      = some ("cliffIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.add (.var "wExp")
                          (.mul (.lit 2)
                            (.sum "i" (.var "wExp")
                              (.app "ladderLen"
                                [.var "wExp", .var "nA", .var "m", .var "i"]))) }) := rfl

/-- ⚠ THE `hle` FOR THE `.sub` IS FREE, AND SAYING SO IS THE POINT: `(x / nA) * nA ≤ x` is
`Nat.div_mul_le_self`, so no `requires` conjunct is consumed and the value lemma holds at EVERY
`(wExp, nA, m, i)` — including `nA = 0`, where `evalF_fdiv_nat` and `Nat./` agree on `0`. -/
theorem ladderLen_value (F : Nat) (c : Ctx) (WE NE ME IE : SExpr) (wExp nA mv i : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c IE = ((i : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "ladderLen" [WE, NE, ME, IE])
      = ((ladderLenN wExp nA mv i : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "ladderLen" "wExp" "nA" "m" "i" _ ladderLen_lookup F c WE NE ME IE,
      hW F, hN F, hM F, hI F]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: ("i", ((i : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lii : ∀ f, SExpr.evalF geDefs f c1 (.var "i") = ((i : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have hle : mv * wExp / nA * nA ≤ mv * wExp + i :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _)
  exact evalF_sub_nat geDefs F c1 _ _ (mv * wExp + i) (mv * wExp / nA * nA) hle
    (evalF_add_nat geDefs F c1 _ _ (mv * wExp) i
      (evalF_mul_nat geDefs F c1 _ _ mv wExp (lm F) (lw F)) (lii F))
    (evalF_mul_nat geDefs F c1 _ _ (mv * wExp / nA) nA
      (evalF_fdiv_nat geDefs F c1 _ _ (mv * wExp) nA
        (evalF_mul_nat geDefs F c1 _ _ mv wExp (lm F) (lw F)) (ln F))
      (ln F))

set_option maxHeartbeats 1000000 in
/-- The three `Σ`-over-`ladderLen` value lemmas, one shape.  ⚠ The three bodies differ ONLY in the
summand wrapper (`min _ 1`, `max (_ − 1) 0`, bare), which is exactly the difference between the `t`,
`rot` and `clifford` keys. -/
theorem ladderSum_value (F : Nat) (c : Ctx) (wExp nA mv : Nat)
    (lw : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((wExp : ℕ) : ℂ))
    (ln : ∀ f, SExpr.evalF geDefs f c (.var "nA") = ((nA : ℕ) : ℂ))
    (lm : ∀ f, SExpr.evalF geDefs f c (.var "m") = ((mv : ℕ) : ℂ))
    (lwv : c.lookupVar "wExp" = ((wExp : ℕ) : ℂ))
    (wrap : SExpr → SExpr) (g : Nat → Nat)
    (hwrap : ∀ (c' : Ctx) (A : SExpr) (av : Nat),
      SExpr.evalF geDefs (F + 1) c' A = ((av : ℕ) : ℂ) →
        SExpr.evalF geDefs (F + 1) c' (wrap A) = ((g av : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (.sum "i" (.var "wExp")
          (wrap (.app "ladderLen" [.var "wExp", .var "nA", .var "m", .var "i"])))
      = ((∑ i ∈ Finset.range wExp, g (ladderLenN wExp nA mv i) : ℕ) : ℂ) := by
  refine (evalF_sum_nat geDefs (F + 1) c "i" (.var "wExp") _ wExp
      (fun j => g (ladderLenN wExp nA mv j)) ?_ ?_).trans ?_
  · rw [evalF_var_any, lwv]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "wExp" = c.lookupVar "wExp" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "wExp", lw f]
    have mn : ∀ f, SExpr.evalF geDefs f c2 (.var "nA") = ((nA : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "nA" = c.lookupVar "nA" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "nA", ln f]
    have mm : ∀ f, SExpr.evalF geDefs f c2 (.var "m") = ((mv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "m" = c.lookupVar "m" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "m", lm f]
    have mi : ∀ f, SExpr.evalF geDefs f c2 (.var "i") = ((j : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact hwrap c2 _ (ladderLenN wExp nA mv j)
      (ladderLen_value F c2 _ _ _ _ wExp nA mv j mw mn mm mi)
  · rw [list_map_sum_range]

theorem tIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "tIdealRead" [WE, NE, ME])
      = ((2 * ∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1 : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "tIdealRead" "wExp" "nA" "m" _ tIdealRead_lookup (F + 2) c WE NE ME,
      hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2
    (∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1)
    (evalF_lit_any geDefs (F + 2) c1 2)
    (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv
      (fun A => .min A (.lit 1)) (fun x => min x 1)
      (fun c' A av h => evalF_min_one (F + 2) c' A av h))

theorem rotIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "rotIdealRead" [WE, NE, ME])
      = ((2 * ∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "rotIdealRead" "wExp" "nA" "m" _ rotIdealRead_lookup (F + 2) c WE NE ME,
      hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2
    (∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1))
    (evalF_lit_any geDefs (F + 2) c1 2)
    (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv
      (fun A => .max (.sub A (.lit 1)) (.lit 0)) (fun x => x - 1)
      (fun c' A av h => evalF_max_sub_one (F + 2) c' A av h))

theorem cliffIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "cliffIdealRead" [WE, NE, ME])
      = ((wExp + 2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffIdealRead" "wExp" "nA" "m" _ cliffIdealRead_lookup (F + 2)
        c WE NE ME, hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ wExp
    (2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i)
    (lw (F + 2))
    (evalF_mul_nat geDefs (F + 2) c1 _ _ 2
      (∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i)
      (evalF_lit_any geDefs (F + 2) c1 2)
      (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv (fun A => A) (fun x => x)
        (fun _ _ _ h => h)))

/-! ### §18f THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- ⚠ `gIdealIQFT`'s `resource` line reads `numMults`, `wExp` and `nA`.  A context missing `nA`
would divide by `0` inside `ladderLen` and prove a column about `L = m·wExp + i` — LARGER, not
smaller, so an "it would read as zero" heuristic would not have caught it. -/
noncomputable def geCtxIQ (dim wExp nA numMults : Nat) : Ctx :=
  ctxOf geTopReq dim [("wExp", wExp), ("nA", nA), ("numMults", numMults)]

theorem geCtxIQ_vars (dim wExp nA numMults : Nat) :
    (geCtxIQ dim wExp nA numMults).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((wExp : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ)),
       ("numMults", ((numMults : ℕ) : ℂ))] := rfl

theorem gIdealIQFT_resource_is_the_parse :
    geIQFTReq.resource =
      [ (ResKey.toffoli, .lit 0)
      , (ResKey.t, .sum "m" (.var "numMults")
                     (.app "tIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.clifford, .sum "m" (.var "numMults")
                            (.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.rot, .sum "m" (.var "numMults")
                       (.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.meas, .lit 0)
      , (ResKey.qubits, .mul (.var "numMults") (.var "wExp")) ] := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★ **`gIdealIQFT`'s `resource` COLUMN HOLDS** — and it is this file's FIRST column whose `rot`
key is not `0`. -/
theorem gIdealIQFT_R_count_parsed (dim wExp nA numMults : Nat) :
    specCostOK geIQFTReq geDefs 64 (geCtxIQ dim wExp nA numMults)
      (idealIQFTCost wExp nA numMults) := by
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxIQ dim wExp nA numMults) (.var "wExp")
      = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxIQ_vars]
  have ln : ∀ f, SExpr.evalF geDefs f (geCtxIQ dim wExp nA numMults) (.var "nA")
      = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxIQ_vars]
  have lnm : (geCtxIQ dim wExp nA numMults).lookupVar "numMults" = ((numMults : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, geCtxIQ_vars]
  -- one recipe for all three Σ-over-m keys
  have hsum : ∀ (nm : String) (h : Nat → Nat),
      (∀ (c' : Ctx) (mv : Nat),
        (∀ f, SExpr.evalF geDefs f c' (.var "wExp") = ((wExp : ℕ) : ℂ)) →
        (∀ f, SExpr.evalF geDefs f c' (.var "nA") = ((nA : ℕ) : ℂ)) →
        (∀ f, SExpr.evalF geDefs f c' (.var "m") = ((mv : ℕ) : ℂ)) →
        SExpr.evalF geDefs 64 c' (SExpr.app nm [.var "wExp", .var "nA", .var "m"])
          = ((h mv : ℕ) : ℂ)) →
      SExpr.evalF geDefs 64 (geCtxIQ dim wExp nA numMults)
          (.sum "m" (.var "numMults") (.app nm [.var "wExp", .var "nA", .var "m"]))
        = ((∑ mv ∈ Finset.range numMults, h mv : ℕ) : ℂ) := by
    intro nm h hval
    refine (evalF_sum_nat geDefs 64 (geCtxIQ dim wExp nA numMults) "m" (.var "numMults") _
        numMults h ?_ ?_).trans ?_
    · rw [evalF_var_any, lnm]; simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro j _
      set c2 : Ctx := (geCtxIQ dim wExp nA numMults).withVar "m" ((j : ℕ) : ℂ) with hc2
      have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar, geCtxIQ_vars]
      have mn : ∀ f, SExpr.evalF geDefs f c2 (.var "nA") = ((nA : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar, geCtxIQ_vars]
      have mm : ∀ f, SExpr.evalF geDefs f c2 (.var "m") = ((j : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      exact hval c2 j mw mn mm
    · rw [list_map_sum_range]
  intro key val hmem
  rw [gIdealIQFT_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).t) ?_
    exact hsum "tIdealRead" (fun mv => (idealReadCost wExp nA mv).t)
      (fun c' mv hw hn hm => tIdealRead_value 61 c' _ _ _ wExp nA mv hw hn hm)
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).cliff) ?_
    exact hsum "cliffIdealRead" (fun mv => (idealReadCost wExp nA mv).cliff)
      (fun c' mv hw hn hm => cliffIdealRead_value 61 c' _ _ _ wExp nA mv hw hn hm)
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot) ?_
    exact hsum "rotIdealRead" (fun mv => (idealReadCost wExp nA mv).rot)
      (fun c' mv hw hn hm => rotIdealRead_value 61 c' _ _ _ wExp nA mv hw hn hm)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ★★★★★★ **`gIdealIQFT`'s COLUMN, WELDED.** -/
theorem gIdealIQFT_R_count_parsed_holds (dim wExp nA numMults : Nat) (env : VarEnv) (off : Nat)
    (wExpE expWireE numMultsE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hw : wExpE.eval env [] = wExp) (hnm : numMultsE.eval env [] = numMults)
    (hn : nAE.eval env [] = nA) :
    SpecCost env []
      (elabAt geGadgets [] (off + 8) env
        (Circ.call "gIdealIQFT" [wExpE, expWireE, numMultsE, nAE] mp))
      geIQFTReq geDefs 64 (geCtxIQ dim wExp nA numMults) :=
  Meaning.SpecCost.intro
    (gIdealIQFT_elab_cost env env off wExpE expWireE numMultsE nAE mp hmp wExp nA numMults
      hw hnm hn)
    (gIdealIQFT_R_count_parsed dim wExp nA numMults)

/-! ### §18g ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gIdealIQFT` at `wExp = 4, expWire = 0, numMults = 2, nA = 4`, `dim = 64`:
`0 < nA = 4` ✓; `0 < wExp = 4` ✓; `0 < numMults·wExp − nA = 8 − 4 = 4` ✓; `nA % wExp = 4 % 4 = 0` ✓;
`numMults·wExp − nA = 4 ≤ nA = 4` ✓; `expWire + numMults·wExp = 0 + 8 = 8 ≤ dim = 64` ✓.
★ AND THE POINT IS NOT VACUOUS EITHER: at this witness the `rot` key is `12`, not `0`, so the
column is about a circuit that genuinely contains synthesised rotations. -/

theorem gIdealIQFT_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 8) []
        (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM))
      geIQFTReq geDefs 64 (geCtxIQ 64 4 4 2) :=
  gIdealIQFT_R_count_parsed_holds 64 4 4 2 [] 0
    (.lit 4) (.lit 0) (.lit 2) (.lit 4) MapExpr.idM rfl rfl rfl rfl

/-- ⚠⚠ AND THE NUMBERS ARE NOT `0`.  `{ t := 12, cliff := 32, rot := 12 }` — the pair §10.5 measured
    on 2026-08-25 and could not then prove. -/
theorem gIdealIQFT_circuit_costs_twelve_rotations :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM))
      = some { t := 12, cliff := 32, rot := 12 } := rfl

/-- ★ THE SECOND WIDTH, so the agreement is not a coincidence at one point:
    `(wExp, expWire, numMults, nA) = (2, 0, 3, 2)` gives `{ t := 6, cliff := 12 }` and `rot = 0` —
    at `wExp = 2` every ladder is one rung long, so there is nothing to synthesise. -/
theorem gIdealIQFT_circuit_costs_six_t_at_width_two :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gIdealIQFT" [.lit 2, .lit 0, .lit 3, .lit 2] MapExpr.idM))
      = some { t := 6, cliff := 12 } := rfl

theorem gIdealIQFT_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM) = none := rfl

/-- ⚠⚠ **THE COLUMN CAN REFUSE, AND THE LADDER IS WHAT IT REFUSES ON.**  Stated at an ARBITRARY
`Cost`: a witness whose `rot` is not the Σ over `rotIdealRead` is rejected, which is what separates
a column that reads the ladder LENGTHS from one that only counts gates. -/
theorem gIdealIQFT_refutes_a_wrong_rot (dim wExp nA numMults : Nat) (kc : Cost)
    (hk : kc.rot ≠ ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot) :
    ¬ specCostOK geIQFTReq geDefs 64 (geCtxIQ dim wExp nA numMults) kc := by
  intro h
  have hgood := gIdealIQFT_R_count_parsed dim wExp nA numMults
  have hmem : (ResKey.rot,
      SExpr.sum "m" (.var "numMults")
        (SExpr.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      ∈ geIQFTReq.resource := by
    rw [gIdealIQFT_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [idealIQFTCost] at h2
  exact hk (by exact_mod_cast h2.symm)

/-- ⚠ AND THE CONTROL IS INHABITED — at `(4, 4, 2)` the true `rot` is `12`, so `11` is REJECTED. -/
theorem gIdealIQFT_refutes_eleven_rotations :
    ¬ specCostOK geIQFTReq geDefs 64 (geCtxIQ 64 4 4 2) { rot := 11 } :=
  gIdealIQFT_refutes_a_wrong_rot 64 4 4 2 { rot := 11 } (by decide)

-- §18 — the two nested varying-cell loops, and the first `rot` column (2026-08-25)
#print axioms evalF_min_one
#print axioms evalF_max_sub_one
#print axioms ladder_reflect
#print axioms crz_t_sum
#print axioms crz_rot_sum
#print axioms crz_cliff_sum
#print axioms gIdealIQFTRead_defines
#print axioms gIdealIQFT_defines
#print axioms gIdealIQFTRead_elab_cost
#print axioms gIdealIQFT_elab_cost
#print axioms ladderLen_value
#print axioms ladderSum_value
#print axioms tIdealRead_value
#print axioms rotIdealRead_value
#print axioms cliffIdealRead_value
#print axioms gIdealIQFT_resource_is_the_parse
#print axioms gIdealIQFT_R_count_parsed
#print axioms gIdealIQFT_R_count_parsed_holds
#print axioms gIdealIQFT_column_is_satisfiable
#print axioms gIdealIQFT_circuit_costs_twelve_rotations
#print axioms gIdealIQFT_circuit_costs_six_t_at_width_two
#print axioms gIdealIQFT_unelaborated_call_refuses_to_price
#print axioms gIdealIQFT_refutes_a_wrong_rot
#print axioms gIdealIQFT_refutes_eleven_rotations

/-! ## §19 ★★★★★★ `ge2021Unlookup` — **THE ROOT OF THE REMAINING CHAIN**

§10′ names this the only open LEAF: `gLaRunwayAt` → `gLaRwAtLoaded` → `gMultiplyAddRwLoaded` →
`gModExpIdealLoaded` → `ge2021Ideal` are all downstream of it.  Nothing here is blocked on a rule.

## ★★ WHAT IS NEW, AND WHAT IS NOT

Two gadgets are priced for the first time — `powerProductRelease` and `ge2021UnlookPhaseup` — and
**neither has a `spec` block**, because they are internal.  They are priced directly on the circuit;
there is no column to look for.  Everything else is composition: `Grover.cost_seq` ×4 over §12's
`powerProduct` (twice), the two new lemmas, and §13's `maskedPhaseFlips` under the phaseup loop.

## ★★★ THE TRANSCRIPTION COST §10′ NAMED, PAID

`toffPP_value` / `cliffPP_value` (§12) are stated at `geCtxK`, a ONE-NAME context, and
`ge2021Unlookup`'s line reaches them at the ARGUMENT `halfLo(w)` rather than at a bare `.var "k"`.
So §19b re-derives them `Ctx`-GENERALLY, with the argument an arbitrary `SExpr` carrying a value
hypothesis — the shape `cliffCtrlAdd_shape_value` and `relocAdder_coef_value` already had.  The same
generality is what lets `czMasked_value_gen` be spent UNDER `czUnlookup`'s outer `Σ` binder, which
§13's `geCtxT`-pinned `czMasked_value` cannot be.

## ⚠⚠ ONE HYPOTHESIS IS NEEDED BY ONE HALF ONLY

`powerProduct_elab_cost` carries `1 ≤ k` (§12: at `k = 0` the circuit costs `{cliff := 2}` while
`cliffPP 0 = 1`).  `ge2021Unlookup` calls it at `w//2` and at `w − w//2`, so its CIRCUIT half needs
`2 ≤ w`; its SPEC half needs nothing, and the block's own `requires` says only `0 < w`.  **The
`requires` is NOT narrowed to match** — that would make it unsatisfiable at `w = 1` while proving
nothing.  `ge2021Unlookup_elab_cost` carries `hw2` and `ge2021Unlookup_R_count_parsed` does not.

## ⚠ THE FUEL, COMPUTED FROM THE PARSED BODIES (not guessed, and not "raised until stable")

  * `powerProductRelease_elab_cost` at `f + 10` — `call`, `seq`, two `forRange`s, `seq`, `seq`,
    `cif`, `seq`, `ctrl`, `Rz`;
  * `ge2021UnlookPhaseup_elab_cost` at `f + 12` — `maskedPhaseFlips` at `f + 6`, then
    `seq`/`cif`/`seq`/`seq`, then `cost_call_forRange_sum`'s own `+2`;
  * `ge2021Unlookup_elab_cost` at `f + 16`, the five sub-calls at `f + 7`, `f + 6`, `f`, `f + 1`,
    `f + 1`.
★ `16` clears the measured floor of `14` (`GE2021FuelLadder.lean`, constant in `w`) with margin 2.
⚠ And the floor matters only for MEASURING: these lemmas PROVE the cost, so an under-fuelled
plausible-wrong-number cannot survive them.

## ⚠ THE CONTEXT CARRIES `Tbar`

`geCtxU` is not `ctxOf` alone, for §13's reason: a table-blind context reads every `Tbar[…]` as `0`,
collapses `czUnlookup` and asserts a SMALLER, FALSE `clifford`.
`ge2021Unlookup_refutes_a_table_blind_cost` is that defect made numeric. -/

/-! ### §19a THE CONTEXT — `W`, `w`, `tOff`, and the table -/

noncomputable def geCtxU (dim Wv wv tOffv : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("W", Wv), ("w", wv), ("tOff", tOffv)] with
    arrs := [("Tbar", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxU_vars (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)), ("w", ((wv : ℕ) : ℂ)),
       ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem lookU_W (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem lookU_w (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupVar "w" = ((wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem lookU_tOff (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem geCtxU_lookupTbar (dim Wv wv tOffv : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxU]

/-! ### §19b THE `Ctx`-GENERAL VALUE LEMMAS — §12's two, and the four the halves reach -/

theorem halfLo_lookup :
    geDefs.find? (fun p => p.1 == "halfLo")
      = some ("halfLo", { params := ["w"], body := SExpr.fdiv (.var "w") (.lit 2) }) := rfl

theorem halfHi_lookup :
    geDefs.find? (fun p => p.1 == "halfHi")
      = some ("halfHi",
              { params := ["w"],
                body := SExpr.sub (.var "w") (.fdiv (.var "w") (.lit 2)) }) := rfl

theorem cliffPPRelease_lookup :
    geDefs.find? (fun p => p.1 == "cliffPPRelease")
      = some ("cliffPPRelease",
              { params := ["k"],
                body := SExpr.add (.add (.mul (.lit 5) (.app "toffPP" [.var "k"])) (.var "k"))
                                  (.lit 1) }) := rfl

theorem measPPRelease_lookup :
    geDefs.find? (fun p => p.1 == "measPPRelease")
      = some ("measPPRelease",
              { params := ["k"], body := SExpr.app "toffPP" [.var "k"] }) := rfl

theorem toffPhaseup_lookup :
    geDefs.find? (fun p => p.1 == "toffPhaseup")
      = some ("toffPhaseup",
              { params := ["w"],
                body := SExpr.add (.app "toffPP" [.app "halfLo" [.var "w"]])
                                  (.app "toffPP" [.app "halfHi" [.var "w"]]) }) := rfl

theorem czUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "czUnlookup")
      = some ("czUnlookup",
              { params := ["W", "w", "tOff"],
                body := SExpr.sum "i" (.var "W")
                          (.app "czMasked"
                            [ .app "halfLo" [.var "w"], .app "halfHi" [.var "w"]
                            , .add (.mul (.var "tOff")
                                     (.mul (.var "W")
                                       (.pow (.lit 2) (.app "halfLo" [.var "w"]))))
                                   (.mul (.var "i")
                                     (.pow (.lit 2) (.app "halfLo" [.var "w"]))) ]) }) := rfl

theorem cliffUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "cliffUnlookup")
      = some ("cliffUnlookup",
              { params := ["W", "w", "tOff"],
                body :=
                  SExpr.add
                    (.add
                      (.add
                        (.add
                          (.add (.mul (.lit 2) (.var "W"))
                                (.app "cliffPP" [.app "halfLo" [.var "w"]]))
                          (.app "cliffPP" [.app "halfHi" [.var "w"]]))
                        (.app "cliffPPRelease" [.app "halfLo" [.var "w"]]))
                      (.app "cliffPPRelease" [.app "halfHi" [.var "w"]]))
                    (.mul (.lit 3)
                      (.app "czUnlookup" [.var "W", .var "w", .var "tOff"])) }) := rfl

theorem measUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "measUnlookup")
      = some ("measUnlookup",
              { params := ["W", "w"],
                body := SExpr.add
                          (.add (.var "W") (.app "measPPRelease" [.app "halfLo" [.var "w"]]))
                          (.app "measPPRelease" [.app "halfHi" [.var "w"]]) }) := rfl

/-- `2 ^ A` at an ARBITRARY exponent expression — `evalF_pow_two_var` only sees a `.var`, and
    `czUnlookup`'s offset raises `2` to an `.app`. -/
private theorem evalF_pow_two_gen (F : Nat) (c : Ctx) (A : SExpr) (e : Nat)
    (hA : SExpr.evalF geDefs F c A = ((e : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.pow (.lit 2) A) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, hA, toI_natCast, zpow_natCast]
  push_cast; ring

theorem halfLo_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfLo" [A]) = ((wv / 2 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "halfLo" "w" _ halfLo_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_fdiv_nat geDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs F c1 2)

theorem halfHi_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfHi" [A]) = ((wv - wv / 2 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "halfHi" "w" _ halfHi_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ wv (wv / 2) (Nat.div_le_self wv 2)
    (by rw [evalF_var_any]; exact l1)
    (evalF_fdiv_nat geDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
      (evalF_lit_any geDefs F c1 2))

/-- ★ §12's `toffPP_value`, `Ctx`-GENERAL and at an arbitrary argument.  ⚠ Carries NO hypothesis on
`kv`: `kv + 1 ≤ 2 ^ kv` holds at `0` too. -/
theorem toffPP_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "toffPP" [A]) = ((2 ^ kv - kv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffPP" "k" _ toffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hle : kv + 1 ≤ 2 ^ kv := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h1 : SExpr.evalF geDefs F c1 (.sub (.pow (.lit 2) (.var "k")) (.var "k"))
      = ((2 ^ kv - kv : ℕ) : ℂ) :=
    evalF_sub_nat geDefs F c1 _ _ (2 ^ kv) kv (by omega)
      (evalF_pow_two_var geDefs F c1 "k" kv l1) (by rw [evalF_var_any]; exact l1)
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega) h1
    (evalF_lit_any geDefs F c1 1)

theorem cliffPP_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "cliffPP" [A]) = ((kv + 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs F c1 _ _ kv 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs F c1 1)

theorem cliffPPRelease_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "cliffPPRelease" [A])
      = ((5 * (2 ^ kv - kv - 1) + kv + 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "cliffPPRelease" "k" _ cliffPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 1) c1 _ _ (5 * (2 ^ kv - kv - 1) + kv) 1 ?_
    (evalF_lit_any geDefs (F + 1) c1 1)
  refine evalF_add_nat geDefs (F + 1) c1 _ _ (5 * (2 ^ kv - kv - 1)) kv ?_
    (by rw [evalF_var_any]; exact l1)
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ 5 (2 ^ kv - kv - 1)
    (evalF_lit_any geDefs (F + 1) c1 5)
    (toffPP_value_gen F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1))

theorem measPPRelease_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "measPPRelease" [A])
      = ((2 ^ kv - kv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "measPPRelease" "k" _ measPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact toffPP_value_gen F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **§13's `czMasked_value`, AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s.**

⚠ THIS IS THE WHOLE REASON §19 IS NOT A MECHANICAL COPY OF §13.  `czMasked_value` is pinned to
`geCtxT` and its arguments are the three bare `.var`s, so it CANNOT be spent under `czUnlookup`'s
outer `Σ` binder, where the third argument MOVES with the trip index. -/
theorem czMasked_value_gen (F : Nat) (c : Ctx) (KL KH TO : SExpr) (kL kH tOffv : Nat)
    (tb : Nat → Nat)
    (hKL : SExpr.evalF geDefs (F + 2) c KL = ((kL : ℕ) : ℂ))
    (hKH : SExpr.evalF geDefs (F + 2) c KH = ((kH : ℕ) : ℂ))
    (hTO : SExpr.evalF geDefs (F + 2) c TO = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "czMasked" [KL, KH, TO])
      = ((czMaskedN kL kH tOffv tb : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "czMasked" "kL" "kH" "tOff" _ czMasked_lookup (F + 2) c KL KH TO,
      hKL, hKH, hTO]
  set c1 : Ctx :=
    { c with vars := ("kL", ((kL : ℕ) : ℂ)) :: ("kH", ((kH : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "kL" = ((kL : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "kH" = ((kH : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  refine (evalF_sum_nat geDefs (F + 2) c1 "mL" (.pow (.lit 2) (.var "kL")) _ (2 ^ kL)
      (fun mL => mpfRow tb tOffv kH mL) ?_ ?_).trans ?_
  · rw [evalF_pow_two_var geDefs (F + 2) c1 "kL" kL l1]
    simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "mL" ((j : ℕ) : ℂ) with hc2
    have m2 : c2.lookupVar "kH" = ((kH : ℕ) : ℂ) := by
      have h : c2.lookupVar "kH" = c1.lookupVar "kH" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l2]
    have m3 : c2.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
      have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l3]
    have mL2 : c2.lookupVar "mL" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have marr : ∀ i, c2.lookupArr "Tbar" i = ((tb i : ℕ) : ℂ) := by
      intro i; rw [hc2]; show c1.lookupArr "Tbar" i = _; exact larr i
    refine (evalF_sum_nat geDefs (F + 2) c2 "mH" (.pow (.lit 2) (.var "kH")) _ (2 ^ kH)
        (fun mH => if (tb (tOffv + j)).testBit mH then 1 else 0) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs (F + 2) c2 "kH" kH m2]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro i _
      set c3 : Ctx := c2.withVar "mH" ((i : ℕ) : ℂ) with hc3
      have n3 : c3.lookupVar "mH" = ((i : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have nT : c3.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
        have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, m3]
      have nL : c3.lookupVar "mL" = ((j : ℕ) : ℂ) := by
        have h : c3.lookupVar "mL" = c2.lookupVar "mL" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, mL2]
      have narr : ∀ u, c3.lookupArr "Tbar" u = ((tb u : ℕ) : ℂ) := by
        intro u; rw [hc3]; show c2.lookupArr "Tbar" u = _; exact marr u
      refine evalF_bit_call (F + 1) c3 _ _ (tb (tOffv + j)) i ?_ ?_
      · rw [evalF_idx_any]
        have hidx : SExpr.evalF geDefs (F + 1) c3 (.add (.var "tOff") (.var "mL"))
            = ((tOffv + j : ℕ) : ℂ) :=
          evalF_add_nat geDefs (F + 1) c3 _ _ tOffv j
            (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nL)
        rw [hidx]
        simp only [toN, toI_natCast, Int.toNat_natCast]
        exact narr (tOffv + j)
      · rw [evalF_var_any]; exact n3
    · rw [list_map_sum_range]; rfl
  · rw [list_map_sum_range]; rfl

/-- the outer `Σ` of `czUnlookup`, at the ℕ level. -/
def czUnlookN (Wv kL kH tOffv : Nat) (tb : Nat → Nat) : Nat :=
  ∑ i ∈ Finset.range Wv, czMaskedN kL kH (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL) tb

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE ARRAY-Σ UNDER A BINDER.**  `evalF_sum_nat` on the outer `Σ`, `czMasked_value_gen`
as its cell — the technique §10′ says is applied three times in what remains. -/
theorem czUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (Wv wv tOffv : Nat)
    (tb : Nat → Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TO = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "czUnlookup" [WE, WW, TO])
      = ((czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "czUnlookup" "W" "w" "tOff" _ czUnlookup_lookup (F + 3) c WE WW TO,
      hW (F + 3), hw (F + 3), hTO (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lt : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "W") _ Wv
      (fun i => czMaskedN (wv / 2) (wv - wv / 2)
        (tOffv * (Wv * 2 ^ (wv / 2)) + i * 2 ^ (wv / 2)) tb) ?_ ?_).trans ?_
  · rw [evalF_var_any, lW]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro i _
    set c2 : Ctx := c1.withVar "i" ((i : ℕ) : ℂ) with hc2
    have mW : ∀ f, SExpr.evalF geDefs f c2 (.var "W") = ((Wv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any]
      have h : c2.lookupVar "W" = c1.lookupVar "W" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, lW]
    have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "w") = ((wv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any]
      have h : c2.lookupVar "w" = c1.lookupVar "w" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, lw]
    have mt : ∀ f, SExpr.evalF geDefs f c2 (.var "tOff") = ((tOffv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any]
      have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, lt]
    have mi : ∀ f, SExpr.evalF geDefs f c2 (.var "i") = ((i : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have marr : ∀ j, c2.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
      intro j; rw [hc2]; show c1.lookupArr "Tbar" j = _; exact larr j
    have hlo : SExpr.evalF geDefs (F + 2) c2 (.app "halfLo" [.var "w"]) = ((wv / 2 : ℕ) : ℂ) :=
      halfLo_value (F + 1) c2 _ wv (mw (F + 1))
    refine czMasked_value_gen F c2 _ _ _ (wv / 2) (wv - wv / 2)
      (tOffv * (Wv * 2 ^ (wv / 2)) + i * 2 ^ (wv / 2)) tb hlo
      (halfHi_value (F + 1) c2 _ wv (mw (F + 1))) ?_ marr
    refine evalF_add_nat geDefs (F + 2) c2 _ _
      (tOffv * (Wv * 2 ^ (wv / 2))) (i * 2 ^ (wv / 2)) ?_ ?_
    · exact evalF_mul_nat geDefs (F + 2) c2 _ _ tOffv (Wv * 2 ^ (wv / 2)) (mt (F + 2))
        (evalF_mul_nat geDefs (F + 2) c2 _ _ Wv (2 ^ (wv / 2)) (mW (F + 2))
          (evalF_pow_two_gen (F + 2) c2 _ (wv / 2) hlo))
    · exact evalF_mul_nat geDefs (F + 2) c2 _ _ i (2 ^ (wv / 2)) (mi (F + 2))
        (evalF_pow_two_gen (F + 2) c2 _ (wv / 2) hlo)
  · rw [list_map_sum_range]; rfl

/-- the `clifford` line's ℕ value, SPELLED IN THE `define`'s OWN LEFT-ASSOCIATED ORDER. -/
def cliffUnlookN (Wv wv tOffv : Nat) (tb : Nat → Nat) : Nat :=
  2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
    + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
    + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1)
    + 3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb

def measUnlookN (Wv wv : Nat) : Nat :=
  Wv + (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)

def toffPhaseupN (wv : Nat) : Nat :=
  (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)

theorem toffPhaseup_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffPhaseup" [A])
      = ((toffPhaseupN wv : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffPhaseup" "w" _ toffPhaseup_lookup (F + 2) c A, hA (F + 2)]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ _ _
    (toffPP_value_gen (F + 1) c1 _ (wv / 2) (halfLo_value F c1 _ wv (l1 F)))
    (toffPP_value_gen (F + 1) c1 _ (wv - wv / 2) (halfHi_value F c1 _ wv (l1 F)))

theorem measUnlookup_value (F : Nat) (c : Ctx) (WE WW : SExpr) (Wv wv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "measUnlookup" [WE, WW])
      = ((measUnlookN Wv wv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "measUnlookup" "W" "w" _ measUnlookup_lookup (F + 2) c WE WW,
      hW (F + 2), hw (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 2) c1 _ _
    (Wv + (2 ^ (wv / 2) - wv / 2 - 1)) (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ?_ ?_
  · exact evalF_add_nat geDefs (F + 2) c1 _ _ Wv (2 ^ (wv / 2) - wv / 2 - 1) (lW (F + 2))
      (measPPRelease_value_gen F c1 _ (wv / 2) (halfLo_value F c1 _ wv (lw F)))
  · exact measPPRelease_value_gen F c1 _ (wv - wv / 2) (halfHi_value F c1 _ wv (lw F))

set_option maxHeartbeats 1000000 in
theorem cliffUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (Wv wv tOffv : Nat)
    (tb : Nat → Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TO = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffUnlookup" [WE, WW, TO])
      = ((cliffUnlookN Wv wv tOffv tb : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffUnlookup" "W" "w" "tOff" _ cliffUnlookup_lookup (F + 4) c WE WW TO,
      hW (F + 4), hw (F + 4), hTO (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lt : ∀ f, SExpr.evalF geDefs f c1 (.var "tOff") = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
      + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
      + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1))
    (3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb) ?_ ?_
  · refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
        + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1))
      (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1) ?_
      (cliffPPRelease_value_gen (F + 2) c1 _ (wv - wv / 2)
        (halfHi_value (F + 2) c1 _ wv (lw (F + 2))))
    refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1))
      (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1) ?_
      (cliffPPRelease_value_gen (F + 2) c1 _ (wv / 2)
        (halfLo_value (F + 2) c1 _ wv (lw (F + 2))))
    refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1)) ((wv - wv / 2) + 1) ?_
      (cliffPP_value_gen (F + 3) c1 _ (wv - wv / 2) (halfHi_value (F + 2) c1 _ wv (lw (F + 2))))
    exact evalF_add_nat geDefs (F + 4) c1 _ _ (2 * Wv) (wv / 2 + 1)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 Wv (evalF_lit_any geDefs (F + 4) c1 2) (lW (F + 4)))
      (cliffPP_value_gen (F + 3) c1 _ (wv / 2) (halfLo_value (F + 2) c1 _ wv (lw (F + 2))))
  · exact evalF_mul_nat geDefs (F + 4) c1 _ _ 3
      (czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb)
      (evalF_lit_any geDefs (F + 4) c1 3)
      (czUnlookup_value F c1 _ _ _ Wv wv tOffv tb lW lw lt larr)

/-! ### §19c THE TWO NEW CIRCUITS — `powerProductRelease` and `ge2021UnlookPhaseup`

⚠ NEITHER HAS A `spec` BLOCK.  They are internal to `ge2021Unlookup`; there is no column here and
none is claimed.  ★ `CZ a b` IS `.ctrl a (.Rz b (.lit 0))` (`QParam/GateLang.lean:484`) and a
`.ctrl` costs its body at one more control, so the frozen price is `crzCost 0 = { cliff := 3 }` —
the same leaf §13 spends. -/

/-- the `2^(k−1−i)` half-stride, as the artifact spells it. -/
abbrev pprStride (K I : GExpr) : GExpr := .pow (.lit 2) (.sub (.sub K (.lit 1)) I)

/-- the wire the trip measures.  ⚠ `.var "S"` is the INNER binder, not a parameter. -/
abbrev pprWire (P K I : GExpr) : GExpr := .add (.add P (.var "S")) (pprStride K I)

/-- the record slot, in the ℕ-monus-hostile spelling the `.prog` documents. -/
abbrev pprSlot (CB K I : GExpr) : GExpr :=
  .add (.sub (.add CB (.mul (.sub (.pow (.lit 2) I) (.lit 1)) (.pow (.lit 2) (.sub K I)))) I)
       (.sub (.var "S") (.lit 1))

abbrev pprBody (K A P CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) K
      (Circ.forRange "S" (.lit 1) (pprStride K (.var "i"))
        (Circ.seq (Circ.H (pprWire P K (.var "i")))
          (Circ.seq (Circ.measure (pprWire P K (.var "i")) (pprSlot CB K (.var "i")))
            (Circ.cif (pprSlot CB K (.var "i"))
              (Circ.seq
                (Circ.ctrl (.add P (.var "S"))
                  (Circ.Rz (.sub (.sub (.add A K) (.lit 1)) (.var "i")) (.lit 0)))
                (Circ.X (pprWire P K (.var "i")))))))))
    (Circ.seq
      (Circ.forRange "i" (.lit 0) K
        (Circ.CX (.add A (.var "i")) (.add P (.pow (.lit 2) (.var "i")))))
      (Circ.X P))

theorem powerProductRelease_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "powerProductRelease" = some d
      ∧ d.params = ["k", "addrBase", "ppBase", "cb"]
      ∧ d.body = pprBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ `Σ_{i<m} (2^i − 1) = 2^m − m − 1` — the reflected companion of §12's `sum_two_pow_sub_one`. -/
theorem sum_two_pow_sub_one' (m : Nat) :
    ∑ j ∈ Finset.range m, (2 ^ j - 1) = 2 ^ m - m - 1 := by
  induction m with
  | zero => rfl
  | succ p ih =>
      have hp : p + 1 ≤ 2 ^ p := Nat.succ_le_of_lt Nat.lt_two_pow_self
      rw [Finset.sum_range_succ, ih, show (2 : Nat) ^ (p + 1) = 2 * 2 ^ p by ring]
      omega

/-- ★★ …and the CIRCUIT indexes its inner bound by `k − 1 − i`, so the reconciliation is
`Finset.sum_range_reflect` and nothing else. -/
theorem sum_two_pow_rev_sub_one (kv : Nat) :
    ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) kv]
  exact sum_two_pow_sub_one' kv

def ppReleaseCost (kv : Nat) : Cost :=
  { cliff := 5 * (2 ^ kv - kv - 1) + kv + 1, meas := 2 ^ kv - kv - 1 }

set_option maxHeartbeats 1000000 in
/-- ★★★★ **`powerProductRelease` PRICES TO `cliffPPRelease` / `measPPRelease`.**  ⚠ No hypothesis on
`kv`: at `kv = 0` both loops are empty and the circuit is the single `X`, which is exactly
`5·(2^0 − 0 − 1) + 0 + 1 = 1`.  (Contrast `powerProduct`, which genuinely needs `1 ≤ k`.) -/
theorem powerProductRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE aE pE cE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt geGadgets aenv (f + 10) eenv
        (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv
      = some (ppReleaseCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, aE, pE, cE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = pprBody (.lit (kE.eval eenv aenv)) (.lit (aE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (cE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 9 + 1) eenv
    (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 9) eenv hfind [kE, aE, pE, cE] hm,
      hsub, hkE, show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq]
  have hn : (GExpr.lit kv).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = kv := by
    simp [GExpr.eval]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (x := ({ cliff := 5 * (2 ^ kv - kv - 1), meas := 2 ^ kv - kv - 1 } : Cost))
    (y := ({ cliff := kv + 1 } : Cost)) ?hA ?hB) ?_
  case hA =>
    -- the RELEASE loop: `Σ_{i<k} (2^(k−1−i) − 1)` trips of `{ cliff := 5, meas := 1 }`
    rw [show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0
      (fun i => ({ cliff := 5 * (2 ^ (kv - 1 - i) - 1),
                   meas := 2 ^ (kv - 1 - i) - 1 } : Cost)) ?cell _) ?_
    case cell =>
      intro i
      rw [show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_forRange]
      refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
        ({ cliff := 5, meas := 1 } : Cost) (fun s => rfl) _) ?_
      simp only [pprStride, GExpr.eval, List.find?, Option.some_inj, Cost.mk.injEq]
      and_intros <;> simp <;> omega
    rw [hn]
    have hs : ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 :=
      sum_two_pow_rev_sub_one kv
    have hs5 : ∑ i ∈ Finset.range kv, 5 * (2 ^ (kv - 1 - i) - 1) = 5 * (2 ^ kv - kv - 1) := by
      rw [← Finset.mul_sum, hs]
    simp only [Option.some_inj, Cost.mk.injEq]
    refine ⟨by simp, by simp, hs5, by simp, hs⟩
  case hB =>
    -- the UNCOMPUTE cascade and the seed `X`
    rw [show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (x := ({ cliff := kv } : Cost)) (y := ({ cliff := 1 } : Cost)) ?_ rfl) ?_
    · refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
        ({ cliff := 1 } : Cost) (fun i => rfl) _) ?_
      rw [hn]
      simp only [Option.some_inj, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
    · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
  · simp only [Option.some_inj, ppReleaseCost, FormalRV.QParamSpec.Grover.cost_add_eq,
      Cost.mk.injEq]
    all_goals (and_intros <;> first | trivial | omega)

/-- the measured position wire — `posBase + segStride·(i//segLen) + posStride·(i%segLen)`. -/
abbrev phPos (PB SS SL PS : GExpr) : GExpr :=
  .add (.add PB (.mul SS (.div (.var "i") SL))) (.mul PS (.mod (.var "i") SL))

abbrev phBody (W PB PS SL SS KL KH PL PH TO CB : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) W
    (Circ.seq (Circ.H (phPos PB SS SL PS))
      (Circ.seq (Circ.measure (phPos PB SS SL PS) (.add CB (.var "i")))
        (Circ.cif (.add CB (.var "i"))
          (Circ.seq
            (Circ.call "maskedPhaseFlips"
              [KL, KH, PL, PH,
               .add (.mul TO (.mul W (.pow (.lit 2) KL))) (.mul (.var "i") (.pow (.lit 2) KL))]
              (MapExpr.gen (.var "#i")))
            (Circ.X (phPos PB SS SL PS))))))

theorem ge2021UnlookPhaseup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021UnlookPhaseup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "kL", "kH",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = phBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def phaseupCost (Wv kL kH tOffv : Nat) (tb : Nat → Nat) : Cost :=
  { cliff := 2 * Wv + 3 * czUnlookN Wv kL kH tOffv tb, meas := Wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE VARYING CELL IS A CALL WHOSE THIRD ARGUMENT MOVES.**  §13's
`maskedPhaseFlips_elab_cost` is already stated at TWO environments and at arbitrary argument
`GExpr`s, so `cost_call_forRange_sum` instantiates it directly and `costN?_env_congr` is NOT on this
path — measured, not assumed. -/
theorem ge2021UnlookPhaseup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE kLE kHE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (Wv kL kH tOffv : Nat)
    (hW : WE.eval eenv aenv = Wv) (hkL : kLE.eval eenv aenv = kL)
    (hkH : kHE.eval eenv aenv = kH) (hto : toE.eval eenv aenv = tOffv) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (phaseupCost Wv kL kH tOffv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021UnlookPhaseup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = phBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
          (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv)) (.lit (kLE.eval eenv aenv))
          (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv)) (.lit (phE.eval eenv aenv))
          (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv ((f + 10) + 2) eenv
    (Circ.call "ge2021UnlookPhaseup"
      [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 10) hfind
    [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] hm rfl hsub
    (fun i => ({ cliff := 2 + 3 * czMaskedN kL kH (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL) tb,
                 meas := 1 } : Cost)) ?cell) ?_
  case cell =>
    intro i
    rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_cif,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_seq]
    have hmpf := maskedPhaseFlips_elab_cost (aenv := aenv)
      (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv) lenv f
      (.lit (kLE.eval eenv aenv)) (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
      (.lit (phE.eval eenv aenv))
      (.add (.mul (.lit (toE.eval eenv aenv))
              (.mul (.lit (WE.eval eenv aenv)) (.pow (.lit 2) (.lit (kLE.eval eenv aenv)))))
            (.mul (.var "i") (.pow (.lit 2) (.lit (kLE.eval eenv aenv)))))
      (MapExpr.gen (.var "#i")) rfl tb hT kL kH
      (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL)
      (by simpa [GExpr.eval] using hkL) (by simpa [GExpr.eval] using hkH)
      (by simp [GExpr.eval, hkL, hW, hto])
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ meas := 1 } : Cost)) rfl
        (show (Circ.cif _ (Circ.seq
            (elabAt geGadgets aenv (f + 6)
              (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv)
              (Circ.call "maskedPhaseFlips" _ (MapExpr.gen (.var "#i"))))
            (elabAt geGadgets aenv (f + 6)
              (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv) (Circ.X _)))).costN? 0 lenv aenv
          = some ({ cliff := 3 * czMaskedN kL kH (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL) tb + 1 }
                    : Cost) from ?_))) ?_
    · show (Circ.seq _ _).costN? 0 lenv aenv = _
      refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq hmpf
        (show (elabAt geGadgets aenv (f + 6)
            (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv)
            (Circ.X (phPos (.lit (pbE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
              (.lit (slE.eval eenv aenv)) (.lit (psE.eval eenv aenv))))).costN? 0 lenv aenv
          = some ({ cliff := 1 } : Cost) from rfl)) ?_
      simp only [Option.some_inj, maskedPhaseFlipsCost,
        FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
    · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
  · have hn : (GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
        - (GExpr.lit 0).eval eenv aenv = Wv := by simp [GExpr.eval, hW]
    rw [hn]
    simp only [Option.some_inj, phaseupCost, czUnlookN, Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum]
    omega

/-! ### §19d THE COMPOSITION — five calls, right-nested -/

abbrev unlookBody (W PB PS SL SS WW AB PL PH TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "powerProduct" [.div WW (.lit 2), AB, PL] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "powerProduct"
        [.sub WW (.div WW (.lit 2)), .add AB (.div WW (.lit 2)), PH]
        (MapExpr.gen (.var "#i")))
      (Circ.seq
        (Circ.call "ge2021UnlookPhaseup"
          [W, PB, PS, SL, SS, .div WW (.lit 2), .sub WW (.div WW (.lit 2)), PL, PH, TO, CB]
          (MapExpr.gen (.var "#i")))
        (Circ.seq
          (Circ.call "powerProductRelease"
            [.div WW (.lit 2), AB, PL, .add CB W] (MapExpr.gen (.var "#i")))
          (Circ.call "powerProductRelease"
            [.sub WW (.div WW (.lit 2)), .add AB (.div WW (.lit 2)), PH,
             .add (.add CB W)
               (.sub (.sub (.pow (.lit 2) (.div WW (.lit 2))) (.div WW (.lit 2))) (.lit 1))]
            (MapExpr.gen (.var "#i"))))))

theorem ge2021Unlookup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021Unlookup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = unlookBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def unlookCost (Wv wv tOffv : Nat) (tb : Nat → Nat) : Cost :=
  { t := 7 * toffPhaseupN wv, toff := toffPhaseupN wv,
    cliff := cliffUnlookN Wv wv tOffv tb, meas := measUnlookN Wv wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE FIVE-WAY `.seq`, PRICED.**  ⚠ `hw2 : 2 ≤ wv` is the CIRCUIT half's hypothesis
only — see §19's header. -/
theorem ge2021Unlookup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (Wv wv tOffv : Nat)
    (hW : WE.eval eenv aenv = Wv) (hw : wE.eval eenv aenv = wv)
    (hto : toE.eval eenv aenv = tOffv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 16) eenv
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (unlookCost Wv wv tOffv tb) := by
  subst hW; subst hw; subst hto
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021Unlookup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = unlookBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
          (.lit (psE.eval eenv aenv)) (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
          (.lit (wE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 15 + 1) eenv
    (Circ.call "ge2021Unlookup"
      [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 15) eenv hfind
        [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] hm, hsub,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (powerProduct_elab_cost eenv lenv (f + 7) _ _ _ (MapExpr.gen (.var "#i")) rfl
      (wE.eval eenv aenv / 2) rfl (by omega))
    (FormalRV.QParamSpec.Grover.cost_seq
      (powerProduct_elab_cost eenv lenv (f + 6) _ _ _ (MapExpr.gen (.var "#i")) rfl
        (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl (by omega))
      (FormalRV.QParamSpec.Grover.cost_seq
        (ge2021UnlookPhaseup_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl tb hT
          (WE.eval eenv aenv) (wE.eval eenv aenv / 2)
          (wE.eval eenv aenv - wE.eval eenv aenv / 2) (toE.eval eenv aenv) rfl rfl rfl rfl)
        (FormalRV.QParamSpec.Grover.cost_seq
          (powerProductRelease_elab_cost eenv lenv (f + 1) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl (wE.eval eenv aenv / 2) rfl)
          (powerProductRelease_elab_cost eenv lenv (f + 1) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl
            (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl))))) ?_
  simp only [Option.some_inj, unlookCost, toffPhaseupN, cliffUnlookN, measUnlookN,
    powerProductCost, ppReleaseCost, phaseupCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

/-! ### §19e THE PARSE PIN AND THE COLUMN -/

theorem ge2021Unlookup_resource_is_the_parse :
    geUnlookReq.resource =
      [ (ResKey.toffoli, .app "toffPhaseup" [.var "w"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPhaseup" [.var "w"]))
      , (ResKey.clifford, .app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measUnlookup" [.var "W", .var "w"]) ] := rfl

/-- ★★★★ **`ge2021Unlookup`'s `resource` COLUMN HOLDS.**  All FIVE declared keys are `specCostOK`
keys, so nothing here reads as `True`.  ⚠ NO hypothesis on `wv` — the SPEC half is true at every
width, including the `wv = 1` the circuit half cannot price. -/
theorem ge2021Unlookup_R_count_parsed (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (unlookCost Wv wv tOffv tb) := by
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv tb) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_W dim Wv wv tOffv tb
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv tb) (.var "w")
      = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_w dim Wv wv tOffv tb
  have lt : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv tb) (.var "tOff")
      = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_tOff dim Wv wv tOffv tb
  have larr : ∀ j, (geCtxU dim Wv wv tOffv tb).lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) :=
    geCtxU_lookupTbar dim Wv wv tOffv tb
  have htoff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (SExpr.app "toffPhaseup" [.var "w"]) = ((toffPhaseupN wv : ℕ) : ℂ) :=
    toffPhaseup_value 61 _ _ wv lw
  have hcliff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (SExpr.app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      = ((cliffUnlookN Wv wv tOffv tb : ℕ) : ℂ) :=
    cliffUnlookup_value 59 _ _ _ _ Wv wv tOffv tb lW lw lt larr
  have hmeas : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (SExpr.app "measUnlookup" [.var "W", .var "w"]) = ((measUnlookN Wv wv : ℕ) : ℂ) :=
    measUnlookup_value 61 _ _ _ Wv wv lW lw
  intro key val hmem
  rw [ge2021Unlookup_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffPhaseupN wv) htoff
  · refine toI_of_natCast_eq (m := 7 * toffPhaseupN wv) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffPhaseupN wv : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := cliffUnlookN Wv wv tOffv tb) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', unlookCost])
  · exact toI_of_natCast_eq (m := measUnlookN Wv wv) hmeas

/-- ★★★★★★ **THE COLUMN, WELDED.** -/
theorem ge2021Unlookup_R_count_parsed_holds (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hW : WE.eval env [("Tbar", tb)] = Wv) (hw : wE.eval env [("Tbar", tb)] = wv)
    (hto : toE.eval env [("Tbar", tb)] = tOffv) :
    SpecCost env [("Tbar", tb)]
      (elabAt geGadgets [("Tbar", tb)] (off + 16) env
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m))
      geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb) :=
  Meaning.SpecCost.intro
    (ge2021Unlookup_elab_cost env env off WE pbE psE slE ssE wE abE plE phE toE cbE m hm tb rfl
      Wv wv tOffv hW hw hto hw2)
    (ge2021Unlookup_R_count_parsed dim Wv wv tOffv tb)

/-! ### §19f ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`ge2021Unlookup` at `W = 3, posBase = 20, posStride = 1, segLen = 3, segStride = 3, w = 2,
addrBase = 0, ppLow = 2, ppHigh = 4, tOff = 0, cb = 0`, `dim = 64`, table `fun j => (7j+3)%8`.
`halfLo 2 = 1`, `halfHi 2 = 1`, `2^1 = 2`, and `posWire(20,1,3,3,i) = 20 + 3·(i//3) + 1·(i%3)`
gives `20, 21, 22`:

* `0 < W` — `0 < 3` ✓ · `0 < w` — `0 < 2` ✓ · `0 < segLen` — `0 < 3` ✓ · `0 < posStride` ✓;
* the position wires are pairwise distinct — `{20,21,22}` ✓;
* `posWire u ≠ ppLow + S` for `S < 2` — `{20,21,22} ∩ {2,3} = ∅` ✓;
* `posWire u ≠ ppHigh + S` for `S < 2` — `{20,21,22} ∩ {4,5} = ∅` ✓;
* `posWire u ≠ addrBase + j` for `j < 2` — `{20,21,22} ∩ {0,1} = ∅` ✓;
* `posWire u < dim` — `22 < 64` ✓;
* `addrBase + w ≤ ppLow` — `0 + 2 ≤ 2` ✓;
* `ppLow + 2^halfLo(w) ≤ ppHigh` — `2 + 2 ≤ 4` ✓;
* `ppHigh + 2^halfHi(w) ≤ dim` — `4 + 2 = 6 ≤ 64` ✓.

★ And `2 ≤ w` — the CIRCUIT half's extra hypothesis — holds at `w = 2`, so the witness is a point
BOTH halves admit.  ⚠ The cost is NONZERO on two keys (`cliff := 35`, `meas := 3`), read off the
elaborator, not asserted. -/

theorem ge2021Unlookup_circuit_costs_thirtyfive_clifford :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = some { cliff := 35, meas := 3 } := rfl

/-- ★ THE SECOND WIDTH — `w = 4, W = 5, tOff = 1`, where the Toffoli and `t` keys are NONZERO too
(`halfLo 4 = halfHi 4 = 2`, `toffPP 2 = 1`). -/
theorem ge2021Unlookup_circuit_costs_two_toffoli_at_width_four :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 60 []
        (Circ.call "ge2021Unlookup"
          [.lit 5, .lit 40, .lit 1, .lit 5, .lit 5, .lit 4, .lit 0, .lit 4, .lit 8, .lit 1,
           .lit 0] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 128, meas := 7 } := rfl

theorem ge2021Unlookup_column_is_satisfiable :
    SpecCost [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] (0 + 16) []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      geUnlookReq geDefs 64 (geCtxU 64 3 2 0 (fun j => (7 * j + 3) % 8)) :=
  ge2021Unlookup_R_count_parsed_holds 64 3 2 0 (fun j => (7 * j + 3) % 8) (by omega) [] 0
    (.lit 3) (.lit 20) (.lit 1) (.lit 3) (.lit 3) (.lit 2) (.lit 0) (.lit 2) (.lit 4) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl rfl

/-! ### §19g ⚠⚠ THE NEGATIVE CONTROLS -/

/-- ⚠⚠ **AT ZERO FUEL THE CALL SURVIVES AND `Circ.cost?` REFUSES** — which is what makes the `∃`
inside `SpecCost` load-bearing on THIS unit's own subject term. -/
theorem ge2021Unlookup_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A TABLE-BLIND COST IS REFUTED BY THIS VERY COLUMN.**  Had `geCtxU` been `ctxOf` alone, the
`Σ` inside `czUnlookup` would have read every `Tbar[…]` as `0` and the `clifford` key would have come
out `cliffUnlookN` with its `3·czUnlookup` term deleted — which this says is FALSE whenever the
window has a set bit. -/
theorem ge2021Unlookup_refutes_a_table_blind_cost (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hnz : czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb ≠ 0) :
    ¬ specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb)
        { unlookCost Wv wv tOffv tb with
          cliff := cliffUnlookN Wv wv tOffv tb
                     - 3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb } := by
  intro h
  have hgood := ge2021Unlookup_R_count_parsed dim Wv wv tOffv tb
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffUnlookup" [.var "W", .var "w", .var "tOff"]))
        ∈ geUnlookReq.resource := by
    rw [ge2021Unlookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [unlookCost, cliffUnlookN] at h2
  omega

/-- ⚠ …and a cost that gets the `meas` key wrong by the two `powerProductRelease` bands is refuted
too.  ★ `measUnlookup` is `W + measPPRelease(halfLo) + measPPRelease(halfHi)`, and the second and
third summands are exactly what the `.prog`'s own §RECORD note says had to be added to every
stride. -/
theorem ge2021Unlookup_refutes_a_release_blind_meas (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hnz : (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ≠ 0) :
    ¬ specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb)
        { unlookCost Wv wv tOffv tb with meas := Wv } := by
  intro h
  have hgood := ge2021Unlookup_R_count_parsed dim Wv wv tOffv tb
  have hmem : (ResKey.meas, (SExpr.app "measUnlookup" [.var "W", .var "w"]))
      ∈ geUnlookReq.resource := by
    rw [ge2021Unlookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [unlookCost, measUnlookN] at h2
  omega

-- §19 — the root of the remaining chain (2026-08-25)
#print axioms halfLo_value
#print axioms halfHi_value
#print axioms toffPP_value_gen
#print axioms cliffPP_value_gen
#print axioms cliffPPRelease_value_gen
#print axioms measPPRelease_value_gen
#print axioms czMasked_value_gen
#print axioms czUnlookup_value
#print axioms cliffUnlookup_value
#print axioms measUnlookup_value
#print axioms toffPhaseup_value
#print axioms powerProductRelease_defines
#print axioms powerProductRelease_elab_cost
#print axioms ge2021UnlookPhaseup_defines
#print axioms ge2021UnlookPhaseup_elab_cost
#print axioms ge2021Unlookup_defines
#print axioms ge2021Unlookup_elab_cost
#print axioms ge2021Unlookup_resource_is_the_parse
#print axioms ge2021Unlookup_R_count_parsed
#print axioms ge2021Unlookup_R_count_parsed_holds
#print axioms ge2021Unlookup_column_is_satisfiable
#print axioms ge2021Unlookup_circuit_costs_thirtyfive_clifford
#print axioms ge2021Unlookup_circuit_costs_two_toffoli_at_width_four
#print axioms ge2021Unlookup_unelaborated_call_refuses_to_price
#print axioms ge2021Unlookup_refutes_a_table_blind_cost
#print axioms ge2021Unlookup_refutes_a_release_blind_meas

/-! ## §20 ★★★★★★ `gLaRunwayAt` — **THE LOOKUP-ADDITION, AND THE FIRST COLUMN OVER *TWO* TABLES**

Three-way `.seq` of calls, and after §19 all three sub-columns are proved: `unaryQROMSegCoh` ✅ §15,
`gRunwayAdd` ✅ §11, `ge2021Unlookup` ✅ §19.

## ⚠⚠ THE CONTEXT CARRIES `T` **AND** `Tbar` — TWO TABLES, READ BY TWO DIFFERENT SUB-UNITS

`cliffQROM` reads `T` (the lookup table) and `cliffUnlookup` reads `Tbar` (the unlookup mask).  A
context carrying only one of them silently reads the other as the constant `0` — the
`arrRowPop_is_not_table_blind` defect, now with two ways to happen.  `geCtxL` carries both, the
circuit's `ArrEnv` carries both, and `gLaRunwayAt_refutes_a_qrom_table_blind_cost` /
`_refutes_an_unlookup_table_blind_cost` are the two checks that each `Σ` is load-bearing
SEPARATELY.

## ★★ THE TRANSCRIPTION COST AGAIN — §15's THREE VALUE LEMMAS ARE PINNED TO `geCtxQ`

`toffQROM_value` / `measQROM_value` / `cliffQROM_value` are stated at `geCtxQ`, a four-name context
whose only array is `T`, and `gLaRunwayAt`'s line reaches `cliffQROM` at the ARGUMENTS
`(w, W, 0, tOff)` — a literal `0` for `base`, and in a context that also carries `Tbar`.  §20a
re-derives all three `Ctx`-GENERALLY, exactly as §19b did for §12's and §13's.  Likewise §11's
`runwayAdd_value` (pinned to `geCtxR`).

## ⚠ ONE NONLINEAR STEP, AND IT IS WHY `runwayAddCost` IS SPELLED THE WAY IT IS

The `t` key needs `pc·(14·pl) = 7·(pc·(2·pl))`, which is NONLINEAR in `pc` and `pl` and which
`omega` refuses.  §11's docstring already explains that `runwayAddCost` is spelled `pc * (14 * pl)`
so that ITS last step is structural; here the identity is handed to `omega` as a `ring`-proved
hypothesis, so `omega` sees two atoms related by a factor of 7 and stays linear.

## ⚠ THE FUEL IS `f + 6·w + 20`, and the sub-calls sit at `f + 4` (QROM, whose own `+6·d+14` is
the composition slack §15 was stated for), `f + 6·w + 6` (`gRunwayAdd`) and `f + 6·w + 1` (§19).
That clears the ladder's measured floor of `6·w + 6` with margin 14.

## ⚠ `2 ≤ w` IS INHERITED FROM §19's CIRCUIT HALF, NOT ADDED HERE

`gLaRunwayAt`'s own `requires` says `0 < w`; `ge2021Unlookup_elab_cost` needs `2 ≤ w` because
`powerProduct` does.  The SPEC half (`gLaRunwayAt_R_count_parsed`) carries no width hypothesis. -/

/-! ### §20a THE `Ctx`-GENERAL VALUE LEMMAS §15 AND §11 COULD NOT SUPPLY -/

/-- …and at a SIX-parameter `define`.  `cliffLookupAdd` is this file's first. -/
theorem evalF_app6_unfold (nm p1 p2 p3 p4 p5 p6 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5, p6], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E)
                            :: (p6, SExpr.evalF geDefs F c G) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

theorem toffQROM_value_gen (F : Nat) (c : Ctx) (D : SExpr) (dv : Nat)
    (hD : SExpr.evalF geDefs F c D = ((dv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "toffQROM" [D]) = ((2 ^ dv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffQROM" "d" _ toffQROM_lookup F c D, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs F c1 "d" dv l1) (evalF_lit_any geDefs F c1 1)

theorem measQROM_value_gen (F : Nat) (c : Ctx) (D : SExpr) (dv : Nat)
    (hD : SExpr.evalF geDefs F c D = ((dv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "measQROM" [D]) = ((2 ^ dv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "measQROM" "d" _ measQROM_lookup F c D, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs F c1 "d" dv l1) (evalF_lit_any geDefs F c1 1)

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **§15's `cliffQROM_value`, AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENTS.**  The `base`
argument is a literal `0` at every call site inside `gLaRunwayAt`, which a `geCtxQ`-pinned lemma
cannot express. -/
theorem cliffQROM_value_gen (F : Nat) (c : Ctx) (D WE BE TOE : SExpr)
    (dv Wv base tOffv : Nat) (tb : Nat → Nat)
    (hD : SExpr.evalF geDefs (F + 2) c D = ((dv : ℕ) : ℂ))
    (hW : SExpr.evalF geDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hB : SExpr.evalF geDefs (F + 2) c BE = ((base : ℕ) : ℂ))
    (hTO : SExpr.evalF geDefs (F + 2) c TOE = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "T" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "cliffQROM" [D, WE, BE, TOE])
      = ((7 * (2 ^ dv - 1) + qromLeafSum Wv tOffv tb base dv : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "cliffQROM" "d" "W" "base" "tOff" _ cliffQROM_lookup (F + 2) c D WE BE TOE,
      hD, hW, hB, hTO]
  set c1 : Ctx :=
    { c with vars := ("d", ((dv : ℕ) : ℂ)) :: ("W", ((Wv : ℕ) : ℂ)) :: ("base", ((base : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "base" = ((base : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  have hleft : SExpr.evalF geDefs (F + 2) c1
      (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
      = ((7 * (2 ^ dv - 1) : ℕ) : ℂ) :=
    evalF_mul_nat geDefs (F + 2) c1 _ _ 7 (2 ^ dv - 1) (evalF_lit_any geDefs (F + 2) c1 7)
      (evalF_sub_nat geDefs (F + 2) c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
        (evalF_pow_two_var geDefs (F + 2) c1 "d" dv l1) (evalF_lit_any geDefs (F + 2) c1 1))
  have hright : SExpr.evalF geDefs (F + 2) c1
      (.sum "a" (.pow (.lit 2) (.var "d"))
        (.sum "j" (.var "W")
          (.app "bit" [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")), .var "j"])))
      = ((qromLeafSum Wv tOffv tb base dv : ℕ) : ℂ) := by
    refine (evalF_sum_nat geDefs (F + 2) c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
        (fun a => popW Wv (tb (tOffv + base + a))) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs (F + 2) c1 "d" dv l1]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro a _
      set c2 : Ctx := c1.withVar "a" ((a : ℕ) : ℂ) with hc2
      have m2 : c2.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
        have h : c2.lookupVar "W" = c1.lookupVar "W" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l2]
      have m3 : c2.lookupVar "base" = ((base : ℕ) : ℂ) := by
        have h : c2.lookupVar "base" = c1.lookupVar "base" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l3]
      have m4 : c2.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
        have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l4]
      have ma : c2.lookupVar "a" = ((a : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have marr : ∀ i, c2.lookupArr "T" i = ((tb i : ℕ) : ℂ) := by
        intro i; rw [hc2]; show c1.lookupArr "T" i = _; exact larr i
      refine (evalF_sum_nat geDefs (F + 2) c2 "j" (.var "W") _ Wv
          (fun j => if (tb (tOffv + base + a)).testBit j then 1 else 0) ?_ ?_).trans ?_
      · rw [evalF_var_any, m2]
        simp only [toN, toI_natCast, Int.toNat_natCast]
      · intro i _
        set c3 : Ctx := c2.withVar "j" ((i : ℕ) : ℂ) with hc3
        have n3 : c3.lookupVar "j" = ((i : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have nT : c3.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
          have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m4]
        have nB : c3.lookupVar "base" = ((base : ℕ) : ℂ) := by
          have h : c3.lookupVar "base" = c2.lookupVar "base" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m3]
        have nA : c3.lookupVar "a" = ((a : ℕ) : ℂ) := by
          have h : c3.lookupVar "a" = c2.lookupVar "a" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, ma]
        have narr : ∀ u, c3.lookupArr "T" u = ((tb u : ℕ) : ℂ) := by
          intro u; rw [hc3]; show c2.lookupArr "T" u = _; exact marr u
        refine evalF_bit_call (F + 1) c3 _ _ (tb (tOffv + base + a)) i ?_ ?_
        · rw [evalF_idx_any]
          have hidx : SExpr.evalF geDefs (F + 1) c3
              (.add (.add (.var "tOff") (.var "base")) (.var "a"))
              = ((tOffv + base + a : ℕ) : ℂ) :=
            evalF_add_nat geDefs (F + 1) c3 _ _ (tOffv + base) a
              (evalF_add_nat geDefs (F + 1) c3 _ _ tOffv base
                (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nB))
              (by rw [evalF_var_any]; exact nA)
          rw [hidx]
          simp only [toN, toI_natCast, Int.toNat_natCast]
          exact narr (tOffv + base + a)
        · rw [evalF_var_any]; exact n3
      · rw [list_map_sum_range]; rfl
    · rw [list_map_sum_range]; rfl
  exact evalF_add_nat geDefs (F + 2) c1 _ _ (7 * (2 ^ dv - 1))
    (qromLeafSum Wv tOffv tb base dv) hleft hright

set_option maxHeartbeats 1000000 in
/-- ★★★★ **§11's `runwayAdd_value`, `Ctx`-GENERAL.**  Same "one proof, two keys" parametricity in
`(nm, rn, coef)` — `toffRunwayAdd` at `coef = 2`, `cliffRunwayAdd` at `coef = 4`. -/
theorem runwayAdd_value_gen (F : Nat) (c : Ctx) (BE GE PE : SExpr) (b g p : Nat)
    (hbg : 1 ≤ b + g) (nm rn : String) (coef : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "gSep", "pieceLen"],
                    body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                      (.app rn [.var "pieceLen"]) }))
    (hrn : geDefs.find? (fun q => q.1 == rn)
      = some (rn, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app nm [BE, GE, PE])
      = ((((b + g - 1) / g) * (coef * p) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold nm "bits" "gSep" "pieceLen" _ hlk (F + 2) c BE GE PE,
      hB (F + 2), hG (F + 2), hP (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hpc : SExpr.evalF geDefs (F + 2) c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs F c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs F c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs F c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs F c3 1))
      (by rw [evalF_var_any]; exact n2)
  have hrel : SExpr.evalF geDefs (F + 2) c1 (.app rn [.var "pieceLen"])
      = ((coef * p : ℕ) : ℂ) := by
    rw [evalF_app1_unfold rn "n" _ hrn (F + 1) c1 (.var "pieceLen")]
    rw [evalF_var_any, l3]
    set c4 : Ctx := { c1 with vars := ("n", ((p : ℕ) : ℂ)) :: c1.vars } with hc4
    have k1 : c4.lookupVar "n" = ((p : ℕ) : ℂ) := by simp [hc4, Ctx.lookupVar]
    exact evalF_mul_nat geDefs (F + 1) c4 _ _ coef p (evalF_lit_any geDefs (F + 1) c4 coef)
      (by rw [evalF_var_any]; exact k1)
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ ((b + g - 1) / g) (coef * p) hpc hrel

/-! ### §20b THE THREE `lookupAdd` `define`s -/

theorem toffLookupAdd_lookup :
    geDefs.find? (fun p => p.1 == "toffLookupAdd")
      = some ("toffLookupAdd",
              { params := ["w", "bits", "gSep", "pieceLen"],
                body := SExpr.add
                          (.add (.app "toffQROM" [.var "w"])
                                (.app "toffRunwayAdd"
                                  [.var "bits", .var "gSep", .var "pieceLen"]))
                          (.app "toffPhaseup" [.var "w"]) }) := rfl

theorem cliffLookupAdd_lookup :
    geDefs.find? (fun p => p.1 == "cliffLookupAdd")
      = some ("cliffLookupAdd",
              { params := ["w", "W", "bits", "gSep", "pieceLen", "tOff"],
                body := SExpr.add
                          (.add (.app "cliffQROM"
                                  [.var "w", .var "W", .lit 0, .var "tOff"])
                                (.app "cliffRunwayAdd"
                                  [.var "bits", .var "gSep", .var "pieceLen"]))
                          (.app "cliffUnlookup"
                            [.var "W", .var "w", .var "tOff"]) }) := rfl

theorem measLookupAdd_lookup :
    geDefs.find? (fun p => p.1 == "measLookupAdd")
      = some ("measLookupAdd",
              { params := ["w", "W"],
                body := SExpr.add (.app "measQROM" [.var "w"])
                                  (.app "measUnlookup" [.var "W", .var "w"]) }) := rfl

def toffLookupAddN (wv b g p : Nat) : Nat :=
  (2 ^ wv - 1) + ((b + g - 1) / g) * (2 * p) + toffPhaseupN wv

def cliffLookupAddN (wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Nat :=
  (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p)
    + cliffUnlookN Wv wv tOffv tB

def measLookupAddN (wv Wv : Nat) : Nat := (2 ^ wv - 1) + measUnlookN Wv wv

theorem toffLookupAdd_value (F : Nat) (c : Ctx) (WE BE GE PE : SExpr) (wv b g p : Nat)
    (hbg : 1 ≤ b + g)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "toffLookupAdd" [WE, BE, GE, PE])
      = ((toffLookupAddN wv b g p : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "toffLookupAdd" "w" "bits" "gSep" "pieceLen" _ toffLookupAdd_lookup
        (F + 3) c WE BE GE PE, hw (F + 3), hB (F + 3), hG (F + 3), hP (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _
    ((2 ^ wv - 1) + ((b + g - 1) / g) * (2 * p)) (toffPhaseupN wv)
    (evalF_add_nat geDefs (F + 3) c1 _ _ (2 ^ wv - 1) (((b + g - 1) / g) * (2 * p))
      (toffQROM_value_gen (F + 2) c1 _ wv (lw (F + 2)))
      (runwayAdd_value_gen F c1 _ _ _ b g p hbg "toffRunwayAdd" "toffRelocAdder" 2
        toffRunwayAdd_lookup toffRelocAdder_lookup lb lg lp))
    (toffPhaseup_value F c1 _ wv lw)

set_option maxHeartbeats 1000000 in
theorem cliffLookupAdd_value (F : Nat) (c : Ctx) (WE WWE BE GE PE TOE : SExpr)
    (wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hWW : ∀ f, SExpr.evalF geDefs f c WWE = ((Wv : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TOE = ((tOffv : ℕ) : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffLookupAdd" [WE, WWE, BE, GE, PE, TOE])
      = ((cliffLookupAddN wv Wv b g p tOffv tT tB : ℕ) : ℂ) := by
  rw [evalF_app6_unfold "cliffLookupAdd" "w" "W" "bits" "gSep" "pieceLen" "tOff" _
        cliffLookupAdd_lookup (F + 5) c WE WWE BE GE PE TOE,
      hw (F + 5), hWW (F + 5), hB (F + 5), hG (F + 5), hP (F + 5), hTO (F + 5)]
  set c1 : Ctx :=
    { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("W", ((Wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ))
                      :: ("gSep", ((g : ℕ) : ℂ)) :: ("pieceLen", ((p : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lWW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lt : ∀ f, SExpr.evalF geDefs f c1 (.var "tOff") = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have larrT : ∀ j, c1.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrT j
  have larrB : ∀ j, c1.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrB j
  exact evalF_add_nat geDefs (F + 5) c1 _ _
    ((7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p))
    (cliffUnlookN Wv wv tOffv tB)
    (evalF_add_nat geDefs (F + 5) c1 _ _
      (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) (((b + g - 1) / g) * (4 * p))
      (cliffQROM_value_gen (F + 2) c1 _ _ _ _ wv Wv 0 tOffv tT (lw (F + 4)) (lWW (F + 4))
        (evalF_lit_any geDefs (F + 4) c1 0) (lt (F + 4)) larrT)
      (runwayAdd_value_gen (F + 2) c1 _ _ _ b g p hbg "cliffRunwayAdd" "cliffRelocAdder" 4
        cliffRunwayAdd_lookup cliffRelocAdder_lookup lb lg lp))
    (cliffUnlookup_value F c1 _ _ _ Wv wv tOffv tB lWW lw lt larrB)

theorem measLookupAdd_value (F : Nat) (c : Ctx) (WE WWE : SExpr) (wv Wv : Nat)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hWW : ∀ f, SExpr.evalF geDefs f c WWE = ((Wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "measLookupAdd" [WE, WWE])
      = ((measLookupAddN wv Wv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "measLookupAdd" "w" "W" _ measLookupAdd_lookup (F + 3) c WE WWE,
      hw (F + 3), hWW (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("W", ((Wv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lWW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _ (2 ^ wv - 1) (measUnlookN Wv wv)
    (measQROM_value_gen (F + 2) c1 _ wv (lw (F + 2)))
    (measUnlookup_value F c1 _ _ Wv wv lWW lw)

/-! ### §20c THE CIRCUIT — three calls, right-nested -/

/-- `runBase + pieceCount(bits, gSep)·pieceLen`, spelled INLINE as the `.prog` must. -/
abbrev laRunPieces (RB BITS GS PL : GExpr) : GExpr :=
  .add RB (.mul (.div (.sub (.add BITS GS) (.lit 1)) GS) PL)

abbrev laRunwayBody (WE WWE BITS GS PL AB NB PLo PHi RB CT TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "unaryQROMSegCoh"
      [WE, WWE, AB, NB, laRunPieces RB BITS GS PL, .lit 1, GS, .add PL (.lit 1), CT, .lit 0,
       TO, CB] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "gRunwayAdd" [BITS, GS, PL, RB] (MapExpr.gen (.var "#i")))
      (Circ.call "ge2021Unlookup"
        [WWE, laRunPieces RB BITS GS PL, .lit 1, GS, .add PL (.lit 1), WE, AB, PLo, PHi, TO,
         .sub (.add CB (.pow (.lit 2) WE)) (.lit 1)] (MapExpr.gen (.var "#i"))))

theorem gLaRunwayAt_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gLaRunwayAt" = some d
      ∧ d.params = ["w", "W", "bits", "gSep", "pieceLen", "addrBase", "ancBase", "ppLow",
                    "ppHigh", "runBase", "ctrl", "tOff", "cb"]
      ∧ d.body = laRunwayBody (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
                   (.var "addrBase") (.var "ancBase") (.var "ppLow") (.var "ppHigh")
                   (.var "runBase") (.var "ctrl") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def laRunwayCost (wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN wv b g p, toff := toffLookupAddN wv b g p,
    cliff := cliffLookupAddN wv Wv b g p tOffv tT tB, meas := measLookupAddN wv Wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE THREE-WAY `.seq`, PRICED.**  ⚠ `hw2 : 2 ≤ wv` is inherited from §19's circuit
half; the SPEC half below carries no width hypothesis. -/
theorem gLaRunwayAt_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WE bE gE pE abE nbE plE phE rbE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (wv Wv b g p tOffv : Nat)
    (hw : wE.eval eenv aenv = wv) (hW : WE.eval eenv aenv = Wv)
    (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hto : toE.eval eenv aenv = tOffv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 6 * wv + 20) eenv
        (Circ.call "gLaRunwayAt"
          [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] m)).costN? 0 lenv aenv
      = some (laRunwayCost wv Wv b g p tOffv tT tB) := by
  subst hw; subst hW; subst hb; subst hg; subst hp; subst hto
  obtain ⟨d, hfind, hparams, hbody⟩ := gLaRunwayAt_defines
  have hsub : d.body.substE (d.params.zip
      ([wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = laRunwayBody (.lit (wE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (abE.eval eenv aenv)) (.lit (nbE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (rbE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 6 * (wE.eval eenv aenv) + 19 + 1) eenv
    (Circ.call "gLaRunwayAt"
      [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6 * (wE.eval eenv aenv) + 19) eenv hfind
        [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] hm, hsub,
      show f + 6 * (wE.eval eenv aenv) + 19 = f + 6 * (wE.eval eenv aenv) + 18 + 1 from rfl,
      FormalRV.QParam.elab_seq,
      show f + 6 * (wE.eval eenv aenv) + 18 = f + 6 * (wE.eval eenv aenv) + 17 + 1 from rfl,
      FormalRV.QParam.elab_seq]
  have hq := unaryQROM_elab_cost (aenv := aenv) tT hTT (WE.eval eenv aenv)
    (wE.eval eenv aenv) 0 (toE.eval eenv aenv) (f + 4) eenv lenv
    (.lit (wE.eval eenv aenv)) (.lit (WE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
    (.lit (nbE.eval eenv aenv))
    (laRunPieces (.lit (rbE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
      (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv)))
    (.lit 1) (.lit (gE.eval eenv aenv)) (.add (.lit (pE.eval eenv aenv)) (.lit 1))
    (.lit (ctE.eval eenv aenv)) (.lit 0) (.lit (toE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl rfl rfl rfl rfl
  rw [show f + 4 + 6 * (wE.eval eenv aenv) + 14 = f + 6 * (wE.eval eenv aenv) + 18 by ring] at hq
  have hu := ge2021Unlookup_elab_cost (aenv := aenv) eenv lenv
    (f + 6 * (wE.eval eenv aenv) + 1)
    (.lit (WE.eval eenv aenv))
    (laRunPieces (.lit (rbE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
      (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv)))
    (.lit 1) (.lit (gE.eval eenv aenv)) (.add (.lit (pE.eval eenv aenv)) (.lit 1))
    (.lit (wE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
    (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
    (.sub (.add (.lit (cbE.eval eenv aenv)) (.pow (.lit 2) (.lit (wE.eval eenv aenv)))) (.lit 1))
    (MapExpr.gen (.var "#i")) rfl tB hTB
    (WE.eval eenv aenv) (wE.eval eenv aenv) (toE.eval eenv aenv) rfl rfl rfl hw2
  rw [show f + 6 * (wE.eval eenv aenv) + 1 + 16
        = f + 6 * (wE.eval eenv aenv) + 17 by ring] at hu
  have hr := gRunwayAdd_elab_cost (aenv := aenv) eenv lenv (f + 6 * (wE.eval eenv aenv) + 6)
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (rbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl
    ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv) (pE.eval eenv aenv)
    rfl rfl
  rw [show f + 6 * (wE.eval eenv aenv) + 6 + 11
        = f + 6 * (wE.eval eenv aenv) + 17 by ring] at hr
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq hq
    (FormalRV.QParamSpec.Grover.cost_seq hr hu)) ?_
  -- ⚠ THE ONE NONLINEAR IDENTITY, handed to `omega` as an atom relation rather than left to it.
  have hmul : (bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
        * (14 * pE.eval eenv aenv)
      = 7 * ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
              * (2 * pE.eval eenv aenv)) := by ring
  simp only [Option.some_inj, laRunwayCost, toffLookupAddN, cliffLookupAddN, measLookupAddN,
    qromCost, runwayAddCost, unlookCost, toffPhaseupN,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

/-! ### §20d THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- ⚠ SIX names AND **TWO** tables.  `ctxOf` alone would read both `Σ`s as `0`. -/
noncomputable def geCtxL (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("w", wv), ("W", Wv), ("bits", b), ("gSep", g), ("pieceLen", p),
                        ("tOff", tOffv)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxL_vars (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) :
    (geCtxL dim wv Wv b g p tOffv tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("w", ((wv : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)),
       ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)), ("pieceLen", ((p : ℕ) : ℂ)),
       ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem geCtxL_lookupT (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxL dim wv Wv b g p tOffv tT tB).lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxL]

theorem geCtxL_lookupTbar (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxL dim wv Wv b g p tOffv tT tB).lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxL]

theorem gLaRunwayAt_resource_is_the_parse :
    geLaRunwayReq.resource =
      [ (ResKey.toffoli,
         .app "toffLookupAdd" [.var "w", .var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffLookupAdd" [.var "w", .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford,
         .app "cliffLookupAdd"
           [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measLookupAdd" [.var "w", .var "W"]) ] := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★ **`gLaRunwayAt`'s `resource` COLUMN HOLDS.**  All five declared keys are `specCostOK` keys.
⚠ `hbg : 1 ≤ bits + gSep` is `ceilDiv`'s ℕ-subtraction precondition, and the block's own
`requires 0 < gSep` is strictly stronger — it is CARRIED, not added. -/
theorem gLaRunwayAt_R_count_parsed (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) :
    specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (laRunwayCost wv Wv b g p tOffv tT tB) := by
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "w")
      = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "bits")
      = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lg : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "gSep")
      = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lp : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "pieceLen")
      = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lt : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "tOff")
      = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have htoff : SExpr.evalF geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (SExpr.app "toffLookupAdd" [.var "w", .var "bits", .var "gSep", .var "pieceLen"])
      = ((toffLookupAddN wv b g p : ℕ) : ℂ) :=
    toffLookupAdd_value 60 _ _ _ _ _ wv b g p hbg lw lb lg lp
  have hcliff : SExpr.evalF geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (SExpr.app "cliffLookupAdd"
        [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"])
      = ((cliffLookupAddN wv Wv b g p tOffv tT tB : ℕ) : ℂ) :=
    cliffLookupAdd_value 58 _ _ _ _ _ _ _ wv Wv b g p tOffv tT tB hbg lw lW lb lg lp lt
      (geCtxL_lookupT dim wv Wv b g p tOffv tT tB) (geCtxL_lookupTbar dim wv Wv b g p tOffv tT tB)
  have hmeas : SExpr.evalF geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (SExpr.app "measLookupAdd" [.var "w", .var "W"])
      = ((measLookupAddN wv Wv : ℕ) : ℂ) :=
    measLookupAdd_value 60 _ _ _ wv Wv lw lW
  intro key val hmem
  rw [gLaRunwayAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffLookupAddN wv b g p) htoff
  · refine toI_of_natCast_eq (m := 7 * toffLookupAddN wv b g p) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffLookupAddN wv b g p : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := cliffLookupAddN wv Wv b g p tOffv tT tB) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLookupAddN wv Wv) hmeas

/-- ★★★★★★ **THE COLUMN, WELDED.** -/
theorem gLaRunwayAt_R_count_parsed_holds (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (wE WE bE gE pE abE nbE plE phE rbE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hw : wE.eval env [("T", tT), ("Tbar", tB)] = wv)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hto : toE.eval env [("T", tT), ("Tbar", tB)] = tOffv) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * wv + 20) env
        (Circ.call "gLaRunwayAt"
          [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] m))
      geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB) :=
  Meaning.SpecCost.intro
    (gLaRunwayAt_elab_cost env env off wE WE bE gE pE abE nbE plE phE rbE ctE toE cbE m hm
      tT tB rfl rfl wv Wv b g p tOffv hw hW hb hg hp hto hw2)
    (gLaRunwayAt_R_count_parsed dim wv Wv b g p tOffv tT tB hbg)

/-! ### §20e ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gLaRunwayAt` at `w = 2, W = 3, bits = 4, gSep = 2, pieceLen = 2, addrBase = 10, ancBase = 12,
ppLow = 14, ppHigh = 16, runBase = 0, ctrl = 18, tOff = 0, cb = 0`, `dim = 64`.
`pieceCount(4,2) = ⌈4/2⌉ = 2`, `regWidth(4,2,2) = 2·(2·2+1) = 10`, `halfLo 2 = halfHi 2 = 1`,
`2^1 = 2`:

* `0 < gSep` — `0 < 2` ✓ · `0 < pieceLen` — `0 < 2` ✓ · `0 < w` — `0 < 2` ✓ · `0 < W` — `0 < 3` ✓;
* `gSep ≤ pieceLen` — `2 ≤ 2` ✓;
* `W ≤ gSep·pieceCount(bits,gSep)` — `3 ≤ 2·2 = 4` ✓;
* `runBase + regWidth ≤ addrBase` — `0 + 10 ≤ 10` ✓;
* `addrBase + w ≤ ancBase` — `10 + 2 ≤ 12` ✓;
* `ancBase + w ≤ ppLow` — `12 + 2 ≤ 14` ✓;
* `ppLow + 2^halfLo(w) ≤ ppHigh` — `14 + 2 ≤ 16` ✓;
* `ppHigh + 2^halfHi(w) ≤ ctrl` — `16 + 2 ≤ 18` ✓;
* `ctrl < dim` — `18 < 64` ✓.

★ `2 ≤ w` (§19's circuit-half hypothesis) and `1 ≤ bits + gSep` (`ceilDiv`'s) hold too, so the
witness is a point EVERY hypothesis in the chain admits.  ⚠ The cost is NONZERO on FOUR keys.
★ The two tables are DIFFERENT and neither is bit-symmetric (`T = (7j+3)%8`, `Tbar = (5j+1)%8`), so
a proof that confused them would not close. -/

theorem gLaRunwayAt_circuit_costs_eleven_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 60 []
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 73, meas := 6 } := rfl

theorem gLaRunwayAt_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * 2 + 20) []
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 18, .lit 0, .lit 0] MapExpr.idM))
      geLaRunwayReq geDefs 64
      (geCtxL 64 2 3 4 2 2 0 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gLaRunwayAt_R_count_parsed_holds 64 2 3 4 2 2 0
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 2) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 10) (.lit 12) (.lit 14) (.lit 16) (.lit 0)
    (.lit 18) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl

/-! ### §20f ⚠⚠ THE NEGATIVE CONTROLS — **ONE PER TABLE** -/

theorem gLaRunwayAt_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A `T`-BLIND `clifford` IS REFUTED** — the `cliffQROM` half of the key. -/
theorem gLaRunwayAt_refutes_a_qrom_table_blind_cost (dim wv Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) (hnz : qromLeafSum Wv tOffv tT 0 wv ≠ 0) :
    ¬ specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
        { laRunwayCost wv Wv b g p tOffv tT tB with
          cliff := cliffLookupAddN wv Wv b g p tOffv tT tB - qromLeafSum Wv tOffv tT 0 wv } := by
  intro h
  have hgood := gLaRunwayAt_R_count_parsed dim wv Wv b g p tOffv tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffLookupAdd"
        [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"]))
        ∈ geLaRunwayReq.resource := by
    rw [gLaRunwayAt_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [laRunwayCost, cliffLookupAddN] at h2
  omega

/-- ⚠⚠ **AND A `Tbar`-BLIND `clifford` IS REFUTED SEPARATELY** — the `cliffUnlookup` half.  Two
tables, two ways to be blind; one control cannot see both. -/
theorem gLaRunwayAt_refutes_an_unlookup_table_blind_cost (dim wv Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hnz : czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tB ≠ 0) :
    ¬ specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
        { laRunwayCost wv Wv b g p tOffv tT tB with
          cliff := cliffLookupAddN wv Wv b g p tOffv tT tB
                     - 3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tB } := by
  intro h
  have hgood := gLaRunwayAt_R_count_parsed dim wv Wv b g p tOffv tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffLookupAdd"
        [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"]))
        ∈ geLaRunwayReq.resource := by
    rw [gLaRunwayAt_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [laRunwayCost, cliffLookupAddN, cliffUnlookN] at h2
  omega

-- §20 — the lookup addition, over TWO tables (2026-08-25)
#print axioms evalF_app6_unfold
#print axioms toffQROM_value_gen
#print axioms measQROM_value_gen
#print axioms cliffQROM_value_gen
#print axioms runwayAdd_value_gen
#print axioms toffLookupAdd_value
#print axioms cliffLookupAdd_value
#print axioms measLookupAdd_value
#print axioms gLaRunwayAt_defines
#print axioms gLaRunwayAt_elab_cost
#print axioms gLaRunwayAt_resource_is_the_parse
#print axioms gLaRunwayAt_R_count_parsed
#print axioms gLaRunwayAt_R_count_parsed_holds
#print axioms gLaRunwayAt_circuit_costs_eleven_toffoli
#print axioms gLaRunwayAt_column_is_satisfiable
#print axioms gLaRunwayAt_unelaborated_call_refuses_to_price
#print axioms gLaRunwayAt_refutes_a_qrom_table_blind_cost
#print axioms gLaRunwayAt_refutes_an_unlookup_table_blind_cost

/-! ## §21 ★★★★★ `gLaRwAtLoaded` — **PURE COMPOSITION, AND THE `2·wExp + 2·wMul` IS THE FOUR COPIES**

Five-way `.seq`: `copyWindowTo` ✅ ×2, `gLaRunwayAt` (§20), `copyWindowTo` ✅ ×2.  The
`2·wExp + 2·wMul` in the `clifford` line is EXACTLY those four calls (`wExp + wMul + wMul + wExp`)
— it is not a fudge term, and the census reading that made it visible was `cliff = 77` here against
`gLaRunwayAt`'s `73`, difference `4 = 2·1 + 2·1`.

⚠ THE SPEC HALF NEEDS NO NEW VALUE LEMMA.  §20b's three are stated at an ARBITRARY argument
`SExpr`, so they apply at `wExp + wMul` unchanged — which is the whole point of having written them
`Ctx`-generally rather than pinned.

⚠ FUEL `f + 6·(wExp+wMul) + 24`: the four copies at `f + 6w + 19`, `f + 6w + 18`, `f + 6w + 16`,
`f + 6w + 16` and `gLaRunwayAt` at `f`.  Measured floor `6·w + 10`; margin 14. -/

noncomputable def geCtxLd (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                        ("pieceLen", p), ("tOff", tOffv)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxLd_vars (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) :
    (geCtxLd dim weV wmV Wv b g p tOffv tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)), ("wMul", ((wmV : ℕ) : ℂ)),
       ("W", ((Wv : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem geCtxLd_lookupT (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxLd dim weV wmV Wv b g p tOffv tT tB).lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxLd]

theorem geCtxLd_lookupTbar (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxLd dim weV wmV Wv b g p tOffv tT tB).lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxLd]

/-- `zoneBase(addrZone, wExp, wMul, k)`, spelled INLINE as a `.prog` body must (§9.3). -/
abbrev ldZone (AZ WE WM K : GExpr) : GExpr :=
  .add AZ (.mul K (.add (.add (.mul (.lit 2) (.add WE WM))
                              (.pow (.lit 2) (.div (.add WE WM) (.lit 2))))
                        (.pow (.lit 2) (.sub (.add WE WM) (.div (.add WE WM) (.lit 2))))))

/-- ⚠ the `m` parameter does NOT occur in the body — it is carried for the `spec` block's `tOff`
    arithmetic only, so this takes fifteen `GExpr`s, not sixteen. -/
abbrev laRwAtBody (WE WM WW BITS GS PL SB TB AZ EB EW K CT TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "copyWindowTo" [WE, EB, EW, ldZone AZ WE WM K] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "copyWindowTo" [WM, SB, K, .add (ldZone AZ WE WM K) WE]
        (MapExpr.gen (.var "#i")))
      (Circ.seq
        (Circ.call "gLaRunwayAt"
          [.add WE WM, WW, BITS, GS, PL,
           ldZone AZ WE WM K,
           .add (ldZone AZ WE WM K) (.add WE WM),
           .add (ldZone AZ WE WM K) (.mul (.lit 2) (.add WE WM)),
           .add (.add (ldZone AZ WE WM K) (.mul (.lit 2) (.add WE WM)))
                (.pow (.lit 2) (.div (.add WE WM) (.lit 2))),
           TB, CT, TO, CB] (MapExpr.gen (.var "#i")))
        (Circ.seq
          (Circ.call "copyWindowTo" [WM, SB, K, .add (ldZone AZ WE WM K) WE]
            (MapExpr.gen (.var "#i")))
          (Circ.call "copyWindowTo" [WE, EB, EW, ldZone AZ WE WM K]
            (MapExpr.gen (.var "#i"))))))

theorem gLaRwAtLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gLaRwAtLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "srcBase", "tgtBase",
                    "addrZone", "eBase", "eWin", "m", "k", "ctrl", "tOff", "cb"]
      ∧ d.body = laRwAtBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "srcBase") (.var "tgtBase") (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "k") (.var "ctrl") (.var "tOff")
                   (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def laRwAtCost (weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN (weV + wmV) b g p,
    toff := toffLookupAddN (weV + wmV) b g p,
    cliff := 2 * weV + 2 * wmV + cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB,
    meas := measLookupAddN (weV + wmV) Wv }

set_option maxHeartbeats 1000000 in
theorem gLaRwAtLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE sbE tbE azE ebE ewE mE kE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p tOffv : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hto : toE.eval eenv aenv = tOffv)
    (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 24) eenv
        (Circ.call "gLaRwAtLoaded"
          [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m)).costN?
          0 lenv aenv
      = some (laRwAtCost weV wmV Wv b g p tOffv tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hto
  obtain ⟨d, hfind, hparams, hbody⟩ := gLaRwAtLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = laRwAtBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
          (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (sbE.eval eenv aenv)) (.lit (tbE.eval eenv aenv))
          (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv))
          (.lit (kE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv (f + W6 + 23 + 1) eenv
    (Circ.call "gLaRwAtLoaded"
      [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + W6 + 23) eenv hfind
        [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] hm, hsub,
      show f + W6 + 23 = f + W6 + 22 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 22 = f + W6 + 21 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 21 = f + W6 + 20 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 20 = f + W6 + 19 + 1 from rfl, FormalRV.QParam.elab_seq]
  have hla := gLaRunwayAt_elab_cost (aenv := aenv) eenv lenv f
    (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))
    (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
    (.lit (pE.eval eenv aenv))
    (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
    (.add (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
      (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))))
    (.add (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
      (.mul (.lit 2) (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))))
    (.add (.add (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
      (.mul (.lit 2) (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))))
      (.pow (.lit 2) (.div (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))
        (.lit 2))))
    (.lit (tbE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
    (weE.eval eenv aenv + wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
    (gE.eval eenv aenv) (pE.eval eenv aenv) (toE.eval eenv aenv) rfl rfl rfl rfl rfl rfl hw2
  rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 20 = f + W6 + 20 from by
        rw [hW6]] at hla
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (copyWindowTo_elab_cost eenv lenv (f + W6 + 19) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (weE.eval eenv aenv) rfl)
    (FormalRV.QParamSpec.Grover.cost_seq
      (copyWindowTo_elab_cost eenv lenv (f + W6 + 18) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (wmE.eval eenv aenv) rfl)
      (FormalRV.QParamSpec.Grover.cost_seq hla
        (FormalRV.QParamSpec.Grover.cost_seq
          (copyWindowTo_elab_cost eenv lenv (f + W6 + 16) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
            (wmE.eval eenv aenv) rfl)
          (copyWindowTo_elab_cost eenv lenv (f + W6 + 16) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
            (weE.eval eenv aenv) rfl))))) ?_
  simp only [Option.some_inj, laRwAtCost, laRunwayCost, copyWindowCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

theorem gLaRwAtLoaded_resource_is_the_parse :
    geLaRwAtReq.resource =
      [ (ResKey.toffoli,
         .app "toffLookupAdd"
           [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffLookupAdd"
            [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford,
         .add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
           (.app "cliffLookupAdd"
             [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
              .var "pieceLen", .var "tOff"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas,
         .app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"]) ] := rfl

set_option maxHeartbeats 1000000 in
theorem gLaRwAtLoaded_R_count_parsed (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) :
    specCostOK geLaRwAtReq geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (laRwAtCost weV wmV Wv b g p tOffv tT tB) := by
  have lwe : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "wExp")
      = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "wMul")
      = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "bits")
      = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lg : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "gSep")
      = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lp : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lt : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "tOff")
      = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lws : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (.add (.var "wExp") (.var "wMul")) = ((weV + wmV : ℕ) : ℂ) := by
    intro f
    exact evalF_add_nat geDefs f _ _ _ weV wmV (lwe f) (lwm f)
  have htoff : SExpr.evalF geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (SExpr.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      = ((toffLookupAddN (weV + wmV) b g p : ℕ) : ℂ) :=
    toffLookupAdd_value 60 _ _ _ _ _ (weV + wmV) b g p hbg lws lb lg lp
  have hcliff : SExpr.evalF geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (SExpr.app "cliffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "tOff"])
      = ((cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB : ℕ) : ℂ) :=
    cliffLookupAdd_value 58 _ _ _ _ _ _ _ (weV + wmV) Wv b g p tOffv tT tB hbg lws lW lb lg lp lt
      (geCtxLd_lookupT dim weV wmV Wv b g p tOffv tT tB)
      (geCtxLd_lookupTbar dim weV wmV Wv b g p tOffv tT tB)
  have hmeas : SExpr.evalF geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (SExpr.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])
      = ((measLookupAddN (weV + wmV) Wv : ℕ) : ℂ) :=
    measLookupAdd_value 60 _ _ _ (weV + wmV) Wv lws lW
  intro key val hmem
  rw [gLaRwAtLoaded_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffLookupAddN (weV + wmV) b g p) htoff
  · refine toI_of_natCast_eq (m := 7 * toffLookupAddN (weV + wmV) b g p) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffLookupAddN (weV + wmV) b g p : ℕ) : ℂ)
    push_cast; ring
  · refine toI_of_natCast_eq
      (m := 2 * weV + 2 * wmV + cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB) ?_
    exact evalF_add_nat geDefs 64 _ _ _ (2 * weV + 2 * wmV)
      (cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB)
      (evalF_add_nat geDefs 64 _ _ _ (2 * weV) (2 * wmV)
        (evalF_mul_nat geDefs 64 _ _ _ 2 weV (evalF_lit_any geDefs 64 _ 2) (lwe 64))
        (evalF_mul_nat geDefs 64 _ _ _ 2 wmV (evalF_lit_any geDefs 64 _ 2) (lwm 64)))
      hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLookupAddN (weV + wmV) Wv) hmeas

theorem gLaRwAtLoaded_R_count_parsed_holds (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ weV + wmV) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE sbE tbE azE ebE ewE mE kE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = weV)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wmV)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hto : toE.eval env [("T", tT), ("Tbar", tB)] = tOffv) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (weV + wmV) + 24) env
        (Circ.call "gLaRwAtLoaded"
          [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m))
      geLaRwAtReq geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB) :=
  Meaning.SpecCost.intro
    (gLaRwAtLoaded_elab_cost env env off weE wmE WE bE gE pE sbE tbE azE ebE ewE mE kE ctE toE
      cbE m hm tT tB rfl rfl weV wmV Wv b g p tOffv hwe hwm hW hb hg hp hto hw2)
    (gLaRwAtLoaded_R_count_parsed dim weV wmV Wv b g p tOffv tT tB hbg)

/-! ### §21a ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gLaRwAtLoaded` at `wExp = 1, wMul = 1, W = 3, bits = 4, gSep = 2, pieceLen = 2, srcBase = 0,
tgtBase = 10, addrZone = 20, eBase = 28, eWin = 0, m = 0, k = 0, ctrl = 29, tOff = 0, cb = 0`,
`dim = 64`.  `regWidth(4,2,2) = 10`, `zoneStride(1,1) = 2·2 + 2^1 + 2^1 = 8`,
`zoneBase(20,1,1,0) = 20`:

* `0 < wExp` — `0 < 1` ✓ · `0 < wMul` — `0 < 1` ✓;
* `srcBase + k·wMul + i ≠ zoneBase + wExp + j` for `i, j < 1` — `0 ≠ 21` ✓;
* `zoneBase + zoneStride ≤ eBase + eWin·wExp` — `20 + 8 = 28 ≤ 28` ✓;
* `eBase + (eWin+1)·wExp ≤ ctrl` — `28 + 1 = 29 ≤ 29` ✓;
* `tgtBase + regWidth ≤ addrZone` — `10 + 10 ≤ 20` ✓;
* `srcBase + regWidth ≤ addrZone` — `0 + 10 ≤ 20` ✓;
* `zoneBase + zoneStride ≤ ctrl` — `28 ≤ 29` ✓;
* `ctrl < dim` — `29 < 64` ✓.

★ `2 ≤ wExp + wMul` (inherited from §19) and `1 ≤ bits + gSep` hold too. -/

theorem gLaRwAtLoaded_circuit_costs_eleven_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 80 []
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
           .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 77, meas := 6 } := rfl

theorem gLaRwAtLoaded_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * (1 + 1) + 24) []
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
           .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      geLaRwAtReq geDefs 64
      (geCtxLd 64 1 1 3 4 2 2 0 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gLaRwAtLoaded_R_count_parsed_holds 64 1 1 3 4 2 2 0
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 1) (.lit 1) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 0) (.lit 10) (.lit 20) (.lit 28)
    (.lit 0) (.lit 0) (.lit 0) (.lit 29) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl
    rfl rfl

theorem gLaRwAtLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
           .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A COST THAT FORGETS THE FOUR `copyWindowTo` CALLS IS REFUTED.**  That is the `2·wExp +
2·wMul` term, and this is the check that it is load-bearing rather than decorative. -/
theorem gLaRwAtLoaded_refutes_a_copy_blind_cost (dim weV wmV Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) (hnz : 0 < weV + wmV) :
    ¬ specCostOK geLaRwAtReq geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
        { laRwAtCost weV wmV Wv b g p tOffv tT tB with
          cliff := cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB } := by
  intro h
  have hgood := gLaRwAtLoaded_R_count_parsed dim weV wmV Wv b g p tOffv tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
        (.app "cliffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
           .var "pieceLen", .var "tOff"])))
        ∈ geLaRwAtReq.resource := by
    rw [gLaRwAtLoaded_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [laRwAtCost] at h2
  omega

-- §21 — the loaded lookup addition (2026-08-25)
#print axioms gLaRwAtLoaded_defines
#print axioms gLaRwAtLoaded_elab_cost
#print axioms gLaRwAtLoaded_resource_is_the_parse
#print axioms gLaRwAtLoaded_R_count_parsed
#print axioms gLaRwAtLoaded_R_count_parsed_holds
#print axioms gLaRwAtLoaded_circuit_costs_eleven_toffoli
#print axioms gLaRwAtLoaded_column_is_satisfiable
#print axioms gLaRwAtLoaded_unelaborated_call_refuses_to_price
#print axioms gLaRwAtLoaded_refutes_a_copy_blind_cost

/-! ## §22 ★★★★★★ `gMultiplyAddRwLoaded` — **THE Σ-FOLD: A LOOP WHOSE CELL IS A CALL WITH A MOVING
    ARGUMENT**

Body is `for 0 ≤ k < numWinMul: gLaRwAtLoaded(…, tOff := ((2·m + pass)·numWinMul + k)·tSize, …)`.
The `clifford` line is literally a `.sum`, so the two halves meet as **`Grover.cost_call_forRange_sum`
on the circuit and `evalF_sum_nat` on the spec** — the SAME shape as §19's `czUnlookup`, and the
third and last application of the one technique §10′ named.

★ THE OTHER FOUR KEYS ARE CONSTANT CELLS and fold by `Finset.sum_const`.  ⚠ `costN?_env_congr` is
NOT on this path: `gLaRwAtLoaded_elab_cost` is already stated at an arbitrary `eenv`, so the loop's
cell environment is just another instance.

⚠ **THE `t` KEY IS NONLINEAR AGAIN.**  The circuit folds to `numWinMul · (7 · X)` and the artifact
writes `(7 · numWinMul) · X`; `omega` refuses that, so the identity is `ring`-proved and rewritten
at the ℕ level inside the cast rather than left to the arithmetic tactic.

⚠⚠ **MEASURED INSIDE THE `requires`, AND THE FIRST POINT WAS OUTSIDE IT.**  This block requires
`numWinMul = ceilDiv(pieceCount(bits,gSep)·pieceLen, wMul)`, which at `bits=4, gSep=2, pieceLen=2,
wMul=1` is `ceilDiv(4,1) = 4` — the probe's first reading used `numWinMul = 1` and was therefore a
confident number about a point the block excludes.  ℕ-monus clamps silently; the witness below is
the repaired one. -/

noncomputable def geCtxMA (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) :
    Ctx :=
  { ctxOf geTopReq dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                        ("pieceLen", p), ("m", mv), ("pass", passv), ("numWinMul", nwm),
                        ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxMA_vars (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) :
    (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)), ("wMul", ((wmV : ℕ) : ℂ)),
       ("W", ((Wv : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("pass", ((passv : ℕ) : ℂ)),
       ("numWinMul", ((nwm : ℕ) : ℂ)), ("tSize", ((tsz : ℕ) : ℂ))] := rfl

theorem geCtxMA_lookupT (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (j : Nat) :
    (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB).lookupArr "T" j
      = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxMA]

theorem geCtxMA_lookupTbar (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (j : Nat) :
    (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB).lookupArr "Tbar" j
      = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxMA]

/-- the per-trip record stride, spelled INLINE as a `.prog` body must (§9.3): it is
`measLookupAdd(wExp+wMul, W)` written out. -/
abbrev maStride (WE WM WW : GExpr) : GExpr :=
  .add (.add (.add (.sub (.pow (.lit 2) (.add WE WM)) (.lit 1)) WW)
             (.sub (.sub (.pow (.lit 2) (.div (.add WE WM) (.lit 2)))
                         (.div (.add WE WM) (.lit 2))) (.lit 1)))
       (.sub (.sub (.pow (.lit 2) (.sub (.add WE WM) (.div (.add WE WM) (.lit 2))))
                   (.sub (.add WE WM) (.div (.add WE WM) (.lit 2)))) (.lit 1))

abbrev maBody (WE WM WW BITS GS PL PB WB AZ EB EW M PASS NWM TSZ CT CB : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) NWM
    (Circ.call "gLaRwAtLoaded"
      [WE, WM, WW, BITS, GS, PL,
       .add PB (.mul (.mod (.add M PASS) (.lit 2)) (.sub WB PB)),
       .add PB (.mul (.mod (.add (.add M PASS) (.lit 1)) (.lit 2)) (.sub WB PB)),
       AZ, EB, EW, M, .var "k", CT,
       .mul (.add (.mul (.add (.mul (.lit 2) M) PASS) NWM) (.var "k")) TSZ,
       .add CB (.mul (.var "k") (maStride WE WM WW))]
      (MapExpr.gen (.var "#i")))

theorem gMultiplyAddRwLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gMultiplyAddRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "addrZone", "eBase", "eWin", "m", "pass", "numWin", "numWinMul", "tSize",
                    "ctrl", "cb"]
      ∧ d.body = maBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "m") (.var "pass") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def mulAddCliffN (weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)

def mulAddCost (weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := nwm * (7 * toffLookupAddN (weV + wmV) b g p),
    toff := nwm * toffLookupAddN (weV + wmV) b g p,
    cliff := mulAddCliffN weV wmV Wv b g p mv passv nwm tsz tT tB,
    meas := nwm * measLookupAddN (weV + wmV) Wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE LOOP, PRICED — `cost_call_forRange_sum` AT A CELL WHOSE `tOff` MOVES.** -/
theorem gMultiplyAddRwLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE azE ebE ewE mE passE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p mv passv nwm tsz : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hmv : mE.eval eenv aenv = mv)
    (hpass : passE.eval eenv aenv = passv) (hnwm : nwmE.eval eenv aenv = nwm)
    (htsz : tszE.eval eenv aenv = tsz) (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 26) eenv
        (Circ.call "gMultiplyAddRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
           cbE] m)).costN? 0 lenv aenv
      = some (mulAddCost weV wmV Wv b g p mv passv nwm tsz tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hmv; subst hpass
  subst hnwm; subst htsz
  obtain ⟨d, hfind, hparams, hbody⟩ := gMultiplyAddRwLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = maBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
          (.lit (passE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
          (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv ((f + W6 + 24) + 2) eenv
    (Circ.call "gMultiplyAddRwLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
       cbE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + W6 + 24) hfind
    [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE, cbE]
    hm rfl hsub
    (fun k => laRwAtCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
      (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv)
      (((2 * mE.eval eenv aenv + passE.eval eenv aenv) * nwmE.eval eenv aenv + k)
        * tszE.eval eenv aenv) tT tB) ?cell) ?_
  case cell =>
    intro k
    have h := gLaRwAtLoaded_elab_cost (aenv := aenv)
      (("k", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f
      (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
      (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
      (.add (.lit (pbE.eval eenv aenv))
        (.mul (.mod (.add (.lit (mE.eval eenv aenv)) (.lit (passE.eval eenv aenv))) (.lit 2))
          (.sub (.lit (wbE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)))))
      (.add (.lit (pbE.eval eenv aenv))
        (.mul (.mod (.add (.add (.lit (mE.eval eenv aenv)) (.lit (passE.eval eenv aenv)))
          (.lit 1)) (.lit 2))
          (.sub (.lit (wbE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)))))
      (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv))
      (.lit (mE.eval eenv aenv)) (.var "k") (.lit (ctE.eval eenv aenv))
      (.mul (.add (.mul (.add (.mul (.lit 2) (.lit (mE.eval eenv aenv)))
        (.lit (passE.eval eenv aenv))) (.lit (nwmE.eval eenv aenv))) (.var "k"))
        (.lit (tszE.eval eenv aenv)))
      (.add (.lit (cbE.eval eenv aenv))
        (.mul (.var "k") (maStride (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
          (.lit (WE.eval eenv aenv)))))
      (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
      (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
      (gE.eval eenv aenv) (pE.eval eenv aenv)
      (((2 * mE.eval eenv aenv + passE.eval eenv aenv) * nwmE.eval eenv aenv + k)
        * tszE.eval eenv aenv)
      rfl rfl rfl rfl rfl rfl (by simp [GExpr.eval]) hw2
    rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 24 = f + W6 + 24 from by
          rw [hW6]] at h
    exact h
  · have hn : (GExpr.lit (nwmE.eval eenv aenv)).eval eenv aenv
        - (GExpr.lit 0).eval eenv aenv = nwmE.eval eenv aenv := by simp [GExpr.eval]
    rw [hn]
    simp only [Option.some_inj, mulAddCost, mulAddCliffN, laRwAtCost, Cost.mk.injEq]
    all_goals (and_intros <;> first | trivial | simp)

theorem gMultiplyAddRwLoaded_resource_is_the_parse :
    geMulAddReq.resource =
      [ (ResKey.toffoli,
         .mul (.var "numWinMul")
           (.app "toffLookupAdd"
             [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.t,
         .mul (.mul (.lit 7) (.var "numWinMul"))
           (.app "toffLookupAdd"
             [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford,
         .sum "k" (.var "numWinMul")
           (.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
             (.app "cliffLookupAdd"
               [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
                .var "pieceLen",
                .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
                       (.var "numWinMul")) (.var "k")) (.var "tSize")])))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas,
         .mul (.var "numWinMul")
           (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])) ] := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE SPEC HALF — `evalF_sum_nat` WITH `cliffLookupAdd_value` AS THE CELL.**  The
`Ctx`-general statement of §20b is what lets it be spent under the `Σ`'s binder at a MOVING `tOff`;
a pinned version could not go there.  Third and last use of the technique. -/
theorem gMultiplyAddRwLoaded_R_count_parsed (dim weV wmV Wv b g p mv passv nwm tsz : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) :
    specCostOK geMulAddReq geDefs 64 (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB)
      (mulAddCost weV wmV Wv b g p mv passv nwm tsz tT tB) := by
  set c : Ctx := geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB with hc
  have lwe : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f c (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lW : ∀ f, SExpr.evalF geDefs f c (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lb : ∀ f, SExpr.evalF geDefs f c (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lg : ∀ f, SExpr.evalF geDefs f c (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lp : ∀ f, SExpr.evalF geDefs f c (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lm : ∀ f, SExpr.evalF geDefs f c (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lpa : ∀ f, SExpr.evalF geDefs f c (.var "pass") = ((passv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lnw : ∀ f, SExpr.evalF geDefs f c (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lts : ∀ f, SExpr.evalF geDefs f c (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lws : ∀ f, SExpr.evalF geDefs f c (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c _ _ weV wmV (lwe f) (lwm f)
  have htoff : SExpr.evalF geDefs 64 c
      (SExpr.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      = ((toffLookupAddN (weV + wmV) b g p : ℕ) : ℂ) :=
    toffLookupAdd_value 60 c _ _ _ _ (weV + wmV) b g p hbg lws lb lg lp
  have hmeas : SExpr.evalF geDefs 64 c
      (SExpr.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])
      = ((measLookupAddN (weV + wmV) Wv : ℕ) : ℂ) :=
    measLookupAdd_value 60 c _ _ (weV + wmV) Wv lws lW
  have hcliff : SExpr.evalF geDefs 64 c
      (SExpr.sum "k" (.var "numWinMul")
        (.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
          (.app "cliffLookupAdd"
            [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
             .var "pieceLen",
             .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
                    (.var "numWinMul")) (.var "k")) (.var "tSize")])))
      = ((mulAddCliffN weV wmV Wv b g p mv passv nwm tsz tT tB : ℕ) : ℂ) := by
    refine (evalF_sum_nat geDefs 64 c "k" (.var "numWinMul") _ nwm
        (fun k => 2 * weV + 2 * wmV
          + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)
        ?_ ?_).trans ?_
    · rw [lnw 64]; simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro k _
      set c2 : Ctx := c.withVar "k" ((k : ℕ) : ℂ) with hc2
      -- ⚠ NONE of the ten names is `"k"`, so `withVar` leaves every lookup alone.
      have step : ∀ (v : String) (x : Nat), (("k" == v) = false) →
          (∀ f, SExpr.evalF geDefs f c (.var v) = ((x : ℕ) : ℂ)) →
          ∀ f, SExpr.evalF geDefs f c2 (.var v) = ((x : ℕ) : ℂ) := by
        intro v x hvk hv f
        rw [evalF_var_any]
        have h : c2.lookupVar v = c.lookupVar v := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hvk]
        rw [h]
        have := hv f; rw [evalF_var_any] at this; exact this
      have mwe := step "wExp" weV rfl lwe
      have mwm := step "wMul" wmV rfl lwm
      have mW := step "W" Wv rfl lW
      have mb := step "bits" b rfl lb
      have mg := step "gSep" g rfl lg
      have mp := step "pieceLen" p rfl lp
      have mm := step "m" mv rfl lm
      have mpa := step "pass" passv rfl lpa
      have mnw := step "numWinMul" nwm rfl lnw
      have mts := step "tSize" tsz rfl lts
      have mk : ∀ f, SExpr.evalF geDefs f c2 (.var "k") = ((k : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have mws : ∀ f, SExpr.evalF geDefs f c2 (.add (.var "wExp") (.var "wMul"))
          = ((weV + wmV : ℕ) : ℂ) :=
        fun f => evalF_add_nat geDefs f c2 _ _ weV wmV (mwe f) (mwm f)
      have mto : ∀ f, SExpr.evalF geDefs f c2
          (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass")) (.var "numWinMul"))
            (.var "k")) (.var "tSize"))
          = ((((2 * mv + passv) * nwm + k) * tsz : ℕ) : ℂ) := by
        intro f
        exact evalF_mul_nat geDefs f c2 _ _ ((2 * mv + passv) * nwm + k) tsz
          (evalF_add_nat geDefs f c2 _ _ ((2 * mv + passv) * nwm) k
            (evalF_mul_nat geDefs f c2 _ _ (2 * mv + passv) nwm
              (evalF_add_nat geDefs f c2 _ _ (2 * mv) passv
                (evalF_mul_nat geDefs f c2 _ _ 2 mv (evalF_lit_any geDefs f c2 2) (mm f))
                (mpa f))
              (mnw f))
            (mk f))
          (mts f)
      have marrT : ∀ j, c2.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
        intro j; rw [hc2]; show c.lookupArr "T" j = _
        rw [hc]; exact geCtxMA_lookupT dim weV wmV Wv b g p mv passv nwm tsz tT tB j
      have marrB : ∀ j, c2.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
        intro j; rw [hc2]; show c.lookupArr "Tbar" j = _
        rw [hc]; exact geCtxMA_lookupTbar dim weV wmV Wv b g p mv passv nwm tsz tT tB j
      exact evalF_add_nat geDefs 64 c2 _ _ (2 * weV + 2 * wmV)
        (cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)
        (evalF_add_nat geDefs 64 c2 _ _ (2 * weV) (2 * wmV)
          (evalF_mul_nat geDefs 64 c2 _ _ 2 weV (evalF_lit_any geDefs 64 c2 2) (mwe 64))
          (evalF_mul_nat geDefs 64 c2 _ _ 2 wmV (evalF_lit_any geDefs 64 c2 2) (mwm 64)))
        (cliffLookupAdd_value 58 c2 _ _ _ _ _ _ (weV + wmV) Wv b g p
          (((2 * mv + passv) * nwm + k) * tsz) tT tB hbg mws mW mb mg mp mto marrT marrB)
    · rw [list_map_sum_range]; rfl
  intro key val hmem
  rw [gMultiplyAddRwLoaded_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := nwm * toffLookupAddN (weV + wmV) b g p)
      (evalF_mul_nat geDefs 64 c _ _ nwm (toffLookupAddN (weV + wmV) b g p) (lnw 64) htoff)
  · refine toI_of_natCast_eq (m := nwm * (7 * toffLookupAddN (weV + wmV) b g p)) ?_
    have he := evalF_mul_nat geDefs 64 c
      (.mul (.lit 7) (.var "numWinMul"))
      (SExpr.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      (7 * nwm) (toffLookupAddN (weV + wmV) b g p)
      (evalF_mul_nat geDefs 64 c _ _ 7 nwm (evalF_lit_any geDefs 64 c 7) (lnw 64)) htoff
    rw [he, show 7 * nwm * toffLookupAddN (weV + wmV) b g p
          = nwm * (7 * toffLookupAddN (weV + wmV) b g p) from by ring]
  · exact toI_of_natCast_eq (m := mulAddCliffN weV wmV Wv b g p mv passv nwm tsz tT tB) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := nwm * measLookupAddN (weV + wmV) Wv)
      (evalF_mul_nat geDefs 64 c _ _ nwm (measLookupAddN (weV + wmV) Wv) (lnw 64) hmeas)

theorem gMultiplyAddRwLoaded_R_count_parsed_holds
    (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ weV + wmV) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE pbE wbE azE ebE ewE mE passE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = weV)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wmV)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hmv : mE.eval env [("T", tT), ("Tbar", tB)] = mv)
    (hpass : passE.eval env [("T", tT), ("Tbar", tB)] = passv)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (htsz : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (weV + wmV) + 26) env
        (Circ.call "gMultiplyAddRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
           cbE] m))
      geMulAddReq geDefs 64 (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB) :=
  Meaning.SpecCost.intro
    (gMultiplyAddRwLoaded_elab_cost env env off weE wmE WE bE gE pE pbE wbE azE ebE ewE mE passE
      nwE nwmE tszE ctE cbE m hm tT tB rfl rfl weV wmV Wv b g p mv passv nwm tsz
      hwe hwm hW hb hg hp hmv hpass hnwm htsz hw2)
    (gMultiplyAddRwLoaded_R_count_parsed dim weV wmV Wv b g p mv passv nwm tsz tT tB hbg)

/-! ### §22a ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gMultiplyAddRwLoaded` at `wExp = 1, wMul = 1, W = 3, bits = 4, gSep = 2, pieceLen = 2,
pBase = 0, wBase = 10, addrZone = 20, eBase = 52, eWin = 0, m = 0, pass = 0, numWin = 1,
numWinMul = 4, tSize = 8, ctrl = 53, cb = 0`, `dim = 64`.  `regWidth(4,2,2) = 10`,
`pieceCount(4,2) = 2`, `zoneStride(1,1) = 8`:

* `0 < numWinMul` — `0 < 4` ✓ · `0 < wMul` ✓ · `0 < wExp` ✓ · `pass < 2` — `0 < 2` ✓;
* **`numWinMul = ceilDiv(pieceCount·pieceLen, wMul)`** — `⌈(2·2)/1⌉ = 4 = numWinMul` ✓
  ★ THIS IS THE CONJUNCT THE FIRST PROBE VIOLATED (`numWinMul = 1`);
* `pBase + regWidth ≤ wBase` — `0 + 10 ≤ 10` ✓;
* `wBase + regWidth ≤ addrZone` — `10 + 10 ≤ 20` ✓;
* `addrZone + numWinMul·zoneStride ≤ eBase` — `20 + 4·8 = 52 ≤ 52` ✓;
* `eBase + (eWin+1)·wExp ≤ ctrl` — `52 + 1 = 53 ≤ 53` ✓;
* `ctrl < dim` — `53 < 64` ✓. -/

theorem gMultiplyAddRwLoaded_circuit_costs_fortyfour_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 90 []
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      = some { t := 308, toff := 44, cliff := 308, meas := 24 } := rfl

theorem gMultiplyAddRwLoaded_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * (1 + 1) + 26) []
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      geMulAddReq geDefs 64
      (geCtxMA 64 1 1 3 4 2 2 0 0 4 8 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gMultiplyAddRwLoaded_R_count_parsed_holds 64 1 1 3 4 2 2 0 0 4 8
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 1) (.lit 1) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 0) (.lit 10) (.lit 20) (.lit 52)
    (.lit 0) (.lit 0) (.lit 0) (.lit 1) (.lit 4) (.lit 8) (.lit 53) (.lit 0) MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A COST THAT DROPS THE PER-TRIP `2·wExp + 2·wMul` IS REFUTED.**  Inside the `Σ` the four
`copyWindowTo` calls are paid ONCE PER TRIP, so forgetting them costs `numWinMul·(2·wExp + 2·wMul)`
— which `Finset.sum_add_distrib` makes an equation `omega` can refute. -/
theorem gMultiplyAddRwLoaded_refutes_a_per_trip_copy_blind_cost
    (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hnz : nwm * (2 * weV + 2 * wmV) ≠ 0) :
    ¬ specCostOK geMulAddReq geDefs 64 (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB)
        { mulAddCost weV wmV Wv b g p mv passv nwm tsz tT tB with
          cliff := ∑ k ∈ Finset.range nwm,
            cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB } := by
  intro h
  have hgood := gMultiplyAddRwLoaded_R_count_parsed dim weV wmV Wv b g p mv passv nwm tsz tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.sum "k" (.var "numWinMul")
        (.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
          (.app "cliffLookupAdd"
            [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
             .var "pieceLen",
             .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
                    (.var "numWinMul")) (.var "k")) (.var "tSize")]))))
        ∈ geMulAddReq.resource := by
    rw [gMultiplyAddRwLoaded_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  have key : ∑ k ∈ Finset.range nwm,
      (2 * weV + 2 * wmV
        + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)
      = nwm * (2 * weV + 2 * wmV)
        + ∑ k ∈ Finset.range nwm,
            cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  simp only [mulAddCost, mulAddCliffN, key] at h2
  omega

-- §22 — the Σ-fold (2026-08-25)
#print axioms gMultiplyAddRwLoaded_defines
#print axioms gMultiplyAddRwLoaded_elab_cost
#print axioms gMultiplyAddRwLoaded_resource_is_the_parse
#print axioms gMultiplyAddRwLoaded_R_count_parsed
#print axioms gMultiplyAddRwLoaded_R_count_parsed_holds
#print axioms gMultiplyAddRwLoaded_circuit_costs_fortyfour_toffoli
#print axioms gMultiplyAddRwLoaded_column_is_satisfiable
#print axioms gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price
#print axioms gMultiplyAddRwLoaded_refutes_a_per_trip_copy_blind_cost

/-! ## §23 ★★★★★★ `gModExpIdealLoaded` — **THE MODULAR-EXPONENTIATION CHAIN, AND THE FIRST
    THREE-LEVEL `Σ` IN THIS LANE**

★★★ PRE-FLIGHT FIRST (owner's standing instruction).  `scripts/ProbeSpecPreflight.lean
FormalRV/Audit/GidneyEkera2021/60_GE2021.prog --only gModExpIdealLoaded --points 400` reports
**AGREES** — six admissible points (0 discarded for failing `requires`), all five constrained keys
equal at each, widths `wExp ∈ {1,…,6}`.  Only then was anything proved.

## THE SHAPE

`for 0 ≤ m < numMults: gMultiplicationRwLoaded(…, cb + m·(2·numWinMul·stride))`, and
`gMultiplicationRwLoaded` is a two-call `.seq` of §22 at `pass = 0` and `pass = 1`.  So the circuit
half is **`cost_call_forRange_sum` over `Grover.cost_seq` of two §22 instances** — no new induction,
no new loop rule.

⚠ `gMultiplicationRwLoaded` HAS NO `spec` BLOCK of its own (checked: `grep 'spec
gMultiplicationRwLoaded'` is empty).  It is a pure intermediate, so it gets a pricing lemma and a
`*_defines` pin but no column — and that is why §23's fuel has to account for its `.seq` level
explicitly rather than inheriting a proved one.

## THE FUEL, AND HOW ITS FLOOR WAS ESTABLISHED

`f + 6·(wExp+wMul) + 28` for `gMultiplicationRwLoaded` — §22's `+26`, plus ONE `elab_call_idM` peel
(`+1`) and ONE `elab_seq` level (`+1`) — and `f + 6·(wExp+wMul) + 30` for `gModExpIdealLoaded`,
which is that plus `cost_call_forRange_sum`'s `+2`.  ⚠ **NOT fitted by raising a numeral until the
answer stopped moving** (rule 2: trustworthy fuel is not an up-set): every summand is the arity of a
rule that is applied by name in the proof below, and the whole thing is a FUNCTION of the width, as
`unaryQROMSegCoh`'s `off + 6·d + 14` is.  ⚠ The handoff predicted `+29`; it is `+30`, because the
`gMultiplicationRwLoaded` CALL PEEL is a level of its own on top of the `seq`.

## WHICH KEYS

`toffoli t clifford rot meas` — the five `specCostOK` constrains.  **Not** `depth`, `width`, `ops`,
`qubits`; this block declares only the five. -/

/-! ### §23a THE TWO MISSING `.app` ARITIES — SEVEN AND NINE -/

/-- `toffLaChain` is this file's first SEVEN-parameter `define`. -/
theorem evalF_app7_unfold (nm p1 p2 p3 p4 p5 p6 p7 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5, p6, p7], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E)
                            :: (p6, SExpr.evalF geDefs F c G)
                            :: (p7, SExpr.evalF geDefs F c H) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- …and `cliffLaChain` is its first NINE-parameter one. -/
theorem evalF_app9_unfold (nm p1 p2 p3 p4 p5 p6 p7 p8 p9 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5, p6, p7, p8, p9], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H, I, J])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E)
                            :: (p6, SExpr.evalF geDefs F c G)
                            :: (p7, SExpr.evalF geDefs F c H)
                            :: (p8, SExpr.evalF geDefs F c I)
                            :: (p9, SExpr.evalF geDefs F c J) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- The `Finset` form of `evalF_sum_nat` — §22 spelled this inline three times. -/
theorem geSumF (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr) (n : Nat) (g : Nat → Nat)
    (hn : toN (SExpr.evalF geDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF geDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF geDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat geDefs f c v bd bo n g hn hpt, list_map_sum_range]

/-- ★ A `Σ` BINDER DOES NOT DISTURB A NAME IT DOES NOT SHADOW — stated at an ARBITRARY fuel so it
    can be spent under the next binder down (the structural lesson §19b/§20a paid for). -/
theorem geUnder (c : Ctx) (v s : String) (w : ℂ) (x : Nat) (h : (v == s) = false)
    (hz : ∀ f, SExpr.evalF geDefs f c (.var s) = ((x : ℕ) : ℂ)) :
    ∀ f, SExpr.evalF geDefs f (c.withVar v w) (.var s) = ((x : ℕ) : ℂ) := by
  intro f
  rw [evalF_var_any]
  have hh : (c.withVar v w).lookupVar s = c.lookupVar s := by
    simp [Ctx.withVar, Ctx.lookupVar, h]
  rw [hh]
  have := hz f; rw [evalF_var_any] at this; exact this

theorem geSelfV (c : Ctx) (v : String) (x : Nat) :
    ∀ f, SExpr.evalF geDefs f (c.withVar v ((x : ℕ) : ℂ)) (.var v) = ((x : ℕ) : ℂ) := by
  intro f; rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar]

/-- ★ `withVar` touches `vars` ONLY, so a TABLE binding survives every `Σ` binder — `rfl`, and
    that is why the two tables are carried as one hypothesis on the outermost context. -/
theorem geArrUnder (c : Ctx) (v nm : String) (w : ℂ) (t : Nat → Nat)
    (h : ∀ j, c.lookupArr nm j = ((t j : ℕ) : ℂ)) :
    ∀ j, (c.withVar v w).lookupArr nm j = ((t j : ℕ) : ℂ) := h

/-! ### §23b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

⚠ TWO of them, and the inner one is the load-bearing one: a pin on `gModExpIdealLoaded`'s call
cannot witness `gMultiplicationRwLoaded`'s body (the `*_lookup`/callee-pin trap). -/

abbrev mrwBody (WE WM WW BITS GS PL PB WB AZ EB EW M NW NWM TSZ CT CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "gMultiplyAddRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, AZ, EB, EW, M, .lit 0, NW, NWM, TSZ, CT, CB]
      (MapExpr.gen (.var "#i")))
    (Circ.call "gMultiplyAddRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, AZ, EB, EW, M, .lit 1, NW, NWM, TSZ, CT,
       .add CB (.mul NWM (maStride WE WM WW))]
      (MapExpr.gen (.var "#i")))

theorem gMultiplicationRwLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gMultiplicationRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "addrZone", "eBase", "eWin", "m", "numWin", "numWinMul", "tSize", "ctrl", "cb"]
      ∧ d.body = mrwBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "m") (.var "numWin") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `m` is the LOOP BINDER here, not a parameter, so it survives `substE` as a `.var`.  It is
    passed TWICE — once as `eWin` and once as `m` — which is why the two `.var "m"`s below are not
    a transcription slip. -/
abbrev meBody (WE WM WW BITS GS PL PB WB AZ XW NM NW NWM TSZ CT CB : GExpr) : Circ :=
  Circ.forRange "m" (.lit 0) NM
    (Circ.call "gMultiplicationRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, AZ, XW, .var "m", .var "m", NW, NWM, TSZ, CT,
       .add CB (.mul (.var "m") (.mul (.mul (.lit 2) NWM) (maStride WE WM WW)))]
      (MapExpr.gen (.var "#i")))

theorem gModExpIdealLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gModExpIdealLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "addrZone", "expWire", "recBase", "numMults", "numWin", "numWinMul",
                    "tSize", "ctrl", "cb", "nA"]
      ∧ d.body = meBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone")
                   (.var "expWire") (.var "numMults") (.var "numWin") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §23c THE COST WITNESSES — SPELLED TO MATCH THE THREE `laChain` `define`s -/

def toffLaChainN (weV wmV b g p nm nwm : Nat) : Nat :=
  2 * nm * nwm * toffLookupAddN (weV + wmV) b g p

def measLaChainN (weV wmV Wv nm nwm : Nat) : Nat :=
  2 * nm * nwm * measLookupAddN (weV + wmV) Wv

/-- the THREE-level `Σ` `cliffLaChain` writes, verbatim. -/
def modExpCliffN (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ pp ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * m + pp) * nwm + k) * tsz) tT tB)

/-- the two passes of ONE multiplication — §22 at `pass = 0` and `pass = 1`. -/
def mulRwCliffN (weV wmV Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat) : Nat :=
  mulAddCliffN weV wmV Wv b g p mv 0 nwm tsz tT tB
    + mulAddCliffN weV wmV Wv b g p mv 1 nwm tsz tT tB

def mulRwCost (weV wmV Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 2 * (nwm * (7 * toffLookupAddN (weV + wmV) b g p)),
    toff := 2 * (nwm * toffLookupAddN (weV + wmV) b g p),
    cliff := mulRwCliffN weV wmV Wv b g p mv nwm tsz tT tB,
    meas := 2 * (nwm * measLookupAddN (weV + wmV) Wv) }

def modExpCost (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 7 * toffLaChainN weV wmV b g p nm nwm,
    toff := toffLaChainN weV wmV b g p nm nwm,
    cliff := modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB,
    meas := measLaChainN weV wmV Wv nm nwm }

/-- ★ THE BRIDGE: the artifact's `Σ p < 2` IS the circuit's two passes.  `Finset.sum_range_succ`
    twice; stated as an EQUATION so the negative control below can be refuted by `omega`. -/
theorem modExpCliffN_as_two_passes (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) :
    modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB
      = ∑ m ∈ Finset.range nm, mulRwCliffN weV wmV Wv b g p m nwm tsz tT tB := by
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [mulRwCliffN, mulAddCliffN, Finset.sum_range_succ]

/-! ### §23d THE PRICING LEMMAS — the `.seq` of two §22s, then the loop over it -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE TWO PASSES, PRICED.**  `gMultiplicationRwLoaded` has no spec block, so this is a
pricing lemma and nothing more.  ⚠ The `t` key folds to `x + x` where `x` is the nonlinear atom
`numWinMul · (7 · toffLookupAdd …)`; `omega` sees it as an atom, which is exactly why it works. -/
theorem gMultiplicationRwLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE azE ebE ewE mE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p mv nwm tsz : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hmv : mE.eval eenv aenv = mv)
    (hnwm : nwmE.eval eenv aenv = nwm) (htsz : tszE.eval eenv aenv = tsz)
    (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 28) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE,
           cbE] m)).costN? 0 lenv aenv
      = some (mulRwCost weV wmV Wv b g p mv nwm tsz tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hmv
  subst hnwm; subst htsz
  obtain ⟨d, hfind, hparams, hbody⟩ := gMultiplicationRwLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = mrwBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
          (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv))
          (.lit (ctE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv ((f + W6 + 26) + 1 + 1) eenv
    (Circ.call "gMultiplicationRwLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE,
       cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv ((f + W6 + 26) + 1) eenv hfind
        [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE] hm,
      hsub, FormalRV.QParam.elab_seq]
  have h0 := gMultiplyAddRwLoaded_elab_cost (aenv := aenv) eenv lenv f
    (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
    (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
    (.lit 0) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
    (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (cbE.eval eenv aenv))
    (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
    (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
    (gE.eval eenv aenv) (pE.eval eenv aenv) (mE.eval eenv aenv) 0 (nwmE.eval eenv aenv)
    (tszE.eval eenv aenv) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw2
  have h1 := gMultiplyAddRwLoaded_elab_cost (aenv := aenv) eenv lenv f
    (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
    (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
    (.lit 1) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
    (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
    (.add (.lit (cbE.eval eenv aenv))
      (.mul (.lit (nwmE.eval eenv aenv)) (maStride (.lit (weE.eval eenv aenv))
        (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv)))))
    (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
    (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
    (gE.eval eenv aenv) (pE.eval eenv aenv) (mE.eval eenv aenv) 1 (nwmE.eval eenv aenv)
    (tszE.eval eenv aenv) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw2
  rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 26 = f + W6 + 26 from by
        rw [hW6]] at h0 h1
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq h0 h1) ?_
  simp only [Option.some_inj, mulRwCost, mulRwCliffN, mulAddCost,
    FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
  -- ⚠ TWO of the five conjuncts reduce to `True` (the `cliff` and `rot` keys already match
  --   syntactically), and neither `rfl` nor `omega` proves `True` — the `trivial` branch is
  --   load-bearing, and its absence cost this proof one round trip.
  and_intros <;> first | trivial | omega

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE MODULAR-EXPONENTIATION LOOP, PRICED — `cost_call_forRange_sum` AT A CELL THAT IS
ITSELF A `.seq` OF TWO CALLS.**  The moving argument is the record base `cb + m·(2·numWinMul·stride)`
AND the window index `eWin := m`; neither is visible to a constant-cell rule. -/
theorem gModExpIdealLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE azE xwE rbE nmE nwE nwmE tszE ctE cbE naE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p nm nwm tsz : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hnm : nmE.eval eenv aenv = nm)
    (hnwm : nwmE.eval eenv aenv = nwm) (htsz : tszE.eval eenv aenv = tsz)
    (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 30) eenv
        (Circ.call "gModExpIdealLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
           naE] m)).costN? 0 lenv aenv
      = some (modExpCost weV wmV Wv b g p nm nwm tsz tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hnm
  subst hnwm; subst htsz
  obtain ⟨d, hfind, hparams, hbody⟩ := gModExpIdealLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
        naE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = meBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (xwE.eval eenv aenv)) (.lit (nmE.eval eenv aenv)) (.lit (nwE.eval eenv aenv))
          (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv ((f + W6 + 28) + 2) eenv
    (Circ.call "gModExpIdealLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
       naE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + W6 + 28) hfind
    [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE, naE]
    hm rfl hsub
    (fun k => mulRwCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
      (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv) k
      (nwmE.eval eenv aenv) (tszE.eval eenv aenv) tT tB) ?cell) ?_
  case cell =>
    intro k
    have h := gMultiplicationRwLoaded_elab_cost (aenv := aenv)
      (("m", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f
      (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
      (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
      (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
      (.lit (xwE.eval eenv aenv)) (.var "m") (.var "m") (.lit (nwE.eval eenv aenv))
      (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
      (.add (.lit (cbE.eval eenv aenv))
        (.mul (.var "m") (.mul (.mul (.lit 2) (.lit (nwmE.eval eenv aenv)))
          (maStride (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
            (.lit (WE.eval eenv aenv))))))
      (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
      (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
      (gE.eval eenv aenv) (pE.eval eenv aenv) k (nwmE.eval eenv aenv) (tszE.eval eenv aenv)
      rfl rfl rfl rfl rfl rfl (by simp [GExpr.eval]) rfl rfl hw2
    rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 28 = f + W6 + 28 from by
          rw [hW6]] at h
    exact h
  · have hn : (GExpr.lit (nmE.eval eenv aenv)).eval eenv aenv
        - (GExpr.lit 0).eval eenv aenv = nmE.eval eenv aenv := by simp [GExpr.eval]
    rw [hn]
    simp only [Option.some_inj, modExpCost, toffLaChainN, measLaChainN,
      modExpCliffN_as_two_passes, mulRwCost, Cost.mk.injEq]
    refine ⟨?_, ?_, trivial, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    · simp
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-! ### §23e THE SPEC HALF — three `define`s, and the three-level `Σ` -/

theorem toffLaChain_lookup :
    geDefs.find? (fun q => q.1 == "toffLaChain")
      = some ("toffLaChain",
              { params := ["wExp", "wMul", "bits", "gSep", "pieceLen", "numMults", "numWinMul"],
                body := SExpr.mul
                          (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
                          (.app "toffLookupAdd"
                            [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep",
                             .var "pieceLen"]) }) := rfl

theorem measLaChain_lookup :
    geDefs.find? (fun q => q.1 == "measLaChain")
      = some ("measLaChain",
              { params := ["wExp", "wMul", "W", "numMults", "numWinMul"],
                body := SExpr.mul
                          (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
                          (.app "measLookupAdd"
                            [.add (.var "wExp") (.var "wMul"), .var "W"]) }) := rfl

theorem cliffLaChain_lookup :
    geDefs.find? (fun q => q.1 == "cliffLaChain")
      = some ("cliffLaChain",
              { params := ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "numMults",
                           "numWinMul", "tSize"],
                body := SExpr.sum "m" (.var "numMults")
                          (.sum "p" (.lit 2)
                            (.sum "k" (.var "numWinMul")
                              (.add
                                (.add (.mul (.lit 2) (.var "wExp"))
                                      (.mul (.lit 2) (.var "wMul")))
                                (.app "cliffLookupAdd"
                                  [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits",
                                   .var "gSep", .var "pieceLen",
                                   .mul (.add (.mul (.add (.mul (.lit 2) (.var "m"))
                                                (.var "p")) (.var "numWinMul"))
                                          (.var "k"))
                                        (.var "tSize")]))) ) }) := rfl

theorem toffLaChain_value (F : Nat) (c : Ctx) (A B C D E G H : SExpr)
    (weV wmV b g p nm nwm : Nat) (hbg : 1 ≤ b + g)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((weV : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((wmV : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c C = ((b : ℕ) : ℂ))
    (hD : ∀ f, SExpr.evalF geDefs f c D = ((g : ℕ) : ℂ))
    (hE : ∀ f, SExpr.evalF geDefs f c E = ((p : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c G = ((nm : ℕ) : ℂ))
    (hH : ∀ f, SExpr.evalF geDefs f c H = ((nwm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "toffLaChain" [A, B, C, D, E, G, H])
      = ((toffLaChainN weV wmV b g p nm nwm : ℕ) : ℂ) := by
  simp only [toffLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app7_unfold "toffLaChain" "wExp" "wMul" "bits" "gSep" "pieceLen" "numMults"
        "numWinMul" _ toffLaChain_lookup (F + 4) c A B C D E G H,
      hA (F + 4), hB (F + 4), hC (F + 4), hD (F + 4), hE (F + 4), hG (F + 4), hH (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((weV : ℕ) : ℂ)) :: ("wMul", ((wmV : ℕ) : ℂ))
                      :: ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: ("numMults", ((nm : ℕ) : ℂ))
                      :: ("numWinMul", ((nwm : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwm : ∀ f, SExpr.evalF geDefs f c1 (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnm : ∀ f, SExpr.evalF geDefs f c1 (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnwm : ∀ f, SExpr.evalF geDefs f c1 (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lws : ∀ f, SExpr.evalF geDefs f c1 (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c1 _ _ weV wmV (lwe f) (lwm f)
  exact evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm * nwm) (toffLookupAddN (weV + wmV) b g p)
    (evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm) nwm
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 nm (evalF_lit_any geDefs (F + 4) c1 2) (lnm (F + 4)))
      (lnwm (F + 4)))
    (toffLookupAdd_value F c1 _ _ _ _ (weV + wmV) b g p hbg lws lb lg lp)

theorem measLaChain_value (F : Nat) (c : Ctx) (A B C D E : SExpr) (weV wmV Wv nm nwm : Nat)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((weV : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((wmV : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c C = ((Wv : ℕ) : ℂ))
    (hD : ∀ f, SExpr.evalF geDefs f c D = ((nm : ℕ) : ℂ))
    (hE : ∀ f, SExpr.evalF geDefs f c E = ((nwm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "measLaChain" [A, B, C, D, E])
      = ((measLaChainN weV wmV Wv nm nwm : ℕ) : ℂ) := by
  simp only [measLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app5_unfold "measLaChain" "wExp" "wMul" "W" "numMults" "numWinMul" _
        measLaChain_lookup (F + 4) c A B C D E,
      hA (F + 4), hB (F + 4), hC (F + 4), hD (F + 4), hE (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((weV : ℕ) : ℂ)) :: ("wMul", ((wmV : ℕ) : ℂ))
                      :: ("W", ((Wv : ℕ) : ℂ)) :: ("numMults", ((nm : ℕ) : ℂ))
                      :: ("numWinMul", ((nwm : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwm : ∀ f, SExpr.evalF geDefs f c1 (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnm : ∀ f, SExpr.evalF geDefs f c1 (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnwm : ∀ f, SExpr.evalF geDefs f c1 (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lws : ∀ f, SExpr.evalF geDefs f c1 (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c1 _ _ weV wmV (lwe f) (lwm f)
  exact evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm * nwm) (measLookupAddN (weV + wmV) Wv)
    (evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm) nwm
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 nm (evalF_lit_any geDefs (F + 4) c1 2) (lnm (F + 4)))
      (lnwm (F + 4)))
    (measLookupAdd_value F c1 _ _ (weV + wmV) Wv lws lW)

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE THREE-LEVEL `Σ`.**  `m < numMults`, `p < 2`, `k < numWinMul`, and the cell's
`tOff` — `((2m+p)·numWinMul + k)·tSize` — moves with ALL THREE, so the summand is a different table
SLICE at every trip.  §20b's `cliffLookupAdd_value` is stated at an ARBITRARY argument `SExpr` and
an ARBITRARY `Ctx`, which is exactly what lets it be spent three binders deep; a `Ctx`-pinned
version could not go there. -/
theorem cliffLaChain_value (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr)
    (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((weV : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((wmV : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c C = ((Wv : ℕ) : ℂ))
    (hD : ∀ f, SExpr.evalF geDefs f c D = ((b : ℕ) : ℂ))
    (hE : ∀ f, SExpr.evalF geDefs f c E = ((g : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c G = ((p : ℕ) : ℂ))
    (hH : ∀ f, SExpr.evalF geDefs f c H = ((nm : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c I = ((nwm : ℕ) : ℂ))
    (hJ : ∀ f, SExpr.evalF geDefs f c J = ((tsz : ℕ) : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 7) c (SExpr.app "cliffLaChain" [A, B, C, D, E, G, H, I, J])
      = ((modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB : ℕ) : ℂ) := by
  simp only [modExpCliffN]
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app9_unfold "cliffLaChain" "wExp" "wMul" "W" "bits" "gSep" "pieceLen" "numMults"
        "numWinMul" "tSize" _ cliffLaChain_lookup (F + 6) c A B C D E G H I J,
      hA (F + 6), hB (F + 6), hC (F + 6), hD (F + 6), hE (F + 6), hG (F + 6), hH (F + 6),
      hI (F + 6), hJ (F + 6)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((weV : ℕ) : ℂ)) :: ("wMul", ((wmV : ℕ) : ℂ))
                      :: ("W", ((Wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ))
                      :: ("gSep", ((g : ℕ) : ℂ)) :: ("pieceLen", ((p : ℕ) : ℂ))
                      :: ("numMults", ((nm : ℕ) : ℂ)) :: ("numWinMul", ((nwm : ℕ) : ℂ))
                      :: ("tSize", ((tsz : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwm : ∀ f, SExpr.evalF geDefs f c1 (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnm : ∀ f, SExpr.evalF geDefs f c1 (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnwm : ∀ f, SExpr.evalF geDefs f c1 (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lts : ∀ f, SExpr.evalF geDefs f c1 (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have larrT : ∀ j, c1.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrT j
  have larrB : ∀ j, c1.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrB j
  refine geSumF (F + 6) c1 "m" (.var "numMults") _ nm
    (fun mm => ∑ pp ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
      (2 * weV + 2 * wmV
        + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB))
    (by rw [lnm (F + 6)]; simp only [toN, toI_natCast, Int.toNat_natCast]) ?_
  intro mm _
  set c2 : Ctx := c1.withVar "m" ((mm : ℕ) : ℂ) with hc2
  have mwe := geUnder c1 "m" "wExp" ((mm : ℕ) : ℂ) weV (by decide) lwe
  have mwm := geUnder c1 "m" "wMul" ((mm : ℕ) : ℂ) wmV (by decide) lwm
  have mW := geUnder c1 "m" "W" ((mm : ℕ) : ℂ) Wv (by decide) lW
  have mb := geUnder c1 "m" "bits" ((mm : ℕ) : ℂ) b (by decide) lb
  have mg := geUnder c1 "m" "gSep" ((mm : ℕ) : ℂ) g (by decide) lg
  have mp := geUnder c1 "m" "pieceLen" ((mm : ℕ) : ℂ) p (by decide) lp
  have mnwm := geUnder c1 "m" "numWinMul" ((mm : ℕ) : ℂ) nwm (by decide) lnwm
  have mts := geUnder c1 "m" "tSize" ((mm : ℕ) : ℂ) tsz (by decide) lts
  have mm' := geSelfV c1 "m" mm
  have marrT := geArrUnder c1 "m" "T" ((mm : ℕ) : ℂ) tT larrT
  have marrB := geArrUnder c1 "m" "Tbar" ((mm : ℕ) : ℂ) tB larrB
  refine geSumF (F + 6) c2 "p" (.lit 2) _ 2
    (fun pp => ∑ k ∈ Finset.range nwm,
      (2 * weV + 2 * wmV
        + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB))
    (by rw [evalF_lit_any]; simp only [toN, toI_natCast, Int.toNat_natCast]) ?_
  intro pp _
  set c3 : Ctx := c2.withVar "p" ((pp : ℕ) : ℂ) with hc3
  have pwe := geUnder c2 "p" "wExp" ((pp : ℕ) : ℂ) weV (by decide) mwe
  have pwm := geUnder c2 "p" "wMul" ((pp : ℕ) : ℂ) wmV (by decide) mwm
  have pW := geUnder c2 "p" "W" ((pp : ℕ) : ℂ) Wv (by decide) mW
  have pb := geUnder c2 "p" "bits" ((pp : ℕ) : ℂ) b (by decide) mb
  have pg := geUnder c2 "p" "gSep" ((pp : ℕ) : ℂ) g (by decide) mg
  have pp' := geUnder c2 "p" "pieceLen" ((pp : ℕ) : ℂ) p (by decide) mp
  have pnwm := geUnder c2 "p" "numWinMul" ((pp : ℕ) : ℂ) nwm (by decide) mnwm
  have pts := geUnder c2 "p" "tSize" ((pp : ℕ) : ℂ) tsz (by decide) mts
  have pm := geUnder c2 "p" "m" ((pp : ℕ) : ℂ) mm (by decide) mm'
  have pp2 := geSelfV c2 "p" pp
  have parrT := geArrUnder c2 "p" "T" ((pp : ℕ) : ℂ) tT marrT
  have parrB := geArrUnder c2 "p" "Tbar" ((pp : ℕ) : ℂ) tB marrB
  refine geSumF (F + 6) c3 "k" (.var "numWinMul") _ nwm
    (fun k => 2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB)
    (by rw [pnwm (F + 6)]; simp only [toN, toI_natCast, Int.toNat_natCast]) ?_
  intro k _
  set c4 : Ctx := c3.withVar "k" ((k : ℕ) : ℂ) with hc4
  have kwe := geUnder c3 "k" "wExp" ((k : ℕ) : ℂ) weV (by decide) pwe
  have kwm := geUnder c3 "k" "wMul" ((k : ℕ) : ℂ) wmV (by decide) pwm
  have kW := geUnder c3 "k" "W" ((k : ℕ) : ℂ) Wv (by decide) pW
  have kb := geUnder c3 "k" "bits" ((k : ℕ) : ℂ) b (by decide) pb
  have kg := geUnder c3 "k" "gSep" ((k : ℕ) : ℂ) g (by decide) pg
  have kp := geUnder c3 "k" "pieceLen" ((k : ℕ) : ℂ) p (by decide) pp'
  have knwm := geUnder c3 "k" "numWinMul" ((k : ℕ) : ℂ) nwm (by decide) pnwm
  have kts := geUnder c3 "k" "tSize" ((k : ℕ) : ℂ) tsz (by decide) pts
  have km := geUnder c3 "k" "m" ((k : ℕ) : ℂ) mm (by decide) pm
  have kpp := geUnder c3 "k" "p" ((k : ℕ) : ℂ) pp (by decide) pp2
  have kk := geSelfV c3 "k" k
  have karrT := geArrUnder c3 "k" "T" ((k : ℕ) : ℂ) tT parrT
  have karrB := geArrUnder c3 "k" "Tbar" ((k : ℕ) : ℂ) tB parrB
  have kws : ∀ f, SExpr.evalF geDefs f c4 (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c4 _ _ weV wmV (kwe f) (kwm f)
  have kto : ∀ f, SExpr.evalF geDefs f c4
      (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p")) (.var "numWinMul"))
        (.var "k")) (.var "tSize"))
      = ((((2 * mm + pp) * nwm + k) * tsz : ℕ) : ℂ) := by
    intro f
    exact evalF_mul_nat geDefs f c4 _ _ ((2 * mm + pp) * nwm + k) tsz
      (evalF_add_nat geDefs f c4 _ _ ((2 * mm + pp) * nwm) k
        (evalF_mul_nat geDefs f c4 _ _ (2 * mm + pp) nwm
          (evalF_add_nat geDefs f c4 _ _ (2 * mm) pp
            (evalF_mul_nat geDefs f c4 _ _ 2 mm (evalF_lit_any geDefs f c4 2) (km f))
            (kpp f))
          (knwm f))
        (kk f))
      (kts f)
  exact evalF_add_nat geDefs (F + 6) c4 _ _ (2 * weV + 2 * wmV)
    (cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB)
    (evalF_add_nat geDefs (F + 6) c4 _ _ (2 * weV) (2 * wmV)
      (evalF_mul_nat geDefs (F + 6) c4 _ _ 2 weV (evalF_lit_any geDefs (F + 6) c4 2) (kwe (F + 6)))
      (evalF_mul_nat geDefs (F + 6) c4 _ _ 2 wmV (evalF_lit_any geDefs (F + 6) c4 2)
        (kwm (F + 6))))
    (cliffLookupAdd_value F c4 _ _ _ _ _ _ (weV + wmV) Wv b g p
      (((2 * mm + pp) * nwm + k) * tsz) tT tB hbg kws kW kb kg kp kto karrT karrB)

/-! ### §23f THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- ⚠ NINE names AND **TWO** tables.  `ctxOf` alone would read the whole `cliffLaChain` `Σ` as
`0` — the `specFreeName` vacuity that has cost this tree a column before. -/
noncomputable def geCtxME (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                        ("pieceLen", p), ("numMults", nm), ("numWinMul", nwm),
                        ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxME_vars (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) :
    (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)), ("wMul", ((wmV : ℕ) : ℂ)),
       ("W", ((Wv : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("numMults", ((nm : ℕ) : ℂ)),
       ("numWinMul", ((nwm : ℕ) : ℂ)), ("tSize", ((tsz : ℕ) : ℂ))] := rfl

theorem geCtxME_lookupT (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB).lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxME]

theorem geCtxME_lookupTbar (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB).lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxME]

theorem gModExpIdealLoaded_resource_is_the_parse :
    geModExpReq.resource =
      [ (ResKey.toffoli,
         .app "toffLaChain"
           [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
            .var "numMults", .var "numWinMul"])
      , (ResKey.t,
         .mul (.lit 7)
           (.app "toffLaChain"
             [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
              .var "numMults", .var "numWinMul"]))
      , (ResKey.clifford,
         .app "cliffLaChain"
           [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
            .var "numMults", .var "numWinMul", .var "tSize"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas,
         .app "measLaChain"
           [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]) ] := rfl

set_option maxHeartbeats 1000000 in
theorem gModExpIdealLoaded_R_count_parsed (dim weV wmV Wv b g p nm nwm tsz : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) :
    specCostOK geModExpReq geDefs 64 (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB)
      (modExpCost weV wmV Wv b g p nm nwm tsz tT tB) := by
  set c : Ctx := geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB with hc
  have lwe : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f c (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lW : ∀ f, SExpr.evalF geDefs f c (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lb : ∀ f, SExpr.evalF geDefs f c (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lg : ∀ f, SExpr.evalF geDefs f c (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lp : ∀ f, SExpr.evalF geDefs f c (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lnm : ∀ f, SExpr.evalF geDefs f c (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lnwm : ∀ f, SExpr.evalF geDefs f c (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lts : ∀ f, SExpr.evalF geDefs f c (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc]; exact geCtxME_lookupT dim weV wmV Wv b g p nm nwm tsz tT tB j
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc]; exact geCtxME_lookupTbar dim weV wmV Wv b g p nm nwm tsz tT tB j
  have htoff : SExpr.evalF geDefs 64 c
      (SExpr.app "toffLaChain"
        [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen", .var "numMults",
         .var "numWinMul"])
      = ((toffLaChainN weV wmV b g p nm nwm : ℕ) : ℂ) :=
    toffLaChain_value 59 c _ _ _ _ _ _ _ weV wmV b g p nm nwm hbg lwe lwm lb lg lp lnm lnwm
  have hmeas : SExpr.evalF geDefs 64 c
      (SExpr.app "measLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
      = ((measLaChainN weV wmV Wv nm nwm : ℕ) : ℂ) :=
    measLaChain_value 59 c _ _ _ _ _ weV wmV Wv nm nwm lwe lwm lW lnm lnwm
  have hcliff : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB : ℕ) : ℂ) :=
    cliffLaChain_value 57 c _ _ _ _ _ _ _ _ _ weV wmV Wv b g p nm nwm tsz tT tB hbg
      lwe lwm lW lb lg lp lnm lnwm lts harrT harrB
  intro key val hmem
  rw [gModExpIdealLoaded_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffLaChainN weV wmV b g p nm nwm) htoff
  · exact toI_of_natCast_eq (m := 7 * toffLaChainN weV wmV b g p nm nwm)
      (evalF_mul_nat geDefs 64 c _ _ 7 (toffLaChainN weV wmV b g p nm nwm)
        (evalF_lit_any geDefs 64 c 7) htoff)
  · exact toI_of_natCast_eq (m := modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLaChainN weV wmV Wv nm nwm) hmeas

theorem gModExpIdealLoaded_R_count_parsed_holds
    (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ weV + wmV) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE pbE wbE azE xwE rbE nmE nwE nwmE tszE ctE cbE naE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = weV)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wmV)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hnm : nmE.eval env [("T", tT), ("Tbar", tB)] = nm)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (htsz : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (weV + wmV) + 30) env
        (Circ.call "gModExpIdealLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
           naE] m))
      geModExpReq geDefs 64 (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB) :=
  Meaning.SpecCost.intro
    (gModExpIdealLoaded_elab_cost env env off weE wmE WE bE gE pE pbE wbE azE xwE rbE nmE nwE
      nwmE tszE ctE cbE naE m hm tT tB rfl rfl weV wmV Wv b g p nm nwm tsz
      hwe hwm hW hb hg hp hnm hnwm htsz hw2)
    (gModExpIdealLoaded_R_count_parsed dim weV wmV Wv b g p nm nwm tsz tT tB hbg)

/-! ### §23g ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gModExpIdealLoaded` at `wExp = 1, wMul = 1, W = 3, bits = 4, gSep = 2, pieceLen = 2, pBase = 0,
wBase = 10, addrZone = 20, expWire = 52, recBase = 53, numMults = 1, numWin = 1, numWinMul = 4,
tSize = 8, ctrl = 54, cb = 0, nA = 1`, `dim = 64`.  `regWidth(4,2,2) = 10`, `pieceCount(4,2) = 2`,
`zoneStride(1,1) = 2·2 + 2¹ + 2¹ = 8`:

* `0 < numMults` — `0 < 1` ✓ · `0 < numWinMul` — `0 < 4` ✓ · `0 < wExp` ✓ · `0 < wMul` ✓;
* **`numWinMul = ceilDiv(pieceCount(bits,gSep)·pieceLen, wMul)`** — `⌈(2·2)/1⌉ = 4` ✓
  ★ the conjunct an earlier probe violated by measuring at `numWinMul = 1`;
* `pBase + regWidth ≤ wBase` — `0 + 10 ≤ 10` ✓;
* `wBase + regWidth ≤ addrZone` — `10 + 10 ≤ 20` ✓;
* `addrZone + numWinMul·zoneStride ≤ expWire` — `20 + 4·8 = 52 ≤ 52` ✓;
* `expWire + numMults·wExp ≤ ctrl` — `52 + 1 = 53 ≤ 54` ✓;
* `ctrl < dim` — `54 < 64` ✓.

★ The cost is NONZERO on FOUR keys, and is EXACTLY twice §22's `{t := 308, toff := 44,
cliff := 308, meas := 24}` — one multiplication is two passes of the Σ-fold. -/

theorem gModExpIdealLoaded_circuit_costs_eightyeight_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 100 []
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      = some { t := 616, toff := 88, cliff := 616, meas := 48 } := rfl

theorem gModExpIdealLoaded_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * (1 + 1) + 30) []
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      geModExpReq geDefs 64
      (geCtxME 64 1 1 3 4 2 2 1 4 8 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gModExpIdealLoaded_R_count_parsed_holds 64 1 1 3 4 2 2 1 4 8
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 1) (.lit 1) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 0) (.lit 10) (.lit 20) (.lit 52)
    (.lit 53) (.lit 1) (.lit 1) (.lit 4) (.lit 8) (.lit 54) (.lit 0) (.lit 1) MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### §23h ⚠⚠ THE NEGATIVE CONTROLS -/

theorem gModExpIdealLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A COST THAT BILLS ONE PASS PER MULTIPLICATION INSTEAD OF TWO IS REFUTED.**  The `Σ p < 2`
is the `.seq` of `gMultiplicationRwLoaded`; dropping the `pass = 1` half loses
`∑ m < numMults . mulAddCliff(m, 1)`.  ⚠ Stated as an EQUATION (`Finset.sum_add_distrib` inside
`modExpCliffN_as_two_passes`), not as a bound — the unsound-negative-control trap. -/
theorem gModExpIdealLoaded_refutes_a_single_pass_cost
    (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hnz : ∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 1 nwm tsz tT tB ≠ 0) :
    ¬ specCostOK geModExpReq geDefs 64 (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB)
        { modExpCost weV wmV Wv b g p nm nwm tsz tT tB with
          cliff := ∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 0 nwm tsz tT tB } := by
  intro h
  have hgood := gModExpIdealLoaded_R_count_parsed dim weV wmV Wv b g p nm nwm tsz tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"]))
        ∈ geModExpReq.resource := by
    rw [gModExpIdealLoaded_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  have key : modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB
      = (∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 0 nwm tsz tT tB)
        + ∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 1 nwm tsz tT tB := by
    rw [modExpCliffN_as_two_passes]
    simp only [mulRwCliffN]
    rw [Finset.sum_add_distrib]
  simp only [modExpCost, key] at h2
  omega

/-- ⚠ …and the TABLE is load-bearing on this column too: the two `Σ`s over `T`/`Tbar` are inside
`cliffLookupAdd`, so a different table is a different Clifford count. -/
theorem gModExpIdealLoaded_sees_the_table :
    modExpCliffN 1 1 3 4 2 2 1 4 8 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) = 616
      ∧ modExpCliffN 1 1 3 4 2 2 1 4 8 (fun _ => 0) (fun _ => 0) = 440 := ⟨by decide, by decide⟩

-- §23 — the modular-exponentiation chain (2026-08-25)
#print axioms evalF_app7_unfold
#print axioms evalF_app9_unfold
#print axioms gMultiplicationRwLoaded_defines
#print axioms gModExpIdealLoaded_defines
#print axioms gMultiplicationRwLoaded_elab_cost
#print axioms gModExpIdealLoaded_elab_cost
#print axioms toffLaChain_value
#print axioms measLaChain_value
#print axioms cliffLaChain_value
#print axioms gModExpIdealLoaded_resource_is_the_parse
#print axioms gModExpIdealLoaded_R_count_parsed
#print axioms gModExpIdealLoaded_R_count_parsed_holds
#print axioms gModExpIdealLoaded_circuit_costs_eightyeight_toffoli
#print axioms gModExpIdealLoaded_column_is_satisfiable
#print axioms gModExpIdealLoaded_unelaborated_call_refuses_to_price
#print axioms gModExpIdealLoaded_refutes_a_single_pass_cost
#print axioms gModExpIdealLoaded_sees_the_table

/-! ## §24 ★★★★★★ `ge2021Ideal` — **THE WHOLE-PROGRAM COLUMN, AT AN ADMISSIBLE POINT**

★★★ PRE-FLIGHT FIRST.  `ge2021Ideal` is `UNPRICEABLE` on the bare grid — 14400 tries, 14400
discarded, refused most often by `nA % wExp = 0` — so it was seeded:

```
lake env lean --run scripts/ProbeSpecPreflight.lean FormalRV/Audit/GidneyEkera2021/60_GE2021.prog \
  --only ge2021Ideal --points 40 \
  --pin wExp=2,wMul=2,W=2,bits=4,gSep=2,pieceLen=2,numMults=2,numWinMul=2,numWin=2,tSize=4,\
nA=4,ehM=4,ehL=0,ehD=8,N=15,Ninv=15,cm=1,pBase=0,wBase=10,addrZone=20,accBase=52,addBase=56,\
expWire=61,recBase=65,ctrl=69
```
→ **AGREES**, `1 tried, 0 DISCARDED for failing requires, 1 kept`, all five constrained keys equal:
`toffoli 296 · t 2078 · clifford 1937 · rot 6 · meas 166`.  **THE POINT SATISFIES THE BLOCK'S OWN
`requires`, AND THAT IS THE WHOLE DIFFERENCE FROM CainXu's §21h**, which was welded at a point
violating five conjuncts and was refuted at the first admissible one.  §24e checks every conjunct
again, by hand and (where decidable) in Lean.

## ★★ THE SUBJECT IS NOT A `Circ.call`

`ge2021Ideal` is a `program` block, so it is ABSENT from `geGadgets` (`ge2021Ideal_is_not_a_gadget`
below is that fact as a theorem).  The subject is `elabAt geGadgets aenv 42 env geProgC`, where
`geProgC` is `prog_def` — the file's own program circuit.  ⚠ A future agent must NOT reach for the
`.call` shape: there is nothing to find.

⚠⚠ AND `CainXu2026/PPMTransport.lean`'s CLAIM THAT GE2021 "does not come through `parseChecked`,
so there is no `Circ` for the left-hand side" IS **RETRACTED HERE**: `prog_env geGadgets` has always
gone through `parseChecked` (`FromProg.lean:elabProgEnv`), so the file parses, and `prog_def geProgC`
below binds the `Circ`.  (That file is not mine to edit; the correction is recorded here.)

## ⚠ THE FUEL FLOOR IS 42, FITTED AS `last-bad + 1` AT TWO WIDTHS

`scripts/ge_probe_top.lean` sweeps 0…64 at `numMults = 2` and at `numMults = 3`: `none` at 41,
`some` at 42, **at both**, and the vector is unchanged at 42, 50, 55, 60, 70 and 96.  ⚠ NOT "raise
it until it stops moving" (rule 2 — trustworthy fuel is not an up-set); the floor was located from
below at two points and the plateau checked afterwards.  ★ And the elaborate is GROUND **and**
`freeVars`-clean at 42: the probe reads `(hasCall = false, freeVars = [])`, which is rule 1 — a
free loop variable prices as `0` and `hasCall` cannot see it.

## ⚠⚠ WHAT THIS COLUMN IS AND IS NOT

The SPEC half (§24d) is `∀`-quantified in all fourteen parameters and both tables.  The CIRCUIT half
is **at one point**, because `Circ.cost?` returns a vector only once every `.call` is peeled, and
the program's own top level is not a gadget so there is no `elab_call_idM` to peel it symbolically.
Which keys: `toffoli t clifford rot meas`.  The block also declares `qubits`; `specCostOK` reads it
as `True` and **this file does not prove the qubit column**. -/

prog_def geProgC from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

/-- ★ The program is NOT in the gadget environment — `prog_env` binds gadgets only.  This is the
`measadder-is-a-program-block-so-its-row-is-unstatable` shape; here `prog_def` supplies what is
missing, and this theorem says which door was used. -/
theorem ge2021Ideal_is_not_a_gadget : GadgetEnv.find geGadgets "ge2021Ideal" = none := rfl

/-- …and the program circuit is not already inlined: it still carries calls before elaboration. -/
theorem geProgC_has_calls : Circ.hasCall geProgC = true := rfl

/-! ### §24a THE MISSING `Ctx`-GENERAL VALUE LEMMA — `regWidth` AT AN ARBITRARY CONTEXT

⚠ §9b's `regWidth_value` is PINNED to `geCtxR`, and a `Ctx`-pinned value lemma cannot be spent
here (the lesson §19b and §20a each paid for once).  This is the same proof at an arbitrary `Ctx`
and arbitrary argument `SExpr`s. -/

def regWidthN (b g p : Nat) : Nat := (b + g - 1) / g * (2 * p + 1)

theorem regWidth_value_gen (F : Nat) (c : Ctx) (BE GE PE : SExpr) (b g p : Nat)
    (hbg : 1 ≤ b + g)
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "regWidth" [BE, GE, PE])
      = ((regWidthN b g p : ℕ) : ℂ) := by
  simp only [regWidthN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup (F + 2) c BE GE PE,
      hB (F + 2), hG (F + 2), hP (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hright : SExpr.evalF geDefs (F + 2) c1 (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1))
      = ((2 * p + 1 : ℕ) : ℂ) :=
    evalF_add_nat geDefs (F + 2) c1 _ _ (2 * p) 1
      (evalF_mul_nat geDefs (F + 2) c1 _ _ 2 p (evalF_lit_any geDefs (F + 2) c1 2)
        (by rw [evalF_var_any]; exact l3))
      (evalF_lit_any geDefs (F + 2) c1 1)
  have hpc : SExpr.evalF geDefs (F + 2) c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show F + 2 = (F + 1) + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show F + 1 = F + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs F c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs F c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs F c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs F c3 1))
      (by rw [evalF_var_any]; exact n2)
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ ((b + g - 1) / g) (2 * p + 1) hpc hright

/-! ### §24b THE CLOSED FORM — the eight `define`s the top line reads, and nothing invented -/

def toffCosetPrepN (bits cm : Nat) : Nat := cm * (2 * bits) + bits * (2 * bits) + 2 * bits

def cliffCosetPrepN (bits cm nn ninv kv : Nat) : Nat :=
  cm + mulFromLowCliffN bits nn ninv cm
    + (2 * FormalRV.QParamSpec.Grover.popcN kv bits + 4 * bits)

def tIdealReadN (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, min (ladderLenN weV nA mv i) 1

def rotIdealReadN (weV nA mv : Nat) : Nat :=
  2 * ∑ i ∈ Finset.range weV, (ladderLenN weV nA mv i - 1)

def cliffIdealReadN (weV nA mv : Nat) : Nat :=
  weV + 2 * ∑ i ∈ Finset.range weV, ladderLenN weV nA mv i

/-- ★★★ THE WHOLE PROGRAM'S COST, spelled in the NESTING the artifact's own `resource` line parses
to — two coset preparations, the lookup-addition chain, the ideal-QFT readout ladder and the two
measurement bands. -/
def topCost (bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat) (tT tB : Nat → Nat) : Cost :=
  { toff := 2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm,
    t := 7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
         + ∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv,
    cliff := ((((cliffCosetPrepN bits cm nn ninv 1 + cliffCosetPrepN bits cm nn ninv 0
                  + nm * weV) + 1)
                + modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB)
               + ∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv)
             + 2 * nm * weV,
    rot := ∑ mv ∈ Finset.range nm, rotIdealReadN weV nA mv,
    meas := (measLaChainN weV wmV Wv nm nwm + nm * weV) + regWidthN bits g p }

/-! ### §24c THE CONTEXT AND THE PARSE PIN -/

/-- ⚠ THIRTEEN names and TWO tables.  A name missing here reads as `0` (`specFreeName` vacuity) and
the column would be about a different number — `cliffLaChain` alone reads nine of them. -/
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

/-- ⚠ SIX entries — the block declares `qubits` as well, and `specCostOK` reads that one as `True`.
Every list below was read off the artifact (`scripts/ge_probe_topres.lean`), not transcribed. -/
theorem ge2021Ideal_resource_is_the_parse :
    geTopReq.resource =
      [ (ResKey.toffoli,
         .add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
              (.app "toffLaChain"
                [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                 .var "numMults", .var "numWinMul"]))
      , (ResKey.t,
         .add (.mul (.lit 7)
                 (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                       (.app "toffLaChain"
                         [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                          .var "numMults", .var "numWinMul"])))
              (.sum "m" (.var "numMults")
                (.app "tIdealRead" [.var "wExp", .var "nA", .var "m"])))
      , (ResKey.clifford,
         .add
           (.add
             (.add
               (.add
                 (.add
                   (.add
                     (.app "cliffCosetPrep"
                       [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
                     (.app "cliffCosetPrep"
                       [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0]))
                   (.mul (.var "numMults") (.var "wExp")))
                 (.lit 1))
               (.app "cliffLaChain"
                 [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep",
                  .var "pieceLen", .var "numMults", .var "numWinMul", .var "tSize"]))
             (.sum "m" (.var "numMults")
               (.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"])))
           (.mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")))
      , (ResKey.rot,
         .sum "m" (.var "numMults")
           (.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]))
      , (ResKey.meas,
         .add (.add (.app "measLaChain"
                      [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
                    (.mul (.var "numMults") (.var "wExp")))
              (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.qubits,
         .add (.add (.add (.add
                (.mul (.lit 2) (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
                (.mul (.var "numWinMul") (.app "zoneStride" [.var "wExp", .var "wMul"])))
                (.mul (.lit 2) (.var "bits")))
                (.mul (.mul (.lit 2) (.var "numMults")) (.var "wExp")))
              (.lit 2)) ] := rfl

/-! ### §24d ★★★★★★ THE SPEC HALF — ∀-QUANTIFIED IN ALL FOURTEEN PARAMETERS AND BOTH TABLES -/

set_option maxHeartbeats 4000000 in
theorem ge2021Ideal_R_count_parsed (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ bits + g) (hninv : ninv ≤ 2 ^ bits) :
    specCostOK geTopReq geDefs 64
      (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB)
      (topCost bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB) := by
  set c : Ctx := geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB with hc
  have lb : ∀ f, SExpr.evalF geDefs f c (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lcm : ∀ f, SExpr.evalF geDefs f c (.var "cm") = ((cm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have ln : ∀ f, SExpr.evalF geDefs f c (.var "N") = ((nn : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have li : ∀ f, SExpr.evalF geDefs f c (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lwe : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f c (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lW : ∀ f, SExpr.evalF geDefs f c (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lg : ∀ f, SExpr.evalF geDefs f c (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lp : ∀ f, SExpr.evalF geDefs f c (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lnm : ∀ f, SExpr.evalF geDefs f c (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lnwm : ∀ f, SExpr.evalF geDefs f c (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lts : ∀ f, SExpr.evalF geDefs f c (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have lna : ∀ f, SExpr.evalF geDefs f c (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxTop_vars]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc]; exact geCtxTop_lookupT dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB j
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc]
    exact geCtxTop_lookupTbar dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB j
  -- the two coset preparations
  have hcp : SExpr.evalF geDefs 64 c (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
      = ((toffCosetPrepN bits cm : ℕ) : ℂ) :=
    toffCosetPrep_value 60 c _ _ bits cm lb lcm
  have hcc1 : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1])
      = ((cliffCosetPrepN bits cm nn ninv 1 : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 c _ _ _ _ _ bits cm nn ninv 1 hninv lb lcm ln li
      (fun f => evalF_lit_any geDefs f c 1)
  have hcc0 : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0])
      = ((cliffCosetPrepN bits cm nn ninv 0 : ℕ) : ℂ) :=
    cliffCosetPrep_value 58 c _ _ _ _ _ bits cm nn ninv 0 hninv lb lcm ln li
      (fun f => evalF_lit_any geDefs f c 0)
  -- the lookup-addition chain, §23's three
  have htl : SExpr.evalF geDefs 64 c
      (SExpr.app "toffLaChain"
        [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen", .var "numMults",
         .var "numWinMul"])
      = ((toffLaChainN weV wmV bits g p nm nwm : ℕ) : ℂ) :=
    toffLaChain_value 59 c _ _ _ _ _ _ _ weV wmV bits g p nm nwm hbg lwe lwm lb lg lp lnm lnwm
  have hml : SExpr.evalF geDefs 64 c
      (SExpr.app "measLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
      = ((measLaChainN weV wmV Wv nm nwm : ℕ) : ℂ) :=
    measLaChain_value 59 c _ _ _ _ _ weV wmV Wv nm nwm lwe lwm lW lnm lnwm
  have hcl : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB : ℕ) : ℂ) :=
    cliffLaChain_value 57 c _ _ _ _ _ _ _ _ _ weV wmV Wv bits g p nm nwm tsz tT tB hbg
      lwe lwm lW lb lg lp lnm lnwm lts harrT harrB
  have hrw : SExpr.evalF geDefs 64 c
      (SExpr.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      = ((regWidthN bits g p : ℕ) : ℂ) :=
    regWidth_value_gen 61 c _ _ _ bits g p hbg lb lg lp
  -- ★ THE THREE READOUT `Σ`s — one shape, three wrappers, exactly as §18's `ladderSum_value` says
  have hsum : ∀ (nmv : String) (gg : Nat → Nat),
      (∀ (mv : Nat), SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
        (SExpr.app nmv [.var "wExp", .var "nA", .var "m"]) = ((gg mv : ℕ) : ℂ)) →
      SExpr.evalF geDefs 64 c
          (.sum "m" (.var "numMults") (.app nmv [.var "wExp", .var "nA", .var "m"]))
        = ((∑ mv ∈ Finset.range nm, gg mv : ℕ) : ℂ) := by
    intro nmv gg hcell
    exact geSumF 64 c "m" (.var "numMults") _ nm gg
      (by rw [lnm 64]; simp only [toN, toI_natCast, Int.toNat_natCast])
      (fun j _ => hcell j)
  have hcellT : ∀ mv : Nat, SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
      (SExpr.app "tIdealRead" [.var "wExp", .var "nA", .var "m"])
      = ((tIdealReadN weV nA mv : ℕ) : ℂ) := by
    intro mv
    exact tIdealRead_value 61 (c.withVar "m" ((mv : ℕ) : ℂ)) _ _ _ weV nA mv
      (geUnder c "m" "wExp" ((mv : ℕ) : ℂ) weV (by decide) lwe)
      (geUnder c "m" "nA" ((mv : ℕ) : ℂ) nA (by decide) lna)
      (geSelfV c "m" mv)
  have hcellR : ∀ mv : Nat, SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
      (SExpr.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"])
      = ((rotIdealReadN weV nA mv : ℕ) : ℂ) := by
    intro mv
    exact rotIdealRead_value 61 (c.withVar "m" ((mv : ℕ) : ℂ)) _ _ _ weV nA mv
      (geUnder c "m" "wExp" ((mv : ℕ) : ℂ) weV (by decide) lwe)
      (geUnder c "m" "nA" ((mv : ℕ) : ℂ) nA (by decide) lna)
      (geSelfV c "m" mv)
  have hcellC : ∀ mv : Nat, SExpr.evalF geDefs 64 (c.withVar "m" ((mv : ℕ) : ℂ))
      (SExpr.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"])
      = ((cliffIdealReadN weV nA mv : ℕ) : ℂ) := by
    intro mv
    exact cliffIdealRead_value 61 (c.withVar "m" ((mv : ℕ) : ℂ)) _ _ _ weV nA mv
      (geUnder c "m" "wExp" ((mv : ℕ) : ℂ) weV (by decide) lwe)
      (geUnder c "m" "nA" ((mv : ℕ) : ℂ) nA (by decide) lna)
      (geSelfV c "m" mv)
  have hSumT := hsum "tIdealRead" (fun mv => tIdealReadN weV nA mv) hcellT
  have hSumR := hsum "rotIdealRead" (fun mv => rotIdealReadN weV nA mv) hcellR
  have hSumC := hsum "cliffIdealRead" (fun mv => cliffIdealReadN weV nA mv) hcellC
  have hnw : SExpr.evalF geDefs 64 c (.mul (.var "numMults") (.var "wExp"))
      = ((nm * weV : ℕ) : ℂ) := evalF_mul_nat geDefs 64 c _ _ nm weV (lnm 64) (lwe 64)
  have hcore : SExpr.evalF geDefs 64 c
      (.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
            (.app "toffLaChain"
              [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
               .var "numMults", .var "numWinMul"]))
      = ((2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm : ℕ) : ℂ) :=
    evalF_add_nat geDefs 64 c _ _ (2 * toffCosetPrepN bits cm)
      (toffLaChainN weV wmV bits g p nm nwm)
      (evalF_mul_nat geDefs 64 c _ _ 2 (toffCosetPrepN bits cm)
        (evalF_lit_any geDefs 64 c 2) hcp)
      htl
  intro key val hmem
  rw [ge2021Ideal_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq
      (m := 2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm) hcore
  · exact toI_of_natCast_eq
      (m := 7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
              + ∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv)
      (evalF_add_nat geDefs 64 c _ _
        (7 * (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm))
        (∑ mv ∈ Finset.range nm, tIdealReadN weV nA mv)
        (evalF_mul_nat geDefs 64 c _ _ 7
          (2 * toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm)
          (evalF_lit_any geDefs 64 c 7) hcore)
        hSumT)
  · refine toI_of_natCast_eq
      (m := ((((cliffCosetPrepN bits cm nn ninv 1 + cliffCosetPrepN bits cm nn ninv 0
                 + nm * weV) + 1)
               + modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB)
              + ∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv)
            + 2 * nm * weV) ?_
    refine evalF_add_nat geDefs 64 c _ _ _ (2 * nm * weV) ?_ ?_
    · refine evalF_add_nat geDefs 64 c _ _ _
        (∑ mv ∈ Finset.range nm, cliffIdealReadN weV nA mv) ?_ hSumC
      refine evalF_add_nat geDefs 64 c _ _ _
        (modExpCliffN weV wmV Wv bits g p nm nwm tsz tT tB) ?_ hcl
      refine evalF_add_nat geDefs 64 c _ _ _ 1 ?_ (evalF_lit_any geDefs 64 c 1)
      refine evalF_add_nat geDefs 64 c _ _ _ (nm * weV) ?_ hnw
      exact evalF_add_nat geDefs 64 c _ _ (cliffCosetPrepN bits cm nn ninv 1)
        (cliffCosetPrepN bits cm nn ninv 0) hcc1 hcc0
    · exact evalF_mul_nat geDefs 64 c _ _ (2 * nm) weV
        (evalF_mul_nat geDefs 64 c _ _ 2 nm (evalF_lit_any geDefs 64 c 2) (lnm 64)) (lwe 64)
  · exact toI_of_natCast_eq (m := ∑ mv ∈ Finset.range nm, rotIdealReadN weV nA mv) hSumR
  · exact toI_of_natCast_eq
      (m := (measLaChainN weV wmV Wv nm nwm + nm * weV) + regWidthN bits g p)
      (evalF_add_nat geDefs 64 c _ _ (measLaChainN weV wmV Wv nm nwm + nm * weV)
        (regWidthN bits g p)
        (evalF_add_nat geDefs 64 c _ _ (measLaChainN weV wmV Wv nm nwm) (nm * weV) hml hnw)
        hrw)
  · trivial   -- `qubits` : NOT constrained by `specCostOK`

/-! ### §24e ⚠ THE POINT, AND EVERY `requires` CONJUNCT CHECKED

`bits = 4, cm = 1, N = Ninv = 15, wExp = wMul = W = gSep = pieceLen = 2, numMults = 2,
numWin = 2, numWinMul = 2, tSize = 4, nA = 4, ehM = 4, ehL = 0, ehD = 8`, layout
`pBase 0 · wBase 10 · addrZone 20 · accBase 52 · addBase 56 · expWire 61 · recBase 65 · ctrl 69`,
`dim = 4096`.  `regWidth(4,2,2) = 10`, `pieceCount(4,2) = 2`, `zoneStride(2,2) = 2·4 + 2² + 2² = 16`.

* `0 < wExp` ✓ · `0 < numMults` ✓ · `0 < nA` ✓ · **`nA % wExp = 0`** — `4 % 2 = 0` ✓
  ★ the conjunct that made the un-pinned grid `UNPRICEABLE` (8148 of 14400 refusals);
* `0 < cm` ✓ · `cm ≤ bits` — `1 ≤ 4` ✓;
* `N % 2 = 1` — `15` odd ✓ · `N < 2^bits` — `15 < 16` ✓ · `N·Ninv % 2^bits = 1` — `225 % 16 = 1` ✓ ·
  `Ninv < 2^bits` ✓;
* `tSize = 2^W` — `4 = 2²` ✓ · `0 < numWinMul` ✓;
* `numWinMul·wMul ≥ pieceCount·pieceLen` — `2·2 = 4 ≥ 2·2 = 4` ✓;
* `numWinMul = ceilDiv(pieceCount·pieceLen, wMul)` — `⌈4/2⌉ = 2` ✓;
* `2 ≤ ehM` — `2 ≤ 4` ✓ · `ehD < 2^ehM` — `8 < 16` ✓;
* `nA = ehL + ehM` — `4 = 0 + 4` ✓ · `numMults·wExp − nA = ehL` — `4 − 4 = 0` ✓;
* `4·N ≤ ehD²` — `60 ≤ 64` ✓;
* **the Ekerå–Håstad factor conjuncts.**  `ehD² − 4N = 64 − 60 = 4`, `isqrt 4 = 2`, so
  `ehFactorHigh(8,15) = (8+2)/2 = 5` and `ehFactorLow(8,15) = (8−2)/2 = 3`.  Then
  `ehRootEq(5,8,15)` is `25 + 15 = 40 = 8·5` ✓, `ehRootEq(3,8,15)` is `9 + 15 = 24 = 8·3` ✓, and
  `1 < 3` ✓.  ★ `N = 15 = 3·5` is an odd COMPOSITE — CainXu's §21j records that `N` PRIME makes
  this conjunct set EMPTY, which is why `N = 3` cannot be used;
* `ge2021Layout`: `0+10 ≤ 10` ✓ · `10+10 ≤ 20` ✓ · `20 + 2·16 = 52 ≤ 52` ✓ · `52+4 = 56 ≤ 56` ✓ ·
  `56+4+1 = 61 ≤ 61` ✓ · `61 + 2·2 = 65 ≤ 65` ✓ · `65 + 2·2 = 69 ≤ 69` ✓ · `69 < 4096` ✓.

⚠ ALL of the above are ALSO checked by the pre-flight against the PARSED `requires` — it reports
`0 DISCARDED`, which is the machine-checked form of this list.  The decidable core is restated in
Lean below so the list is not merely prose. -/

/-- ⚠ THE ARITHMETIC CONJUNCTS, IN LEAN.  The `eh` factor conjuncts are stated at the two roots
`ehFactorLow(8,15) = 3` and `ehFactorHigh(8,15) = 5` — which is what `isqrt(8² − 4·15) = 2` makes
them — so this is the `ehRootEq` predicate itself, decided.  ⚠ `isqrt` is witnessed by
`2 · 2 = 8·8 − 4·15` (an EXACT square, so no rounding question arises) rather than by `Nat.sqrt`,
which is well-founded and does not reduce under `decide`. -/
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

/-- …and the LAYOUT conjuncts, with `regWidth(4,2,2)` and `zoneStride(2,2)` spelled out. -/
theorem ge2021Ideal_point_layout_holds :
    regWidthN 4 2 2 = 10
    ∧ 0 + regWidthN 4 2 2 ≤ 10 ∧ 10 + regWidthN 4 2 2 ≤ 20
    ∧ 20 + 2 * (2 * (2 + 2) + 2 ^ ((2 + 2) / 2) + 2 ^ ((2 + 2) - (2 + 2) / 2)) ≤ 52
    ∧ 52 + 4 ≤ 56 ∧ 56 + 4 + 1 ≤ 61 ∧ 61 + 2 * 2 ≤ 65 ∧ 65 + 2 * 2 ≤ 69 ∧ 69 < 4096 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### §24f ★★★★★★ THE WELD -/

def geTopT : Nat → Nat := fun j => (7 * j + 3) % 8
def geTopB : Nat → Nat := fun j => (5 * j + 1) % 8
def geTopTables : ArrEnv := [("T", geTopT), ("Tbar", geTopB)]

/-- The admissible point, as the elaboration `VarEnv` — a `program` block's parameters arrive
this way, not as `Circ.call` arguments. -/
def geTopEnv : VarEnv :=
  [("dim", 4096), ("bits", 4), ("cm", 1), ("N", 15), ("Ninv", 15),
   ("pBase", 0), ("wBase", 10), ("accBase", 52), ("addBase", 56),
   ("wExp", 2), ("wMul", 2), ("W", 2), ("w", 4), ("gSep", 2), ("pieceLen", 2),
   ("addrZone", 20), ("expWire", 61), ("recBase", 65),
   ("numMults", 2), ("numWin", 2), ("numWinMul", 2), ("tSize", 4),
   ("ctrl", 69), ("cb", 0), ("nA", 4), ("ehM", 4), ("ehL", 0), ("ehD", 8)]

/-- ★★★ THE CIRCUIT HALF — the whole program, inlined at the fuel floor and priced. -/
theorem ge2021Ideal_program_prices_at_fortytwo_peels :
    (elabAt geGadgets geTopTables 42 geTopEnv geProgC).costN? 0 geTopEnv geTopTables
      = some { t := 2078, toff := 296, cliff := 1937, rot := 6, meas := 166 } := rfl

/-- ⚠⚠ **THE FUEL FLOOR IS REAL, AND THE `∃` IN `SpecCost` IS LOAD-BEARING.**  One peel less and
the same subject refuses to price at all, so a `∀`-shaped wrapper would be satisfied by a program
that returns no vector. -/
theorem ge2021Ideal_program_at_fortyone_peels_refuses :
    (elabAt geGadgets geTopTables 41 geTopEnv geProgC).costN? 0 geTopEnv geTopTables = none := rfl

/-- The bridge from §24d's closed forms to the five numerals §24f measured.  ⚠ `decide`, not `rfl`:
`popcN` is a bit fold and four of the five keys carry `Finset.range` sums. -/
theorem topCost_at_the_point :
    topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB
      = { t := 2078, toff := 296, cliff := 1937, rot := 6, meas := 166 } := by decide

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE `ge2021Ideal` COLUMN, WELDED AT AN ADMISSIBLE POINT.**  The subject is
`prog_def geProgC` — the artifact's own program circuit — and the obligation is the artifact's own
`resource` block, read off disk by `qparmspec_def`.

⚠ AT ONE POINT ON THE CIRCUIT SIDE, and saying so is the point; the SPEC side (§24d) is general in
all fourteen parameters and both tables, so the residue is entirely on the circuit side and is
exactly "peel a `program` block symbolically", for which there is no `elab_call_idM`.
★ Unlike CainXu's §21h, the point here **satisfies every conjunct of the block's own `requires`** —
§24e, and the pre-flight's `0 DISCARDED`. -/
theorem ge2021Ideal_R_count_parsed_holds :
    SpecCost geTopEnv geTopTables (elabAt geGadgets geTopTables 42 geTopEnv geProgC)
      geTopReq geDefs 64 (geCtxTop 4096 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB) := by
  refine Meaning.SpecCost.intro ge2021Ideal_program_prices_at_fortytwo_peels ?_
  have h := ge2021Ideal_R_count_parsed 4096 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB
    (by norm_num) (by norm_num)
  rwa [topCost_at_the_point] at h

/-- ★ …and this IS the anti-vacuity certificate the other columns ship, because §24e's conjuncts
hold at the very point §24f welds at.  FOUR of the five keys are NONZERO, and `rot = 6` is the one
CainXu's readout ladder got wrong — here `nA % wExp = 0` is a `requires` conjunct and the ladder
agrees. -/
theorem ge2021Ideal_column_is_satisfiable :
    SpecCost geTopEnv geTopTables (elabAt geGadgets geTopTables 42 geTopEnv geProgC)
      geTopReq geDefs 64 (geCtxTop 4096 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB)
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).toff ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).t ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).cliff ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).rot ≠ 0
    ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).meas ≠ 0 :=
  ⟨ge2021Ideal_R_count_parsed_holds, by rw [topCost_at_the_point]; decide,
   by rw [topCost_at_the_point]; decide, by rw [topCost_at_the_point]; decide,
   by rw [topCost_at_the_point]; decide, by rw [topCost_at_the_point]; decide⟩

/-! ### §24g ⚠⚠ THE NEGATIVE CONTROLS -/

/-- ⚠⚠ **A COST THAT FORGETS ONE OF THE TWO COSET PREPARATIONS IS REFUTED.**  The program runs
`cosetPrepFromZero` twice — at `k = 1` and at `k = 0` — and the two differ only in the constant
added, so a one-preparation Toffoli count is short by exactly `toffCosetPrep(bits, cm)`.  Stated as
an EQUATION, not a bound. -/
theorem ge2021Ideal_refutes_a_single_coset_prep_cost
    (dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ bits + g) (hninv : ninv ≤ 2 ^ bits) (hnz : toffCosetPrepN bits cm ≠ 0) :
    ¬ specCostOK geTopReq geDefs 64
        (geCtxTop dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB)
        { topCost bits cm nn ninv weV wmV Wv g p nm nwm tsz nA tT tB with
          toff := toffCosetPrepN bits cm + toffLaChainN weV wmV bits g p nm nwm } := by
  intro h
  have hgood := ge2021Ideal_R_count_parsed dim bits cm nn ninv weV wmV Wv g p nm nwm tsz nA
    tT tB hbg hninv
  have hmem : (ResKey.toffoli,
      (SExpr.add (.mul (.lit 2) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
                 (.app "toffLaChain"
                   [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
                    .var "numMults", .var "numWinMul"])))
        ∈ geTopReq.resource := by
    rw [ge2021Ideal_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [topCost] at h2
  omega

/-- ⚠ …and the TABLE is load-bearing at the top too: at `T ≡ Tbar ≡ 0` the whole program's Clifford
column drops from `1937` to `1521` (the `cliffLaChain` term alone moves `1656 → 1240`), so the
column is genuinely a function of the lookup DATA and not of the parameters alone. -/
theorem ge2021Ideal_sees_the_table :
    (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 geTopT geTopB).cliff = 1937
      ∧ (topCost 4 1 15 15 2 2 2 2 2 2 2 4 4 (fun _ => 0) (fun _ => 0)).cliff = 1521 :=
  ⟨by decide, by decide⟩

-- §24 — the whole-program column (2026-08-25)
#print axioms ge2021Ideal_is_not_a_gadget
#print axioms geProgC_has_calls
#print axioms regWidth_value_gen
#print axioms ge2021Ideal_resource_is_the_parse
#print axioms ge2021Ideal_R_count_parsed
#print axioms ge2021Ideal_point_arithmetic_holds
#print axioms ge2021Ideal_point_layout_holds
#print axioms ge2021Ideal_program_prices_at_fortytwo_peels
#print axioms ge2021Ideal_program_at_fortyone_peels_refuses
#print axioms topCost_at_the_point
#print axioms ge2021Ideal_R_count_parsed_holds
#print axioms ge2021Ideal_column_is_satisfiable
#print axioms ge2021Ideal_refutes_a_single_coset_prep_cost
#print axioms ge2021Ideal_sees_the_table

end FormalRV.Audit.GidneyEkera2021.ResourceProof
