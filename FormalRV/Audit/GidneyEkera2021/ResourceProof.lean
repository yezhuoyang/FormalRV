/-
  FormalRV.Audit.GidneyEkera2021.ResourceProof — ★★★★★ **GE2021's `resource` COLUMN, GADGET BY
  GADGET, AND THE PAPER'S OWN ESTIMATOR AS THE OBLIGATION.**

  ⚠ REBUILD MARKER 2026-08-24/c: a `.prog` edit does NOT invalidate this olean (lake does not track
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

/-- ★ The shape of the file, pinned, so a drifting `.prog` moves this line rather than leaving the
constants above silently rebound. -/
theorem geGadgets_count : geGadgets.length = 33 := rfl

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
        (Circ.call "gExpAllMeasure" [.lit 3, .lit 0, .lit 50, .lit 4, .lit 0] MapExpr.idM))
      geExpMeasReq geDefs 64 (geCtx2 64 4 3) :=
  gExpAllMeasure_R_count_parsed_holds 64 4 3 [] 0 (.lit 3) (.lit 0) (.lit 50) (.lit 4) (.lit 0)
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

/-! ## §8 ⚠⚠⚠ **THE REFUTATION — `gRunwayAdd` DOES NOT COST WHAT `estimate_costs.py` SAYS**

★★ THIS SECTION IS THE RESULT OF THE PASS, NOT ITS RESIDUE.  `60_GE2021.prog` §R now carries the
PAPER'S OWN ESTIMATOR as the runway adder's `resource` line — `estimate_costs.py:291`'s
`adder_depth = piece_len*2 - 1`, used at `:301` as the per-piece Toffoli count — replacing the
`main.tex:593` PROSE value `2n` that the line used to encode.  The proof is then the discriminator,
and it discriminates.

## §8a THE MEASUREMENT, ON THE CIRCUIT RAIL

At `bits = 8, gSep = 4, pieceLen = 3, runBase = 0` (so `pieceCount = 2`):

    Circ.cost? [] [] (elabAt geGadgets [] 20 [] (call "gRunwayAdd" [8,4,3,0]))
      = some { t := 84, toff := 12, cliff := 24 }

`12 = pieceCount · 2 · pieceLen`.  The parsed line now reads
`toffRunwayAdd = pieceCount · (2·pieceLen − 1)` = `2 · 5` = **10**.  The two theorems below pin BOTH
halves by `rfl`, so the gap is a machine-checked fact and not a claim about a body.

## §8b THE ATTRIBUTION LADDER, RUNG BY RUNG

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
This one is flat: 12 vs 10 here, and `+2` out of 5333 (0.04 %) at the paper's RSA-2048 point.  The
lookup-addition COUNT gap recorded at `toffLaChain` in the `.prog` is the drifting one (1.0181 at
`pieceCount = 2`, 1.0540 at `pieceCount = 4`) and has a completely different cause.  A single
percentage at a single width would have merged them. -/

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
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 0]
          MapExpr.idM))
      geReadoutReq geDefs 64 (geCtxR 200 11 4 3) :=
  readout_R_count_parsed_holds 200 11 4 3 (by omega) [] 0 (.lit 11) (.lit 4) (.lit 3) (.lit 0)
    (.lit 40) (.lit 2) (.lit 0) MapExpr.idM rfl rfl rfl rfl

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

/-! ## §10 ⚠⚠ WHAT IS **NOT** DONE, SAID PLAINLY

1. **FIVE COLUMNS ARE WELDED; THIRTEEN OF THE EIGHTEEN `resource` BLOCKS ARE NOT.**  The five are
   `hadamards`, `holdCtrl`, `copyWindowTo`, `gExpAllMeasure`, `readout`.
2. **THE DIVISION RAIL HOLE IS CLOSED, AND IT WAS THE ONE NAMED.**  The previous pass recorded
   `readout` as blocked because its `meas` entry unfolds through `pieceCount` to `ceilDiv`, i.e. to
   `//` inside `SExpr.evalF`, with no ℂ→ℕ bridge for integer division.  `QParamEval.lean` §5 now
   ships `evalF_fdiv_nat` (plus `add`/`sub`/`mul`/`mod`), §9 above is the first column through it,
   and the same lemmas are what the composite columns (`gLaRunwayAt`, `gModExpIdealLoaded`,
   `ge2021Ideal`) will need.  ⚠ Those are still NOT proved — they are blocked on (3), a
   non-constant loop cell, which is a different and larger hole.
3. **`gRunwayAdd`, `unaryQROMSegCoh`, `ge2021Unlookup`, `powerProduct` need a NON-CONSTANT cell
   rule.**  `Grover.cost_unrollAsc_const` requires the loop body to price the same at every index;
   `powerProduct`'s inner bound is `2^i` and `unaryQROMSegCoh` is genuinely RECURSIVE (hence
   fuel-bounded — a `∀ d` claim about it would be false past the fuel).  No such rule exists in the
   tree.
4. **`depth` / `width` / `ops` / `qubits` ARE NOT PROVED BY ANY OF IT** — `specCostOK` reads them as
   `True`.
5. **THE IMPLEMENTATION DEFECTS FOUND ARE RECORDED, NOT FIXED.**  Three, all at the `.prog`: the
   `+1 per piece` adder Toffoli (§8), the `53×` coset-prep control loop (`toffMulAccConst`), and the
   drifting lookup-addition count (`toffLaChain`).  Each is a circuit change with a state-proof
   consequence, which is out of scope for a resource pass; none was absorbed by relaxing a line. -/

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

end FormalRV.Audit.GidneyEkera2021.ResourceProof
