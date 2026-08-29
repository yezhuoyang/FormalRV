/-
  FormalRV.Audit.GidneyEkera2021.Semantic.SegCohTransport — **THE SPEC-SIDE HALF OF THE
  `unaryQROMSegCoh` TRANSPORT, DISCHARGED.**

  ## WHAT `SegCohShared.lean` SAID WAS OWED, AND WHAT THIS FILE PAYS

  `SegCohShared.lean`'s header names the remaining work as *"the INSTANTIATION: exhibiting the
  `Renamed`/`DefAgreeOn` witnesses for these two specific artifacts, and matching GE2021's
  elaborated circuit to the one `Corpus/Lookup/Rows.lean`'s row is about."*

  Those are TWO INDEPENDENT halves, and this file closes the first outright:

  ★★★ **BOTH ARE NOW CLOSED, AND `geSeg_correct` (§6) IS THE ROW.**

  * **SPEC SIDE (§3).**  `geSeg_row_of_lkSeg_row` is unconditional — it takes `40_Lookup.prog`'s
    proved row on ANY circuit `C` and returns `60_GE2021.prog`'s row on the SAME `C`.  No circuit
    hypothesis appears in it at all.
  * **CIRCUIT SIDE (§4–§5).**
    `SegCohShared` §1 pins the two elaborations at `d = 1` and `d = 2` only, because `elabAt`
    literalises call arguments and the spellings `addrBase+(d-1)` (Lookup) and `addrBase + d - 1`
    (GE2021) are different `GExpr` ASTs.  §4 settles the generic case: at the depth the elaborator
    actually meets, `addrB + (d + 1) - 1` REDUCES to `addrB + d`, so GE2021's body unfolds to
    `40_Lookup.prog`'s OWN `segElabStep` and its leaf to `40_Lookup.prog`'s OWN `segLeaf` — both by
    `rfl`, at a SYMBOLIC `d`.  §5 then runs the depth induction on those two facts, so GE2021's
    artifact and `40_Lookup.prog`'s elaborate to the SAME `Circ` at every depth.

  ## ⚠⚠ THE THREE CONGRUENCES WERE NOT ENOUGH — A FOURTH WAS NEEDED, AND HERE IS WHY

  `specTriple_congr` (context), `specTriple_defEnv_congr` (`DefEnv`) and `specTriple_rename`
  (parameter name) each transport a **whole `SpecBlock`**.  But these two blocks are NOT equal even
  after the rename: GE2021's `requires` lists fifteen separation conjuncts and names `posWire`,
  Lookup's names `posSeg`/`posAt`, and their `resource` lines differ.  Measured — the three fields
  `specTriple` actually reads are byte-identical modulo `ctlW ↦ ctrl` (§0), and everything that
  differs sits in columns it never looks at.

  ⇒ `QParamSpec/BlockFieldCongr.lean:specTriple_of_fields` is the missing step, and it is general:
  "two blocks agreeing on `binders`/`assumes`/`ensures` impose the same STATE obligation".

  ⚠ **WHAT THIS DOES NOT TRANSPORT.**  The `requires` columns genuinely differ, so `SpecBlock.pre`
  does NOT come across, and neither does `SpecCost` — GE2021's resource column is its own
  obligation and is proved separately in `Resource/`.  This file discharges the `S` column ONLY.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.SegCohShared
import FormalRV.Audit.GidneyEkera2021.Resource.Bindings
import FormalRV.QParamSpec.RenameCongr
import FormalRV.QParamSpec.DefEnvCongr
import FormalRV.QParamSpec.BlockFieldCongr
import FormalRV.QParamSpec.Corpus.Lookup.SegCohLowering
import FormalRV.QParamSpec.Corpus.Lookup.SegCohAssemble
import FormalRV.QParamSpec.Corpus.Lookup.Rows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.QParamSpec.RenameCongr
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt isGround elab_ge_of_ground)
open FormalRV.QParamSpec.CorpusLookup (lkGadgets lkSegBody)
open FormalRV.QParamSpec.CorpusLookup (lkSegReq lkDefs)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geQROMReq)

/-! ## §0a THE LEDGER BINDING

⚠⚠ `scripts/survey_basis_rows.py` scans only Lean files that THEMSELVES bind a corpus `.prog`
(`CORPUS_LEAN` is the `qparmspec_def` sites unioned with one directory).  Without the line below
this file's row would be **PROVED AND UNCOUNTED** — the exact failure `Corpus/Lookup/Rows.lean` §0
records for `shor_correct`.  The `rfl` pin is the point: it proves the constant bound here IS the
one `Resource/Bindings.lean` binds, so the row cannot drift onto a second reading of the block. -/

qparmspec_def geSegReqRow from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "unaryQROMSegCoh"

theorem geSegReqRow_is_the_bound_req : geSegReqRow = geQROMReq := rfl

/-! ## §0 ★★★★★★ THE TWO BLOCKS AGREE ON EXACTLY WHAT `specTriple` READS

⚠ These are the load-bearing pins of the whole file, and each is a claim about the PARSE of two
`.prog` files — not about a Lean restatement of either.  If a future edit to `60_GE2021.prog`'s
`assumes`/`ensures` diverges from `40_Lookup.prog`'s, one of these three FAILS and the transport
stops compiling, which is exactly the behaviour wanted. -/

set_option maxHeartbeats 1000000 in
theorem geSeg_binders_eq :
    geQROMReq.binders = (SpecBlock.rename "ctlW" "ctrl" lkSegReq).binders := by
  simp [SpecBlock.rename, bindersRename, SExpr.rename, lkSegReq, geQROMReq]

set_option maxHeartbeats 1000000 in
/-- ★★★★★ the `assumes` columns are the SAME assertion once `ctlW` is spelled `ctrl`. -/
theorem geSeg_assumes_eq :
    geQROMReq.assumes = (SpecBlock.rename "ctlW" "ctrl" lkSegReq).assumes := by
  simp [SpecBlock.rename, Assertion.rename, Ket.rename, Writer.rename, Band.rename,
        SExpr.rename, lkSegReq, geQROMReq]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ …and so are the `ensures` columns — the COHERENT READ, `|y⟩ → |xorLow(W, y, u·T[…])⟩`
    over the address superposition.  This is the pin that makes the transport worth having: before
    `60_GE2021.prog`'s strengthening, no `ensures` in that file named the table `T` at all. -/
theorem geSeg_ensures_eq :
    geQROMReq.ensures = (SpecBlock.rename "ctlW" "ctrl" lkSegReq).ensures := by
  simp [SpecBlock.rename, Assertion.rename, Ket.rename, Writer.rename, Band.rename,
        SExpr.rename, lkSegReq, geQROMReq]

/-! ## §1 THE SIDE CONDITIONS OF THE TWO CONGRUENCES, AT THESE TWO ARTIFACTS -/

set_option maxHeartbeats 1000000 in
/-- `40_Lookup.prog`'s `define` table mentions neither name, so renaming cannot capture inside it. -/
theorem lkDefs_fresh : DefEnvFresh lkDefs ["ctlW", "ctrl"] := by
  simp [DefEnvFresh, FreshOff, SExpr.varsOf, lkDefs]

set_option maxHeartbeats 1000000 in
/-- ⚠ the freshness the rename congruence needs: the TARGET name must not already occur in the
    source block, or the rename would merge two distinct variables. -/
theorem lkSeg_ctrl_fresh : "ctrl" ∉ SpecBlock.varsOf lkSegReq := by
  simp [SpecBlock.varsOf, bindersVarsOf, Assertion.varsOf, Ket.varsOf, Writer.varsOf,
        Band.varsOf, SExpr.varsOf, lkSegReq]

/-- ★ the reachable `define` set of this block: its `ensures` calls `xorLow`, which calls `bit`. -/
def segS : List String := ["xorLow", "bit"]

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE TWO TABLES AGREE WHERE THIS BLOCK CAN LOOK.**  `40_Lookup.prog:9,16-17` and
    `60_GE2021.prog:21,47-48` declare `bit` and `xorLow` with byte-identical bodies. -/
theorem segDefs_agree : DefAgreeOn lkDefs geDefs segS := by
  simp [DefAgreeOn, segS, lkDefs, geDefs]

set_option maxHeartbeats 1000000 in
/-- …and the set is CLOSED: nothing reachable from `xorLow` or `bit` calls outside the two. -/
theorem segDefs_closed : DefClosedOn lkDefs segS := by
  simp [DefClosedOn, segS, SExpr.appsOf, lkDefs]

set_option maxHeartbeats 1000000 in
/-- ★ and the GE2021 block calls only inside it. -/
theorem geSeg_apps : ∀ x ∈ SpecBlock.appsOf geQROMReq, x ∈ segS := by
  simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf, Writer.appsOf,
        Band.appsOf, SExpr.appsOf, segS, geQROMReq]

/-! ## §2 THE CONTEXT WITNESS — `Renamed` is CONSTRUCTIBLE, not an extra assumption

⚠ Without this the transport would be vacuously usable: a lane could never produce the `Renamed`
hypothesis and the theorem would sit green and dead.  `Renamed "ctlW" "ctrl" c1 c2` asks that `c2`
read under `ctlW` what `c1` reads under `ctrl`, and that nothing else move — which is exactly what
adding one binding does. -/

/-- the Lookup-side context built from a GE2021-side one. -/
noncomputable def lkCtxOf (c1 : Ctx) : Ctx := c1.withVar "ctlW" (c1.lookupVar "ctrl")

/-- ★★★★★ **EVERY GE2021 CONTEXT HAS ITS LOOKUP TWIN.** -/
theorem renamed_lkCtxOf (c1 : Ctx) : Renamed "ctlW" "ctrl" c1 (lkCtxOf c1) where
  hit := by simp [lkCtxOf, lookupVar_withVar]
  off :=
    { vars := by
        intro s hs
        have hne : "ctlW" ≠ s := by
          intro he; exact hs (by simp [← he])
        simp [lkCtxOf, lookupVar_withVar, hne]
      arrs := rfl, amps := rfl, regs := rfl, rbase := rfl }

/-! ## §3 ★★★★★★★ THE TRANSPORT -/

/-- ★★★★★★★ **`60_GE2021.prog`'s `unaryQROMSegCoh` STATE COLUMN FOLLOWS FROM `40_Lookup.prog`'s,
    ON THE SAME CIRCUIT.**

Three congruences, composed left to right:
  1. `specTriple_rename` — `ctlW` ↦ `ctrl`, moving the context by `Renamed`;
  2. `specTriple_of_fields` (`BlockFieldCongr`) — the two blocks differ only in columns
     `specTriple` does not read;
  3. `specTriple_defEnv_congr` — `lkDefs` ↦ `geDefs`, on the reachable set `{xorLow, bit}`.

⚠ `C` IS UNIVERSALLY QUANTIFIED AND UNCONSTRAINED.  That is the point: this half of the transport
owes nothing about circuits, so it cannot be weakened by whatever the circuit half turns out to
need.  It also means the theorem is NOT a row — see §V. -/
theorem geSeg_row_of_lkSeg_row (c1 : Ctx) (dim : Nat) (C : BaseCom dim)
    (hlk : specTriple lkSegReq lkDefs 64 (lkCtxOf c1) dim C) :
    specTriple geQROMReq geDefs 64 c1 dim C := by
  have h1 : specTriple (SpecBlock.rename "ctlW" "ctrl" lkSegReq) lkDefs 64 c1 dim C :=
    (specTriple_rename lkDefs "ctlW" "ctrl" lkDefs_fresh 64 lkSegReq lkSeg_ctrl_fresh dim C
      c1 (lkCtxOf c1) (renamed_lkCtxOf c1)).mpr hlk
  have h2 : specTriple geQROMReq lkDefs 64 c1 dim C :=
    specTriple_of_fields _ _ lkDefs 64 c1 dim C
      geSeg_binders_eq.symm geSeg_assumes_eq.symm geSeg_ensures_eq.symm h1
  exact (specTriple_defEnv_congr lkDefs geDefs segS segDefs_agree segDefs_closed 64
    geQROMReq geSeg_apps dim C c1).mp h2

/-! ## §4 ★★★★★★★ THE CIRCUIT SIDE — THE TWO RECURSIONS COINCIDE AT **SYMBOLIC** DEPTH

⚠⚠ **THIS IS THE FACT `SegCohShared` §1 COULD ONLY ASSERT AT `d = 1` AND `d = 2`.**  Its header
says a generic `d` "needs the induction §1's own note calls for", because `elabAt` literalises call
arguments and the two spellings differ:

    `40_Lookup.prog:98`   CCX(ctlW, addrBase+(d-1), ancBase+(d-1))
    `60_GE2021.prog:622`  CCX(ctrl, addrBase + d - 1, ancBase + d - 1)

which parse as `addrBase + (d - 1)` and `(addrBase + d) - 1` — **different `GExpr` ASTs**, equal as
`Nat`s only for `d ≥ 1`.

★ THE MEASURED ANSWER: at the depth the elaborator actually meets them, `d` is `d + 1`, and
`addrB + (d + 1) - 1` REDUCES to `addrB + d` — `Nat.sub (Nat.succ x) 1` is `x` definitionally.  The
enclosing `if d ≠ 0` is what makes that the only depth reachable.  So the two artifacts unfold to
the **same** `segElabStep` term, and both pins below are `rfl`.

⇒ The circuit half is no longer an open question about two mismatched ASTs.  It is the SAME
induction `Corpus/Lookup/SegCohAssemble.lean:segB_lowering_gen` already runs, with `lkGadgets`
replaced by `geGadgets` — see §V for exactly what is left. -/

/-- GE2021's `unaryQROMSegCoh` body, READ OFF ITS PARSE.  ⚠ Not a Lean restatement of the gadget:
    the only thing named here is `geGadgets`, which is `prog_env`'s reading of the `.prog` file. -/
def geSegBody : Circ :=
  ((geGadgets.find? (fun g => g.name == "unaryQROMSegCoh")).map (·.body)).getD Circ.skip

/-- the twelve-parameter substitution `elab_call_idM` builds at a call — GE2021's parameter list,
    which differs from `40_Lookup.prog`'s in the ninth name ONLY (`ctrl` for `ctlW`). -/
def geSigma (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : List (String × GExpr) :=
  [("d", .lit d), ("W", .lit W), ("addrBase", .lit addrB), ("ancBase", .lit ancB),
   ("posBase", .lit posB), ("posStride", .lit posS), ("segLen", .lit segL),
   ("segStride", .lit segS), ("ctrl", .lit ctl), ("base", .lit base), ("tOff", .lit tOff),
   ("cb", .lit cb)]

/-- **THE TERM GE2021's ELABORATOR RECURSES ON** — its body with every parameter a literal. -/
def geSegB (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : Circ :=
  geSegBody.substE (geSigma d W addrB ancB posB posS segL segS ctl base tOff cb)

/-- ★ `geSegB` IS what a call elaborates to — the pin that stops it being a lookalike. -/
theorem geSegB_is_the_call_body (f : Nat)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 1) env
        (Circ.call "unaryQROMSegCoh"
          [.lit d, .lit W, .lit addrB, .lit ancB, .lit posB, .lit posS, .lit segL, .lit segS,
           .lit ctl, .lit base, .lit tOff, .lit cb] MapExpr.idM)
      = elabAt geGadgets aenv f env
          (geSegB d W addrB ancB posB posS segL segS ctl base tOff cb) := rfl

/-- ★★★★★★★ **ONE LEVEL OF GE2021's RECURSION IS `40_Lookup.prog`'s `segElabStep`, VERBATIM.**

Same shape, same wires, same record slots, same two sub-calls at the same two fuels — and the
`segElabStep` cited is `Corpus/Lookup/SegCohLowering`'s own, not a copy.  At a SYMBOLIC `d`. -/
theorem geSegB_succ_elab (f : Nat)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 13) env
        (geSegB (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
      = FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segElabStep d addrB ancB ctl cb
          (elabAt geGadgets aenv (f + 9) env
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt geGadgets aenv (f + 7) env
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
              (cb + 2 ^ d - 1))) := rfl

/-- ★★★★★★★ **AND GE2021's `d = 0` BRANCH IS `40_Lookup.prog`'s OWN `segLeaf`.**  The table read,
    the segment arithmetic and the control wire all coincide once the parameters are literals. -/
theorem geSegB_zero_elab (f : Nat)
    (W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 4) env
        (geSegB 0 W addrB ancB posB posS segL segS ctl base tOff cb)
      = elabAt geGadgets aenv (f + 3) env
          (FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segLeaf W posB posS segL segS ctl base tOff) := rfl

/-- ⚠⚠⚠ **AND THE TWO PINS ARE NOT COMPARING IDENTICAL TERMS.**  The SUBSTITUTED bodies really do
    differ — this is `d = 2` at the same twelve arguments `SegCohShared` §1 uses — so the `rfl`s
    above are the elaborator collapsing two distinct ASTs, not two copies of one.

    ★ Without this control the whole section could be a tautology about one term written twice,
    which is exactly the `a-tally-is-not-a-text-and-a-selftest-can-test-a-fiction` failure. -/
theorem geSegB_ne_lkSegB :
    geSegB 2 3 0 4 20 1 2 3 30 5 0 40
      ≠ FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segB 2 3 0 4 20 1 2 3 30 5 0 40 := by decide


/-! ## §5 ★★★★★★★ THE DEPTH INDUCTION — GE2021's ELABORATION **IS** `40_Lookup.prog`'s

§4 gives the two facts a depth induction needs (the step and the leaf).  This runs it.

⚠ **THE TWO ENVIRONMENTS ARE INDEPENDENT, AND THEY HAVE TO BE.**  `geSegBody` reads its parameters
from a `VarEnv` binding `ctrl`; `lkSegBody` reads them from one binding `ctlW`.  Those two `VarEnv`s
are not equal and cannot be made equal, so the induction below quantifies them SEPARATELY.  It costs
nothing — after substitution the only free name left is the leaf's loop variable, which the
`forRange` binds itself — and it is exactly what the composition needs. -/

/-- GE2021's twelve parameters as a `VarEnv`.  ⚠ Ninth entry `ctrl`, against `segEnv`'s `ctlW`. -/
def geSegEnv (extra : VarEnv) (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) :
    VarEnv :=
  ("d", d) :: ("W", W) :: ("addrBase", addrB) :: ("ancBase", ancB) :: ("posBase", posB) ::
  ("posStride", posS) :: ("segLen", segL) :: ("segStride", segS) :: ("ctrl", ctl) ::
  ("base", base) :: ("tOff", tOff) :: ("cb", cb) :: extra

/-- one level of the elaborator on the UN-substituted body, under that `VarEnv`. -/
theorem geSegBody_succ_elab (f : Nat) (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 13)
        (geSegEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segElabStep d addrB ancB ctl cb
          (elabAt geGadgets aenv (f + 9)
            (geSegEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt geGadgets aenv (f + 7)
            (geSegEnv extra (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
              (cb + 2 ^ d - 1))) := rfl

theorem geSegBody_zero_elab (f : Nat) (extra : VarEnv)
    (W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 4)
        (geSegEnv extra 0 W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = elabAt geGadgets aenv (f + 3)
          (geSegEnv extra 0 W addrB ancB posB posS segL segS ctl base tOff cb)
          (FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segLeaf W posB posS segL segS ctl base
            tOff) := rfl

/-- ★ the residual: the body and the SUBSTITUTED body elaborate alike at the working fuel. -/
theorem geSegBody_elab_eq_geSegB (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (6 * d + 7)
        (geSegEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = elabAt geGadgets aenv (6 * d + 7)
          (geSegEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb)
          (geSegB d W addrB ancB posB posS segL segS ctl base tOff cb) := by
  cases d with
  | zero =>
      exact (geSegBody_zero_elab 3 extra W addrB ancB posB posS segL segS ctl base tOff cb
          aenv).trans
        (geSegB_zero_elab 3 W addrB ancB posB posS segL segS ctl base tOff cb _ aenv).symm
  | succ d =>
      exact (geSegBody_succ_elab (6 * d) extra d W addrB ancB posB posS segL segS ctl base tOff cb
          aenv).trans
        (geSegB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ctl base tOff cb _ aenv).symm

open FormalRV.QParamSpec.CorpusLookup.SegCohLowering (segB segB_zero_elab segB_succ_elab)
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble (segLeaf_elab_gen segB_lowering_gen)

/-- ★★★★★★★ **AT EVERY DEPTH, GE2021's SUBSTITUTED BODY ELABORATES TO `40_Lookup.prog`'s.**

The induction §4 made available.  The step is `geSegB_succ_elab` against `segB_succ_elab` — the
SAME `segElabStep` on both sides, so the two recursions differ in nothing but their sub-terms, which
the induction hypothesis identifies.  The leaf is `segLeaf_elab_gen`, now generic in the gadget
environment, whose right-hand side mentions no environment at all.

⚠ The `6*d+9` fuel on the first sub-call is raised to `6*d+7` on BOTH sides by `elab_ge_of_ground`;
GE2021's groundness is not proved separately but READ OFF the induction hypothesis, which is the
only reason this does not need a second `segB_lowering_gen`. -/
theorem geSegB_elab_eq (d : Nat) :
    ∀ (W addrB ancB posB posS segL segS ct base tOff cb : Nat) (envG envL : VarEnv)
      (aenv : ArrEnv),
      elabAt geGadgets aenv (6 * d + 7) envG
          (geSegB d W addrB ancB posB posS segL segS ct base tOff cb)
        = elabAt lkGadgets aenv (6 * d + 7) envL
            (segB d W addrB ancB posB posS segL segS ct base tOff cb) := by
  induction d with
  | zero =>
      intro W addrB ancB posB posS segL segS ct base tOff cb envG envL aenv
      rw [geSegB_zero_elab 3 W addrB ancB posB posS segL segS ct base tOff cb envG aenv,
          segB_zero_elab 3 W addrB ancB posB posS segL segS ct base tOff cb envL aenv,
          segLeaf_elab_gen geGadgets W posB posS segL segS ct base tOff envG aenv 3,
          segLeaf_elab_gen lkGadgets W posB posS segL segS ct base tOff envL aenv 3]
  | succ d ih =>
      intro W addrB ancB posB posS segL segS ct base tOff cb envG envL aenv
      have hgL : isGround (elabAt lkGadgets aenv (6 * d + 7) envL
          (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb)) = true :=
        (segB_lowering_gen d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb
          0 envL aenv).1
      have hgG : isGround (elabAt geGadgets aenv (6 * d + 7) envG
          (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          = true := by
        rw [ih W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb envG envL aenv]
        exact hgL
      -- ⚠ the two `key`s are ASCRIBED at `6*(d+1)+7`; `*_succ_elab` proves them at the DEFEQ
      --   spelling `6*d+13`, and `rw` matches syntactically, so the ascription is load-bearing.
      have keyG : elabAt geGadgets aenv (6 * (d + 1) + 7) envG
            (geSegB (d + 1) W addrB ancB posB posS segL segS ct base tOff cb)
          = FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segElabStep d addrB ancB ct cb
              (elabAt geGadgets aenv (6 * d + 9) envG
                (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
              (elabAt geGadgets aenv (6 * d + 7) envG
                (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
                  (cb + 2 ^ d - 1))) :=
        geSegB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ct base tOff cb envG aenv
      have keyL : elabAt lkGadgets aenv (6 * (d + 1) + 7) envL
            (segB (d + 1) W addrB ancB posB posS segL segS ct base tOff cb)
          = FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segElabStep d addrB ancB ct cb
              (elabAt lkGadgets aenv (6 * d + 9) envL
                (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
              (elabAt lkGadgets aenv (6 * d + 7) envL
                (segB d W addrB ancB posB posS segL segS (ancB + d) base tOff
                  (cb + 2 ^ d - 1))) :=
        segB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ct base tOff cb envL aenv
      rw [keyG, keyL,
          elab_ge_of_ground geGadgets aenv (6 * d + 7) _ envG hgG (6 * d + 9) (by omega),
          elab_ge_of_ground lkGadgets aenv (6 * d + 7) _ envL hgL (6 * d + 9) (by omega),
          ih W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb envG envL aenv,
          ih W addrB ancB posB posS segL segS (ancB + d) base tOff (cb + 2 ^ d - 1)
            envG envL aenv]

/-- ★★★★★★★ **THE CIRCUIT HALF, CLOSED.**  GE2021's gadget body and `40_Lookup.prog`'s elaborate to
    the SAME `Circ`, at a symbolic depth, each under its own artifact's `VarEnv`. -/
theorem geSegBody_elab_eq_lkSegBody (extra extraL : VarEnv)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) (aenv : ArrEnv) :
    elabAt geGadgets aenv (6 * d + 7)
        (geSegEnv extra d W addrB ancB posB posS segL segS ctl base tOff cb) geSegBody
      = elabAt lkGadgets aenv (6 * d + 7)
          (FormalRV.QParamSpec.CorpusLookup.SegCohLowering.segEnv extraL d W addrB ancB posB posS
            segL segS ctl base tOff cb)
          FormalRV.QParamSpec.CorpusLookup.lkSegBody := by
  rw [geSegBody_elab_eq_geSegB extra d W addrB ancB posB posS segL segS ctl base tOff cb aenv,
      FormalRV.QParamSpec.CorpusLookup.SegCohLowering.lkSegBody_elab_eq_segB extraL d W addrB ancB
        posB posS segL segS ctl base tOff cb aenv]
  exact geSegB_elab_eq d W addrB ancB posB posS segL segS ctl base tOff cb _ _ aenv


/-! ## §6 ★★★★★★★ THE ROW — GE2021's `unaryQROMSegCoh`, PROVED

Both halves meet here.  §3 carried `40_Lookup.prog`'s block to `60_GE2021.prog`'s on an arbitrary
circuit; §5 showed the circuit GE2021's own artifact elaborates to IS `40_Lookup.prog`'s.  So the
row follows from `Corpus/Lookup/Rows.lean:unaryQROMSegCoh_correct` with no new semantics — which is
what "two papers ship the same gadget, so they share the proof" has to mean if it is to mean
anything.

⚠ **THE `Ctx` IS THE CALLER'S, AND THE LOOKUP-SIDE ONE IS BUILT FROM IT** (`lkCtxOf`, §2).  So a
consumer supplies GE2021's context and nothing else; the rename is invisible from outside.

⚠⚠ **ONE ASYMMETRY, NAMED.**  `hC` elaborates under GE2021's own `VarEnv` (`geSegEnv`, binding
`ctrl`) but lowers under `40_Lookup.prog`'s (`segEnv`, binding `ctlW`).  That is not a gap in the
result — the elaborated term is GROUND (`segB_lowering_gen`'s first conjunct), so every index in it
is a literal and `toBaseCom`'s environment cannot be read.  It is a gap in the LIBRARY: there is no
`toBaseCom` congruence over environments on ground circuits, so the two spellings cannot yet be
identified in the statement.  Adding that lemma would let `hC` be written entirely in GE2021's own
environment; it would not change what is proved. -/

open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble (aenvOf leafTgt)
open FormalRV.QParamSpec.CorpusLookup.SegCohLowering (segEnv)
open FormalRV.QParamSpec.CorpusLookup.ArbCtx (LkCtxAt)

/-- ★★★★★★★ **`60_GE2021.prog`'s `unaryQROMSegCoh` MEETS ITS SPEC.**  Arbitrary `Ctx`, arbitrary
    table, symbolic `d` and `W`, all four band bases free — the same generality
    `Corpus/Lookup/Rows.lean` proves the Lookup row at, because it IS that row transported. -/
theorem geSeg_correct
    (c1 : Ctx) (extra extraL : VarEnv)
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (hc : LkCtxAt (lkCtxOf c1) d W addrB ancB posB posS ct base tOff tf)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets (aenvOf tv) (6 * d + 7)
        (geSegEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) geSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extraL d W addrB ancB posB posS sl ss ct base tOff cb) 0
      = some C) :
    specTriple geQROMReq geDefs 64 c1 dim C := by
  refine geSeg_row_of_lkSeg_row c1 dim C ?_
  refine FormalRV.QParamSpec.CorpusLookup.Rows.unaryQROMSegCoh_correct (lkCtxOf c1) extraL
    d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf hc htf hWf hps haa hap hpc hcc hcd
    htgt C ?_
  rw [← geSegBody_elab_eq_lkSegBody extra extraL d W addrB ancB posB posS sl ss ct base tOff cb
    (aenvOf tv)]
  exact hC


/-! ## §V ANTI-VACUITY, AND THE HONEST SCOPE

★★★ **THE ROW IS CLOSED** (`geSeg_correct`, §6), and the ledger counts it: `47 → 48` proved,
`28 → 27` open.  What follows is what the row does and does not say.

⚠⚠ **IT IS THE `S` COLUMN ONLY.**  `specTriple` reads `binders`, `assumes`, `ensures`.  The two
artifacts' `requires` columns genuinely differ, so `SpecBlock.pre` does NOT transport and is a
separate obligation; the `resource` columns differ too, and GE2021's is proved on its own in
`Resource/`.  The block declares `outcomes none`, so there is no Born column to miss here — but
that is a fact about this block, not a general licence.

⚠ **ONE LIBRARY GAP REMAINS, AND IT IS COSMETIC.**  `geSeg_correct`'s `hC` elaborates under
GE2021's own `VarEnv` and lowers under `40_Lookup.prog`'s.  The elaborated term is GROUND, so every
index in it is a literal and `toBaseCom` cannot read its environment — but there is no `toBaseCom`
congruence over environments on ground circuits, so the two spellings cannot yet be identified in
the statement.  Adding that lemma would let `hC` be written entirely in GE2021's environment; it
would not change what is proved.

★ **AND ONE SHARED FILE MOVED.**  `Corpus/Lookup/SegCohAssemble.lean`'s `segLeafCell_elab_gen`,
`segLeaf_elab_gen` and `segLeaf_ground_gen` now take the gadget environment as a parameter.  Their
proofs never used `lkGadgets` — the leaf contains no `.call` — so this is a generalisation, not a
weakening, and every previous consumer passes `lkGadgets` explicitly. -/

set_option maxHeartbeats 1000000 in
/-- ⚠⚠ **THE BLOCK BEING TRANSPORTED ONTO IS NOT A TRIVIAL ONE — ITS `ensures` REALLY CALLS THE
    COHERENT-READ DEFINE.**  `appsOf` is `["xorLow"]`, so the postcondition names the table read;
    a block whose `ensures` mentioned no `define` would make the transport true and empty. -/
theorem geSeg_ensures_names_the_read : SpecBlock.appsOf geQROMReq = ["xorLow"] := by
  simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf, Writer.appsOf,
        Band.appsOf, SExpr.appsOf, geQROMReq]

set_option maxHeartbeats 1000000 in
/-- ⚠⚠ **AND IT LANDS IN `specTriple`'s STATE-EQUALITY ARM, NOT THE WRITER ARM.**  The `ensures` is
    a `Σ` over the address superposition, so `asWriter` is `none` and the obligation is the full
    `satisfiesKetStab` one — not the weaker band-stabilisation the writer arm would give.
    Mirrors `Corpus/Lookup/Proof.lean`'s pin for the same block. -/
theorem geSeg_ensures_is_not_a_bare_writer :
    (geQROMReq.ensures.bind Assertion.asWriter).isSome = false := by
  simp [geQROMReq, Assertion.asWriter]

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
