/-
  FormalRV.Audit.GidneyEkera2021.Semantic.SegCohShared — GE2021 and the Lookup corpus declare the
  SAME `unaryQROMSegCoh`, and this file is where that is turned from an observation into a fact.

  ★★ WHY THIS FILE EXISTS.  `60_GE2021.prog`'s `unaryQROMSegCoh` now carries the full coherent-read
  `ensures` (the position register goes `|y⟩ → |xorLow(W, y, u·T[tOff + base + k])⟩`, coherently
  over the address superposition).  `40_Lookup.prog` carries the SAME claim about the SAME circuit
  and `Corpus/Lookup/Rows.lean:unaryQROMSegCoh_correct` PROVES it at arbitrary `d`, `W`, arbitrary
  context and all four band bases free.  So GE2021's row should not be a second proof — it should
  be a transport.

  ⚠ THE TWO BODIES ARE NOT SYNTACTICALLY EQUAL.  Lookup writes `addrBase+(d-1)`; GE2021 writes
  `addrBase + d - 1`, which parses as `(addrBase + d) - 1`.  Different `GExpr` ASTs, equal `Nat`
  for `d ≥ 1` — and the `d = 0` branch never reads them.  `elabAt` LITERALISES call arguments, so
  the two agree once the arguments are concrete, which is what §1 pins.

  ✅ THE TWO CONGRUENCES THIS ROW NEEDED NOW EXIST, AND BOTH REACH `specTriple` ITSELF.
    * `QParamSpec/DefEnvCongr.lean:specTriple_defEnv_congr` — the two rows quote different
      `DefEnv`s, and this says a block cannot see a table beyond the `define` names it can REACH.
      Here that set is `{xorLow, bit}` and the two tables agree on both.
    * `QParamSpec/RenameCongr.lean:specTriple_rename` — the two blocks' writers differ in ONE
      variable, Lookup's `ctlW` against GE2021's `ctrl`.  The gadget parameter cannot simply be
      renamed in the artifact: `Resource/Loops.lean:unaryQROMSegCoh_defines` pins `params` and
      `body` verbatim, so the rename happens in the PROOF.
  ★ Neither is specific to this pair — they are what "two papers share a gadget" needs in general,
  and together with `QParamCtxCongr`'s CONTEXT half (`specTriple_congr`) they are the three ways two
  artifacts can state the same obligation.

  ⚠ WHAT IS STILL OWED, NAMED.  The congruences are the machinery, not the row.  What remains is
  the INSTANTIATION: exhibiting the `Renamed`/`DefAgreeOn` witnesses for these two specific
  artifacts, and matching GE2021's elaborated circuit to the one `Corpus/Lookup/Rows.lean`'s row is
  about.  §1 below pins that circuit equality at concrete arguments only — a generic `d` needs the
  induction §1's own note calls for.

  ★ THE DEEP WORK IS ALREADY DEFENV-FREE: `Corpus/Lookup/SegCohNonConst.segChan_run_gen` is about
  the CHANNEL and a data map, mentioning no `SpecBlock` and no `DefEnv`.  The transport should go
  through it, not through `lkSegReq`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.Proof
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §1 THE TWO FILES EMIT THE SAME CIRCUIT

⚠ Pinned at CONCRETE arguments, and that is the honest scope: `elabAt` literalises a call's
arguments, so the two spellings `addrBase+(d-1)` and `addrBase + d - 1` collapse to the same `Nat`
only once the arguments are concrete.  A generic statement needs an induction on `d` that compares
the two evaluations — worth doing, and NOT done here.

★ The table is NON-CONSTANT on purpose: a constant table would make the two leaf loops emit the
same `CX` set for every address and the pin would not distinguish the read from a no-op. -/

/-- a table that differs between the two `d = 1` sub-reads. -/
def shTbl : List (String × (Nat → Nat)) :=
  [("T", fun k => if k = 5 then 3 else if k = 6 then 5 else 1)]

/-- ★★★★★★ **BYTE FOR BYTE, AT `d = 1`.** -/
theorem segCoh_elab_agrees_at_d1 :
    elabAt FormalRV.QParamSpec.CorpusLookup.lkGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 1, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i")))
      = elabAt geGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 1, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i"))) := rfl

/-- ★★★★★★ **AND AT `d = 2`**, where the recursion really branches — two sub-reads at bases
`base + 2^(d-1)` and `base`, a measurement, and a `when`. -/
theorem segCoh_elab_agrees_at_d2 :
    elabAt FormalRV.QParamSpec.CorpusLookup.lkGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 2, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i")))
      = elabAt geGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 2, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i"))) := rfl

/-- ⚠⚠ ANTI-VACUITY: the pinned circuit is NOT `Circ.skip`, so §1 compares something. -/
theorem segCoh_elab_is_not_trivial :
    elabAt geGadgets shTbl 40 []
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit 1, GExpr.lit 3, GExpr.lit 0, GExpr.lit 4, GExpr.lit 20, GExpr.lit 1,
           GExpr.lit 2, GExpr.lit 3, GExpr.lit 30, GExpr.lit 5, GExpr.lit 0, GExpr.lit 40]
          (MapExpr.gen (GExpr.var "#i")))
      ≠ Circ.skip := by
  intro h
  exact Circ.noConfusion h

end FormalRV.Audit.GidneyEkera2021.SemanticProof
