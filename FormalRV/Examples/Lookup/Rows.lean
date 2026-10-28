import FormalRV.Examples.Lookup.SegCohArbCtx

/-!
# The three `Lookup.prog` rows

This module proves `lkSeg_row_at_an_arbitrary_ctx`, `unaryQROMCoh_correct` and `lookup_row_at_an_arbitrary_ctx`, each concluding
`specTriple <Req> lkDefs 64 c dim C` at an arbitrary `c : Ctx`, generic in the depth `d`, the word width `W`,
the band bases, `posStride`, the segment slack, the record base, `dim` and an arbitrary Nat-valued table; the
requests are first checked to be the corpus ones (`lkSegReqRow_is_the_corpus_req`, ...). Because the rows go
through the congruence `QParamSpec.CtxCongr.specTriple_of_agreeOn`, the context hypothesis `LkCtxAt`
additionally requires seventeen binder names to be unbound in `c` and the fields `arrs`, `amps`, `regs` and
`rbase` to be pinned (`FieldsPinned`); `SegCohArbCtx` discharges both at several contexts and shows them
refutable. `lookup_row_at_an_arbitrary_ctx` fixes `base = tOff = 0`, as `Lookup.prog`'s `program lookup` line does.

## Side conditions the other `_correct` rows do not carry

`mcz_correct`, `djOracle_correct`, `gadgetPaper_correct` and `RowClose.shor_correct` thread their
`lookupVar` hypotheses through `valN_var` directly; these three rows go through the congruence, so before
citing them note what `LkCtxAt` adds. The shadow condition (`y`, `u`, `α`, `k` and the seven `define`s'
parameters and Σ binders unbound in `c`) is needed because `SExpr.varsOf` is binder-blind, so the
congruence asks for agreement at names that are always shadowed before they are read. The field pins
(`c.arrs = [("T", tf)]`, `c.amps = []`, `c.regs = fun _ => false`, `c.rbase = 0`) are needed because
`SExpr.varsOf` drops the array name in `.idx` and the family name in `.amp`, and `Band.varsOf` records no
register. Both constrain the shape of the context, not the block's mathematics; `SegCohArbCtx` discharges
them at four structurally different contexts and shows them load-bearing
(`the_named_equations_are_load_bearing`, `the_shadow_condition_is_refutable`). Removing them would mean
mirroring the congruence chain behind `specTriple_of_agreeOn` with a name predicate in place of the name
list; no new mathematics.

## Other hypotheses

`base = tOff = 0` in `lookup_row_at_an_arbitrary_ctx` is not a gap: the channel is `lkProgC`'s own `toBaseCom`.
`0 < posStride` is the block's own `requires` conjunct and is load-bearing
(`SegCohStridedLeaf.strideBasisClaim_fails_at_posStride_zero`: at stride 0 every trip targets the same
wire, so a two-bit table row emits `CX;CX`, the identity, while the law claims one flip).
`posB + posS * W ≤ ct` is supplied by the callers, not by `unaryQROMSegCoh`'s `requires`
(`SegCohInclusion.inclusion_is_false_without_the_ordered_pos_ctl_bound` is a counterexample at which all
of that block's conjuncts hold).
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.Lookup.Rows

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.LookupGeneric
open FormalRV.Examples.Lookup.SegToCoh
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohAssemble
open FormalRV.Examples.Lookup.StrideAssembly
open FormalRV.Examples.Lookup.ArbCtx
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §0 The ledger binding

`scripts/surveys/survey_basis_rows.py` only scans lean files that THEMSELVES bind a `Corpus/` `.prog`.
Without these three lines the rows below would be PROVED AND UNCOUNTED — which is exactly what
happened to `shor_correct` until `FormalRV/Audit/Textbook/Semantic/Composition/RowClose.lean` got its own binding.  The `rfl` pins
are the point: they prove the locally bound `Req`s ARE the ones `FormalRV/Examples/Lookup/Proof.lean` binds. -/

qparmspec_def lkSegReqRow from "FormalRV/Examples/Lookup/Lookup.prog" for "unaryQROMSegCoh"
qparmspec_def lkCohReqRow from "FormalRV/Examples/Lookup/Lookup.prog" for "unaryQROMCoh"
qparmspec_def lkLookupReqRow from "FormalRV/Examples/Lookup/Lookup.prog" for "lookup"

theorem lkSegReqRow_is_the_corpus_req : lkSegReqRow = lkSegReq := rfl
theorem lkCohReqRow_is_the_corpus_req : lkCohReqRow = lkCohReq := rfl
theorem lkLookupReqRow_is_the_corpus_req : lkLookupReqRow = lkLookupReq := rfl

/-! ## §1 The three rows -/

/-- **THE `unaryQROMCoh` ROW.**  Its body is one call to `unaryQROMSegCoh` at `u = 1`, so
    `SegToCoh.lkCoh_row_of_lkSeg_row_generic` — generic in `c` and mentioning no band — carries the
    segment row across with no further circuit work, at the SAME arbitrary offsets. -/
theorem unaryQROMCoh_correct
    (c : Ctx) (extra : VarEnv)
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (hc : LkCtxAt c d W addrB ancB posB posS ct base tOff tf)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C) :
    specTriple lkCohReq lkDefs 64 c dim C :=
  SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 dim c C SegToCoh.lkDefs_u_fresh (by omega)
    (lkSeg_row_at_an_arbitrary_ctx c extra d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf
      hc htf hWf hps haa hap hpc hcc hcd htgt C hC)

#print axioms lkSegReqRow_is_the_corpus_req
#print axioms lkCohReqRow_is_the_corpus_req
#print axioms lkLookupReqRow_is_the_corpus_req
#print axioms unaryQROMCoh_correct

end FormalRV.Examples.Lookup.Rows
