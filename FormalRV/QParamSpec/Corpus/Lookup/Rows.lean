/-
  **THE THREE `40_Lookup.prog` ROWS.**

  `unaryQROMSegCoh_correct`, `unaryQROMCoh_correct` and `lookup_correct`, each concluding
  `specTriple <Req> lkDefs 64 c dim C` at an **arbitrary `c : Ctx`**, generic in the depth `d`,
  the word width `W`, all four band bases, `posStride`, both segment slack parameters, the record
  base, `dim`, and an **arbitrary Nat-valued table**.

  ## ⚠⚠ READ THIS BEFORE CITING THEM — TWO SIDE CONDITIONS THE OTHER `_correct` ROWS DO NOT CARRY

  `mcz_correct`, `djOracle_correct`, `gadgetPaper_correct` and `RowClose.shor_correct` thread their
  `lookupVar` hypotheses through `valN_var` natively.  These three go through a CONGRUENCE
  (`QParamSpec.CtxCongr.specTriple_of_agreeOn`), and so `LkCtxAt` additionally demands:

  1. `shadow` — seventeen names (`y`, `u`, `α`, `k`, and the seven `define`s' parameters and Σ
     binders) must be UNBOUND in `c`.  Forced because `SExpr.varsOf` is binder-blind, so the
     congruence asks for agreement at names that are always shadowed before they are read.
  2. `FieldsPinned` — `c.arrs = [("T", tf)]`, `c.amps = []`, `c.regs = fun _ => false`,
     `c.rbase = 0`, as FIELD equalities.  Forced because `SExpr.varsOf` drops the array name in
     `.idx` and the family name in `.amp`, and `Band.varsOf` records no register — the congruence
     has no name list to localise those three lookups against.

  ★ Both are conditions on the SHAPE of the context, not on the block's mathematics, and both are
  discharged UNCONDITIONALLY at four structurally different contexts in `SegCohArbCtx` §5–§7
  (including one with reversed bindings, one with junk shadowing `segLen`/`segStride`/`cb`/`dim`,
  and one carrying wrong duplicate bindings for all nine named parameters).  They are also
  REFUTABLE (`the_named_equations_are_load_bearing`, `the_shadow_condition_is_refutable`), so they
  are not vacuous.  Removing them is ~530 lines of mechanical mirroring of the
  `evalF_congr_step → … → specTriple_congr` chain with `S : List String` replaced by a predicate —
  no new mathematics.  Until then, this difference is stated wherever these rows are advertised.

  ⚠ `lookup_correct` pins `base = tOff = 0`.  That is CORRECT, not a gap: `40_Lookup.prog`'s
  `program lookup` line passes `0, 0`, and its channel is `lkProgC`'s own `toBaseCom`.
  ⚠ `0 < posStride` is the block's own `requires` conjunct 3 and is PROVED load-bearing
  (`SegCohStridedLeaf.strideBasisClaim_fails_at_posStride_zero`): at stride 0 every trip targets
  the same wire, so a two-bit table row emits `CX;CX` = identity while the law claims one flip.
  ⚠ `posB + posS * W ≤ ct` is supplied by the CALLERS, not by `unaryQROMSegCoh`'s own `requires` —
  see `SegCohInclusion.inclusion_is_false_without_the_ordered_pos_ctl_bound`, a compiled
  counterexample at which all thirteen of that block's conjuncts hold.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohArbCtx

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.QParamSpec.CorpusLookup.Rows

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.LookupGeneric
open FormalRV.QParamSpec.CorpusLookup.SegToCoh
open FormalRV.QParamSpec.CorpusLookup.SegCohLowering
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble
open FormalRV.QParamSpec.CorpusLookup.StrideAssembly
open FormalRV.QParamSpec.CorpusLookup.ArbCtx
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §0 THE LEDGER BINDING

⚠ `scripts/survey_basis_rows.py` only scans lean files that THEMSELVES bind a `Corpus/` `.prog`.
Without these three lines the rows below would be PROVED AND UNCOUNTED — which is exactly what
happened to `shor_correct` until `Corpus/Shor/RowClose.lean` got its own binding.  The `rfl` pins
are the point: they prove the locally bound `Req`s ARE the ones `Corpus/Lookup/Proof.lean` binds. -/

qparmspec_def lkSegReqRow from "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog" for "unaryQROMSegCoh"
qparmspec_def lkCohReqRow from "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog" for "unaryQROMCoh"
qparmspec_def lkLookupReqRow from "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog" for "lookup"

theorem lkSegReqRow_is_the_corpus_req : lkSegReqRow = lkSegReq := rfl
theorem lkCohReqRow_is_the_corpus_req : lkCohReqRow = lkCohReq := rfl
theorem lkLookupReqRow_is_the_corpus_req : lkLookupReqRow = lkLookupReq := rfl

/-! ## §1 THE THREE ROWS -/

/-- ★★★★★★★ **THE `unaryQROMSegCoh` ROW.**  Arbitrary `c : Ctx`, arbitrary table, arbitrary
    `base`/`tOff`, arbitrary `posStride > 0`, symbolic `d` and `W`, all four band bases free. -/
theorem unaryQROMSegCoh_correct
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
    specTriple lkSegReq lkDefs 64 c dim C :=
  ArbCtx.lkSeg_row_at_an_arbitrary_ctx c extra d W addrB ancB posB posS sl ss ct base tOff cb dim
    tv tf hc htf hWf hps haa hap hpc hcc hcd htgt C hC

/-- ★★★★★★★ **THE `unaryQROMCoh` ROW.**  Its body is one call to `unaryQROMSegCoh` at `u = 1`, so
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
    (unaryQROMSegCoh_correct c extra d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf
      hc htf hWf hps haa hap hpc hcc hcd htgt C hC)

/-- ★★★★★★★ **THE `lookup` ROW**, against `lkProgC`'s OWN `toBaseCom` — not an assembled channel.
    ⚠ `base = tOff = 0` here is FORCED BY THE PROGRAM, not a residual pin: `40_Lookup.prog`'s
    `program lookup` line passes `0, 0`. -/
theorem lookup_correct
    (c : Ctx) (extra : VarEnv) (d W addrB ancB posB posS ct dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (hc : LkCtxAt c d W addrB ancB posB posS ct 0 0 tf)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcd : ct + 1 + 2 ^ d ≤ dim + 1) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets (aenvOf tv) (6 * d + 10)
          (LookupChannel.lkProgEnv extra d W addrB ancB posB posS ct) lkProgC).toBaseCom
          (aenvOf tv) dim (LookupChannel.lkProgEnv extra d W addrB ancB posB posS ct) 0 = some C
        ∧ specTriple lkLookupReq lkDefs 64 c dim C :=
  ArbCtx.lookup_row_at_an_arbitrary_ctx c extra d W addrB ancB posB posS ct dim tv tf
    hc htf hWf hps haa hap hpc hcd

#print axioms lkSegReqRow_is_the_corpus_req
#print axioms lkCohReqRow_is_the_corpus_req
#print axioms lkLookupReqRow_is_the_corpus_req
#print axioms unaryQROMSegCoh_correct
#print axioms unaryQROMCoh_correct
#print axioms lookup_correct

end FormalRV.QParamSpec.CorpusLookup.Rows
