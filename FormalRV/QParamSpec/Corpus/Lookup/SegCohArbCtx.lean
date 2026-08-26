/-
  **GAP 2 — THE THREE `40_Lookup.prog` ROWS AT AN ARBITRARY `c : Ctx`.**

  Every row in `SegCohStride` is stated at the CONSTRUCTED context
  `segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf`.  This file moves them to an
  ARBITRARY `c : Ctx`, constrained only by NAMED `lookupVar` equations — the shape every shipped
  `<block>_correct` in this corpus has.

  ⚠⚠ **THE SHIPPED CONGRUENCE HAS THE WRONG POLARITY, AND THAT IS THE WHOLE OF THE WORK.**
  `SegCohCtxCongr.specTriple_congr` transports the obligation across `CtxAgreeOff S c1 c2` —
  agreement on every name OUTSIDE a finite list `S`.  An ARBITRARY `c` agrees with `segCtxGen`
  outside NO finite list, so `specTriple_congr` alone cannot reach one; and `evalF_ctx_congr`
  (`S = []`) is worse still, it demands `c.lookupVar = (segCtxGen …).lookupVar` as FUNCTIONS.
  §1 supplies the missing direction — agreement ON a finite COVERING list — by picking
  `S := (keys c1 ++ keys c2).filter (· ∉ V)` and using the fact that a name that is a key of
  NEITHER context reads as `0` in both.  That is the one new lemma; everything else is plumbing.

  §2 computes the covering list.  §3 is the transport.  §4/§5 are the rows.  §6 is the control
  battery: the new form SUBSUMES `SegCohStride`'s (instantiate at `segCtxGen`), it FIRES at a
  context built a different way (13 bindings REVERSED), and it FIRES at a context that binds
  `segLen`, `segStride`, `cb` and `dim` to values UNRELATED to the row's parameters — which the
  old statement could not even express.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohStride

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.ArbCtx

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.LookupGeneric
open FormalRV.QParamSpec.CorpusLookup.SegToCoh
open FormalRV.QParamSpec.CorpusLookup.SegCohLowering
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble
open FormalRV.QParamSpec.CorpusLookup.StrideAssembly
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 ★★★★★★★ THE POLARITY FLIP — AGREEMENT **ON** A COVERING NAME LIST -/

/-- a name that is not a key of `c.vars` reads as `0`.  This is what makes §1's `S` finite. -/
theorem lookupVar_off_keys (c : Ctx) (s : String) (h : s ∉ c.vars.map Prod.fst) :
    c.lookupVar s = 0 := by
  unfold Ctx.lookupVar
  cases hf : c.vars.find? (fun p => p.1 == s) with
  | none => simp
  | some p =>
      exfalso
      have hmem : p ∈ c.vars := List.mem_of_find?_eq_some hf
      have hp1 : p.1 = s := by
        have := List.find?_some hf
        simpa using this
      exact h (by rw [← hp1]; exact List.mem_map_of_mem hmem)

/-- `V` covers everything the congruence can syntactically look at: the block's own names
    (binders, `assumes`, `ensures`) and every `define` body's names.  ⚠ Both are BINDER-BLIND, so
    `V` also has to contain names that are always shadowed before they are read — see
    `lkShadowNames`. -/
def CoversOn (V : List String) (b : SpecBlock) (de : DefEnv) : Prop :=
  (∀ s ∈ SpecBlock.varsOf b, s ∈ V) ∧ (∀ p ∈ de, ∀ s ∈ SExpr.varsOf p.2.body, s ∈ V)

/-- ★★★★★★★ **THE WHOLE OBLIGATION TRANSPORTS ACROSS AGREEMENT *ON* A COVERING LIST.**
    No relation between `c1` and `c2` off `V` is assumed — `c1` is arbitrary. -/
theorem specTriple_of_agreeOn (de : DefEnv) (fuel : Nat) (b : SpecBlock) (V : List String)
    (hcov : CoversOn V b de) (dim : Nat) (C : BaseCom dim) (c1 c2 : Ctx)
    (hv : ∀ s ∈ V, c1.lookupVar s = c2.lookupVar s)
    (ha : c1.arrs = c2.arrs) (hm : c1.amps = c2.amps) (hr : c1.regs = c2.regs)
    (hb : c1.rbase = c2.rbase) :
    (specTriple b de fuel c1 dim C ↔ specTriple b de fuel c2 dim C) := by
  classical
  obtain ⟨hbV, hdV⟩ := hcov
  set S : List String :=
    ((c1.vars.map Prod.fst ++ c2.vars.map Prod.fst).filter (fun s => decide (s ∉ V))) with hS
  have hSnotV : ∀ s ∈ S, s ∉ V := by
    intro s hs
    rw [hS, List.mem_filter] at hs
    simpa using hs.2
  have hde : DefEnvFresh de S := by
    intro p hp s hs hmem
    exact hSnotV s hs (hdV p hp s hmem)
  have hbF : FreshOff S (SpecBlock.varsOf b) := by
    intro s hs hmem; exact hSnotV s hs (hbV s hmem)
  refine specTriple_congr de S hde fuel b hbF dim C c1 c2 ⟨?_, ha, hm, hr, hb⟩
  intro s hs
  by_cases hV : s ∈ V
  · exact hv s hV
  · have hk : s ∉ c1.vars.map Prod.fst ++ c2.vars.map Prod.fst := by
      intro hk
      exact hs (by rw [hS, List.mem_filter]; exact ⟨hk, by simpa using hV⟩)
    rw [lookupVar_off_keys c1 s (fun h => hk (List.mem_append_left _ h)),
        lookupVar_off_keys c2 s (fun h => hk (List.mem_append_right _ h))]

/-! ## §2 THE COVERING LIST FOR `40_Lookup.prog`'s THREE BLOCKS -/

/-- ⚠ the names that are ALWAYS shadowed before they are read — the three blocks' own binders
    (`y`, `u`, `α`, the `Σ k` of the ket) and the seven `define`s' parameters and Σ/Π binders.
    `SExpr.varsOf` and `DefEnvFresh` are binder- and parameter-BLIND, so the congruence still
    demands agreement at them: an arbitrary `c` must leave them unbound. -/
def lkShadowNames : List String :=
  ["y", "u", "α", "k", "e", "m", "n", "x", "b", "s", "ss", "ps", "sl", "off", "j", "rows", "wd"]

/-- the NINE names the three blocks actually read off the caller's context, plus the shadowed
    seventeen.  ⚠ `segLen`, `segStride`, `cb` and `dim` are NOT here — no block mentions them. -/
def lkNames : List String :=
  ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "ctlW", "base", "tOff",
   "y", "u", "α", "k",
   "e", "m", "n", "x", "b", "s", "ss", "ps", "sl", "off", "j", "rows", "wd"]

theorem lkNames_split :
    lkNames = ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "ctlW", "base", "tOff"]
      ++ lkShadowNames := rfl

theorem lkDefs_covered : ∀ p ∈ lkDefs, ∀ s ∈ SExpr.varsOf p.2.body, s ∈ lkNames := by
  intro p hp
  simp only [lkDefs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [SExpr.varsOf, lkNames]

theorem lkSeg_covered : CoversOn lkNames lkSegReq lkDefs := by
  refine ⟨?_, lkDefs_covered⟩
  simp only [SpecBlock.varsOf, lkSeg_binders_pin, lkSegPre_pin, lkSegKet_pin]
  simp [Assertion.varsOf, sumKetU, xorESeg, wrapWU, coreW, LookupD1Run.posBandL, Ket.varsOf,
    Writer.varsOf, Band.varsOf, SExpr.varsOf, bindersVarsOf, lkNames]

theorem lkCoh_covered : CoversOn lkNames lkCohReq lkDefs := by
  refine ⟨?_, lkDefs_covered⟩
  simp only [SpecBlock.varsOf, lkCoh_binders_pin, lkCohPre_pin, lkCohKet_pin]
  simp [Assertion.varsOf, sumKet, xorECoh, LookupD1Run.wrapWL, coreW, LookupD1Run.posBandL,
    Ket.varsOf, Writer.varsOf, Band.varsOf, SExpr.varsOf, bindersVarsOf, lkNames]

theorem lkLookup_covered : CoversOn lkNames lkLookupReq lkDefs := by
  refine ⟨?_, lkDefs_covered⟩
  simp only [SpecBlock.varsOf, lkLookupPre_pin, lkLookupKet_pin,
    show lkLookupReq.binders = [("y", some ((SExpr.lit 2).pow (SExpr.var "W"))), ("α", none)]
      from rfl]
  simp [Assertion.varsOf, sumKet, LookupD1Run.xorEL, LookupD1Run.wrapWL, coreW,
    LookupD1Run.posBandL, Ket.varsOf, Writer.varsOf, Band.varsOf, SExpr.varsOf, bindersVarsOf,
    lkNames]

/-! ## §3 FROM NINE NAMED EQUATIONS TO AGREEMENT WITH `segCtxGen` -/

/-- ★★★★★ the NINE named `lookupVar` equations plus "the shadowed seventeen are unbound" ARE
    agreement on the covering list. -/
theorem agreeOn_segCtxGen
    (c : Ctx) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (hd : c.lookupVar "d" = ((d : Nat) : ℂ))
    (hW : c.lookupVar "W" = ((W : Nat) : ℂ))
    (haddrB : c.lookupVar "addrBase" = ((addrB : Nat) : ℂ))
    (hancB : c.lookupVar "ancBase" = ((ancB : Nat) : ℂ))
    (hposB : c.lookupVar "posBase" = ((posB : Nat) : ℂ))
    (hposS : c.lookupVar "posStride" = ((posS : Nat) : ℂ))
    (hctl : c.lookupVar "ctlW" = ((ct : Nat) : ℂ))
    (hbase : c.lookupVar "base" = ((base : Nat) : ℂ))
    (htOff : c.lookupVar "tOff" = ((tOff : Nat) : ℂ))
    (hsh : ∀ s ∈ lkShadowNames, c.lookupVar s = 0) :
    ∀ s ∈ lkNames, c.lookupVar s
      = (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).lookupVar s := by
  intro s hs
  simp only [lkNames, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hd
  · exact hW
  · exact haddrB
  · exact hancB
  · exact hposB
  · exact hposS
  · exact hctl
  · exact hbase
  · exact htOff
  · exact hsh "y" (by decide)
  · exact hsh "u" (by decide)
  · exact hsh "α" (by decide)
  · exact hsh "k" (by decide)
  · exact hsh "e" (by decide)
  · exact hsh "m" (by decide)
  · exact hsh "n" (by decide)
  · exact hsh "x" (by decide)
  · exact hsh "b" (by decide)
  · exact hsh "s" (by decide)
  · exact hsh "ss" (by decide)
  · exact hsh "ps" (by decide)
  · exact hsh "sl" (by decide)
  · exact hsh "off" (by decide)
  · exact hsh "j" (by decide)
  · exact hsh "rows" (by decide)
  · exact hsh "wd" (by decide)

/-- ★ the FOUR non-`vars` fields, pinned at their `segCtxGen` values.  ⚠ These are EQUALITIES and
    not weaker `lookupArr`/`lookupAmp` conditions BY NECESSITY: `SExpr.varsOf` does not record the
    NAME of an array (`.idx nm i ↦ i.varsOf`) or of an amplitude family (`.amp nm i ↦ i.varsOf`),
    so the congruence has no way to localise either lookup to a name list, and `Band.varsOf`
    records no register at all.  `c.arrs = [("T", tf)]` is therefore the honest hypothesis. -/
structure FieldsPinned (c : Ctx) (tf : ℕ → ℂ) : Prop where
  arrs  : c.arrs = [("T", tf)]
  amps  : c.amps = []
  regs  : c.regs = fun _ => false
  rbase : c.rbase = 0

/-- everything an arbitrary `c` has to satisfy for the three `40_Lookup.prog` rows. -/
structure LkCtxAt (c : Ctx) (d W addrB ancB posB posS ct base tOff : Nat) (tf : ℕ → ℂ) : Prop where
  d         : c.lookupVar "d" = ((d : Nat) : ℂ)
  W         : c.lookupVar "W" = ((W : Nat) : ℂ)
  addrBase  : c.lookupVar "addrBase" = ((addrB : Nat) : ℂ)
  ancBase   : c.lookupVar "ancBase" = ((ancB : Nat) : ℂ)
  posBase   : c.lookupVar "posBase" = ((posB : Nat) : ℂ)
  posStride : c.lookupVar "posStride" = ((posS : Nat) : ℂ)
  ctlW      : c.lookupVar "ctlW" = ((ct : Nat) : ℂ)
  base      : c.lookupVar "base" = ((base : Nat) : ℂ)
  tOff      : c.lookupVar "tOff" = ((tOff : Nat) : ℂ)
  shadow    : ∀ s ∈ lkShadowNames, c.lookupVar s = 0
  fields    : FieldsPinned c tf

/-- ★★★★★★ the transport, packaged: any block covered by `lkNames` moves from `segCtxGen` to `c`. -/
theorem transport_to_c (b : SpecBlock) (hcov : CoversOn lkNames b lkDefs)
    (c : Ctx) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (h : LkCtxAt c d W addrB ancB posB posS ct base tOff tf) (C : BaseCom dim)
    (hrow : specTriple b lkDefs 64
      (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C) :
    specTriple b lkDefs 64 c dim C :=
  (specTriple_of_agreeOn lkDefs 64 b lkNames hcov dim C c
    (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
    (agreeOn_segCtxGen c d W addrB ancB posB posS sl ss ct base tOff cb dim tf
      h.d h.W h.addrBase h.ancBase h.posBase h.posStride h.ctlW h.base h.tOff h.shadow)
    (by rw [h.fields.arrs]; rfl) (by rw [h.fields.amps]; rfl)
    (by rw [h.fields.regs]; rfl) (by rw [h.fields.rbase]; rfl)).mpr hrow

/-! ## §4 ★★★★★★★ THE THREE `40_Lookup.prog` ROWS AT AN ARBITRARY `c : Ctx` -/

/-- ★★★★★★★ **THE `unaryQROMSegCoh` ROW AT AN ARBITRARY CONTEXT AND AN ARBITRARY POSITIVE
    STRIDE.**  `c` is a bare `Ctx` variable; the only things said about it are the nine named
    `lookupVar` equations, the seventeen shadowed names, and the four field pins (`LkCtxAt`). -/
theorem lkSeg_row_at_an_arbitrary_ctx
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
  transport_to_c lkSegReq lkSeg_covered c d W addrB ancB posB posS sl ss ct base tOff cb dim tf
    hc C
    (lkSeg_row_at_an_arbitrary_stride extra d W addrB ancB posB posS sl ss ct base tOff cb dim
      tv tf htf hWf (leafActsStrided_holds dim W posB posS sl ss hps)
      (leafXCovStrided_holds dim W posB posS sl ss hps) hps haa hap hpc hcc hcd htgt C hC)

/-- ★★★★★★★ **ALL THREE ROWS AT AN ARBITRARY CONTEXT.**  ⚠ the `lookup` row — and only it — pins
    `base = tOff = 0`, exactly as `SegCohStride.all_three_rows_at_an_arbitrary_stride` does. -/
theorem all_three_rows_at_an_arbitrary_ctx
    (c : Ctx) (extra : VarEnv) (d W addrB ancB posB posS sl ss ct cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (hc : LkCtxAt c d W addrB ancB posB posS ct 0 0 tf)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64)
    (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct 0 0 cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct 0 0 cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64 c dim C
      ∧ specTriple lkCohReq lkDefs 64 c dim C
      ∧ specTriple lkLookupReq lkDefs 64 c dim
          (Com.useq (Com.embedU (BaseUCom.X ct)) C) := by
  obtain ⟨h1, h2, h3⟩ := all_three_rows_at_an_arbitrary_positive_stride extra d W addrB ancB posB
    posS sl ss ct cb dim tv tf htf hWf hps haa hap hpc hcc hcd htgt C hC
  exact ⟨transport_to_c lkSegReq lkSeg_covered c d W addrB ancB posB posS sl ss ct 0 0 cb dim tf
      hc C h1,
    transport_to_c lkCohReq lkCoh_covered c d W addrB ancB posB posS sl ss ct 0 0 cb dim tf
      hc C h2,
    transport_to_c lkLookupReq lkLookup_covered c d W addrB ancB posB posS sl ss ct 0 0 cb dim tf
      hc _ h3⟩

/-- ★★★★★★★ **THE `lookup` ROW AT AN ARBITRARY CONTEXT, AGAINST `lkProgC`'s OWN `toBaseCom`.**
    The `= some C` is about the parse of the `program lookup` block, not a hand-built channel. -/
theorem lookup_row_at_an_arbitrary_ctx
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
        ∧ specTriple lkLookupReq lkDefs 64 c dim C := by
  obtain ⟨C, hprog, hrow⟩ := lookup_row_at_an_arbitrary_positive_stride extra d W addrB ancB posB
    posS ct dim tv tf htf hWf hps haa hap hpc hcd
  exact ⟨C, hprog,
    transport_to_c lkLookupReq lkLookup_covered c d W addrB ancB posB posS W 0 ct 0 0 (ct + 1) dim
      tf hc C hrow⟩

/-! ## §5 ⚠⚠ CONTROL 1 — THE NEW FORM **SUBSUMES** `SegCohStride`'s

Instantiating at `c := segCtxGen …` re-derives `SegCohStride.lkSeg_row_at_an_arbitrary_stride` and
`SegCohStride.all_three_rows_at_an_arbitrary_positive_stride` VERBATIM, so §4 is a strengthening
of the shipped rows and not a differently-shaped `Prop` that happens to compile. -/

theorem lkCtxAt_segCtxGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) :
    LkCtxAt (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
      d W addrB ancB posB posS ct base tOff tf where
  d := rfl
  W := rfl
  addrBase := rfl
  ancBase := rfl
  posBase := rfl
  posStride := rfl
  ctlW := rfl
  base := rfl
  tOff := rfl
  shadow := by
    intro s hs
    simp only [lkShadowNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  fields := ⟨rfl, rfl, rfl, rfl⟩

/-- ★★★★★ **CONTROL — THE ARBITRARY-`Ctx` ROW RE-DERIVES THE SHIPPED ONE.** -/
theorem the_arbitrary_ctx_row_subsumes_the_segCtxGen_row
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64) (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
      (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C :=
  lkSeg_row_at_an_arbitrary_ctx _ extra d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf
    (lkCtxAt_segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
    htf hWf hps haa hap hpc hcc hcd htgt C hC

/-! ## §6 ⚠⚠ CONTROL 2 — CONTEXTS BUILT A **DIFFERENT WAY**

This is the point of the generalisation.  Two contexts that `SegCohStride`'s statement cannot even
mention: the same thirteen bindings in REVERSE order, and a context that additionally binds
`segLen`, `segStride`, `cb`, `dim` and a junk name to values UNRELATED to the row's parameters —
legal precisely because no `40_Lookup.prog` block mentions those four names. -/

/-- the same thirteen bindings, in the OPPOSITE order. -/
noncomputable def segCtxRev (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) : Ctx :=
  { vars := [("dim", ((dim:Nat):ℂ)), ("tOff", ((tOff:Nat):ℂ)), ("base", ((base:Nat):ℂ)),
             ("cb", ((cb:Nat):ℂ)), ("ctlW", ((ct:Nat):ℂ)), ("segStride", ((ss:Nat):ℂ)),
             ("segLen", ((sl:Nat):ℂ)), ("posStride", ((posS:Nat):ℂ)),
             ("posBase", ((posB:Nat):ℂ)), ("ancBase", ((ancB:Nat):ℂ)),
             ("addrBase", ((addrB:Nat):ℂ)), ("W", ((W:Nat):ℂ)), ("d", ((d:Nat):ℂ))],
    arrs := [("T", tf)] }

theorem lkCtxAt_segCtxRev (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) :
    LkCtxAt (segCtxRev d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
      d W addrB ancB posB posS ct base tOff tf where
  d := rfl
  W := rfl
  addrBase := rfl
  ancBase := rfl
  posBase := rfl
  posStride := rfl
  ctlW := rfl
  base := rfl
  tOff := rfl
  shadow := by
    intro s hs
    simp only [lkShadowNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  fields := ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠ it really IS a different context — the binding order differs, so the two `vars` lists are
    not the same list.  (Read off the KEYS, so it holds at every parameter value.) -/
theorem segCtxRev_ne_segCtxGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) :
    segCtxRev d W addrB ancB posB posS sl ss ct base tOff cb dim tf
      ≠ segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf := by
  intro h
  have hk := congrArg (fun x => ((Ctx.vars x).map Prod.fst).head?) h
  simp only [segCtxRev, segCtxGen, List.map_cons, List.head?_cons, Option.some.injEq] at hk
  exact absurd hk (by decide)

/-- a context that ADDITIONALLY binds `segLen`, `segStride`, `cb`, `dim` and a junk name to values
    unrelated to the row — prepended, so they shadow the `segCtxGen` bindings of the same names. -/
noncomputable def segCtxJunk (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) : Ctx :=
  { vars := [("segLen", ((99:Nat):ℂ)), ("segStride", ((77:Nat):ℂ)), ("cb", ((55:Nat):ℂ)),
             ("dim", ((33:Nat):ℂ)), ("zzz", ((11:Nat):ℂ))]
             ++ (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).vars,
    arrs := [("T", tf)] }

theorem lkCtxAt_segCtxJunk (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) :
    LkCtxAt (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
      d W addrB ancB posB posS ct base tOff tf where
  d := rfl
  W := rfl
  addrBase := rfl
  ancBase := rfl
  posBase := rfl
  posStride := rfl
  ctlW := rfl
  base := rfl
  tOff := rfl
  shadow := by
    intro s hs
    simp only [lkShadowNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  fields := ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ **AND ITS `segLen` / `segStride` / `cb` / `dim` REALLY DISAGREE WITH THE ROW'S OWN
    PARAMETERS.**  So this is a context at which `SegCohStride`'s statement is not merely unproved
    — it is unstatable. -/
theorem segCtxJunk_disagrees (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) :
    (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf).lookupVar "segLen"
        = ((99:Nat):ℂ)
      ∧ (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf).lookupVar "segStride"
        = ((77:Nat):ℂ)
      ∧ (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf).lookupVar "cb"
        = ((55:Nat):ℂ)
      ∧ (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf).lookupVar "dim"
        = ((33:Nat):ℂ)
      ∧ (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf).vars.length = 18 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ★★★★★★ **THE ROW FIRES AT BOTH.** -/
theorem the_row_at_two_differently_built_contexts
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64) (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
        (segCtxRev d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C
      ∧ specTriple lkSegReq lkDefs 64
        (segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C :=
  ⟨lkSeg_row_at_an_arbitrary_ctx _ extra d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf
      (lkCtxAt_segCtxRev d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
      htf hWf hps haa hap hpc hcc hcd htgt C hC,
   lkSeg_row_at_an_arbitrary_ctx _ extra d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf
      (lkCtxAt_segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
      htf hWf hps haa hap hpc hcc hcd htgt C hC⟩

/-! ## §7 ⚠⚠ CONTROL 3 — ANTI-VACUITY: THE WHOLE BUNDLE HAS A MODEL, UNCONDITIONALLY

`SegCohStride.all_three_rows_at_posStride_two_unconditional` supplies a REAL elaborated channel at
`posStride = 2` on a gapped layout against a NON-CONSTANT table.  Feeding it to §4 at the JUNK
context discharges every hypothesis of `LkCtxAt` and of the row at once. -/

theorem all_three_rows_at_a_junk_context_unconditional :
    ∃ C : BaseCom 16,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody).toBaseCom
          (aenvOf tvNC) 16 (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxJunk 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16 C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxJunk 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16 C
        ∧ specTriple lkLookupReq lkDefs 64 (segCtxJunk 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) 16
            (Com.useq (Com.embedU (BaseUCom.X 12)) C) := by
  obtain ⟨C, hC, h1, h2, h3⟩ := all_three_rows_at_posStride_two_unconditional
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · exact transport_to_c lkSegReq lkSeg_covered _ 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC
      (lkCtxAt_segCtxJunk 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) C h1
  · exact transport_to_c lkCohReq lkCoh_covered _ 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC
      (lkCtxAt_segCtxJunk 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) C h2
  · exact transport_to_c lkLookupReq lkLookup_covered _ 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC
      (lkCtxAt_segCtxJunk 1 2 0 2 5 2 2 0 12 0 0 14 16 tfNC) _ h3

/-- ⚠ **AND THE SHADOW LIST IS LOAD-BEARING, NOT DECORATIVE.**  A context that BINDS one of the
    seventeen — here the ket's own `Σ k` binder name — fails `LkCtxAt`, so §4 does not silently
    apply to it. -/
theorem the_shadow_condition_is_refutable
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) :
    ¬ (∀ s ∈ lkShadowNames,
        ({ (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) with
            vars := ("k", ((1:Nat):ℂ))
              :: (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).vars }
          : Ctx).lookupVar s = 0) := by
  intro h
  have hk := h "k" (by decide)
  have h1 : ((1:Nat):ℂ) = 0 := hk
  norm_num at h1

/-- ⚠ **`segCtxJunk` REALLY IS A DIFFERENT CONTEXT** — five more bindings. -/
theorem segCtxJunk_ne_segCtxGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) :
    segCtxJunk d W addrB ancB posB posS sl ss ct base tOff cb dim tf
      ≠ segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf := by
  intro h
  have hk := congrArg (fun x => (Ctx.vars x).length) h
  simp [segCtxJunk, segCtxGen] at hk

/-- a context carrying a **WRONG, SHADOWED** duplicate of every named parameter.  `lookupVar` is
    first-match, so the row still fires — which is exactly what "arbitrary `Ctx`" has to mean. -/
noncomputable def segCtxShadowed (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) : Ctx :=
  { vars := (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).vars
             ++ [("d", ((999:Nat):ℂ)), ("W", ((998:Nat):ℂ)), ("addrBase", ((997:Nat):ℂ)),
                 ("ancBase", ((996:Nat):ℂ)), ("posBase", ((995:Nat):ℂ)),
                 ("posStride", ((994:Nat):ℂ)), ("ctlW", ((993:Nat):ℂ)),
                 ("base", ((992:Nat):ℂ)), ("tOff", ((991:Nat):ℂ))],
    arrs := [("T", tf)] }

theorem lkCtxAt_segCtxShadowed (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) :
    LkCtxAt (segCtxShadowed d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
      d W addrB ancB posB posS ct base tOff tf where
  d := rfl
  W := rfl
  addrBase := rfl
  ancBase := rfl
  posBase := rfl
  posStride := rfl
  ctlW := rfl
  base := rfl
  tOff := rfl
  shadow := by
    intro s hs
    simp only [lkShadowNames, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  fields := ⟨rfl, rfl, rfl, rfl⟩

/-- ★★★★★ **AND THE ROW FIRES THERE TOO.** -/
theorem the_row_at_a_shadowed_context
    (extra : VarEnv) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hWf : W + 2 ≤ 64) (hps : 0 < posS)
    (haa : addrB + d ≤ ancB) (hap : ancB + d ≤ posB) (hpc : posB + posS * W ≤ ct)
    (hcc : ct < cb) (hcd : cb + 2 ^ d ≤ dim + 1)
    (htgt : ∀ m, m < W → leafTgt posB posS sl ss m = posB + posS * m)
    (C : BaseCom dim)
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
        (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) lkSegBody).toBaseCom
        (aenvOf tv) dim (segEnv extra d W addrB ancB posB posS sl ss ct base tOff cb) 0 = some C) :
    specTriple lkSegReq lkDefs 64
      (segCtxShadowed d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C :=
  lkSeg_row_at_an_arbitrary_ctx _ extra d W addrB ancB posB posS sl ss ct base tOff cb dim tv tf
    (lkCtxAt_segCtxShadowed d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
    htf hWf hps haa hap hpc hcc hcd htgt C hC

/-- ⚠ and it too is a genuinely different context — nine WRONG shadowed duplicates. -/
theorem segCtxShadowed_ne_segCtxGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) :
    segCtxShadowed d W addrB ancB posB posS sl ss ct base tOff cb dim tf
      ≠ segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf := by
  intro h
  have hk := congrArg (fun x => (Ctx.vars x).length) h
  simp [segCtxShadowed, segCtxGen] at hk

/-- ★ **WHAT WAS ACTUALLY GAINED, STATED HONESTLY**: at any single `c` satisfying `LkCtxAt` the
    two forms are EQUIVALENT — the transport is an `Iff`.  The strengthening is in the
    QUANTIFIER: `SegCohStride`'s rows speak about one constructed context, this one about every
    context that satisfies nine named equations. -/
theorem the_two_forms_are_equivalent_at_a_fixed_context
    (c : Ctx) (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (hc : LkCtxAt c d W addrB ancB posB posS ct base tOff tf) (C : BaseCom dim) :
    specTriple lkSegReq lkDefs 64 c dim C
      ↔ specTriple lkSegReq lkDefs 64
          (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C :=
  specTriple_of_agreeOn lkDefs 64 lkSegReq lkNames lkSeg_covered dim C c
    (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
    (agreeOn_segCtxGen c d W addrB ancB posB posS sl ss ct base tOff cb dim tf
      hc.d hc.W hc.addrBase hc.ancBase hc.posBase hc.posStride hc.ctlW hc.base hc.tOff hc.shadow)
    (by rw [hc.fields.arrs]; rfl) (by rw [hc.fields.amps]; rfl)
    (by rw [hc.fields.regs]; rfl) (by rw [hc.fields.rbase]; rfl)

/-- ⚠⚠ **AND §7's WITNESS IS NOT MET BY A `cskip`** — `SegCohStride`'s own control, re-cited so
    the anti-vacuity claim is self-contained: the elaborated body is GROUND, records from `14`,
    and is a DIFFERENT circuit from the `posStride = 1` one. -/
theorem the_junk_context_witness_is_a_real_circuit :
    elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody
        ≠ elabAt lkGadgets (aenvOf tvNC) (6*1+7) (segEnv [] 1 2 0 2 5 1 2 0 12 0 0 14) lkSegBody
      ∧ isGround (elabAt lkGadgets (aenvOf tvNC) (6*1+7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody) = true
      ∧ ListDriverLane.recLits (elabAt lkGadgets (aenvOf tvNC) (6*1+7)
          (segEnv [] 1 2 0 2 5 2 2 0 12 0 0 14) lkSegBody) = [14] :=
  the_stride_two_elaboration_is_not_the_stride_one_one

/-- ⚠⚠ **THE NINE NAMED EQUATIONS ARE LOAD-BEARING, NOT DECORATIVE** — `LkCtxAt` at the WRONG
    depth is refutable, so `lkSeg_row_at_an_arbitrary_ctx` cannot be aimed at a context whose `d`
    disagrees with the `d` of its own lowering hypothesis. -/
theorem the_named_equations_are_load_bearing
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) :
    ¬ LkCtxAt (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
        (d + 1) W addrB ancB posB posS ct base tOff tf := by
  intro h
  have hd : ((d : Nat) : ℂ) = (((d + 1 : Nat)) : ℂ) := h.d
  have : (d : ℕ) = d + 1 := by exact_mod_cast hd
  omega

/-! ### §7b ⚠⚠ …AND `CoversOn` IS NOT TRIVIALLY TRUE

Both halves of it bite.  A list carrying only the block's own nine parameters FAILS on the
`define` lane, so the seventeen shadowed names in `lkShadowNames` are FORCED by the conservative
`SExpr.varsOf` / `DefEnvFresh` analysis and are not padding. -/

theorem CoversOn_is_refutable : ¬ CoversOn ["d"] lkSegReq lkDefs := by
  intro h
  have hy : "y" ∈ SpecBlock.varsOf lkSegReq := by
    simp only [SpecBlock.varsOf, lkSeg_binders_pin]
    simp [bindersVarsOf]
  have := h.1 "y" hy
  simp at this

theorem the_shadow_names_are_forced :
    ¬ CoversOn ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "ctlW", "base", "tOff",
        "y", "u", "α", "k"] lkSegReq lkDefs := by
  intro h
  have hbad := h.2
  revert hbad
  simp only [lkDefs, List.forall_mem_cons]
  rintro ⟨h1, -⟩
  have := h1 "e" (by simp [SExpr.varsOf])
  simp at this

/-! ## §8 THE AXIOM AUDIT -/

#print axioms lookupVar_off_keys
#print axioms specTriple_of_agreeOn
#print axioms lkDefs_covered
#print axioms lkSeg_covered
#print axioms lkCoh_covered
#print axioms lkLookup_covered
#print axioms agreeOn_segCtxGen
#print axioms transport_to_c
#print axioms lkSeg_row_at_an_arbitrary_ctx
#print axioms all_three_rows_at_an_arbitrary_ctx
#print axioms lookup_row_at_an_arbitrary_ctx
#print axioms lkCtxAt_segCtxGen
#print axioms the_arbitrary_ctx_row_subsumes_the_segCtxGen_row
#print axioms lkCtxAt_segCtxRev
#print axioms segCtxRev_ne_segCtxGen
#print axioms lkCtxAt_segCtxJunk
#print axioms segCtxJunk_disagrees
#print axioms the_row_at_two_differently_built_contexts
#print axioms all_three_rows_at_a_junk_context_unconditional
#print axioms the_shadow_condition_is_refutable
#print axioms segCtxJunk_ne_segCtxGen
#print axioms lkCtxAt_segCtxShadowed
#print axioms the_row_at_a_shadowed_context
#print axioms CoversOn_is_refutable
#print axioms the_shadow_names_are_forced
#print axioms segCtxShadowed_ne_segCtxGen
#print axioms the_two_forms_are_equivalent_at_a_fixed_context
#print axioms the_junk_context_witness_is_a_real_circuit
#print axioms the_named_equations_are_load_bearing

#check @lkSeg_row_at_an_arbitrary_ctx
#check @all_three_rows_at_an_arbitrary_ctx
#check @lookup_row_at_an_arbitrary_ctx
#check @specTriple_of_agreeOn

end FormalRV.QParamSpec.CorpusLookup.ArbCtx
