/-
  **TARGET A — THE INCLUSION WIRE LEMMA AT A GENERAL SEPARATED LAYOUT.**

  `SegCohSpecSide.lkSeg_restWires_generic` proves an EQUALITY
  `restWires dim (Ket.wires … lkSegKet) = recBand cb d`, and it is stated at the PACKED layout
  with `posStride = 1` because at `posStride > 1` the `ensures` leaves unnamed GAPS between the
  position wires and the equality is FALSE.

  `ListDriver.satisfiesKetStab_of_branches`'s hypothesis is a MEMBERSHIP condition
  (`∀ m ∈ bs, ∀ w ∈ m, w ∈ restWires …`), so only `recBand cb d ⊆ restWires dim (…)` is needed —
  and that is true at an ARBITRARY `posStride`.  This file proves the inclusion, generic in
  `c : Ctx` (hence in all thirteen layout parameters and in the table), and exhibits the gap:
  at `posStride = 2` the inclusion HOLDS and the equality FAILS.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohAssemble

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.SegCohInclusion

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §0 PLUMBING -/

theorem lookupVar_withVar_ne (c : Ctx) (v s : String) (x : ℂ) (h : (v == s) = false) :
    (c.withVar v x).lookupVar s = c.lookupVar s := by
  simp [Ctx.withVar, Ctx.lookupVar, List.find?_cons, h]

/-- `restWires dim ws = (List.range dim).filter (· ∉ ws)`, so membership is exactly
    "`< dim` AND not named". -/
theorem mem_restWires (dim : Nat) (ws : List Nat) (w : Nat) :
    w ∈ restWires dim ws ↔ (w < dim ∧ w ∉ ws) := by
  simp [restWires, List.mem_filter, List.mem_range]

/-- two wire lists with the same MEMBERS leave the same rest-set. -/
theorem restWires_congr (dim : Nat) (ws L : List Nat) (h : ∀ w, w ∈ ws ↔ w ∈ L) :
    restWires dim ws = restWires dim L := by
  refine List.filter_congr (fun w _ => ?_)
  simp only [decide_eq_decide]
  constructor
  · intro h1 h2; exact h1 ((h w).mpr h2)
  · intro h1 h2; exact h1 ((h w).mp h2)

/-! ## §1 ★★★★★ THE FOUR BANDS OF `wrapW`, AT A **GENERAL** `Ctx`

Every lemma here is stated against `c.lookupVar` equalities rather than a particular `Ctx`
constructor, so it applies verbatim to `segCtxAtG` (packed), to `segCtxAtGen` (arbitrary bases)
and to any other context the corpus may build. -/

/-- the two contiguous bands (`addrBase`/`ancBase`) — ONE lemma, the band-base name is a
    parameter. -/
theorem gen_range_wires (c : Ctx) (nm : String) (a d : Nat)
    (ha : c.lookupVar nm = ((a:Nat):ℂ))
    (hd : c.lookupVar "d" = ((d:Nat):ℂ)) :
    Band.wires lkDefs 64 c (Band.range .q (.var nm) (.add (.var nm) (.var "d")))
      = bandOf a d := by
  simp only [Band.wires, SExpr.evalF, ha, hd, cast_add, toN_natCast, bandOf]
  simp [q_ne_c, Nat.add_sub_cancel_left]

theorem gen_ctl_wires (c : Ctx) (ct : Nat) (hct : c.lookupVar "ctlW" = ((ct:Nat):ℂ)) :
    Band.wires lkDefs 64 c (Band.one .q (.var "ctlW")) = [ct] := by
  simp only [Band.wires, SExpr.evalF, hct, toN_natCast]
  simp [q_ne_c]

/-- ★★★★★ **THE POSITION BAND AT AN ARBITRARY STRIDE.**  `q[posBase, posBase + posStride*W :
    posStride)` names `posBase + posStride*j` for `j < W` — with GAPS whenever `posStride ≥ 2`.
    ⚠ `Band.wires` computes the cell count as `(hi - lo + st - 1) / st`; that it is `W` is where
    `0 < posStride` is used, and nowhere else. -/
theorem gen_pos_wires (c : Ctx) (posB posS W : Nat) (hps : 0 < posS)
    (hb : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hs : c.lookupVar "posStride" = ((posS:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ)) :
    Band.wires lkDefs 64 c SegCohD2Run.posBand
      = (List.range W).map (fun j => posB + posS * j) := by
  have hz : ((posS : Nat) == 0) = false := by simp; omega
  have hcnt : (posB + posS * W - posB + posS - 1) / posS = W := by
    have h1 : posB + posS * W - posB + posS - 1 = (posS - 1) + posS * W := by omega
    rw [h1, Nat.add_mul_div_left _ _ hps, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  simp only [SegCohD2Run.posBand, Band.wires, SExpr.evalF, hb, hs, hW, cast_mul, cast_add,
    toN_natCast, hz]
  simp only [Bool.false_eq_true, if_false, hcnt]
  simp

/-- …and at `posStride = 0` the band is EMPTY (`Band.wires` guards the division). -/
theorem gen_pos_wires_zero (c : Ctx) (posB W : Nat)
    (hb : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hs : c.lookupVar "posStride" = ((0:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ)) :
    Band.wires lkDefs 64 c SegCohD2Run.posBand = [] := by
  simp only [SegCohD2Run.posBand, Band.wires, SExpr.evalF, hb, hs, hW, cast_mul, cast_add,
    toN_natCast]
  simp

/-- ★★★★★ **EVERY POSITION WIRE IS BELOW `posBase + posStride*W`, AT *EVERY* STRIDE** — the one
    fact the separation argument needs, with NO hypothesis on `posStride` (at `0` the band is
    empty, so the statement is not vacuous by accident: it is vacuous by construction there). -/
theorem gen_pos_mem_lt (c : Ctx) (posB posS W : Nat)
    (hb : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hs : c.lookupVar "posStride" = ((posS:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ)) :
    ∀ w ∈ Band.wires lkDefs 64 c SegCohD2Run.posBand, w < posB + posS * W := by
  intro w hw
  rcases Nat.eq_zero_or_pos posS with h0 | hps
  · subst h0
    rw [gen_pos_wires_zero c posB W hb hs hW] at hw
    exact absurd hw (by simp)
  · rw [gen_pos_wires c posB posS W hps hb hs hW] at hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have h1 : posS * (j + 1) ≤ posS * W := Nat.mul_le_mul (le_refl posS) hj
    have h2 : posS * (j + 1) = posS * j + posS := by ring
    omega

/-! ## §2 ★★★★★★ THE WIRES THE `ensures` NAMES — ALL `≤ ctlW`, AT A GENERAL LAYOUT

★ THE SEPARATION HYPOTHESES USED, and where each comes from `40_Lookup.prog`'s own `requires`
for `unaryQROMSegCoh` (13 conjuncts, lines 116–128 of the file):

| used here                     | the `.prog` conjunct                                  |
|-------------------------------|-------------------------------------------------------|
| `addrB + d ≤ ancB`            | `addrBase + d ≤ ancBase`                              |
| `ancB + d ≤ posB`             | `ancBase + d ≤ posBase`                               |
| `posB + posS * W ≤ ct`        | strengthens `∀ m < W . ctlW ≠ posAt(posBase,…,m)` +
                                  `ancBase + d ≤ ctlW` — see the note below                |
| `ct < cb`                     | `ctlW < cb`                                           |
| `cb + 2^d ≤ dim + 1`          | `cb + 2^d - 1 ≤ dim`                                  |

⚠ `posB + posS*W ≤ ct` is the ONE place where this file asks for slightly more than the block's
own `requires`.  The block writes the position/control separation as the pointwise
`∀ m < W . ctlW ≠ posAt(posBase, posStride, m)`, which permits `ctlW` to sit INSIDE a gap of the
position band.  A record wire must be above EVERY named wire, so the ordered form is what the
inclusion needs; the caller `unaryQROMCoh` supplies exactly this — its `requires` reads
`posBase + posStride * W ≤ ctlW` (line 70), and `lookup`'s reads the same (line 35).  So the
hypothesis is discharged at every call site the corpus actually has. -/

theorem gen_wrapW_mem_le_ct (c : Ctx) (e : SExpr) (d W addrB ancB posB posS ct : Nat)
    (hd : c.lookupVar "d" = ((d:Nat):ℂ))
    (haddrB : c.lookupVar "addrBase" = ((addrB:Nat):ℂ))
    (hancB : c.lookupVar "ancBase" = ((ancB:Nat):ℂ))
    (hposB : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hposS : c.lookupVar "posStride" = ((posS:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ))
    (hct : c.lookupVar "ctlW" = ((ct:Nat):ℂ))
    (hs1 : addrB + d ≤ ancB) (hs2 : ancB + d ≤ posB) (hs3 : posB + posS * W ≤ ct) :
    ∀ w ∈ Writer.wires lkDefs 64 c (SegCohD2Run.wrapW e), w ≤ ct := by
  intro w hw
  simp only [SegCohD2Run.wrapW, Writer.wires,
    gen_range_wires c "addrBase" addrB d haddrB hd,
    gen_range_wires c "ancBase" ancB d hancB hd,
    gen_ctl_wires c ct hct, List.mem_append] at hw
  rcases hw with ((ha | hp) | han) | hcl
  · have := (mem_bandOf addrB d w).mp ha; omega
  · have := gen_pos_mem_lt c posB posS W hposB hposS hW w hp; omega
  · have := (mem_bandOf ancB d w).mp han; omega
  · rw [List.mem_singleton.mp hcl]

/-- the `Σ k` binder, unfolded at a GENERAL `Ctx` — the generic form of
    `SegCohSpecSide.segKet_wires_unfold`.  ★ REUSES `ketWires_sumSmulW`. -/
theorem gen_segKet_wires_unfold (c : Ctx) (d : Nat) (hd : c.lookupVar "d" = ((d:Nat):ℂ)) :
    Ket.wires lkDefs 64 c lkSegKet
      = (List.range (2 ^ d)).flatMap
          (fun t => Writer.wires lkDefs 64 (c.withVar "k" ((t : Nat) : ℂ)) SegCohD2Run.postW) := by
  have hb : toN (SExpr.evalF lkDefs 64 c ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 ^ d := by
    simp only [SExpr.evalF, hd]
    exact toN_pow2 d
  rw [SegCohD2Run.postKet_pin, ketWires_sumSmulW, hb]

/-- ★★★★★★ **EVERY WIRE THE `ensures` NAMES IS `≤ ctlW`** — at an arbitrary `posStride`, an
    arbitrary depth, an arbitrary word width and an arbitrary table. -/
theorem gen_segKet_mem_le_ct (c : Ctx) (d W addrB ancB posB posS ct : Nat)
    (hd : c.lookupVar "d" = ((d:Nat):ℂ))
    (haddrB : c.lookupVar "addrBase" = ((addrB:Nat):ℂ))
    (hancB : c.lookupVar "ancBase" = ((ancB:Nat):ℂ))
    (hposB : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hposS : c.lookupVar "posStride" = ((posS:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ))
    (hct : c.lookupVar "ctlW" = ((ct:Nat):ℂ))
    (hs1 : addrB + d ≤ ancB) (hs2 : ancB + d ≤ posB) (hs3 : posB + posS * W ≤ ct) :
    ∀ w ∈ Ket.wires lkDefs 64 c lkSegKet, w ≤ ct := by
  intro w hw
  rw [gen_segKet_wires_unfold c d hd, List.mem_flatMap] at hw
  obtain ⟨t, _, hw⟩ := hw
  have hk : ∀ (s : String), ("k" == s) = false →
      (c.withVar "k" ((t : Nat) : ℂ)).lookupVar s = c.lookupVar s :=
    fun s h => lookupVar_withVar_ne c "k" s _ h
  exact gen_wrapW_mem_le_ct (c.withVar "k" ((t : Nat) : ℂ)) SegCohD2Run.xorE d W addrB ancB
    posB posS ct
    (by rw [hk "d" (by decide)]; exact hd)
    (by rw [hk "addrBase" (by decide)]; exact haddrB)
    (by rw [hk "ancBase" (by decide)]; exact hancB)
    (by rw [hk "posBase" (by decide)]; exact hposB)
    (by rw [hk "posStride" (by decide)]; exact hposS)
    (by rw [hk "W" (by decide)]; exact hW)
    (by rw [hk "ctlW" (by decide)]; exact hct)
    hs1 hs2 hs3 w hw

/-! ## §3 ★★★★★★★ **TARGET A — THE INCLUSION** -/

/-- ★★★★★★★ **`recBand cb d ⊆ restWires dim (Ket.wires … lkSegKet)` AT A GENERAL SEPARATED
    LAYOUT.**

    Generic in `c : Ctx` — hence in `d`, `W`, `addrBase`, `ancBase`, `posBase`, **`posStride`
    (ARBITRARY, gaps allowed)**, `segLen`, `segStride`, `ctlW`, `base`, `tOff`, `cb`, `dim` and
    the table `T` (the last five appear in no band, so they are not even mentioned).

    ⚠ This is the WEAKENING of `SegCohSpecSide.lkSeg_restWires_generic`: an INCLUSION, not an
    EQUALITY.  §5 shows why the weakening is necessary AND sufficient — at `posStride = 2` this
    holds and the equality fails. -/
theorem lkSeg_recBand_subset_restWires (c : Ctx) (d W addrB ancB posB posS ct cb dim : Nat)
    (hd : c.lookupVar "d" = ((d:Nat):ℂ))
    (haddrB : c.lookupVar "addrBase" = ((addrB:Nat):ℂ))
    (hancB : c.lookupVar "ancBase" = ((ancB:Nat):ℂ))
    (hposB : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hposS : c.lookupVar "posStride" = ((posS:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ))
    (hct : c.lookupVar "ctlW" = ((ct:Nat):ℂ))
    (hs1 : addrB + d ≤ ancB) (hs2 : ancB + d ≤ posB) (hs3 : posB + posS * W ≤ ct)
    (hs4 : ct < cb) (hs5 : cb + 2 ^ d ≤ dim + 1) :
    ∀ w ∈ recBand cb d, w ∈ restWires dim (Ket.wires lkDefs 64 c lkSegKet) := by
  intro w hw
  have hbd := recBand_bounds cb d w hw
  refine (mem_restWires dim _ w).mpr ⟨by omega, ?_⟩
  intro hm
  have := gen_segKet_mem_le_ct c d W addrB ancB posB posS ct hd haddrB hancB hposB hposS hW hct
    hs1 hs2 hs3 w hm
  omega

/-! ## §4 THE SAME STATEMENT AT AN EXPLICIT THIRTEEN-PARAMETER CONTEXT

`SegCohAssemble.segCtxGen` is the corpus's own "same shape, every base a parameter" context, and
`segCtxGen_is_segCtxG` pins its packed instance as the one the shipped rows use.  Here is the
binder-instantiated version of it (`∀ y < 2^W . ∀ u < 2 . ∀α`, in that order), and the inclusion
at it — so the genericity claim is not hidden behind `lookupVar` hypotheses. -/

noncomputable def segCtxAtGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) : Ctx :=
  { ((segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).withVar "y"
        ((jy:Nat):ℂ)).withVar "u" ((ju:Nat):ℂ) with
      amps := ("α", g)
        :: (((segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).withVar "y"
              ((jy:Nat):ℂ)).withVar "u" ((ju:Nat):ℂ)).amps }

/-- ★ CONTROL — the packed instance of the general "at" context IS `SegCohSpecSide.segCtxAtG`,
    by `rfl`.  So §4 is about the same object the shipped rows are about. -/
theorem segCtxAtGen_is_segCtxAtG (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) :
    segCtxAtGen d W 0 d (2*d) 1 sl ss (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tf jy ju g
      = segCtxAtG d W sl ss tf jy ju g := rfl

/-- ★★★★★★★ **TARGET A, SPELLED OUT IN ALL THIRTEEN LAYOUT PARAMETERS AND THE TABLE.**
    `posS` is arbitrary; `sl`, `ss`, `base`, `tOff` and `tf` are arbitrary and unused (no band
    mentions them); `jy`, `ju`, `g` are arbitrary (no band mentions them either). -/
theorem lkSeg_recBand_subset_restWires_at_segCtxAtGen
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (jy ju : Nat) (g : ℕ → ℂ)
    (hs1 : addrB + d ≤ ancB) (hs2 : ancB + d ≤ posB) (hs3 : posB + posS * W ≤ ct)
    (hs4 : ct < cb) (hs5 : cb + 2 ^ d ≤ dim + 1) :
    ∀ w ∈ recBand cb d,
      w ∈ restWires dim (Ket.wires lkDefs 64
            (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
            lkSegKet) :=
  lkSeg_recBand_subset_restWires _ d W addrB ancB posB posS ct cb dim
    rfl rfl rfl rfl rfl rfl rfl hs1 hs2 hs3 hs4 hs5

/-- ★ **CONTROL — AT THE PACKED LAYOUT THIS RE-DERIVES THE SHIPPED EQUALITY'S CONSEQUENCE.**
    Same context, same `dim`, same `cb`: so the inclusion really is a weakening of
    `SegCohSpecSide.lkSeg_restWires_generic` and not a differently-shaped statement. -/
theorem packed_inclusion_agrees_with_the_shipped_equality (d W sl ss : Nat) (tf : ℕ → ℂ)
    (jy ju : Nat) (g : ℕ → ℂ) :
    (∀ w ∈ recBand (2*d + W + 1) d,
        w ∈ restWires (2*d + W + 2^d)
          (Ket.wires lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) lkSegKet))
      ∧ restWires (2*d + W + 2^d)
          (Ket.wires lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) lkSegKet)
        = recBand (2*d + W + 1) d := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  refine ⟨?_, lkSeg_restWires_generic d W sl ss tf jy ju g⟩
  have h := lkSeg_recBand_subset_restWires_at_segCtxAtGen d W 0 d (2*d) 1 sl ss (2*d + W) 0 0
    (2*d + W + 1) (2*d + W + 2^d) tf jy ju g (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [segCtxAtGen_is_segCtxAtG] at h
  exact h

/-! ## §5 ⚠⚠ THE CONTROL THAT JUSTIFIES THE WEAKENING — A **GAPPED** LAYOUT

`d = 1`, `W = 2`, `addrBase = 0`, `ancBase = 1`, `posBase = 2`, **`posStride = 2`**,
`ctlW = 6`, `cb = 7`, `dim = 8`.  Every separation hypothesis holds:
`0 + 1 ≤ 1`, `1 + 1 ≤ 2`, `2 + 2*2 = 6 ≤ 6`, `6 < 7`, `7 + 2 ≤ 8 + 1`.

The `ensures` names `{0}` (addr) ∪ `{2, 4}` (pos — wires `3` and `5` are the GAPS) ∪ `{1}` (anc)
∪ `{6}` (ctl).  So `restWires 8 … = [3, 5, 7]`, while `recBand 7 1 = [7]`. -/

noncomputable def gapCtx : Ctx :=
  segCtxAtGen 1 2 0 1 2 2 2 0 6 0 0 7 8 (fun _ => ((1:Nat):ℂ)) 0 1 (fun _ => 1)

/-- the wires the `ensures` names at the gapped point, computed off the band lemmas of §1 (NOT
    by `decide` on a `noncomputable` normal form). -/
theorem gap_segKet_wires :
    Ket.wires lkDefs 64 gapCtx lkSegKet = [0, 2, 4, 1, 6, 0, 2, 4, 1, 6] := by
  have hk : ∀ (t : Nat),
      Writer.wires lkDefs 64 (gapCtx.withVar "k" ((t : Nat) : ℂ)) SegCohD2Run.postW
        = [0, 2, 4, 1, 6] := by
    intro t
    simp only [SegCohD2Run.postW, SegCohD2Run.wrapW, Writer.wires,
      gen_range_wires (gapCtx.withVar "k" ((t : Nat) : ℂ)) "addrBase" 0 1 rfl rfl,
      gen_range_wires (gapCtx.withVar "k" ((t : Nat) : ℂ)) "ancBase" 1 1 rfl rfl,
      gen_pos_wires (gapCtx.withVar "k" ((t : Nat) : ℂ)) 2 2 2 (by norm_num) rfl rfl rfl,
      gen_ctl_wires (gapCtx.withVar "k" ((t : Nat) : ℂ)) 6 rfl]
    decide
  rw [gen_segKet_wires_unfold gapCtx 1 rfl]
  rw [show (2:Nat) ^ 1 = 2 from rfl]
  rw [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, hk 0, hk 1]
  rfl

theorem gap_restWires : restWires 8 (Ket.wires lkDefs 64 gapCtx lkSegKet) = [3, 5, 7] := by
  rw [gap_segKet_wires]; decide

theorem gap_recBand : recBand 7 1 = [7] := rfl

/-- ★★★★★★★ **THE JUSTIFICATION.**  At `posStride = 2` the INCLUSION holds and the EQUALITY
    fails — so `SegCohSpecSide.lkSeg_restWires_generic` cannot be generalised as it stands, and
    weakening its conclusion to a membership condition is exactly what unlocks the general
    layout.  ⚠ The inclusion is not vacuous here: `recBand 7 1 = [7]` is NON-EMPTY, and the
    rest-set is strictly larger (`[3,5,7]`), which is precisely the two gap wires. -/
theorem inclusion_holds_and_equality_fails_at_posStride_two :
    (∀ w ∈ recBand 7 1, w ∈ restWires 8 (Ket.wires lkDefs 64 gapCtx lkSegKet))
      ∧ restWires 8 (Ket.wires lkDefs 64 gapCtx lkSegKet) ≠ recBand 7 1
      ∧ recBand 7 1 ≠ [] := by
  refine ⟨?_, ?_, by rw [gap_recBand]; simp⟩
  · exact lkSeg_recBand_subset_restWires_at_segCtxAtGen 1 2 0 1 2 2 2 0 6 0 0 7 8
      (fun _ => ((1:Nat):ℂ)) 0 1 (fun _ => 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [gap_restWires, gap_recBand]; decide

/-- ★ …and the two GAP wires are exactly what the equality loses: `3` and `5` are in the
    rest-set and in no record band. -/
theorem the_gap_wires_are_the_difference :
    3 ∈ restWires 8 (Ket.wires lkDefs 64 gapCtx lkSegKet)
      ∧ 5 ∈ restWires 8 (Ket.wires lkDefs 64 gapCtx lkSegKet)
      ∧ 3 ∉ recBand 7 1 ∧ 5 ∉ recBand 7 1 := by
  rw [gap_restWires, gap_recBand]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §6 ★ THE DRIVER HYPOTHESIS IS DISCHARGED BY THE INCLUSION

`ListDriver.satisfiesKetStab_of_branches`'s `hsub` is
`∀ m ∈ bs, ∀ w ∈ m, w ∈ restWires dim (Ket.wires de fuel c kt)` — a MEMBERSHIP condition.  With
`bs := allMasks (recBand cb d)`, `allMasks_sub` reduces it to exactly §3.  This is the shape the
`_of_residual` bridge needs, at a GENERAL layout. -/

theorem driver_hsub_at_a_general_layout (c : Ctx) (d W addrB ancB posB posS ct cb dim : Nat)
    (hd : c.lookupVar "d" = ((d:Nat):ℂ))
    (haddrB : c.lookupVar "addrBase" = ((addrB:Nat):ℂ))
    (hancB : c.lookupVar "ancBase" = ((ancB:Nat):ℂ))
    (hposB : c.lookupVar "posBase" = ((posB:Nat):ℂ))
    (hposS : c.lookupVar "posStride" = ((posS:Nat):ℂ))
    (hW : c.lookupVar "W" = ((W:Nat):ℂ))
    (hct : c.lookupVar "ctlW" = ((ct:Nat):ℂ))
    (hs1 : addrB + d ≤ ancB) (hs2 : ancB + d ≤ posB) (hs3 : posB + posS * W ≤ ct)
    (hs4 : ct < cb) (hs5 : cb + 2 ^ d ≤ dim + 1) :
    ∀ m ∈ allMasks (recBand cb d), ∀ w ∈ m,
      w ∈ restWires dim (Ket.wires lkDefs 64 c lkSegKet) :=
  fun m hm w hw =>
    lkSeg_recBand_subset_restWires c d W addrB ancB posB posS ct cb dim hd haddrB hancB hposB
      hposS hW hct hs1 hs2 hs3 hs4 hs5 w (allMasks_sub _ m hm w hw)

/-! ## §7 ★★★★★★★ THE PAYOFF — THE SPEC-SIDE BRIDGE AT A **GENERAL** LAYOUT

`SegCohAssemble.lkSeg_row_generic_of_residual` turns the residual into the `unaryQROMSegCoh` row.
Its ONLY layout-pinned step is the driver's `hsub`, discharged there by
`rw [lkSeg_restWires_generic …]; exact allMasks_sub _` — i.e. by the EQUALITY.  Replacing that one
line with §6 lifts the whole bridge off the packed layout: below is the same theorem with all
thirteen parameters free and `posStride` ARBITRARY. -/

noncomputable def lkSegResidualGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) (C : BaseCom dim) : Prop :=
  ∀ jy < 2 ^ W, ∀ ju < 2, ∀ g : ℕ → ℂ,
    c_eval C (Assertion.toVec lkDefs 64
          (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g) dim lkSegPre
        * (Assertion.toVec lkDefs 64
            (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
            dim lkSegPre)ᴴ)
      = branchSum dim (allMasks (recBand cb d))
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            (Ket.toVec lkDefs 64
                (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
                dim lkSegKet
              * (Ket.toVec lkDefs 64
                  (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
                  dim lkSegKet)ᴴ))

theorem gen_ybound (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ) :
    toN (SExpr.evalF lkDefs 64
        (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf)
        ((SExpr.lit 2).pow (SExpr.var "W"))) = 2 ^ W := by
  simp only [SExpr.evalF,
    show (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).lookupVar "W"
      = ((W:Nat):ℂ) from rfl]
  exact toN_pow2 W

theorem gen_ubound (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (jy : Nat) :
    toN (SExpr.evalF lkDefs 64
      ((segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf).withVar "y"
        ((jy:Nat):ℂ)) (SExpr.lit 2)) = 2 := by
  simp [SExpr.evalF, toN, toI]

/-- ★★★★★★★ **THE `unaryQROMSegCoh` ROW FROM ITS RESIDUAL, AT AN ARBITRARY SEPARATED LAYOUT —
    `posStride` INCLUDED.**  The generic replacement for
    `SegCohAssemble.lkSeg_row_generic_of_residual`, which is pinned to `segCtxG` (packed,
    `posStride = 1`).  The binder bounds are KEPT, exactly as there. -/
theorem lkSeg_row_at_a_general_layout_of_residual
    (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat) (tf : ℕ → ℂ)
    (hs1 : addrB + d ≤ ancB) (hs2 : ancB + d ≤ posB) (hs3 : posB + posS * W ≤ ct)
    (hs4 : ct < cb) (hs5 : cb + 2 ^ d ≤ dim + 1)
    (C : BaseCom dim)
    (h : lkSegResidualGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf C) :
    specTriple lkSegReq lkDefs 64
      (segCtxGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf) dim C := by
  intro jy hjy ju hju g
  rw [gen_ybound d W addrB ancB posB posS sl ss ct base tOff cb dim tf] at hjy
  rw [gen_ubound d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy] at hju
  have hne : ((2:ℂ) ^ (2 ^ d - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine satisfiesKetStab_of_branches lkDefs 64
    (segCtxAtGen d W addrB ancB posB posS sl ss ct base tOff cb dim tf jy ju g)
    dim lkSegKet (allMasks (recBand cb d)) _ _ ?_ (h jy hjy ju hju g) ?_
  · exact driver_hsub_at_a_general_layout _ d W addrB ancB posB posS ct cb dim
      rfl rfl rfl rfl rfl rfl rfl hs1 hs2 hs3 hs4 hs5
  · rw [allMasks_length, recBand_length]
    have hc : ((2 ^ (2 ^ d - 1) : ℕ) : ℂ) = (2:ℂ) ^ (2 ^ d - 1) := by push_cast; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, mul_inv_cancel₀ hne, one_smul]

/-! ## §8 ⚠⚠ CONTROLS ON §7 — it is the SAME residual and it reproves the SHIPPED row -/

/-- ★ the general residual IS the shipped one at the packed parameters, by `rfl`. -/
theorem lkSegResidualGen_is_lkSegResidualG (d W sl ss : Nat) (tf : ℕ → ℂ)
    (C : BaseCom (2*d + W + 2^d)) :
    lkSegResidualGen d W 0 d (2*d) 1 sl ss (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tf C
      = lkSegResidualG d W sl ss tf C := rfl

/-- ★★★★★★★ **CONTROL — THE GENERAL BRIDGE REPROVES
    `unaryQROMSegCoh_row_generic_at_packed_layout`**, against the REAL lowering
    (`packed_lowering`) and the REAL residual discharge (`lkSegResidualG_holds_packed`).  So §7 is
    not a differently-shaped statement that happens to compile: it subsumes the shipped row. -/
theorem unaryQROMSegCoh_row_via_the_general_bridge (extra : VarEnv) (d W : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  obtain ⟨C, hC, hCe⟩ := packed_lowering extra d W tv
  refine ⟨C, hC, ?_⟩
  have hres : lkSegResidualGen d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1)
      (2*d + W + 2^d) tf C := lkSegResidualG_holds_packed d W tf tv htf hW C hCe
  have hrow := lkSeg_row_at_a_general_layout_of_residual d W 0 d (2*d) 1 W 0 (2*d + W) 0 0
    (2*d + W + 1) (2*d + W + 2^d) tf (by omega) (by omega) (by omega) (by omega) (by omega)
    C hres
  rwa [segCtxGen_is_segCtxG] at hrow

/-! ## §9 ⚠⚠⚠ THE HYPOTHESIS `posBase + posStride*W ≤ ctlW` IS **LOAD-BEARING**, AND
    `unaryQROMSegCoh`'s OWN `requires` DOES NOT SUPPLY IT

★ PINNED ON THE PARSE (`rfl`, so this is the file and not a paraphrase):

* `unaryQROMSegCoh` separates the position band from `ctlW` **POINTWISE** —
  conjunct 8 of 13 is `∀ m < W . ctlW ≠ posAt(posBase, posStride, m)`.  Its only ORDERED bound on
  the position band is conjunct 9, `posBase + posStride*W ≤ dim` — against `dim`, NOT `ctlW`.
* its caller `unaryQROMCoh` DOES supply the ordered form — conjunct 6 of 10 is
  `posBase + posStride*W ≤ ctlW` (and `lookup`'s conjunct 6 is the same).

⚠⚠ **AND THE DIFFERENCE IS NOT COSMETIC.**  At a GAPPED layout the pointwise form lets `ctlW` sit
inside a gap while a LATER position wire overshoots it and lands ON the record band.  §9c is that
layout: every one of the block's thirteen conjuncts holds, and `recBand 6 1 = [6]` where wire `6`
is the `m = 1` POSITION wire.  So the inclusion is **FALSE** there — the extra hypothesis is
necessary, not convenient, and it is discharged at every call site the corpus actually has. -/

/-! ### §9a THE TWO SHAPES, OFF THE PARSE -/

theorem lkSeg_requires_arity : (conjuncts lkSegReq.requires).length = 13 := rfl

theorem lkCoh_requires_arity' : (conjuncts lkCohReq.requires).length = 10 := rfl

/-- ⚠ `unaryQROMSegCoh`'s position/control separation is a POINTWISE `≠`. -/
theorem lkSeg_pos_ctl_separation_is_pointwise :
    (conjuncts lkSegReq.requires)[8]?
      = some (SProp'.allLt "m" (SExpr.var "W")
          (SProp'.cmp CmpOp.ne (SExpr.var "ctlW")
            (SExpr.app "posAt"
              [SExpr.var "posBase", SExpr.var "posStride", SExpr.var "m"]))) := rfl

/-- ⚠ …and its only ORDERED bound on the position band is against `dim`, not `ctlW`. -/
theorem lkSeg_pos_order_bound_is_against_dim :
    (conjuncts lkSegReq.requires)[9]?
      = some (SProp'.cmp CmpOp.le
          (SExpr.add (SExpr.var "posBase")
            (SExpr.mul (SExpr.var "posStride") (SExpr.var "W")))
          (SExpr.var "dim")) := rfl

/-- ★ the CALLER supplies exactly the hypothesis this file needs. -/
theorem lkCoh_supplies_the_ordered_pos_ctl_bound :
    (conjuncts lkCohReq.requires)[6]?
      = some (SProp'.cmp CmpOp.le
          (SExpr.add (SExpr.var "posBase")
            (SExpr.mul (SExpr.var "posStride") (SExpr.var "W")))
          (SExpr.var "ctlW"))
      ∧ (conjuncts lkLookupReq.requires)[6]?
        = some (SProp'.cmp CmpOp.le
            (SExpr.add (SExpr.var "posBase")
              (SExpr.mul (SExpr.var "posStride") (SExpr.var "W")))
            (SExpr.var "ctlW")) := ⟨rfl, rfl⟩

/-! ### §9b THE COUNTEREXAMPLE LAYOUT — `d = 1`, `W = 2`, addr `[0,1)`, anc `[1,2)`,
    pos `{2, 6}` (`posBase = 2`, `posStride = 4`), `ctlW = 3`, `cb = 6`, `dim = 10`, `T ≡ 1`.

⚠ THE THIRTEEN CONJUNCTS, AS ARITHMETIC (a TRANSCRIPTION of the parse pinned in §9a, evaluated at
these numerals — the two SHAPE facts that matter are `rfl`-pinned above, this is the numeric
check that the point is admissible). -/

theorem bad_layout_satisfies_all_thirteen_requires_conjuncts :
    (1 ≤ 2)                                             -- 1 ≤ W
      ∧ (1 ≤ 2)                                         -- 1 ≤ segLen
      ∧ (1 ≤ 4)                                         -- 1 ≤ posStride
      ∧ (∀ k, k < 2 ^ 1 → (1:Nat) < 2 ^ 2)              -- ∀k<2^d. T[…] < 2^W  (T ≡ 1)
      ∧ (∀ m, m < 2 → 2 + 0 * (m / 2) + 4 * (m % 2) = 2 + 4 * m)  -- posSeg = posAt
      ∧ (0 + 1 ≤ 1)                                     -- addrBase + d ≤ ancBase
      ∧ (1 + 1 ≤ 2)                                     -- ancBase + d ≤ posBase
      ∧ (1 + 1 ≤ 3)                                     -- ancBase + d ≤ ctlW
      ∧ (∀ m, m < 2 → (3:Nat) ≠ 2 + 4 * m)              -- ∀m<W. ctlW ≠ posAt(…)
      ∧ (2 + 4 * 2 ≤ 10)                                -- posBase + posStride*W ≤ dim
      ∧ (3 < 10)                                        -- ctlW < dim
      ∧ (3 < 6)                                         -- ctlW < cb
      ∧ (6 + 2 ^ 1 - 1 ≤ 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro m hm; interval_cases m <;> norm_num
  · intro m hm; interval_cases m <;> norm_num

/-- ⚠ …and the ORDERED bound this file assumes FAILS at that very point: `2 + 4*2 = 10 > 3`. -/
theorem bad_layout_violates_the_ordered_pos_ctl_bound : ¬ (2 + 4 * 2 ≤ (3:Nat)) := by norm_num

noncomputable def badCtx : Ctx :=
  segCtxAtGen 1 2 0 1 2 4 2 0 3 0 0 6 10 (fun _ => ((1:Nat):ℂ)) 0 1 (fun _ => 1)

theorem bad_segKet_wires :
    Ket.wires lkDefs 64 badCtx lkSegKet = [0, 2, 6, 1, 3, 0, 2, 6, 1, 3] := by
  have hk : ∀ (t : Nat),
      Writer.wires lkDefs 64 (badCtx.withVar "k" ((t : Nat) : ℂ)) SegCohD2Run.postW
        = [0, 2, 6, 1, 3] := by
    intro t
    simp only [SegCohD2Run.postW, SegCohD2Run.wrapW, Writer.wires,
      gen_range_wires (badCtx.withVar "k" ((t : Nat) : ℂ)) "addrBase" 0 1 rfl rfl,
      gen_range_wires (badCtx.withVar "k" ((t : Nat) : ℂ)) "ancBase" 1 1 rfl rfl,
      gen_pos_wires (badCtx.withVar "k" ((t : Nat) : ℂ)) 2 4 2 (by norm_num) rfl rfl rfl,
      gen_ctl_wires (badCtx.withVar "k" ((t : Nat) : ℂ)) 3 rfl]
    decide
  rw [gen_segKet_wires_unfold badCtx 1 rfl]
  rw [show (2:Nat) ^ 1 = 2 from rfl]
  rw [show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, hk 0, hk 1]
  rfl

/-! ### §9c ⚠⚠⚠ THE REFUTATION -/

/-- ⚠⚠⚠ **THE INCLUSION IS FALSE UNDER THE BLOCK'S OWN `requires` ALONE.**  Record wire `6` IS the
    `m = 1` position wire `posBase + posStride*1 = 2 + 4`; `ctlW = 3` sits in the GAP between the
    two position wires, so the pointwise `ctlW ≠ posAt(…)` is satisfied and separates nothing.
    ⇒ `posBase + posStride*W ≤ ctlW` is NECESSARY in §3/§7, and it is exactly what
    `unaryQROMCoh` and `lookup` supply (§9a). -/
theorem inclusion_is_false_without_the_ordered_pos_ctl_bound :
    restWires 10 (Ket.wires lkDefs 64 badCtx lkSegKet) = [4, 5, 7, 8, 9]
      ∧ recBand 6 1 = [6]
      ∧ ¬ (∀ w ∈ recBand 6 1, w ∈ restWires 10 (Ket.wires lkDefs 64 badCtx lkSegKet)) := by
  have h1 : restWires 10 (Ket.wires lkDefs 64 badCtx lkSegKet) = [4, 5, 7, 8, 9] := by
    rw [bad_segKet_wires]; decide
  refine ⟨h1, rfl, ?_⟩
  intro hall
  have h6 : (6:Nat) ∈ restWires 10 (Ket.wires lkDefs 64 badCtx lkSegKet) :=
    hall 6 (by rw [show recBand 6 1 = [6] from rfl]; exact List.mem_cons_self)
  rw [h1] at h6
  exact absurd h6 (by decide)

#print axioms lookupVar_withVar_ne
#print axioms mem_restWires
#print axioms restWires_congr
#print axioms gen_range_wires
#print axioms gen_ctl_wires
#print axioms gen_pos_wires
#print axioms gen_pos_wires_zero
#print axioms gen_pos_mem_lt
#print axioms gen_wrapW_mem_le_ct
#print axioms gen_segKet_wires_unfold
#print axioms gen_segKet_mem_le_ct
#print axioms lkSeg_recBand_subset_restWires
#print axioms segCtxAtGen_is_segCtxAtG
#print axioms lkSeg_recBand_subset_restWires_at_segCtxAtGen
#print axioms packed_inclusion_agrees_with_the_shipped_equality
#print axioms gap_segKet_wires
#print axioms gap_restWires
#print axioms inclusion_holds_and_equality_fails_at_posStride_two
#print axioms the_gap_wires_are_the_difference
#print axioms driver_hsub_at_a_general_layout
#print axioms gen_ybound
#print axioms gen_ubound
#print axioms lkSeg_row_at_a_general_layout_of_residual
#print axioms lkSegResidualGen_is_lkSegResidualG
#print axioms unaryQROMSegCoh_row_via_the_general_bridge
#print axioms lkSeg_requires_arity
#print axioms lkSeg_pos_ctl_separation_is_pointwise
#print axioms lkSeg_pos_order_bound_is_against_dim
#print axioms lkCoh_supplies_the_ordered_pos_ctl_bound
#print axioms bad_layout_satisfies_all_thirteen_requires_conjuncts
#print axioms bad_segKet_wires
#print axioms inclusion_is_false_without_the_ordered_pos_ctl_bound

end FormalRV.QParamSpec.CorpusLookup.SegCohInclusion
