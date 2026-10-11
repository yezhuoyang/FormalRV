import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.Unlookup

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `cxLaRunwayAt`: lookup, runway add, unlookup

CainXu's lookup-add is GE2021's lookup-add with the lookup output right after the target
register's pieces (`ob = runBase + P·L`) and its runway adder (`qclaRunwayAddC`) needing the
ancilla band `anzBase` clear. Its spec is that text with the control named `ctrlIdx` and every word
read with that band clear. The row is checked on CainXu's own define table, whose `regWidth` is
`pieceCount·(2·pieceLen + 1)`; the words' defines are GE2021's.

**The lookup is the decoded one (`decodedQROMSegCoh`, owner decision 2026-10-11), and this row is
not yet proved over it.** The unary lookup's proof (GE2021's chain `la_chainV` from the rows of
`unaryQROMSegCoh`, the runway adder and `cxUnlookup`) left with the unary gadget. Until the
decoded lookup's rows are proved, the statement of the row is the named hypothesis `LaRunwayRow`
below, and every theorem that rests on it takes it as an explicit argument, up to the top
theorem. What is proved here without it: the requires decoded and re-encoded (`lax_geom`,
`lax_req`), the lowering of the gadget's body from its three calls' lowerings (`lax_lower`), and
the row's marginal action read from the row (`lax_rowAction`). -/

namespace CxLA

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open GEWordContract
open GEFullStatePilot (laM laPreEc laQEc laHI laBindsN laPcE laBuild la_ev laPreEc_valueD
  laQEc_valueD laHI_valueD laPc_valueD la_chainV la_fSum0 la_pos_band la_posInj uqBindsN UQGeom
  uqPreN uqQN unlBinds UNLGeom UNLTable pprM halfLo_new halfHi_new tbar_decode tbar_encode
  readsAt_var bandFrame_setRegN BandFrame BandFrame.comp)
open CxFixup (pfDefs pf_agree pf_closed fcast)
open Matrix

/-! ### CainXu's lookup output: right after the target register's pieces -/

/-- GE2021's lookup-add geometry with the output area at `rb + P·L` -/
abbrev LAGeom (dim W g L P rb w ab anc pl ph ctrl cb : Nat) : Prop :=
  GEFullStatePilot.LAGeom dim W g L P rb (rb + P * L) w ab anc pl ph ctrl cb

abbrev laClrN (P L rb w anc pl ph ctrl z : Nat) : Nat :=
  GEFullStatePilot.laClrN P L (rb + P * L) w anc pl ph ctrl z

abbrev laPreN (P L rb w anc pl ph ctrl cb W z : Nat) : Nat :=
  GEFullStatePilot.laPreN P L (rb + P * L) w anc pl ph ctrl cb W z

abbrev laQN (P L g rb w ab anc pl ph ctrl tOff : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  GEFullStatePilot.laQN P L g rb (rb + P * L) w ab anc pl ph ctrl tOff T z

abbrev laX1 (P L g rb w W ab anc pl ph ctrl tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  GEFullStatePilot.laX1 P L g (rb + P * L) w W ab anc pl ph ctrl tOff cb T z

/-- CainXu's table agrees with GE2021's on the lookup-add words' defines -/
theorem cx_laBuild : DefAgreeOn GEFullStatePilot.newDefs CxFullLeaves.cxNewDefs laBuild := by
  intro nm hnm
  simp only [laBuild, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cx_halfLo (F : Nat) (cc : Ctx) {w : Nat} (hw : cc.lookupVar "w" = (w : ℂ)) :
    SExpr.evalF CxFullLeaves.cxNewDefs (F + 1) cc (.app "halfLo" [.var "w"]) =
      ((w / 2 : Nat) : ℂ) := by
  rw [la_ev _ cx_laBuild _ _ (by simp [CallsWithin, SExpr.appsOf, laBuild]) cc]
  exact halfLo_new F cc hw

theorem cx_halfHi (F : Nat) (cc : Ctx) {w : Nat} (hw : cc.lookupVar "w" = (w : ℂ)) :
    SExpr.evalF CxFullLeaves.cxNewDefs (F + 1) cc (.app "halfHi" [.var "w"]) =
      ((w - w / 2 : Nat) : ℂ) := by
  rw [la_ev _ cx_laBuild _ _ (by simp [CallsWithin, SExpr.appsOf, laBuild]) cc]
  exact halfHi_new F cc hw

/-- a clause over the phase-fixup defines holds alike in both tables -/
theorem cx_pfHolds (fu : Nat) (c : Ctx) (p : SProp') (hp : ∀ x ∈ SProp'.appsOf p, x ∈ pfDefs) :
    SProp'.holds GEFullStatePilot.newDefs fu c p ↔ SProp'.holds CxFullLeaves.cxNewDefs fu c p :=
  holds_defEnv_congr _ _ pfDefs pf_agree pf_closed fu p hp c

/-! ### The spec -/

qparmspec_def sLAx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxLaRunwayAt"

/-- the machine word with the runway adder's ancilla band clear -/
def anzE : SExpr :=
  .app "setReg" [.var "z", .var "anzBase",
    .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"], .lit 0]

/-- the lookup output's base and width, as the source writes them -/
def laObE : SExpr := (SExpr.var "runBase").add (laPcE.mul (.var "pieceLen"))
def laOwE : SExpr := laPcE.mul ((SExpr.var "pieceLen").add (.lit 1))

theorem lax_binders : sLAx.binders = [("α", none)] := rfl
theorem lax_assumes :
    sLAx.assumes = some { ket := fullKet (laPreEc "ctrlIdx" laObE laOwE anzE) } := rfl
theorem lax_ensures :
    sLAx.ensures = some { ket := gapKet (.var "cb") laHI (laQEc "ctrlIdx" laObE laOwE anzE) } :=
  rfl

abbrev laxBinds (dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("w", w), ("W", W), ("bits", bits), ("gSep", g), ("pieceLen", L), ("lg", lg),
    ("addrBase", ab), ("ancBase", anc), ("ppLow", pl), ("ppHigh", ph), ("runBase", rb),
    ("anzBase", anz), ("ctrlIdx", ctrl), ("tOff", tv), ("cb", cb)]

theorem lax_sub {cc : Ctx} {dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat}
    (h : Binds cc (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb)) :
    Binds cc (laBindsN "ctrlIdx" dim w W bits g L ab anc pl ph rb ctrl tv cb) :=
  fun p hp ↦ h p (by
    simp only [laBindsN, laxBinds, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto)

/-- the names the clear-band word reads -/
abbrev anzBinds (bits g L anz : Nat) : List (String × Nat) :=
  [("bits", bits), ("gSep", g), ("pieceLen", L), ("anzBase", anz)]

/-- the clear-band word's value in CainXu's table, at every fuel from `F + 4` on -/
theorem anzE_value (F : Nat) (cc : Ctx) {bits g L anz z : Nat}
    (h : Binds cc (anzBinds bits g L anz))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hg : 0 < g) :
    ∀ fu, F + 4 ≤ fu → SExpr.evalF CxFullLeaves.cxNewDefs fu cc anzE =
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0 : ℂ) := by
  intro fu hfu
  obtain ⟨k, rfl⟩ : ∃ k, fu = k + 3 + 1 := ⟨fu - 4, by omega⟩
  exact setReg_value _ ((cx_laBuild _ (by simp [laBuild])).symm.trans
      GEFullStatePilot.new_setReg_lookup) (k + 3) cc _ _ _ _ z anz _ 0
    (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ (h.get "anzBase" anz))
    (regWidth_value _ CxFullLeaves.new_regWidth_lookup CxFullLeaves.new_pieceCount_lookup
      CxFullLeaves.new_ceilDiv_lookup k cc _ _ _ bits g L
      (valN_var _ _ _ _ _ (h.get "bits" bits)) (valN_var _ _ _ _ _ (h.get "gSep" g))
      (valN_var _ _ _ _ _ (h.get "pieceLen" L)) hg) (valN_lit _ _ _ _)

/-- the lookup output's base and width in CainXu's table -/
theorem laObE_value (F : Nat) (cc : Ctx) {ctrlN : String}
    {dim w W bits g L ab anc pl ph rb ctrl tv cb : Nat}
    (h : Binds cc (laBindsN ctrlN dim w W bits g L ab anc pl ph rb ctrl tv cb)) (hg : 0 < g) :
    SExpr.evalF CxFullLeaves.cxNewDefs (F + 2) cc laObE =
        ((rb + (bits + g - 1) / g * L : Nat) : ℂ) ∧
      SExpr.evalF CxFullLeaves.cxNewDefs (F + 2) cc laOwE =
        (((bits + g - 1) / g * (L + 1) : Nat) : ℂ) :=
  ⟨valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "runBase" rb))
      (valN_mul _ _ _ _ _ _ _ (laPc_valueD _ cx_laBuild F cc h hg)
        (valN_var _ _ _ _ _ (h.get "pieceLen" L))),
    valN_mul _ _ _ _ _ _ _ (laPc_valueD _ cx_laBuild F cc h hg)
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "pieceLen" L)) (valN_lit _ _ _ _))⟩

/-! ### The requires, decoded -/

/-- the runway adder's own layout facts -/
def RunFacts (bits g L lg rb anz ab : Nat) : Prop :=
  0 < bits ∧ 2 < L ∧ 2 ^ lg ≤ L ∧ L < 2 * 2 ^ lg ∧
    rb + (bits + g - 1) / g * (2 * L + 1) ≤ anz ∧ anz + (bits + g - 1) / g * (2 * L + 1) ≤ ab

/-- the decoded lookup's flags and address copies (`2^(w+1) - 1` wires) fit in the runway
adder's ancilla band, which is where the gadget puts them -/
def DecFit (w bits g L : Nat) : Prop := 2 ^ (w + 1) - 1 ≤ (bits + g - 1) / g * (2 * L + 1)

theorem lax_geom (F : Nat) (c : Ctx) {dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds CxFullLeaves.cxNewDefs (F + 4) c sLAx.requires) :
    LAGeom dim W g L ((bits + g - 1) / g) rb w ab anc pl ph ctrl cb ∧
      (∀ a, a < 2 ^ w → T (tv + a) < 2 ^ W) ∧ UNLTable W (w / 2) (w - w / 2) tv T tb ∧
      RunFacts bits g L lg rb anz ab ∧ DecFit w bits g L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hfit, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var CxFullLeaves.cxNewDefs fu c' s x hs
  have hs := lax_sub hc
  have hg := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h2
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 4)
  have vp := valN_pow CxFullLeaves.cxNewDefs (F + 4) c _ _ 2 lg (valN_lit _ _ _ _)
    (v _ _ _ (hc.get "lg" lg) _)
  have rW := regWidth_value CxFullLeaves.cxNewDefs CxFullLeaves.new_regWidth_lookup
    CxFullLeaves.new_pieceCount_lookup CxFullLeaves.new_ceilDiv_lookup (F + 1) c _ _ _ bits g L
    (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have hra1 := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "runBase" rb) _)
    rW) (v _ _ _ (hc.get "anzBase" anz) _) h10
  have hra2 := le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _)
    rW) (v _ _ _ (hc.get "addrBase" ab) _) h11
  have hL2 := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) vL h3
  have e : (bits + g - 1) / g * (2 * L + 1) =
      (bits + g - 1) / g * L + (bits + g - 1) / g * (L + 1) := by ring
  refine ⟨⟨hg, by omega, lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "w" w) _) h4,
    lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "W" W) _) h5,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL h8,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (valN_mul _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (laPc_valueD _ cx_laBuild (F + 2) c hs hg)) h9,
    by omega, by omega,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ancBase" anc) _) h12,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "ancBase" anc) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) h13,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _)
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (cx_halfLo (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ppHigh" ph) _) h14,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (cx_halfHi (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) h15,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) h16,
    le_of_holds _ _ _ _ _ _ _ (laHI_valueD _ cx_laBuild F c hs) (v _ _ _ (hc.get "dim" dim) _)
      h17⟩, ?_,
    tbar_decode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr
      ((cx_pfHolds (F + 4) c _ (by simp [SProp'.appsOf, SExpr.appsOf, GEFullStatePilot.tbarLaw,
        pfDefs])).mpr h19),
    ⟨lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h1, hL2,
      le_of_holds _ _ _ _ _ _ _ vp vL h6,
      lt_of_holds _ _ _ _ _ _ _ vL (valN_mul _ _ _ _ _ 2 _ (valN_lit _ _ _ _) vp) h7, hra1, hra2⟩,
    le_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "w" w) _) (valN_lit _ _ _ _)))
      (valN_lit _ _ _ _) Nat.one_le_two_pow) rW hfit⟩
  intro a ha
  have hca : Binds (c.withVar "a" (a : ℂ))
      (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb) :=
    hc.bind "a" (fun p hp he ↦ (show "a" ∉ ["dim", "w", "W", "bits", "gSep", "pieceLen", "lg",
      "addrBase", "ancBase", "ppLow", "ppHigh", "runBase", "anzBase", "ctrlIdx", "tOff", "cb"]
      by decide) (by rw [← he]; exact List.mem_map_of_mem hp)) (a : ℂ)
  have hwv : toN (SExpr.evalF CxFullLeaves.cxNewDefs (F + 4) c ((SExpr.lit 2).pow (.var "w")))
      = 2 ^ w := valN_toN (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "w" w) _))
  have hx := (h18 a (by rw [hwv]; exact ha)).2
  have hidx : SExpr.evalF CxFullLeaves.cxNewDefs (F + 4) (c.withVar "a" (a : ℂ))
      (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (valN_add _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
      (v _ _ _ (lk_top _ _ _) _))]
    exact harrT _
  exact lt_of_holds _ _ _ _ _ _ _ hidx
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx

/-- the requires, from the layout, the entry bound, the packed table law and the adder's facts -/
theorem lax_req (F : Nat) (c : Ctx) {dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : LAGeom dim W g L ((bits + g - 1) / g) rb w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tv + a) < 2 ^ W) (hT : UNLTable W (w / 2) (w - w / 2) tv T tb)
    (hR : RunFacts bits g L lg rb anz ab) (hfit : DecFit w bits g L) :
    SProp'.holds CxFullLeaves.cxNewDefs (F + 4) c sLAx.requires := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  obtain ⟨hb, h2L, hlo, hhi, hra1, hra2⟩ := hR
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var CxFullLeaves.cxNewDefs fu c' s x hs
  have hs := lax_sub hc
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 4)
  have vp := valN_pow CxFullLeaves.cxNewDefs (F + 4) c _ _ 2 lg (valN_lit _ _ _ _)
    (v _ _ _ (hc.get "lg" lg) _)
  have rW := regWidth_value CxFullLeaves.cxNewDefs CxFullLeaves.new_regWidth_lookup
    CxFullLeaves.new_pieceCount_lookup CxFullLeaves.new_ceilDiv_lookup (F + 1) c _ _ _ bits g L
    (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  refine ⟨holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) hb,
    holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) hg,
    holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) vL h2L,
    holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "w" w) _) hw,
    holds_lt _ _ _ _ _ _ _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "W" W) _) hW,
    holds_le _ _ _ _ _ _ _ vp vL hlo,
    holds_lt _ _ _ _ _ _ _ vL (valN_mul _ _ _ _ _ 2 _ (valN_lit _ _ _ _) vp) hhi,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL hgL,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (valN_mul _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (laPc_valueD _ cx_laBuild (F + 2) c hs hg)) hWP,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "runBase" rb) _) rW)
      (v _ _ _ (hc.get "anzBase" anz) _) hra1,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _) rW)
      (v _ _ _ (hc.get "addrBase" ab) _) hra2,
    holds_le _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "w" w) _) (valN_lit _ _ _ _)))
      (valN_lit _ _ _ _) Nat.one_le_two_pow) rW hfit,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ancBase" anc) _) hab,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "ancBase" anc) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) hap,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _)
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (cx_halfLo (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ppHigh" ph) _) hlh,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (cx_halfHi (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) hhc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) hcc,
    holds_le _ _ _ _ _ _ _ (laHI_valueD _ cx_laBuild F c hs) (v _ _ _ (hc.get "dim" dim) _)
      hcbd, ?_,
    (cx_pfHolds (F + 4) c _ (by simp [SProp'.appsOf, SExpr.appsOf, pfDefs])).mp
      (tbar_encode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
        (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr hT)⟩
  intro a ha
  have hca : Binds (c.withVar "a" (a : ℂ))
      (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb) :=
    hc.bind "a" (fun p hp he ↦ (show "a" ∉ ["dim", "w", "W", "bits", "gSep", "pieceLen", "lg",
      "addrBase", "ancBase", "ppLow", "ppHigh", "runBase", "anzBase", "ctrlIdx", "tOff", "cb"]
      by decide) (by rw [← he]; exact List.mem_map_of_mem hp)) (a : ℂ)
  rw [valN_toN (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (v _ _ _ (hc.get "w" w) _))] at ha
  have hidx : SExpr.evalF CxFullLeaves.cxNewDefs (F + 4) (c.withVar "a" (a : ℂ))
      (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (valN_add _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
      (v _ _ _ (lk_top _ _ _) _))]
    exact harrT _
  exact ⟨holds_le _ _ _ _ _ 0 _ (valN_lit _ _ _ _) hidx (Nat.zero_le _),
    holds_lt _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (v _ _ _ (hca.get "W" W) _)) (hTW a ha)⟩

/-! ### The clear band through the chain -/

section Frames

variable {dim W g L P rb w ab anc pl ph ctrl cb tOff anz : Nat} {T : Nat → Nat}

/-- the lookup leaves the runway adder's band clear -/
theorem lax_fix (G : LAGeom dim W g L P rb w ab anc pl ph ctrl cb)
    (hra : rb + P * (2 * L + 1) ≤ anz) (hab : anz + P * (2 * L + 1) ≤ ab) (z : Nat) :
    setRegN (laX1 P L g rb w W ab anc pl ph ctrl tOff cb T (setRegN z anz (P * (2 * L + 1)) 0))
        anz (P * (2 * L + 1)) 0 =
      laX1 P L g rb w W ab anc pl ph ctrl tOff cb T (setRegN z anz (P * (2 * L + 1)) 0) := by
  have ⟨hg, hL, hw, hW, hgL, hWP, _, _, hab', hap, hlh, hhc, hcc, hcbd⟩ := G
  have := Nat.two_pow_pos (w / 2)
  have := Nat.two_pow_pos (w - w / 2)
  have := Nat.two_pow_pos w
  have e : P * (2 * L + 1) = P * L + P * (L + 1) := by ring
  apply setRegN_zero_self
  intro S hS
  have hq : ∀ i, i < W → anz + S ≠ posWireN (rb + P * L) 1 g (L + 1) i := fun i hi he ↦ by
    have := la_pos_band G hi; omega
  simp (disch := omega) only [laX1, GEFullStatePilot.laX1, uqQN,
    GEFullStatePilot.laPreN, GEFullStatePilot.laClrN, testBit_setRegN_out,
    testBit_posXorN_off _ _ _ _ _ _ _ _ hq, testBit_setRegN_in, Nat.zero_testBit]

end Frames

/-! ### The lowering -/

theorem lax_lower (dim fuel w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat)
    (aenv : ArrEnv) (env venv : VarEnv) (C1 C2 C3 : BaseCom dim)
    (h1 : (elabAt cxGadgets aenv (fuel + 6 * w + 31) env
      (.call "decodedQROMSegCoh" [.lit w, .lit W, .lit ab, .lit anz,
        .lit (rb + (bits + g - 1) / g * L), .lit 1, .lit g, .lit (L + 1), .lit ctrl,
        .lit 0, .lit tv, .lit cb] .idM)).toBaseCom aenv dim venv 0 = some C1)
    (h2 : (elabAt cxGadgets aenv (fuel + 6 * w + 30) env
      (FormalRV.Audit.CainXu2026.HoareRunwayLowering.call bits g L lg rb anz)).toBaseCom aenv dim
        venv 0 = some C2)
    (h3 : (elabAt cxGadgets aenv (fuel + 6 * w + 30) env
      (.call "cxUnlookup" [.lit W, .lit (rb + (bits + g - 1) / g * L), .lit 1,
        .lit g, .lit (L + 1), .lit w, .lit ab, .lit pl, .lit ph,
        .lit tv, .lit (cb + 2 ^ w - 1)] .idM)).toBaseCom aenv dim venv 0 = some C3) :
    (elabAt cxGadgets aenv (fuel + 6 * w + 33) env
      (.call "cxLaRunwayAt" [.lit w, .lit W, .lit bits, .lit g, .lit L, .lit lg,
        .lit ab, .lit anc, .lit pl, .lit ph, .lit rb, .lit anz, .lit ctrl, .lit tv, .lit cb]
        .idM)).toBaseCom aenv dim venv 0 = some (Com.useq C1 (Com.useq C2 C3)) := by
  have he : elabAt cxGadgets aenv (fuel + 6 * w + 33) env
      (.call "cxLaRunwayAt" [.lit w, .lit W, .lit bits, .lit g, .lit L, .lit lg,
        .lit ab, .lit anc, .lit pl, .lit ph, .lit rb, .lit anz, .lit ctrl, .lit tv, .lit cb]
        .idM) =
      .seq (elabAt cxGadgets aenv (fuel + 6 * w + 31) env
        (.call "decodedQROMSegCoh" [.lit w, .lit W, .lit ab, .lit anz,
          .lit (rb + (bits + g - 1) / g * L), .lit 1, .lit g, .lit (L + 1), .lit ctrl,
          .lit 0, .lit tv, .lit cb] .idM))
        (.seq (elabAt cxGadgets aenv (fuel + 6 * w + 30) env
          (FormalRV.Audit.CainXu2026.HoareRunwayLowering.call bits g L lg rb anz))
          (elabAt cxGadgets aenv (fuel + 6 * w + 30) env
            (.call "cxUnlookup" [.lit W, .lit (rb + (bits + g - 1) / g * L), .lit 1,
              .lit g, .lit (L + 1), .lit w, .lit ab, .lit pl, .lit ph,
              .lit tv, .lit (cb + 2 ^ w - 1)] .idM))) := rfl
  rw [he]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h1
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h2 h3)

/-! ### The defines both tables share

CainXu's `regWidth` is its own (`pieceCount·(2·pieceLen + 1)`); every other define the row reads
is GE2021's. -/

def laxDefs : List String :=
  pfDefs ++ ["pieceCount", "ceilDiv", "measLookupAdd", "measQROM", "measUnlookup",
    "measPPRelease", "toffPP", "runwayLookupAdd"]

/-! ### The parsed call and its row

**OPEN OBLIGATION (2026-10-11).** `LaRunwayRow` is the statement that every parsed call of
`cxLaRunwayAt` lowers and meets its row. It was a theorem while the lookup was the unary one. For
the decoded lookup it is to be proved from the rows of `decodedQROMSegCoh` (and of its five
gadgets `decQROMCopies`, `decQROMLevel`, `decQROMWrite`, `decQROMUnlevel`, `decQROMCopiesInv`),
of `qclaRunwayAddC` and of `cxUnlookup`, the last two of which are proved (`runway_parsedCallId`,
`unlx_parsedCall`). It is a hypothesis, not an axiom: `lax_parsedCall` and everything above it
take it as an argument, and it appears in the statement of the top theorem. -/

/-- ★★ **THE OPEN ROW: every parsed call of `cxLaRunwayAt` lowers and meets its row.** -/
def LaRunwayRow : Prop :=
  ∀ (F G dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat) (T tb : Nat → Nat) (c : Ctx),
    Binds c (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb) → ∀ (aenv : ArrEnv),
    (∀ n, arrAt aenv "T" n = T n) →
    aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb) →
    (∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) →
    (∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) → ∀ (eenv venv : List (String × Nat)),
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 6 * w + 33) eenv
        (.call "cxLaRunwayAt" [.lit w, .lit W, .lit bits, .lit g, .lit L, .lit lg,
          .lit ab, .lit anc, .lit pl, .lit ph, .lit rb, .lit anz, .lit ctrl, .lit tv, .lit cb]
          .idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sLAx CxFullLeaves.cxNewDefs (F + 12) c dim C

/-- `cxLaRunwayAt`, the parsed call and its row, under the open row -/
theorem lax_parsedCall (hLA : LaRunwayRow)
    (F G dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb)) (aenv : ArrEnv)
    (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 6 * w + 33) eenv
        (.call "cxLaRunwayAt" [.lit w, .lit W, .lit bits, .lit g, .lit L, .lit lg,
          .lit ab, .lit anc, .lit pl, .lit ph, .lit rb, .lit anz, .lit ctrl, .lit tv, .lit cb]
          .idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sLAx CxFullLeaves.cxNewDefs (F + 12) c dim C :=
  hLA F G dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb T tb c hc aenv hT htb harrT harr eenv
    venv

/-- ★ the `cxLaRunwayAt` row's marginal action, read from the row alone -/
theorem lax_rowAction (F dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (laxBinds dim w W bits g L lg ab anc pl ph rb anz ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : LAGeom dim W g L ((bits + g - 1) / g) rb w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tv + a) < 2 ^ W) (hTab : UNLTable W (w / 2) (w - w / 2) tv T tb)
    (hR : RunFacts bits g L lg rb anz ab) (hfit : DecFit w bits g L)
    (C : BaseCom dim) (hrow : Block sLAx CxFullLeaves.cxNewDefs (F + 12) c dim C) :
    MargAction C (fun z ↦ laPreN ((bits + g - 1) / g) L rb w anc pl ph ctrl cb W
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
      (restWires dim (gapWires dim cb (cb + laM w W)))
      (fun z ↦ setRegN (laQN ((bits + g - 1) / g) L g rb w ab anc pl ph ctrl tv T
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb (cb + laM w W - cb) 0) := by
  have hx := fun g' z ↦ hc.word (by simp) g' z
  exact margAction_of_gapBlock sLAx CxFullLeaves.cxNewDefs (F + 12) dim c C
    (laPreEc "ctrlIdx" laObE laOwE anzE) (.var "cb") laHI (laQEc "ctrlIdx" laObE laOwE anzE)
    (fun z ↦ laPreN ((bits + g - 1) / g) L rb w anc pl ph ctrl cb W
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
    (fun z ↦ laQN ((bits + g - 1) / g) L g rb w ab anc pl ph ctrl tv T
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb (cb + laM w W)
    lax_binders lax_assumes lax_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ fcast (laPreEc_valueD _ cx_laBuild (F + 4) _ (lax_sub (hx g' z))
      (anzE_value F _ ((hx g' z).mono (by simp)) (wordVar c g' z) G.hg)
      (laObE_value (F + 4) _ (lax_sub (hx g' z)) G.hg).1
      (laObE_value (F + 4) _ (lax_sub (hx g' z)) G.hg).2) (by omega))
    (fun g' _ z ↦ fcast (laQEc_valueD _ cx_laBuild (F + 4) _ (lax_sub (hx g' z)) harrT
      (anzE_value F _ ((hx g' z).mono (by simp)) (wordVar c g' z) G.hg)
      (laObE_value (F + 4) _ (lax_sub (hx g' z)) G.hg).1
      (laObE_value (F + 4) _ (lax_sub (hx g' z)) G.hg).2 G.hg) (by omega))
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
    (fun g' _ z ↦ fcast (laHI_valueD _ cx_laBuild (F + 8) _ (lax_sub (hx g' z))) (by omega))
    (fun g' ↦ lax_req (F + 8) _ (hc.amp g') harrT harr G hTW hTab hR hfit) hrow

#verify_clean lax_sub
#verify_clean anzE_value
#verify_clean lax_geom
#verify_clean lax_fix
#verify_clean lax_lower
#verify_clean cx_laBuild
#verify_clean lax_parsedCall
#verify_clean lax_req
#verify_clean lax_rowAction

end CxLA
