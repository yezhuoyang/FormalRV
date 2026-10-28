import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.Unlookup

/-!
# The parsed row of `ge2021Unlookup`

This module states the row of `ge2021Unlookup`. It reads the table defines through the source's own
evaluation lemmas (`halfLo_new`, `halfHi_new`), proves the packed table law both ways (`tbarLaw`,
`tbar_decode`, `tbar_encode`), defines the row's words (`unlPreE`, `unlQE`, `unlHI`) and decodes the
`requires` into the geometry and table law (`unl_geom`). From the five calls' row actions (`UnlRows`) it
proves the α-row (`unl_blockA`) and the row's marginal action (`unl_rowAction`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `ge2021Unlookup`: the row, the parsed call and its action -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn evalF_defEnv_congr
  holds_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets geDefs posOf tripOff ppSpecBody
  ge_ppSpec_lookup)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (ge_bit_lookup)
open GEWordContract
open Matrix

/-! #### The table defines, read through the source's own evaluation lemmas -/

def unlNames : List String := ["halfLo", "halfHi", "gePhaseWord", "gePhaseCoeff", "bit", "ppSpec"]

def geCoeffBody : SExpr :=
  .mod (.sum "a" (.pow (.lit 2) (.var "w"))
    (.mul (.app "bit" [.idx "T" (.add (.var "tOff") (.var "a")), .var "i"])
      (.app "ppSpec" [.var "w", .var "s", .var "a"]))) (.lit 2)

def geWordBody : SExpr :=
  .sum "hi" (.pow (.lit 2) (.app "halfHi" [.var "w"]))
    (.mul (.app "gePhaseCoeff" [.var "w", .var "tOff", .var "i",
      .add (.var "lo") (.mul (.pow (.lit 2) (.app "halfLo" [.var "w"])) (.var "hi"))])
      (.pow (.lit 2) (.var "hi")))

theorem ge_halfLo_lookup : geDefs.find? (fun p => p.1 == "halfLo") =
    some ("halfLo", { params := ["w"], body := .fdiv (.var "w") (.lit 2) }) := rfl

theorem ge_halfHi_lookup : geDefs.find? (fun p => p.1 == "halfHi") =
    some ("halfHi", { params := ["w"], body := .sub (.var "w") (.fdiv (.var "w") (.lit 2)) }) :=
  rfl

theorem ge_coeff_lookup : geDefs.find? (fun p => p.1 == "gePhaseCoeff") =
    some ("gePhaseCoeff", { params := ["w", "tOff", "i", "s"], body := geCoeffBody }) := rfl

theorem ge_word_lookup : geDefs.find? (fun p => p.1 == "gePhaseWord") =
    some ("gePhaseWord", { params := ["w", "tOff", "i", "lo"], body := geWordBody }) := rfl

theorem unl_agree : DefAgreeOn geDefs newDefs unlNames := by
  intro nm hnm
  simp only [unlNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem unl_closed : DefClosedOn geDefs unlNames := by
  intro nm hnm d hd x hx
  simp only [unlNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ge_halfLo_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]
  · rw [ge_halfHi_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]
  · rw [ge_word_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geWordBody, unlNames]
  · rw [ge_coeff_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, geCoeffBody, unlNames]
  · rw [ge_bit_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, unlNames]
  · rw [ge_ppSpec_lookup] at hd; cases hd; revert x
    simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, ppSpecBody, unlNames]

theorem unl_transfer (F : Nat) (cc : Ctx) (e : SExpr)
    (he : ∀ nm ∈ FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf e, nm ∈ unlNames) :
    SExpr.evalF newDefs F cc e = SExpr.evalF geDefs F cc e :=
  (evalF_defEnv_congr geDefs newDefs unlNames unl_agree unl_closed F e he cc).symm

theorem appsOf_var (s : String) :
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf (.var s) = [] := by
  simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]

theorem appsOf_add2 (a b : String) :
    FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf ((SExpr.var a).add (.var b)) = [] := by
  simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf]

/-- `halfLo` at any argument expression that calls no define -/
theorem halfLo_newA (F : Nat) (cc : Ctx) (A : SExpr) {w : Nat}
    (hs : FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf A =
      [])
    (hA : SExpr.evalF geDefs F cc A = (w : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc (.app "halfLo" [A]) = ((w / 2 : Nat) : ℂ) := by
  rw [unl_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, hs,
    unlNames])]
  exact FormalRV.Audit.GidneyEkera2021.ResourceProof.halfLo_value F cc _ w hA

theorem halfHi_newA (F : Nat) (cc : Ctx) (A : SExpr) {w : Nat}
    (hs : FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf A =
      [])
    (hA : SExpr.evalF geDefs F cc A = (w : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc (.app "halfHi" [A]) = ((w - w / 2 : Nat) : ℂ) := by
  rw [unl_transfer _ _ _ (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, hs,
    unlNames])]
  exact FormalRV.Audit.GidneyEkera2021.ResourceProof.halfHi_value F cc _ w hA

theorem halfLo_new (F : Nat) (cc : Ctx) {w : Nat} (hw : cc.lookupVar "w" = (w : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc (.app "halfLo" [.var "w"]) = ((w / 2 : Nat) : ℂ) :=
  halfLo_newA F cc _ (appsOf_var "w") (valN_var _ _ _ _ _ hw)

theorem halfHi_new (F : Nat) (cc : Ctx) {w : Nat} (hw : cc.lookupVar "w" = (w : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc (.app "halfHi" [.var "w"]) = ((w - w / 2 : Nat) : ℂ) :=
  halfHi_newA F cc _ (appsOf_var "w") (valN_var _ _ _ _ _ hw)

/-- a release's record count at any width expression -/
theorem pprMh_value (fu : Nat) (cc : Ctx) (H : SExpr) (k : Nat)
    (hH : SExpr.evalF newDefs fu cc H = (k : ℂ)) :
    SExpr.evalF newDefs fu cc ((((SExpr.lit 2).pow H).sub H).sub (.lit 1)) = (pprM k : ℂ) :=
  valN_sub _ _ _ _ _ (2 ^ k - k) 1
    (valN_sub _ _ _ _ _ (2 ^ k) k (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) hH) hH
      (Nat.lt_two_pow_self).le)
    (evalF_lit_any _ _ _ _) (by have := (Nat.lt_two_pow_self (n := k)); omega)

/-! #### The packed table law, both ways -/

/-- the parsed packed-table conjunct, at the width expression `A` and offset expression `O` -/
def tbarLaw (A O : SExpr) : SProp' :=
  .allLt "i" (.var "W") (.allLt "lo" ((SExpr.lit 2).pow (.app "halfLo" [A]))
    (.cmp .eq (.idx "Tbar" (((O.mul ((SExpr.var "W").mul ((SExpr.lit 2).pow
        (.app "halfLo" [A])))).add ((SExpr.var "i").mul ((SExpr.lit 2).pow
          (.app "halfLo" [A])))).add (.var "lo")))
      (.app "gePhaseWord" [A, O, .var "i", .var "lo"])))

def tbarLawE : SProp' := tbarLaw (.var "w") (.var "tOff")

/-- `A` calls no define and reads `w` under the conjunct's two binders -/
def ReadsAt (c : Ctx) (A : SExpr) (w : Nat) : Prop :=
  FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf A = [] ∧ ∀ (de : DefEnv) (fu i lo : Nat),
    SExpr.evalF de fu (c.withVar "i" (i : ℂ)) A = (w : ℂ) ∧
      SExpr.evalF de fu ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) A = (w : ℂ)

theorem readsAt_var {c : Ctx} {v : String} {w : Nat} (hw : c.lookupVar v = (w : ℂ))
    (hvi : "i" ≠ v) (hvl : "lo" ≠ v) : ReadsAt c (.var v) w :=
  ⟨appsOf_var v, fun _ _ _ _ ↦ ⟨valN_var _ _ _ _ _ (lk_ne _ hvi hw),
    valN_var _ _ _ _ _ (lk_ne _ hvl (lk_ne _ hvi hw))⟩⟩

theorem readsAt_add {c : Ctx} {a b : String} {x y : Nat} (ha : c.lookupVar a = (x : ℂ))
    (hb : c.lookupVar b = (y : ℂ)) (hai : "i" ≠ a) (hal : "lo" ≠ a) (hbi : "i" ≠ b)
    (hbl : "lo" ≠ b) : ReadsAt c ((SExpr.var a).add (.var b)) (x + y) :=
  ⟨appsOf_add2 a b, fun _ _ _ _ ↦ ⟨evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ hai ha))
      (valN_var _ _ _ _ _ (lk_ne _ hbi hb)),
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (lk_ne _ hal (lk_ne _ hai ha)))
      (valN_var _ _ _ _ _ (lk_ne _ hbl (lk_ne _ hbi hb)))⟩⟩

theorem tbar_ctx {c : Ctx} {A O : SExpr} {W w tv i lo : Nat}
    (hW : c.lookupVar "W" = (W : ℂ)) (hA : ReadsAt c A w) (hO : ReadsAt c O tv) (F : Nat) :
    SExpr.evalF geDefs (F + 3) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) A = (w : ℂ) ∧
      SExpr.evalF geDefs (F + 3) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) O = (tv : ℂ) ∧
      SExpr.evalF geDefs (F + 3) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) (.var "i") =
        (i : ℂ) ∧
      SExpr.evalF geDefs (F + 3) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) (.var "lo") =
        (lo : ℂ) ∧
      SExpr.evalF geDefs (F + 4) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ))
        (((O.mul ((SExpr.var "W").mul ((SExpr.lit 2).pow
          (.app "halfLo" [A])))).add ((SExpr.var "i").mul ((SExpr.lit 2).pow
            (.app "halfLo" [A])))).add (.var "lo")) =
        ((tripOff W (w / 2) tv i + lo : Nat) : ℂ) := by
  have vg := fun (s : String) (x : Nat)
      (hs : ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)).lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var geDefs fu ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)) s x hs
  have hW' := lk_ne (v := "lo") (lo : ℂ) (by decide)
    (lk_ne (c := c) (v := "i") (i : ℂ) (by decide) hW)
  have hiv : ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ)).lookupVar "i" = (i : ℂ) :=
    lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
  have hL : SExpr.evalF geDefs (F + 4) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ))
      ((SExpr.lit 2).pow (.app "halfLo" [A])) = ((2 ^ (w / 2) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (FormalRV.Audit.GidneyEkera2021.ResourceProof.halfLo_value (F + 3) _ _ w
        (hA.2 _ _ i lo).2)
  exact ⟨(hA.2 _ _ i lo).2, (hO.2 _ _ i lo).2, vg _ _ hiv _, vg _ _ (lookupVar_withVar_shadows _ _ _) _,
    evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (hO.2 _ _ i lo).2 (evalF_mul_nat _ _ _ _ _ _ _ (vg _ _ hW' _) hL))
      (evalF_mul_nat _ _ _ _ _ _ _ (vg _ _ hiv _) hL)) (vg _ _ (lookupVar_withVar_shadows _ _ _) _)⟩

theorem tbar_bounds {c : Ctx} {A : SExpr} {W w : Nat} (hW : c.lookupVar "W" = (W : ℂ))
    (hA : ReadsAt c A w) (F i : Nat) :
    toN (SExpr.evalF newDefs (F + 4) c (.var "W")) = W ∧
      toN (SExpr.evalF newDefs (F + 4) (c.withVar "i" (i : ℂ))
        ((SExpr.lit 2).pow (.app "halfLo" [A]))) = 2 ^ (w / 2) :=
  ⟨valN_toN (valN_var _ _ _ _ _ hW), valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    (halfLo_newA (F + 3) _ A hA.1 (hA.2 _ _ i 0).1))⟩

/-- the parsed packed-table conjunct gives the table law -/
theorem tbar_decode (F : Nat) (c : Ctx) {A O : SExpr} {W w tv : Nat} {T tb : Nat → Nat}
    (hW : c.lookupVar "W" = (W : ℂ)) (hA : ReadsAt c A w) (hO : ReadsAt c O tv)
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (h : SProp'.holds newDefs (F + 4) c (tbarLaw A O)) :
    UNLTable W (w / 2) (w - w / 2) tv T tb := by
  intro i hi lo hlo
  have hb := tbar_bounds hW hA F i
  have hg := h i (by rw [hb.1]; exact hi) lo (by rw [hb.2]; exact hlo)
  have hg' := (holds_defEnv_congr geDefs newDefs unlNames unl_agree unl_closed (F + 4) _
    (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SProp'.appsOf,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, hA.1, hO.1, unlNames]) _).mpr hg
  obtain ⟨h1, h2, h3, h4, ho⟩ := tbar_ctx (i := i) (lo := lo) hW hA hO F
  exact FormalRV.Audit.GidneyEkera2021.HoarePhaseTableSource.word_eq_of_source_equality F _ _
    A O (.var "i") (.var "lo") _ w tv i lo T tb ho h1 h2 h3 h4
    (fun a _ ↦ harrT (tv + a)) (harr _) hg'

/-- the table law gives the parsed packed-table conjunct -/
theorem tbar_encode (F : Nat) (c : Ctx) {A O : SExpr} {W w tv : Nat} {T tb : Nat → Nat}
    (hW : c.lookupVar "W" = (W : ℂ)) (hA : ReadsAt c A w) (hO : ReadsAt c O tv)
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hT : UNLTable W (w / 2) (w - w / 2) tv T tb) :
    SProp'.holds newDefs (F + 4) c (tbarLaw A O) := by
  intro i hi lo hlo
  have hb := tbar_bounds hW hA F i
  rw [hb.1] at hi
  rw [hb.2] at hlo
  refine (holds_defEnv_congr geDefs newDefs unlNames unl_agree unl_closed (F + 4) _
    (by simp [FormalRV.QParamSpec.QParamSpec.DefCongr.SProp'.appsOf,
      FormalRV.QParamSpec.QParamSpec.DefCongr.SExpr.appsOf, hA.1, hO.1, unlNames]) _).mp ?_
  obtain ⟨h1, h2, h3, h4, ho⟩ := tbar_ctx (i := i) (lo := lo) hW hA hO F
  have hidx : SExpr.evalF geDefs (F + 4) ((c.withVar "i" (i : ℂ)).withVar "lo" (lo : ℂ))
      (.idx "Tbar" (((O.mul ((SExpr.var "W").mul ((SExpr.lit 2).pow
        (.app "halfLo" [A])))).add ((SExpr.var "i").mul ((SExpr.lit 2).pow
          (.app "halfLo" [A])))).add (.var "lo"))) =
      ((tb (tripOff W (w / 2) tv i + lo) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN ho]; exact harr _
  exact holds_eq _ _ _ _ _ _ _ hidx
    (FormalRV.Audit.GidneyEkera2021.HoarePhaseTableSource.word_value F _ A
      O (.var "i") (.var "lo") w tv i lo T h1 h2 h3 h4 (fun a _ ↦ harrT (tv + a)))
    (hT i hi lo hlo)

/-! #### The parsed row -/

def hLoE : SExpr := .app "halfLo" [.var "w"]
def hHiE : SExpr := .app "halfHi" [.var "w"]

def unlME : SExpr :=
  ((SExpr.var "W").add ((((SExpr.lit 2).pow hLoE).sub hLoE).sub (.lit 1))).add
    ((((SExpr.lit 2).pow hHiE).sub hHiE).sub (.lit 1))

def unlPreE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.app "setReg" [.app "setReg" [.var "z", .var "ppLow",
      (SExpr.lit 2).pow hLoE, .lit 0], .var "ppHigh", (SExpr.lit 2).pow hHiE, .lit 0], .var "cb",
      unlME, .lit 0], .var "posBase", .var "posStride", .var "segLen", .var "segStride",
    .idx "T" ((SExpr.var "tOff").add (.app "getReg" [.var "z", .var "addrBase", .var "w"]))]

def unlQE : SExpr :=
  .app "posSet" [.var "W", .app "setReg" [.app "setReg" [.var "z", .var "ppLow",
      (SExpr.lit 2).pow hLoE, .lit 0], .var "ppHigh", (SExpr.lit 2).pow hHiE, .lit 0],
    .var "posBase", .var "posStride", .var "segLen", .var "segStride", .lit 0]

def unlHI : SExpr :=
  (((SExpr.var "cb").add (.var "W")).add ((((SExpr.lit 2).pow hLoE).sub hLoE).sub (.lit 1))).add
    ((((SExpr.lit 2).pow hHiE).sub hHiE).sub (.lit 1))

/-- the row at one record index: its α binder alone -/
def unlA : SpecBlock := { newUNL with binders := [("α", none)] }

theorem unl_binders : newUNL.binders = [("i", some (.var "W")), ("α", none)] := rfl
theorem unlA_binders : unlA.binders = [("α", none)] := rfl
theorem unl_assumes : newUNL.assumes = some { ket := fullKet unlPreE } := rfl
theorem unl_ensures : newUNL.ensures = some { ket := gapKet (.var "cb") unlHI unlQE } := rfl

abbrev unlBinds (dim W pb ps sl ss w ab pl ph tv cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("W", W), ("posBase", pb), ("posStride", ps), ("segLen", sl),
    ("segStride", ss), ("w", w), ("addrBase", ab), ("ppLow", pl), ("ppHigh", ph), ("tOff", tv),
    ("cb", cb)]

theorem unlME_value (F : Nat) (cc : Ctx) {dim W pb ps sl ss w ab pl ph tv cb : Nat}
    (h : Binds cc (unlBinds dim W pb ps sl ss w ab pl ph tv cb)) :
    SExpr.evalF newDefs (F + 1) cc unlME = ((W + pprM (w / 2) + pprM (w - w / 2) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (h.get "W" W))
      (pprMh_value _ cc _ _ (halfLo_new F cc (h.get "w" w))))
    (pprMh_value _ cc _ _ (halfHi_new F cc (h.get "w" w)))

theorem unlHI_value (F : Nat) (cc : Ctx) {dim W pb ps sl ss w ab pl ph tv cb : Nat}
    (h : Binds cc (unlBinds dim W pb ps sl ss w ab pl ph tv cb)) :
    SExpr.evalF newDefs (F + 1) cc unlHI =
      ((cb + W + pprM (w / 2) + pprM (w - w / 2) : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (h.get "cb" cb)) (valN_var _ _ _ _ _ (h.get "W" W)))
      (pprMh_value _ cc _ _ (halfLo_new F cc (h.get "w" w))))
    (pprMh_value _ cc _ _ (halfHi_new F cc (h.get "w" w)))

theorem unlPreE_value (F : Nat) (cc : Ctx) {dim W pb ps sl ss w ab pl ph tv cb z : Nat}
    {T : Nat → Nat} (h : Binds cc (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hsl : 0 < sl) :
    SExpr.evalF newDefs (F + 2 * W + 5) cc unlPreE =
      (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  have hT : SExpr.evalF newDefs (F + 2 * W + 4) cc
      (.idx "T" ((SExpr.var "tOff").add (.app "getReg" [.var "z", .var "addrBase", .var "w"]))) =
      ((T (tv + getRegN z ab w) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ (h.get "tOff" tv) _)
      (getReg_value newDefs new_getReg_lookup (F + 2 * W + 3) cc _ _ _ z ab w (v _ _ hz _)
        (v _ _ (h.get "addrBase" ab) _) (v _ _ (h.get "w" w) _)))]
    exact harrT _
  exact posSet_value F cc _ _ _ _ _ _ _ W _ pb ps sl ss _ hsl (v _ _ (h.get "W" W) _)
    (setReg_value newDefs new_setReg_lookup (F + 2 * W + 3) cc _ _ _ _ _ cb _ 0
      (setReg_value newDefs new_setReg_lookup (F + 2 * W + 2) cc _ _ _ _ _ ph (2 ^ (w - w / 2)) 0
        (setReg_value newDefs new_setReg_lookup (F + 2 * W + 1) cc _ _ _ _ z pl (2 ^ (w / 2)) 0
          (v _ _ hz _) (v _ _ (h.get "ppLow" pl) _)
          (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_new (F + 2 * W) cc (h.get "w" w)))
          (evalF_lit_any _ _ _ _))
        (v _ _ (h.get "ppHigh" ph) _)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_new (F + 2 * W + 1) cc (h.get "w" w)))
        (evalF_lit_any _ _ _ _))
      (v _ _ (h.get "cb" cb) _) (unlME_value (F + 2 * W + 2) cc h) (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _) hT

theorem unlQE_value (F : Nat) (cc : Ctx) {dim W pb ps sl ss w ab pl ph tv cb z : Nat}
    (h : Binds cc (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) (hsl : 0 < sl) :
    SExpr.evalF newDefs (F + 2 * W + 5) cc unlQE =
      (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph z : ℂ) := by
  have v := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu cc s x hs
  exact posSet_value F cc _ _ _ _ _ _ _ W _ pb ps sl ss 0 hsl (v _ _ (h.get "W" W) _)
    (setReg_value newDefs new_setReg_lookup (F + 2 * W + 3) cc _ _ _ _ _ ph (2 ^ (w - w / 2)) 0
      (setReg_value newDefs new_setReg_lookup (F + 2 * W + 2) cc _ _ _ _ z pl (2 ^ (w / 2)) 0
        (v _ _ hz _) (v _ _ (h.get "ppLow" pl) _)
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_new (F + 2 * W + 1) cc (h.get "w" w)))
        (evalF_lit_any _ _ _ _))
      (v _ _ (h.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_new (F + 2 * W + 2) cc (h.get "w" w)))
      (evalF_lit_any _ _ _ _))
    (v _ _ (h.get "posBase" pb) _) (v _ _ (h.get "posStride" ps) _)
    (v _ _ (h.get "segLen" sl) _) (v _ _ (h.get "segStride" ss) _) (evalF_lit_any _ _ _ _)

/-! #### The requires, decoded: the geometry and the packed table law -/

theorem unl_geom (F : Nat) (c : Ctx) {dim W pb ps sl ss w ab pl ph tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds newDefs (F + 4) c newUNL.requires) :
    UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb ∧
      UNLTable W (w / 2) (w - w / 2) tv T tb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hsl := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) h3
  have hw1 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _) h2
  have hW : toN (SExpr.evalF newDefs (F + 4) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF newDefs (F + 4) c' (.app "posWire" [.var "posBase", .var "posStride",
        .var "segLen", .var "segStride", .var m]) = (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN (F + 3) c' _ _ _ _ _ pb ps sl ss i hsl
      (v _ _ _ (hc'.get "posBase" pb) _) (v _ _ _ (hc'.get "posStride" ps) _)
      (v _ _ _ (hc'.get "segLen" sl) _) (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      s ∉ ["dim", "W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase", "ppLow",
        "ppHigh", "tOff", "cb"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (unlBinds dim W pb ps sl ss w ab pl ph tv cb) := by
    intro c' s hc' hs x
    exact hc'.bind s (fun p hp he ↦ hs (by rw [← he]; exact List.mem_map_of_mem hp)) x
  have pL : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF newDefs (F + 4) c' ((SExpr.lit 2).pow (.app "halfLo" [.var "w"])) =
        ((2 ^ (w / 2) : Nat) : ℂ) := fun c' hc' ↦
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_new (F + 3) c' (hc'.get "w" w))
  have pH : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF newDefs (F + 4) c' ((SExpr.lit 2).pow (.app "halfHi" [.var "w"])) =
        ((2 ^ (w - w / 2) : Nat) : ℂ) := fun c' hc' ↦
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_new (F + 3) c' (hc'.get "w" w))
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h1,
    by omega, by omega, by omega, hsl,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) h4,
    ?_, ?_, ?_, ?_, ?_,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) h10,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _) (pL c hc))
      (v _ _ _ (hc.get "ppHigh" ph) _) h11,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "dim" dim) _) h12,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "cb" cb) _) h13, ?_,
    le_of_holds _ _ _ _ _ _ _ (unlHI_value (F + 3) c hc) (v _ _ _ (hc.get "dim" dim) _) h15⟩, ?_⟩
  · intro i j hi hj hij
    have hcm := hb _ "u" hc (by decide) (i : ℂ)
    have hcn := hb _ "v" hcm (by decide) (j : ℂ)
    have hm : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "u" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "v" = (j : ℂ) := lookupVar_withVar_shadows _ _ _
    have h := h5 i (by rw [hW]; exact hi) j
      (by rw [valN_toN (v _ _ _ (hcm.get "W" W) _)]; exact hj)
      (holds_ne _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" i hcn hm) (pw _ "v" j hcn hn) h
  · intro m hm S hS
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h6 m (by rw [hW]; exact hm) S (by rw [valN_toN (pL _ hcm)]; exact hS)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppLow" pl) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm S hS
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h7 m (by rw [hW]; exact hm) S (by rw [valN_toN (pH _ hcm)]; exact hS)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppHigh" ph) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm j hj
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    have hcj := hb _ "j" hcm (by decide) (j : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have h := h8 m (by rw [hW]; exact hm) j
      (by rw [valN_toN (v _ _ _ (hcm.get "w" w) _)]; exact hj)
    exact ne_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _)) h
  · intro m hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "dim" dim) _) (h9 m (by rw [hW]; exact hm))
  · intro m hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact lt_of_holds _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (h14 m (by rw [hW]; exact hm))
  · exact tbar_decode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr h16

/-! #### The parsed call and its row -/

/-- the five calls' row actions -/
structure UnlRows (dim W pb ps sl ss w ab pl ph tv cb : Nat) (tb : Nat → Nat)
    (C1 C2 C3 C4 C5 : BaseCom dim) : Prop where
  r1 : PairAction C1 (ppPreN pl (w / 2)) (fun z ↦ word dim (ppPostN ab pl (w / 2) z))
  r2 : PairAction C2 (ppPreN ph (w - w / 2))
    (fun z ↦ word dim (ppPostN (ab + w / 2) ph (w - w / 2) z))
  r3 : MargAction C3 (uppPreN W pb ps sl ss (w / 2) (w - w / 2) pl ph tv cb tb)
    (restWires dim (gapWires dim cb (cb + W)))
    (fun z ↦ setRegN (uppQN W pb ps sl ss z) cb (cb + W - cb) 0)
  r4 : MargAction C4 (pprPreN ab pl (w / 2) (cb + W))
    (restWires dim (gapWires dim (cb + W) (cb + W + pprM (w / 2))))
    (fun z ↦ setRegN (pprQ pl (w / 2) z) (cb + W) (cb + W + pprM (w / 2) - (cb + W)) 0)
  r5 : MargAction C5 (pprPreN (ab + w / 2) ph (w - w / 2) (cb + W + pprM (w / 2)))
    (restWires dim (gapWires dim (cb + W + pprM (w / 2))
      (cb + W + pprM (w / 2) + pprM (w - w / 2))))
    (fun z ↦ setRegN (pprQ ph (w - w / 2) z) (cb + W + pprM (w / 2))
      (cb + W + pprM (w / 2) + pprM (w - w / 2) - (cb + W + pprM (w / 2))) 0)

/-- the α-row of `ge2021Unlookup`, from its five calls' rows -/
theorem unl_blockA (F dim W pb ps sl ss w ab pl ph tv cb : Nat) (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (C1 C2 C3 C4 C5 : BaseCom dim)
    (hr : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb →
      UNLTable W (w / 2) (w - w / 2) tv T tb → UnlRows dim W pb ps sl ss w ab pl ph tv cb tb
        C1 C2 C3 C4 C5) :
    Block unlA newDefs (F + 2 * W + 5) c dim
      (Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5)))) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  by_cases hG : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb ∧
      UNLTable W (w / 2) (w - w / 2) tv T tb
  · obtain ⟨G0, hT⟩ := hG
    have R := hr G0 hT
    exact block_of_gapState unlA newDefs (F + 2 * W + 5) dim c _ unlPreE (.var "cb") unlHI
      unlQE (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
      (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph) cb
      (cb + W + pprM (w / 2) + pprM (w - w / 2)) unlA_binders unl_assumes unl_ensures
      (hc.get "dim" dim) (by omega) G0.hcbd
      (fun g _ z ↦ unlPreE_value F _ (hx g z) harrT (wordVar c g z) G0.hsl)
      (fun g _ z ↦ unlQE_value F _ (hx g z) (wordVar c g z) G0.hsl)
      (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
      (fun g _ z ↦ unlHI_value (F + 2 * W + 4) _ (hx g z))
      (fun g _ ↦ unl_chain G0 hT C1 C2 C3 C4 C5 R.r1 R.r2 R.r3 R.r4 R.r5 g)
  · exact block_of_not_req unlA newDefs (F + 2 * W + 5) dim c _ unlA_binders
      (fun g hr' ↦ hG (unl_geom (F + 2 * W + 1) _ (hc.amp g) harrT harr hr'))

/-- the `ge2021Unlookup` row's marginal action, read from the row alone -/
theorem unl_rowAction (F dim W pb ps sl ss w ab pl ph tv cb : Nat) (T : Nat → Nat) (c : Ctx)
    (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb)
    (hreq : ∀ g, SProp'.holds newDefs (F + 2 * W + 5)
      (ampCtx (c.withVar "i" ((0 : Nat) : ℂ)) g) newUNL.requires)
    (C : BaseCom dim) (hrow : Block newUNL newDefs (F + 2 * W + 5) c dim C) :
    MargAction C (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
      (restWires dim (gapWires dim cb (cb + W + pprM (w / 2) + pprM (w - w / 2))))
      (fun z ↦ setRegN (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph z) cb
        (cb + W + pprM (w / 2) + pprM (w - w / 2) - cb) 0) := by
  have hc0 := hc.bind "i" (by simp) ((0 : Nat) : ℂ)
  have hx := fun g z ↦ hc0.word (by simp) g z
  have hW : toN (SExpr.evalF newDefs (F + 2 * W + 5) c (.var "W")) = W :=
    valN_toN (valN_var _ _ _ _ _ (hc.get "W" W))
  have hrow0 := (block_idx unl_binders).mp hrow 0 (by rw [hW]; exact G.hW)
  exact margAction_of_gapBlock unlA newDefs (F + 2 * W + 5) dim _ C unlPreE (.var "cb") unlHI
    unlQE (unlPreN W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph tv cb T)
    (unlQN W pb ps sl ss (w / 2) (w - w / 2) pl ph) cb
    (cb + W + pprM (w / 2) + pprM (w - w / 2)) unlA_binders unl_assumes unl_ensures
    (hc0.get "dim" dim) (by omega) G.hcbd
    (fun g _ z ↦ unlPreE_value F _ (hx g z) harrT (wordVar _ g z) G.hsl)
    (fun g _ z ↦ unlQE_value F _ (hx g z) (wordVar _ g z) G.hsl)
    (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
    (fun g _ z ↦ unlHI_value (F + 2 * W + 4) _ (hx g z))
    hreq hrow0

#verify_clean unl_geom
#verify_clean unl_blockA
#verify_clean unl_rowAction

end GEFullStatePilot
