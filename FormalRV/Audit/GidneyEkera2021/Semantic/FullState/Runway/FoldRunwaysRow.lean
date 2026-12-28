import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunways

/-!
# The defines and loops of `geFoldRunways` and `geUnfoldRunways`

This module parses `geFoldRunways` and `geUnfoldRunways` (`rwFoldAll`, `rwUnfoldAll`), pins the
source's `rwFoldSum`, `rwFold` and `rwFolded` defines as the parser reads them (`new_rwFold_lookup`
and its companions), and proves each loop's action from its per-runway rows: `fold_loop` over the
fold rows and `unfold_loop`, descending, over the unfold rows.
-/

set_option autoImplicit false

/-! ## `geFoldRunways` / `geUnfoldRunways`: the parsed rows

The source's `rwFold` define, read as a value; each loop's row from its per-runway rows. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def rwFoldAll from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geFoldRunways"
qparmspec_def rwUnfoldAll from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geUnfoldRunways"

/-! ### The defines, as the parser reads them -/

def rwFoldSumBody : SExpr :=
  (SExpr.app "getReg" [.var "z", (SExpr.var "R").add (((SExpr.var "p").add (.lit 1)).mul
      (.var "pieceLen")), (SExpr.var "pieceLen").sub (.var "gSep")]).add
    (.app "getReg" [.var "z", ((SExpr.var "R").add ((SExpr.var "p").mul (.var "pieceLen"))).add
      (.var "gSep"), (SExpr.var "pieceLen").sub (.var "gSep")])

def fsArgs : List SExpr :=
  [.var "gSep", .var "pieceLen", .var "R", .var "z", (SExpr.var "p").sub (.lit 1)]

def rwFoldBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "p") (.lit 0) (.var "z")
    (.app "setReg"
      [.app "setReg"
        [.app "rwFold" [(SExpr.var "p").sub (.lit 1), .var "gSep", .var "pieceLen", .var "R",
            .var "pc", .var "z"],
          (SExpr.var "R").add ((((SExpr.var "p").sub (.lit 1)).add (.lit 1)).mul
            (.var "pieceLen")),
          (SExpr.var "pieceLen").sub (.var "gSep"),
          SExpr.mod (.app "rwFoldSum" fsArgs)
            ((SExpr.lit 2).pow ((SExpr.var "pieceLen").sub (.var "gSep")))],
        ((SExpr.var "R").add ((SExpr.var "pc").mul (.var "pieceLen"))).add
          ((SExpr.var "p").sub (.lit 1)),
        .lit 1,
        SExpr.shr (.app "rwFoldSum" fsArgs) ((SExpr.var "pieceLen").sub (.var "gSep"))])

def rwFoldedBody : SExpr :=
  .app "rwFold" [pieceCountE.sub (.lit 1), .var "gSep", .var "pieceLen", .var "R", pieceCountE,
    .var "z"]

theorem new_rwFoldSum_lookup : newDefs.find? (fun p => p.1 == "rwFoldSum") =
    some ("rwFoldSum", { params := ["gSep", "pieceLen", "R", "z", "p"], body := rwFoldSumBody }) :=
  rfl
theorem new_rwFold_lookup : newDefs.find? (fun p => p.1 == "rwFold") =
    some ("rwFold", { params := ["p", "gSep", "pieceLen", "R", "pc", "z"], body := rwFoldBody }) :=
  rfl
theorem new_rwFolded_lookup : newDefs.find? (fun p => p.1 == "rwFolded") =
    some ("rwFolded", { params := ["bits", "gSep", "pieceLen", "R", "z"], body := rwFoldedBody }) :=
  rfl

/-! ### Values -/

theorem rwFoldSum_value (F : Nat) (c : Ctx) (Ge Le Re Ze Pe : SExpr) (G L R z p : Nat)
    (hGL : G ≤ L)
    (hG : SExpr.evalF newDefs (F + 2) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 2) c Le = (L : ℂ))
    (hR : SExpr.evalF newDefs (F + 2) c Re = (R : ℂ))
    (hz : SExpr.evalF newDefs (F + 2) c Ze = (z : ℂ))
    (hp : SExpr.evalF newDefs (F + 2) c Pe = (p : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "rwFoldSum" [Ge, Le, Re, Ze, Pe]) =
      (fSumN G L R z p : ℂ) := by
  rw [evalF_app_any newDefs (F + 2) c "rwFoldSum" "rwFoldSum" _ _ new_rwFoldSum_lookup]
  simp only [List.map_cons, List.map_nil, hG, hL, hR, hz, hp, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("gSep", (G : ℂ)) :: ("pieceLen", (L : ℂ)) :: ("R", (R : ℂ)) ::
    ("z", (z : ℂ)) :: ("p", (p : ℂ)) :: c.vars }
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  have hw : SExpr.evalF newDefs (F + 1) c' ((SExpr.var "pieceLen").sub (.var "gSep")) =
      ((L - G : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _ (v "pieceLen" L rfl _) (v "gSep" G rfl _) hGL
  unfold rwFoldSumBody fSumN
  exact evalF_add_nat _ _ _ _ _ _ _
    (getReg_value newDefs new_getReg_lookup (F + 1) c' _ _ _ z _ _ (v "z" z rfl _)
      (evalF_add_nat _ _ _ _ _ _ _ (v "R" R rfl _) (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (v "p" p rfl _) (evalF_lit_any _ _ _ _))
        (v "pieceLen" L rfl _))) hw)
    (getReg_value newDefs new_getReg_lookup (F + 1) c' _ _ _ z _ _ (v "z" z rfl _)
      (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (v "R" R rfl _) (evalF_mul_nat _ _ _ _ _ _ _
        (v "p" p rfl _) (v "pieceLen" L rfl _))) (v "gSep" G rfl _)) hw)

/-- the recursive body, with its six parameters bound -/
theorem rwFold_body_value {G L R P z : Nat} (hGL : G ≤ L) : ∀ (n F : Nat) (c : Ctx),
    c.lookupVar "p" = (n : ℂ) → c.lookupVar "gSep" = (G : ℂ) →
    c.lookupVar "pieceLen" = (L : ℂ) → c.lookupVar "R" = (R : ℂ) →
    c.lookupVar "pc" = (P : ℂ) → c.lookupVar "z" = (z : ℂ) →
    SExpr.evalF newDefs (F + 3 * n + 4) c rwFoldBody = (rwFoldN G L R P n z : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro F c hp _ _ _ _ hz
    unfold rwFoldBody
    exact valN_iteCmp_eq newDefs _ c _ _ _ _ 0 0 _ (valN_var _ _ _ _ _ hp) (evalF_lit_any _ _ _ _)
      (fun _ ↦ valN_var _ _ _ _ _ hz) (fun h ↦ absurd rfl h)
  | succ n ih =>
    intro F c hp hG hL hR hP hz
    have v := fun (s : String) (x : Nat) (h : c.lookupVar s = (x : ℂ)) (fu : Nat) ↦
      valN_var newDefs fu c s x h
    have hpred : ∀ fu, SExpr.evalF newDefs fu c ((SExpr.var "p").sub (.lit 1)) = (n : ℂ) :=
      fun fu ↦ by
        have := valN_sub newDefs fu c (.var "p") (.lit 1) (n + 1) 1 (v "p" (n + 1) hp fu)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using this
    have hw : ∀ fu, SExpr.evalF newDefs fu c ((SExpr.var "pieceLen").sub (.var "gSep")) =
        ((L - G : Nat) : ℂ) := fun fu ↦
      valN_sub _ _ _ _ _ _ _ (v "pieceLen" L hL fu) (v "gSep" G hG fu) hGL
    have hS : ∀ F', SExpr.evalF newDefs (F' + 3) c (.app "rwFoldSum" fsArgs) =
        (fSumN G L R z n : ℂ) := fun F' ↦
      rwFoldSum_value F' c _ _ _ _ _ G L R z n hGL (v "gSep" G hG _) (v "pieceLen" L hL _)
        (v "R" R hR _) (v "z" z hz _) (hpred _)
    -- the recursive call, one parameter frame down
    have hrec : SExpr.evalF newDefs (F + 3 * n + 5) c
        (.app "rwFold" [(SExpr.var "p").sub (.lit 1), .var "gSep", .var "pieceLen", .var "R",
          .var "pc", .var "z"]) = (rwFoldN G L R P n z : ℂ) := by
      rw [evalF_app_any newDefs (F + 3 * n + 4) c "rwFold" "rwFold" _ _ new_rwFold_lookup]
      simp only [List.map_cons, List.map_nil, hpred, v "gSep" G hG, v "pieceLen" L hL,
        v "R" R hR, v "pc" P hP, v "z" z hz, List.zip_cons_cons, List.zip_nil_right,
        List.cons_append, List.nil_append]
      exact ih F _ rfl rfl rfl rfl rfl rfl
    have hsum := hS (F + 3 * n + 2)
    unfold rwFoldBody
    refine valN_iteCmp_eq newDefs _ c _ _ _ _ (n + 1) 0 _ (v "p" (n + 1) hp _)
      (evalF_lit_any _ _ _ _) (fun h ↦ absurd h (by omega)) (fun _ ↦ ?_)
    rw [show F + 3 * (n + 1) + 4 = (F + 3 * n + 6) + 1 by ring]
    rw [rwFoldN]
    refine setReg_value newDefs new_setReg_lookup (F + 3 * n + 6) c _ _ _ _ _ _ 1 _
      (setReg_value newDefs new_setReg_lookup (F + 3 * n + 5) c _ _ _ _ _ _ (L - G) _ hrec
        (evalF_add_nat _ _ _ _ _ _ _ (v "R" R hR _) (evalF_mul_nat _ _ _ _ _ _ _
          (evalF_add_nat _ _ _ _ _ _ _ (hpred _) (evalF_lit_any _ _ _ _)) (v "pieceLen" L hL _)))
        (hw _)
        (valN_mod _ _ _ _ _ _ _ (by rw [show F + 3 * n + 5 = F + 3 * n + 2 + 3 by ring]; exact hsum)
          (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (hw _)) (Nat.two_pow_pos _)))
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (v "R" R hR _) (evalF_mul_nat _ _ _ _ _ _ _
        (v "pc" P hP _) (v "pieceLen" L hL _))) (hpred _))
      (evalF_lit_any _ _ _ _) ?_
    rw [Nat.shiftRight_eq_div_pow]
    exact valN_shr _ _ _ _ _ _ _ (hS (F + 3 * n + 3)) (hw _)

/-- `rwFolded` of the register at `R` -/
theorem rwFolded_value (F : Nat) (c : Ctx) (Be Ge Le Re Ze : SExpr) (bits G L R z : Nat)
    (hb : 0 < bits) (hg : 0 < G) (hGL : G ≤ L)
    (hB : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 6) c Be = (bits : ℂ))
    (hG : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 6) c Ge = (G : ℂ))
    (hL : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 6) c Le = (L : ℂ))
    (hR : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 6) c Re = (R : ℂ))
    (hz : SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 6) c Ze = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 7) c
      (.app "rwFolded" [Be, Ge, Le, Re, Ze]) =
      (rwFoldN G L R ((bits + G - 1) / G) ((bits + G - 1) / G - 1) z : ℂ) := by
  have hP1 : 1 ≤ (bits + G - 1) / G := Nat.div_pos (by omega) hg
  set P := (bits + G - 1) / G with hP
  rw [evalF_app_any newDefs (F + 3 * (P - 1) + 6) c "rwFolded" "rwFolded" _ _ new_rwFolded_lookup]
  simp only [List.map_cons, List.map_nil, hB, hG, hL, hR, hz, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) ::
    ("pieceLen", (L : ℂ)) :: ("R", (R : ℂ)) :: ("z", (z : ℂ)) :: c.vars }
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x h
  have hpc : ∀ F', SExpr.evalF newDefs (F' + 2) c' pieceCountE = (P : ℂ) := fun F' ↦
    pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F' c' _ _ bits G
      (v "bits" bits rfl _) (v "gSep" G rfl _) hg
  have hpc5 : SExpr.evalF newDefs (F + 3 * (P - 1) + 5) c' pieceCountE = (P : ℂ) :=
    hpc (F + 3 * (P - 1) + 3)
  have h1 : SExpr.evalF newDefs (F + 3 * (P - 1) + 5) c' (pieceCountE.sub (.lit 1)) =
      ((P - 1 : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _ hpc5 (evalF_lit_any _ _ _ _) hP1
  unfold rwFoldedBody
  rw [show F + 3 * (P - 1) + 6 = (F + 3 * (P - 1) + 5) + 1 by ring,
    evalF_app_any newDefs (F + 3 * (P - 1) + 5) c' "rwFold" "rwFold" _ _ new_rwFold_lookup]
  simp only [List.map_cons, List.map_nil, h1, hpc5, v "gSep" G rfl, v "pieceLen" L rfl,
    v "R" R rfl, v "z" z rfl, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
    List.nil_append]
  rw [show F + 3 * (P - 1) + 5 = (F + 1) + 3 * (P - 1) + 4 by ring]
  exact rwFold_body_value hGL (P - 1) (F + 1) _ rfl rfl rfl rfl rfl rfl

/-! ### The loops -/

theorem clrFoldN_lt {dim P G L R ob z : Nat} (Gm : RwGeom dim P G L R ob) (hz : z < 2 ^ dim) :
    clrFoldN G L P R ob z < 2 ^ dim := by
  have := Gm.hfit; have := Gm.hro
  have : P * (L + 1) = P * L + P := by ring
  unfold clrFoldN; exact setRegN_lt (setRegN_lt hz (by omega)) (by omega)

theorem rwFoldN_lt {dim P G L R ob : Nat} (Gm : RwGeom dim P G L R ob) {z : Nat}
    (hz : z < 2 ^ dim) : ∀ k, k + 1 ≤ P → rwFoldN G L R P k z < 2 ^ dim := by
  have hG := Gm.hG; have hGL := Gm.hGL; have hfit := Gm.hfit; have hro := Gm.hro
  have hw : P * (L + 1) = P * L + P := by ring
  intro k
  induction k with
  | zero => intro _; exact hz
  | succ k ih =>
    intro hk
    have e1 : (k + 1) * L + L ≤ P * L := by
      have := Nat.mul_le_mul_right L (show k + 2 ≤ P by omega)
      rw [show (k + 2) * L = (k + 1) * L + L by ring] at this; exact this
    exact setRegN_lt (setRegN_lt (ih (by omega)) (by omega)) (by omega)

/-- the cleared register's carry cell `k` is clear -/
theorem clr_carry {dim P G L R ob : Nat} (Gm : RwGeom dim P G L R ob) {k : Nat} (hk : k < P)
    (z : Nat) : getRegN (clrFoldN G L P R ob z) (R + P * L + k) 1 = 0 := by
  have hro := Gm.hro
  have : P * (L + 1) = P * L + P := by ring
  unfold clrFoldN
  rw [getRegN_setRegN_off (Or.inl (by omega))]
  exact getRegN_setRegN_zero_sub ⟨by omega, by omega⟩

/-- the cleared register's fold scratch is clear -/
theorem clr_scratch {G L P R ob : Nat} (z : Nat) :
    getRegN (clrFoldN G L P R ob z) ob (L - G + 2) = 0 := by
  unfold clrFoldN
  exact getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩

/-- the fold loop over the per-runway fold rows -/
theorem fold_loop {dim P G L R ob : Nat} (Gm : RwGeom dim P G L R ob) (Cm : Nat → BaseCom dim)
    (hcells : ∀ k, k + 1 < P →
      PairAction (Cm k) (fun w ↦ foldZ0N (L - G) (R + P * L + k) ob w)
        (fun w ↦ word dim (foldOutN (L - G) (R + k * L + G) (R + (k + 1) * L)
          (R + P * L + k) ob w))) :
    PairAction ((List.range (P - 1)).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
      (fun z ↦ clrFoldN G L P R ob z)
      (fun z ↦ word dim (rwFoldN G L R P (P - 1) (clrFoldN G L P R ob z))) :=
  PairAction.rangeSeq Cm (fun k z ↦ rwFoldN G L R P k (clrFoldN G L P R ob z)) (P - 1)
    (fun k hk ↦ by
      have hk' : k + 1 < P := by omega
      have hs := fun z ↦ fold_step Gm hk' (clrFoldN G L P R ob z) (clr_carry Gm (by omega) z)
        (clr_scratch z)
      exact (((hcells k hk').precomp (fun z ↦ rwFoldN G L R P k (clrFoldN G L P R ob z))
        (fun z hz ↦ rwFoldN_lt Gm (clrFoldN_lt Gm hz) k (by omega))).congr_inp
          (fun z _ ↦ (hs z).1)).congr (fun z _ ↦ by rw [(hs z).2]))

/-- the unfold loop, descending, over the per-runway unfold rows -/
theorem unfold_loop {dim P G L R ob : Nat} (Gm : RwGeom dim P G L R ob)
    (Cm : Nat → BaseCom dim)
    (hcells : ∀ k, k + 1 < P →
      PairAction (Cm k) (fun w ↦ setRegN w ob (L - G + 2) 0)
        (fun w ↦ word dim (unfoldOutN (L - G) (R + k * L + G) (R + (k + 1) * L)
          (R + P * L + k) ob w))) :
    PairAction ((List.range (P - 1)).reverse.foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
      (fun z ↦ rwFoldN G L R P (P - 1) (clrFoldN G L P R ob z))
      (fun z ↦ word dim (clrFoldN G L P R ob z)) :=
  PairAction.rangeSeqDown Cm (fun k z ↦ rwFoldN G L R P k (clrFoldN G L P R ob z))
    (fun z ↦ rwFoldN G L R P (P - 1) (clrFoldN G L P R ob z)) (P - 1) Com.cskip
    (fun _ _ _ _ ↦ rfl)
    (fun k hk ↦ by
      have hk' : k + 1 < P := by omega
      have hG := Gm.hG; have hGL := Gm.hGL; have hL2 := Gm.hL2; have hro := Gm.hro
      have hP1 : P * (L + 1) = P * L + P := by ring
      have FG := fold_geom_at Gm hk'
      have hs := fun z ↦ fold_step Gm hk' (clrFoldN G L P R ob z) (clr_carry Gm (by omega) z)
        (clr_scratch z)
      have hwork : ∀ z, setRegN (rwFoldN G L R P (k + 1) (clrFoldN G L P R ob z)) ob
          (L - G + 2) 0 = rwFoldN G L R P (k + 1) (clrFoldN G L P R ob z) := fun z ↦ by
        apply setRegN_eq_self
        rw [rwFoldN_off (clrFoldN G L P R ob z) (k + 1) (fun j hj ↦ ⟨Or.inr (by
            have := Nat.mul_le_mul_right L (show j + 2 ≤ P by omega)
            have : (j + 2) * L = (j + 1) * L + L := by ring
            omega), Or.inr (by omega)⟩),
          clr_scratch z, Nat.zero_mod]
      exact (((hcells k hk').precomp (fun z ↦ rwFoldN G L R P (k + 1) (clrFoldN G L P R ob z))
        (fun z hz ↦ rwFoldN_lt Gm (clrFoldN_lt Gm hz) (k + 1) (by omega))).congr_inp
          (fun z _ ↦ hwork z)).congr (fun z _ ↦ by
            rw [← (hs z).2, unfold_fold FG _ (hs z).1]))

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rwFold_body_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rwFolded_value
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.fold_loop
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.unfold_loop
