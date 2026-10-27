import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunway
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwEnc

/-!
# The source's runway-encoding defines as values

This module pins the runway-encoding defines of the source as the parser reads them (`rwDigit`,
`rwUpper`, `rwPiece`, `rwEnc`; `new_rwDigit_lookup`, `new_rwUpper_lookup`, `new_rwPiece_lookup`,
`new_rwEnc_lookup`) and proves their values on machine words, with the fold lemmas `foldl_dsum` and
`foldl_pieces`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open GEWordContract

open GEFullStatePilot (newDefs)
/-! ### The define bodies, as the parser reads them -/

def rwDigitBody : SExpr :=
  SExpr.mod (SExpr.shr (.var "cc") ((SExpr.var "q").mul (.var "cm"))) ((SExpr.lit 2).pow
      (.var "cm"))

def rwUpperBody : SExpr :=
  SExpr.shr
    (SExpr.mod
      (SExpr.sub (.var "g")
        (SExpr.sum "q" (.var "p")
          ((SExpr.app "rwDigit" [.var "cc", .var "cm", .var "q"]).mul
            ((SExpr.lit 2).pow (((SExpr.var "q").add (.lit 1)).mul (.var "gSep"))))))
      ((SExpr.lit 2).pow (((SExpr.var "pc").mul (.var "gSep")).add (.var "cm"))))
    ((SExpr.var "p").mul (.var "gSep"))

def rwArgs : List SExpr := [.var "gSep", .var "cm", .var "pc", .var "g", .var "cc", .var "p"]

def rwPieceBody : SExpr :=
  SExpr.iteCmp CmpOp.lt ((SExpr.var "p").add (.lit 1)) (.var "pc")
    ((SExpr.mod (SExpr.app "rwUpper" rwArgs) ((SExpr.lit 2).pow (.var "gSep"))).add
      (((SExpr.lit 2).pow (.var "gSep")).mul (SExpr.app "rwDigit" [.var "cc", .var "cm", .var
          "p"])))
    (SExpr.app "rwUpper" rwArgs)

def rwEncBody : SExpr :=
  SExpr.sum "p" (.app "pieceCount" [.var "bits", .var "gSep"])
    ((SExpr.app "rwPiece" [.var "gSep", .var "cm", .app "pieceCount" [.var "bits", .var "gSep"],
        .var "g", .var "cc", .var "p"]).mul
      ((SExpr.lit 2).pow ((SExpr.var "p").mul ((SExpr.var "gSep").add (.var "cm")))))

theorem new_rwDigit_lookup : newDefs.find? (fun p => p.1 == "rwDigit") =
    some ("rwDigit", { params := ["cc", "cm", "q"], body := rwDigitBody }) := rfl
theorem new_rwUpper_lookup : newDefs.find? (fun p => p.1 == "rwUpper") =
    some ("rwUpper", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwUpperBody }) :=
  rfl
theorem new_rwPiece_lookup : newDefs.find? (fun p => p.1 == "rwPiece") =
    some ("rwPiece", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwPieceBody }) :=
  rfl
theorem new_rwEnc_lookup : newDefs.find? (fun p => p.1 == "rwEnc") =
    some ("rwEnc", { params := ["bits", "gSep", "cm", "g", "cc"], body := rwEncBody }) := rfl

end GERunway

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open GEWordContract

theorem valN_iteCmp_lt (de : DefEnv) (fuel : Nat) (c : Ctx) (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (hthen : x < y → SExpr.evalF de fuel c a = (n : ℂ))
    (helse : ¬ x < y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.lt l r a b) = (n : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.lt l r a b)
      = if cmpHolds CmpOp.lt (SExpr.evalF de fuel c l) (SExpr.evalF de fuel c r)
        then SExpr.evalF de fuel c a else SExpr.evalF de fuel c b := by
    conv_lhs => rw [SExpr.evalF]
  have hc : cmpHolds CmpOp.lt ((x : Nat) : ℂ) ((y : Nat) : ℂ) = decide (x < y) := by
    simp [cmpHolds]
  rw [hstep, hl, hr, hc]
  by_cases h : x < y
  · rw [if_pos (by simp [h])]; exact hthen h
  · rw [if_neg (by simp [h])]; exact helse h

theorem rwDigit_value (de : DefEnv)
    (hl : de.find? (fun p => p.1 == "rwDigit") =
      some ("rwDigit", { params := ["cc", "cm", "q"], body := rwDigitBody }))
    (F : Nat) (c : Ctx) (Ce Me Qe : SExpr) (t cm q : Nat)
    (hC : SExpr.evalF de F c Ce = (t : ℂ)) (hM : SExpr.evalF de F c Me = (cm : ℂ))
    (hQ : SExpr.evalF de F c Qe = (q : ℂ)) :
    SExpr.evalF de (F + 1) c (.app "rwDigit" [Ce, Me, Qe]) = (rwDigitN cm t q : ℂ) := by
  rw [evalF_app_any de F c "rwDigit" "rwDigit" _ _ hl]
  simp only [List.map_cons, List.map_nil, hC, hM, hQ, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("cc", (t : ℂ)) :: ("cm", (cm : ℂ)) :: ("q", (q : ℂ)) ::
    c.vars }
  have vc : SExpr.evalF de F c' (.var "cc") = (t : ℂ) := valN_var _ _ _ _ _ rfl
  have vm : SExpr.evalF de F c' (.var "cm") = (cm : ℂ) := valN_var _ _ _ _ _ rfl
  have vq : SExpr.evalF de F c' (.var "q") = (q : ℂ) := valN_var _ _ _ _ _ rfl
  unfold rwDigitBody rwDigitN
  rw [valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ t _ vc (valN_mul _ _ _ _ _ _ _ vq vm))
    (valN_pow _ _ _ _ _ 2 cm (valN_lit _ _ _ _) vm) (Nat.two_pow_pos _),
    Nat.shiftRight_eq_div_pow]

theorem foldl_dsum (G cm t : Nat) : ∀ p,
    (List.range p).foldl (fun acc q ↦ acc + rwDigitN cm t q * 2 ^ ((q + 1) * G)) 0 =
      rwDsumN G cm t p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem rwUpper_value (de : DefEnv)
    (hl : de.find? (fun p => p.1 == "rwUpper") =
      some ("rwUpper", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwUpperBody }))
    (hd : de.find? (fun p => p.1 == "rwDigit") =
      some ("rwDigit", { params := ["cc", "cm", "q"], body := rwDigitBody }))
    (F : Nat) (c : Ctx) (Ge Ce Pe gE tE pE : SExpr) (G cm P g t p : Nat)
    (hG : SExpr.evalF de (F + 2) c Ge = (G : ℂ)) (hCm : SExpr.evalF de (F + 2) c Ce = (cm : ℂ))
    (hP : SExpr.evalF de (F + 2) c Pe = (P : ℂ)) (hg : SExpr.evalF de (F + 2) c gE = (g : ℂ))
    (ht : SExpr.evalF de (F + 2) c tE = (t : ℂ)) (hp : SExpr.evalF de (F + 2) c pE = (p : ℂ)) :
    SExpr.evalF de (F + 3) c (.app "rwUpper" [Ge, Ce, Pe, gE, tE, pE]) =
      (rwUpperN G cm P g t p : ℂ) := by
  rw [evalF_app_any de (F + 2) c "rwUpper" "rwUpper" _ _ hl]
  simp only [List.map_cons, List.map_nil, hG, hCm, hP, hg, ht, hp, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("gSep", (G : ℂ)) :: ("cm", (cm : ℂ)) :: ("pc", (P : ℂ)) ::
    ("g", (g : ℂ)) :: ("cc", (t : ℂ)) :: ("p", (p : ℂ)) :: c.vars }
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu c' s x h
  have hsum : SExpr.evalF de (F + 2) c' (SExpr.sum "q" (.var "p")
      ((SExpr.app "rwDigit" [.var "cc", .var "cm", .var "q"]).mul
        ((SExpr.lit 2).pow (((SExpr.var "q").add (.lit 1)).mul (.var "gSep"))))) =
      (rwDsumN G cm t p : ℂ) := by
    rw [valN_sum de (F + 2) c' "q" _ _ p (fun q ↦ rwDigitN cm t q * 2 ^ ((q + 1) * G))
      (v _ _ rfl _) (fun q _ ↦ ?_), foldl_dsum]
    have lq : (c'.withVar "q" (q : ℂ)).lookupVar "q" = (q : ℂ) := lk_top _ _ _
    have lc : (c'.withVar "q" (q : ℂ)).lookupVar "cc" = (t : ℂ) := lk_ne _ (by decide) rfl
    have lm : (c'.withVar "q" (q : ℂ)).lookupVar "cm" = (cm : ℂ) := lk_ne _ (by decide) rfl
    have lg : (c'.withVar "q" (q : ℂ)).lookupVar "gSep" = (G : ℂ) := lk_ne _ (by decide) rfl
    exact valN_mul _ _ _ _ _ _ _
      (rwDigit_value de hd (F + 1) _ _ _ _ t cm q (valN_var _ _ _ _ _ lc)
        (valN_var _ _ _ _ _ lm) (valN_var _ _ _ _ _ lq))
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ lq) (valN_lit _ _ _ _))
        (valN_var _ _ _ _ _ lg)))
  unfold rwUpperBody rwUpperN
  rw [valN_shr _ _ _ _ _ _ _ (valN_modSubAny _ _ _ _ _ _ _ _ _ (v _ _ rfl _) hsum
      (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_add _ _ _ _ _ _ _
        (valN_mul _ _ _ _ _ _ _ (v _ _ rfl _) (v _ _ rfl _)) (v _ _ rfl _)))
      (Nat.two_pow_pos _))
    (valN_mul _ _ _ _ _ _ _ (v _ _ rfl _) (v _ _ rfl _)), Nat.shiftRight_eq_div_pow]

end GERunway

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open GEWordContract
open FormalRV.Audit.GidneyEkera2021.SemanticProof (gePieceCountBody geCeilDivBody)

theorem rwPiece_value (de : DefEnv)
    (hl : de.find? (fun p => p.1 == "rwPiece") =
      some ("rwPiece", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwPieceBody }))
    (hu : de.find? (fun p => p.1 == "rwUpper") =
      some ("rwUpper", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwUpperBody }))
    (hd : de.find? (fun p => p.1 == "rwDigit") =
      some ("rwDigit", { params := ["cc", "cm", "q"], body := rwDigitBody }))
    (F : Nat) (c : Ctx) (Ge Ce Pe gE tE pE : SExpr) (G cm P g t p : Nat)
    (hG : SExpr.evalF de (F + 4) c Ge = (G : ℂ)) (hCm : SExpr.evalF de (F + 4) c Ce = (cm : ℂ))
    (hP : SExpr.evalF de (F + 4) c Pe = (P : ℂ)) (hg : SExpr.evalF de (F + 4) c gE = (g : ℂ))
    (ht : SExpr.evalF de (F + 4) c tE = (t : ℂ)) (hp : SExpr.evalF de (F + 4) c pE = (p : ℂ)) :
    SExpr.evalF de (F + 5) c (.app "rwPiece" [Ge, Ce, Pe, gE, tE, pE]) =
      (rwPieceN G cm P g t p : ℂ) := by
  rw [evalF_app_any de (F + 4) c "rwPiece" "rwPiece" _ _ hl]
  simp only [List.map_cons, List.map_nil, hG, hCm, hP, hg, ht, hp, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("gSep", (G : ℂ)) :: ("cm", (cm : ℂ)) :: ("pc", (P : ℂ)) ::
    ("g", (g : ℂ)) :: ("cc", (t : ℂ)) :: ("p", (p : ℂ)) :: c.vars }
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu c' s x h
  have hU := rwUpper_value de hu hd (F + 1) c' _ _ _ _ _ _ G cm P g t p (v "gSep" G rfl _)
    (v "cm" cm rfl _) (v "pc" P rfl _) (v "g" g rfl _) (v "cc" t rfl _) (v "p" p rfl _)
  unfold rwPieceBody rwPieceN
  apply valN_iteCmp_lt _ _ _ _ _ _ _ (p + 1) P _
    (valN_add _ _ _ _ _ _ _ (v "p" p rfl _) (valN_lit _ _ _ _)) (v "pc" P rfl _)
  · intro h
    rw [if_pos h]
    exact valN_add _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ hU
      (valN_pow _ _ _ _ _ 2 G (valN_lit _ _ _ _) (v "gSep" G rfl _)) (Nat.two_pow_pos _))
      (valN_mul _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 G (valN_lit _ _ _ _) (v "gSep" G rfl _))
        (rwDigit_value de hd (F + 3) c' _ _ _ t cm p (v "cc" t rfl _) (v "cm" cm rfl _)
          (v "p" p rfl _)))
  · intro h; rw [if_neg h]; exact hU

theorem foldl_pieces (G cm P g t : Nat) : ∀ n,
    (List.range n).foldl (fun acc p ↦ acc + rwPieceN G cm P g t p * 2 ^ (p * (G + cm))) 0 =
      rwPiecesN G cm P g t n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem rwEnc_value (de : DefEnv)
    (he : de.find? (fun p => p.1 == "rwEnc") =
      some ("rwEnc", { params := ["bits", "gSep", "cm", "g", "cc"], body := rwEncBody }))
    (hl : de.find? (fun p => p.1 == "rwPiece") =
      some ("rwPiece", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwPieceBody }))
    (hu : de.find? (fun p => p.1 == "rwUpper") =
      some ("rwUpper", { params := ["gSep", "cm", "pc", "g", "cc", "p"], body := rwUpperBody }))
    (hd : de.find? (fun p => p.1 == "rwDigit") =
      some ("rwDigit", { params := ["cc", "cm", "q"], body := rwDigitBody }))
    (hpc : de.find? (fun p => p.1 == "pieceCount") =
      some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }))
    (hcd : de.find? (fun p => p.1 == "ceilDiv") =
      some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }))
    (F : Nat) (c : Ctx) (Be Ge Ce gE tE : SExpr) (bits G cm g t : Nat) (hGpos : 0 < G)
    (hB : SExpr.evalF de (F + 7) c Be = (bits : ℂ)) (hG : SExpr.evalF de (F + 7) c Ge = (G : ℂ))
    (hCm : SExpr.evalF de (F + 7) c Ce = (cm : ℂ)) (hg : SExpr.evalF de (F + 7) c gE = (g : ℂ))
    (ht : SExpr.evalF de (F + 7) c tE = (t : ℂ)) :
    SExpr.evalF de (F + 8) c (.app "rwEnc" [Be, Ge, Ce, gE, tE]) =
      (rwEncN G cm ((bits + G - 1) / G) g t : ℂ) := by
  rw [evalF_app_any de (F + 7) c "rwEnc" "rwEnc" _ _ he]
  simp only [List.map_cons, List.map_nil, hB, hG, hCm, hg, ht, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append]
  set c' : Ctx := { c with vars := ("bits", (bits : ℂ)) :: ("gSep", (G : ℂ)) :: ("cm", (cm : ℂ)) ::
    ("g", (g : ℂ)) :: ("cc", (t : ℂ)) :: c.vars }
  have v := fun (s : String) (x : Nat) (h : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var de fu c' s x h
  have hPC := fun (cx : Ctx) (fu : Nat) (h1 : cx.lookupVar "bits" = (bits : ℂ))
      (h2 : cx.lookupVar "gSep" = (G : ℂ)) ↦
    pieceCount_value de hpc hcd fu cx _ _ bits G (valN_var _ _ _ _ _ h1) (valN_var _ _ _ _ _ h2)
      hGpos
  unfold rwEncBody rwEncN
  rw [valN_sum de (F + 7) c' "p" _ _ ((bits + G - 1) / G)
    (fun p ↦ rwPieceN G cm ((bits + G - 1) / G) g t p * 2 ^ (p * (G + cm)))
    (hPC c' (F + 5) rfl rfl) (fun p _ ↦ ?_), foldl_pieces]
  have lp : (c'.withVar "p" (p : ℂ)).lookupVar "p" = (p : ℂ) := lk_top _ _ _
  have lb : (c'.withVar "p" (p : ℂ)).lookupVar "bits" = (bits : ℂ) := lk_ne _ (by decide) rfl
  have lG : (c'.withVar "p" (p : ℂ)).lookupVar "gSep" = (G : ℂ) := lk_ne _ (by decide) rfl
  have lc : (c'.withVar "p" (p : ℂ)).lookupVar "cm" = (cm : ℂ) := lk_ne _ (by decide) rfl
  have lg : (c'.withVar "p" (p : ℂ)).lookupVar "g" = (g : ℂ) := lk_ne _ (by decide) rfl
  have lt : (c'.withVar "p" (p : ℂ)).lookupVar "cc" = (t : ℂ) := lk_ne _ (by decide) rfl
  exact valN_mul _ _ _ _ _ _ _
    (rwPiece_value de hl hu hd (F + 2) _ _ _ _ _ _ _ G cm _ g t p (valN_var _ _ _ _ _ lG)
      (valN_var _ _ _ _ _ lc) (hPC _ (F + 4) lb lG) (valN_var _ _ _ _ _ lg)
      (valN_var _ _ _ _ _ lt) (valN_var _ _ _ _ _ lp))
    (valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _) (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ lp)
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ lG) (valN_var _ _ _ _ _ lc))))

end GERunway
