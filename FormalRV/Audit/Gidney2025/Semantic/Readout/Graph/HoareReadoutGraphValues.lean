import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphInsertion
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphMask
import FormalRV.QParamSpec.QParam.QParamFromProg

/-!
# Values of the readout row's defines

This module evaluates the defines of the parsed coherent readout row: it checks their parsed bodies
(`bit_shape`, `put_shape`, `clean_shape`, `sign_shape`) and gives their values, `bit_value` for `bit`,
`put_value` for `mxPut` as a packed word, `clean_value` for `mxClean` as `ReadoutGraphMask.mask`, and
`sign_value` for `mxSign` as a signed parity sum.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphValues

open scoped BigOperators Classical
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open ReadoutGraphInsertion

qparmspec_defs defs from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog"

def bitBody : SExpr := .mod (.shr (.var "e") (.var "k")) (.lit 2)

def putBody : SExpr := .sum "k" (.var "W")
  (.mul (.app "bit" [.var "y", .var "k"])
    (.pow (.lit 2) (.add (.var "base") (.mul (.var "stride") (.var "k")))))

def cleanBody : SExpr := .prod "k" (.var "W")
  (.mul (.sub (.lit 1) (.app "bit"
    [.var "z", .add (.var "base") (.mul (.var "stride") (.var "k"))]))
    (.sub (.lit 1) (.app "bit" [.var "z", .add (.var "cb") (.var "k")])))

def signBody : SExpr := .pow (.neg (.lit 1)) (.sum "k" (.var "W")
  (.mul (.app "bit" [.var "mr", .var "k"]) (.app "bit" [.var "y", .var "k"])))

theorem bit_shape : defs.find? (fun p ↦ p.1 == "bit") =
    some ("bit", ⟨["e", "k"], [], bitBody⟩) := rfl

theorem put_shape : defs.find? (fun p ↦ p.1 == "mxPut") =
    some ("mxPut", ⟨["W", "base", "stride", "y"], [], putBody⟩) := rfl

theorem clean_shape : defs.find? (fun p ↦ p.1 == "mxClean") =
    some ("mxClean", ⟨["W", "base", "stride", "cb", "z"], [], cleanBody⟩) := rfl

theorem sign_shape : defs.find? (fun p ↦ p.1 == "mxSign") =
    some ("mxSign", ⟨["W", "mr", "y"], [], signBody⟩) := rfl

/-- Finite encoding of the source bit operation, including negative complex inputs. -/
noncomputable def word (W : Nat) (y : ℂ) : Nat :=
  bitWord (fun k ↦ decide (Int.emod (Int.fdiv (toI y) (2 ^ k)) 2 = 1)) W

theorem bit_value (F : Nat) (c : Ctx) (Y K : SExpr) (y : ℂ) (k W : Nat) (hk : k < W)
    (hy : SExpr.evalF defs F c Y = y) (hi : SExpr.evalF defs F c K = (k : ℂ)) :
    SExpr.evalF defs (F + 1) c (.app "bit" [Y, K]) =
      ((if (word W y).testBit k then 1 else 0 : Nat) : ℂ) := by
  rw [evalF_app_any defs F c "bit" "bit" _ _ bit_shape]
  simp only [List.map_cons, List.map_nil, hy, hi]
  simp only [bitBody, evalF_mod_any, evalF_shr_any, evalF_var_any, evalF_lit_any,
    Ctx.lookupVar, List.zip_cons_cons, List.zip_nil_left, List.cons_append,
    List.nil_append, List.find?_cons, beq_self_eq_true, ↓reduceIte]
  simp only [toN_natCast, toI_intCast, toI_natCast]
  rw [word, testBit_bitWord _ _ _ hk]
  have h : Int.emod (Int.fdiv (toI y) (2 ^ k)) 2 = 0 ∨
      Int.emod (Int.fdiv (toI y) (2 ^ k)) 2 = 1 := by
    have hn := Int.emod_nonneg (Int.fdiv (toI y) (2 ^ k)) (by decide : (2 : Int) ≠ 0)
    have hl := Int.emod_lt_of_pos (Int.fdiv (toI y) (2 ^ k)) (by decide : (0 : Int) < 2)
    exact (show ∀ r : Int, 0 ≤ r → r < 2 → r = 0 ∨ r = 1 by omega) _ hn hl
  rcases h with h | h <;> simp [h, toN]

theorem bit_nat (F : Nat) (c : Ctx) (Y K : SExpr) (y k : Nat)
    (hy : SExpr.evalF defs F c Y = (y : ℂ))
    (hi : SExpr.evalF defs F c K = (k : ℂ)) :
    SExpr.evalF defs (F + 1) c (.app "bit" [Y, K]) =
      ((if y.testBit k then 1 else 0 : Nat) : ℂ) := by
  rw [evalF_app_any defs F c "bit" "bit" _ _ bit_shape]
  refine evalF_bit_any defs F _ "e" "k" y k ?_ ?_
  · simp [Ctx.lookupVar, hy]
  · simp [Ctx.lookupVar, hi]

theorem word_nat (W y k : Nat) (hk : k < W) :
    (word W (y : ℂ)).testBit k = y.testBit k := by
  let c : Ctx := default
  have a := bit_value 0 c (.lit y) (.lit k) (y : ℂ) k W hk
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
  have b := bit_nat 0 c (.lit y) (.lit k) y k (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
  rw [b] at a
  cases h₁ : (word W (y : ℂ)).testBit k <;> cases h₂ : y.testBit k <;> simp_all

theorem put_value (F : Nat) (c : Ctx) (W B S Y : SExpr) (w b s : Nat) (y : ℂ)
    (hw : SExpr.evalF defs (F + 1) c W = (w : ℂ))
    (hb : SExpr.evalF defs (F + 1) c B = (b : ℂ))
    (hs : SExpr.evalF defs (F + 1) c S = (s : ℂ))
    (hy : SExpr.evalF defs (F + 1) c Y = y) :
    SExpr.evalF defs (F + 2) c (.app "mxPut" [W, B, S, Y]) =
      (packed (fun k ↦ b + s * k) w (word w y) : ℂ) := by
  rw [evalF_app_any defs (F + 1) c "mxPut" "mxPut" _ _ put_shape]
  simp only [List.map_cons, List.map_nil, hw, hb, hs, hy]
  let cc : Ctx := { c with vars :=
    [("W", (w : ℂ)), ("base", (b : ℂ)), ("stride", (s : ℂ)), ("y", y)] ++ c.vars }
  change SExpr.evalF defs (F + 1) cc putBody = _
  unfold putBody
  rw [valN_sum defs (F + 1) cc "k" _ _ w
    (fun k ↦ (if (word w y).testBit k then 1 else 0) * 2 ^ (b + s * k))
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar])) ?_, foldl_range_add_eq_sum]
  · rfl
  · intro k hk
    let ck := cc.withVar "k" (k : ℂ)
    have vy : SExpr.evalF defs F ck (.var "y") = y := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vk (f : Nat) : SExpr.evalF defs f ck (.var "k") = (k : ℂ) := by
      simp [ck, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vb : SExpr.evalF defs (F + 1) ck (.var "base") = (b : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vs : SExpr.evalF defs (F + 1) ck (.var "stride") = (s : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    exact evalF_mul_nat _ _ _ _ _ _ _ (bit_value F ck _ _ y k w hk vy (vk F))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ vb (evalF_mul_nat _ _ _ _ _ _ _ vs (vk _))))

theorem foldl_range_mul_eq_prod (g : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun a k ↦ a * g k) 1 = ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.prod_range_succ]
    simpa only [List.foldl_cons, List.foldl_nil, ih]

theorem clean_value (F : Nat) (c : Ctx) (W B S C Z : SExpr) (w b s cb z : Nat)
    (hw : SExpr.evalF defs (F + 1) c W = (w : ℂ))
    (hb : SExpr.evalF defs (F + 1) c B = (b : ℂ))
    (hs : SExpr.evalF defs (F + 1) c S = (s : ℂ))
    (hc : SExpr.evalF defs (F + 1) c C = (cb : ℂ))
    (hz : SExpr.evalF defs (F + 1) c Z = (z : ℂ)) :
    SExpr.evalF defs (F + 2) c (.app "mxClean" [W, B, S, C, Z]) =
      ReadoutGraphMask.mask w b s cb (Nat.testBit z) := by
  rw [evalF_app_any defs (F + 1) c "mxClean" "mxClean" _ _ clean_shape]
  simp only [List.map_cons, List.map_nil, hw, hb, hs, hc, hz]
  let cc : Ctx := { c with vars := [("W", (w : ℂ)), ("base", (b : ℂ)),
    ("stride", (s : ℂ)), ("cb", (cb : ℂ)), ("z", (z : ℂ))] ++ c.vars }
  change SExpr.evalF defs (F + 1) cc cleanBody = _
  let g (k : Nat) : Nat := (if z.testBit (b + s * k) then 0 else 1) *
    (if z.testBit (cb + k) then 0 else 1)
  unfold cleanBody
  rw [valN_prod defs (F + 1) cc "k" _ _ w g
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar])) ?_, foldl_range_mul_eq_prod]
  · unfold ReadoutGraphMask.mask
    push_cast
    apply Finset.prod_congr rfl
    intro k _
    dsimp [g]
    split_ifs <;> norm_num
  · intro k hk
    let ck := cc.withVar "k" (k : ℂ)
    have vk : SExpr.evalF defs F ck (.var "k") = (k : ℂ) := by
      simp [ck, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vz : SExpr.evalF defs F ck (.var "z") = (z : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vb : SExpr.evalF defs F ck (.var "base") = (b : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vs : SExpr.evalF defs F ck (.var "stride") = (s : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vc : SExpr.evalF defs F ck (.var "cb") = (cb : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vd := bit_nat F ck (.var "z") _ z (b + s * k) vz
      (evalF_add_nat _ _ _ _ _ _ _ vb (evalF_mul_nat _ _ _ _ _ _ _ vs vk))
    have vr := bit_nat F ck (.var "z") _ z (cb + k) vz
      (evalF_add_nat _ _ _ _ _ _ _ vc vk)
    change SExpr.evalF defs (F + 1) ck _ = (g k : ℂ)
    rw [evalF_mul_any, evalF_sub_any, evalF_sub_any, evalF_lit_any, vd, vr]
    dsimp [g]
    split_ifs <;> norm_num

theorem sign_value (F : Nat) (c : Ctx) (W M Y : SExpr) (w m : Nat) (y : ℂ)
    (hw : SExpr.evalF defs (F + 1) c W = (w : ℂ))
    (hm : SExpr.evalF defs (F + 1) c M = (m : ℂ))
    (hy : SExpr.evalF defs (F + 1) c Y = y) :
    SExpr.evalF defs (F + 2) c (.app "mxSign" [W, M, Y]) = (-1 : ℂ) ^
      (∑ k ∈ Finset.range w, (if m.testBit k then 1 else 0 : Nat) *
        (if (word w y).testBit k then 1 else 0 : Nat)) := by
  rw [evalF_app_any defs (F + 1) c "mxSign" "mxSign" _ _ sign_shape]
  simp only [List.map_cons, List.map_nil, hw, hm, hy]
  let cc : Ctx := { c with vars := [("W", (w : ℂ)), ("mr", (m : ℂ)), ("y", y)] ++ c.vars }
  change SExpr.evalF defs (F + 1) cc signBody = _
  apply valN_pow_neg_one
  rw [valN_sum defs (F + 1) cc "k" _ _ w
    (fun k ↦ (if m.testBit k then 1 else 0) * (if (word w y).testBit k then 1 else 0))
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar])) ?_, foldl_range_add_eq_sum]
  · intro k hk
    let ck := cc.withVar "k" (k : ℂ)
    have vy : SExpr.evalF defs F ck (.var "y") = y := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vm : SExpr.evalF defs F ck (.var "mr") = (m : ℂ) := by
      simp [ck, cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    have vk : SExpr.evalF defs F ck (.var "k") = (k : ℂ) := by
      simp [ck, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
    exact evalF_mul_nat _ _ _ _ _ _ _ (bit_nat F ck _ _ m k vm vk)
      (bit_value F ck _ _ y k w hk vy vk)

#verify_clean bit_shape
#verify_clean put_shape
#verify_clean clean_shape
#verify_clean sign_shape
#verify_clean bit_value
#verify_clean bit_nat
#verify_clean word_nat
#verify_clean put_value
#verify_clean clean_value
#verify_clean sign_value

end ReadoutGraphValues

end FormalRV.Audit.Gidney2025
