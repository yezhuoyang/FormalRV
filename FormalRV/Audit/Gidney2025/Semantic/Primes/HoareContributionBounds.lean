import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareMaskAdmission

/-! Bound the actual whole-window lookup, including fuel exhaustion, before using
the caller's mask budget. The proof consumes the parsed table definition. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareContributionBounds
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.QParamSpec.DefCongr
open ResourceProof (gDefs)

/-- A value is a natural number at most `k - 1` (natural subtraction: `0` when `k = 0`). -/
private def Bounded (z : ℂ) (k : Nat) : Prop := ∃ n : Nat, n ≤ k - 1 ∧ z = (n : ℂ)

/-- The maintained truncation function `Mtrunc(nMod, tSh) = nMod // 2^tSh`. -/
theorem mtrunc_app_value (F : Nat) (c : Ctx) (N T : SExpr) (n t : Nat)
    (hn : SExpr.evalF gDefs F c N = (n : ℂ))
    (ht : SExpr.evalF gDefs F c T = (t : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (.app "Mtrunc" [N, T]) = ((n / 2 ^ t : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p ↦ p.1 == "Mtrunc") =
      some ("Mtrunc", ⟨["nMod", "tSh"], [],
        .fdiv (.var "nMod") (.pow (.lit 2) (.var "tSh"))⟩) := rfl
  rw [evalF_app_unfold, hd]
  simp only [List.map_cons, List.map_nil, hn, ht]
  exact valN_fdiv gDefs F
    { c with vars := [("nMod", (n : ℂ)), ("tSh", (t : ℂ))] ++ c.vars }
    (.var "nMod") (.pow (.lit 2) (.var "tSh")) n (2 ^ t)
    (valN_var _ _ _ _ _ rfl)
    (valN_pow _ _ _ _ _ 2 t (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)) (Nat.two_pow_pos t)

/-- Expose the modulus value for the exact lookup recurrence bridge. -/
theorem lookup_modulus_value (F : Nat) (c : Ctx) (n t : Nat)
    (hn : c.lookupVar "NN" = (n : ℂ)) (ht : c.lookupVar "tSh" = (t : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (.app "Mtrunc" [.var "NN", .var "tSh"]) =
      ((n / 2 ^ t : Nat) : ℂ) :=
  mtrunc_app_value F c _ _ n t (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ ht)

private def rawWindow : SExpr :=
  .shr (.mod (.mod
    (.mul (.mul
      (.app "contribOf" [.app "resProd" [.var "P"], .app "pAt" [.var "i"]])
      (.pow (.lit 2) (.mul (.var "j") (.var "wW")))) (.var "addr"))
    (.app "resProd" [.var "P"])) (.var "modN")) (.var "shT")

/-- Whole-window truncation, pinned to the parsed source by `lookup_body_shape`. -/
def lookupBody : SExpr := .mod rawWindow
  (.app "Mtrunc" [.var "modN", .var "shT"])

theorem lookup_body_shape : gDefs.find? (fun p ↦ p.1 == "lookup4Val") =
    some ("lookup4Val", ⟨["wW", "i", "j", "addr"], [], lookupBody⟩) := rfl

private theorem body_bounded (F : Nat) (c : Ctx) (n t : Nat)
    (hn : c.lookupVar "modN" = (n : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ)) :
    Bounded (SExpr.evalF gDefs F c lookupBody) (n / 2 ^ t) := by
  cases F with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    simp [lookupBody, rawWindow, SExpr.evalF, toI]
  | succ F =>
    rw [lookupBody, evalF_mod_any,
      mtrunc_app_value F c _ _ n t (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ ht)]
    rw [toI_natCast]
    by_cases h0 : n / 2 ^ t = 0
    · refine ⟨0, by omega, ?_⟩
      simp [h0]
    · have hpos : (0 : Int) < ((n / 2 ^ t : Nat) : Int) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have hne : ((n / 2 ^ t : Nat) : Int) ≠ 0 := by omega
      rw [if_neg hne]
      let z := Int.emod (toI (SExpr.evalF gDefs F.succ c rawWindow)) ((n / 2 ^ t : Nat) : Int)
      have hz : 0 ≤ z := Int.emod_nonneg _ hne
      have hlt : z < ((n / 2 ^ t : Nat) : Int) := Int.emod_lt_of_pos _ hpos
      refine ⟨z.toNat, by omega, ?_⟩
      exact_mod_cast (Int.toNat_of_nonneg hz).symm

/-- Every parsed lookup value is a natural number at most `Mtrunc(modN, shT) - 1` (and `0` when
`Mtrunc(modN, shT) = 0`, where the source's `%` returns `0`).  No table correctness, argument
bounds, or sufficient-fuel hypothesis is needed. -/
theorem lookup_value_bounded (F : Nat) (c : Ctx) (w i j a : SExpr) (n t : Nat)
    (hn : c.lookupVar "modN" = (n : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ)) :
    ∃ k : Nat, k ≤ n / 2 ^ t - 1 ∧
      SExpr.evalF gDefs F c (.app "lookup4Val" [w, i, j, a]) = (k : ℂ) := by
  cases F with
  | zero => exact ⟨0, by omega, by simp [SExpr.evalF]⟩
  | succ F =>
    rw [evalF_app_unfold, lookup_body_shape]
    obtain ⟨k, hk, he⟩ := body_bounded F
      { c with vars := (["wW", "i", "j", "addr"].zip
        ([w, i, j, a].map (SExpr.evalF gDefs F c))) ++ c.vars } n t
      (by simpa [Ctx.lookupVar] using hn) (by simpa [Ctx.lookupVar] using ht)
    exact ⟨k, hk, he⟩

private theorem sum_value_bounded (F : Nat) (c : Ctx) (name : String) (bd body : SExpr)
    (count limit : Nat) (hc : SExpr.evalF gDefs F c bd = (count : ℂ))
    (hb : ∀ j : Nat, ∃ n : Nat, n ≤ limit ∧
      SExpr.evalF gDefs F (c.withVar name (j : ℂ)) body = (n : ℂ)) :
    ∃ n : Nat, n ≤ count * limit ∧ SExpr.evalF gDefs F c (.sum name bd body) = (n : ℂ) := by
  classical
  choose g hg he using hb
  refine ⟨∑ j ∈ Finset.range count, g j, ?_, ?_⟩
  · calc
      (∑ j ∈ Finset.range count, g j) ≤ ∑ _j ∈ Finset.range count, limit :=
        Finset.sum_le_sum (fun j _ ↦ hg j)
      _ = count * limit := by simp
  · simpa only [foldl_range_add_eq_sum] using
      valN_sum gDefs F c name bd body count g hc (fun j _ ↦ he j)

private def contributionBody : SExpr := .app "lookup4Val"
  [.var "w4", .var "i", .var "j",
    .mod (.shr (.var "r") (.mul (.var "j") (.var "w4"))) (.pow (.lit 2) (.var "w4"))]

/-- The parsed inner sum is bounded by its number of lookup windows. -/
theorem contribution_value_bounded (F : Nat) (c : Ctx) (i r : SExpr) (windows : Nat)
    (hw : c.lookupVar "W4" = (windows : ℂ)) (nv tv : Nat)
    (hn : c.lookupVar "modN" = (nv : ℂ)) (ht : c.lookupVar "shT" = (tv : ℂ)) :
    ∃ n : Nat, n ≤ windows * (nv / 2 ^ tv - 1) ∧
      SExpr.evalF gDefs F c (.app "accContrib" [i, r]) = (n : ℂ) := by
  cases F with
  | zero => exact ⟨0, by omega, by simp [SExpr.evalF]⟩
  | succ F =>
    have hd : gDefs.find? (fun p ↦ p.1 == "accContrib") =
        some ("accContrib", ⟨["i", "r"], [], .sum "j" (.var "W4") contributionBody⟩) := rfl
    rw [evalF_app_unfold, hd]
    let cc : Ctx := { c with vars := (["i", "r"].zip
      ([i, r].map (SExpr.evalF gDefs F c))) ++ c.vars }
    change ∃ n, n ≤ windows * (nv / 2 ^ tv - 1) ∧ SExpr.evalF gDefs F cc _ = (n : ℂ)
    apply sum_value_bounded F cc "j" (.var "W4") contributionBody windows (nv / 2 ^ tv - 1)
    · simpa [evalF_var_any, cc, Ctx.lookupVar] using hw
    · intro j
      exact lookup_value_bounded F (cc.withVar "j" (j : ℂ)) _ _ _ _ nv tv
        (by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hn)
        (by simpa [cc, Ctx.withVar, Ctx.lookupVar] using ht)

/-- The parsed outer sum is bounded by the number of primes times the window budget. -/
theorem residue_value_bounded (F : Nat) (c : Ctx) (p y : SExpr) (primes windows : Nat)
    (hp : ∀ f, SExpr.evalF gDefs f c p = (primes : ℂ))
    (hw : c.lookupVar "W4" = (windows : ℂ)) (nv tv : Nat)
    (hn : c.lookupVar "modN" = (nv : ℂ)) (ht : c.lookupVar "shT" = (tv : ℂ)) :
    ∃ n : Nat, n ≤ primes * windows * (nv / 2 ^ tv - 1) ∧
      SExpr.evalF gDefs F c (.app "approxResidue" [p, y]) = (n : ℂ) := by
  cases F with
  | zero => exact ⟨0, by omega, by simp [SExpr.evalF]⟩
  | succ F =>
    have hd : gDefs.find? (fun p ↦ p.1 == "approxResidue") =
        some ("approxResidue", ⟨["nP", "y"], [], .sum "i" (.var "nP")
          (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]])⟩) := rfl
    rw [evalF_app_unfold, hd]
    let cc : Ctx := { c with vars := (["nP", "y"].zip
      ([p, y].map (SExpr.evalF gDefs F c))) ++ c.vars }
    change ∃ n, n ≤ primes * windows * (nv / 2 ^ tv - 1) ∧ SExpr.evalF gDefs F cc _ = (n : ℂ)
    rw [Nat.mul_assoc]
    apply sum_value_bounded F cc "i" (.var "nP") _ primes (windows * (nv / 2 ^ tv - 1))
    · simp [evalF_var_any, cc, Ctx.lookupVar, hp]
    · intro j
      exact contribution_value_bounded F (cc.withVar "i" (j : ℂ)) _ _ windows
        (by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hw) nv tv
        (by simpa [cc, Ctx.withVar, Ctx.lookupVar] using hn)
        (by simpa [cc, Ctx.withVar, Ctx.lookupVar] using ht)

/-- The actual arithmetic contribution, including its uniform mask, fits the caller's
budget. The former separately assumed contribution inequality is now derived. -/
theorem actual_no_wrap_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 1) c ResourceProof.gTopReq.requires)
    (y : SExpr) (s : Nat) (hs : s < 2 ^ v "maskBits") :
    let a := toN (SExpr.evalF gDefs (F + 1) c (.app "approxResidue" [.var "P", y]))
    s + a < v "trunc" ∧ s + a < 2 ^ v "f" := by
  obtain ⟨a, ha, he⟩ := residue_value_bounded (F + 1) c (.var "P") y (v "P") (v "W4")
    (fun f ↦ valN_var gDefs f c "P" _ (hv "P")) (hv "W4") (v "modN") (v "shT")
    (hv "modN") (hv "shT")
  dsimp only
  rw [he, toN_natCast]
  exact HoareMaskAdmission.no_wrap_of_top F c v hv htop s a hs ha

#verify_clean mtrunc_app_value
#verify_clean lookup_body_shape
#verify_clean lookup_value_bounded
#verify_clean lookup_modulus_value
#verify_clean contribution_value_bounded
#verify_clean residue_value_bounded
#verify_clean actual_no_wrap_of_top
end FormalRV.Audit.Gidney2025.HoareContributionBounds
