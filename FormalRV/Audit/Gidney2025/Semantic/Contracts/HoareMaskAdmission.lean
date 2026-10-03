import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Approx
import FormalRV.QParamSpec.DefEnvCongr

/-! The top row budgets the mask introduced by the arithmetic row.
The sum bound below is an admission fact, not a success-probability assumption. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareMaskAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)

def modulusTrunc : SExpr := .app "Mtrunc" [.var "modN", .var "shT"]
def contributionLimit : SExpr :=
  .mul (.mul (.var "P") (.var "W4")) (.sub modulusTrunc (.lit 1))
def maskLimit : SProp' :=
  .cmp .le (.add (.pow (.lit 2) (.var "maskBits")) contributionLimit) (.var "trunc")

/-- This exact admission condition occurs in both actual parsed rows. -/
theorem mask_guard_of_top (de : DefEnv) (F : Nat) (c : Ctx)
    (htop : SProp'.holds de F c gTopReq.requires) : SProp'.holds de F c maskLimit := by
  unfold gTopReq at htop
  simp only [maskLimit, contributionLimit, modulusTrunc, SProp'.holds] at htop ⊢
  tauto

theorem mask_guard_of_arithmetic (de : DefEnv) (F : Nat) (c : Ctx)
    (hreq : SProp'.holds de F c ResourceProof.gApproxReq.requires) :
    SProp'.holds de F c maskLimit := by
  unfold ResourceProof.gApproxReq at hreq
  simp only [maskLimit, contributionLimit, modulusTrunc, SProp'.holds] at hreq ⊢
  tauto

/-- `Mtrunc(modN, shT)` is `modN // 2^shT` at the context's values. -/
theorem truncated_modulus_value (F : Nat) (c : Ctx) (n t : Nat)
    (hn : c.lookupVar "modN" = (n : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ)) :
    SExpr.evalF gDefs (F + 1) c modulusTrunc = ((n / 2 ^ t : Nat) : ℂ) := by
  have hd : gDefs.find? (fun p => p.1 == "Mtrunc") =
      some ("Mtrunc", ⟨["nMod", "tSh"], [],
        .fdiv (.var "nMod") (.pow (.lit 2) (.var "tSh"))⟩) := rfl
  rw [modulusTrunc, DefCongr.evalF_app_unfold, hd]
  simp only [List.map_cons, List.map_nil, evalF_var_any, hn, ht]
  exact valN_fdiv gDefs F
    { c with vars := [("nMod", (n : ℂ)), ("tSh", (t : ℂ))] ++ c.vars }
    (.var "nMod") (.pow (.lit 2) (.var "tSh")) n (2 ^ t)
    (valN_var _ _ _ _ _ rfl)
    (valN_pow _ _ _ _ _ 2 t (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    (Nat.two_pow_pos t)

/-- The `requires` conjunct `1 ≤ Mtrunc(modN, shT)` (appended 2026-10-01 to the rows of
`gidney2025`, `gApproxModexp`, `gPrimes` and `gOnePrime`). -/
def mtruncPos : SProp' := .cmp .le (.lit 1) modulusTrunc

/-- The conjunct, decoded: `0 < modN / 2^shT`. -/
theorem mtrunc_pos_of_holds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (h : SProp'.holds gDefs (F + 1) c mtruncPos) : 0 < v "modN" / 2 ^ v "shT" :=
  le_of_holds _ _ _ _ _ 1 _ (valN_lit _ _ _ _)
    (truncated_modulus_value F c _ _ (hv "modN") (hv "shT")) h

theorem mtrunc_pos_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 1) c gTopReq.requires) : 0 < v "modN" / 2 ^ v "shT" := by
  apply mtrunc_pos_of_holds F c v hv
  unfold gTopReq at htop
  simp only [mtruncPos, modulusTrunc, SProp'.holds] at htop ⊢
  tauto

theorem mtrunc_pos_of_approx (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c ResourceProof.gApproxReq.requires) :
    0 < v "modN" / 2 ^ v "shT" := by
  apply mtrunc_pos_of_holds F c v hv
  unfold ResourceProof.gApproxReq at hreq
  simp only [mtruncPos, modulusTrunc, SProp'.holds] at hreq ⊢
  tauto

theorem mtrunc_pos_of_primes (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c ResourceProof.gPrimesReq.requires) :
    0 < v "modN" / 2 ^ v "shT" := by
  apply mtrunc_pos_of_holds F c v hv
  unfold ResourceProof.gPrimesReq at hreq
  simp only [mtruncPos, modulusTrunc, SProp'.holds] at hreq ⊢
  tauto

theorem mtrunc_pos_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c ResourceProof.gOnePrimeReq.requires) :
    0 < v "modN" / 2 ^ v "shT" := by
  apply mtrunc_pos_of_holds F c v hv
  unfold ResourceProof.gOnePrimeReq at hreq
  simp only [mtruncPos, modulusTrunc, SProp'.holds] at hreq ⊢
  tauto

/-- Every admissible mask value can be added to a bounded arithmetic contribution
without wrapping the source's f-bit budget. The contribution bound remains explicit.
`1 ≤ Mtrunc(modN, shT)` is read off the top `requires` (`mtrunc_pos_of_top`): without it the
source's `Mtrunc - 1` is `-1` and the conclusion fails (e.g. `P = W4 = 1`, `maskBits = 1`,
`trunc = 1`, `s = 1`, `contribution = 0`). -/
theorem no_wrap_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 1) c gTopReq.requires)
    (s contribution : Nat) (hs : s < 2 ^ v "maskBits")
    (ha : contribution ≤ v "P" * v "W4" * (v "modN" / 2 ^ v "shT" - 1)) :
    s + contribution < v "trunc" ∧ s + contribution < 2 ^ v "f" := by
  have hm := mask_guard_of_top gDefs (F + 1) c htop
  have hM := mtrunc_pos_of_top F c v hv htop
  have hf : SProp'.holds gDefs (F + 1) c
      (.cmp .le (.var "trunc") (.pow (.lit 2) (.var "f"))) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have vv (name : String) := valN_var gDefs (F + 1) c name (v name) (hv name)
  have pvalue (name : String) := valN_pow gDefs (F + 1) c (.lit 2) (.var name)
    2 (v name) (valN_lit _ _ _ _) (vv name)
  have ka : SExpr.evalF gDefs (F + 1) c contributionLimit =
      ((v "P" * v "W4" * (v "modN" / 2 ^ v "shT" - 1) : Nat) : ℂ) :=
    valN_mul _ _ _ _ _ _ _ (valN_mul _ _ _ _ _ _ _ (vv "P") (vv "W4"))
      (valN_sub _ _ _ _ _ _ 1 (truncated_modulus_value F c _ _ (hv "modN") (hv "shT"))
        (valN_lit _ _ _ _) hM)
  have hb := le_of_holds gDefs (F + 1) c _ _ _ _
    (valN_add _ _ _ _ _ _ _ (pvalue "maskBits") ka) (vv "trunc") hm
  have ht := le_of_holds gDefs (F + 1) c _ _ _ _ (vv "trunc") (pvalue "f") hf
  omega

/-- The old guard allowed this overflow even for a contribution of one.
It budgeted only the arithmetic contribution, although the mask shares its accumulator. -/
theorem omitted_mask_overflow :
    0 < (24 : Nat) ∧ 24 ≤ 24 + 1 ∧
      2 * 9 * 730294 < 14000000 ∧ 14000000 ≤ 2 ^ 24 ∧
      2 ^ 24 - 1 < 2 ^ 24 ∧ 1 ≤ 2 * 9 * 730294 ∧
      2 ^ 24 ≤ (2 ^ 24 - 1) + 1 := by norm_num

#verify_clean mask_guard_of_top
#verify_clean mask_guard_of_arithmetic
#verify_clean truncated_modulus_value
#verify_clean no_wrap_of_top
#verify_clean mtrunc_pos_of_holds
#verify_clean mtrunc_pos_of_top
#verify_clean mtrunc_pos_of_approx
#verify_clean mtrunc_pos_of_primes
#verify_clean mtrunc_pos_of_one_prime
#verify_clean omitted_mask_overflow
end FormalRV.Audit.Gidney2025.HoareMaskAdmission
