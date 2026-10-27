import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Approx
import FormalRV.QParamSpec.Congr.DefEnvCongr

/-!
# Admission bounds on the accumulator modulus `trunc`

This module reads the rows' bounds on the accumulator modulus `trunc`: the mask fits below it
(`2^maskBits ≤ trunc`, `maskLimit`, `mask_guard_of_top`), it fits the `f`-bit register (`trunc ≤ 2^f`),
and it is at least the truncated modulus (`Mtrunc(modN, shT) ≤ trunc`, `mtruncLe`, finding S2), which is
positive (`mtruncPos`); the top row pins `trunc = Mtrunc(modN, shT)` (`trunc_eq_of_top`).
`truncated_modulus_value` evaluates `Mtrunc(modN, shT)` to `modN // 2^shT`, and the `_of_top`,
`_of_approx`, `_of_primes` and `_of_one_prime` lemmas read the conjuncts off the rows of `gidney2025`,
`gApproxModexp`, `gPrimes` and `gOnePrime`. The accumulator is a word modulo `trunc`, so the rows state
no contribution budget; these are admission facts, not success-probability assumptions.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareMaskAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)

def modulusTrunc : SExpr := .app "Mtrunc" [.var "modN", .var "shT"]
/-- The mask fits below the accumulator modulus. -/
def maskLimit : SProp' := .cmp .le (.pow (.lit 2) (.var "maskBits")) (.var "trunc")

/-- This exact admission condition occurs in both actual parsed rows. -/
theorem mask_guard_of_top (de : DefEnv) (F : Nat) (c : Ctx)
    (htop : SProp'.holds de F c gTopReq.requires) : SProp'.holds de F c maskLimit := by
  unfold gTopReq at htop
  simp only [maskLimit, SProp'.holds] at htop ⊢
  tauto

theorem mask_guard_of_arithmetic (de : DefEnv) (F : Nat) (c : Ctx)
    (hreq : SProp'.holds de F c ResourceProof.gApproxReq.requires) :
    SProp'.holds de F c maskLimit := by
  unfold ResourceProof.gApproxReq at hreq
  simp only [maskLimit, SProp'.holds] at hreq ⊢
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

/-- The `requires` conjunct `Mtrunc(modN, shT) ≤ trunc` of the rows of `gApproxModexp`, `gPrimes`
and `gOnePrime` (2026-10-10, finding S2): the accumulator modulus is at least the truncated
modulus, so every table contribution, a residue of `Mtrunc(modN, shT)`, is a residue of `trunc`. -/
def mtruncLe : SProp' := .cmp .le modulusTrunc (.var "trunc")

/-- The conjunct, decoded: `modN / 2^shT ≤ trunc`. -/
theorem mtrunc_le_of_holds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (h : SProp'.holds gDefs (F + 1) c mtruncLe) : v "modN" / 2 ^ v "shT" ≤ v "trunc" :=
  le_of_holds _ _ _ _ _ _ _ (truncated_modulus_value F c _ _ (hv "modN") (hv "shT"))
    (valN_var _ _ _ _ _ (hv "trunc")) h

theorem mtrunc_le_of_primes (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c ResourceProof.gPrimesReq.requires) :
    v "modN" / 2 ^ v "shT" ≤ v "trunc" := by
  apply mtrunc_le_of_holds F c v hv
  unfold ResourceProof.gPrimesReq at hreq
  simp only [mtruncLe, modulusTrunc, SProp'.holds] at hreq ⊢
  tauto

theorem mtrunc_le_of_one_prime (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds gDefs (F + 1) c ResourceProof.gOnePrimeReq.requires) :
    v "modN" / 2 ^ v "shT" ≤ v "trunc" := by
  apply mtrunc_le_of_holds F c v hv
  unfold ResourceProof.gOnePrimeReq at hreq
  simp only [mtruncLe, modulusTrunc, SProp'.holds] at hreq ⊢
  tauto

/-- The top row pins the accumulator modulus to the truncated modulus:
`trunc = Mtrunc(modN, shT)` (2026-10-10, finding S2; the paper's accumulator modulo `N >> t`). -/
theorem trunc_eq_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs (F + 1) c gTopReq.requires) :
    v "trunc" = v "modN" / 2 ^ v "shT" := by
  have h : SProp'.holds gDefs (F + 1) c (.cmp .eq (.var "trunc") modulusTrunc) := by
    unfold gTopReq at htop
    simp only [modulusTrunc, SProp'.holds] at htop ⊢
    tauto
  exact eq_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "trunc"))
    (truncated_modulus_value F c _ _ (hv "modN") (hv "shT")) h

#verify_clean mask_guard_of_top
#verify_clean mask_guard_of_arithmetic
#verify_clean truncated_modulus_value
#verify_clean mtrunc_pos_of_holds
#verify_clean mtrunc_pos_of_top
#verify_clean mtrunc_pos_of_approx
#verify_clean mtrunc_pos_of_primes
#verify_clean mtrunc_pos_of_one_prime
#verify_clean mtrunc_le_of_holds
#verify_clean mtrunc_le_of_primes
#verify_clean mtrunc_le_of_one_prime
#verify_clean trunc_eq_of_top
end FormalRV.Audit.Gidney2025.HoareMaskAdmission
