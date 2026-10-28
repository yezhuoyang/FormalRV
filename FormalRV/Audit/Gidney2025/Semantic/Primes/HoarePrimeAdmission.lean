import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Approx
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables
import FormalRV.Verifier.ProofGate

/-!
# Prime-array admission from the top guard

This module derives the prime-array admission from the canonical program's source clause. Values are read
through the shared expression interpreter and the existing `pAt` bridge; the primes are the instance's table
`Pmod` (`HoareDlogTables.Tables`). `prime_values_of_top` derives the widths and array values each prime
iteration uses from the program guard, with each prime bounded by `pAt(i) - 1 < 2^cl`; `prime_fermat_of_top`
reads Fermat at every prime index off the parsed top `requires`; and `zero_prime_entry_rejected` checks that
a nonempty program cannot admit a zero first prime-array entry.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoarePrimeAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq gApproxReq gPrimesReq pAt_app_value)
open HoareDlogTables

def primeFields : SProp' :=
  .and (.cmp .le (.lit 2) (.app "pAt" [.var "i"]))
  (.and (.cmp .lt (.sub (.app "pAt" [.var "i"]) (.lit 1)) (.pow (.lit 2) (.var "cl")))
  (.and (.cmp .le (.app "pAt" [.var "i"]) (.pow (.lit 2) (.var "ell")))
  (.and (.cmp .eq (.idx "Pmod" (.var "i")) (.app "pAt" [.var "i"]))
    (.cmp .eq (.idx "Pm1" (.var "i")) (.sub (.app "pAt" [.var "i"]) (.lit 1))))))

def primeClause : SProp' := .allLt "i" (.var "P") primeFields

/-- The exact same prime fields occur in both arithmetic callees. -/
theorem prime_clause_of_top (de : DefEnv) (F : Nat) (c : Ctx)
    (htop : SProp'.holds de F c gTopReq.requires) : SProp'.holds de F c primeClause := by
  unfold gTopReq at htop
  simp only [primeClause, primeFields, SProp'.holds] at htop ⊢
  intro i hi
  repeat' first
    | (have hp := hfield i hi
       exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
    | obtain ⟨hfield, htop⟩ := htop

theorem prime_clause_of_callees (de : DefEnv) (F : Nat) (c : Ctx) :
    (SProp'.holds de F c gApproxReq.requires → SProp'.holds de F c primeClause) ∧
      (SProp'.holds de F c gPrimesReq.requires → SProp'.holds de F c primeClause) := by
  constructor <;> intro hreq
  · unfold gApproxReq at hreq
    simp only [primeClause, primeFields, SProp'.holds] at hreq ⊢
    intro i hi
    repeat' first
      | (have hp := hfield i hi
         exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
      | obtain ⟨hfield, hreq⟩ := hreq
  · unfold gPrimesReq at hreq
    simp only [primeClause, primeFields, SProp'.holds] at hreq ⊢
    intro i hi
    repeat' first
      | (have hp := hfield i hi
         exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
      | obtain ⟨hfield, hreq⟩ := hreq

/-- Widths and actual array values used by each prime iteration follow from the
program guard. There is no separately assumed array-correctness premise.  The prime values are
the instance's table `T.pr` (`pAt(i) = Pmod[i]`). -/
theorem prime_values_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (htop : SProp'.holds gDefs (F + 2) c gTopReq.requires) :
    ∀ i < v "P", 2 ≤ T.pr i ∧ T.pr i - 1 < 2 ^ v "cl" ∧ T.pr i ≤ 2 ^ v "ell" ∧
      toN (c.lookupArr "Pmod" i) = T.pr i ∧ toN (c.lookupArr "Pm1" i) = T.pr i - 1 := by
  have hfields := prime_clause_of_top gDefs (F + 2) c htop
  intro i hi
  have hi' : i < toN (SExpr.evalF gDefs (F + 2) c (.var "P")) := by
    simpa only [evalF_var_any, hv, toN_natCast] using hi
  have hf := hfields i hi'
  let cc := c.withVar "i" (i : ℂ)
  have hpi := pAt_app_value F cc (.var "i") i
    (by simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]) T.pr hT.1
  have hcl : cc.lookupVar "cl" = (v "cl" : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using hv "cl"
  have hell : cc.lookupVar "ell" = (v "ell" : ℂ) := by
    simpa [cc, Ctx.withVar, Ctx.lookupVar] using hv "ell"
  have hiVal : cc.lookupVar "i" = (i : ℂ) := by simp [cc, Ctx.withVar, Ctx.lookupVar]
  have hpowcl := valN_pow gDefs (F + 2) cc (.lit 2) (.var "cl") 2 (v "cl")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hcl)
  have hpowell := valN_pow gDefs (F + 2) cc (.lit 2) (.var "ell") 2 (v "ell")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hell)
  change SProp'.holds gDefs (F + 2) cc primeFields at hf
  have h2 : 2 ≤ T.pr i := le_of_holds _ _ _ _ _ 2 (T.pr i) (evalF_lit_any _ _ _ _) hpi
    (by simp only [primeFields] at hf; exact hf.1)
  have hp1 : 1 ≤ T.pr i := by omega
  simp only [primeFields, SProp'.holds, CmpOp.rel, hpi, hpowcl, hpowell, evalF_idx_any,
    evalF_var_any, evalF_sub_any, evalF_lit_any, hiVal, toN_natCast,
    ← Nat.cast_sub hp1, toI_natCast] at hf
  rcases hf with ⟨-, hclt, helt, hpm, hpm1⟩
  refine ⟨h2, by exact_mod_cast hclt, by exact_mod_cast helt, ?_, ?_⟩
  · exact congrArg Int.toNat hpm
  · exact congrArg Int.toNat hpm1

/-- The prime clause's Fermat field, as the top `requires` states it at every prime index. -/
def primeFermat : SProp' := .allLt "i" (.var "P")
  (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"], .sub (.app "pAt" [.var "i"]) (.lit 1),
    .app "pAt" [.var "i"]]) (.lit 1))

theorem prime_fermat_clause_of_top (de : DefEnv) (F : Nat) (c : Ctx)
    (htop : SProp'.holds de F c gTopReq.requires) : SProp'.holds de F c primeFermat := by
  unfold gTopReq at htop
  simp only [primeFermat, SProp'.holds] at htop ⊢
  intro i hi
  repeat' first
    | (have hp := hfield i hi
       exact hp.2.2.2.2.2.1)
    | obtain ⟨hfield, htop⟩ := htop

/-- Fermat at every prime index, read off the parsed top `requires` (it is a fact of the
instance, no longer of a fixed table). -/
theorem prime_fermat_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (htop : SProp'.holds gDefs (F + 3) c gTopReq.requires) :
    ∀ i < v "P", T.gr i ^ (T.pr i - 1) % T.pr i = 1 := by
  intro i hi
  have h2 := (prime_values_of_top (F + 1) c v hv T hT htop i hi).1
  have hf := prime_fermat_clause_of_top gDefs (F + 3) c htop i
    (by simpa only [evalF_var_any, hv, toN_natCast] using hi)
  let cc := c.withVar "i" (i : ℂ)
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.withVar, Ctx.lookupVar]
  have hp := pAt_app_value F cc (.var "i") i (vi _) T.pr hT.1
  have hg := HoarePrimeArithmetic.gpAt_app_value F cc (.var "i") i (vi _) T.gr hT.2.1
  have hr := HoarePrimeArithmetic.powMod_app_value (F + 2) cc _ _ _ (T.gr i) (T.pr i - 1)
    (T.pr i) hg (valN_sub _ _ _ _ _ _ 1 hp (evalF_lit_any _ _ _ _) (by omega)) hp (by omega)
  exact_mod_cast eq_of_holds _ _ _ _ _ _ _ hr (evalF_lit_any _ _ _ _) hf

/-- Regression: a nonempty program cannot admit a zero first prime-array entry.
The former top guard imposed no condition on this array at all. -/
theorem zero_prime_entry_rejected (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (hP : 0 < v "P")
    (hzero : c.lookupArr "Pmod" 0 = 0) :
    ¬ SProp'.holds gDefs (F + 2) c gTopReq.requires := by
  intro htop
  have hfields := prime_clause_of_top gDefs (F + 2) c htop
  have hi' : 0 < toN (SExpr.evalF gDefs (F + 2) c (.var "P")) := by
    simpa only [evalF_var_any, hv, toN_natCast] using hP
  have hf := hfields 0 hi'
  let cc := c.withVar "i" ((0 : ℕ) : ℂ)
  change SProp'.holds gDefs (F + 2) cc primeFields at hf
  have hpi : SExpr.evalF gDefs (F + 2) cc (.app "pAt" [.var "i"]) = ((0 : ℕ) : ℂ) := by
    obtain ⟨d, hfind, hparams, hbody⟩ := ResourceProof.gPAt_lookup
    rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) cc "pAt" "pAt" [.var "i"] d hfind, hparams, hbody]
    set c1 : Ctx := { cc with vars :=
      (["i"].zip ([SExpr.var "i"].map (fun a => SExpr.evalF gDefs (F + 1) cc a))) ++ cc.vars }
      with hc1
    have hiv : c1.lookupVar "i" = ((0 : ℕ) : ℂ) := by
      rw [hc1]; simp [Ctx.lookupVar, cc, Ctx.withVar, evalF_var_any]
    rw [evalF_idx_any, evalF_var_any, hiv, toN_natCast,
      Nat.cast_zero]
    exact hzero
  have h2 := le_of_holds _ _ _ _ _ 2 0 (evalF_lit_any _ _ _ _) hpi
    (by simp only [primeFields] at hf; exact hf.1)
  omega

#verify_clean prime_clause_of_top
#verify_clean prime_clause_of_callees
#verify_clean prime_values_of_top
#verify_clean prime_fermat_clause_of_top
#verify_clean prime_fermat_of_top
#verify_clean zero_prime_entry_rejected
end FormalRV.Audit.Gidney2025.HoarePrimeAdmission
