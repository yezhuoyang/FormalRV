import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunA

/-!
# Third call of the framed `gOnePrime` body on its master family

This module runs the framed `gOnePrime` body's third call on its master family (`run3`): the loop branches
on its given records, writing the residue `py3 y` and the reading, with the reading's sign.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv givenW lab0 outLab endN draft l3Defs rowFuel outWires savedN)
open HoareLoop1Coherent (dl)
open HoareUnloop3Coherent (oldN)

section runA3
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv) (md : Nat)
  (cc3 : Ctx) (hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ))
  (ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) (hT3 : TB.At cc3)
  (hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F (Symbolic.Env.update (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires)
  (hrb3 : cc3.recBase = w3v TB v "top") (G3 : L3Geo (w3v TB v)) (hend3 : endN (w3v TB v) ≤ w3v TB v "recBase")
  (R3 : L3Rel v (w3v TB v))
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dA : Nat → Nat)
  (hp : 0 < TB.pr (v "i") ∧ TB.pr (v "i") ≤ 2 ^ v "ell") (hW3a : 2 ≤ v "W3a")

include h R3 in
/-- the first two loops' records are the third loop's spectators -/
theorem B2_spect (x : Nat) (hx : v "cb" ≤ x ∧ x < cb3 v) : Spect3 (w3v TB v) x := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.top_dim
  have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc : cb3 v ≤ v "cb" + pW v := by unfold cb3 cb2 pW; omega
  have := R3.pp_top; have := R3.addr_pp; have := R3.dlogw; have := R3.saved
  have p2 := Nat.two_pow_pos (2 * v "w3")
  unfold Spect3
  rw [R3.dim, R3.cb, R3.recb, R3.pp, R3.w3, R3.addr, R3.help, R3.res, R3.dlog, R3.W3a]
  omega

include h R3 hv3 ht3 hT3 hr3 hrb3 G3 hend3 hp hW3a in
/-- the third loop on the master family -/
theorem run3 (B2 : List Nat) (hB2 : ∀ x ∈ B2, v "cb" ≤ x ∧ x < cb3 v)
    (rho2 : DensityMat (v "dim"))
    (I2 : BrInv [] B2 S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0) rho2) :
    BrInv ([] ++ givenW (w3v TB v)) (restWires (v "dim") (outWires (w3v TB v)) ++ B2) S
      (fun M x ↦ a x * l3κ TB (Symbolic.Env.update (w3v TB v) "rec" M)
        (E2 v aenv md dA x.2.1 % 2 ^ (v "W3a" * v "w3")))
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2
        (py3 TB v aenv md dA x.2.1) M)
      (c_eval (HoareLoop3A2ParentContract.command (w3v TB v) aenv) rho2) := by
  have := h.top_dim; have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc : cb3 v ≤ v "cb" + pW v := by unfold cb3 cb2 pW; omega
  have hdl (x : Nat × Nat × Nat) : ∀ c, c < w3v TB v "W3a" * w3v TB v "w3" →
      oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0
        (w3v TB v "dlogBase" + 1 + 3 * c) = (E2 v aenv md dA x.2.1).testBit c := by
    intro c hc'
    have := h.exp_dlog; have := h.dlog_acc; have := R3.dlogw
    rw [R3.W3a, R3.w3] at hc'
    rw [R3.dlog]
    have hn : v "dlogBase" + 1 + 3 * c ∉ givenW (w3v TB v) := fun hm ↦ by
      have := wpos_top v (w3v TB v) h R3 _ hm; have := h.res_help; have := h.help_addr
      have := h.addr_top; have := h.acc_res; omega
    unfold oneLab
    rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega)]
    congr 1
    omega
  have I3 := l3_stage F cc3 (w3v TB v) aenv hv3 ht3 TB hT3 hr3 hrb3 G3 hend3 [] B2 (by simp)
    (fun x hx ↦ by have := hB2 x hx; rw [R3.dim]; omega) (by simp)
    (fun x hx ↦ B2_spect TB v h R3 x (hB2 x hx)) (by simp) S (fun _ ↦ a) _ rho2 I2
    (fun m _ x hx ↦ by
      have hA := l3_cadm (w3v TB v)
        (oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0)
        (fun q _ hZ ↦ l3_zero v (w3v TB v) h R3 x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 q hZ)
      exact ⟨(Finset.mem_product.mp hA.1).2, fun q hq ↦ hA.2 q hq⟩)
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I3 (fun x hx ↦ by
      rw [List.nil_append] at hx; exact G3.given_dim x hx)
    (fun M _ x _ ↦ ?_) (fun M _ x _ q hq ↦ ?_)
  · simp only [List.length_nil, pow_zero, Nat.div_one]
    rw [canon3_dlog (w3v TB v) _ _ (hdl x)]
    rfl
  · simp only [List.length_nil, pow_zero, Nat.div_one]
    have hpy : oldN TB (w3v TB v "w3") (w3v TB v "i")
        (canon3 (w3v TB v) (oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0)).2
        (w3v TB v "W3a" - 2) = py3 TB v aenv md dA x.2.1 := by
      rw [canon3_dlog (w3v TB v) _ _ (hdl x)]
      show oldN TB (v "w3") (v "i") (E2 v aenv md dA x.2.1 % 2 ^ (v "W3a" * v "w3"))
        (v "W3a" - 2) = oldN TB (v "w3") (v "i") (E2 v aenv md dA x.2.1) (v "W3a" - 2)
      rw [show v "W3a" * v "w3" = (v "W3a" - 2 + 2) * v "w3" by
        congr 1; omega, oldN_mod]
    have hpl : py3 TB v aenv md dA x.2.1 < 2 ^ (v "ell" + 1) := by
      unfold py3 oldN
      exact lt_of_lt_of_le (Nat.mod_lt _ hp.1)
        (le_trans hp.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hpy]
    exact l3_move v (w3v TB v) h R3 x.1 x.2.1 _ x.2.2 M _ hpl q (by rw [← R3.dim]; exact hq)

end runA3

#verify_clean B2_spect
#verify_clean run3

end FormalRV.Audit.Gidney2025.OnePrimeFramed
