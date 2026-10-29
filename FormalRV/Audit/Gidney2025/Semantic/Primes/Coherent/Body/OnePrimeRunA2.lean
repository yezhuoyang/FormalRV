import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunA

/-!
# Second call of the framed `gOnePrime` body on its master family

This module runs the framed `gOnePrime` body's second loop on its master family (`run2`), with the record
band ordering it needs (`cb_order`).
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
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open ResourceProof (gDefs gL1Req)
open HoareLoop3Coherent (BrInv givenW lab0 outLab endN draft l3Defs rowFuel outWires savedN)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1Coherent (lab dl)
open HoareLoop4LawNumeric (bindValues)

section runA2
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv)
  (c2 : Ctx) (md : Nat)
  (hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v))
  (hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl")) (ampC c2 α)
    HoareLoop2Coherent.loopRow.requires)
  (cc3 : Ctx) (hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ))
  (ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F (bindValues (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires)
  (hrb3 : cc3.recBase = w3v TB v "top") (G3 : L3Geo (w3v TB v)) (hend3 : endN (w3v TB v) ≤ w3v TB v "recBase")
  (R3 : L3Rel v (w3v TB v))
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dA : Nat → Nat)
  (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ dA x.2.1 < 2 ^ v "D" ∧
    dl (w1v v) (arrAt aenv "Tanf") (v "W1") (dA x.2.1) x.2.1 < md * 2 ^ (v "D" - v "cl"))
  (hmd : md * 2 ^ (v "D" - v "cl") ≤ 2 ^ v "D")

theorem cb_order : v "cb" ≤ cb2 v ∧ cb2 v + l2W v = cb3 v ∧ cb3 v ≤ cb4 v ∧
    cb4 v ≤ v "cb" + pW v := by
  unfold cb4 cb3 cb2 pW; omega

include h R3 in
/-- the third loop's records avoid the second loop's region -/
theorem W_off_reg2 (q : Nat) (hq : q ∈ givenW (w3v TB v)) :
    ¬ Reg2 (v "D") (v "cl") (v "dlogBase") (cb2 v) q := by
  have := h.dlog_acc; have := h.acc_res; have := h.res_help; have := h.help_addr
  have := h.addr_top; have := h.top_cb; have hc := cb_order v
  have hr := rb_ge' v h; have hb := one_prime_band v h
  have hw := R3.wpos q hq; have := R3.mz_lo; have := R3.mz; have := R3.saved
  have hl2 : l2W v = (v "D" - v "cl") * (v "D" + v "cl" - 2) := rfl
  unfold Reg2
  rcases hw with hw | hw <;> omega

include h R3 hS hmd hv2 hr2 in
/-- the second loop on the master family -/
theorem run2 (B1 : List Nat) (hB1 : ∀ x ∈ B1, v "cb" ≤ x ∧ x < cb2 v)
    (rho1 : DensityMat (v "dim"))
    (I1 : BrInv [] B1 S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (D1 v aenv dA x.2.1) x.2.2 0 0) rho1) :
    BrInv [] (restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++ B1) S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0)
      (c_eval (HoareLoop2Coherent.command (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v))
        rho1) := by
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.top_dim
  have hc := cb_order v; have hb := one_prime_band v h; have hr := rb_ge' v h
  have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hc1 : v "cb" ≤ cb2 v := hc.1
  have hc2 : cb2 v + l2W v ≤ v "cb" + pW v := by omega
  have hW := W_off_reg2 TB v h R3
  have hBreg (x : Nat) (hx : x ∈ B1) : ¬ Reg2 (v "D") (v "cl") (v "dlogBase") (cb2 v) x := by
    have := hB1 x hx; unfold Reg2; omega
  have I2 := l2_stage F c2 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v) hv2 hr2 [] B1
    (by simp) (fun x hx ↦ by have := hB1 x hx; omega) (by simp) hBreg (by simp) S (fun _ ↦ a)
    _ rho1 I1 (fun m _ x hx ↦ by
      obtain ⟨hy, hd, hD⟩ := hS x hx
      have hD2 : D1 v aenv dA x.2.1 < 2 ^ (v "D" + 2) :=
        lt_of_lt_of_le (lt_of_lt_of_le hD hmd) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact l2_adm v h _ (cb2 v) hc1 hc2 hW x.1 x.2.1 _ x.2.2 0 0 md hD2 hD)
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 (by simp) (fun _ _ _ _ ↦ rfl) (fun m _ x hx q hq ↦ ?_)
  obtain ⟨hy, hd, hD⟩ := hS x hx
  have hD2 : D1 v aenv dA x.2.1 < 2 ^ (v "D" + 2) :=
    lt_of_lt_of_le (lt_of_lt_of_le hD hmd) (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact l2_move v h _ (cb2 v) hc1 hc2 hW x.1 x.2.1 _ x.2.2 0 0 md hD2 q hq

end runA2

#verify_clean run2

end FormalRV.Audit.Gidney2025.OnePrimeFramed
