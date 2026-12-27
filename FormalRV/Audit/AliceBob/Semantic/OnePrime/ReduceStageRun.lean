import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReduceStage
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunD

/-!
# `abReduce` and `abUnreduce` on the master family of one prime

This module runs the lowered bodies of `abReduce` and `abUnreduce` on the master family of the one-prime
body. `reduce_run` carries the branch invariant whose labels hold the dlog word `D1 y` to the invariant
whose labels hold `E2 y`, the word after the `D - cl` reduction steps, with the records of `abReduce`
forgotten. `unreduce_run` first merges the branches of the third loop's records, at the reading's own
sign, once those records are forgotten; `abUnreduce` then returns the dlog word to `D1 y`.

Both are the stages `reduce_stage` and `unreduce_stage` at the master label `oneLab`. The master family,
its geometry `OPGeo`, the words `D1` and `E2`, the label lemmas `l2_adm`, `l2_move`, `u2_adm`, `u2_move`,
the record merge `merge_records_signed` and the facts `cb_order`, `W_off_reg2`, `W_clean` are Gidney2025's.

It follows Gidney2025's `OnePrimeRunA2` (`run2`) and `OnePrimeRunD` (`run6`), which prove the two
statements for the lowered bodies of `gLoop2` and `gUnloop2`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareDlogTables (Tables)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.HoareLoop3Coherent (BrInv givenW keyBranch nRec)
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent (dl)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (ampC Reg2 OPGeo L3Rel w3v w1v oneLab D1 E2 cb2 cb3 cb4
  cb5 cb6 l2W pW rs κrec κrec_norm L5 W_clean W_off_reg2 cb_order cb6_end rb_ge' one_prime_band wpos_top
  valT_lt l2_adm l2_move u2_adm u2_move)

section reduce
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv)
  (c2 : Ctx) (md : Nat)
  (hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v))
  (hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl")) (ampC c2 α)
    HoareLoop2Coherent.loopRow.requires)
  (R3 : L3Rel v (w3v TB v))
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dA : Nat → Nat)
  (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ dA x.2.1 < 2 ^ v "D" ∧
    dl (w1v v) (arrAt aenv "Tanf") (v "W1") (dA x.2.1) x.2.1 < md * 2 ^ (v "D" - v "cl"))
  (hmd : md * 2 ^ (v "D" - v "cl") ≤ 2 ^ v "D")

include h R3 hS hmd hv2 hr2 in
/-- `abReduce` on the master family -/
theorem reduce_run (B1 : List Nat) (hB1 : ∀ x ∈ B1, v "cb" ≤ x ∧ x < cb2 v)
    (rho1 : DensityMat (v "dim"))
    (I1 : BrInv [] B1 S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (D1 v aenv dA x.2.1) x.2.2 0 0) rho1) :
    BrInv [] (restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl")) c2
        (HoareLoop2Coherent.family HoareLoop2Coherent.output)) ++ B1) S (fun _ ↦ a)
      (fun _ x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) x.2.2 0 0)
      (c_eval (Reduce.command (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v))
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
  have I2 := reduce_stage F c2 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v) hv2 hr2 [] B1
    (by simp) (fun x hx ↦ by have := hB1 x hx; omega) (by simp) hBreg (by simp) S (fun _ ↦ a)
    _ rho1 I1 (fun m _ x hx ↦ by
      obtain ⟨hy, hd, hD⟩ := hS x hx
      have hD2 : D1 v aenv dA x.2.1 < 2 ^ (v "D" + 2) :=
        lt_of_lt_of_le (lt_of_lt_of_le hD hmd) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact l2_adm v h _ (cb2 v) hc1 hc2 hW x.1 x.2.1 _ x.2.2 0 0 md hD2 hD)
  refine HoareLoop3Coherent.brInv_congr I2 (by simp) (fun _ _ _ _ ↦ rfl) (fun m _ x hx q hq ↦ ?_)
  obtain ⟨hy, hd, hD⟩ := hS x hx
  have hD2 : D1 v aenv dA x.2.1 < 2 ^ (v "D" + 2) :=
    lt_of_lt_of_le (lt_of_lt_of_le hD hmd) (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact l2_move v h _ (cb2 v) hc1 hc2 hW x.1 x.2.1 _ x.2.2 0 0 md hD2 q hq

end reduce

#verify_clean reduce_run

section unreduce
variable (TB : Tables) (v : String → Nat) (h : OPGeo v) (F : Nat) (aenv : ArrEnv)
  (c6 : Ctx) (md : Nat)
  (hv6 : HoareUnloop2Coherent.Values c6 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb6 v))
  (hr6 : ∀ α, SProp'.holds gDefs (HoareUnloop2Coherent.fuel F (v "D") (v "cl")) (ampC c6 α)
    HoareUnloop2Coherent.loopRow.requires)
  (R3 : L3Rel v (w3v TB v))
  (S : Finset (Nat × Nat × Nat)) (a : Nat × Nat × Nat → ℂ) (dA : Nat → Nat)
  (hS : ∀ x ∈ S, x.2.1 < 2 ^ v "m" ∧ dA x.2.1 < 2 ^ v "D" ∧
    dl (w1v v) (arrAt aenv "Tanf") (v "W1") (dA x.2.1) x.2.1 < md * 2 ^ (v "D" - v "cl"))
  (hmd : md * 2 ^ (v "D" - v "cl") ≤ 2 ^ v "D")
  (A4 : Nat × Nat × Nat → Nat)

include h R3 hv6 hr6 hS hmd in
/-- the records merge, and `abUnreduce` returns the dlog word -/
theorem unreduce_run (B5 : List Nat) (hB5 : ∀ x ∈ B5, v "cb" ≤ x ∧ x < cb6 v)
    (hWB5 : ∀ x ∈ B5, ∀ q ∈ givenW (w3v TB v), q ≠ x)
    (hWd : ∀ x ∈ givenW (w3v TB v), x < v "dim") (rho5 : DensityMat (v "dim"))
    (I5 : BrInv (givenW (w3v TB v)) B5 S (fun M x ↦ κrec (w3v TB v) M * a x)
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x) 0 M) rho5) :
    BrInv [] (restWires (v "dim") (Ket.wires gDefs (HoareUnloop2Coherent.fuel F (v "D") (v "cl"))
        c6 (HoareUnloop2Coherent.family HoareUnloop2Coherent.output)) ++ (givenW (w3v TB v) ++ B5))
      S (fun _ ↦ a)
      (fun _ x ↦ oneLab v [] x.1 x.2.1 (D1 v aenv dA x.2.1) (A4 x) 0 0)
      (c_eval (Unreduce.command (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb6 v))
        rho5) := by
  have hlen : (givenW (w3v TB v)).length = nRec (w3v TB v) := by
    unfold givenW; rw [List.length_map, List.length_range]
  have hm := HoareOnePrimeCoherent.merge_records_signed (givenW (w3v TB v)) B5 hWd S a
    (κrec (w3v TB v)) (fun M _ ↦ by rw [hlen]; exact κrec_norm (w3v TB v) M) (L5 v aenv md dA A4)
    (fun x _ w hw ↦ W_clean TB v h aenv md R3 dA A4 x w hw)
    (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x) 0 M)
    (fun M _ x _ w _ hw ↦ by
      show oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x) 0 M w =
        L5 v aenv md dA A4 x w
      unfold L5 oneLab
      rw [ite_eq_right hw, ite_eq_right (List.not_mem_nil)])
    rho5 I5
  have I5' := HoareLoop1Coherent.brInv_start (givenW (w3v TB v) ++ B5) S a (L5 v aenv md dA A4)
    rho5 I5.pos hm
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top; have := h.top_cb; have := h.top_dim
  have hb := one_prime_band v h; have hr := rb_ge' v h
  have := h.recs_fit; have := h.rb_top; have := h.recTop_dim
  have hc6 := cb6_end v
  have hc1 : v "cb" ≤ cb6 v := by unfold cb6 cb5 cb4 cb3 cb2; omega
  have hc2 : cb6 v + l2W v ≤ v "cb" + pW v := hc6.le
  have hl2 : l2W v = (v "D" - v "cl") * (v "D" + v "cl" - 2) := rfl
  have hWnil : ∀ q ∈ ([] : List Nat), ¬ Reg2 (v "D") (v "cl") (v "dlogBase") (cb6 v) q :=
    fun q hq ↦ absurd hq List.not_mem_nil
  have hBreg (x : Nat) (hx : x ∈ givenW (w3v TB v) ++ B5) :
      ¬ Reg2 (v "D") (v "cl") (v "dlogBase") (cb6 v) x := by
    unfold Reg2
    rcases List.mem_append.mp hx with hx | hx
    · have := wpos_top v (w3v TB v) h R3 x hx
      have hc : cb4 v ≤ cb6 v := by unfold cb6 cb5; omega
      have := R3.saved; have := R3.mz; have := R3.mz_lo
      have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
      rcases R3.wpos x hx with h1 | h1 <;> omega
    · have := hB5 x hx; omega
  have I6 := unreduce_stage F c6 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb6 v) hv6 hr6 []
    (givenW (w3v TB v) ++ B5) (by simp) (fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · exact hWd x hx
      · have := hB5 x hx; omega) (by simp) hBreg (by simp) S (fun _ ↦ a) _ rho5 I5'
    (fun m _ x hx ↦ by
      obtain ⟨hy, hd, hD⟩ := hS x hx
      have hD1 : D1 v aenv dA x.2.1 < 2 ^ v "D" := lt_of_lt_of_le hD hmd
      have hE : E2 v aenv md dA x.2.1 < 2 ^ (v "D" + 2) :=
        lt_of_lt_of_le (valT_lt _ _ _ _ hD1 (by have := h.clD; have := h.cl2; omega) _)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact u2_adm v h [] (cb6 v) hc1 hc2 hWnil x.1 x.2.1 _ (A4 x) 0 0 md hE
        (D1 v aenv dA x.2.1) hD1 (HoareLoop2Coherent.valT_eq_foldl _ _ _ _ _))
  refine HoareLoop3Coherent.brInv_congr I6 (by simp) (fun _ _ _ _ ↦ rfl)
    (fun m _ x hx q hq ↦ ?_)
  obtain ⟨hy, hd, hD⟩ := hS x hx
  have hD1 : D1 v aenv dA x.2.1 < 2 ^ v "D" := lt_of_lt_of_le hD hmd
  have hE : E2 v aenv md dA x.2.1 < 2 ^ (v "D" + 2) :=
    lt_of_lt_of_le (valT_lt _ _ _ _ hD1 (by have := h.clD; have := h.cl2; omega) _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact u2_move v h [] (cb6 v) hc1 hc2 hWnil x.1 x.2.1 _ (A4 x) 0 0 md hE
    (D1 v aenv dA x.2.1) (HoareLoop2Coherent.valT_eq_foldl _ _ _ _ _) q hq

end unreduce

#verify_clean unreduce_run

end FormalRV.Audit.AliceBob.Semantic.OnePrime
