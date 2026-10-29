import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunC
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunA2

/-!
# End of the framed `gOnePrime` body on its master family

This module finishes the framed `gOnePrime` body on its master family (`run6`): the branches of the third
loop's records, at the reading's own sign, merge once the records are forgotten, and the reverse second loop
then returns the dlog word to `D1 y`, leaving the master family `L5` holding the prime's outputs. `W_clean`
shows that the third loop's records lie off the master family's named words.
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
open HoareLoop3Coherent (BrInv givenW keyBranch nRec)
open HoareLoop1Coherent (dl)
open HoareLoop4LawNumeric (bindValues)

/-- replacing the low `m` bits of a word below `2^D` keeps it below `2^D` -/
theorem low_replace_lt (x r m D : Nat) (hx : x < 2 ^ D) (hm : m ≤ D) (hr : r < 2 ^ m) :
    x - x % 2 ^ m + r < 2 ^ D := by
  have e := Nat.div_add_mod x (2 ^ m)
  have h4 : 2 ^ m * 2 ^ (D - m) = 2 ^ D := by rw [← pow_add, Nat.add_sub_cancel' hm]
  have h2 : x / 2 ^ m < 2 ^ (D - m) :=
    Nat.div_lt_of_lt_mul (by rw [h4]; exact hx)
  have h3 : 2 ^ m * (x / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ (D - m) := Nat.mul_le_mul_left _ h2
  rw [mul_add, mul_one, h4] at h3
  omega

theorem loop2StepNat_lt (cl md x n D : Nat) (hx : x < 2 ^ D) (hn : n + 1 ≤ D) :
    Loop2Arith.loop2StepNat cl md x n < 2 ^ D := by
  have hs : Loop2Arith.l2subNat cl md x n < 2 ^ D := low_replace_lt _ _ _ _ hx hn
    (Nat.mod_lt _ (Nat.two_pow_pos _))
  unfold Loop2Arith.loop2StepNat Loop2Arith.l2fixNat
  split_ifs
  · exact low_replace_lt _ _ _ _ hs (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))
  · exact hs

theorem valT_lt (D cl md x0 : Nat) (hx : x0 < 2 ^ D) (hD : 1 ≤ D) :
    ∀ k, HoareLoop2Coherent.valT D cl md x0 k < 2 ^ D
  | 0 => hx
  | k + 1 => loop2StepNat_lt _ _ _ _ _ (valT_lt D cl md x0 hx hD k) (by omega)

section runD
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

/-- the master family with no records read -/
noncomputable def L5 (x : Nat × Nat × Nat) : Nat → Bool :=
  oneLab v [] x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x) 0 0

include h R3 in
/-- the third loop's records lie off the master family's named words -/
theorem W_clean (x : Nat × Nat × Nat) (w : Nat) (hw : w ∈ givenW (w3v TB v)) :
    L5 v aenv md dA A4 x w = false := by
  have ht := wpos_top v (w3v TB v) h R3 w hw
  have := h.top_cb; have := h.rb_top; have hb := one_prime_band v h; have hr := rb_ge' v h
  have hc : cb4 v ≤ v "cb" + pW v := by unfold cb4 cb3 cb2 pW; omega
  have : cb3 v ≤ cb4 v := by unfold cb4; omega
  have : v "cb" ≤ cb3 v := by unfold cb3 cb2; omega
  have := R3.saved; have := R3.span; have := R3.mz; have := R3.mz_lo
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have := h.exp_dlog; have := h.dlog_acc; have := h.acc_res; have := h.res_help
  have := h.help_addr; have := h.addr_top
  unfold L5 oneLab
  rw [if_neg (List.not_mem_nil)]
  rcases R3.wpos w hw with h1 | h1 <;> simp (disch := omega) only [if_pos, if_neg, ite_self]

include h R3 hv6 hr6 hS hmd in
/-- the records merge, and the reverse second loop returns the dlog word -/
theorem run6 (B5 : List Nat) (hB5 : ∀ x ∈ B5, v "cb" ≤ x ∧ x < cb6 v)
    (hWB5 : ∀ x ∈ B5, ∀ q ∈ givenW (w3v TB v), q ≠ x)
    (hWd : ∀ x ∈ givenW (w3v TB v), x < v "dim") (rho5 : DensityMat (v "dim"))
    (I5 : BrInv (givenW (w3v TB v)) B5 S (fun M x ↦ κrec (w3v TB v) M * a x)
      (fun M x ↦ oneLab v (givenW (w3v TB v)) x.1 x.2.1 (E2 v aenv md dA x.2.1) (A4 x) 0 M) rho5) :
    BrInv [] (restWires (v "dim") (Ket.wires gDefs (HoareUnloop2Coherent.fuel F (v "D") (v "cl"))
        c6 (HoareUnloop2Coherent.family HoareUnloop2Coherent.output)) ++ (givenW (w3v TB v) ++ B5))
      S (fun _ ↦ a)
      (fun _ x ↦ oneLab v [] x.1 x.2.1 (D1 v aenv dA x.2.1) (A4 x) 0 0)
      (c_eval (HoareUnloop2Coherent.command (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb6 v))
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
      rw [if_neg hw, if_neg (List.not_mem_nil)])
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
  have I6 := u2_stage F c6 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb6 v) hv6 hr6 []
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
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I6 (by simp) (fun _ _ _ _ ↦ rfl)
    (fun m _ x hx q hq ↦ ?_)
  obtain ⟨hy, hd, hD⟩ := hS x hx
  have hD1 : D1 v aenv dA x.2.1 < 2 ^ v "D" := lt_of_lt_of_le hD hmd
  have hE : E2 v aenv md dA x.2.1 < 2 ^ (v "D" + 2) :=
    lt_of_lt_of_le (valT_lt _ _ _ _ hD1 (by have := h.clD; have := h.cl2; omega) _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact u2_move v h [] (cb6 v) hc1 hc2 hWnil x.1 x.2.1 _ (A4 x) 0 0 md hE
    (D1 v aenv dA x.2.1) (HoareLoop2Coherent.valT_eq_foldl _ _ _ _ _) q hq

end runD

#verify_clean run6

end FormalRV.Audit.Gidney2025.OnePrimeFramed

