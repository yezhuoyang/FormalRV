/-
  FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous — G4: a GENUINE non-vacuity witness for the physical
  from-|0…0⟩ separating capstone `ge2021_realCircuit_multiRun_separating_end_to_end_phys`, with `EHNoWrap`
  PROVEN (not carried, not false).

  ⚠️ A prior draft here was VACUOUS (`witnessS` ℓ=4,m=2,d=3,r=4 had `EHNoWrap = 2^6+2^4·3 = 112 ≤ 4` FALSE);
  deleted.  The obstruction was the `EHWeldSetting` multiplicative-order fields (`h_r_period`, `h_r_minimal`) at
  the `EHNoWrap`-forced scale `r ≥ 984`, where `g^r` blows up in Nat form and `(g:ZMod N)^r` overflows `decide`'s
  recursion (linear `npowRec`).  This file supplies the missing TOOL — a fast (repeated-squaring, structural-fuel)
  `modPow` + its correctness `modPow_eq` + the Lucas order certificate `order_2_3599 : orderOf (2:ZMod 3599) =
  1740` (period `2^1740 ≡ 1` and `2^(1740/p) ≢ 1` for each prime `p ∈ {2,3,5,29}` of `1740 = 2²·3·5·29`).

  Instance: `N = 3599 = 61·59` (a=30, b'=29), `ℓ=3, m=6, s=8, d=59`, `g=2` (order `r=1740`), schedule `wEmax=10 >
  ℓ+m` (nX=nY=1), `wMmax=79 > cm+rest` (mulNumWin=1), `cm=66, rest=12, restDim=257, bits=414`.
      EHNoWrap `2^(3+6)+2^3·59 = 984 ≤ 1740` — PROVEN by `decide` (via the order certificate).

  `ge2021_realCircuit_phys_nonvacuous` takes ZERO hypotheses — ALL ~35 hypotheses of the physical capstone,
  INCLUDING `EHNoWrap`, are discharged — and yields the FULL physical separating success (positive mass ∧ real
  multi-run recovery of `d` ∧ RSA factor extraction).  The capstone is genuinely NON-VACUOUS.

  Kernel-clean: no `sorry`, no `native_decide` (kernel `decide` only), no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitPhys
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous

open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV cFlatV_normSq_sum)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys
  (ge2021_realCircuit_multiRun_separating_end_to_end_phys)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (ehInput_normSq_sum_eq_one)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)

set_option maxRecDepth 10000

/-! ### §1. A fast (structural-fuel repeated-squaring) modular exponentiation + its correctness. -/

/-- Structural (fuel-driven) fast modular exponentiation — REDUCES under kernel `decide` (unlike `^`+`%`). -/
def modPowF : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, n => 1 % n
  | fuel + 1, a, e, n =>
    if e = 0 then 1 % n else
      let h := modPowF fuel a (e / 2) n
      if e % 2 = 0 then (h * h) % n else ((h * h) % n * (a % n)) % n

def modPow (a e n : ℕ) : ℕ := modPowF (e + 1) a e n

theorem modPowF_eq : ∀ (fuel a e n : ℕ), e < 2 ^ fuel → modPowF fuel a e n = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero => intro a e n he; interval_cases e; simp [modPowF]
  | succ f ih =>
    intro a e n he; rw [modPowF]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [ih a (e / 2) n he2]
      by_cases hp : e % 2 = 0
      · rw [if_pos hp, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e from by omega]
      · rw [if_neg hp]
        have hodd : a ^ (e / 2) * a ^ (e / 2) * a = a ^ e := by
          rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e from by omega]
        have h1 : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n ≡ a ^ (e / 2) * a ^ (e / 2) [MOD n] :=
          (Nat.mod_modEq _ n).trans ((Nat.mod_modEq _ n).mul (Nat.mod_modEq _ n))
        have h2 := h1.mul (Nat.mod_modEq a n); rw [hodd] at h2; exact h2

/-- `modPow a e n = a^e % n` — correctness of the fast modpow (`e < 2^(e+1)`). -/
theorem modPow_eq (a e n : ℕ) : modPow a e n = a ^ e % n :=
  modPowF_eq (e + 1) a e n ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)))

/-- Nat.ModEq ↔ ZMod equality bridge at modulus 3599. -/
theorem bridge (s : ℕ) : ((2 : ZMod 3599) ^ s = 1) ↔ (2 ^ s ≡ 1 [MOD 3599]) := by
  rw [show ((2 : ZMod 3599) ^ s) = (((2 ^ s : ℕ)) : ZMod 3599) by push_cast; ring,
      show (1 : ZMod 3599) = (((1 : ℕ)) : ZMod 3599) by rw [Nat.cast_one], ZMod.natCast_eq_natCast_iff]

/-- **★ THE ORDER CERTIFICATE (Lucas test).**  `ord(2 mod 3599) = 1740`: period `2^1740 ≡ 1` and
    `2^(1740/p) ≢ 1` for each prime `p ∈ {2,3,5,29}` of `1740 = 2²·3·5·29` (values 60, 3246, 827, 1892 ≠ 1). -/
theorem order_2_3599 : orderOf (2 : ZMod 3599) = 1740 := by
  have hp : (2 : ZMod 3599) ^ 1740 = 1 :=
    (bridge 1740).mpr (by show 2 ^ 1740 % 3599 = 1 % 3599; rw [← modPow_eq]; decide)
  have hdvd : orderOf (2 : ZMod 3599) ∣ 1740 := orderOf_dvd_of_pow_eq_one hp
  by_contra hne
  have hmem : orderOf (2 : ZMod 3599) ∈ Nat.divisors 1740 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hcase : ∀ d ∈ Nat.divisors 1740, d ≠ 1740 → (d ∣ 870 ∨ d ∣ 580 ∨ d ∣ 348 ∨ d ∣ 60) := by decide
  have L : ∀ k : ℕ, (2 ^ k % 3599 ≠ 1) → ¬ (orderOf (2 : ZMod 3599) ∣ k) := fun k hk hdk =>
    hk (by have := (bridge k).mp (orderOf_dvd_iff_pow_eq_one.mp hdk); simpa [Nat.ModEq] using this)
  rcases hcase _ hmem hne with h | h | h | h
  · exact L 870 (by rw [← modPow_eq]; decide) h
  · exact L 580 (by rw [← modPow_eq]; decide) h
  · exact L 348 (by rw [← modPow_eq]; decide) h
  · exact L 60 (by rw [← modPow_eq]; decide) h

/-! ### §2. The concrete witness setting, with `EHNoWrap` PROVEN. -/

/-- The concrete witness: `N = 3599 = 61·59` (a=30, b'=29, d=59), generator `g=2` of order `r=1740 = λ(3599)`. -/
def witnessS : EHWeldSetting where
  ℓ := 3
  m := 6
  d := 59
  g := 2
  y_elt := 946
  y_inv := 856
  N := 3599
  bits := 414
  r := 1740
  h_ℓ := by decide
  h_m := by decide
  h_d0 := by decide
  h_dlt := by decide
  h_y_elt := by rw [← modPow_eq]; decide
  h_y_inv := by
    calc (2 : ℕ) ^ 59 * 856 ≡ 946 * 856 [MOD 3599] :=
          (show (2 : ℕ) ^ 59 ≡ 946 [MOD 3599] by unfold Nat.ModEq; rw [← modPow_eq]; decide).mul_right 856
      _ ≡ 1 [MOD 3599] := by decide
  h_N := by decide
  h_bits := le_trans (by decide : (3599 : ℕ) ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by decide))
  h_r_pos := by decide
  h_r_period := by unfold Nat.ModEq; rw [← modPow_eq]; decide
  h_r_minimal := by
    intro s hs0 hs1740 hcontra
    have hz : (2 : ZMod 3599) ^ s = 1 := (bridge s).mpr hcontra
    have hds : orderOf (2 : ZMod 3599) ∣ s := orderOf_dvd_of_pow_eq_one hz
    rw [order_2_3599] at hds
    exact absurd (Nat.le_of_dvd hs0 hds) (by omega)

/-- `EHNoWrap witnessS` is TRUE: `2^(ℓ+m)+2^ℓ·d = 2^9+2^3·59 = 984 ≤ 1740 = r`. -/
theorem hnw_witness : EHNoWrap witnessS := by unfold EHNoWrap; decide

theorem hA_witness : prefixW (widthsOf (witnessS.ℓ + witnessS.m) 10) 1 = witnessS.ℓ + witnessS.m := by
  have h := prefixW_widthsOf (witnessS.ℓ + witnessS.m) 10 (by decide)
  rwa [show numWindows (witnessS.ℓ + witnessS.m) 10 = 1 from by decide] at h

theorem hB_witness : prefixW (widthsOf witnessS.ℓ 10) 1 = witnessS.ℓ := by
  have h := prefixW_widthsOf witnessS.ℓ 10 (by decide)
  rwa [show numWindows witnessS.ℓ 10 = 1 from by decide] at h

theorem hmass_witness :
    (∑ e ∈ Finset.range (2 ^ (prefixW (widthsOf witnessS.ℓ 10) 1
        + prefixW (widthsOf (witnessS.ℓ + witnessS.m) 10) 1)),
        Complex.normSq (cFlatV (widthsOf witnessS.ℓ 10) 1 (ehInput witnessS.ℓ witnessS.m) e)) ≤ 1 := by
  rw [cFlatV_normSq_sum (widthsOf witnessS.ℓ 10) (widthsOf (witnessS.ℓ + witnessS.m) 10) 1 1
      (ehInput witnessS.ℓ witnessS.m), hA_witness, hB_witness]
  exact le_of_eq (ehInput_normSq_sum_eq_one witnessS.ℓ witnessS.m)

theorem hmnw_witness : mulNumWin (66 + 12) 79 = 1 := by unfold mulNumWin; decide

/-! ### §3. The GENUINE non-vacuity witness — the physical capstone at `witnessS`, EHNoWrap DISCHARGED. -/

/-- **★★★ G4 — GENUINE non-vacuity witness (EHNoWrap PROVEN, ZERO carried hypotheses).**  The physical
    from-|0…0⟩ separating capstone at the concrete `witnessS` (N=3599=61·59, ℓ=3, m=6, s=8, d=59, g of order
    1740): positive separating mass ∧ real multi-run recovery of `d` ∧ RSA factor extraction — with EVERY
    hypothesis, INCLUDING `EHNoWrap`, discharged.  The capstone is non-vacuous. -/
def ge2021_realCircuit_phys_nonvacuous :=
  ge2021_realCircuit_multiRun_separating_end_to_end_phys witnessS 10 79 66 12 257
    (widthsOf witnessS.ℓ 10) (widthsOf (witnessS.ℓ + witnessS.m) 10) 1 1 414 1 1800 946 8
    (by decide)                                            -- hwEmax
    (by decide)                                            -- hwMmax
    (by decide)                                            -- hwEM
    (by decide)                                            -- hb1
    (by rw [hmnw_witness]; decide)                          -- hnw0
    (by decide)                                            -- hnX
    (by decide)                                            -- hgg : 2*1800 % 3599 = 1
    (by decide)                                            -- hyi : 856*946 % 3599 = 1
    (by intro k hk; interval_cases k <;> decide)           -- hwC
    (by rw [hmnw_witness]
        have hNv : witnessS.N = 3599 := rfl
        have h66 : (2:ℕ)^66 = 73786976294838206464 := by norm_num
        have h78 : (2:ℕ)^(66 + 12) = 302231454903657293676544 := by norm_num
        omega)                                             -- hbudget
    (by rw [hB_witness, hA_witness]; decide)               -- hle
    (by have hNv : witnessS.N = 3599 := rfl
        have h66 : (2:ℕ)^66 = 73786976294838206464 := by norm_num
        have h78 : (2:ℕ)^(66 + 12) = 302231454903657293676544 := by norm_num
        omega)                                             -- hfit0
    (fun r => by have h : (r : ℕ) < 3599 := r.isLt
                 have hNv : witnessS.N = 3599 := rfl
                 have h66 : (2:ℕ)^66 = 73786976294838206464 := by norm_num
                 have h78 : (2:ℕ)^(66 + 12) = 302231454903657293676544 := by norm_num
                 omega)                                    -- hfitAll
    (fun r hr => by
        have hmono : (2:ℕ)^79 ≤ 2 ^ eBaseDefaultVMul 10 79 78 :=
          Nat.pow_le_pow_right (by decide) (by unfold eBaseDefaultVMul; decide)
        have hNv : witnessS.N = 3599 := rfl
        have h66 : (2:ℕ)^66 = 73786976294838206464 := by norm_num
        have h79 : (2:ℕ)^79 = 604462909807314587353088 := by norm_num
        have hlt : r + (2 ^ 66 - 1) * witnessS.N < 2 ^ 79 := by omega
        exact lt_of_lt_of_le hlt hmono)                    -- hfitT
    rfl                                                    -- hwX
    rfl                                                    -- hwY
    (by decide)                                            -- hnXeq
    (by decide)                                            -- hnYeq
    (by decide)                                            -- hcmpos
    (by decide)                                            -- hN
    (by have hNv : witnessS.N = 3599 := rfl
        have h66 : (2:ℕ)^66 = 73786976294838206464 := by norm_num
        have h78 : (2:ℕ)^(66 + 12) = 302231454903657293676544 := by norm_num
        omega)                                             -- hbudget2
    (by unfold eBaseDefaultVMul; decide)                   -- hdim
    (by unfold eBaseDefaultVMul; decide)                   -- hstc
    hA_witness                                             -- hA
    hB_witness                                             -- hB
    (by unfold eBaseDefaultVMul; decide)                   -- ht : eBaseDefaultVMul 10 79 78 = 414
    (by decide)                                            -- hw
    (by decide)                                            -- hbits : 1*414 = 414
    (le_trans (by decide : 2 * witnessS.N ≤ 2 ^ 13)
      (Nat.pow_le_pow_right (by decide) (by decide)))      -- hN2
    hmass_witness                                          -- hmass
    hnw_witness                                            -- hnw : EHNoWrap witnessS  (PROVEN, not carried)
    (by decide)                                            -- hs
    (by decide)                                            -- hregime : 6+16+2 ≤ 8*3
    (by rw [hA_witness, hB_witness, ehInput_normSq_sum_eq_one witnessS.ℓ witnessS.m, hmnw_witness]
        norm_num)                                          -- hcm
    30 29 (by decide) (by decide) (by decide)              -- a=30, b'=29, hab, hd, hNfac

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.modPow_eq
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.order_2_3599
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.hnw_witness
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous.ge2021_realCircuit_phys_nonvacuous

end FormalRV.Audit.GidneyEkera2021.EHResourcePhysNonvacuous
