import FormalRV.Audit.Jacinto2026.Semantic.Composition.Pass

/-!
# What a pass adds

A lookup addition writes the target register `[yB, yB + jL)` and nothing else; its address is the
exponent window's word plus `2^E` times the source window's (`jc_addr_word`).  So on a label whose
target holds a word, a window leaves the target holding the sum (`jcWinOut_oneLab`), the full
windows the running sum (`jc_loop_value`), and a pass the sum of its windows' entries modulo
`2^W`, window `k`'s source bits read as `(src >>> k·wM) mod 2^wM` of the source register's word,
GE2021's form (`jc_pass_value`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.QParamSpec.BasisRail (bitWord bitWord_succ bitWord_lt testBit_bitWord)
open FormalRV.QParamSpec.Hoare (loopAct bitWord_congr bitWord_eq_iff)
open FormalRV.Audit.Shared.UnaryQROM
open FormalRV.Audit.Shared.MeasAdder (targetOf)
open FormalRV.Audit.Shared.LookupAdd (laOut)
open GEWordContract (getRegN testBit_getRegN)

/-- the lookup's address: the exponent window's word, then the source window's at weight `2^E` -/
theorem jc_addr_word (eB E sB Du : Nat) (F : Nat → Bool) :
    splitAddr (jcAw eB E sB) (E + Du) (sB + Du) F =
      bitWord (fun i ↦ F (eB + i)) E + 2 ^ E * bitWord (fun i ↦ F (sB + i)) (Du + 1) := by
  unfold splitAddr
  rw [addrOf_add, addrOf_wire_congr (jcAw eB E sB) (aw' := (eB + ·)) E
      (fun i hi ↦ by unfold jcAw; rw [if_pos hi]),
    addrOf_wire_congr (fun i ↦ jcAw eB E sB (E + i)) (aw' := (sB + ·)) Du
      (fun i hi ↦ by
        show F (jcAw eB E sB (E + i)) = F (sB + i)
        unfold jcAw; rw [if_neg (by omega), Nat.add_sub_cancel_left]),
    addrOf_eq_bitWord, addrOf_eq_bitWord, bitWord_succ, pow_add]
  by_cases h : F (sB + Du) <;> simp [h]; ring

/-- a number's low `n` bits, as a word -/
theorem bitWord_testBit (x n : Nat) : bitWord x.testBit n = x % 2 ^ n :=
  (bitWord_eq_iff _ n _ (Nat.mod_lt _ (Nat.two_pow_pos n))).mpr
    (fun j hj ↦ by rw [Nat.testBit_mod_two_pow]; simp [hj])

/-- ★ a window on a label whose target holds `ν`: the target then holds the entry plus `ν` -/
theorem jcWinOut_oneLab (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (W eB E jL Du sB yB tOff : Nat)
    (F ν : Nat → Bool) (he : eB + E ≤ yB ∨ yB + jL ≤ eB) (hs : sB + Du + 1 ≤ yB ∨ yB + jL ≤ sB) :
    jcWinOut aenv W eB E jL Du sB yB tOff (oneLab yB jL F ν) =
      oneLab yB jL F (Nat.testBit (jcEntry aenv tOff
        (splitAddr (jcAw eB E sB) (E + Du) (sB + Du) F) % 2 ^ W + bitWord ν jL)) := by
  have ha : splitAddr (jcAw eB E sB) (E + Du) (sB + Du) (oneLab yB jL F ν) =
      splitAddr (jcAw eB E sB) (E + Du) (sB + Du) F := by
    rw [jc_addr_word, jc_addr_word,
      bitWord_congr _ (fun i ↦ F (eB + i)) E (fun j hj ↦ oneLab_off (by omega)),
      bitWord_congr _ (fun i ↦ F (sB + i)) (Du + 1) (fun j hj ↦ oneLab_off (by omega))]
  have ht : targetOf yB jL (oneLab yB jL F ν) = bitWord ν jL := bitWord_oneLab
  unfold jcWinOut laOut
  rw [ha, ht]
  funext w
  unfold oneLab
  split_ifs <;> rfl

/-- window `k`'s entry, at the address a label holds -/
abbrev jcEnt (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (eB E Du sB tOff : Nat)
    (F : Nat → Bool) : Nat :=
  jcEntry aenv tOff (splitAddr (jcAw eB E sB) (E + Du) (sB + Du) F)

/-- ★ the full windows leave the target holding its word plus their entries -/
theorem jc_loop_value (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (W eB E jL wM src yB tO tS : Nat)
    (F : Nat → Bool) (he : eB + E ≤ yB ∨ yB + jL ≤ eB) :
    ∀ n, (∀ k, k < n → src + k * wM + (wM - 1) + 1 ≤ yB ∨ yB + jL ≤ src + k * wM) →
      loopAct (fun k ↦ jcWinOut aenv W eB E jL (wM - 1) (src + k * wM) yB ((tO + k) * tS)) n F =
        oneLab yB jL F (Nat.testBit (targetOf yB jL F + ∑ k ∈ Finset.range n,
          jcEnt aenv eB E (wM - 1) (src + k * wM) ((tO + k) * tS) F % 2 ^ W))
  | 0, _ => by
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      exact oneLab_bits_self.symm
  | n + 1, hs => by
      show jcWinOut aenv W eB E jL (wM - 1) (src + n * wM) yB ((tO + n) * tS) (loopAct _ n F) = _
      rw [jc_loop_value aenv W eB E jL wM src yB tO tS F he n (fun k hk ↦ hs k (by omega)),
        jcWinOut_oneLab aenv W eB E jL (wM - 1) _ yB _ F _ he (hs n (by omega)), bitWord_testBit,
        Finset.sum_range_succ]
      apply oneLab_testBit_mod
      rw [Nat.add_mod_mod]
      congr 1
      ring

/-- a source window's word is GE2021's window of the source register's word: in range, or the
register's top window cut at its end -/
theorem jc_window_word (F : Nat → Bool) (s a h w L : Nat) (hh : h ≤ w) (hL : a + h ≤ L)
    (hc : a + h = L ∨ h = w) :
    bitWord (fun i ↦ F (s + a + i)) h = getRegN (bitWord (fun i ↦ F (s + i)) L) a w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_getRegN]
  by_cases hj : j < h
  · rw [testBit_bitWord _ h j hj, testBit_bitWord _ L (a + j) (by omega),
      show s + a + j = s + (a + j) by omega]
    simp [show j < w by omega]
  · rw [FormalRV.QParamSpec.BasisRail.testBit_bitWord_high _ h j (by omega)]
    rcases hc with hc | hc
    · rw [FormalRV.QParamSpec.BasisRail.testBit_bitWord_high _ L (a + j) (by omega)]
      simp
    · simp [show ¬ j < w by omega]

variable {dim eB E src yB cB tB W jL wM nF cbP S rb nR : Nat}

/-- ★★ **What a pass adds**: the target ends holding its word plus, for each window `k`, the
table entry at the exponent window plus `2^E` times the source register's window `k`, each
modulo `2^W` -/
theorem jc_pass_value (Pl : JcPassLay dim eB E src yB cB tB W jL wM nF cbP S rb nR)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (tO tS : Nat) (F : Nat → Bool) :
    jcPassOut aenv W eB E jL wM nF src yB tO tS F =
      oneLab yB jL F (Nat.testBit (targetOf yB jL F + ∑ k ∈ Finset.range (nF + 1),
        jcEntry aenv ((tO + k) * tS) (bitWord (fun i ↦ F (eB + i)) E +
          2 ^ E * getRegN (bitWord (fun i ↦ F (src + i)) jL) (k * wM) wM) % 2 ^ W)) := by
  have := Pl.ey; have := Pl.sy; have := Pl.hl1; have := Pl.hl2; have := Pl.hwM
  have h2 : (nF + 1) * wM = nF * wM + wM := by ring
  have hk : ∀ k, k < nF → k * wM + wM ≤ nF * wM := fun k hk ↦ by
    have : (k + 1) * wM ≤ nF * wM := Nat.mul_le_mul_right _ hk
    have : (k + 1) * wM = k * wM + wM := by ring
    omega
  show jcWinOut aenv W eB E jL (jL - nF * wM - 1) (src + nF * wM) yB ((tO + nF) * tS)
      (loopAct (fun k ↦ jcWinOut aenv W eB E jL (wM - 1) (src + k * wM) yB ((tO + k) * tS)) nF F) = _
  rw [jc_loop_value aenv W eB E jL wM src yB tO tS F (by omega) nF
      (fun k hk' ↦ by have := hk k hk'; omega),
    jcWinOut_oneLab aenv W eB E jL _ _ yB _ F _ (by omega) (by omega), bitWord_testBit,
    Finset.sum_range_succ]
  apply oneLab_testBit_mod
  rw [Nat.add_mod_mod]
  congr 1
  have hfull : ∀ k ∈ Finset.range nF,
      jcEnt aenv eB E (wM - 1) (src + k * wM) ((tO + k) * tS) F % 2 ^ W =
        jcEntry aenv ((tO + k) * tS) (bitWord (fun i ↦ F (eB + i)) E +
          2 ^ E * getRegN (bitWord (fun i ↦ F (src + i)) jL) (k * wM) wM) % 2 ^ W := by
    intro k hk'
    have := hk k (Finset.mem_range.mp hk')
    simp only [jcEnt]
    rw [jc_addr_word, show wM - 1 + 1 = wM by omega,
      jc_window_word F src (k * wM) wM wM jL le_rfl (by omega) (Or.inr rfl)]
  rw [Finset.sum_congr rfl hfull, jc_addr_word, show jL - nF * wM - 1 + 1 = jL - nF * wM by omega,
    jc_window_word F src (nF * wM) (jL - nF * wM) wM jL (by omega) (by omega) (Or.inl (by omega))]
  ring

#verify_clean jc_addr_word
#verify_clean jc_loop_value
#verify_clean jc_pass_value

end FormalRV.Audit.Jacinto2026.Driver
