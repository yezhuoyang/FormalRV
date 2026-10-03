import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesLoop1

/-!
The loop label at each prime: on the prime's region it is the prime's input label, off it the
prime keeps it, and after the prime it is the next loop label; the records earlier primes forget
lie off the prime's region.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open OnePrimeFramed (pW rs rb oneLab dAf dAf1 accSum oR RegP wordsP SxP)

/-- the `k`-th prime's region in the caller's names -/
def RegU (u : String → Nat) (cbk rbk q : Nat) : Prop :=
  (u "expBase" ≤ q ∧ q < u "expBase" + u "m") ∨
    (u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2)) ∨
    (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)) ∨
    (u "resBase" ≤ q ∧ q < u "helpBase") ∨
    (u "helpBase" ≤ q ∧ q < u "top") ∨
    (cbk ≤ q ∧ q < u "cb" + u "P" * pW u) ∨
    (rbk ≤ q ∧ q < u "recTop")

theorem regP_vk (u : String → Nat) (k : Nat) (hk : k ≤ u "P") (q : Nat) :
    RegP (vk u k) q ↔ RegU u (u "cb" + k * pW u) (u "recBase" + k * rs u) q := by
  have hcb : u "cb" + k * pW u + (u "P" - k) * pW u = u "cb" + u "P" * pW u := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hk]
  unfold RegP RegU rb
  simp (disch := decide) only [vk_ne, vk_i, vk_cb, pW_vk, rs_vk, hcb]

section lab
variable (u : String → Nat) (cbk rbk : Nat)

/-- off the region a label is its spectator word -/
theorem labU_spect (z y d e q : Nat) (hq : ¬ RegU u cbk rbk q) :
    labU u cbk rbk z y d e q = z.testBit q := by
  unfold RegU at hq
  unfold labU
  rw [if_neg (fun h ↦ hq (Or.inl h)), if_neg (fun h ↦ hq (Or.inr (Or.inl h))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr (Or.inl h)))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))]

/-- on the region a label ignores its spectator word, and the clean records from `cbk` and `rbk`
on are clean from `cb` and `recBase` on -/
theorem labU_reg (cb rB z z' y d e q : Nat) (hc : cb ≤ cbk) (hr : rB ≤ rbk)
    (hq : RegU u cbk rbk q) :
    labU u cbk rbk z y d e q = labU u cb rB z' y d e q := by
  unfold labU
  by_cases h1 : u "expBase" ≤ q ∧ q < u "expBase" + u "m"
  · simp only [if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2)
  · simp only [if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)
  · simp only [if_pos h3]
  rw [if_neg h3, if_neg h3]
  by_cases h4 : u "resBase" ≤ q ∧ q < u "helpBase"
  · simp only [if_pos h4]
  rw [if_neg h4, if_neg h4]
  by_cases h5 : u "helpBase" ≤ q ∧ q < u "top"
  · simp only [if_pos h5]
  rw [if_neg h5, if_neg h5]
  have hreg : (cbk ≤ q ∧ q < u "cb" + u "P" * pW u) ∨ (rbk ≤ q ∧ q < u "recTop") := by
    unfold RegU at hq
    rcases hq with h | h | h | h | h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact absurd h h4
    · exact absurd h h5
    · exact Or.inl h
    · exact Or.inr h
  split_ifs <;> first | rfl | omega

/-- off the five work bands a label reads neither its dlog nor its accumulator word -/
theorem labU_off (z y d e d' e' q : Nat)
    (hq : ¬ ((u "expBase" ≤ q ∧ q < u "expBase" + u "m") ∨
      (u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2)) ∨
      (u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2)))) :
    labU u cbk rbk z y d e q = labU u cbk rbk z y d' e' q := by
  unfold labU
  rw [if_neg (fun h ↦ hq (Or.inl h)), if_neg (fun h ↦ hq (Or.inl h)),
    if_neg (fun h ↦ hq (Or.inr (Or.inl h))), if_neg (fun h ↦ hq (Or.inr (Or.inl h))),
    if_neg (fun h ↦ hq (Or.inr (Or.inr h))), if_neg (fun h ↦ hq (Or.inr (Or.inr h)))]

end lab

section stage
variable (TB : Tables) (u : String → Nat) (G : PGeo u) (k : Nat) (hk : k < u "P")
include G hk

omit hk in
/-- ★ a loop label's region words are its exponent and accumulator words -/
theorem words_glab (x : Nat × Nat × Nat) (hy : x.2.1 < 2 ^ u "m")
    (he : x.2.2 + pre TB u k x.2.1 < 2 ^ (u "f" + 1)) :
    wordsP (vk u k) (glab TB u k x) = (x.2.1, x.2.2 + pre TB u k x.2.1) := by
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res
  unfold wordsP
  simp (disch := decide) only [vk_ne]
  rw [FormalRV.QParamSpec.BasisReadoutEvent.bitWord_congr (fun j ↦ glab TB u k x (u "expBase" + j))
      (fun j ↦ x.2.1.testBit j) _ (fun j hj ↦ ?_),
    FormalRV.QParamSpec.BasisReadoutEvent.bitWord_congr
      (fun j ↦ glab TB u k x (u "accBase" + 1 + 3 * j))
      (fun j ↦ (x.2.2 + pre TB u k x.2.1).testBit j) _ (fun j hj ↦ ?_),
    HoareLoop4StepCells.bitWord_testBit_mod, HoareLoop4StepCells.bitWord_testBit_mod,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt he]
  all_goals
    beta_reduce
    try simp only [glab, labU]
    first
      | (rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega)
      | (rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
          if_pos ⟨by omega, by omega⟩]; congr 1; omega)

/-- the accumulator word stays below the prime's bound -/
theorem acc_room (y s : Nat) (hs : s < 2 ^ u "maskBits") :
    s + pre TB u k y < u "trunc" - u "W4" * (u "modN" / 2 ^ u "shT" - 1) := by
  have h1 := pre_le TB u y k
  have h2 := G.mb_trunc
  have hkW : (k + 1) * (u "W4" * (u "modN" / 2 ^ u "shT" - 1)) ≤ u "P" * u "W4" * (u "modN" / 2 ^ u "shT" - 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at hkW
  omega

theorem words_mem (x : Nat × Nat × Nat) (hy : x.2.1 < 2 ^ u "m") (hs : x.2.2 < 2 ^ u "maskBits") :
    wordsP (vk u k) (glab TB u k x) = (x.2.1, x.2.2 + pre TB u k x.2.1) ∧
      wordsP (vk u k) (glab TB u k x) ∈ SxP (vk u k) := by
  have hr := acc_room TB u G k hk x.2.1 x.2.2 hs
  have hf := G.trunc_f
  have h2 : 2 ^ u "f" < 2 ^ (u "f" + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw := words_glab TB u G k x hy (by omega)
  refine ⟨hw, ?_⟩
  rw [hw]
  unfold SxP
  simp (disch := decide) only [vk_ne]
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy, Finset.mem_range.mpr hr⟩

/-- the records the first `k` primes forget lie below `dim` and off the `k`-th prime's region -/
theorem Bk_off (q : Nat) (hq : q ∈ Bk u k) :
    q < u "dim" ∧ ¬ RegU u (u "cb" + k * pW u) (u "recBase" + k * rs u) q := by
  obtain ⟨j, hj, hm⟩ := (mem_Bk u q k).mp hq
  rw [mem_oR_vk] at hm
  obtain ⟨hlt, hm⟩ := hm
  refine ⟨hlt, ?_⟩
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_cb; have := G.recs; have := G.rec_top
  have hp1 : (j + 1) * pW u ≤ k * pW u := Nat.mul_le_mul_right _ hj
  have hp2 : (j + 1) * rs u ≤ k * rs u := Nat.mul_le_mul_right _ hj
  have hp3 : k * pW u ≤ u "P" * pW u := Nat.mul_le_mul_right _ hk.le
  have hp4 : j * pW u ≤ u "P" * pW u := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hp1 hp2
  unfold RegU
  omega

/-- ★ the prime's input label, read at a loop label, is the loop label -/
theorem stage_in (N : OnePrimeFramed.OPNum (vk u k)) (hp : 2 ≤ TB.pr (vk u k "i"))
    (x : Nat × Nat × Nat) (hy : x.2.1 < 2 ^ u "m") (hs : x.2.2 < 2 ^ u "maskBits") (q : Nat)
    (hq : q < u "dim") :
    OnePrimeFramed.L0 TB (vk u k) (dAf TB (vk u k))
        (bitWord (glab TB u k x) (u "dim"), wordsP (vk u k) (glab TB u k x)) q = glab TB u k x q := by
  have hdim : vk u k "dim" = u "dim" := vk_ne u k "dim" (by decide)
  rw [(words_mem TB u G k hk x hy hs).1, OnePrimeFramed.L0_eq TB (vk u k) N hp, oneLab_vk u k hk.le]
  by_cases hR : RegU u (u "cb" + k * pW u) (u "recBase" + k * rs u) q
  · exact labU_reg u _ _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) hR
  · rw [labU_spect u _ _ _ _ _ _ q hR, testBit_bitWord _ _ _ hq]

/-- ★ the prime's output label, read at a loop label, is the next loop label -/
theorem stage_out (hp1 : 1 < TB.pr k) (x : Nat × Nat × Nat) (hy : x.2.1 < 2 ^ u "m")
    (hs : x.2.2 < 2 ^ u "maskBits") (q : Nat) (hq : q < u "dim") :
    OnePrimeFramed.outLabel TB (vk u k)
        (bitWord (glab TB u k x) (u "dim"), wordsP (vk u k) (glab TB u k x)) q = glab TB u (k + 1) x q := by
  rw [(words_mem TB u G k hk x hy hs).1]
  unfold OnePrimeFramed.outLabel
  dsimp only
  rw [vk_i, vk_ne u k "W4" (by decide), Nat.add_assoc, ← pre_succ TB u k x.2.1 hp1, dAf1_vk,
    oneLab_vk u k hk.le]
  by_cases hR : RegU u (u "cb" + k * pW u) (u "recBase" + k * rs u) q
  · exact labU_reg u _ _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) hR
  · rw [labU_spect u _ _ _ _ _ _ q hR, testBit_bitWord _ _ _ hq]
    unfold glab
    refine labU_off u _ _ _ _ _ _ _ _ q (fun h ↦ hR ?_)
    unfold RegU
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

end stage

end FormalRV.Audit.Gidney2025.PrimesFramed
