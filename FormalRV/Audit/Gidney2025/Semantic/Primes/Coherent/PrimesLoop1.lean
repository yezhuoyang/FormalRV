import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesReq2

/-!
The loop's bookkeeping: the row's fuel (every prime's unit fuel), the residue accumulated by the
first `k` primes, the loop label after `k` primes (every record clean), each prime's label in the
caller's names, and the records forgotten by the first `k` primes.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bindValues)
open OnePrimeFramed (conj holds_conj oprow pW rs rb oneLab dAf dAf1 accSum oR)

/-! ### Fuel -/

/-- the row's fuel -/
def pFuel (F : Nat) (u : String → Nat) : Nat :=
  F + OnePrimeFramed.ovh u + 2 * (u "D" - u "cl") + 2 * u "W3a" + u "W3b" + 2 * u "P" +
    u "W1" + u "w1" + 40

theorem ovh_vk (u : String → Nat) (k : Nat) :
    OnePrimeFramed.ovh (vk u k) = OnePrimeFramed.ovh u := by
  simp [OnePrimeFramed.ovh, OnePrimeFramed.o1, OnePrimeFramed.o2, OnePrimeFramed.o3,
    OnePrimeFramed.o4, OnePrimeFramed.o5, vk, bindValues]

/-- ★ the `k`-th prime's unit fuel is the row's fuel -/
theorem unit_fuel_k (F : Nat) (u : String → Nat) (k : Nat) (hk : k ≤ u "P") :
    OnePrimeFramed.unitFuel (F + 2 * (u "P" - k)) (vk u k) = pFuel F u := by
  unfold OnePrimeFramed.unitFuel OnePrimeFramed.opFuel pFuel
  rw [ovh_vk]
  simp (disch := decide) only [vk_ne, vk_i]
  omega

/-! ### The accumulated residue -/

/-- the residue the first `k` primes add -/
noncomputable def pre (TB : Tables) (u : String → Nat) (k y : Nat) : Nat :=
  HoareContributionValues.residuePrefix TB k (u "P") (u "mx") (u "my") (u "D") (u "w1") (u "W1")
    (u "W4") (u "w4") (u "modN") (u "shT") y

theorem pre_zero (TB : Tables) (u : String → Nat) (y : Nat) : pre TB u 0 y = 0 := by
  simp [pre, HoareContributionValues.residuePrefix]

theorem dPrev_succ (TB : Tables) (p mx my k : Nat) :
    HoareDlogValues.dPrevN TB p mx my (k + 1) = HoareDlogValues.dAtN TB p mx my k :=
  funext fun j ↦ HoareDlogValues.dPrevN_succ TB p mx my k j

/-- the `k`-th prime leaves the next prime's dlog word -/
theorem dAf1_vk (TB : Tables) (u : String → Nat) (k y : Nat) :
    dAf1 TB (vk u k) y = dAf TB (vk u (k + 1)) y := by
  unfold dAf1 dAf
  simp (disch := decide) only [vk_ne, vk_i]
  rw [dPrev_succ]

theorem dAf_vk (TB : Tables) (u : String → Nat) (k y : Nat) :
    dAf TB (vk u k) y = HoareDlogTelescoping.weightedWindows (u "W1") (u "w1") y
      (HoareDlogValues.dPrevN TB (u "P") (u "mx") (u "my") k) % 2 ^ u "D" := by
  unfold dAf
  simp (disch := decide) only [vk_ne, vk_i]

/-- the first prime reads a zero dlog word -/
theorem dAf_vk_zero (TB : Tables) (u : String → Nat) (y : Nat) : dAf TB (vk u 0) y = 0 := by
  rw [dAf_vk]
  have h0 : HoareDlogValues.dPrevN TB (u "P") (u "mx") (u "my") 0 = fun _ ↦ 0 := by
    funext j; simp [HoareDlogValues.dPrevN]
  rw [h0]
  simp [HoareDlogTelescoping.weightedWindows]

/-- the `k`-th prime's contributions extend the prefix -/
theorem pre_succ (TB : Tables) (u : String → Nat) (k y : Nat) (hp1 : 1 < TB.pr k) :
    pre TB u (k + 1) y = pre TB u k y +
      accSum TB (vk u k) (TB.gr k ^ dAf1 TB (vk u k) y % TB.pr k) (u "W4") := by
  unfold pre HoareContributionValues.residuePrefix
  rw [Finset.sum_range_succ, HoareContributionValues.residueValue_of_lt _ _ _ _ _ _ _ _ _ hp1]
  congr 1

/-- every window sum is at most `windows · (Mtrunc(modN, shT) - 1)` -/
theorem contributionValue_le (TB : Tables) (P N t windows w i r : Nat) :
    HoareContributionValues.contributionValue TB P N t windows w i r ≤ windows * (N / 2 ^ t - 1) := by
  unfold HoareContributionValues.contributionValue
  calc ∑ j ∈ Finset.range windows, HoareContributionValues.windowContribution TB P N t w i j
          ((r / 2 ^ (j * w)) % 2 ^ w)
      ≤ ∑ _j ∈ Finset.range windows, (N / 2 ^ t - 1) :=
        Finset.sum_le_sum (fun j _ ↦ HoareContributionValues.windowContribution_le _ _ _ _ _ _ _ _)
    _ = windows * (N / 2 ^ t - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem pre_le (TB : Tables) (u : String → Nat) (y : Nat) :
    ∀ k, pre TB u k y ≤ k * (u "W4" * (u "modN" / 2 ^ u "shT" - 1))
  | 0 => by rw [pre_zero]; simp
  | k + 1 => by
    have h1 := pre_le TB u y k
    have h2 := contributionValue_le TB (u "P") (u "modN") (u "shT") (u "W4") (u "w4") k
      (HoareContributionValues.residueValue TB (u "P") (u "mx") (u "my") (u "D") (u "w1") (u "W1")
        k y)
    have e : pre TB u (k + 1) y = pre TB u k y + HoareContributionValues.contributionValue TB
        (u "P") (u "modN") (u "shT") (u "W4") (u "w4") k (HoareContributionValues.residueValue TB
          (u "P") (u "mx") (u "my") (u "D") (u "w1") (u "W1") k y) := by
      unfold pre HoareContributionValues.residuePrefix
      rw [Finset.sum_range_succ]
    rw [e, Nat.succ_mul]
    omega

/-! ### Labels in the caller's names -/

/-- the master label with records clean from `cbk` and `rbk` on -/
def labU (u : String → Nat) (cbk rbk z y d e : Nat) (q : Nat) : Bool :=
  if u "expBase" ≤ q ∧ q < u "expBase" + u "m" then y.testBit (q - u "expBase")
  else if u "dlogBase" ≤ q ∧ q < u "dlogBase" + 3 * (u "D" + 2) then
    (if (q - u "dlogBase") % 3 = 1 then d.testBit ((q - u "dlogBase") / 3) else false)
  else if u "accBase" ≤ q ∧ q < u "accBase" + 3 * (u "f" + 2) then
    (if (q - u "accBase") % 3 = 1 ∧ (q - u "accBase") / 3 < u "f" + 1 then
      e.testBit ((q - u "accBase") / 3) else false)
  else if u "resBase" ≤ q ∧ q < u "helpBase" then false
  else if u "helpBase" ≤ q ∧ q < u "top" then false
  else if cbk ≤ q ∧ q < u "cb" + u "P" * pW u then false
  else if rbk ≤ q ∧ q < u "recTop" then false
  else z.testBit q

theorem rs_vk (u : String → Nat) (k : Nat) : rs (vk u k) = rs u := by
  unfold rs; simp (disch := decide) only [vk_ne]

/-- ★ the `k`-th prime's label in the caller's names -/
theorem oneLab_vk (u : String → Nat) (k : Nat) (hk : k ≤ u "P") (z y d e : Nat) :
    oneLab (vk u k) [] z y d e 0 0 =
      labU u (u "cb" + k * pW u) (u "recBase" + k * rs u) z y d e := by
  have hcb : u "cb" + k * pW u + (u "P" - k) * pW u = u "cb" + u "P" * pW u := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hk]
  funext q
  unfold oneLab labU rb
  simp (disch := decide) only [vk_ne, vk_i, vk_cb, pW_vk, rs_vk, List.not_mem_nil, if_false,
    Nat.zero_testBit, ite_self, hcb]

/-- the loop label after `k` primes: every record clean -/
noncomputable def glab (TB : Tables) (u : String → Nat) (k : Nat) (x : Nat × Nat × Nat) : Nat → Bool :=
  labU u (u "cb") (u "recBase") x.1 x.2.1 (dAf TB (vk u k) x.2.1) (x.2.2 + pre TB u k x.2.1)

/-! ### The forgotten records -/

/-- the records the first `k` primes forget -/
def Bk (u : String → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => oR (vk u k) ++ Bk u k

theorem mem_Bk (u : String → Nat) (q : Nat) :
    ∀ k, q ∈ Bk u k ↔ ∃ j < k, q ∈ oR (vk u j)
  | 0 => by simp [Bk]
  | k + 1 => by
    rw [Bk, List.mem_append, mem_Bk u q k]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨k, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_ge j k with h' | h'
      · exact Or.inr ⟨j, h', h⟩
      · have : j = k := by omega
        subst this; exact Or.inl h

theorem mem_oR_vk (u : String → Nat) (j q : Nat) :
    q ∈ oR (vk u j) ↔ q < u "dim" ∧
      ((u "cb" + j * pW u ≤ q ∧ q < u "cb" + j * pW u + pW u) ∨
        (u "recBase" + j * rs u ≤ q ∧ q < u "recBase" + j * rs u + rs u)) := by
  unfold oR rb
  simp (disch := decide) only [List.mem_filter, List.mem_range, decide_eq_true_eq, vk_ne, vk_i,
    vk_cb, pW_vk, rs_vk]

/-! ### The caller's layout -/

/-- the ordering facts of the row's `requires` -/
structure PGeo (u : String → Nat) : Prop where
  P_pos : 0 < u "P"
  exp_dlog : u "expBase" + u "m" ≤ u "dlogBase"
  dlog_acc : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase"
  acc_res : u "accBase" + 3 * (u "f" + 2) ≤ u "resBase"
  res_help : u "resBase" ≤ u "helpBase"
  help_top : u "helpBase" ≤ u "top"
  top_dim : u "top" ≤ u "dim"
  top_cb : u "top" ≤ u "cb"
  recs : u "cb" + u "P" * pW u ≤ u "recBase"
  rec_top : u "recBase" + u "P" * rs u ≤ u "recTop"
  recTop_dim : u "recTop" ≤ u "dim"
  trunc_f : u "trunc" ≤ 2 ^ u "f"
  mb_pos : 0 < u "maskBits"
  mb_trunc : 2 ^ u "maskBits" + u "P" * u "W4" * (u "modN" / 2 ^ u "shT" - 1) ≤ u "trunc"
  mb_f : u "maskBits" ≤ u "f" + 1
  help_addr : u "helpBase" ≤ u "addrBase"
  addr_pp : u "addrBase" ≤ u "ppBase"
  pp_top : u "ppBase" ≤ u "top"
  m_pos : 1 ≤ u "modN" / 2 ^ u "shT"

theorem p_geo (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c prow.requires) :
    PGeo u := by
  obtain ⟨p2, p8, p11, p37, p38, p39, p21, p23, pM⟩ := p_layout FL hFL c u hu hr
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := valN_lit gDefs FL c n
  have A (s : String) (n : Nat) := valN_add _ _ _ _ _ _ _ (VC s) (L n)
  have M3 (s : String) (n : Nat) := valN_mul _ _ _ _ _ _ _ (L 3) (A s n)
  have p3 : 0 < u "P" := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "P") (holds_conj _ _ _ 3 _ hr)
  have p24 : u "trunc" ≤ 2 ^ u "f" := le_of_holds _ _ _ _ _ _ _ (VC "trunc")
    (valN_pow _ _ _ _ _ _ _ (L 2) (VC "f")) (holds_conj _ _ _ 24 _ hr)
  have p25 : u "expBase" + u "m" ≤ u "dlogBase" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "expBase") (VC "m")) (VC "dlogBase") (holds_conj _ _ _ 25 _ hr)
  have p26 : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "dlogBase") (M3 "D" 2)) (VC "accBase") (holds_conj _ _ _ 26 _ hr)
  have p27 : u "accBase" + 3 * (u "f" + 2) ≤ u "resBase" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "accBase") (M3 "f" 2)) (VC "resBase") (holds_conj _ _ _ 27 _ hr)
  have p28 : u "resBase" + 3 * (u "ell" + 2) ≤ u "helpBase" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "resBase") (M3 "ell" 2)) (VC "helpBase")
    (holds_conj _ _ _ 28 _ hr)
  have p29 : u "helpBase" + 3 * (u "ell" + 2) ≤ u "addrBase" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "helpBase") (M3 "ell" 2)) (VC "addrBase")
    (holds_conj _ _ _ 29 _ hr)
  have p31 : u "addrBase" + u "w1" ≤ u "ppBase" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "addrBase") (VC "w1")) (VC "ppBase") (holds_conj _ _ _ 31 _ hr)
  have p33 : u "ppBase" + 2 ^ u "w1" ≤ u "top" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (VC "ppBase") (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w1"))) (VC "top")
    (holds_conj _ _ _ 33 _ hr)
  have p36 : u "top" ≤ u "dim" := le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "dim")
    (holds_conj _ _ _ 36 _ hr)
  have p40 : u "recTop" ≤ u "dim" := le_of_holds _ _ _ _ _ _ _ (VC "recTop") (VC "dim")
    (holds_conj _ _ _ 40 _ hr)
  have p22 : u "maskBits" ≤ u "f" + 1 := le_of_holds _ _ _ _ _ _ _ (VC "maskBits") (A "f" 1)
    (holds_conj _ _ _ 22 _ hr)
  have hrs : rs u = (u "W3a" - 2) * u "W3b" + 2 := rfl
  exact ⟨p3, p25, p26, p27, by omega,
    le_trans (by omega : u "helpBase" ≤ u "ppBase") (le_trans (Nat.le_add_right _ _) p33), p36,
    p37, p38, by rw [hrs]; exact p39, p40, p24,
    p21, p23, p22, by omega, by omega, le_trans (Nat.le_add_right _ _) p33, pM⟩

end FormalRV.Audit.Gidney2025.PrimesFramed
