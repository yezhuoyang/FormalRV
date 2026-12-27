import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowLab

/-!
# The lanes' accumulated residue and last dlog word, in Gidney2025's terms

Trip `t`'s lane `k` adds prime `k*Lp + t`'s contributions, so after every trip the accumulator
holds the input word plus every prime's contributions modulo `trunc`: Gidney2025's
`approxResidue(P, y)` prefix (`eIn_pre`). The last lane's last prime is prime `P - 1`, so the last
lane's dlog word is Gidney2025's `dlogAfter(P, y)` (`x0Out_last`). With these the tail's master
label after the prime loop is the row label of the `ensures` writer (`out_lab`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed (vk vk_ne vk_i pre pre_succ dAf1_vk)
open FormalRV.Audit.Gidney2025.OnePrimeFramed (accSum dAf dAf1)
open HoareDlogTables (Tables)

theorem accSum_congr (TB : Tables) (v v' : String → Nat) (hP : v "P" = v' "P")
    (hN : v "modN" = v' "modN") (hs : v "shT" = v' "shT") (hw : v "w4" = v' "w4")
    (hi : v "i" = v' "i") (r n : Nat) : accSum TB v r n = accSum TB v' r n := by
  unfold accSum; rw [hP, hN, hs, hw, hi]

theorem dAf1_congr (TB : Tables) (v v' : String → Nat) (h1 : v "W1" = v' "W1")
    (h2 : v "w1" = v' "w1") (hP : v "P" = v' "P") (hi : v "i" = v' "i") (hD : v "D" = v' "D")
    (y : Nat) : dAf1 TB v y = dAf1 TB v' y := by
  unfold dAf1; rw [h1, h2, hP, hi, hD]

/-- `K` blocks of `L` terms, block-major, are the first `K*L` terms -/
theorem sum_blocks (f : Nat → Nat) (L : Nat) :
    ∀ K, ∑ k ∈ Finset.range K, ∑ t ∈ Finset.range L, f (k * L + t) =
      ∑ i ∈ Finset.range (K * L), f i
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, sum_blocks f L K, Nat.succ_mul, Finset.sum_range_add]

namespace Concrete

variable (u : String → Nat)

/-- prime `i`'s contributions at the exponent `y` -/
noncomputable def cv (TB : Tables) (y i : Nat) : Nat :=
  accSum TB (vk u i) (TB.gr i ^ dAf1 TB (vk u i) y % TB.pr i) (u "W4")

/-- a lane's rest valuation reads its prime's serial values -/
theorem vr_vk (t k : Nat) (s : String)
    (h1 : s ∉ ["dlogBase", "resBase", "helpBase", "addrBase", "ppBase", "i", "cb", "recBase",
      "recTop"]) :
    ((trips u).trip (rest u) t).vr (rest u) k t s = vk u (k * (u "P" / u "K") + t) s := by
  rw [LaneSys.vr_ne _ _ _ _ _ h1, vk_ne]
  · rfl
  · intro h; exact h1 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)

theorem accAfter_cv (TB : Tables) (t k y e : Nat) :
    ((trips u).trip (rest u) t).accAfter (rest u) t TB k y e =
      (e + cv u TB y (k * (u "P" / u "K") + t)) % u "trunc" := by
  unfold LaneSys.accAfter cv
  have hi : ((trips u).trip (rest u) t).vr (rest u) k t "i" =
      vk u (k * (u "P" / u "K") + t) "i" := by rw [LaneSys.vr_i, vk_i]; rfl
  rw [dAf1_congr TB _ (vk u (k * (u "P" / u "K") + t)) (vr_vk u t k "W1" (by decide))
      (vr_vk u t k "w1" (by decide)) (vr_vk u t k "P" (by decide)) hi
      (vr_vk u t k "D" (by decide)),
    accSum_congr TB _ (vk u (k * (u "P" / u "K") + t)) (vr_vk u t k "P" (by decide))
      (vr_vk u t k "modN" (by decide)) (vr_vk u t k "shT" (by decide))
      (vr_vk u t k "w4" (by decide)) hi]
  rfl

/-- the accumulator after trip `t`'s first `n` lanes -/
theorem accN_cv (TB : Tables) (t y e : Nat) (he : e < u "trunc") :
    ∀ n, ((trips u).trip (rest u) t).accN (rest u) t TB y n e =
      (e + ∑ k ∈ Finset.range n, cv u TB y (k * (u "P" / u "K") + t)) % u "trunc"
  | 0 => by simp [LaneSys.accN, Nat.mod_eq_of_lt he]
  | n + 1 => by
    rw [LaneSys.accN, accAfter_cv, accN_cv TB t y e he n, Finset.sum_range_succ, Nat.mod_add_mod,
      Nat.add_assoc]

/-- the accumulator entering trip `t` -/
theorem eIn_cv (TB : Tables) (y s : Nat) (hs : s < u "trunc") :
    ∀ t, (trips u).eIn (rest u) TB y s t =
      (s + ∑ t' ∈ Finset.range t, ∑ k ∈ Finset.range (u "K"),
        cv u TB y (k * (u "P" / u "K") + t')) % u "trunc"
  | 0 => by simp [LaneTrips.eIn, Nat.mod_eq_of_lt hs]
  | t + 1 => by
    rw [LaneTrips.eIn, eIn_cv TB y s hs t,
      accN_cv u TB t y _ (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hs)),
      Finset.sum_range_succ, Nat.mod_add_mod, Nat.add_assoc]
    rfl

/-- the first `n` primes' contributions are Gidney2025's residue prefix -/
theorem pre_cv (TB : Tables) (y : Nat) :
    ∀ n, (∀ i < n, 1 < TB.pr i) → pre TB u n y = ∑ i ∈ Finset.range n, cv u TB y i
  | 0, _ => by simp [pre, HoareContributionValues.residuePrefix]
  | n + 1, h => by
    rw [pre_succ TB u n y (h n (by omega)), pre_cv TB y n (fun i hi ↦ h i (by omega)),
      Finset.sum_range_succ]
    rfl

variable {u} (hu : LaneFacts u)
include hu

/-- after every trip the accumulator holds the input word plus Gidney2025's residue prefix over
all `P` primes -/
theorem eIn_pre (TB : Tables) (y s : Nat) (hs : s < u "trunc") (hp : ∀ i < u "P", 1 < TB.pr i) :
    (trips u).eIn (rest u) TB y s (u "P" / u "K") = (s + pre TB u (u "P") y) % u "trunc" := by
  rw [eIn_cv u TB y s hs, Finset.sum_comm, sum_blocks, hu.KP, pre_cv u TB y _ hp]

/-- the last lane's dlog word after the tail is Gidney2025's `dlogAfter(P, y)` -/
theorem x0Out_last (TB : Tables) (y : Nat) :
    (trips u).x0Out (rest u) TB y (u "K" - 1) = dAf TB (vk u (u "P")) y := by
  have hK := hu.K_pos
  have hLp := Lp_pos hu
  unfold LaneTrips.x0Out
  rw [ite_eq_right (show ¬ (u "K" - 1 + 1 < (trips u).base.K) by show ¬ (u "K" - 1 + 1 < u "K"); omega)]
  have hP : (u "K" - 1) * (u "P" / u "K") + (u "P" / u "K" - 1) + 1 = u "P" := by
    have := hu.KP
    have h2 : (u "K" - 1) * (u "P" / u "K") + u "P" / u "K" = u "K" * (u "P" / u "K") := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]
    omega
  have hi : (trips u).base.vr (rest u) (u "K" - 1) (u "P" / u "K" - 1) "i" =
      vk u ((u "K" - 1) * (u "P" / u "K") + (u "P" / u "K" - 1)) "i" := by
    rw [LaneSys.vr_i, vk_i]; rfl
  have hne (s : String) (h : s ∉ ["dlogBase", "resBase", "helpBase", "addrBase", "ppBase", "i",
      "cb", "recBase", "recTop"]) :
      (trips u).base.vr (rest u) (u "K" - 1) (u "P" / u "K" - 1) s =
        vk u ((u "K" - 1) * (u "P" / u "K") + (u "P" / u "K" - 1)) s := by
    rw [LaneSys.vr_ne _ _ _ _ _ h, vk_ne]
    · rfl
    · intro h'; exact h (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; tauto)
  show dAf1 TB ((trips u).base.vr (rest u) (u "K" - 1) (u "P" / u "K" - 1)) y = _
  rw [dAf1_congr TB _ _ (hne "W1" (by decide)) (hne "w1" (by decide)) (hne "P" (by decide)) hi
    (hne "D" (by decide)), dAf1_vk, hP]

/-- every lane's dlog word after the tail but the last is clean -/
theorem x0Out_clean (TB : Tables) (y k : Nat) (hk : k + 1 < u "K") :
    (trips u).x0Out (rest u) TB y k = 0 := by
  unfold LaneTrips.x0Out
  exact ite_eq_left hk

/-- after the prime loop, the tail's master label is the row label of the `ensures` writer:
the last dlog word and the input word plus every prime's contributions -/
theorem out_lab (TB : Tables) (tanf : Nat → Nat) (z y s : Nat) (hs : s < u "trunc")
    (hp : ∀ i < u "P", 1 < TB.pr i) :
    (trips u).tail.mlab tanf
        ((lanes u).spE z ((trips u).eIn (rest u) TB y s (u "P" / u "K")))
        ((trips u).x0Out (rest u) TB y) y (fun _ ↦ 0) none =
      labL u z y (dAf TB (vk u (u "P")) y) ((s + pre TB u (u "P") y) % u "trunc") := by
  funext q
  rw [← x0Out_last hu TB y, ← eIn_pre hu TB y s hs hp]
  refine (labL_out hu tanf z y _ _ (fun k hk ↦ x0Out_clean hu TB y k hk) ?_ q).symm
  rw [x0Out_last hu TB y]
  unfold dAf
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end Concrete

#verify_clean Concrete.eIn_pre
#verify_clean Concrete.x0Out_last
#verify_clean Concrete.out_lab

end FormalRV.Audit.Gidney2025Fixed.Lanes
