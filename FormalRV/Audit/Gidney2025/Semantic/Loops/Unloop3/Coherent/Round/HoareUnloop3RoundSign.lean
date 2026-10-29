import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundOut
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundDefVals

/-!
# Round's phase in the parsed row's terms

This module gives the round's phase in the parsed row's terms. The vent's record sign on `old` times HalfB's
wrap signs is `(-1)^(l3PhaseRound + Σ_k saved bits)` (`sign_total`): each HalfB trip's wrap bit is the
complement of the forward step's (`sgnB_eq`), so `m·(1-w) ≡ m + m·w (mod 2)`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)

theorem foldl_sum (n : Nat) (f : Nat → Nat) :
    (List.range n).foldl (fun acc k ↦ acc + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

theorem cntN_sum (R O W : Nat) : cntN R O W = ∑ b ∈ Finset.range W, bitN R b * bitN O b := by
  induction W with
  | zero => simp [cntN]
  | succ W ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold cntN
    rw [List.range_succ, List.filter_append, List.length_append]
    unfold bitN
    by_cases h1 : R.testBit W <;> by_cases h2 : O.testBit W <;> simp [h1, h2]

theorem fsum_closed (p c w r k : Nat) (hp : 0 < p) :
    fsum p c w r k = (r % 2 ^ (k * w) * c) % p := by
  apply eq_of_cast p _ _ (fsum_lt p c w r hp k) (Nat.mod_lt _ hp)
  rw [fsum_cast, ZMod.natCast_mod]

/-- The forward wrap bit in the round's own terms. -/
theorem wrapN_eq (T : Tables) (w i j x r k : Nat) (hp : 0 < T.pr i) :
    wrapN T w i j x r k = if fsum (T.pr i) (cN T w i j x) w r k <
      (T.pr i - term (T.pr i) (cN T w i j x) w k (winK w r k)) % T.pr i then 1 else 0 := by
  unfold wrapN
  rw [fsum_closed _ _ _ _ _ hp]
  have e1 : (r % 2 ^ (k * w) * cN T w i j x) % T.pr i =
      (r % 2 ^ (k * w) * T.gr i ^ (x * 2 ^ (j * w))) % T.pr i := by
    unfold cN; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have e2 : HoareLoop3TableAgreement.contribution T w i j k (x * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w) =
      term (T.pr i) (cN T w i j x) w k (winK w r k) := by
    rw [show x * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w = r / 2 ^ (k * w) % 2 ^ w + 2 ^ w * x by ring]
    exact l3aN_term T w i j k _ x (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [e1, e2]

/-- HalfB's wrap signs are the complemented forward wraps, in forward order. -/
theorem sgnB_eq (T : Tables) (v : String → Nat) (ms x old : Nat) (hold : old < T.pr (v "i")) :
    sgnB T v ms x old = ∏ k ∈ Finset.range (v "W3b"),
      (-1 : ℂ) ^ (bitN ms k * (1 - wrapN T (v "w3") (v "i") (jR v) x old k)) := by
  have hp : 0 < T.pr (v "i") := by omega
  unfold sgnB
  rw [← Finset.prod_range_reflect (fun k ↦ (-1 : ℂ) ^ (bitN ms k *
    (1 - wrapN T (v "w3") (v "i") (jR v) x old k))) (v "W3b")]
  refine Finset.prod_congr rfl (fun n hn ↦ ?_)
  have hn' := Finset.mem_range.mp hn
  set p := T.pr (v "i")
  set c := cN T (v "w3") (v "i") (jR v) x
  set k' := v "W3b" - 1 - n with hk'
  have hb : bsum p c (v "w3") (v "W3b") old (newN T v x old) n = fsum p c (v "w3") old (k' + 1) := by
    unfold newN
    rw [bsum_eq_fsum _ _ _ _ _ hp _ hn'.le, show v "W3b" - n = k' + 1 by omega]
  have hL : term p c (v "w3") k' (winK (v "w3") old k') < p := Nat.mod_lt _ hp
  have hw := wrap_complement p (fsum p c (v "w3") old k') (term p c (v "w3") k'
    (winK (v "w3") old k')) hp (fsum_lt _ _ _ _ hp _) hL
  rw [hb]
  unfold mB
  congr 2
  show (if (fsum p c (v "w3") old k' + term p c (v "w3") k' (winK (v "w3") old k')) % p <
      p - (p - term p c (v "w3") k' (winR v n old)) % p then 1 else 0) = _
  rw [show winR v n old = winK (v "w3") old k' from rfl, hw, wrapN_eq T _ _ _ _ _ _ hp]

theorem neg_one_pow_bits (m w : Nat) (hm : m < 2) (hw : w < 2) :
    (-1 : ℂ) ^ (m * (1 - w)) = (-1 : ℂ) ^ (m + m * w) := by
  interval_cases m <;> interval_cases w <;> norm_num

/-- The round's total phase is the parsed `(-1)^(l3PhaseRound + Σ_k saved bits)`. -/
theorem sign_total (T : Tables) (v : String → Nat) (ms R rec d u x old : Nat)
    (hold : old = oldN T (v "w3") (v "i") d u) (hold_lt : old < T.pr (v "i"))
    (hj : jR v = u + 2) (hx : x = d / 2 ^ ((u + 2) * v "w3") % 2 ^ v "w3")
    (hms : ∀ k < v "W3b", bitN ms k = bitN rec (u * v "W3b" + k))
    (hR : ∀ b < v "ell" + 1, bitN R b =
      bitN rec ((v "W3a" - 2) * v "W3b" + u * (v "ell" + 1) + b)) :
    (-1 : ℂ) ^ cntN R old (v "ell" + 1) * sgnB T v ms x old =
      (-1 : ℂ) ^ (phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell") (v "i") rec d u +
        (List.range (v "W3b")).foldl (fun acc k ↦ acc + bitN rec (u * v "W3b" + k)) 0) := by
  rw [sgnB_eq T v ms x old hold_lt, cntN_sum]
  unfold phaseN
  rw [foldl_sum, foldl_sum, foldl_sum, ← hold, ← hx]
  have hfac : ∀ k ∈ Finset.range (v "W3b"),
      (-1 : ℂ) ^ (bitN ms k * (1 - wrapN T (v "w3") (v "i") (jR v) x old k)) =
      (-1 : ℂ) ^ (bitN rec (u * v "W3b" + k) +
        bitN rec (u * v "W3b" + k) * wrapN T (v "w3") (v "i") (u + 2) x old k) := by
    intro k hk
    rw [hms k (Finset.mem_range.mp hk), hj]
    apply neg_one_pow_bits _ _ (bitN_lt_two _ _)
    unfold wrapN; split_ifs <;> norm_num
  rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    ← pow_add]
  have hRO : ∑ b ∈ Finset.range (v "ell" + 1), bitN R b * bitN old b =
      ∑ b ∈ Finset.range (v "ell" + 1),
        bitN rec ((v "W3a" - 2) * v "W3b" + u * (v "ell" + 1) + b) * bitN old b :=
    Finset.sum_congr rfl (fun b hb ↦ by rw [hR b (Finset.mem_range.mp hb)])
  rw [hRO]
  congr 1
  ring

#verify_clean cntN_sum
#verify_clean fsum_closed
#verify_clean wrapN_eq
#verify_clean sgnB_eq
#verify_clean sign_total

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
