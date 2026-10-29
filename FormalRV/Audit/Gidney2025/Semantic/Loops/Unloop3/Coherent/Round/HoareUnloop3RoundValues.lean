import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundStages
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundReq
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundArith

/-!
# Halves' accumulators and HalfB's wrap phase at the round's table values

This module evaluates the halves' accumulators and HalfB's wrap phase at the round's table values. On the new
residue `fsum(old)` HalfA's accumulator is `old` (`accN_eq`, the reverse partial sum `asumA`); from it HalfB's
accumulator returns to `0` (`accNB_eq`, the partial sum `bsum`), and each HalfB trip's wrap bit is the
complement of the matching forward step's (`phK_eq`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3StepCells (bandWidth)

/-- The forward multiplier of window `x` at position `j`. -/
def cN (T : Tables) (w i j x : Nat) : Nat := T.gr i ^ (x * 2 ^ (j * w)) % T.pr i

/-- Its inverse power. -/
def ciN (T : Tables) (w i j x : Nat) : Nat :=
  (T.gr i ^ (T.pr i - 2) % T.pr i) ^ (x * 2 ^ (j * w)) % T.pr i

theorem addr_split (w y x : Nat) (hy : y < 2 ^ w) :
    (y + 2 ^ w * x) % 2 ^ w = y ∧ (y + 2 ^ w * x) / 2 ^ w = x := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hy, zero_add]

theorem l3iN_term (T : Tables) (w i j k y x : Nat) (hy : y < 2 ^ w) :
    l3iN T w i j k (y + 2 ^ w * x) = term (T.pr i) (ciN T w i j x) w k y := by
  obtain ⟨h1, h2⟩ := addr_split w y x hy
  unfold l3iN term ciN
  rw [h1, h2]

theorem l3aN_term (T : Tables) (w i j k y x : Nat) (hy : y < 2 ^ w) :
    HoareLoop3TableAgreement.contribution T w i j k (y + 2 ^ w * x) = term (T.pr i) (cN T w i j x) w k y := by
  obtain ⟨h1, h2⟩ := addr_split w y x hy
  unfold HoareLoop3TableAgreement.contribution term cN
  rw [h1, h2]

theorem tripA_tOff (v : String → Nat) (k : Nat) (hk : k < v "W3b") :
    trip v false k "tOff" = tAk v (v "W3b" - 1 - k) := by
  show v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" - 1 - k) *
    2 ^ (2 * v "w3") = _
  unfold tAk
  rw [show (v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" - 1 - k =
    (v "W3a" - 1 - v "u2") * (2 * v "W3b") + (v "W3b" - 1 - k) by omega]

theorem tripB_tOff (v : String → Nat) (k : Nat) (hk : k < v "W3b") :
    trip v true k "tOff" = tBk v (v "W3b" - 1 - k) := by
  show v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + v "W3b" - 1 - k) *
    2 ^ (2 * v "w3") = _
  unfold tBk
  rw [show (v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + v "W3b" - 1 - k =
    (v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + (v "W3b" - 1 - k) by omega]

theorem win_addr (v : String → Nat) (k r x : Nat) (hx : x < 2 ^ v "w3") :
    winR v k r < 2 ^ v "w3" ∧ winR v k r + 2 ^ v "w3" * x < 2 ^ (2 * v "w3") := by
  have h1 : winR v k r < 2 ^ v "w3" := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (2 * v "w3") = 2 ^ v "w3" * 2 ^ v "w3" := by rw [two_mul, pow_add]
  have h3 : 2 ^ v "w3" * x + 2 ^ v "w3" ≤ 2 ^ v "w3" * 2 ^ v "w3" := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
  exact ⟨h1, by omega⟩

/-! ### HalfB's maps do not read the moved record base -/

section vbInv
variable (v : String → Nat) (ms : Nat) (tanf : Nat → Nat)

theorem trip_vb (k : Nat) : trip (vbOf v ms) true k "tOff" = trip v true k "tOff" := by
  show vbOf v ms "tOff" + 2 * ((vbOf v ms "W3a" - 1 - vbOf v ms "u2") * (2 * vbOf v ms "W3b") +
    vbOf v ms "W3b" + vbOf v ms "W3b" - 1 - k) * 2 ^ (2 * vbOf v ms "w3") = _
  rw [vb_ne v ms "tOff" (by decide) (by decide), vb_ne v ms "W3a" (by decide) (by decide),
    vb_ne v ms "u2" (by decide) (by decide), vb_ne v ms "W3b" (by decide) (by decide),
    vb_ne v ms "w3" (by decide) (by decide)]
  rfl

theorem winR_vb (k r : Nat) : winR (vbOf v ms) k r = winR v k r := by
  unfold winR
  rw [vb_ne v ms "W3b" (by decide) (by decide), vb_ne v ms "w3" (by decide) (by decide)]

theorem lkB_vb (k x r : Nat) : lkB (vbOf v ms) tanf k x r = lkB v tanf k x r := by
  unfold lkB
  rw [trip_vb, winR_vb, vb_ne v ms "w3" (by decide) (by decide),
    vb_ne v ms "ell" (by decide) (by decide)]

theorem accNB_vb (a0 x r : Nat) : ∀ n,
    accNB (vbOf v ms) tanf a0 x r n = accNB v tanf a0 x r n
  | 0 => rfl
  | n + 1 => by
    show HoareModAddBackChain.result (vbOf v ms "ell") (vbOf v ms "modulus")
      ((accNB (vbOf v ms) tanf a0 x r n + lkB (vbOf v ms) tanf n x r) % 2 ^ (vbOf v ms "ell" + 1))
      = HoareModAddBackChain.result (v "ell") (v "modulus")
      ((accNB v tanf a0 x r n + lkB v tanf n x r) % 2 ^ (v "ell" + 1))
    rw [accNB_vb a0 x r n, lkB_vb, vb_ne v ms "ell" (by decide) (by decide),
      vb_ne v ms "modulus" (by decide) (by decide)]

theorem phK_vb (m a0 x r k : Nat) : phK (vbOf v ms) tanf m a0 x r k = phK v tanf m a0 x r k := by
  unfold phK mB
  rw [accNB_vb, lkB_vb, vb_ne v ms "ell" (by decide) (by decide),
    vb_ne v ms "W3b" (by decide) (by decide)]

theorem phiK_vb (m a0 x r : Nat) : ∀ n,
    phiK (vbOf v ms) tanf m a0 x r n = phiK v tanf m a0 x r n
  | 0 => rfl
  | n + 1 => by
    show phiK (vbOf v ms) tanf m a0 x r n * phK (vbOf v ms) tanf m a0 x r n =
      phiK v tanf m a0 x r n * phK v tanf m a0 x r n
    rw [phiK_vb m a0 x r n, phK_vb]

end vbInv

/-! ### The accumulators at the round's table values -/

section acc
variable {T : Tables} (v : String → Nat) (tanf tb : Nat → Nat) (hN : RoundNum T v tanf tb)
include hN

theorem pos_mod : 0 < v "modulus" := by
  have := hN.p_two
  rw [hN.mod_p]; omega

/-- HalfA's accumulator is the reverse partial sum `asumA` of the inverse terms. -/
theorem accN_eq (x r : Nat) (hx : x < 2 ^ v "w3") : ∀ n, n ≤ v "W3b" →
    accN v tanf x r n = asumA (T.pr (v "i")) (ciN T (v "w3") (v "i") (v "W3a" - 1 - v "u2") x)
      (v "w3") (v "W3b") r n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := accN_eq x r hx n (by omega)
    have hp0 := pos_mod v tanf tb hN
    obtain ⟨hy, haddr⟩ := win_addr v n r x hx
    obtain ⟨hlt, heq⟩ := (hN.tabs n (by omega)).tabA _ haddr
    have hV := hN.valA (v "W3b" - 1 - n) (by omega) _ haddr
    rw [← tripA_tOff v n (by omega)] at hV
    have hacc : accN v tanf x r n < v "modulus" := by
      rw [ih, hN.mod_p]; exact asumA_lt _ _ _ _ _ (by rw [← hN.mod_p]; exact hp0) _
    show HoareModAddBackChain.result (v "ell") (v "modulus")
      ((accN v tanf x r n + AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1)
        (trip v false n "tOff") (winR v n r + 2 ^ v "w3" * x) (2 ^ (2 * v "w3"))) %
          2 ^ (v "ell" + 1)) = _
    rw [heq, result_tab _ _ _ _ hN.mod_le hp0 hacc hlt, hV, l3iN_term _ _ _ _ _ _ _ hy, ih,
      hN.mod_p]
    rfl

/-- HalfB's accumulator is the partial sum `bsum` of the negated forward terms. -/
theorem accNB_eq (x r a0 : Nat) (hx : x < 2 ^ v "w3") (ha0 : a0 < T.pr (v "i")) : ∀ n,
    n ≤ v "W3b" → accNB v tanf a0 x r n =
      bsum (T.pr (v "i")) (cN T (v "w3") (v "i") (v "W3a" - 1 - v "u2") x) (v "w3") (v "W3b") r
        a0 n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := accNB_eq x r a0 hx ha0 n (by omega)
    have hp0 := pos_mod v tanf tb hN
    obtain ⟨hy, haddr⟩ := win_addr v n r x hx
    obtain ⟨hlt, heq⟩ := (hN.tabs n (by omega)).tabB _ haddr
    have hV := hN.valB (v "W3b" - 1 - n) (by omega) _ haddr
    rw [← tripB_tOff v n (by omega)] at hV
    have hacc : accNB v tanf a0 x r n < v "modulus" := by
      rw [ih, hN.mod_p]
      cases n with
      | zero => exact ha0
      | succ n => exact Nat.mod_lt _ (by rw [← hN.mod_p]; exact hp0)
    show HoareModAddBackChain.result (v "ell") (v "modulus")
      ((accNB v tanf a0 x r n + lkB v tanf n x r) % 2 ^ (v "ell" + 1)) = _
    unfold lkB
    rw [heq, result_tab _ _ _ _ hN.mod_le hp0 hacc hlt, hV, l3aN_term _ _ _ _ _ _ _ hy, ih,
      hN.mod_p]
    rfl

/-- HalfB's trip phase: its wrap bit, from its table values. -/
theorem phK_eq (m x r a0 : Nat) (hx : x < 2 ^ v "w3") (ha0 : a0 < T.pr (v "i")) (n : Nat)
    (hn : n < v "W3b") :
    phK v tanf m a0 x r n = (-1 : ℂ) ^ (mB m v n *
      (if bsum (T.pr (v "i")) (cN T (v "w3") (v "i") (v "W3a" - 1 - v "u2") x) (v "w3") (v "W3b")
          r a0 n < T.pr (v "i") - (T.pr (v "i") - term (T.pr (v "i"))
            (cN T (v "w3") (v "i") (v "W3a" - 1 - v "u2") x) (v "w3") (v "W3b" - 1 - n)
            (winR v n r)) % T.pr (v "i") then 1 else 0)) := by
  have hp0 := pos_mod v tanf tb hN
  obtain ⟨hy, haddr⟩ := win_addr v n r x hx
  obtain ⟨hlt, heq⟩ := (hN.tabs n hn).tabB _ haddr
  have hV := hN.valB (v "W3b" - 1 - n) (by omega) _ haddr
  rw [← tripB_tOff v n hn] at hV
  have hacc : accNB v tanf a0 x r n < v "modulus" := by
    rw [accNB_eq v tanf tb hN x r a0 hx ha0 n (by omega), hN.mod_p]
    cases n with
    | zero => exact ha0
    | succ n => exact Nat.mod_lt _ (by rw [← hN.mod_p]; exact hp0)
  unfold phK lkB
  rw [heq, wrap_value _ _ _ _ hN.mod_le hacc hlt, hV, l3aN_term _ _ _ _ _ _ _ hy,
    accNB_eq v tanf tb hN x r a0 hx ha0 n (by omega), hN.mod_p]

end acc

#verify_clean l3iN_term
#verify_clean l3aN_term
#verify_clean accNB_vb
#verify_clean phiK_vb
#verify_clean accN_eq
#verify_clean accNB_eq
#verify_clean phK_eq

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
