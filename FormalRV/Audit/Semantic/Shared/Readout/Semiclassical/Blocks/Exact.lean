import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Controls

/-!
# Windows that are exact on part of their inputs

A measuring window computes on basis words: each of its Kraus operators sends a word to a multiple
of a word.  When the arithmetic is approximate this holds with the intended result only on part of
the inputs.  `ExactWindow` states it for one window: on every word with clear exponent wires and
records that is clean (`Cl`) and whose data the window computes exactly on the exponent value `a`
(`G a (dat z)`), the operator `K` leaves the multiple `cf K` of a clean word whose data is
`nx a (dat z)` and whose rest is `rs K (rest z)`.  The coefficient and the rest depend on the
operator only: this is what makes the branches of different exponent values interfere.

For windows `M k` with such contracts and an exponent word `E` on which every window is exact
along the data it meets (`trExact`):

* `blkU_exact`: on the Kraus branch `J`, the work amplitudes of `E` (`blkU` with the blocks
  `blkBlock`) are the coefficient of the branch (`trCoef`) on one word, whose data is the data
  after the windows (`trData`) and whose rest is the branch's (`trRest`).
* `blkFold_indicator`: such amplitudes fold to the same indicator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList)
open GEWordContract (Vec word)
open Matrix

/-! ## Trajectories -/

/-- The data after the first `m` windows on the exponent word `E`. -/
def trData {δ : Type} (wid : Nat → Nat) (nx : Nat → Nat → δ → δ) (y0 : δ) : Nat → Nat → δ
  | 0, _ => y0
  | m + 1, E => nx m (E / 2 ^ blkPos wid m) (trData wid nx y0 m (E % 2 ^ blkPos wid m))

/-- The first `m` windows are exact on the exponent word `E`. -/
def trExact {δ : Type} (wid : Nat → Nat) (G : Nat → Nat → δ → Prop) (nx : Nat → Nat → δ → δ)
    (y0 : δ) : Nat → Nat → Prop
  | 0, _ => True
  | m + 1, E => trExact wid G nx y0 m (E % 2 ^ blkPos wid m) ∧
      G m (E / 2 ^ blkPos wid m) (trData wid nx y0 m (E % 2 ^ blkPos wid m))

/-- The rest a Kraus branch leaves. -/
def trRest {dim : Nat} (rs : Nat → Square dim → Nat → Nat) (r0 : Nat) : List (Square dim) → Nat
  | [] => r0
  | K :: J => rs J.length K (trRest rs r0 J)

/-- The coefficient of a Kraus branch. -/
noncomputable def trCoef {dim : Nat} (cf : Nat → Square dim → ℂ) : List (Square dim) → ℂ
  | [] => 1
  | K :: J => cf J.length K * trCoef cf J

/-- **A window exact on its admitted inputs.**  On every word `z` with clear exponent wires and
records that is clean and admitted for the exponent value `a`, the Kraus operator `K` leaves the
multiple `cf K` of a clean word with the data `nx a (dat z)` and the rest `rs K (rest z)`. -/
def ExactWindow {δ : Type} (dim xw wE R0 nE : Nat) (M : BaseCom dim) (w : Nat) (dat : Nat → δ)
    (rest : Nat → Nat) (Cl Cl' : Nat → Prop) (G : Nat → δ → Prop) (nx : Nat → δ → δ)
    (rs : Square dim → Nat → Nat) (cf : Square dim → ℂ) : Prop :=
  ∀ K ∈ krausList M, ∀ a < 2 ^ w, ∀ z < 2 ^ dim, blkWord xw wE R0 nE 0 0 z = z → Cl z →
    G a (dat z) →
    ∃ z' < 2 ^ dim, blkWord xw wE R0 nE 0 0 z' = z' ∧ Cl' z' ∧ dat z' = nx a (dat z) ∧
      rest z' = rs K (rest z) ∧
      K * word dim (blkWord xw wE R0 nE a 0 z) = cf K • word dim (blkWord xw wE R0 nE a 0 z')

section Exact

variable {dim xw wE R0 nE : Nat}

theorem wordAmp_smul (c : ℂ) (V : Vec dim) (x : Nat) : wordAmp (c • V) x = c * wordAmp V x := by
  unfold wordAmp vecAt
  split_ifs
  · rfl
  · rw [mul_zero]

/-- A branch whose amplitudes are an indicator is a multiple of a word. -/
theorem blkVec_indicator (a r : Nat) (u : Nat → ℂ) (z : Nat) (hz : z < 2 ^ dim) (κ : ℂ)
    (hu : ∀ c < 2 ^ dim, u c = if c = z then κ else 0) :
    blkVec dim xw wE R0 nE a r u = κ • word dim (blkWord xw wE R0 nE a r z) := by
  unfold blkVec
  rw [Finset.sum_eq_single z]
  · rw [hu z hz, ite_eq_left rfl]
  · intro b hb hbz
    rw [hu b (Finset.mem_range.mp hb), ite_eq_right hbz, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr hz) h

/-- **The block of an operator that sends a word to a multiple of a word**: on the indicator
amplitudes of the first, the indicator amplitudes of the second. -/
theorem blkBlock_indicator (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (K : Square dim)
    (a : Nat) (κ c0 : ℂ) (u : Nat → ℂ) (z z' : Nat) (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim)
    (hc' : blkWord xw wE R0 nE 0 0 z' = z')
    (hu : ∀ c < 2 ^ dim, u c = if c = z then κ else 0)
    (hK : K * word dim (blkWord xw wE R0 nE a 0 z) =
      c0 • word dim (blkWord xw wE R0 nE a 0 z')) :
    ∀ c < 2 ^ dim, blkBlock dim xw wE R0 nE K a u c = if c = z' then c0 * κ else 0 := by
  intro c hc
  unfold blkBlock
  by_cases hcan : blkWord xw wE R0 nE 0 0 c = c
  · rw [ite_eq_left hcan, blkVec_indicator a 0 u z hz κ hu, Matrix.mul_smul, hK, smul_smul,
      wordAmp_smul, wordAmp_word (blkWord_lt hx hfit a 0 hc) (blkWord_lt hx hfit a 0 hz')]
    by_cases hcz : c = z'
    · rw [ite_eq_left (by rw [hcz]), ite_eq_left hcz, mul_one, mul_comm]
    · rw [ite_eq_right, ite_eq_right hcz, mul_zero]
      intro h
      apply hcz
      have h2 := (blkWord_eq_iff xw wE R0 nE a 0 c z').mp h
      rw [hcan, hc'] at h2
      exact h2
  · rw [ite_eq_right hcan, ite_eq_right]
    intro h
    exact hcan (by rw [h]; exact hc')

/-- Indicator amplitudes on a word with clear exponent wires and records fold to themselves. -/
theorem blkFold_indicator (u : Nat → ℂ) (z : Nat) (hz : z < 2 ^ dim)
    (hcan : blkWord xw wE R0 nE 0 0 z = z) (κ : ℂ)
    (hu : ∀ c < 2 ^ dim, u c = if c = z then κ else 0) (c : Nat) :
    blkFold dim xw wE R0 nE u c = if c = z then κ else 0 := by
  unfold blkFold
  rw [Finset.sum_eq_single z]
  · rw [hcan, hu z hz, ite_eq_left rfl]
    by_cases h : z = c
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]
  · intro b hb hbz
    rw [hu b (Finset.mem_range.mp hb), ite_eq_right hbz]
    split_ifs <;> rfl
  · intro h
    exact absurd (Finset.mem_range.mpr hz) h

/-- **The work amplitudes of an exact exponent word.**  For windows exact on their admitted
inputs, on the Kraus branch `J` of the first `m` windows the work amplitudes of an exponent word
`E` on which these windows are exact are the branch's coefficient on one clean word: its data is
the data after the windows, its rest the branch's. -/
theorem blkU_exact {δ : Type} (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (M : Nat → BaseCom dim) (wid : Nat → Nat) (n : Nat) (dat : Nat → δ) (rest : Nat → Nat)
    (Cl : Nat → Nat → Prop) (G : Nat → Nat → δ → Prop) (nx : Nat → Nat → δ → δ)
    (rs : Nat → Square dim → Nat → Nat) (cf : Nat → Square dim → ℂ)
    (hwin : ∀ k < n, ExactWindow dim xw wE R0 nE (M k) (wid k) dat rest (Cl k) (Cl (k + 1))
      (G k) (nx k) (rs k) (cf k))
    (z0 : Nat) (hz0 : z0 < 2 ^ dim) (hc0 : blkWord xw wE R0 nE 0 0 z0 = z0) (hcl0 : Cl 0 z0)
    (u0 : Nat → ℂ) (hu0 : ∀ c < 2 ^ dim, u0 c = if c = z0 then 1 else 0) :
    ∀ m ≤ n, ∀ J ∈ blkBranches M m, ∀ E < 2 ^ blkPos wid m,
      trExact wid G nx (dat z0) m E →
      ∃ z < 2 ^ dim, blkWord xw wE R0 nE 0 0 z = z ∧ Cl m z ∧
        dat z = trData wid nx (dat z0) m E ∧ rest z = trRest rs (rest z0) J ∧
        ∀ c < 2 ^ dim, blkU (fun _ K a ↦ blkBlock dim xw wE R0 nE K a) wid u0 J E c =
          if c = z then trCoef cf J else 0
  | 0, _, J, hJ, E, _, _ => by
      simp only [blkBranches, List.mem_singleton] at hJ
      subst hJ
      exact ⟨z0, hz0, hc0, hcl0, rfl, rfl, fun c hc ↦ by simp only [blkU, trCoef]; exact hu0 c hc⟩
  | m + 1, hm, J, hJ, E, hE, hex => by
      simp only [blkBranches, List.mem_flatMap, List.mem_map] at hJ
      obtain ⟨J', hJ', K, hK, rfl⟩ := hJ
      have hlen := blkBranches_length M m J' hJ'
      obtain ⟨hex1, hG⟩ := hex
      have hp : (0 : Nat) < 2 ^ blkPos wid m := Nat.two_pow_pos _
      have ha : E / 2 ^ blkPos wid m < 2 ^ wid m := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add]
        exact hE
      obtain ⟨z1, hz1, hcan1, hcl1, hd1, hr1, hu1⟩ :=
        blkU_exact hx hfit M wid n dat rest Cl G nx rs cf hwin z0 hz0 hc0 hcl0 u0 hu0 m (by omega)
          J' hJ' (E % 2 ^ blkPos wid m) (Nat.mod_lt _ hp) hex1
      rw [← hd1] at hG
      obtain ⟨z2, hz2, hcan2, hcl2, hd2, hr2, hK2⟩ :=
        hwin m (by omega) K hK (E / 2 ^ blkPos wid m) ha z1 hz1 hcan1 hcl1 hG
      refine ⟨z2, hz2, hcan2, hcl2, ?_, ?_, ?_⟩
      · rw [hd2, hd1]; rfl
      · rw [hr2, hr1]
        simp only [trRest, hlen]
      · intro c hc
        simp only [blkU, trCoef, hlen]
        exact blkBlock_indicator hx hfit K _ (trCoef cf J') (cf m K) _ z1 z2 hz1 hz2 hcan2 hu1
          hK2 c hc

end Exact

#verify_clean blkVec_indicator
#verify_clean blkBlock_indicator
#verify_clean blkFold_indicator
#verify_clean blkU_exact

end FormalRV.Audit.Shared.Semiclassical
