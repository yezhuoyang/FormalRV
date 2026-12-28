import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwDecode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs

/-!
# One multiplication on two runway cosets

A pass adds table entries (`tabA`) into the target's pieces. On a coset encoding (`cosetEnc`) whose
digits leave room for the pass's `n` additions (`Room`), the target stays a coset encoding: its
residue gains the entries' sum modulo `N` and its coset index grows by the sum's quotient
(`pass_coset`). The source's decoded integer is exact once its coset index is positive (`N` exceeds
every runway weight; `dec_coset`), so the tables see the source's true residue. `mult_cosetJ` and
`mult_coset` give one multiplication at a good index (`GoodIxJ`, `GoodIx`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Runway

open scoped BigOperators

/-- the digits are below `2^(P-1)*(L-G)` -/
theorem digN_lt (P G L x : Nat) : digN P G L x < 2 ^ ((P - 1) * (L - G)) := by
  unfold digN
  apply digits_lt
  intro p _
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add]
  exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- the piece-`p` addend of `n` entries: each entry's `p`-th `G`-wire slice -/
def tabA (G n : Nat) (T : Nat → Nat) (p : Nat) : Nat :=
  ∑ k ∈ Finset.range n, (T k >>> (p * G)) % 2 ^ G

theorem tabA_le (G n : Nat) (T : Nat → Nat) (p : Nat) : tabA G n T p ≤ n * (2 ^ G - 1) := by
  unfold tabA
  calc ∑ k ∈ Finset.range n, (T k >>> (p * G)) % 2 ^ G ≤ ∑ _k ∈ Finset.range n, (2 ^ G - 1) :=
        Finset.sum_le_sum (fun k _ ↦ by
          have := Nat.mod_lt (T k >>> (p * G)) (Nat.two_pow_pos G); omega)
    _ = n * (2 ^ G - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- the addends, at the pieces' weights, are the entries' sum -/
theorem tabA_sum {P G n : Nat} {T : Nat → Nat} (hT : ∀ k < n, T k < 2 ^ (P * G)) :
    ∑ p ∈ Finset.range P, tabA G n T p * 2 ^ (p * G) = ∑ k ∈ Finset.range n, T k := by
  unfold tabA
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k hk ↦ pieces_of_value (hT k (Finset.mem_range.mp hk)))

/-- the digit of piece `p` of an encoding -/
theorem pcN_rwEnc_digit {G cm P g t p : Nat} (hp : p + 1 < P) :
    pcN (G + cm) (rwEncN G cm P g t) p >>> G = rwDigitN cm t p := by
  rw [pcN_rwEnc (by omega), rwPiece_digit hp]

/-- digits leaving room for `n` additions -/
def Room (P cm n t : Nat) : Prop := ∀ p, p + 1 < P → rwDigitN cm t p + n < 2 ^ cm

/-- a pass keeps a coset encoding with room a coset encoding -/
theorem pass_coset {P G cm N s j t n : Nat} {T : Nat → Nat} (hP : 0 < P) (hN : 0 < N)
    (hcap : N ≤ 2 ^ (P * G)) (hs : s < N) (ht : t < 2 ^ ((P - 1) * cm))
    (hroom : Room P cm n t) (hT : ∀ k < n, T k < 2 ^ (P * G))
    (hj : j + (s + ∑ k ∈ Finset.range n, T k) / N < 2 ^ cm) :
    ∃ t', t' < 2 ^ ((P - 1) * cm) ∧
      addPN P (G + cm) (rwEncN G cm P (s + j * N) t) (tabA G n T) =
        rwEncN G cm P ((s + ∑ k ∈ Finset.range n, T k) % N +
          (j + (s + ∑ k ∈ Finset.range n, T k) / N) * N) t' := by
  generalize hSdef : ∑ k ∈ Finset.range n, T k = S at hj ⊢
  generalize hqdef : (s + S) / N = q at hj ⊢
  set x := rwEncN G cm P (s + j * N) t
  have hM : N * 2 ^ cm ≤ 2 ^ (P * G + cm) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hcap
  have hjc : j < 2 ^ cm := by omega
  have hq : (j + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul_right _ (by omega)
  have hsj : s + j * N < 2 ^ (P * G + cm) := by
    have : (j + 1) * N = j * N + N := by ring
    rw [Nat.mul_comm (2 ^ cm)] at hq
    omega
  refine ⟨digN P G (G + cm) (addPN P (G + cm) x (tabA G n T)), ?_, ?_⟩
  · have := digN_lt P G (G + cm) (addPN P (G + cm) x (tabA G n T))
    rwa [Nat.add_sub_cancel_left] at this
  conv_lhs => rw [← rwEnc_surj hP (addPN_lt P (G + cm) x (tabA G n T))]
  congr 1
  have hno : ∀ p, p + 1 < P → pcN (G + cm) x p + tabA G n T p < 2 ^ (G + cm) := fun p hp ↦
    no_overflow (by rw [pcN_rwEnc_digit hp]; exact hroom p hp) (tabA_le G n T p)
  rw [decN_addPN hP hno, tabA_sum hT, hSdef, Nat.add_mod, decN_rwEnc_mod hP hsj,
    Nat.add_mod_mod]
  have hdiv : (s + S) % N + N * q = s + S := by rw [← hqdef]; exact Nat.mod_add_div _ _
  have hlt : (s + S) % N + (j + q) * N < 2 ^ (P * G + cm) := by
    have h1 : (s + S) % N < N := Nat.mod_lt _ hN
    have h2 : (j + q + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul_right _ (by omega)
    have : (j + q + 1) * N = (j + q) * N + N := by ring
    rw [Nat.mul_comm (2 ^ cm)] at h2
    omega
  rw [show s + j * N + S = (s + S) % N + (j + q) * N by
      have : (j + q) * N = j * N + N * q := by ring
      omega,
    Nat.mod_eq_of_lt hlt]

/-- a coset encoding whose index is at least `J0` decodes exactly when `J0` copies of `N`
exceed every runway weight. `J0 = 1` is the case where `N` alone does (`dec_coset`); a runway
whose top piece holds fewer than `cm + 1` bits of `N` needs a larger floor. -/
theorem dec_cosetJ {P G cm N s j t J0 : Nat} (hP : 0 < P) (hG : 0 < G)
    (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N) (hcap : N ≤ 2 ^ (P * G))
    (hs : s < N) (hj1 : J0 ≤ j) (hj : j < 2 ^ cm) :
    decN P G (G + cm) (rwEncN G cm P (s + j * N) t) = s + j * N := by
  have hM : s + j * N < 2 ^ (P * G + cm) := by
    have h1 : (j + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ cm * N ≤ 2 ^ cm * 2 ^ (P * G) := Nat.mul_le_mul_left _ hcap
    have : 2 ^ (P * G + cm) = 2 ^ cm * 2 ^ (P * G) := by rw [pow_add, Nat.mul_comm]
    have : (j + 1) * N = j * N + N := by ring
    omega
  apply decN_rwEnc hP hM
  rcases hwrap with h | h
  · subst h; simp [rwDsumN]
  · have hb := rwDsum_bound (cm := cm) (t := t) hG (P - 1)
    have : J0 * N ≤ j * N := Nat.mul_le_mul_right N hj1
    omega

/-- a coset encoding with a positive index decodes exactly: `N` exceeds every runway weight -/
theorem dec_coset {P G cm N s j t : Nat} (hP : 0 < P) (hG : 0 < G)
    (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ N) (hcap : N ≤ 2 ^ (P * G))
    (hs : s < N) (hj1 : 1 ≤ j) (hj : j < 2 ^ cm) :
    decN P G (G + cm) (rwEncN G cm P (s + j * N) t) = s + j * N :=
  dec_cosetJ hP hG (by rwa [Nat.one_mul]) hcap hs hj1 hj

/-! ### One multiplication -/

/-- a register's full index `a < 2^(P*cm)`: coset index `a mod 2^cm`, runway digits above -/
def cosetEnc (G cm P N r a : Nat) : Nat := rwEncN G cm P (r + a % 2 ^ cm * N) (a >>> cm)

/-- at one piece a register's index is its coset value, reduced modulo `2^(G + cm)` -/
theorem cosetEnc_one (G cm N r a : Nat) :
    cosetEnc G cm 1 N r a = (r + a % 2 ^ cm * N) % 2 ^ (G + cm) :=
  rwEncN_one G cm _ _

/-- an index good for a multiplication of `n`-entry passes, its coset index at least `J0` -/
def GoodIxJ (J0 P cm n a : Nat) : Prop :=
  J0 ≤ a % 2 ^ cm ∧ a % 2 ^ cm + n < 2 ^ cm ∧ Room P cm n (a >>> cm)

/-- an index good for a multiplication of `n`-entry passes -/
def GoodIx (P cm n a : Nat) : Prop := GoodIxJ 1 P cm n a

/-- the index of coset `j` with digits `t` -/
theorem cosetEnc_ix {G cm P N r j t : Nat} (hj : j < 2 ^ cm) :
    cosetEnc G cm P N r (j + 2 ^ cm * t) = rwEncN G cm P (r + j * N) t := by
  unfold cosetEnc
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add]

theorem ix_lt {cm P j t : Nat} (hP : 0 < P) (hj : j < 2 ^ cm) (ht : t < 2 ^ ((P - 1) * cm)) :
    j + 2 ^ cm * t < 2 ^ (P * cm) := by
  have h1 : 2 ^ cm * t + 2 ^ cm ≤ 2 ^ cm * 2 ^ ((P - 1) * cm) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  rw [← pow_add, show cm + (P - 1) * cm = P * cm by
    have := pred_mul_add (G := cm) hP; omega] at h1
  omega

theorem ix_digits {cm P a : Nat} (ha : a < 2 ^ (P * cm)) : a >>> cm < 2 ^ ((P - 1) * cm) := by
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add]
  by_cases hP : P = 0
  · subst hP; simp at ha; subst ha; exact Nat.two_pow_pos _
  · rwa [show cm + (P - 1) * cm = P * cm by
      have := pred_mul_add (G := cm) (show 0 < P by omega); omega]

/-- one multiplication's two passes map a good pair of cosets (source residue `r`, target
residue `0`) to cosets of residues `F·r mod N` (target) and `0` (source). The pass tables are
read through the sums they produce: `Σ T₀ ≡ F·(source)` and `Σ T₁ ≡ -Fᵢ·(target)`. The
indices' coset parts are at least `J0`, and `J0` copies of `N` exceed every runway weight. -/
theorem mult_cosetJ {P G cm N n F Fi r au av J0 : Nat} (T0 T1 : Nat → Nat → Nat)
    (hP : 0 < P) (hG : 0 < G) (hN : 0 < N) (hcap : N ≤ 2 ^ (P * G))
    (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N) (hr : r < N)
    (hFF : F * Fi % N = 1 % N)
    (hu : au < 2 ^ (P * cm)) (hv : av < 2 ^ (P * cm))
    (gu : GoodIxJ J0 P cm n au) (gv : GoodIxJ J0 P cm n av)
    (h0 : ∀ y, (∑ k ∈ Finset.range n, T0 y k) % N = F * decN P G (G + cm) y % N)
    (h0lt : ∀ y, ∀ k < n, T0 y k < N)
    (h1 : ∀ y, (∑ k ∈ Finset.range n, T1 y k + Fi * decN P G (G + cm) y) % N = 0)
    (h1lt : ∀ y, ∀ k < n, T1 y k < N) :
    let u := cosetEnc G cm P N r au
    let v' := addPN P (G + cm) (cosetEnc G cm P N 0 av) (tabA G n (T0 u))
    ∃ au' av', au' < 2 ^ (P * cm) ∧ av' < 2 ^ (P * cm) ∧
      v' = cosetEnc G cm P N (F * r % N) av' ∧
      addPN P (G + cm) u (tabA G n (T1 v')) = cosetEnc G cm P N 0 au' := by
  intro u v'
  obtain ⟨gu1, gu2, gu3⟩ := gu
  obtain ⟨gv1, gv2, gv3⟩ := gv
  have hlt : ∀ (T : Nat → Nat), (∀ k < n, T k < N) → ∀ k < n, T k < 2 ^ (P * G) :=
    fun T h k hk ↦ lt_of_lt_of_le (h k hk) hcap
  have hsum_lt : ∀ (T : Nat → Nat), (∀ k < n, T k < N) →
      ∑ k ∈ Finset.range n, T k ≤ n * N - n := fun T h ↦ by
    calc ∑ k ∈ Finset.range n, T k ≤ ∑ _k ∈ Finset.range n, (N - 1) :=
          Finset.sum_le_sum (fun k hk ↦ by have := h k (Finset.mem_range.mp hk); omega)
      _ = n * N - n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_sub_one]
  have hqlt : ∀ (s : Nat) (T : Nat → Nat), s < N → (∀ k < n, T k < N) →
      (s + ∑ k ∈ Finset.range n, T k) / N ≤ n := fun s T hs h ↦ by
    have h1 := hsum_lt T h
    have h2 : (n + 1) * N = n * N + N := by ring
    have h3 : s + ∑ k ∈ Finset.range n, T k < N * (n + 1) := by rw [Nat.mul_comm]; omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h3)
  obtain ⟨ju, hju⟩ : ∃ ju, au % 2 ^ cm = ju := ⟨_, rfl⟩
  obtain ⟨jv, hjv⟩ : ∃ jv, av % 2 ^ cm = jv := ⟨_, rfl⟩
  rw [hju] at gu1 gu2
  rw [hjv] at gv1 gv2
  have eu : u = rwEncN G cm P (r + ju * N) (au >>> cm) := by
    show cosetEnc G cm P N r au = _
    unfold cosetEnc; rw [hju]
  have ev : cosetEnc G cm P N 0 av = rwEncN G cm P (jv * N) (av >>> cm) := by
    unfold cosetEnc; rw [hjv, Nat.zero_add]
  -- the source decodes exactly
  have hdu : decN P G (G + cm) u = r + ju * N := by
    rw [eu]; exact dec_cosetJ hP hG hwrap hcap hr gu1 (by omega)
  -- pass 0: the target gains the source's product
  have hq0 := hqlt 0 (T0 u) hN (h0lt u)
  obtain ⟨tv', htv', hv'⟩ := pass_coset (s := 0) (j := jv) (t := av >>> cm)
    (n := n) (T := T0 u) hP hN hcap hN (ix_digits hv) gv3 (hlt _ (h0lt u)) (by omega)
  have hS0 : (∑ k ∈ Finset.range n, T0 u k) % N = F * r % N := by
    rw [h0, hdu, Nat.mul_add, Nat.add_mod, show F * (ju * N) = F * ju * N by ring,
      Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
  generalize hS0d : ∑ k ∈ Finset.range n, T0 u k = S0 at hv' hS0 hq0
  simp only [Nat.zero_add] at hv' hq0
  rw [hS0] at hv'
  generalize hq0d : S0 / N = q0 at hv' hq0
  have hv'e : v' = rwEncN G cm P (F * r % N + (jv + q0) * N) tv' := by
    show addPN P (G + cm) (cosetEnc G cm P N 0 av) (tabA G n (T0 u)) = _
    rw [ev]; exact hv'
  have hjv' : jv + q0 < 2 ^ cm := by omega
  have hFr : F * r % N < N := Nat.mod_lt _ hN
  have hdv : decN P G (G + cm) v' = F * r % N + (jv + q0) * N := by
    rw [hv'e]; exact dec_cosetJ hP hG hwrap hcap hFr (by omega) hjv'
  -- pass 1: the source loses its residue
  have hq1 := hqlt r (T1 v') hr (h1lt v')
  obtain ⟨tu', htu', hu'⟩ := pass_coset (s := r) (j := ju) (t := au >>> cm)
    (n := n) (T := T1 v') hP hN hcap hr (ix_digits hu) gu3 (hlt _ (h1lt v')) (by omega)
  have hS1 : (r + ∑ k ∈ Finset.range n, T1 v' k) % N = 0 := by
    have e1 := h1 v'
    rw [hdv] at e1
    have e2 : Fi * (F * r % N + (jv + q0) * N) % N = r % N := by
      rw [Nat.mul_add, show Fi * ((jv + q0) * N) = Fi * (jv + q0) * N by ring,
        Nat.add_mul_mod_self_right, Nat.mul_mod_mod, show Fi * (F * r) = F * Fi * r by ring,
        ← Nat.mod_mul_mod, hFF, Nat.mod_mul_mod, Nat.one_mul]
    rw [Nat.add_comm, ← Nat.add_mod_mod, ← e2, Nat.add_mod_mod]
    exact e1
  generalize hS1d : ∑ k ∈ Finset.range n, T1 v' k = S1 at hu' hS1 hq1
  rw [hS1, Nat.zero_add] at hu'
  generalize hq1d : (r + S1) / N = q1 at hu' hq1
  refine ⟨ju + q1 + 2 ^ cm * tu', jv + q0 + 2 ^ cm * tv', ix_lt hP (by omega) htu',
    ix_lt hP hjv' htv', ?_, ?_⟩
  · rw [cosetEnc_ix hjv']; exact hv'e
  · rw [cosetEnc_ix (by omega), Nat.zero_add, eu]; exact hu'

/-- one multiplication's two passes map a good pair of cosets (source residue `r`, target
residue `0`) to cosets of residues `F·r mod N` (target) and `0` (source): `mult_cosetJ` at
`J0 = 1`. -/
theorem mult_coset {P G cm N n F Fi r au av : Nat} (T0 T1 : Nat → Nat → Nat)
    (hP : 0 < P) (hG : 0 < G) (hN : 0 < N) (hcap : N ≤ 2 ^ (P * G))
    (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ N) (hr : r < N)
    (hFF : F * Fi % N = 1 % N)
    (hu : au < 2 ^ (P * cm)) (hv : av < 2 ^ (P * cm))
    (gu : GoodIx P cm n au) (gv : GoodIx P cm n av)
    (h0 : ∀ y, (∑ k ∈ Finset.range n, T0 y k) % N = F * decN P G (G + cm) y % N)
    (h0lt : ∀ y, ∀ k < n, T0 y k < N)
    (h1 : ∀ y, (∑ k ∈ Finset.range n, T1 y k + Fi * decN P G (G + cm) y) % N = 0)
    (h1lt : ∀ y, ∀ k < n, T1 y k < N) :
    let u := cosetEnc G cm P N r au
    let v' := addPN P (G + cm) (cosetEnc G cm P N 0 av) (tabA G n (T0 u))
    ∃ au' av', au' < 2 ^ (P * cm) ∧ av' < 2 ^ (P * cm) ∧
      v' = cosetEnc G cm P N (F * r % N) av' ∧
      addPN P (G + cm) u (tabA G n (T1 v')) = cosetEnc G cm P N 0 au' :=
  mult_cosetJ T0 T1 hP hG hN hcap (by rwa [Nat.one_mul]) hr hFF hu hv gu gv h0 h0lt h1 h1lt

end FormalRV.Audit.Shared.Runway

#verify_clean FormalRV.Audit.Shared.Runway.pass_coset
#verify_clean FormalRV.Audit.Shared.Runway.dec_cosetJ
#verify_clean FormalRV.Audit.Shared.Runway.dec_coset
#verify_clean FormalRV.Audit.Shared.Runway.mult_cosetJ
#verify_clean FormalRV.Audit.Shared.Runway.mult_coset
