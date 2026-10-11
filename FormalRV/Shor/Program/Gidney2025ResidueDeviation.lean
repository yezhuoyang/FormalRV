/-
  FormalRV.Shor.Program.Gidney2025ResidueDeviation: the deviation of the truncated residue sum
  (Gidney 2025, main.tex l.367-404, eq. deviated-sum-2), with an explicit constant.

  The circuit adds `A` table entries `((s mod L mod N) >> t) mod T`, `T = N >> t`, in an
  accumulator modulo `T`.  When the untruncated terms add up to `X` modulo `L` (`X < L`) and
  `2^f · |L bmod N| < N`, the accumulated word is within cyclic distance

      (2^f·(A + 1) + T·(A - 1)) / 2^f  ≤  A·(1 + (T + 1)/2^f) + 1

  of `(X mod N) >> t` (`truncated_sum_deviation`, `truncated_sum_devDelta`).  The proof keeps the
  cancellation between the `A` floor errors (each in `(-1, 0]`) and the wraps modulo `N` (each
  adds `N mod 2^t < 2^t`, so `≥ 0`): their sum stays in `(-A, A)`, not `(-A, 2A)`.

  `windowed_sum_deviation` is the statement for the windowed table of the residue number system,
  and `contribOf_sum_deviation` joins it with the reconstruction `crt_sum_contribOf`.
-/
import Mathlib.Tactic
import FormalRV.Shor.Program.Gidney2025ResidueCRT
import FormalRV.Shor.Program.Gidney2025ResidueDistance
import FormalRV.Arithmetic.Windowed.WindowedArith
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.Program.Gidney2025Residue

open Finset

/-! ## The deviation of the truncated sum -/

/-- The design's deviation constant `δ = A·(1 + (T+1)/2^f) + 1` in `T`-units, rounded down
(a cyclic distance is an integer): `A` table entries, truncated modulus `T`, `f` fractional bits. -/
def devDelta (A T f : ℕ) : ℕ := A + 1 + A * (T + 1) / 2 ^ f

/-- The integer inequality behind the deviation bound. `N = T·B + ρ` is the modulus cut at
`B = 2^t`; the accumulated sum `C` of residues below `N` differs from `V + q·ℓ` by `N·k`; `B·D`
is what the truncated accumulator is off by after removing `T·k`. The floor errors (`-R`, `≥ -A·B`)
and the wrap errors (`ρ·k`, `≤ A·B`) have opposite signs, so `|D|` is about `A`, not `2A`. -/
theorem dev_core (N T B ρ F Lp A q ℓ k C V V₀ R D : ℤ)
    (hN : N = T * B + ρ) (hNpos : 0 < N) (hB : 0 < B) (hT : 0 ≤ T) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ B)
    (hF : 0 ≤ F) (hLp : F * Lp ≤ N) (hℓ : |ℓ| ≤ Lp) (hq0 : 0 ≤ q)
    (hC0 : 0 ≤ C) (hC : C ≤ A * N) (hV0 : 0 ≤ V) (hV : V ≤ N) (hV₀0 : 0 ≤ V₀) (hV₀ : V₀ ≤ B)
    (hR0 : 0 ≤ R) (hR : R ≤ A * B)
    (hk : N * k = C - V - q * ℓ) (hD : B * D = V₀ + q * ℓ + ρ * k - R) :
    F * |D| ≤ F * (A + 1) + T * q := by
  have key : N * (B * D) = N * V₀ + T * B * (q * ℓ) + ρ * C - ρ * V - N * R := by
    linear_combination N * hD + ρ * hk + (q * ℓ) * hN
  obtain ⟨hℓ1, hℓ2⟩ := abs_le.mp hℓ
  have hFℓ1 : F * ℓ ≤ N := (mul_le_mul_of_nonneg_left hℓ2 hF).trans hLp
  have hFℓ2 : -N ≤ F * ℓ := by
    have := mul_le_mul_of_nonneg_left hℓ1 hF
    linarith
  have hTBq : 0 ≤ T * B * q := mul_nonneg (mul_nonneg hT hB.le) hq0
  have hFN : 0 ≤ F * N := mul_nonneg hF hNpos.le
  -- the five terms, each side
  have t1 : F * N * V₀ ≤ F * N * B := mul_le_mul_of_nonneg_left hV₀ hFN
  have t1' : 0 ≤ F * N * V₀ := mul_nonneg hFN hV₀0
  have t2 : T * B * q * (F * ℓ) ≤ T * B * q * N := mul_le_mul_of_nonneg_left hFℓ1 hTBq
  have t2' : -(T * B * q * N) ≤ T * B * q * (F * ℓ) := by
    have := mul_le_mul_of_nonneg_left hFℓ2 hTBq
    linarith
  have t3 : F * (ρ * C) ≤ F * (B * (A * N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hρ hC hC0 hB.le) hF
  have t3' : 0 ≤ F * (ρ * C) := mul_nonneg hF (mul_nonneg hρ0 hC0)
  have t4 : F * (ρ * V) ≤ F * (B * N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hρ hV hV0 hB.le) hF
  have t4' : 0 ≤ F * (ρ * V) := mul_nonneg hF (mul_nonneg hρ0 hV0)
  have t5 : F * N * R ≤ F * N * (A * B) := mul_le_mul_of_nonneg_left hR hFN
  have t5' : 0 ≤ F * N * R := mul_nonneg hFN hR0
  have hNB : 0 < N * B := mul_pos hNpos hB
  have up : N * B * (F * D) ≤ N * B * (F * (A + 1) + T * q) := by
    have e : N * B * (F * D) =
        F * N * V₀ + T * B * q * (F * ℓ) + F * (ρ * C) - F * (ρ * V) - F * N * R := by
      linear_combination F * key
    rw [e]
    nlinarith [t1, t2, t3, t4', t5']
  have lo : N * B * (-(F * D)) ≤ N * B * (F * (A + 1) + T * q) := by
    have e : N * B * (-(F * D)) =
        -(F * N * V₀) - T * B * q * (F * ℓ) - F * (ρ * C) + F * (ρ * V) + F * N * R := by
      linear_combination (-F) * key
    rw [e]
    nlinarith [t1', t2', t3', t4, t5]
  have hup := le_of_mul_le_mul_left up hNB
  have hlo := le_of_mul_le_mul_left lo hNB
  calc F * |D| = |F * D| := by rw [abs_mul, abs_of_nonneg hF]
    _ ≤ F * (A + 1) + T * q := abs_le.mpr ⟨by linarith, hup⟩

/-- Quotient and remainder, summed over a family. -/
private theorem sum_div_add_mod {ι : Type*} (S : Finset ι) (g : ι → ℕ) (b : ℕ) :
    ∑ a ∈ S, g a = b * ∑ a ∈ S, g a / b + ∑ a ∈ S, g a % b := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => (Nat.div_add_mod _ _).symm

/-- The signed residue of `L` modulo `N`, of absolute value the balanced residue `|L bmod N|`
(the program's `bmodAbs(L, N)`). -/
private theorem exists_signed_residue (L N : ℕ) (hN : 0 < N) :
    ∃ ℓ kL : ℤ, (L : ℤ) = N * kL + ℓ ∧
      |ℓ| ≤ ((if L % N < (N + 1) / 2 then L % N else N - L % N : ℕ) : ℤ) := by
  have hdm : (L : ℤ) = N * ((L / N : ℕ) : ℤ) + ((L % N : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod L N).symm
  have hlt := Nat.mod_lt L hN
  split_ifs with h
  · exact ⟨((L % N : ℕ) : ℤ), ((L / N : ℕ) : ℤ), hdm, by rw [abs_of_nonneg (by positivity)]⟩
  · refine ⟨((L % N : ℕ) : ℤ) - N, ((L / N : ℕ) : ℤ) + 1, by rw [hdm]; ring, ?_⟩
    rw [abs_of_nonpos (by omega), Nat.cast_sub hlt.le]
    omega

/-- ★★ **T3, the deviation of the truncated sum (eq. deviated-sum-2 with an explicit constant).**
A family of `A` numbers `s a` below `L` whose sum is `X` modulo `L` (`X < L`), each reduced modulo
`N`, cut at `2^t` and reduced modulo `T = N / 2^t`, adds up to a word within cyclic distance
`(2^f·(A + 1) + T·(A - 1)) / 2^f` of `(X mod N) / 2^t`, when `2^f · |L bmod N| < N`. -/
theorem truncated_sum_deviation {ι : Type*} (S : Finset ι) (s : ι → ℕ) (L N t f X : ℕ)
    (hs : ∀ a ∈ S, s a < L) (hX : X < L) (hcong : ∑ a ∈ S, s a ≡ X [MOD L])
    (hdev : 2 ^ f * (if L % N < (N + 1) / 2 then L % N else N - L % N) < N) :
    2 ^ f * devNum (N / 2 ^ t) (∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t)) (X % N / 2 ^ t) ≤
      2 ^ f * (S.card + 1) + N / 2 ^ t * (S.card - 1) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; simp at hdev
  have hB : 0 < 2 ^ t := Nat.two_pow_pos t
  -- the multiple of `L` in the sum
  have hmod : (∑ a ∈ S, s a) % L = X := by
    have h : (∑ a ∈ S, s a) % L = X % L := hcong
    rwa [Nat.mod_eq_of_lt hX] at h
  have hsum : ∑ a ∈ S, s a = L * ((∑ a ∈ S, s a) / L) + X := by
    conv_lhs => rw [← Nat.div_add_mod (∑ a ∈ S, s a) L, hmod]
  have hq : (∑ a ∈ S, s a) / L ≤ S.card - 1 := by
    have hle : ∑ a ∈ S, s a ≤ S.card * (L - 1) := by
      calc ∑ a ∈ S, s a ≤ ∑ _a ∈ S, (L - 1) :=
            sum_le_sum fun a ha => Nat.le_sub_one_of_lt (hs a ha)
        _ = S.card * (L - 1) := by simp
    have hL : 0 < L := by omega
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, zero_mul] at hle
      rw [Nat.le_zero.mp hle, Nat.zero_div]
      exact Nat.zero_le _
    · have h1 : (∑ a ∈ S, s a) / L < S.card := by
        rw [Nat.div_lt_iff_lt_mul hL]
        calc ∑ a ∈ S, s a ≤ S.card * (L - 1) := hle
          _ < S.card * L := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega
  -- quotients and remainders of the three reductions
  have e1 := sum_div_add_mod S s N
  have e2 := sum_div_add_mod S (fun a => s a % N) (2 ^ t)
  have e3 := sum_div_add_mod S (fun a => s a % N / 2 ^ t) (N / 2 ^ t)
  have bC : ∑ a ∈ S, s a % N ≤ S.card * N := by
    calc ∑ a ∈ S, s a % N ≤ ∑ _a ∈ S, N := sum_le_sum fun a _ => (Nat.mod_lt _ hN).le
      _ = S.card * N := by simp
  have bR : ∑ a ∈ S, s a % N % 2 ^ t ≤ S.card * 2 ^ t := by
    calc ∑ a ∈ S, s a % N % 2 ^ t ≤ ∑ _a ∈ S, 2 ^ t :=
          sum_le_sum fun a _ => (Nat.mod_lt _ hB).le
      _ = S.card * 2 ^ t := by simp
  have e4 := (Nat.div_add_mod X N).symm
  have e5 := (Nat.div_add_mod (X % N) (2 ^ t)).symm
  have e6 := (Nat.div_add_mod N (2 ^ t)).symm
  obtain ⟨ℓ, kL, EL, hℓ⟩ := exists_signed_residue L N hN
  -- the same facts over the integers
  have ES : ((∑ a ∈ S, s a : ℕ) : ℤ) = L * (((∑ a ∈ S, s a) / L : ℕ) : ℤ) + X := by
    exact_mod_cast hsum
  have E1 : ((∑ a ∈ S, s a : ℕ) : ℤ) =
      N * ((∑ a ∈ S, s a / N : ℕ) : ℤ) + ((∑ a ∈ S, s a % N : ℕ) : ℤ) := by exact_mod_cast e1
  have E2 : ((∑ a ∈ S, s a % N : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) *
      ((∑ a ∈ S, s a % N / 2 ^ t : ℕ) : ℤ) + ((∑ a ∈ S, s a % N % 2 ^ t : ℕ) : ℤ) := by
    exact_mod_cast e2
  have E3 : ((∑ a ∈ S, s a % N / 2 ^ t : ℕ) : ℤ) = ((N / 2 ^ t : ℕ) : ℤ) *
      ((∑ a ∈ S, s a % N / 2 ^ t / (N / 2 ^ t) : ℕ) : ℤ) +
      ((∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t) : ℕ) : ℤ) := by exact_mod_cast e3
  have E4 : (X : ℤ) = N * ((X / N : ℕ) : ℤ) + ((X % N : ℕ) : ℤ) := by exact_mod_cast e4
  have E5 : ((X % N : ℕ) : ℤ) = ((2 ^ t : ℕ) : ℤ) * ((X % N / 2 ^ t : ℕ) : ℤ) +
      ((X % N % 2 ^ t : ℕ) : ℤ) := by exact_mod_cast e5
  have E6 : (N : ℤ) = ((2 ^ t : ℕ) : ℤ) * ((N / 2 ^ t : ℕ) : ℤ) + ((N % 2 ^ t : ℕ) : ℤ) := by
    exact_mod_cast e6
  generalize hqdef : (((∑ a ∈ S, s a) / L : ℕ) : ℤ) = q at ES
  have hq0 : 0 ≤ q := by rw [← hqdef]; positivity
  set k : ℤ := ((X / N : ℕ) : ℤ) + q * kL - ((∑ a ∈ S, s a / N : ℕ) : ℤ) with hkdef
  set D : ℤ := ((∑ a ∈ S, s a % N / 2 ^ t : ℕ) : ℤ) - ((X % N / 2 ^ t : ℕ) : ℤ) -
    ((N / 2 ^ t : ℕ) : ℤ) * k with hDdef
  have hk : (N : ℤ) * k = ((∑ a ∈ S, s a % N : ℕ) : ℤ) - ((X % N : ℕ) : ℤ) - q * ℓ := by
    linear_combination (-1 : ℤ) * E4 - q * EL + E1 - ES
  have hD : ((2 ^ t : ℕ) : ℤ) * D = ((X % N % 2 ^ t : ℕ) : ℤ) + q * ℓ +
      ((N % 2 ^ t : ℕ) : ℤ) * k - ((∑ a ∈ S, s a % N % 2 ^ t : ℕ) : ℤ) := by
    linear_combination (-1 : ℤ) * E2 + E5 + k * E6 - hk
  have hacc : ((∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t) : ℕ) : ℤ) =
      ((X % N / 2 ^ t : ℕ) : ℤ) + D + ((N / 2 ^ t : ℕ) : ℤ) *
        (k - ((∑ a ∈ S, s a % N / 2 ^ t / (N / 2 ^ t) : ℕ) : ℤ)) := by
    linear_combination (-1 : ℤ) * E3
  have hdist := devNum_le_natAbs _ _ _ D _ hacc
  have hcore := dev_core (N : ℤ) ((N / 2 ^ t : ℕ) : ℤ) ((2 ^ t : ℕ) : ℤ) ((N % 2 ^ t : ℕ) : ℤ)
    ((2 ^ f : ℕ) : ℤ) ((if L % N < (N + 1) / 2 then L % N else N - L % N : ℕ) : ℤ)
    (S.card : ℤ) q ℓ k ((∑ a ∈ S, s a % N : ℕ) : ℤ) ((X % N : ℕ) : ℤ)
    ((X % N % 2 ^ t : ℕ) : ℤ) ((∑ a ∈ S, s a % N % 2 ^ t : ℕ) : ℤ) D
    (by rw [E6]; ring) (by exact_mod_cast hN) (by exact_mod_cast hB) (by positivity)
    (by positivity) (by exact_mod_cast (Nat.mod_lt N hB).le) (by positivity)
    (by exact_mod_cast hdev.le) hℓ hq0 (by positivity) (by exact_mod_cast bC)
    (by positivity) (by exact_mod_cast (Nat.mod_lt X hN).le) (by positivity)
    (by exact_mod_cast (Nat.mod_lt (X % N) hB).le) (by positivity) (by exact_mod_cast bR) hk hD
  have hnat : 2 ^ f * D.natAbs ≤ 2 ^ f * (S.card + 1) + N / 2 ^ t * ((∑ a ∈ S, s a) / L) := by
    have h : ((2 ^ f * D.natAbs : ℕ) : ℤ) ≤
        ((2 ^ f * (S.card + 1) + N / 2 ^ t * ((∑ a ∈ S, s a) / L) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natCast_natAbs, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hqdef,
        Nat.cast_add, Nat.cast_one]
      exact hcore
    exact_mod_cast h
  calc 2 ^ f * devNum (N / 2 ^ t) (∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t)) (X % N / 2 ^ t)
      ≤ 2 ^ f * D.natAbs := Nat.mul_le_mul_left _ hdist
    _ ≤ 2 ^ f * (S.card + 1) + N / 2 ^ t * ((∑ a ∈ S, s a) / L) := hnat
    _ ≤ 2 ^ f * (S.card + 1) + N / 2 ^ t * (S.card - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _

/-- ★★ **T3 with the design's constant** `δ = A·(1 + (T+1)/2^f) + 1`. -/
theorem truncated_sum_devDelta {ι : Type*} (S : Finset ι) (s : ι → ℕ) (L N t f X : ℕ)
    (hs : ∀ a ∈ S, s a < L) (hX : X < L) (hcong : ∑ a ∈ S, s a ≡ X [MOD L])
    (hdev : 2 ^ f * (if L % N < (N + 1) / 2 then L % N else N - L % N) < N) :
    devNum (N / 2 ^ t) (∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t)) (X % N / 2 ^ t) ≤
      devDelta S.card (N / 2 ^ t) f := by
  have h := truncated_sum_deviation S s L N t f X hs hX hcong hdev
  have hF : 0 < 2 ^ f := Nat.two_pow_pos f
  rw [devDelta, show S.card + 1 + S.card * (N / 2 ^ t + 1) / 2 ^ f =
    (S.card * (N / 2 ^ t + 1) + (S.card + 1) * 2 ^ f) / 2 ^ f by
      rw [Nat.add_mul_div_right _ _ hF, Nat.add_comm],
    Nat.le_div_iff_mul_le hF]
  have h2 : N / 2 ^ t * (S.card - 1) ≤ S.card * (N / 2 ^ t + 1) := by
    calc N / 2 ^ t * (S.card - 1) ≤ N / 2 ^ t * S.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = S.card * (N / 2 ^ t) := Nat.mul_comm _ _
      _ ≤ S.card * (N / 2 ^ t + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  calc devNum (N / 2 ^ t) (∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t)) (X % N / 2 ^ t) * 2 ^ f
      = 2 ^ f * devNum (N / 2 ^ t) (∑ a ∈ S, s a % N / 2 ^ t % (N / 2 ^ t)) (X % N / 2 ^ t) :=
        Nat.mul_comm _ _
    _ ≤ 2 ^ f * (S.card + 1) + N / 2 ^ t * (S.card - 1) := h
    _ ≤ S.card * (N / 2 ^ t + 1) + (S.card + 1) * 2 ^ f := by
        rw [Nat.mul_comm (2 ^ f), Nat.add_comm]; exact Nat.add_le_add_right h2 _

/-- ★★ **T3 for the windowed table sum** (the program's `lookup4Val` over `W` windows of `w` bits;
`w = 1` is the paper's bit-selected `C_{j,k}`): `n` moduli `p i` with `L = ∏ p i`, coefficients
`u i` that reconstruct `X` from its residues modulo `L`, and every residue within `W·w` bits. -/
theorem windowed_sum_deviation (p u : ℕ → ℕ) (n W w N t f X : ℕ)
    (hfit : ∀ i < n, p i ≤ 2 ^ (W * w))
    (hcrt : ∑ i ∈ range n, X % p i * u i ≡ X [MOD ∏ k ∈ range n, p k])
    (hX : X < ∏ k ∈ range n, p k)
    (hdev : 2 ^ f * (if (∏ k ∈ range n, p k) % N < (N + 1) / 2 then (∏ k ∈ range n, p k) % N
      else N - (∏ k ∈ range n, p k) % N) < N) :
    devNum (N / 2 ^ t)
      (∑ i ∈ range n, ∑ j ∈ range W,
        u i * 2 ^ (j * w) * (X % p i / 2 ^ (j * w) % 2 ^ w) % (∏ k ∈ range n, p k) % N / 2 ^ t %
          (N / 2 ^ t))
      (X % N / 2 ^ t) ≤ devDelta (n * W) (N / 2 ^ t) f := by
  generalize hLdef : ∏ k ∈ range n, p k = L at hcrt hX hdev ⊢
  have hL : 0 < L := by omega
  have hpos : ∀ i < n, 0 < p i := fun i hi =>
    Nat.pos_of_ne_zero fun h0 => hL.ne' (by rw [← hLdef]; exact prod_eq_zero (mem_range.mpr hi) h0)
  have hdigits : ∀ i < n, ∑ j ∈ range W, u i * 2 ^ (j * w) * (X % p i / 2 ^ (j * w) % 2 ^ w) =
      X % p i * u i := by
    intro i hi
    have hr : X % p i < (2 ^ w) ^ W := by
      rw [← pow_mul, Nat.mul_comm]
      exact (Nat.mod_lt X (hpos i hi)).trans_le (hfit i hi)
    conv_rhs => rw [FormalRV.Shor.WindowedArith.windowed_expansion w W _ hr, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [FormalRV.Shor.WindowedArith.window, ← pow_mul, Nat.mul_comm w j]
    ring
  have hcong : ∑ a ∈ range n ×ˢ range W,
      u a.1 * 2 ^ (a.2 * w) * (X % p a.1 / 2 ^ (a.2 * w) % 2 ^ w) % L ≡ X [MOD L] := by
    have h1 : ∑ a ∈ range n ×ˢ range W,
        u a.1 * 2 ^ (a.2 * w) * (X % p a.1 / 2 ^ (a.2 * w) % 2 ^ w) % L ≡
        ∑ a ∈ range n ×ˢ range W,
          u a.1 * 2 ^ (a.2 * w) * (X % p a.1 / 2 ^ (a.2 * w) % 2 ^ w) [MOD L] := by
      unfold Nat.ModEq
      rw [← sum_nat_mod]
    refine h1.trans ?_
    rw [sum_product, sum_congr rfl fun i hi => hdigits i (mem_range.mp hi)]
    exact hcrt
  have h := truncated_sum_devDelta (range n ×ˢ range W)
    (fun a => u a.1 * 2 ^ (a.2 * w) * (X % p a.1 / 2 ^ (a.2 * w) % 2 ^ w) % L) L N t f X
    (fun a _ => Nat.mod_lt _ hL) hX hcong hdev
  rw [card_product, card_range, card_range, sum_product] at h
  exact h

/-- ★★ **T2 and T3 together, for `contribOf`**: distinct primes below `2 ^ 128`, each within
`W·w` bits. The windowed, truncated table sum of `approxModexp` is within `devDelta (n·W) T f` of
`(X mod N) / 2^t` on the circle of `T = N / 2^t` points. -/
theorem contribOf_sum_deviation (p : ℕ → ℕ) (n W w N t f X : ℕ)
    (hp : ∀ i < n, (p i).Prime) (hinj : ∀ i < n, ∀ k < n, p i = p k → i = k)
    (hsmall : ∀ i < n, p i < 2 ^ 128) (hfit : ∀ i < n, p i ≤ 2 ^ (W * w))
    (hX : X < ∏ k ∈ range n, p k)
    (hdev : 2 ^ f * (if (∏ k ∈ range n, p k) % N < (N + 1) / 2 then (∏ k ∈ range n, p k) % N
      else N - (∏ k ∈ range n, p k) % N) < N) :
    devNum (N / 2 ^ t)
      (∑ i ∈ range n, ∑ j ∈ range W,
        contribOf (∏ k ∈ range n, p k) (p i) * 2 ^ (j * w) * (X % p i / 2 ^ (j * w) % 2 ^ w) %
          (∏ k ∈ range n, p k) % N / 2 ^ t % (N / 2 ^ t))
      (X % N / 2 ^ t) ≤ devDelta (n * W) (N / 2 ^ t) f :=
  windowed_sum_deviation p (fun i => contribOf (∏ k ∈ range n, p k) (p i)) n W w N t f X hfit
    (crt_sum_contribOf p n hp hinj hsmall X) hX hdev

#verify_clean dev_core
#verify_clean truncated_sum_deviation
#verify_clean truncated_sum_devDelta
#verify_clean windowed_sum_deviation
#verify_clean contribOf_sum_deviation

end FormalRV.Shor.Program.Gidney2025Residue
