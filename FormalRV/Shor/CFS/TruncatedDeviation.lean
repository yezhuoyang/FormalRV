/-
  FormalRV.Shor.CFS.TruncatedDeviation — the paper's ACTUAL truncated-modular accumulator (loop4) and
  its modular-deviation bound `Δ_N ≤ A·2^t` (Gidney 2025 eq:deviated-sum).

  The CFS `TruncatedAccumulation` models truncation by `truncShift`-ing the running sum with NO modular
  reduction.  The paper's `loop4` does something different: it accumulates PRE-TRUNCATED addends
  `(sₖ mod N) ≫ t` modulo the TRUNCATED modulus `N ≫ t` (main.tex eq:deviated-sum, App. A `loop4`
  which reduces `Q_acc` mod `trunc = N≫t` each step).  This file models THAT accumulator faithfully
  and proves its deviation from the exact mod-`N` sum is `≤ A·2^t` — no cheating (the bound is proven
  for the actual accumulator the circuit computes, not a proxy), reusing the `modDev` metric API
  (`modDev_triangle`, `modDev_add_right`, `modDev_le_sub`, `modDev_chain`).

  Two per-addition error sources, exactly as the paper describes:
    * truncation drops the low `t` bits of each addend (error `< 2^t`);
    * the accumulator wraps mod `N≫t` (whose `≪t` is `N − (N mod 2^t) < N`), so each wrap is off by
      `N mod 2^t < 2^t`.
  Both are bounded by `2^t` per step, giving `A·2^t` over `A` additions.
-/
import FormalRV.Shor.CFS.TruncatedAccumulation

namespace FormalRV.CFS

open scoped BigOperators

/-! ## §1. Small `modDev` helpers (reducing the left argument mod `N`; the `≤ c` gap bound). -/

/-- `modDev` only sees its arguments mod `N`, so reducing the left argument is free. -/
theorem modDev_mod_left (N a b : ℕ) : modDev N (a % N) b = modDev N a b := by
  simp only [modDev, fwdDist, Nat.mod_mod]

/-- `modDev` only sees its arguments mod `N`, so reducing the right argument is free. -/
theorem modDev_mod_right (N a b : ℕ) : modDev N a (b % N) = modDev N a b := by
  simp only [modDev, fwdDist, Nat.mod_mod]

/-- Adding a full period `N` to the left argument is free. -/
theorem modDev_add_period_left (N a b : ℕ) : modDev N (a + N) b = modDev N a b := by
  rw [← modDev_mod_left N (a + N) b, Nat.add_mod_right, modDev_mod_left]

/-- **Backward gap bound**: `Δ_N(b + (N − d), b) ≤ d` for `d ≤ N` (going backward by `d`). -/
theorem modDev_add_sub_le (N b d : ℕ) (hN : 0 < N) (hd : d ≤ N) :
    modDev N (b + (N - d)) b ≤ d := by
  have h : modDev N (b + (N - d)) b = modDev N (b + N) (b + d) := by
    rw [← modDev_add_right N (b + (N - d)) b d hN]
    congr 1; omega
  rw [h, modDev_add_period_left, modDev_comm]
  have := modDev_le_sub N (b + d) b hN (by omega)
  omega

/-! ## §2. The per-step truncated-accumulation deviation (`≤ 2^t`). -/

/-- **One truncated-mod addition deviates by `≤ 2^t`.**  Comparing the exact partial value
    `a·2^t + σ` (accumulator `a` in the shifted view, plus a fresh addend `σ < N`) with the
    truncated-mod update `((a + σ≫t) mod (N≫t))·2^t`, the modular deviation is at most `2^t`.  The two
    error sources (dropping the low `t` bits of `σ`, and the `mod (N≫t)` wrap being short of `N`) are
    each `< 2^t`. -/
theorem truncStep_dev (N t a σ : ℕ) (hN : 0 < N) (h2tN : 2 ^ t ≤ N)
    (ha : a < N / 2 ^ t) (hσ : σ < N) :
    modDev N (a * 2 ^ t + σ) (((a + σ / 2 ^ t) % (N / 2 ^ t)) * 2 ^ t) ≤ 2 ^ t := by
  have h2t : 0 < 2 ^ t := Nat.two_pow_pos t
  set M := N / 2 ^ t with hM
  set u := σ / 2 ^ t with hu
  have hσdm := Nat.div_add_mod σ (2 ^ t)   -- 2^t * u + σ % 2^t = σ
  have hNdm := Nat.div_add_mod N (2 ^ t)   -- 2^t * M + N % 2^t = N
  have hτ : σ % 2 ^ t < 2 ^ t := Nat.mod_lt _ h2t
  have hρ : N % 2 ^ t < 2 ^ t := Nat.mod_lt _ h2t
  have huM : u ≤ M := by
    rw [hu, hM]; exact Nat.div_le_div_right (by omega)
  rcases lt_or_ge (a + u) M with hq0 | hq1
  · -- no wrap: `(a+u) % M = a+u`, so the value is exactly `w·2^t + τ`, deviation `≤ τ < 2^t`.
    rw [Nat.mod_eq_of_lt hq0]
    have hval : a * 2 ^ t + σ = (a + u) * 2 ^ t + σ % 2 ^ t := by nlinarith [hσdm]
    rw [hval]
    exact le_of_lt (lt_of_le_of_lt
      (modDev_le_sub N ((a + u) * 2 ^ t + σ % 2 ^ t) ((a + u) * 2 ^ t) hN (by omega)) (by omega))
  · -- one wrap: `(a+u) % M = a+u-M`.  Value `= w·2^t + (N − ρ) + τ`; deviation `≤ max(τ, ρ) < 2^t`.
    have hwrap : (a + u) % M = a + u - M := by
      rw [Nat.mod_eq_sub_mod hq1, Nat.mod_eq_of_lt (by omega)]
    rw [hwrap]
    -- `a·2^t + σ = (a+u−M)·2^t + (N − ρ) + τ`, via `(a+u−M)·2^t = (a+u)·2^t − M·2^t`,
    -- `(a+u)·2^t = a·2^t + u·2^t`, `M·2^t = N − ρ`, `u·2^t + τ = σ`.
    have hwexp : (a + u - M) * 2 ^ t = (a + u) * 2 ^ t - M * 2 ^ t := Nat.sub_mul (a + u) M (2 ^ t)
    have e1 : (a + u) * 2 ^ t = a * 2 ^ t + u * 2 ^ t := Nat.add_mul a u (2 ^ t)
    have hσ' : u * 2 ^ t + σ % 2 ^ t = σ := by rw [Nat.mul_comm u (2 ^ t)]; exact hσdm
    have hMN : M * 2 ^ t = N - N % 2 ^ t := by
      have hd : 2 ^ t * M + N % 2 ^ t = N := hNdm
      rw [Nat.mul_comm M (2 ^ t)]; omega
    have hlemul : M * 2 ^ t ≤ (a + u) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hq1
    have hkey : a * 2 ^ t + σ = (a + u - M) * 2 ^ t + (N - N % 2 ^ t) + σ % 2 ^ t := by
      rw [hwexp, ← hMN, Nat.sub_add_cancel hlemul, e1, Nat.add_assoc, hσ']
    rw [hkey]
    -- deviation of `b + (N − ρ) + τ` from `b`, `b := (a+u−M)·2^t`.
    rcases Nat.lt_or_ge (σ % 2 ^ t) (N % 2 ^ t) with hlt | hge
    · -- `(N − ρ) + τ = N − (ρ − τ)`: a small backward step `≤ ρ`.
      have he : (a + u - M) * 2 ^ t + (N - N % 2 ^ t) + σ % 2 ^ t
          = (a + u - M) * 2 ^ t + (N - (N % 2 ^ t - σ % 2 ^ t)) := by omega
      rw [he]
      have := modDev_add_sub_le N ((a + u - M) * 2 ^ t) (N % 2 ^ t - σ % 2 ^ t) hN (by omega)
      omega
    · -- `(N − ρ) + τ = N + (τ − ρ)`: a full wrap plus a small forward step `≤ τ`.
      have he : (a + u - M) * 2 ^ t + (N - N % 2 ^ t) + σ % 2 ^ t
          = (a + u - M) * 2 ^ t + (σ % 2 ^ t - N % 2 ^ t) + N := by omega
      rw [he, modDev_add_period_left]
      have := modDev_le_sub N ((a + u - M) * 2 ^ t + (σ % 2 ^ t - N % 2 ^ t)) ((a + u - M) * 2 ^ t) hN (by omega)
      omega

/-! ## §3. The truncated-mod accumulator and its `A·2^t` deviation (eq:deviated-sum). -/

/-- Exact running sum reduced mod `N` (the ideal accumulator `S`). -/
def exactAccN (s : ℕ → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (exactAccN s N k + s k) % N

/-- The paper's loop4 accumulator `S̃`: accumulate the truncated addends `(sₖ mod N) ≫ t` modulo the
    truncated modulus `N ≫ t`. -/
def apprAccM (s : ℕ → ℕ) (t N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (apprAccM s t N k + (s k % N) / 2 ^ t) % (N / 2 ^ t)

/-- The truncated accumulator stays below the truncated modulus. -/
theorem apprAccM_lt (s : ℕ → ℕ) (t N : ℕ) (hM : 0 < N / 2 ^ t) :
    ∀ A, apprAccM s t N A < N / 2 ^ t
  | 0 => hM
  | _ + 1 => Nat.mod_lt _ hM

/-- Reducing an addend mod `N` inside `modDev` is free. -/
theorem modDev_add_mod (N x y Z : ℕ) : modDev N (x + y) Z = modDev N (x + y % N) Z := by
  rw [← modDev_mod_left N (x + y) Z, ← modDev_mod_left N (x + y % N) Z,
      Nat.add_mod x y, Nat.add_mod x (y % N), Nat.mod_mod]

/-- **★ TRUNCATED ACCUMULATION DEVIATION (eq:deviated-sum) ★.**  After `A` truncated-mod additions, the
    paper's accumulator `S̃ = apprAccM` (shifted back by `t`) deviates from the exact mod-`N` sum
    `S = exactAccN` by at most `A·2^t` in the modular-deviation metric — the paper's `Δ_N ≤ A·2^{-f}`
    (numerator form).  Proven by induction, reusing the per-step `truncStep_dev`, `modDev_triangle`,
    and translation-invariance `modDev_add_right`.  No conjecture. -/
theorem modDev_apprAccM (s : ℕ → ℕ) (N t : ℕ) (hN : 0 < N) (h2tN : 2 ^ t ≤ N) :
    ∀ A, modDev N (exactAccN s N A) (apprAccM s t N A * 2 ^ t) ≤ A * 2 ^ t
  | 0 => by simp [exactAccN, apprAccM, modDev_self N 0 hN]
  | A + 1 => by
      have ih := modDev_apprAccM s N t hN h2tN A
      have hM : 0 < N / 2 ^ t := Nat.div_pos h2tN (Nat.two_pow_pos t)
      have haM := apprAccM_lt s t N hM A
      have hσ : s A % N < N := Nat.mod_lt _ hN
      show modDev N ((exactAccN s N A + s A) % N)
          (((apprAccM s t N A + (s A % N) / 2 ^ t) % (N / 2 ^ t)) * 2 ^ t) ≤ (A + 1) * 2 ^ t
      rw [modDev_mod_left, modDev_add_mod]
      calc modDev N (exactAccN s N A + s A % N)
              (((apprAccM s t N A + (s A % N) / 2 ^ t) % (N / 2 ^ t)) * 2 ^ t)
          ≤ modDev N (exactAccN s N A + s A % N) (apprAccM s t N A * 2 ^ t + s A % N)
              + modDev N (apprAccM s t N A * 2 ^ t + s A % N)
                  (((apprAccM s t N A + (s A % N) / 2 ^ t) % (N / 2 ^ t)) * 2 ^ t) :=
            modDev_triangle N _ _ _ hN
        _ = modDev N (exactAccN s N A) (apprAccM s t N A * 2 ^ t)
              + modDev N (apprAccM s t N A * 2 ^ t + s A % N)
                  (((apprAccM s t N A + (s A % N) / 2 ^ t) % (N / 2 ^ t)) * 2 ^ t) := by
            rw [modDev_add_right N (exactAccN s N A) (apprAccM s t N A * 2 ^ t) (s A % N) hN]
        _ ≤ A * 2 ^ t + 2 ^ t := by
            gcongr
            exact truncStep_dev N t (apprAccM s t N A) (s A % N) hN h2tN haM hσ
        _ = (A + 1) * 2 ^ t := by ring

end FormalRV.CFS

#verify_clean FormalRV.CFS.modDev_mod_left
#verify_clean FormalRV.CFS.modDev_mod_right
#verify_clean FormalRV.CFS.modDev_add_period_left
#verify_clean FormalRV.CFS.modDev_add_sub_le
#verify_clean FormalRV.CFS.truncStep_dev
#verify_clean FormalRV.CFS.apprAccM_lt
#verify_clean FormalRV.CFS.modDev_add_mod
#verify_clean FormalRV.CFS.modDev_apprAccM
