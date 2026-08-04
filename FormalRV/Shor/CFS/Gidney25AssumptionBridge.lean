/-
  FormalRV.Shor.CFS.Gidney25AssumptionBridge — the NORMALIZED (paper `Δ_N`) welded-circuit deviation
  bound, and its threading through Gidney's Assumption 1 (`SmallPrimeRNSModulusExists`).

  Builds directly on the welded capstone `gidney25TruncModexp_gexpN_deviation_of_modulus_dev`
  (`Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t` on the actual `Gate.applyNat (gidney25ApproxModexp …)`
  output, `A = numP·bits`, `Δ_N(L) = modDev N L 0`).  It does NOT use the old
  `TruncatedAccumulation.modDev_truncAcc_normalized` proxy.

  Headline results (+ helper `two_mul_le_two_pow_of_lt`: register-fit `2·p ≤ 2^bits` from `p < 2^ℓ`,
  `ℓ+1 ≤ bits`):
    * `gidney25TruncModexp_normalized_bound` — CORE: from the carried modulus-deviation clause
      `modDev N L 0 · 2^f < N` (the cleared form of `Δ_N(L) < 2^{-f}`) and the truncation-compatibility
      `2^t · 2^f ≤ N`, the RATIONAL normalized deviation of the welded output is `≤ 2·A / 2^f` — the
      paper's `O(A·2^{-f})` (eq:deviated-sum-2, main.tex:378).
    * `gidney25TruncModexp_normalized_bound_of_witness` — takes a CONCRETE prime set `pset` with the
      Assumption-1 clauses and an inverse table `ainvss` whose contract holds ONLY FOR THAT `pset`
      (per-`pset`, satisfiable when the residues are invertible) — NON-VACUOUS.
    * `gidney25TruncModexp_normalized_bound_of_assumption` — THREADS Assumption 1: from a
      `SmallPrimeRNSModulusExists N m f ℓ` witness + `ℓ+1 ≤ bits`, the carried `htable` provides ONLY
      the INVERSE-TABLE existence (`∃ ainvss`, per prime set satisfying the witness clauses); the
      register-fit is DERIVED (`two_mul_le_two_pow_of_lt`), separating size from table existence.
    * `gidney25TruncModexp_normalized_pointwise_of_witness` — UNIFORM: one prime set fixed once, then
      `∀ e < 2^m` the fixed-`e` circuit's normalized deviation is `≤ 2·A/2^f`; inverse tables vary with
      `e` EXPLICITLY (`ainvssOf : e ↦ table`, `e`-independent sizes split into `hsize`).
    * `gidney25_approx_periodic_explicit_modulus_dev` — BOUNDED-DOMAIN APPROXIMATE PERIODICITY on the
      actual welded circuit: one prime set fixed once, `Δ_N(f̃(e+y·r), f̃(e)) ≤ 2·(A·Δ_N(L)+A·2^t)` for
      `e, e+y·r < 2^m` (`g^r ≡ 1`), via `ApproxPeriodFinding.approx_periodic_on_range`.  Keeps `Δ_N(L)`
      EXPLICIT and needs ONLY `h2t : 2^t ≤ N` (no Assumption-1 clause, no `f`).
    * `gidney25_approx_periodic_normalized_of_witness` — its normalized corollary under `Δ_N(L)·2^f < N`
      + `2^t·2^f ≤ N`: `Δ_N(f̃(e+y·r), f̃(e))/N ≤ 4·A/2^f` (the `4 = 2 endpoints × 2·A/2^f`).

  ANTI-VACUITY: the table contract is per-`pset` / per-`e` (never "one fixed `ainvss` for every prime
  set"), AND the register-fit is DERIVED from the `ℓ`-bit clause + `ℓ+1 ≤ bits` rather than demanded of
  arbitrary primes — that stronger `∀`-shape (as in the older `cfs_capstone_under_rns_modulus`) is
  likely unsatisfiable and is deliberately NOT copied forward.

  HONESTY: this is the APPROXIMATION-quality bound for the FIXED-`e` synthesized circuit family.  It is
  NOT a coherent `|e⟩` oracle, NOT a masked output-state preparation, and NOT a QPE-success theorem;
  Assumption 1 is CARRIED via the witness, never asserted.  The `pointwise` theorem uses only the
  coprime / product / DEVIATION clauses of the witness (not the `ℓ`-bit smallness, which keeps the RNS
  registers small elsewhere).
-/
import FormalRV.Shor.CFS.Gidney25DeviationBridge
import FormalRV.Shor.CFS.Assumptions
import FormalRV.Shor.CFS.ApproxPeriodFinding

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open scoped BigOperators

/-- **Register-fit from `ℓ`-bit smallness.**  An `ℓ`-bit prime `p < 2^ℓ` satisfies the residue-register
    sizing `2·p ≤ 2^bits` as soon as `ℓ + 1 ≤ bits`.  This SEPARATES the size obligation (a
    parameter-compatibility fact) from the inverse-table existence (the genuine carried contract). -/
theorem two_mul_le_two_pow_of_lt (p ℓ bits : ℕ) (hp : p < 2 ^ ℓ) (hℓ : ℓ + 1 ≤ bits) :
    2 * p ≤ 2 ^ bits := by
  have h1 : (2 : ℕ) ^ (ℓ + 1) ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) hℓ
  have h2 : 2 * p < 2 ^ (ℓ + 1) := by rw [pow_succ]; omega
  omega

/-- **★ NORMALIZED welded-circuit deviation bound (paper `Δ_N` form, eq:deviated-sum-2) ★.**  Given the
    modulus-deviation clause `Δ_N(L)·2^f < N` (cleared `Δ_N(L) < 2^{-f}`) and `2^t·2^f ≤ N`, the
    rational normalized deviation of the ACTUAL welded read-out from `g^e mod N` is `≤ 2·A / 2^f`
    (`A = numP·bits`).  Numerator route: the capstone gives
    `M ≤ A·Δ_N(L) + A·2^t`; then `M·2^f ≤ A·(Δ_N(L)·2^f) + A·(2^t·2^f) ≤ A·N + A·N = 2·A·N`, and
    `M/N ≤ 2·A/2^f ⟺ M·2^f ≤ 2·A·N`. -/
theorem gidney25TruncModexp_normalized_bound (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t f : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hDev : modDev N (∏ i : Fin numP, P i.val) 0 * 2 ^ f < N)
    (htf : 2 ^ t * 2 ^ f ≤ N) :
    ((modDev N (g ^ e % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t) : ℚ)) / N
      ≤ 2 * (numP * bits : ℚ) / 2 ^ f := by
  have h2t : 2 ^ t ≤ N := by
    have h1 : 2 ^ t ≤ 2 ^ t * 2 ^ f := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos f)
    omega
  set M := modDev N (g ^ e % N)
      (gidney_target_val (accBits + 1)
          (Gate.applyNat
            (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
              (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
            (gidney25Input accBits w bits numWin 0)) * 2 ^ t) with hMdef
  have hcap : M ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t :=
    gidney25TruncModexp_gexpN_deviation_of_modulus_dev P ainvss numP w bits numWin g N e m accBits t
      hw hbits haccBits h2t hQfit hNge hm he hco hL hP
  have hNat : M * 2 ^ f ≤ 2 * (numP * bits) * N := by
    calc M * 2 ^ f
        ≤ ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t) * 2 ^ f := by
          gcongr
      _ = (numP * bits) * (modDev N (∏ i : Fin numP, P i.val) 0 * 2 ^ f)
            + (numP * bits) * (2 ^ t * 2 ^ f) := by ring
      _ ≤ (numP * bits) * N + (numP * bits) * N :=
          Nat.add_le_add (Nat.mul_le_mul (le_refl _) (le_of_lt hDev))
            (Nat.mul_le_mul (le_refl _) htf)
      _ = 2 * (numP * bits) * N := by ring
  have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2fpos : (0 : ℚ) < 2 ^ f := by positivity
  rw [div_le_div_iff₀ hNpos h2fpos]
  exact_mod_cast hNat

/-- **★ WITNESS-SHAPED normalized bound (NON-VACUOUS) ★.**  Takes a CONCRETE prime set `pset :
    Fin numP → ℕ` with the `SmallPrimeRNSModulusExists` clauses (coprime / prime / `N^m ≤ ∏` /
    deviation) and a multiplier-inverse table `ainvss` whose contract holds ONLY FOR THIS `pset`
    (`hfit`).  Produces the residue prime set `P : Nat → ℕ` (agreeing with `pset` on `Fin numP`) and the
    welded normalized bound `Δ_N(g^e mod N, Ṽ≪t)/N ≤ 2·A/2^f`.  Unlike a `∀ prime set` table contract
    (which one fixed `ainvss` could not satisfy), `hfit` is per-`pset`, so it is satisfiable whenever the
    residues are invertible mod each `pset j` — genuinely NON-vacuous. -/
theorem gidney25TruncModexp_normalized_bound_of_witness
    (ainvss : Nat → Nat → Nat) (numP w bits numWin g N e m accBits t f : Nat) (pset : Fin numP → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (htf : 2 ^ t * 2 ^ f ≤ N)
    (hcop : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pset i) (pset j))
    (hprime : ∀ i, (pset i).Prime)
    (hprod : N ^ m ≤ ∏ i, pset i)
    (hdev : modDev N (∏ i, pset i) 0 * 2 ^ f < N)
    (hfit : ∀ j : Fin numP, 2 * pset j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j.val k < pset j ∧
        residueConst g N (pset j) e k * ainvss j.val k % (pset j) = 1) :
    ∃ (P : Nat → Nat), (∀ i : Fin numP, P i.val = pset i) ∧
      ((modDev N (g ^ e % N)
          (gidney_target_val (accBits + 1)
              (Gate.applyNat
                (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                  (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                (gidney25Input accBits w bits numWin 0)) * 2 ^ t) : ℚ)) / N
        ≤ 2 * (numP * bits : ℚ) / 2 ^ f := by
  set P : Nat → Nat := fun n => if h : n < numP then pset ⟨n, h⟩ else 1 with hPdef
  have hPval : ∀ i : Fin numP, P i.val = pset i := by
    intro i; simp only [hPdef, i.isLt, dif_pos]
  refine ⟨P, hPval, ?_⟩
  have hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1 := by
    intro j hj
    have hjval : P j = pset ⟨j, hj⟩ := by simp only [hPdef, hj, dif_pos]
    have hf := hfit ⟨j, hj⟩
    rw [hjval]
    exact ⟨(hprime ⟨j, hj⟩).one_lt, hf.1, fun k hk => hf.2 k hk⟩
  have hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val) := by
    intro i j hij; rw [hPval i, hPval j]; exact hcop i j (fun h => hij (Fin.ext (by rw [h])))
  have hL : N ^ m ≤ ∏ i : Fin numP, P i.val := by
    rw [Finset.prod_congr rfl (fun i _ => hPval i)]; exact hprod
  have hDev : modDev N (∏ i : Fin numP, P i.val) 0 * 2 ^ f < N := by
    rw [Finset.prod_congr rfl (fun i _ => hPval i)]; exact hdev
  exact gidney25TruncModexp_normalized_bound P ainvss numP w bits numWin g N e m accBits t f
    hw hbits haccBits hQfit hNge hm he hco hL hP hDev htf

/-- **★ ASSUMPTION-1-THREADED normalized bound (NON-VACUOUS, MODULAR) ★.**  From a
    `SmallPrimeRNSModulusExists N m f ℓ` witness (Gidney 2025 Assumption 1), the residue prime set IS
    the conjecture's prime set.  MODULARITY: the register-fit `2·pₛ ≤ 2^bits` is DERIVED from the
    witness's `ℓ`-bit clause + the parameter compatibility `hℓbits : ℓ+1 ≤ bits` (via
    `two_mul_le_two_pow_of_lt`); so the carried `htable` provides ONLY the inverse-table existence (per
    prime set satisfying the witness clauses, `ainvss` under the `∃` — not one fixed table for all).
    Applying the witness bound yields, on the ACTUAL WELDED GATE, `Δ_N(g^e mod N, Ṽ≪t)/N ≤ 2·A/2^f`.
    Assumption 1 and the inverse-table contract are carried, never asserted.  Still NOT a coherent
    `|e⟩` oracle / masked state / QPE-success theorem. -/
theorem gidney25TruncModexp_normalized_bound_of_assumption
    (w bits numWin g N e m accBits t f ℓ : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (htf : 2 ^ t * 2 ^ f ≤ N) (hℓbits : ℓ + 1 ≤ bits)
    (hassume : SmallPrimeRNSModulusExists N m f ℓ)
    (htable : ∀ (numP : ℕ) (pset : Fin numP → ℕ),
      (∀ i j, i ≠ j → Nat.Coprime (pset i) (pset j)) → (∀ i, (pset i).Prime) →
      (∀ i, pset i < 2 ^ ℓ) → N ^ m ≤ ∏ i, pset i → modDev N (∏ i, pset i) 0 * 2 ^ f < N →
      ∃ ainvss : Nat → Nat → Nat, ∀ j : Fin numP, ∀ k, k < m → ainvss j.val k < pset j ∧
          residueConst g N (pset j) e k * ainvss j.val k % (pset j) = 1) :
    ∃ (numP : Nat) (P : Nat → Nat) (ainvss : Nat → Nat → Nat),
      ((modDev N (g ^ e % N)
          (gidney_target_val (accBits + 1)
              (Gate.applyNat
                (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                  (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                (gidney25Input accBits w bits numWin 0)) * 2 ^ t) : ℚ)) / N
        ≤ 2 * (numP * bits : ℚ) / 2 ^ f := by
  obtain ⟨numP, pset, hcop, hprime, hbit, hprod, hdev⟩ := hassume
  obtain ⟨ainvss, hinv⟩ := htable numP pset hcop hprime hbit hprod hdev
  have hfit : ∀ j : Fin numP, 2 * pset j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j.val k < pset j ∧
        residueConst g N (pset j) e k * ainvss j.val k % (pset j) = 1 :=
    fun j => ⟨two_mul_le_two_pow_of_lt (pset j) ℓ bits (hbit j) hℓbits, hinv j⟩
  obtain ⟨P, _hPval, hbound⟩ := gidney25TruncModexp_normalized_bound_of_witness ainvss numP w bits
    numWin g N e m accBits t f pset hw hbits haccBits hQfit hNge hm he htf hcop hprime hprod hdev hfit
  exact ⟨numP, P, ainvss, hbound⟩

/-- **★ UNIFORM FIXED-PRIME-SET POINTWISE bound over the exponent range ★.**  ONE prime set `pset` is
    fixed ONCE (its witness clauses are `e`-independent); then FOR EVERY `e < 2^m` the synthesized
    fixed-`e` welded circuit's read-out has normalized deviation `≤ 2·A/2^f`.  The inverse tables are
    allowed to vary with `e` — the dependency is EXPLICIT via `ainvssOf : e ↦ table` and its per-`e`
    contract `hinvOf`, kept SEPARATE from the `e`-independent register-size clause `hsize` (so the
    signature says precisely what varies with `e`: only the inverse table, not the sizes).  This is the
    shape approximate-periodicity/QPE needs (the prime set is NOT re-chosen per exponent).  Still
    fixed-`e` synthesized family, NOT a coherent `|e⟩` oracle. -/
theorem gidney25TruncModexp_normalized_pointwise_of_witness
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t f : Nat)
    (pset : Fin numP → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m)
    (htf : 2 ^ t * 2 ^ f ≤ N)
    (hcop : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pset i) (pset j))
    (hprime : ∀ i, (pset i).Prime)
    (hprod : N ^ m ≤ ∏ i, pset i)
    (hdev : modDev N (∏ i, pset i) 0 * 2 ^ f < N)
    (hsize : ∀ j : Fin numP, 2 * pset j ≤ 2 ^ bits)
    (hinvOf : ∀ e, e < 2 ^ m → ∀ j : Fin numP, ∀ k, k < m →
      ainvssOf e j.val k < pset j ∧
        residueConst g N (pset j) e k * ainvssOf e j.val k % (pset j) = 1) :
    ∃ (P : Nat → Nat), (∀ i : Fin numP, P i.val = pset i) ∧
      ∀ e, e < 2 ^ m →
        ((modDev N (g ^ e % N)
            (gidney_target_val (accBits + 1)
                (Gate.applyNat
                  (gidney25ApproxModexp P (ainvssOf e) numP w bits numWin g N e m accBits
                    (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                  (gidney25Input accBits w bits numWin 0)) * 2 ^ t) : ℚ)) / N
          ≤ 2 * (numP * bits : ℚ) / 2 ^ f := by
  set P : Nat → Nat := fun n => if h : n < numP then pset ⟨n, h⟩ else 1 with hPdef
  have hPval : ∀ i : Fin numP, P i.val = pset i := by
    intro i; simp only [hPdef, i.isLt, dif_pos]
  have hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val) := by
    intro i j hij; rw [hPval i, hPval j]; exact hcop i j (fun h => hij (Fin.ext (by rw [h])))
  have hL : N ^ m ≤ ∏ i : Fin numP, P i.val := by
    rw [Finset.prod_congr rfl (fun i _ => hPval i)]; exact hprod
  have hDev : modDev N (∏ i : Fin numP, P i.val) 0 * 2 ^ f < N := by
    rw [Finset.prod_congr rfl (fun i _ => hPval i)]; exact hdev
  refine ⟨P, hPval, fun e he => ?_⟩
  have hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvssOf e j k < P j ∧
        residueConst g N (P j) e k * ainvssOf e j k % (P j) = 1 := by
    intro j hj
    have hjval : P j = pset ⟨j, hj⟩ := by simp only [hPdef, hj, dif_pos]
    rw [hjval]
    exact ⟨(hprime ⟨j, hj⟩).one_lt, hsize ⟨j, hj⟩, fun k hk => hinvOf e he ⟨j, hj⟩ k hk⟩
  exact gidney25TruncModexp_normalized_bound P (ainvssOf e) numP w bits numWin g N e m accBits t f
    hw hbits haccBits hQfit hNge hm he hco hL hP hDev htf

/-- **★ WELDED-CIRCUIT BOUNDED-DOMAIN APPROXIMATE PERIODICITY (explicit `Δ_N(L)`) ★.**  Fix ONE prime
    set `pset`; then for every `e, y` with both `e` and `e + y·r` in `[0, 2^m)` (`r` a period of
    `g^· mod N`, `g^r ≡ 1`), the ACTUAL welded read-outs at exponents `e + y·r` and `e` deviate by at
    most `2·(A·Δ_N(L) + A·2^t)` (`A = numP·bits`) — the paper's approximate periodicity
    `Δ_N(f̃(e+y·r), f̃(e)) ≤ 2·endpointErr` (eq:438) for the fixed-`e` SYNTHESISED family, obtained by
    feeding the per-`e` welded deviation (`gidney25TruncModexp_gexpN_deviation_of_modulus_dev`) into
    `ApproxPeriodFinding.approx_periodic_on_range` (the BOUNDED variant).  This version keeps `Δ_N(L)`
    EXPLICIT and requires ONLY `h2t : 2^t ≤ N` — NO Assumption-1 deviation clause (`Δ_N(L)·2^f < N`) and
    no `f`.  Inverse tables vary with the exponent explicitly (`ainvssOf`).  A `Δ_N` bound between two
    classical circuit read-outs — NOT a coherent `|e⟩` oracle, NOT a masked/QPE state, NOT a success
    probability. -/
theorem gidney25_approx_periodic_explicit_modulus_dev
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t r : Nat)
    (pset : Fin numP → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (h2t : 2 ^ t ≤ N)
    (hcop : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pset i) (pset j))
    (hprime : ∀ i, (pset i).Prime)
    (hprod : N ^ m ≤ ∏ i, pset i)
    (hsize : ∀ j : Fin numP, 2 * pset j ≤ 2 ^ bits)
    (hinvOf : ∀ e, e < 2 ^ m → ∀ j : Fin numP, ∀ k, k < m →
      ainvssOf e j.val k < pset j ∧
        residueConst g N (pset j) e k * ainvssOf e j.val k % (pset j) = 1)
    (hr : g ^ r ≡ 1 [MOD N]) :
    ∃ (P : Nat → Nat), (∀ i : Fin numP, P i.val = pset i) ∧
      ∀ e y, e < 2 ^ m → e + y * r < 2 ^ m →
        modDev N
          (gidney_target_val (accBits + 1)
              (Gate.applyNat
                (gidney25ApproxModexp P (ainvssOf (e + y * r)) numP w bits numWin g N (e + y * r) m
                  accBits (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
          (gidney_target_val (accBits + 1)
              (Gate.applyNat
                (gidney25ApproxModexp P (ainvssOf e) numP w bits numWin g N e m accBits
                  (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
          ≤ 2 * ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t) := by
  set P : Nat → Nat := fun n => if h : n < numP then pset ⟨n, h⟩ else 1 with hPdef
  have hPval : ∀ i : Fin numP, P i.val = pset i := by
    intro i; simp only [hPdef, i.isLt, dif_pos]
  have hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val) := by
    intro i j hij; rw [hPval i, hPval j]; exact hcop i j (fun h => hij (Fin.ext (by rw [h])))
  have hL : N ^ m ≤ ∏ i : Fin numP, P i.val := by
    rw [Finset.prod_congr rfl (fun i _ => hPval i)]; exact hprod
  refine ⟨P, hPval, fun e y he hey => ?_⟩
  have hdev_e : ∀ x, x < 2 ^ m →
      modDev N (g ^ x % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P (ainvssOf x) numP w bits numWin g N x m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
        ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
    intro x hx
    have hP_x : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
        ∀ k, k < m → ainvssOf x j k < P j ∧ residueConst g N (P j) x k * ainvssOf x j k % (P j) = 1 := by
      intro j hj
      have hjval : P j = pset ⟨j, hj⟩ := by simp only [hPdef, hj, dif_pos]
      rw [hjval]
      exact ⟨(hprime ⟨j, hj⟩).one_lt, hsize ⟨j, hj⟩, fun k hk => hinvOf x hx ⟨j, hj⟩ k hk⟩
    exact gidney25TruncModexp_gexpN_deviation_of_modulus_dev P (ainvssOf x) numP w bits numWin g N x m
      accBits t hw hbits haccBits h2t hQfit hNge hm hx hco hL hP_x
  exact approx_periodic_on_range N r (2 ^ m) (by omega) (fun x => g ^ x % N)
    (fun x => gidney_target_val (accBits + 1)
        (Gate.applyNat
          (gidney25ApproxModexp P (ainvssOf x) numP w bits numWin g N x m accBits
            (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
          (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
    ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t)
    (modexp_periodic N g r hr) hdev_e e y he hey

/-- **★ NORMALIZED welded-circuit approximate periodicity ★.**  The `Δ_N`-normalized corollary of
    `gidney25_approx_periodic_explicit_modulus_dev` under the Assumption-1 deviation clause
    `Δ_N(L)·2^f < N` and `2^t·2^f ≤ N`: the two actual welded read-outs over `e, e+y·r < 2^m` satisfy
    `Δ_N(f̃(e+y·r), f̃(e))/N ≤ 4·A/2^f`.  The factor 4 is `2` (the two periodicity ENDPOINTS) × `2·A/2^f`
    (each endpoint's normalized error, cf. `gidney25TruncModexp_normalized_bound`) — NOT a factor
    mismatch with the paper.  Assumption 1 (the `Δ_N(L)` bound) is carried, never asserted. -/
theorem gidney25_approx_periodic_normalized_of_witness
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N m accBits t f r : Nat)
    (pset : Fin numP → Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m)
    (htf : 2 ^ t * 2 ^ f ≤ N)
    (hcop : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pset i) (pset j))
    (hprime : ∀ i, (pset i).Prime)
    (hprod : N ^ m ≤ ∏ i, pset i)
    (hdev : modDev N (∏ i, pset i) 0 * 2 ^ f < N)
    (hsize : ∀ j : Fin numP, 2 * pset j ≤ 2 ^ bits)
    (hinvOf : ∀ e, e < 2 ^ m → ∀ j : Fin numP, ∀ k, k < m →
      ainvssOf e j.val k < pset j ∧
        residueConst g N (pset j) e k * ainvssOf e j.val k % (pset j) = 1)
    (hr : g ^ r ≡ 1 [MOD N]) :
    ∃ (P : Nat → Nat), (∀ i : Fin numP, P i.val = pset i) ∧
      ∀ e y, e < 2 ^ m → e + y * r < 2 ^ m →
        ((modDev N
            (gidney_target_val (accBits + 1)
                (Gate.applyNat
                  (gidney25ApproxModexp P (ainvssOf (e + y * r)) numP w bits numWin g N (e + y * r) m
                    accBits (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                  (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
            (gidney_target_val (accBits + 1)
                (Gate.applyNat
                  (gidney25ApproxModexp P (ainvssOf e) numP w bits numWin g N e m accBits
                    (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                  (gidney25Input accBits w bits numWin 0)) * 2 ^ t) : ℚ)) / N
          ≤ 4 * (numP * bits : ℚ) / 2 ^ f := by
  have h2t : 2 ^ t ≤ N := by
    have h1 : 2 ^ t ≤ 2 ^ t * 2 ^ f := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos f)
    omega
  obtain ⟨P, hPval, hper⟩ := gidney25_approx_periodic_explicit_modulus_dev ainvssOf numP w bits numWin
    g N m accBits t r pset hw hbits haccBits hQfit hNge hm h2t hcop hprime hprod hsize hinvOf hr
  refine ⟨P, hPval, fun e y he hey => ?_⟩
  have hDev : modDev N (∏ i : Fin numP, P i.val) 0 * 2 ^ f < N := by
    rw [Finset.prod_congr rfl (fun i _ => hPval i)]; exact hdev
  have hstep := hper e y he hey
  set M := modDev N
      (gidney_target_val (accBits + 1)
          (Gate.applyNat
            (gidney25ApproxModexp P (ainvssOf (e + y * r)) numP w bits numWin g N (e + y * r) m
              accBits (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
            (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
      (gidney_target_val (accBits + 1)
          (Gate.applyNat
            (gidney25ApproxModexp P (ainvssOf e) numP w bits numWin g N e m accBits
              (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
            (gidney25Input accBits w bits numWin 0)) * 2 ^ t) with hMdef
  have hNat : M * 2 ^ f ≤ 4 * (numP * bits) * N := by
    calc M * 2 ^ f
        ≤ (2 * ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t)) * 2 ^ f :=
          Nat.mul_le_mul hstep (le_refl _)
      _ = 2 * ((numP * bits) * (modDev N (∏ i : Fin numP, P i.val) 0 * 2 ^ f)
            + (numP * bits) * (2 ^ t * 2 ^ f)) := by ring
      _ ≤ 2 * ((numP * bits) * N + (numP * bits) * N) :=
          Nat.mul_le_mul (le_refl 2) (Nat.add_le_add (Nat.mul_le_mul (le_refl _) (le_of_lt hDev))
            (Nat.mul_le_mul (le_refl _) htf))
      _ = 4 * (numP * bits) * N := by ring
  have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2fpos : (0 : ℚ) < 2 ^ f := by positivity
  rw [div_le_div_iff₀ hNpos h2fpos]
  exact_mod_cast hNat

/-! ## The normalized / Assumption-1 / periodicity theorems pass the VERIFIER gate (axiom-clean). -/

#verify_clean gidney25TruncModexp_normalized_bound
#verify_clean gidney25TruncModexp_normalized_bound_of_witness
#verify_clean gidney25TruncModexp_normalized_bound_of_assumption
#verify_clean gidney25TruncModexp_normalized_pointwise_of_witness
#verify_clean gidney25_approx_periodic_explicit_modulus_dev
#verify_clean gidney25_approx_periodic_normalized_of_witness

end FormalRV.CFS

#verify_clean FormalRV.CFS.two_mul_le_two_pow_of_lt
