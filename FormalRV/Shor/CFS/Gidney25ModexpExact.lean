/-
  FormalRV.Shor.CFS.Gidney25ModexpExact — a FIXED-EXPONENT, FULL-WIDTH, EXACT CRT reconstruction on
  the welded circuit, PLUS the paper's TRUNCATED-constant structural readout.

  ⚠ SCOPE (anti-overclaim): none of this is the paper's efficient modexp ORACLE.  In all theorems here
  `e` is a `Nat` PARAMETER baked into the step constants — there is NO superposed exponent register
  `|e⟩` (contrast main.tex:226, where multiplications are controlled by the qubits of `e`).  So these
  are per-fixed-`e` synthesized circuits, not a coherent Shor/Gidney oracle.

  Two levels are built here (see the §7 interface):
    * §5 `fixedExpFullWidthExact_correct` — with `Q = L = ∏P` (so `accBits ≳ len L`, NOT the paper's
      `f`-bit accumulator) and the EXACT constants `C_{j,k} = (crtBasisⱼ ≪ k) mod L`, the masked dot
      product `Ṽ = (∑ⱼ ∑ₖ r_{j,k} C_{j,k}) mod L` satisfies `Ṽ mod N = g^e mod N` by
      `residueFold_crt_correct`.  Conjecture-free; RESOURCE-inefficient.
    * §6 `truncConst`/`truncSteps`/`gidney25TruncModexp_readout` — the paper's TRUNCATED constants
      `C_{j,k} = ((((crtBasisⱼ·2^k) mod L) mod N) ≫ t) mod (N≫t)` (which can be `0`, handled by
      `maskedDotVal_filter_nonzero`); the welded gate at `accBits = f`, `Q = N≫t` reads out the paper's
      truncated `Ṽ` (STRUCTURAL).  BOTH deviation halves are now on the welded gate output
      (`Gidney25DeviationBridge`): truncation `Δ_N(exactAccN paperAddend, Ṽ≪t) ≤ A·2^t`
      (`gidney25TruncModexp_deviation`, conjecture-free) AND the exact-side mod-`L` wraparound, which
      `exactAccN_paperAddend_wrap` proves EQUALS `Δ_N(crtRawSum mod L, crtRawSum)` and
      `crtRawSum_wrap_le_modulus_dev` BOUNDS by `A·Δ_N(L)`.  Capstone
      `gidney25TruncModexp_gexpN_deviation_of_modulus_dev`: `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t`
      (faithful eq:deviated-sum-2, main.tex:376), `Δ_N(L)` EXPLICIT.  Assumption 1 only bounds `Δ_N(L)`
      (does NOT give `E = 0`), carried, never asserted.

  Reuses existing pieces (`gidney25ApproxModexp_readout`, `residueFold_crt_correct`, `crtBasis_delta`,
  `decodeReg_testBit`).  No bespoke infrastructure.
-/
import FormalRV.Shor.CFS.Gidney25Modexp
import FormalRV.Shor.CFS.ResidueCRT

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open scoped BigOperators

/-! ## §1. Generic reusable arithmetic. -/

/-- A left fold that reduces mod `L` at each step is congruent mod `L` to the plain sum of the
    per-step contributions. -/
theorem foldl_mod_modeq {α : Type*} (L : Nat) (g : α → Nat) :
    ∀ (l : List α) (a : Nat),
      l.foldl (fun acc x => (acc + g x) % L) a ≡ a + (l.map g).sum [MOD L] := by
  intro l
  induction l with
  | nil => intro a; exact Nat.ModEq.refl a
  | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      calc xs.foldl (fun acc x => (acc + g x) % L) ((a + g x) % L)
          ≡ (a + g x) % L + (xs.map g).sum [MOD L] := ih _
        _ ≡ a + g x + (xs.map g).sum [MOD L] :=
              Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        _ = a + (g x + (xs.map g).sum) := by ring

/-- Bit reconstruction: for `v < 2^n`, summing the set bits' weights recovers `v`. -/
theorem sum_range_testBit (v n : Nat) (hv : v < 2 ^ n) :
    ∑ k ∈ Finset.range n, (if v.testBit k then 2 ^ k else 0) = v := by
  induction n generalizing v with
  | zero => interval_cases v; rfl
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hlow : v % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
      have hsum_eq : ∑ k ∈ Finset.range m, (if v.testBit k then 2 ^ k else 0)
          = ∑ k ∈ Finset.range m, (if (v % 2 ^ m).testBit k then 2 ^ k else 0) :=
        Finset.sum_congr rfl (fun k hk => by
          rw [Nat.testBit_mod_two_pow]; simp [Finset.mem_range.mp hk])
      rw [hsum_eq, ih (v % 2 ^ m) hlow]
      have hvmod : v % 2 ^ (m + 1) = v := Nat.mod_eq_of_lt hv
      have hsplit : v % 2 ^ (m + 1) = v % 2 ^ m + 2 ^ m * (v / 2 ^ m % 2) := by
        rw [pow_succ, Nat.mod_mul]
      have hbit : v.testBit m = decide (v / 2 ^ m % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      have hr : v / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases hb : v.testBit m
      · rw [if_pos hb]
        rw [hb] at hbit
        have h1 : v / 2 ^ m % 2 = 1 := of_decide_eq_true hbit.symm
        rw [h1, Nat.mul_one] at hsplit; omega
      · rw [if_neg hb]
        have hbf : v.testBit m = false := by
          cases hM : v.testBit m
          · rfl
          · exact absurd hM hb
        rw [hbf] at hbit
        have h1 : ¬ (v / 2 ^ m % 2 = 1) := of_decide_eq_false hbit.symm
        have h0 : v / 2 ^ m % 2 = 0 := by omega
        rw [h0, Nat.mul_zero, Nat.add_zero] at hsplit; omega

/-- List-map-sum over a range equals the `Finset.range` sum. -/
theorem list_map_range_sum (n : Nat) (h : Nat → Nat) :
    (List.map h (List.range n)).sum = ∑ k ∈ Finset.range n, h k := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp

/-! ## §2. The exact CRT-basis step data. -/

/-- The CRT basis as a total `Nat → Nat` (0 outside `[0, numP)`), for indexing the flat step list. -/
noncomputable def crtBasisNat (P : Nat → Nat) (numP j : Nat) : Nat :=
  if h : j < numP then crtBasis (fun i : Fin numP => P i.val) ⟨j, h⟩ else 0

/-- The exact loop4 step list: one `(j, k, C_{j,k})` per residue bit, with the EXACT (untruncated)
    CRT contribution `C_{j,k} = (crtBasisⱼ · 2^k) mod L` — accumulated mod `L`, this reconstructs
    `∑ⱼ rⱼ·crtBasisⱼ mod L` (paper eq:comp_v, before the truncation optimization). -/
noncomputable def crtSteps (P : Nat → Nat) (numP bits : Nat) : List (Nat × Nat × Nat) :=
  (List.range numP).flatMap (fun j =>
    (List.range bits).map (fun k =>
      (j, k, (crtBasisNat P numP j * 2 ^ k) % (∏ i : Fin numP, P i.val))))

/-- The mapped contribution sum over `crtSteps` unfolds to the nested `Finset` double sum. -/
theorem crtSteps_map_sum (P : Nat → Nat) (numP bits : Nat) (φ : Nat × Nat × Nat → Nat) :
    ((crtSteps P numP bits).map φ).sum
      = ∑ j ∈ Finset.range numP, ∑ k ∈ Finset.range bits,
          φ (j, k, (crtBasisNat P numP j * 2 ^ k) % (∏ i : Fin numP, P i.val)) := by
  unfold crtSteps
  suffices h : ∀ n, (((List.range n).flatMap (fun j => (List.range bits).map (fun k =>
        (j, k, (crtBasisNat P numP j * 2 ^ k) % (∏ i : Fin numP, P i.val))))).map φ).sum
      = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range bits,
          φ (j, k, (crtBasisNat P numP j * 2 ^ k) % (∏ i : Fin numP, P i.val)) from h numP
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
          Finset.sum_range_succ]
      congr 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
      rw [list_map_range_sum bits (φ ∘ fun k =>
            (m, k, (crtBasisNat P numP m * 2 ^ k) % (∏ i : Fin numP, P i.val)))]
      simp only [Function.comp_apply]

/-! ## §3. The value identity: the accumulator reconstructs `∑ⱼ rⱼ·crtBasisⱼ (mod L)`. -/

/-- Per register, the windowed contributions reconstruct `crtBasisⱼ · rⱼ` (bit reconstruction). -/
theorem crtRegister_sum (P : Nat → Nat) (numP bits g N e m j : Nat)
    (hrlt : modexpProd g N m e % P j < 2 ^ bits) :
    ∑ k ∈ Finset.range bits,
        (if (modexpProd g N m e % P j).testBit k then crtBasisNat P numP j * 2 ^ k else 0)
      = crtBasisNat P numP j * (modexpProd g N m e % P j) := by
  have hdist : ∀ k, (if (modexpProd g N m e % P j).testBit k then crtBasisNat P numP j * 2 ^ k else 0)
      = crtBasisNat P numP j * (if (modexpProd g N m e % P j).testBit k then 2 ^ k else 0) := by
    intro k; by_cases hb : (modexpProd g N m e % P j).testBit k <;> simp [hb]
  rw [Finset.sum_congr rfl (fun k _ => hdist k), ← Finset.mul_sum,
      sum_range_testBit (modexpProd g N m e % P j) bits hrlt]

/-- **The masked dot product over `crtSteps` reconstructs the exact CRT sum, mod `L`.** -/
theorem maskedDotVal_crtSteps_mod (P : Nat → Nat) (numP bits g N e m : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits) :
    maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k)
        (∏ i : Fin numP, P i.val) 0 (crtSteps P numP bits) % (∏ i : Fin numP, P i.val)
      = (∑ j : Fin numP, (modexpProd g N m e % P j.val)
          * crtBasis (fun i : Fin numP => P i.val) j) % (∏ i : Fin numP, P i.val) := by
  set L := ∏ i : Fin numP, P i.val with hLdef
  -- fold-mod → nested Finset sum.
  have h1 : maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) L 0 (crtSteps P numP bits) % L
      = (∑ j ∈ Finset.range numP, ∑ k ∈ Finset.range bits,
          (if (modexpProd g N m e % P j).testBit k then
            (crtBasisNat P numP j * 2 ^ k) % L else 0)) % L := by
    have hmod := foldl_mod_modeq L
      (fun t => if (modexpProd g N m e % P t.1).testBit t.2.1 then t.2.2 else 0)
      (crtSteps P numP bits) 0
    unfold maskedDotVal
    simp only [Nat.zero_add] at hmod
    rw [hmod, crtSteps_map_sum]
  rw [h1]
  -- inside `% L`, drop the inner `% L` on each constant, then factor per register.
  have h2 : (∑ j ∈ Finset.range numP, ∑ k ∈ Finset.range bits,
          (if (modexpProd g N m e % P j).testBit k then (crtBasisNat P numP j * 2 ^ k) % L else 0)) % L
      = (∑ j ∈ Finset.range numP, crtBasisNat P numP j * (modexpProd g N m e % P j)) % L := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    refine congrArg (· % L) (Finset.sum_congr rfl (fun j hj => ?_))
    have hrlt : modexpProd g N m e % P j < 2 ^ bits :=
      lt_of_lt_of_le (Nat.mod_lt _ (by have := (hbits j (Finset.mem_range.mp hj)).1; omega))
        (by have := (hbits j (Finset.mem_range.mp hj)).2; omega)
    rw [Finset.sum_nat_mod, ← crtRegister_sum P numP bits g N e m j hrlt]
    conv_rhs => rw [Finset.sum_nat_mod]
    refine congrArg (· % L) (Finset.sum_congr rfl (fun k _ => ?_))
    by_cases hb : (modexpProd g N m e % P j).testBit k <;> simp [hb]
  rw [h2]
  -- range → Fin, and commute the product.
  rw [← Fin.sum_univ_eq_sum_range (fun j => crtBasisNat P numP j * (modexpProd g N m e % P j)) numP]
  refine congrArg (· % L) (Finset.sum_congr rfl (fun j _ => ?_))
  rw [crtBasisNat, dif_pos j.isLt, Nat.mul_comm]

/-- **★ EXACT MODEXP VALUE ★.**  The value loop4 accumulates over `crtSteps` — the paper's masked dot
    product with the exact (untruncated) CRT-basis constants, accumulated mod `L = ∏P` — reduced mod
    `N` equals `g^e mod N` EXACTLY.  No deviation bound, no Assumption 1: it reuses the verified CRT
    reconstruction `residue_modexp_via_crt_explicit`.  (This is the arithmetic loop4 computes; welding
    it to the concrete circuit via `gidney25ApproxModexp_readout` requires an accumulator wide enough
    for `L`, i.e. decoupling the loop4 accumulator width from the residue width — the paper's `f` vs
    `ℓ` — since the resource-efficient version instead truncates and carries the deviation bound.) -/
theorem maskedDotVal_crtSteps_correct (P : Nat → Nat) (numP bits g N e m : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hN : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val) :
    maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k)
        (∏ i : Fin numP, P i.val) 0 (crtSteps P numP bits) % N = g ^ e % N := by
  have hLpos : 0 < ∏ i : Fin numP, P i.val :=
    Finset.prod_pos (fun i _ => by have := (hbits i.val i.isLt).1; omega)
  have hlt := maskedDotVal_lt (fun j k => (modexpProd g N m e % P j).testBit k)
    (∏ i : Fin numP, P i.val) hLpos (crtSteps P numP bits) 0 hLpos
  have hmod := maskedDotVal_crtSteps_mod P numP bits g N e m hbits
  rw [Nat.mod_eq_of_lt hlt] at hmod
  rw [hmod]
  exact residue_modexp_via_crt_explicit g e N hN hm he (fun i : Fin numP => P i.val)
    (fun i => (hbits i.val i.isLt).1) hco hL

/-! ## §4. The exact CRT steps are a valid loop4 step list (nonzero constants). -/

/-- Every `crtSteps` entry is a valid loop4 step: register/bit indices in range and the constant in
    `(0, L)`.  Nonzero-ness reuses `crtBasis_delta` (`crtBasisⱼ ≢ 0 mod pⱼ`, so `L ∤ crtBasisⱼ`, so
    `L ∤ crtBasisⱼ·2^k` since `L` is odd) — no `c = 0` steps arise in the exact reconstruction. -/
theorem crtSteps_valid (P : Nat → Nat) (numP bits : Nat)
    (hp : ∀ j, j < numP → 1 < P j) (hodd : ∀ i : Fin numP, Odd (P i.val))
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val)) :
    ∀ t ∈ crtSteps P numP bits,
      t.1 < numP ∧ t.2.1 < bits ∧ 0 < t.2.2 ∧ t.2.2 < ∏ i : Fin numP, P i.val := by
  have hLpos : 0 < ∏ i : Fin numP, P i.val :=
    Finset.prod_pos (fun i _ => by have := hp i.val i.isLt; omega)
  have hLodd : Odd (∏ i : Fin numP, P i.val) :=
    Finset.prod_induction (fun i : Fin numP => P i.val) Odd
      (fun _ _ ha hb => Nat.odd_mul.mpr ⟨ha, hb⟩) odd_one (fun i _ => hodd i)
  intro t ht
  unfold crtSteps at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨j, hj_mem, ht2⟩ := ht
  rw [List.mem_map] at ht2
  obtain ⟨k, hk_mem, rfl⟩ := ht2
  rw [List.mem_range] at hj_mem hk_mem
  refine ⟨hj_mem, hk_mem, ?_, Nat.mod_lt _ hLpos⟩
  -- 0 < (crtBasisⱼ · 2^k) % L
  rw [crtBasisNat, dif_pos hj_mem]
  set cb := crtBasis (fun i : Fin numP => P i.val) ⟨j, hj_mem⟩ with hcb
  rcases Nat.eq_zero_or_pos ((cb * 2 ^ k) % (∏ i : Fin numP, P i.val)) with h0 | hpos
  · exfalso
    have hdvd : (∏ i : Fin numP, P i.val) ∣ cb * 2 ^ k := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime (∏ i : Fin numP, P i.val) (2 ^ k) :=
      (Nat.coprime_two_right.mpr hLodd).pow_right k
    have hLcb : (∏ i : Fin numP, P i.val) ∣ cb := hcop.dvd_of_dvd_mul_right hdvd
    have hpjL : P j ∣ ∏ i : Fin numP, P i.val := by
      have := Finset.dvd_prod_of_mem (fun i : Fin numP => P i.val) (Finset.mem_univ ⟨j, hj_mem⟩)
      simpa using this
    have hmod0 : cb % P j = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hpjL hLcb)
    have hdelta : cb % P j = 1 := by
      have h := crtBasis_delta (fun i : Fin numP => P i.val) (fun i => hp i.val i.isLt) hco
        ⟨j, hj_mem⟩ ⟨j, hj_mem⟩
      simpa using h
    omega
  · exact hpos

/-! ## §5. FIXED-EXPONENT FULL-WIDTH EXACT reconstruction on the welded circuit.

  ⚠ HONEST SCOPING (this is NOT the paper's efficient modexp oracle):
    * FIXED EXPONENT — `e` is a `Nat` PARAMETER baked into the step constants (`residueConst`,
      `crtBasis`); there is NO superposed exponent register `|e⟩`, so this is a per-fixed-`e`
      synthesized circuit, not a coherent Shor/Gidney oracle acting on `|e⟩` (contrast main.tex:226).
    * FULL WIDTH — the accumulator modulus is `Q = L = ∏P` with `N^m ≤ L`, forcing `accBits ≳ len L`
      (millions of bits for RSA-2048), NOT the paper's `f`-bit truncated accumulator (`f = 33`,
      main.tex:1166).
    * loop4 here is one clean controlled modular add PER RESIDUE BIT, NOT the paper's windowed
      lookup/subtract/add-back/phaseup loop4 (main.tex:1061).
  What IS proven: an exact CRT reconstruction of `g^e mod N` on a real welded `Gate`, conjecture-free.
  See the §7 interface for the three honestly-separated levels. -/

/-- **FIXED-EXPONENT, FULL-WIDTH, EXACT CRT reconstruction on the welded gate.**  For a FIXED `e`, the
    welded gate (residue fold ⋈ per-bit loop4) with `Q = L = ∏P` and the exact CRT constants decodes
    its output register mod `N` to `g^e mod N`, exactly (no Assumption 1, no deviation).  NOT the
    paper's efficient/coherent oracle — see the scoping note above. -/
theorem fixedExpFullWidthExact_correct (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hodd : ∀ i : Fin numP, Odd (P i.val))
    (hN : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hLfit : ∏ i : Fin numP, P i.val ≤ 2 ^ accBits) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat
          (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
            (∏ i : Fin numP, P i.val) (crtSteps P numP bits))
          (gidney25Input accBits w bits numWin 0)) % N
      = g ^ e % N := by
  have hLpos : 0 < ∏ i : Fin numP, P i.val :=
    Finset.prod_pos (fun i _ => by have := (hP i.val i.isLt).1; omega)
  rw [gidney25ApproxModexp_readout P ainvss numP w bits numWin g N e m accBits
        (∏ i : Fin numP, P i.val) 0 (crtSteps P numP bits) hw hbits haccBits hLpos hLfit hLpos hP
        (crtSteps_valid P numP bits (fun j hj => (hP j hj).1) hodd hco)]
  exact maskedDotVal_crtSteps_correct P numP bits g N e m
    (fun j hj => ⟨(hP j hj).1, (hP j hj).2.1⟩) hN hm he hco hL

/-! ## §6. The PAPER'S TRUNCATED constants (efficient-parameter direction, structural). -/

/-- The paper's TRUNCATED CRT constant (main.tex eq:approx-residue, line ~395):
    `C_{j,k} = ((((crtBasisⱼ · 2^k) mod L) mod N) ≫ t) mod (N ≫ t)`.  Unlike the exact constants these
    CAN be `0` (the `≫ t` discards low bits), which is why the truncated step list is FILTERED before
    being fed to the circuit (whose per-step precondition needs `0 < c`). -/
noncomputable def truncConst (P : Nat → Nat) (numP N t j k : Nat) : Nat :=
  ((crtBasisNat P numP j * 2 ^ k % (∏ i : Fin numP, P i.val) % N) / 2 ^ t) % (N / 2 ^ t)

/-- The paper's truncated loop4 step list: one `(j, k, C_{j,k})` per residue bit `(j < numP, k < bits)`. -/
noncomputable def truncSteps (P : Nat → Nat) (numP N bits t : Nat) : List (Nat × Nat × Nat) :=
  (List.range numP).flatMap (fun j =>
    (List.range bits).map (fun k => (j, k, truncConst P numP N t j k)))

/-- Every NONZERO truncated step (after filtering) is a valid loop4 step: indices in range and
    constant in `(0, N≫t)`. -/
theorem truncSteps_filter_valid (P : Nat → Nat) (numP N bits t : Nat) (hQpos : 0 < N / 2 ^ t) :
    ∀ s ∈ (truncSteps P numP N bits t).filter (fun s => s.2.2 != 0),
      s.1 < numP ∧ s.2.1 < bits ∧ 0 < s.2.2 ∧ s.2.2 < N / 2 ^ t := by
  intro s hs
  rw [List.mem_filter] at hs
  obtain ⟨hmem, hnz⟩ := hs
  unfold truncSteps at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨j, hj, hs2⟩ := hmem
  rw [List.mem_map] at hs2
  obtain ⟨k, hk, rfl⟩ := hs2
  rw [List.mem_range] at hj hk
  refine ⟨hj, hk, Nat.pos_of_ne_zero (fun h => ?_), Nat.mod_lt _ hQpos⟩
  rw [h] at hnz
  simp at hnz

/-- **★ TRUNCATED loop4 READ-OUT, SEEDED accumulator (structural, no deviation claim) ★.**  With the
    paper's `f`-bit accumulator (`accBits = f`, `N≫t ≤ 2^accBits`) and the paper's TRUNCATED constants
    (zero constants filtered out — `maskedDotVal_filter_nonzero` shows filtering is free), the welded
    gate started from ANY classical accumulator seed `acc0 < N≫t` reads out the truncated masked dot
    product `maskedDotVal … acc0 truncSteps = (acc0 + ∑ⱼ ∑ₖ r_{j,k}·C_{j,k}) mod (N≫t)` over ALL residue
    bits.  With `acc0 = 0` this is the paper's `Ṽ` (clean seed); the seed parameter is the classical
    (basis-state) hook a future linearity argument would use to sum over the paper's SUPERPOSED output
    mask `s ∈ [0,⌈SN⌉)` — this theorem does NOT itself model that superposition.

    STRUCTURAL only: the circuit computes this value.  It does NOT prove `Δ_N(g^e mod N − Ṽ≪t) ≤
    |P|·ℓ·2^{-f}` — that needs `TruncatedDeviation.modDev_apprAccM` (truncation part, proven) PLUS the
    mod-`L` wraparound under Assumption 1 (open), and it does NOT prove masked-QPE success. -/
theorem gidney25TruncModexp_readout_seeded (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t acc0 : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hacc0 : acc0 < N / 2 ^ t)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat
          (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
            (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
          (gidney25Input accBits w bits numWin acc0))
      = maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) (N / 2 ^ t) acc0
          (truncSteps P numP N bits t) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  rw [gidney25ApproxModexp_readout P ainvss numP w bits numWin g N e m accBits (N / 2 ^ t) acc0
        ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)) hw hbits haccBits hQpos hQfit hacc0
        hP (truncSteps_filter_valid P numP N bits t hQpos)]
  exact maskedDotVal_filter_nonzero (fun j k => (modexpProd g N m e % P j).testBit k) (N / 2 ^ t)
    hQpos (truncSteps P numP N bits t) acc0 hacc0

/-- **Clean-seed corollary of `gidney25TruncModexp_readout_seeded`** (`acc0 = 0`): the welded gate on
    the clean input reads out the paper's `Ṽ = (∑ⱼ ∑ₖ r_{j,k}·C_{j,k}) mod (N≫t)`.  STRUCTURAL only —
    no deviation bound, no superposition masking, no masked-QPE success (see the seeded theorem). -/
theorem gidney25TruncModexp_readout (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat
          (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
            (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
          (gidney25Input accBits w bits numWin 0))
      = maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) (N / 2 ^ t) 0
          (truncSteps P numP N bits t) :=
  gidney25TruncModexp_readout_seeded P ainvss numP w bits numWin g N e m accBits t 0
    hw hbits haccBits h2t hQfit (Nat.div_pos h2t (Nat.two_pow_pos t)) hP

/-! ## §7. HONEST INTERFACE — the three separated levels.

  To prevent overclaiming, the CFS/Gidney-2025 modexp work is stratified as:

  1. `FixedExponentFullWidthExact` — `fixedExpFullWidthExact_correct` (+ the unitary weld
     `fixedExpFullWidthExact_weld` in `Gidney25ModexpUnitary`).  VERIFIED, conjecture-free.  A fixed
     exponent `e`, a full `len L`-bit accumulator, exact CRT reconstruction of `g^e mod N` on one
     welded `Gate` with a counted `tcount`.  NOT resource-efficient, NOT an `|e⟩` oracle.

  2. `FixedExponentTruncatedApprox` — the SAME `accBits`-parametric gate at `accBits = f`,
     `Q = N≫t`, with the paper's `truncConst`/`truncSteps`.  `gidney25TruncModexp_readout` PROVES the
     circuit reads out the paper's truncated `Ṽ` (structural).  The full deviation bound
     `Δ_N(g^e mod N − Ṽ≪t)` is now BRIDGED ONTO THE WELDED GATE in BOTH halves (see
     `Gidney25DeviationBridge`): `gidney25TruncModexp_deviation` transports the truncation half
     (`TruncatedDeviation.modDev_apprAccM`, no conjecture) `≤ A·2^t`, and `exactAccN_paperAddend_wrap` +
     `crtRawSum_wrap_le_modulus_dev` give the exact-side mod-`L` wraparound `≤ A·Δ_N(L)`.  Capstone
     `gidney25TruncModexp_gexpN_deviation_of_modulus_dev`: `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t`
     (faithful eq:deviated-sum-2).  STILL OPEN: a SMALL `Δ_N(L)` — Assumption 1 (`Δ_N(∏P) < 2^{-f}`) —
     left EXPLICIT and carried (`..._of_dev_bound`), NOT asserted (Assumption 1 does not give `E = 0`).

  3. `PaperOptimizedGidney25` — NOT CONSTRUCTED.  Requires: a superposed exponent register `|e⟩` with
     controlled arithmetic; the dlog optimization (loop1 windowed dlog-additions, loop2 compression
     mod `p−1`, loop3 windowed exponentiation) as a CIRCUIT (only value-level in `DiscreteLogReduction`);
     the paper's windowed loop4 (lookup/subtract/add-back/phaseup) with its cost row (main.tex:1061);
     unloop3/unloop2 uncomputation; and the masked-QPE success (M3/M4).  None of these is welded yet. -/

end FormalRV.CFS

#verify_clean FormalRV.CFS.foldl_mod_modeq
#verify_clean FormalRV.CFS.sum_range_testBit
#verify_clean FormalRV.CFS.list_map_range_sum
#verify_clean FormalRV.CFS.crtSteps_map_sum
#verify_clean FormalRV.CFS.crtRegister_sum
#verify_clean FormalRV.CFS.maskedDotVal_crtSteps_mod
#verify_clean FormalRV.CFS.maskedDotVal_crtSteps_correct
#verify_clean FormalRV.CFS.crtSteps_valid
#verify_clean FormalRV.CFS.fixedExpFullWidthExact_correct
#verify_clean FormalRV.CFS.truncSteps_filter_valid
#verify_clean FormalRV.CFS.gidney25TruncModexp_readout_seeded
#verify_clean FormalRV.CFS.gidney25TruncModexp_readout
