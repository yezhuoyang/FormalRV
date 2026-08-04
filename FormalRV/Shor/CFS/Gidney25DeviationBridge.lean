/-
  FormalRV.Shor.CFS.Gidney25DeviationBridge — connect the PAPER-FAITHFUL truncated accumulator
  `TruncatedDeviation.apprAccM` to the WELDED-CIRCUIT truncated read-out
  (`gidney25TruncModexp_readout`), so the proven truncation deviation `modDev_apprAccM` transfers onto
  the actual gate output.

  Chain:
    * `truncSteps_eq_range_map` — the `truncSteps` flatMap is the `range (numP·bits)` map with the
      flattened index `i ↦ (i/bits, i%bits)` (generic `flatMap_range_map_reindex`).
    * `apprAccM_eq_foldl_range` — the paper accumulator is a `foldl` over `range A`.
    * `truncReadout_eq_apprAccM` — the circuit's clean-seed read-out `maskedDotVal … truncSteps` equals
      `apprAccM paperAddend t N (numP·bits)` (the `%(N≫t)` baked into `truncConst` is absorbed into the
      accumulation's mod).
    * `gidney25TruncModexp_deviation` — CONJECTURE-FREE: `modDev N (exactAccN paperAddend N A)
      (readout ≪ t) ≤ A·2^t` on the actual welded circuit output (via `modDev_apprAccM`).
    * `gidney25TruncModexp_value_deviation` — carries an EXPLICIT `exactAccN ↔ g^e mod N` deviation
      hypothesis (the mod-`L` wraparound / Assumption-1 part) and adds the two by the triangle
      inequality.  Assumption 1 is NEVER asserted.

  §4 (exact-side bridge) ISOLATES that carried hypothesis into the paper-shaped mod-`L` wraparound:
    * `exactAccN_paperAddend_eq` — `exactAccN paperAddend N A = maskedDotVal … N 0 crtSteps` (same
      reindex, EXACT constants, mod `N` instead of mod `L`; no truncation).
    * `exactAccN_paperAddend_wrap` — `Δ_N(g^e mod N, exactAccN paperAddend) = Δ_N(crtRawSum mod L,
      crtRawSum)`: the exact-side gap IS exactly the deviation from reducing the raw CRT sum mod `L`
      (reusing `maskedDotVal_crtSteps_correct`).
    * `list_sum_mod_wrap_le_modulus_dev` / `crtRawSum_wrap_le_modulus_dev` — that wrap is BOUNDED, NOT
      zero: `Δ_N(crtRawSum mod L, crtRawSum) ≤ A · Δ_N(L)` (`A = numP·bits`, `Δ_N(L) = modDev N L 0`),
      matching the paper's `A·Δ_N(L)` term in eq:deviated-sum-2 (main.tex:376).  Assumption 1 only
      bounds `Δ_N(L) < 2^{-f}` — it does NOT make the wrap `0`; `E = 0` would be a strictly stronger
      no-wrap condition than the paper assumes.
    * `gidney25TruncModexp_gexpN_deviation` / `..._of_modulus_dev` — the value bound: carrying
      `hWrap ≤ E` in general, or (via the wrap bound) `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t` — the
      faithful eq:deviated-sum-2 numerator, with `Δ_N(L)` explicit (Assumption 1 bounds it, never asserted).

  Reuses `truncConst`/`truncSteps`/`crtSteps`/`maskedDotVal`/`gidney25TruncModexp_readout`/
  `maskedDotVal_crtSteps_correct`/`foldl_mod_modeq`/`maskedDotVal_lt` and
  `TruncatedDeviation.{apprAccM, exactAccN, modDev_apprAccM, modDev_triangle, modDev_mod_left/right}`.
  No parallel model.
-/
import FormalRV.Shor.CFS.Gidney25ModexpExact
import FormalRV.Shor.CFS.TruncatedDeviation

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open scoped BigOperators

/-- `(acc + Y % M) % M = (acc + Y) % M`: an already-reduced summand may be reduced again for free. -/
theorem add_mod_absorb (acc Y M : Nat) : (acc + Y % M) % M = (acc + Y) % M := by
  rw [Nat.add_mod acc (Y % M) M, Nat.mod_mod, ← Nat.add_mod]

/-! ## §1. The flattened index reindex and `apprAccM` as a `foldl`. -/

/-- A `flatMap` of `range`s is the `range` of the product, reindexed by `i ↦ (i/m, i%m)`. -/
theorem flatMap_range_map_reindex {α : Type*} (m : Nat) (f : Nat → Nat → α) :
    ∀ n, (List.range n).flatMap (fun j => (List.range m).map (fun k => f j k))
      = (List.range (n * m)).map (fun i => f (i / m) (i % m)) := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      have hlast : [p].flatMap (fun j => (List.range m).map (fun k => f j k))
          = (List.range m).map (fun k => f p k) := by simp
      rw [hlast, show (p + 1) * m = p * m + m from by ring, List.range_add, List.map_append,
          List.map_map]
      congr 1
      refine List.map_congr_left (fun k hk => ?_)
      rw [List.mem_range] at hk
      have hd : (p * m + k) / m = p := by
        rw [Nat.mul_comm p m, Nat.mul_add_div (by omega) p k, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : (p * m + k) % m = k := by
        rw [Nat.mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp only [Function.comp_apply, hd, hmod]

/-- `apprAccM` (the paper accumulator, `TruncatedDeviation`) written as a left fold over `range A`. -/
theorem apprAccM_eq_foldl_range (s : Nat → Nat) (t N : Nat) :
    ∀ A, apprAccM s t N A
      = (List.range A).foldl (fun acc i => (acc + (s i % N) / 2 ^ t) % (N / 2 ^ t)) 0 := by
  intro A
  induction A with
  | zero => rfl
  | succ p ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl

/-! ## §2. The paper addend sequence and the read-out ↔ `apprAccM` bridge. -/

/-- The paper's EXACT (pre-truncation) loop4 addend at the flattened index `i ↦ (i/bits, i%bits)`:
    the residue bit `r_{j,k}` gates the CRT contribution `crtBasisⱼ · 2^k mod L`.  `apprAccM` then
    performs the `≫t` truncation and `mod (N≫t)` that `truncConst` bakes into its constant, so this
    sequence reproduces the circuit's truncated read-out (`truncReadout_eq_apprAccM`). -/
noncomputable def paperAddend (P : Nat → Nat) (numP g N m e bits : Nat) (i : Nat) : Nat :=
  if (modexpProd g N m e % P (i / bits)).testBit (i % bits)
  then crtBasisNat P numP (i / bits) * 2 ^ (i % bits) % (∏ i : Fin numP, P i.val)
  else 0

/-- `truncSteps` as a `range (numP·bits)` map under the flattened index. -/
theorem truncSteps_eq_range_map (P : Nat → Nat) (numP N bits t : Nat) :
    truncSteps P numP N bits t
      = (List.range (numP * bits)).map
          (fun i => (i / bits, i % bits, truncConst P numP N t (i / bits) (i % bits))) := by
  unfold truncSteps
  exact flatMap_range_map_reindex bits (fun j k => (j, k, truncConst P numP N t j k)) numP

/-- **READ-OUT ↔ PAPER ACCUMULATOR.**  The circuit's clean-seed truncated read-out
    `maskedDotVal … truncSteps` equals the paper-faithful accumulator `apprAccM paperAddend`.  The
    `%(N≫t)` already inside `truncConst` is absorbed by the accumulation's own `mod` (`add_mod_absorb`),
    so pre-reducing each addend (as `truncConst` does) does not change the fold. -/
theorem truncReadout_eq_apprAccM (P : Nat → Nat) (numP g N m e bits t : Nat) :
    maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) (N / 2 ^ t) 0
        (truncSteps P numP N bits t)
      = apprAccM (paperAddend P numP g N m e bits) t N (numP * bits) := by
  rw [truncSteps_eq_range_map, apprAccM_eq_foldl_range, maskedDotVal, List.foldl_map]
  refine congrArg (fun F => (List.range (numP * bits)).foldl F 0) ?_
  funext acc i
  dsimp only
  cases hb : (modexpProd g N m e % P (i / bits)).testBit (i % bits) with
  | false => simp [hb, paperAddend]
  | true =>
      simp only [hb, if_true, paperAddend]
      rw [truncConst]
      exact add_mod_absorb acc _ _

/-! ## §3. Deviation of the WELDED-CIRCUIT read-out. -/

/-- The clean-seed welded read-out equals the paper accumulator `apprAccM paperAddend`. -/
theorem gidney25TruncModexp_readout_apprAccM (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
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
      = apprAccM (paperAddend P numP g N m e bits) t N (numP * bits) := by
  rw [gidney25TruncModexp_readout P ainvss numP w bits numWin g N e m accBits t
        hw hbits haccBits h2t hQfit hP]
  exact truncReadout_eq_apprAccM P numP g N m e bits t

/-- **★ CONJECTURE-FREE TRUNCATION DEVIATION ON THE WELDED CIRCUIT ★.**  The actual gate read-out
    `Ṽ`, shifted back by `t`, deviates from `exactAccN paperAddend` — the UNTRUNCATED full-precision
    accumulator of the SAME `mod L` CRT contributions (per-step `mod N`; this is NOT itself `g^e mod N`,
    see `gidney25TruncModexp_value_deviation`) — by at most `A·2^t` in the paper's `Δ_N` metric
    (`A = numP·bits`).  This is `modDev_apprAccM` (eq:deviated-sum) transported onto the welded output
    via `gidney25TruncModexp_readout_apprAccM` — no conjecture, no `|e⟩`/mask, no QPE.  (The bound bites
    only when `A·2^t < ⌊N/2⌋`, since `Δ_N ≤ ⌊N/2⌋` always.) -/
theorem gidney25TruncModexp_deviation (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hN : 0 < N)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1) :
    modDev N (exactAccN (paperAddend P numP g N m e bits) N (numP * bits))
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
      ≤ (numP * bits) * 2 ^ t := by
  rw [gidney25TruncModexp_readout_apprAccM P ainvss numP w bits numWin g N e m accBits t
        hw hbits haccBits h2t hQfit hP]
  exact modDev_apprAccM (paperAddend P numP g N m e bits) N t hN h2t (numP * bits)

/-- **Deviation of the welded read-out from an EXACT target `V`, carrying the exact-side bridge.**
    Given any hypothesis `hExact` bounding `Δ_N(V, exactAccN paperAddend) ≤ E` — the mod-`L`
    wraparound / CRT-reconstruction / Assumption-1 part, which this file does NOT prove — the triangle
    inequality gives `Δ_N(V, Ṽ≪t) ≤ E + A·2^t`.  Assumption 1 is carried as `hExact`, never asserted.

    ⚠ `E` is NOT `0` for the natural target.  `exactAccN paperAddend` accumulates the `mod L`-reduced
    CRT contributions with a `mod N` reduction at EVERY step, so it equals `(∑ᵢ paperAddendᵢ) mod N`,
    whereas the proven reconstruction is `g^e mod N = (∑ⱼ rⱼ·crtBasisⱼ) mod L mod N` (the OUTER `mod L`
    comes first — `maskedDotVal_crtSteps_correct`).  The gap `E` is the mod-`L` wraparound
    `Δ_N(crtRawSum mod L, crtRawSum)`, which `crtRawSum_wrap_le_modulus_dev` bounds by `A·Δ_N(L)`
    (`Δ_N(L) = modDev N L 0`) — the paper's own `A·Δ_N(L)` term (eq:deviated-sum-2, main.tex:376), NOT
    `0`.  Assumption 1 only bounds `Δ_N(L) < 2^{-f}` (main.tex:346, OPEN); it does not make the wrap
    vanish — `E = 0` would be a strictly stronger no-wrap condition.  See
    `gidney25TruncModexp_gexpN_deviation_of_modulus_dev` for the honest `A·Δ_N(L) + A·2^t` bound.  (Any
    `E` bound is informative only when `E + A·2^t < ⌊N/2⌋`, since `Δ_N ≤ ⌊N/2⌋` always.) -/
theorem gidney25TruncModexp_value_deviation (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t V E : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hN : 0 < N)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hExact : modDev N V (exactAccN (paperAddend P numP g N m e bits) N (numP * bits)) ≤ E) :
    modDev N V
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
      ≤ E + (numP * bits) * 2 ^ t :=
  le_trans
    (modDev_triangle N V (exactAccN (paperAddend P numP g N m e bits) N (numP * bits)) _ hN)
    (Nat.add_le_add hExact
      (gidney25TruncModexp_deviation P ainvss numP w bits numWin g N e m accBits t
        hw hbits haccBits h2t hQfit hN hP))

/-! ## §4. The EXACT-side bridge: isolating `exactAccN paperAddend ↔ g^e mod N` as the mod-`L` wrap. -/

/-- `exactAccN` (paper full-precision accumulator, `TruncatedDeviation`) as a left fold over `range A`. -/
theorem exactAccN_eq_foldl_range (s : Nat → Nat) (N : Nat) :
    ∀ A, exactAccN s N A = (List.range A).foldl (fun acc i => (acc + s i) % N) 0 := by
  intro A
  induction A with
  | zero => rfl
  | succ p ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl

/-- `crtSteps` (EXACT untruncated CRT constants) as a `range (numP·bits)` map under the flattened
    index — same shape as `truncSteps_eq_range_map`. -/
theorem crtSteps_eq_range_map (P : Nat → Nat) (numP bits : Nat) :
    crtSteps P numP bits
      = (List.range (numP * bits)).map
          (fun i => (i / bits, i % bits,
            (crtBasisNat P numP (i / bits) * 2 ^ (i % bits)) % (∏ i : Fin numP, P i.val))) := by
  unfold crtSteps
  exact flatMap_range_map_reindex bits
    (fun j k => (j, k, (crtBasisNat P numP j * 2 ^ k) % (∏ i : Fin numP, P i.val))) numP

/-- A masked-dot fold over ANY step list is the plain map-sum reduced mod `Q` (per-step mod = final
    mod, via `foldl_mod_modeq` and `maskedDotVal_lt`). -/
theorem maskedDotVal_eq_map_sum_mod (residueBit : Nat → Nat → Bool) (Q : Nat) (hQ : 0 < Q)
    (steps : List (Nat × Nat × Nat)) :
    maskedDotVal residueBit Q 0 steps
      = (steps.map (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0)).sum % Q := by
  have hlt := maskedDotVal_lt residueBit Q hQ steps 0 hQ
  have h : maskedDotVal residueBit Q 0 steps
      ≡ (steps.map (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0)).sum [MOD Q] := by
    have := foldl_mod_modeq Q (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0) steps 0
    simpa [maskedDotVal] using this
  calc maskedDotVal residueBit Q 0 steps
      = maskedDotVal residueBit Q 0 steps % Q := (Nat.mod_eq_of_lt hlt).symm
    _ = (steps.map (fun t => if residueBit t.1 t.2.1 then t.2.2 else 0)).sum % Q := h

/-- The RAW (unreduced) selected CRT contribution sum `∑_{(j,k): r_{j,k}} (crtBasisⱼ·2^k mod L)`.  Its
    reduction mod `L` is the exact reconstruction (`% N` gives `g^e mod N`); its reduction mod `N` is
    what `exactAccN paperAddend` computes.  The gap between the two is the mod-`L` wraparound. -/
noncomputable def crtRawSum (P : Nat → Nat) (numP bits g N m e : Nat) : Nat :=
  ((crtSteps P numP bits).map
    (fun t => if (modexpProd g N m e % P t.1).testBit t.2.1 then t.2.2 else 0)).sum

/-- **`exactAccN paperAddend = mod-`N` masked dot over the EXACT `crtSteps`.**  Same flattened reindex
    as `truncReadout_eq_apprAccM`, but the addends are the exact CRT constants and the fold reduces mod
    `N` (no truncation), so no `add_mod_absorb` is needed — the addends are identical. -/
theorem exactAccN_paperAddend_eq (P : Nat → Nat) (numP g N m e bits : Nat) :
    exactAccN (paperAddend P numP g N m e bits) N (numP * bits)
      = maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) N 0 (crtSteps P numP bits) := by
  rw [crtSteps_eq_range_map, exactAccN_eq_foldl_range, maskedDotVal, List.foldl_map]
  refine congrArg (fun F => (List.range (numP * bits)).foldl F 0) ?_
  funext acc i
  dsimp only
  cases hb : (modexpProd g N m e % P (i / bits)).testBit (i % bits) with
  | false => simp [hb, paperAddend]
  | true => simp [hb, paperAddend]

/-- **★ EXACT-SIDE GAP = MOD-`L` WRAPAROUND ★.**  `Δ_N(g^e mod N, exactAccN paperAddend)` is EXACTLY
    `Δ_N(crtRawSum mod L, crtRawSum)` — the modular deviation caused by reducing the raw CRT sum mod
    `L`.  (`exactAccN paperAddend = crtRawSum mod N`; `g^e mod N = crtRawSum mod L mod N` by
    `maskedDotVal_crtSteps_correct`; strip the outer `mod N` on both sides via `modDev_mod_*`.)  This
    gap is BOUNDED, not zero: `crtRawSum_wrap_le_modulus_dev` shows it is `≤ A·Δ_N(L)` (the paper's
    `A·Δ_N(L)` term, eq:deviated-sum-2).  Gidney's Assumption 1 bounds `Δ_N(L) < 2^{-f}` but does NOT
    make it `0`; `E = 0` would be a strictly stronger no-wrap condition than the paper assumes. -/
theorem exactAccN_paperAddend_wrap (P : Nat → Nat) (numP g N m e bits : Nat)
    (hbits : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits)
    (hN : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val) :
    modDev N (g ^ e % N) (exactAccN (paperAddend P numP g N m e bits) N (numP * bits))
      = modDev N (crtRawSum P numP bits g N m e % (∏ i : Fin numP, P i.val))
          (crtRawSum P numP bits g N m e) := by
  have hNpos : 0 < N := by omega
  have hLpos : 0 < ∏ i : Fin numP, P i.val :=
    Finset.prod_pos (fun i _ => by have := (hbits i.val i.isLt).1; omega)
  -- the mod-`N` and mod-`L` masked dots over `crtSteps` are `crtRawSum` reduced (defeq folds the sum).
  have hmN : maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k) N 0 (crtSteps P numP bits)
      = crtRawSum P numP bits g N m e % N :=
    maskedDotVal_eq_map_sum_mod _ N hNpos (crtSteps P numP bits)
  have hmL : maskedDotVal (fun j k => (modexpProd g N m e % P j).testBit k)
        (∏ i : Fin numP, P i.val) 0 (crtSteps P numP bits)
      = crtRawSum P numP bits g N m e % (∏ i : Fin numP, P i.val) :=
    maskedDotVal_eq_map_sum_mod _ _ hLpos (crtSteps P numP bits)
  have hex : exactAccN (paperAddend P numP g N m e bits) N (numP * bits)
      = crtRawSum P numP bits g N m e % N := by
    rw [exactAccN_paperAddend_eq]; exact hmN
  have hg : g ^ e % N
      = (crtRawSum P numP bits g N m e % (∏ i : Fin numP, P i.val)) % N := by
    rw [← hmL]
    exact (maskedDotVal_crtSteps_correct P numP bits g N e m hbits hN hm he hco hL).symm
  rw [hex, hg, modDev_mod_left, modDev_mod_right]

/-- **Value deviation of the welded read-out from `g^e mod N`, carrying an EXPLICIT mod-`L` wraparound
    bound.**  `hWrap : Δ_N(crtRawSum mod L, crtRawSum) ≤ E` is the mod-`L` reduction deviation.  Then
    `Δ_N(g^e mod N, Ṽ≪t) ≤ E + A·2^t` on the actual welded gate output.  Reuses
    `exactAccN_paperAddend_wrap` (to discharge `gidney25TruncModexp_value_deviation`'s `hExact`).  NOTE:
    the wrap is NOT zero — `crtRawSum_wrap_le_modulus_dev` bounds the WRAP TERM
    `Δ_N(crtRawSum mod L, crtRawSum) ≤ A·Δ_N(L)`, so one instantiates `E := A·Δ_N(L)` to get the closed
    form `gidney25TruncModexp_gexpN_deviation_of_modulus_dev` with an `A·Δ_N(L)` term
    (eq:deviated-sum-2).  Assumption 1 only bounds `Δ_N(L)`; it is never asserted. -/
theorem gidney25TruncModexp_gexpN_deviation (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t E : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hWrap : modDev N (crtRawSum P numP bits g N m e % (∏ i : Fin numP, P i.val))
        (crtRawSum P numP bits g N m e) ≤ E) :
    modDev N (g ^ e % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
      ≤ E + (numP * bits) * 2 ^ t :=
  gidney25TruncModexp_value_deviation P ainvss numP w bits numWin g N e m accBits t (g ^ e % N) E
    hw hbits haccBits h2t hQfit (by omega) hP
    (by
      rw [exactAccN_paperAddend_wrap P numP g N m e bits
            (fun j hj => ⟨(hP j hj).1, (hP j hj).2.1⟩) hNge hm he hco hL]
      exact hWrap)

/-! ## §5. Bounding the mod-`L` wraparound by `A·Δ_N(L)` (paper eq:deviated-sum-2, main.tex:376). -/

/-- Reducing a value by `q` full periods `L` deviates by at most `q · Δ_N(L)` (chain the per-period
    deviation `Δ_N(L) = modDev N L 0`, translation-invariant via `modDev_add_right`). -/
theorem modDev_add_mul_le (N a L : Nat) (hN : 0 < N) :
    ∀ q, modDev N a (a + q * L) ≤ q * modDev N L 0
  | 0 => by simp [modDev_self N a hN]
  | q + 1 => by
      have ih := modDev_add_mul_le N a L hN q
      have hstep : modDev N (a + q * L) (a + q * L + L) = modDev N L 0 := by
        rw [modDev_comm]
        have h := modDev_add_right N L 0 (a + q * L) hN
        simpa [Nat.add_comm, Nat.zero_add] using h
      rw [show a + (q + 1) * L = a + q * L + L from by ring, Nat.succ_mul]
      calc modDev N a (a + q * L + L)
          ≤ modDev N a (a + q * L) + modDev N (a + q * L) (a + q * L + L) :=
              modDev_triangle N _ _ _ hN
        _ ≤ q * modDev N L 0 + modDev N L 0 := by rw [hstep]; exact Nat.add_le_add_right ih _

/-- **★ WRAPAROUND BOUND (generic) ★.**  For a list `xs` of values each `< L`, reducing its sum mod
    `L` deviates from the raw sum by at most `|xs| · Δ_N(L)` — the paper's `A·Δ_N(L)` term.  (`xs.sum =
    xs.sum mod L + ⌊xs.sum/L⌋·L`, and `⌊xs.sum/L⌋ ≤ |xs|` since every element is `< L`.) -/
theorem list_sum_mod_wrap_le_modulus_dev (N L : Nat) (xs : List Nat)
    (hN : 0 < N) (hL : 0 < L) (hlt : ∀ x ∈ xs, x < L) :
    modDev N (xs.sum % L) xs.sum ≤ xs.length * modDev N L 0 := by
  have hsum : xs.sum ≤ xs.length * L := by
    calc xs.sum ≤ xs.length • L := List.sum_le_card_nsmul xs L (fun x hx => le_of_lt (hlt x hx))
      _ = xs.length * L := by rw [smul_eq_mul]
  have hq : xs.sum / L ≤ xs.length :=
    calc xs.sum / L ≤ (xs.length * L) / L := Nat.div_le_div_right hsum
      _ = xs.length := Nat.mul_div_cancel _ hL
  have hsplit : xs.sum = xs.sum % L + xs.sum / L * L := by
    rw [Nat.mul_comm]; exact (Nat.mod_add_div xs.sum L).symm
  calc modDev N (xs.sum % L) xs.sum
      = modDev N (xs.sum % L) (xs.sum % L + xs.sum / L * L) := by rw [← hsplit]
    _ ≤ xs.sum / L * modDev N L 0 := modDev_add_mul_le N (xs.sum % L) L hN (xs.sum / L)
    _ ≤ xs.length * modDev N L 0 := by gcongr

/-- **★ WRAPAROUND BOUND (CRT raw sum) ★.**  The mod-`L` wraparound of the actual CRT raw sum is
    `≤ (numP·bits)·Δ_N(L)`.  Every selected `crtSteps` constant is `< L` (reduced `mod L`), and there
    are `numP·bits` of them. -/
theorem crtRawSum_wrap_le_modulus_dev (P : Nat → Nat) (numP bits g N m e : Nat) (hN : 0 < N)
    (hLpos : 0 < ∏ i : Fin numP, P i.val) :
    modDev N (crtRawSum P numP bits g N m e % (∏ i : Fin numP, P i.val))
        (crtRawSum P numP bits g N m e)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 := by
  have hlen : ((crtSteps P numP bits).map
        (fun t => if (modexpProd g N m e % P t.1).testBit t.2.1 then t.2.2 else 0)).length
      = numP * bits := by
    rw [List.length_map, crtSteps_eq_range_map, List.length_map, List.length_range]
  have hxlt : ∀ x ∈ (crtSteps P numP bits).map
        (fun t => if (modexpProd g N m e % P t.1).testBit t.2.1 then t.2.2 else 0),
      x < ∏ i : Fin numP, P i.val := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [crtSteps_eq_range_map, List.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    by_cases hb : (modexpProd g N m e % P (i / bits)).testBit (i % bits)
    · simp only [hb, if_true]; exact Nat.mod_lt _ hLpos
    · simp only [hb]; exact hLpos
  have h := list_sum_mod_wrap_le_modulus_dev N (∏ i : Fin numP, P i.val)
    ((crtSteps P numP bits).map
      (fun t => if (modexpProd g N m e % P t.1).testBit t.2.1 then t.2.2 else 0)) hN hLpos hxlt
  rw [hlen] at h
  exact h

/-! ## §6. The CAPSTONE: welded-circuit deviation from `g^e mod N` (paper eq:deviated-sum-2). -/

/-- **★★★ WELDED-CIRCUIT DEVIATION FROM `g^e mod N`, faithful to eq:deviated-sum-2 ★★★.**  On the
    actual gate output, `Δ_N(g^e mod N, Ṽ≪t) ≤ A·Δ_N(L) + A·2^t` (`A = numP·bits`, `Δ_N(L) =
    modDev N L 0`) — EXACTLY the paper's `O(A·Δ_N(L) + A·2^t)` numerator (main.tex:376).  The
    `A·Δ_N(L)` term is the mod-`L` wraparound (`crtRawSum_wrap_le_modulus_dev`), the `A·2^t` term is the
    truncation (`gidney25TruncModexp_deviation`).  `Δ_N(L)` is left EXPLICIT: Gidney's Assumption 1
    bounds it by `< 2^{-f}` (main.tex:346), but that is a CARRIED conjecture (never asserted, and NOT
    `0`). -/
theorem gidney25TruncModexp_gexpN_deviation_of_modulus_dev (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1) :
    modDev N (g ^ e % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
  have hLpos : 0 < ∏ i : Fin numP, P i.val :=
    Finset.prod_pos (fun i _ => by have := (hP i.val i.isLt).1; omega)
  exact gidney25TruncModexp_gexpN_deviation P ainvss numP w bits numWin g N e m accBits t
    ((numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0)
    hw hbits haccBits h2t hQfit hNge hm he hco hL hP
    (crtRawSum_wrap_le_modulus_dev P numP bits g N m e (by omega) hLpos)

/-- **Corollary threading an explicit modulus-deviation bound `D`.**  Given `hDev : Δ_N(L) ≤ D` — e.g.
    from Gidney's Assumption 1 (`SmallPrimeRNSModulusExists`'s `Δ_N(∏P) < 2^{-f}` clause), which bounds
    `D` by `< N·2^{-f}` — the welded read-out deviates from `g^e mod N` by `≤ A·D + A·2^t`.  `D` is
    carried; Assumption 1 is NOT asserted. -/
theorem gidney25TruncModexp_gexpN_deviation_of_dev_bound (P : Nat → Nat) (ainvss : Nat → Nat → Nat)
    (numP w bits numWin g N e m accBits t D : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits) (h2t : 2 ^ t ≤ N)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ m ≤ ∏ i : Fin numP, P i.val)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < m → ainvss j k < P j ∧ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hDev : modDev N (∏ i : Fin numP, P i.val) 0 ≤ D) :
    modDev N (g ^ e % N)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat
              (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
              (gidney25Input accBits w bits numWin 0)) * 2 ^ t)
      ≤ (numP * bits) * D + (numP * bits) * 2 ^ t :=
  le_trans
    (gidney25TruncModexp_gexpN_deviation_of_modulus_dev P ainvss numP w bits numWin g N e m accBits t
      hw hbits haccBits h2t hQfit hNge hm he hco hL hP)
    (by gcongr)

/-! ## The welded-circuit deviation theorems pass the VERIFIER gate (axiom-clean). -/

#verify_clean truncReadout_eq_apprAccM
#verify_clean gidney25TruncModexp_deviation
#verify_clean exactAccN_paperAddend_wrap
#verify_clean crtRawSum_wrap_le_modulus_dev
#verify_clean gidney25TruncModexp_gexpN_deviation_of_modulus_dev

end FormalRV.CFS

#verify_clean FormalRV.CFS.add_mod_absorb
#verify_clean FormalRV.CFS.flatMap_range_map_reindex
#verify_clean FormalRV.CFS.apprAccM_eq_foldl_range
#verify_clean FormalRV.CFS.truncSteps_eq_range_map
#verify_clean FormalRV.CFS.gidney25TruncModexp_readout_apprAccM
#verify_clean FormalRV.CFS.gidney25TruncModexp_value_deviation
#verify_clean FormalRV.CFS.exactAccN_eq_foldl_range
#verify_clean FormalRV.CFS.crtSteps_eq_range_map
#verify_clean FormalRV.CFS.maskedDotVal_eq_map_sum_mod
#verify_clean FormalRV.CFS.exactAccN_paperAddend_eq
#verify_clean FormalRV.CFS.gidney25TruncModexp_gexpN_deviation
#verify_clean FormalRV.CFS.modDev_add_mul_le
#verify_clean FormalRV.CFS.list_sum_mod_wrap_le_modulus_dev
#verify_clean FormalRV.CFS.gidney25TruncModexp_gexpN_deviation_of_dev_bound
