/-
  FormalRV.Shor.CFS.CombineExp — Milestone 6: the COMBINED-EXPONENT arithmetic heart.

  GAP 1's sole remaining piece (found by the M5c assembly): the coherent oracle must read the EH
  combined exponent `E = combinedExp nx d e = x + d·y` (SelectTruncEHModexp.lean:42), but the seed holds
  the RAW exponent `e = x + 2^nx·y`.  The materializing gate `combineExp` computes `E` from the raw
  `|x,y⟩` by a controlled-add fold of the per-bit weights `combineWeight nx d j` (= `2^j` for the `x`
  bits, `d·2^(j-nx)` for the `y` bits) into a fresh accumulator.

  THIS FILE proves the ARITHMETIC HEART — that the weighted bit-sum IS the combined exponent:
    `Σ_{j<nx+ny} e_j · combineWeight nx d j = combinedExp nx d e`.
  This is the value the circuit fold lands; it is what makes `combineExp` faithful (lands `E`, not raw
  `e`, not `g^E`).  No `sorry`/`admit`/`native_decide`.
-/
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor (wellTyped_foldl_seq_range)

/-! ## §1. The per-bit weight schedule and the arithmetic heart. -/

/-- The weight of exponent bit `j` in the combined exponent `E = x + d·y`: `2^j` for the low `nx`
    bits (the `x` part), `d·2^(j-nx)` for the high bits (the `y` part). -/
def combineWeight (nx d j : Nat) : Nat := if j < nx then 2 ^ j else d * 2 ^ (j - nx)

/-- **Low-bits sum = residue mod 2^n.**  `Σ_{j<n} 2^j·(bit j of e) = e % 2^n`. -/
theorem sum_lowbits (e : Nat) : ∀ n,
    (∑ j ∈ Finset.range n, 2 ^ j * (e / 2 ^ j % 2)) = e % 2 ^ n := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul]

/-- The controlled-add of a weight `c` selected by bit `m ∈ {0,1}` equals `c·m`. -/
theorem ite_bit_eq (c m : Nat) (hm : m < 2) : (if decide (m = 1) then c else 0) = c * m := by
  rcases (by omega : m = 0 ∨ m = 1) with h | h <;> subst h <;> simp

/-- **★ THE ARITHMETIC HEART ★.**  The weighted exponent-bit sum equals the combined exponent
    `combinedExp nx d e = x + d·y`.  This is the exact value the `combineExp` circuit fold materializes:
    faithful to the EH convention (SelectTruncEHModexp.lean:42), NOT the raw exponent `e`. -/
theorem combineWeight_sum_eq_combinedExp (nx ny d e : Nat) (he : e < 2 ^ (nx + ny)) :
    (∑ j ∈ Finset.range (nx + ny), if expBit e j then combineWeight nx d j else 0)
      = combinedExp nx d e := by
  rw [Finset.sum_range_add]
  -- low `nx` bits → x = e % 2^nx
  have hS1 : (∑ j ∈ Finset.range nx, if expBit e j then combineWeight nx d j else 0) = e % 2 ^ nx := by
    rw [← sum_lowbits e nx]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjnx : j < nx := Finset.mem_range.mp hj
    have hcw : combineWeight nx d j = 2 ^ j := by simp only [combineWeight]; rw [if_pos hjnx]
    have hexp : expBit e j = decide (e / 2 ^ j % 2 = 1) := rfl
    rw [hcw, hexp, ite_bit_eq (2 ^ j) (e / 2 ^ j % 2) (Nat.mod_lt _ (by norm_num))]
  -- high `ny` bits → d · (e / 2^nx) = d · y
  have hydiv : e / 2 ^ nx < 2 ^ ny := by
    rw [pow_add] at he; exact Nat.div_lt_of_lt_mul he
  have hS2 : (∑ k ∈ Finset.range ny, if expBit e (nx + k) then combineWeight nx d (nx + k) else 0)
      = d * (e / 2 ^ nx) := by
    have hterm : ∀ k, (if expBit e (nx + k) then combineWeight nx d (nx + k) else 0)
        = d * (2 ^ k * (e / 2 ^ nx / 2 ^ k % 2)) := by
      intro k
      have hw : combineWeight nx d (nx + k) = d * 2 ^ k := by
        simp only [combineWeight, if_neg (by omega : ¬ nx + k < nx), Nat.add_sub_cancel_left]
      have hbit : expBit e (nx + k) = decide (e / 2 ^ nx / 2 ^ k % 2 = 1) := by
        simp only [expBit]; rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hw, hbit, ite_bit_eq (d * 2 ^ k) (e / 2 ^ nx / 2 ^ k % 2) (Nat.mod_lt _ (by norm_num))]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, sum_lowbits (e / 2 ^ nx) ny,
        Nat.mod_eq_of_lt hydiv]
  rw [hS1, hS2, combinedExp]

/-! ## §2. The combined-exponent gate and its well-typedness.

`combineExp` folds the PROVEN Cuccaro flag-controlled add-of-constant `sqir_conditionalAddConstGate`
over the `nx+ny` exponent bits: step `j` adds the weight `combineWeight nx d j` into the fresh Cuccaro
accumulator at `rBase`, controlled on the raw exponent bit at `eBase + j` (the control sits BELOW the
workspace — `sqir_conditionalAddConstGate` permits `flagPos < q_start`, exactly the seed layout). -/

/-- **The combined-exponent gate.**  `|x,y,0…0⟩ ↦ |x,y,E⟩` with `E = combinedExp nx d e = x + d·y`, via a
    controlled-add fold of the per-bit weights into a fresh `M`-bit Cuccaro accumulator at `rBase`. -/
def combineExp (M rBase nx ny d eBase : Nat) : Gate :=
  (List.range (nx + ny)).foldl
    (fun G j => Gate.seq G (sqir_conditionalAddConstGate M rBase (combineWeight nx d j) (eBase + j)))
    Gate.I

/-- **`combineExp` is well-typed** at any `dim` housing the accumulator workspace `[rBase, rBase+2M+1)`,
    when the raw exponent register `[eBase, eBase+nx+ny)` lies BELOW the workspace (`eBase+nx+ny ≤ rBase`),
    so every control is disjoint from every workspace qubit. -/
theorem combineExp_wellTyped (M rBase nx ny d eBase dim : Nat)
    (hws : rBase + 2 * M + 1 ≤ dim) (hE : eBase + (nx + ny) ≤ rBase) :
    Gate.WellTyped dim (combineExp M rBase nx ny d eBase) := by
  refine wellTyped_foldl_seq_range _ (nx + ny) dim (by omega) (fun j hj => ?_)
  exact sqir_conditionalAddConstGate_wellTyped M rBase (combineWeight nx d j) (eBase + j) dim hws
    (by omega) (fun i _ => by omega)

/-! ## §3. Commute infrastructure — the enabler for the fold's general-input per-step.

The per-step decode lemmas (`sqir_conditionalAddConstGate_target_decode` etc.) are all on the CLOSED-WORLD
input `update (cuccaro_input_F rBase false 0 x) flagPos flag` (everything else false).  The fold's running
state carries the OTHER exponent bits (set outside the workspace).  These commute lemmas let a fold step
be moved past any `update` at a qubit outside the workspace `[q_start, q_start+2M+1)` and distinct from the
control `flagPos` — the mechanism for stripping the other e-bits down to the closed-world form. -/

/-- **The masked const-read commutes with an outside-workspace update** (`q ∉ workspace`, `q ≠ flagPos`).
    The masked prepare touches only the read positions (`q_start+2i+2`) and reads `flagPos`, so an update
    elsewhere passes straight through. -/
theorem sqir_prepareMaskedConstRead_commute_update_outside
    (bits q_start N flagPos q : Nat) (v : Bool) (f : Nat → Bool)
    (hq_ws : q < q_start ∨ q_start + 2 * bits + 1 ≤ q) (hq_flag : q ≠ flagPos)
    (h_flag_distinct : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2) :
    Gate.applyNat (sqir_prepareMaskedConstRead bits q_start N flagPos) (update f q v)
      = update (Gate.applyNat (sqir_prepareMaskedConstRead bits q_start N flagPos) f) q v := by
  funext p
  by_cases hp_read : ∃ i, i < bits ∧ p = q_start + 2 * i + 2
  · obtain ⟨i, hi, rfl⟩ := hp_read
    have hqread : q ≠ q_start + 2 * i + 2 := by rcases hq_ws with h | h <;> omega
    rw [sqir_prepareMaskedConstRead_at_read bits q_start N flagPos i hi (update f q v) h_flag_distinct,
        update_neq f q (q_start + 2 * i + 2) v hqread.symm, update_neq f q flagPos v hq_flag.symm,
        update_neq (Gate.applyNat (sqir_prepareMaskedConstRead bits q_start N flagPos) f) q
          (q_start + 2 * i + 2) v hqread.symm,
        sqir_prepareMaskedConstRead_at_read bits q_start N flagPos i hi f h_flag_distinct]
  · simp only [not_exists, not_and] at hp_read
    rw [sqir_prepareMaskedConstRead_at_other bits q_start N flagPos p hp_read]
    by_cases hpq : p = q
    · rw [hpq, update_eq, update_eq]
    · rw [update_neq f q p v hpq,
          update_neq (Gate.applyNat (sqir_prepareMaskedConstRead bits q_start N flagPos) f) q p v hpq,
          sqir_prepareMaskedConstRead_at_other bits q_start N flagPos p hp_read]

/-- **The conditional add-of-constant commutes with an outside-workspace update** — the composite over
    `prepare ; adder ; prepare`, from the masked-prepare and Cuccaro-adder commute laws. -/
theorem sqir_conditionalAddConstGate_commute_update_outside
    (bits q_start N flagPos q : Nat) (v : Bool) (f : Nat → Bool)
    (hq_ws : q < q_start ∨ q_start + 2 * bits + 1 ≤ q) (hq_flag : q ≠ flagPos)
    (h_flag_distinct : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2) :
    Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos) (update f q v)
      = update (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos) f) q v := by
  simp only [sqir_conditionalAddConstGate, Gate.applyNat_seq]
  rw [sqir_prepareMaskedConstRead_commute_update_outside bits q_start N flagPos q v f hq_ws hq_flag
        h_flag_distinct,
      cuccaro_n_bit_adder_full_commute_update_outside_workspace bits q_start q v _ hq_ws,
      sqir_prepareMaskedConstRead_commute_update_outside bits q_start N flagPos q v _ hq_ws hq_flag
        h_flag_distinct]

/-! ## §4. The fold correctness: `combineExp` materializes the combined exponent.

Bottom-up: (a) `step_workspace` — one conditional-add step on the closed-world input `update
(cuccaro_input_F …x) flagPos flag` bit-matches `cuccaro_input_F …((x + if flag then N)%2^M)` on the
workspace (both flag cases reduce to `cuccaro_addConstGate`, then the bit lemmas + `testBit_mod_two_pow`);
(b) `strip` — a fold step ignores a finite list of set qubits off the workspace (via `cond_commute`);
(c) `step_preserves_outside` — a step fixes every qubit off the workspace; (d) the fold induction. -/

/-- **Bit-level per-step on the closed-world input.**  `hN` is only needed when the flag is set (the
    false branch adds `0`), so a weight exceeding `2^M` on a non-contributing bit is harmless. -/
theorem step_workspace (M rBase N flagPos x : Nat) (flag : Bool) (hN : flag = true → N < 2 ^ M)
    (h_flag_distinct : ∀ i, i < M → flagPos ≠ rBase + 2 * i + 2)
    (hflag_out : flagPos < rBase ∨ rBase + 2 * M + 1 ≤ flagPos)
    (p : Nat) (hlo : rBase ≤ p) (hhi : p < rBase + 2 * M + 1) :
    Gate.applyNat (sqir_conditionalAddConstGate M rBase N flagPos)
        (update (cuccaro_input_F rBase false 0 x) flagPos flag) p
      = cuccaro_input_F rBase false 0 ((x + if flag then N else 0) % 2 ^ M) p := by
  have prep0 : ∀ g : Nat → Bool, Gate.applyNat (cuccaro_prepareConstRead M rBase 0) g = g := by
    intro g; funext q
    by_cases hqr : ∃ i, i < M ∧ q = rBase + 2 * i + 2
    · obtain ⟨i, hi, rfl⟩ := hqr; rw [cuccaro_prepareConstRead_at_read M rBase 0 i hi g]; simp
    · simp only [not_exists, not_and] at hqr; rw [cuccaro_prepareConstRead_at_other M rBase 0 q hqr]
  have key : ∀ c : Nat, c < 2 ^ M →
      Gate.applyNat (cuccaro_addConstGate M rBase c) (cuccaro_input_F rBase false 0 x) p
        = cuccaro_input_F rBase false 0 ((x + c) % 2 ^ M) p := by
    intro c hc
    obtain ⟨k, rfl⟩ : ∃ k, p = rBase + k := ⟨p - rBase, by omega⟩
    have hk : k < 2 * M + 1 := by omega
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0; simp only [Nat.add_zero]
      rw [cuccaro_addConstGate_carry_in_bit M rBase c x, cuccaro_input_F_at_c_in]
    · rcases Nat.even_or_odd k with ⟨i, hki⟩ | ⟨i, hki⟩
      · have hread : rBase + k = rBase + 2 * (i - 1) + 2 := by omega
        have hiM : i - 1 < M := by omega
        rw [hread, cuccaro_addConstGate_read_bit M rBase c x (i - 1) hiM, cuccaro_input_F_at_a]; simp
      · have htgt : rBase + k = rBase + 2 * i + 1 := by omega
        have hiM : i < M := by omega
        rw [htgt, cuccaro_addConstGate_target_bit M rBase c x i hiM hc,
            cuccaro_input_F_at_b, Nat.testBit_mod_two_pow]; simp [hiM]
  cases flag with
  | true =>
      rw [sqir_conditionalAddConstGate_apply_true_fun M rBase N flagPos _ h_flag_distinct
            (update_eq _ _ _) hflag_out,
          cuccaro_addConstGate_update_outside_workspace_at M rBase N flagPos true _ p hflag_out ⟨hlo, hhi⟩,
          show (if (true : Bool) then N else 0) = N from rfl]
      exact key N (hN rfl)
  | false =>
      rw [sqir_conditionalAddConstGate_apply_false_fun M rBase N flagPos _ h_flag_distinct
            (update_eq _ _ _) hflag_out, show (if (false : Bool) then N else 0) = 0 from rfl]
      have hadd0 : Gate.applyNat (cuccaro_n_bit_adder_full M rBase)
            (update (cuccaro_input_F rBase false 0 x) flagPos false)
          = Gate.applyNat (cuccaro_addConstGate M rBase 0)
            (update (cuccaro_input_F rBase false 0 x) flagPos false) := by
        unfold cuccaro_addConstGate; simp only [Gate.applyNat_seq, prep0]
      rw [hadd0, cuccaro_addConstGate_update_outside_workspace_at M rBase 0 flagPos false _ p hflag_out
            ⟨hlo, hhi⟩]
      exact key 0 (pow_pos (by norm_num) M)

/-- **A fold step ignores a finite list of set qubits off the workspace** (repeated `cond_commute`). -/
theorem strip (M rBase N flagPos : Nat) (S : List Nat) (F : Nat → Bool) (vals : Nat → Bool)
    (hS : ∀ q ∈ S, (q < rBase ∨ rBase + 2 * M + 1 ≤ q) ∧ q ≠ flagPos)
    (h_flag_distinct : ∀ i, i < M → flagPos ≠ rBase + 2 * i + 2)
    (p : Nat) (hlo : rBase ≤ p) (hhi : p < rBase + 2 * M + 1) :
    Gate.applyNat (sqir_conditionalAddConstGate M rBase N flagPos)
        (S.foldr (fun q g => update g q (vals q)) F) p
      = Gate.applyNat (sqir_conditionalAddConstGate M rBase N flagPos) F p := by
  induction S with
  | nil => rfl
  | cons q S ih =>
      simp only [List.foldr_cons]
      have hq := hS q (List.mem_cons.mpr (Or.inl rfl))
      rw [sqir_conditionalAddConstGate_commute_update_outside M rBase N flagPos q (vals q)
            (S.foldr (fun q g => update g q (vals q)) F) hq.1 hq.2 h_flag_distinct,
          update_neq (Gate.applyNat (sqir_conditionalAddConstGate M rBase N flagPos)
            (S.foldr (fun q g => update g q (vals q)) F)) q p (vals q)
            (by rcases hq.1 with h | h <;> omega)]
      exact ih (fun q' hq' => hS q' (List.mem_cons.mpr (Or.inr hq')))

/-- **A step fixes every qubit off the workspace** (both prepares frame, the adder frames). -/
theorem sqir_conditionalAddConstGate_preserves_outside (M rBase N flagPos p : Nat) (g : Nat → Bool)
    (h_flag_distinct : ∀ i, i < M → flagPos ≠ rBase + 2 * i + 2)
    (hp : p < rBase ∨ rBase + 2 * M + 1 ≤ p) :
    Gate.applyNat (sqir_conditionalAddConstGate M rBase N flagPos) g p = g p := by
  have hnr : ∀ i, i < M → p ≠ rBase + 2 * i + 2 := fun i hi => by rcases hp with h | h <;> omega
  simp only [sqir_conditionalAddConstGate, Gate.applyNat_seq]
  rcases hp with h | h
  · rw [sqir_prepareMaskedConstRead_at_other M rBase N flagPos p hnr,
        cuccaro_n_bit_adder_full_frame_below M rBase _ p h,
        sqir_prepareMaskedConstRead_at_other M rBase N flagPos p hnr]
  · rw [sqir_prepareMaskedConstRead_at_other M rBase N flagPos p hnr,
        cuccaro_n_bit_adder_full_frame_above M rBase _ p h,
        sqir_prepareMaskedConstRead_at_other M rBase N flagPos p hnr]

/-- Fold of `update`s: value at a non-member position is the base. -/
theorem foldr_upd_nonmem (S : List Nat) (h base : Nat → Bool) (p : Nat) (hp : p ∉ S) :
    (S.foldr (fun q g => update g q (h q)) base) p = base p := by
  induction S with
  | nil => rfl
  | cons q S ih =>
      simp only [List.foldr_cons]
      rw [update_neq _ q p (h q) (by simp only [List.mem_cons] at hp; exact fun hh => hp (Or.inl hh))]
      exact ih (fun hh => hp (List.mem_cons.mpr (Or.inr hh)))

/-- Fold of `update`s: value at a member position is that qubit's value. -/
theorem foldr_upd_mem (S : List Nat) (h base : Nat → Bool) (p : Nat) (hp : p ∈ S) :
    (S.foldr (fun q g => update g q (h q)) base) p = h p := by
  induction S with
  | nil => simp at hp
  | cons q S ih =>
      simp only [List.foldr_cons]
      by_cases hpq : p = q
      · subst hpq; rw [update_eq]
      · rw [update_neq _ q p (h q) hpq]
        exact ih (by rcases List.mem_cons.mp hp with h' | h'; exact absurd h' hpq; exact h')

/-- The clean input to `combineExp`: the raw exponent register `|x,y⟩` at `[eBase, eBase+nx+ny)`
    (bit `j` = `expBit e j`), workspace and everything else clean. -/
def combineRawInput (e nx ny eBase : Nat) : Nat → Bool :=
  fun p => if eBase ≤ p ∧ p < eBase + (nx + ny) then expBit e (p - eBase) else false

/-- The partial weighted sum materialized after `n` fold steps. -/
def combinePSum (e nx d n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, if expBit e j then combineWeight nx d j else 0

/-- `combineExp` truncated to its first `n` steps (the induction handle). -/
def combineExpUpto (M rBase nx ny d eBase n : Nat) : Gate :=
  (List.range n).foldl
    (fun G j => Gate.seq G (sqir_conditionalAddConstGate M rBase (combineWeight nx d j) (eBase + j)))
    Gate.I

/-- `cuccaro_input_F` of a value `< 2^M` is clean off the workspace `[rBase, rBase+2M+1)`. -/
theorem combine_civ_off (M rBase v p : Nat) (hv : v < 2 ^ M)
    (hp : p < rBase ∨ rBase + 2 * M + 1 ≤ p) : cuccaro_input_F rBase false 0 v p = false := by
  rcases hp with h | h
  · unfold cuccaro_input_F; rw [if_pos h]
  · obtain ⟨k, rfl⟩ : ∃ k, p = rBase + k := ⟨p - rBase, by omega⟩
    rcases Nat.even_or_odd k with ⟨i, hki⟩ | ⟨i, hki⟩
    · have hpos : rBase + k = rBase + 2 * (i - 1) + 2 := by omega
      rw [hpos, cuccaro_input_F_at_a]; simp
    · have hpos : rBase + k = rBase + 2 * i + 1 := by omega
      have hiM : M ≤ i := by omega
      rw [hpos, cuccaro_input_F_at_b]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hiM))

/-- `cuccaro_input_F` of value `0` is the all-clean state. -/
theorem cuccaro_input_F_zero (rBase p : Nat) : cuccaro_input_F rBase false 0 0 p = false := by
  by_cases h : p < rBase
  · unfold cuccaro_input_F; rw [if_pos h]
  · obtain ⟨k, rfl⟩ : ∃ k, p = rBase + k := ⟨p - rBase, by omega⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0; simp only [Nat.add_zero]; exact cuccaro_input_F_at_c_in rBase false 0 0
    · rcases Nat.even_or_odd k with ⟨i, hki⟩ | ⟨i, hki⟩
      · have hp2 : rBase + k = rBase + 2 * (i - 1) + 2 := by omega
        rw [hp2, cuccaro_input_F_at_a]; simp
      · have hp2 : rBase + k = rBase + 2 * i + 1 := by omega
        rw [hp2, cuccaro_input_F_at_b]; simp

/-- **★ THE FOLD INVARIANT ★.**  After `n ≤ nx+ny` steps of `combineExp` on the clean raw-exponent input,
    the accumulator workspace holds `combinePSum n` (bit-for-bit `cuccaro_input_F`) and every qubit off
    the workspace is preserved (the `|x,y⟩` register untouched). -/
theorem combineExpUpto_correct (M rBase nx ny d e eBase : Nat) (hM : 1 ≤ M)
    (hlayout : eBase + (nx + ny) ≤ rBase) (hwrap : combinePSum e nx d (nx + ny) < 2 ^ M) :
    ∀ n, n ≤ nx + ny →
      (∀ p, rBase ≤ p → p < rBase + 2 * M + 1 →
          Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) (combineRawInput e nx ny eBase) p
            = cuccaro_input_F rBase false 0 (combinePSum e nx d n) p)
      ∧ (∀ p, (p < rBase ∨ rBase + 2 * M + 1 ≤ p) →
          Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) (combineRawInput e nx ny eBase) p
            = combineRawInput e nx ny eBase p) := by
  have hpSumlt : ∀ m, m ≤ nx + ny → combinePSum e nx d m < 2 ^ M := by
    intro m hm
    refine Nat.lt_of_le_of_lt ?_ hwrap
    unfold combinePSum
    exact Finset.sum_le_sum_of_subset (by intro x hx; rw [Finset.mem_range] at hx ⊢; omega)
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun p hlo hhi => ?_, fun p _ => ?_⟩
      · show Gate.applyNat Gate.I _ p = _
        rw [Gate.applyNat_I, show combinePSum e nx d 0 = 0 from by unfold combinePSum; simp,
            cuccaro_input_F_zero]
        unfold combineRawInput; rw [if_neg (by omega)]
      · show Gate.applyNat Gate.I _ p = _; rw [Gate.applyNat_I]
  | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hnlt : n < nx + ny := by omega
      have hsucc : combineExpUpto M rBase nx ny d eBase (n + 1)
          = Gate.seq (combineExpUpto M rBase nx ny d eBase n)
              (sqir_conditionalAddConstGate M rBase (combineWeight nx d n) (eBase + n)) := by
        unfold combineExpUpto; rw [List.range_succ, List.foldl_append]; rfl
      set Fn := Gate.applyNat (combineExpUpto M rBase nx ny d eBase n) (combineRawInput e nx ny eBase)
        with hFndef
      have hfd : ∀ i, i < M → eBase + n ≠ rBase + 2 * i + 2 := fun i _ => by omega
      have hflag_out : eBase + n < rBase ∨ rBase + 2 * M + 1 ≤ eBase + n := Or.inl (by omega)
      have hNcond : expBit e n = true → combineWeight nx d n < 2 ^ M := by
        intro he
        refine Nat.lt_of_le_of_lt ?_ hwrap
        rw [show combineWeight nx d n = if expBit e n then combineWeight nx d n else 0 from by rw [if_pos he]]
        unfold combinePSum
        exact Finset.single_le_sum (f := fun j => if expBit e j then combineWeight nx d j else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hnlt)
      set CWn := update (cuccaro_input_F rBase false 0 (combinePSum e nx d n)) (eBase + n) (expBit e n)
        with hCWndef
      set otherPos := ((List.range (nx + ny)).filter (fun j => decide (j ≠ n))).map (fun j => eBase + j)
        with hOPdef
      set valFn := (fun q => expBit e (q - eBase) : Nat → Bool) with hvaldef
      have hrecon : Fn = otherPos.foldr (fun q g => update g q (valFn q)) CWn := by
        funext p'
        by_cases hws : rBase ≤ p' ∧ p' < rBase + 2 * M + 1
        · have hnotmem : p' ∉ otherPos := by
            rw [hOPdef]; simp only [List.mem_map, List.mem_filter, List.mem_range]
            rintro ⟨j, ⟨hj, _⟩, hje⟩; omega
          rw [foldr_upd_nonmem otherPos valFn CWn p' hnotmem, hCWndef,
              update_neq _ (eBase + n) p' (expBit e n) (by omega), hFndef]
          exact ih1 p' hws.1 hws.2
        · push_neg at hws
          have hoff : p' < rBase ∨ rBase + 2 * M + 1 ≤ p' := by omega
          by_cases hmem : p' ∈ otherPos
          · rw [foldr_upd_mem otherPos valFn CWn p' hmem, ih2 p' hoff, hvaldef]
            have hin : eBase ≤ p' ∧ p' < eBase + (nx + ny) := by
              rw [hOPdef] at hmem; simp only [List.mem_map, List.mem_filter, List.mem_range] at hmem
              obtain ⟨j, ⟨hj, _⟩, hje⟩ := hmem; omega
            unfold combineRawInput; rw [if_pos hin]
          · rw [foldr_upd_nonmem otherPos valFn CWn p' hmem, ih2 p' hoff]
            by_cases hpe : p' = eBase + n
            · rw [hpe, hCWndef, update_eq]; unfold combineRawInput; rw [if_pos (by omega)]; congr 1; omega
            · rw [hCWndef, update_neq _ (eBase + n) p' (expBit e n) hpe,
                  combine_civ_off M rBase _ p' (hpSumlt n (by omega)) hoff]
              unfold combineRawInput
              rw [if_neg (by
                rintro ⟨_, hhi2⟩
                by_cases hjn : p' - eBase = n
                · exact hpe (by omega)
                · exact hmem (by
                    rw [hOPdef]; simp only [List.mem_map, List.mem_filter, List.mem_range]
                    exact ⟨p' - eBase, ⟨by omega, by simp [hjn]⟩, by omega⟩))]
      rw [hsucc]
      refine ⟨fun p hlo hhi => ?_, fun p hp => ?_⟩
      · rw [Gate.applyNat_seq, ← hFndef, hrecon,
            strip M rBase (combineWeight nx d n) (eBase + n) otherPos CWn valFn (by
              intro q hq; rw [hOPdef] at hq
              simp only [List.mem_map, List.mem_filter, List.mem_range] at hq
              obtain ⟨j, ⟨hj, hjn⟩, hje⟩ := hq
              exact ⟨Or.inl (by omega), by simp only [decide_eq_true_eq] at hjn; omega⟩)
              hfd p hlo hhi, hCWndef,
            step_workspace M rBase (combineWeight nx d n) (eBase + n) (combinePSum e nx d n) (expBit e n)
              hNcond hfd hflag_out p hlo hhi]
        congr 2
        rw [show (combinePSum e nx d n + if expBit e n then combineWeight nx d n else 0)
              = combinePSum e nx d (n + 1) from by unfold combinePSum; rw [Finset.sum_range_succ],
            Nat.mod_eq_of_lt (hpSumlt (n + 1) hn)]
      · rw [Gate.applyNat_seq, ← hFndef,
            sqir_conditionalAddConstGate_preserves_outside M rBase (combineWeight nx d n) (eBase + n) p Fn
              hfd hp]
        exact ih2 p hp

/-- **★ COMBINE-EXPONENT GATE CORRECTNESS ★.**  On the clean raw-exponent input `|x,y⟩`, the `combineExp`
    accumulator decodes to `combinedExp nx d e = x + d·y` — the EH combined exponent, faithful (not raw
    `e`, not `g^E`), under the modexp-width no-wrap `combinedExp < 2^M`. -/
theorem combineExp_correct (M rBase nx ny d e eBase : Nat) (hM : 1 ≤ M)
    (hlayout : eBase + (nx + ny) ≤ rBase) (he : e < 2 ^ (nx + ny))
    (hwrap : combinedExp nx d e < 2 ^ M) :
    cuccaro_target_val M rBase
        (Gate.applyNat (combineExp M rBase nx ny d eBase) (combineRawInput e nx ny eBase))
      = combinedExp nx d e := by
  have hpeq : combinePSum e nx d (nx + ny) = combinedExp nx d e :=
    combineWeight_sum_eq_combinedExp nx ny d e he
  have hwrap' : combinePSum e nx d (nx + ny) < 2 ^ M := by rw [hpeq]; exact hwrap
  have hcorr := (combineExpUpto_correct M rBase nx ny d e eBase hM hlayout hwrap' (nx + ny) (le_refl _)).1
  rw [show combineExp M rBase nx ny d eBase = combineExpUpto M rBase nx ny d eBase (nx + ny) from rfl,
      cuccaro_target_val_eq_sum_when_bits_match M rBase (combinePSum e nx d (nx + ny)) _ (fun i hi => by
        rw [hcorr (rBase + 2 * i + 1) (by omega) (by omega), cuccaro_input_F_at_b]),
      Nat.mod_eq_of_lt hwrap', hpeq]

/-! ## §5. Non-degenerate witness: `d ≠ 2^nx`, so the combined exponent `E ≠ e` genuinely. -/

/-- Witness `nx=1, d=3 ≠ 2^1, e=3` (`x=1, y=1`): the weighted sum lands `combinedExp = 4`, which
    differs from the raw exponent `e = 3` — the whole point of `combineExp`. -/
example : (∑ j ∈ Finset.range (1 + 1), if expBit 3 j then combineWeight 1 3 j else 0) = 4 := by decide

example : combinedExp 1 3 3 = 4 ∧ combinedExp 1 3 3 ≠ 3 ∧ (3 : Nat) ≠ 2 ^ 1 := by decide

/-- **Non-degenerate CIRCUIT witness.**  `nx=1, d=3 ≠ 2^1, e=3` (`x=1,y=1`), layout `eBase=10, rBase=20,
    M=4`: the `combineExp` accumulator decodes to the COMBINED exponent `4`, distinct from the raw
    exponent `e = 3` — the whole point (`applyNat` over the gate is too large for `decide`, so the
    circuit value is obtained from the proven `combineExp_correct`; `4 ≠ 3` is `by decide`). -/
example : cuccaro_target_val 4 20
    (Gate.applyNat (combineExp 4 20 1 1 3 10) (combineRawInput 3 1 1 10)) = 4 := by
  rw [combineExp_correct 4 20 1 1 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by decide)]; decide

#verify_clean combineWeight_sum_eq_combinedExp
#verify_clean combineExp_wellTyped
#verify_clean sqir_conditionalAddConstGate_commute_update_outside
#verify_clean combineExp_correct

end FormalRV.CFS

#verify_clean FormalRV.CFS.sum_lowbits
#verify_clean FormalRV.CFS.ite_bit_eq
#verify_clean FormalRV.CFS.sqir_prepareMaskedConstRead_commute_update_outside
#verify_clean FormalRV.CFS.step_workspace
#verify_clean FormalRV.CFS.strip
#verify_clean FormalRV.CFS.sqir_conditionalAddConstGate_preserves_outside
#verify_clean FormalRV.CFS.foldr_upd_nonmem
#verify_clean FormalRV.CFS.foldr_upd_mem
#verify_clean FormalRV.CFS.combine_civ_off
#verify_clean FormalRV.CFS.cuccaro_input_F_zero
#verify_clean FormalRV.CFS.combineExpUpto_correct
