/-
  FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect — Boolean correctness of the concrete EH oracle
  gate `ehOracleGate` (Milestone 1).  WORK IN PROGRESS, built bottom-up from VERIFIED Cuccaro lemmas.

  Strategy: the oracle's input has the control registers (`x`, `y`) set as flags plus a clean target
  block.  The per-gadget Cuccaro lemmas (`sqir_conditionalAddConstGate_target_decode`, etc.) are
  stated for the clean single-flag input `update (cuccaro_input_F q false 0 v) flagPos flag`.  We
  bridge the gap by COMMUTING each gadget past the *other* control-bit updates (they lie outside the
  gadget's workspace), reducing every step to the clean single-flag form.

  This file currently establishes the foundational "commute past a list of control updates" lemmas.
  The accumulation fold and the final in-range value computation build on these.

  ════════════════════════════════════════════════════════════════════════════════════════════════
  ⚠️  THIS "MILESTONE 1" AUDITS A NON-FAITHFUL STAND-IN.  DEVELOPMENT STOPPED.  (2026-06-27)
  ════════════════════════════════════════════════════════════════════════════════════════════════
  The subject `ehOracleGate` is NOT the physical Ekerå–Håstad oracle (see the full caveat in
  `EkeraHastadOracleGate.lean`): it computes the INTEGER `x − y·d` rather than the paper's modular
  exponentiation `gᵉ¹·y⁻ᵉ² mod N`, and it hardcodes the UNKNOWN discrete log `d` as gate constants
  (circular / non-physical).  Every lemma below is kernel-clean, but they prove facts about the WRONG
  object and do NOT discharge the EH "oracle → Born" obligation (i).

  STILL HONESTLY USEFUL: the GENERIC infrastructure here (`update_overlay_comm`, `addConst_commute_overlay`,
  and the per-gadget Cuccaro state-equalities) is about the Cuccaro adder and may transfer to other
  adder-based proofs.  But the conditional-gadget FOLD (`CG`, `cg_fold`, `foldl_accum_eq`,
  `range_testBit_pow_sum`) is specialized to the per-bit-controlled-add structure of the (non-faithful)
  `ehGadgets`; the real modexp uses windowed lookup-table additions, so that fold machinery does NOT
  transfer to the faithful path.  Retained for the record; not to be wired into the EH headline.
  ════════════════════════════════════════════════════════════════════════════════════════════════

  No `sorry`, no `native_decide`.
-/
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroControlledModularAddCorrectness
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect

open FormalRV.Framework
open FormalRV.BQAlgo

/-- Layer a list of bit-updates (control register contents) onto a base bit-function. -/
def overlay (L : List (Nat × Bool)) (f : Nat → Bool) : Nat → Bool :=
  L.foldr (fun pb g => update g pb.1 pb.2) f

@[simp] theorem overlay_nil (f : Nat → Bool) : overlay [] f = f := rfl

theorem overlay_cons (pb : Nat × Bool) (L : List (Nat × Bool)) (f : Nat → Bool) :
    overlay (pb :: L) f = update (overlay L f) pb.1 pb.2 := rfl

/-- **A conditional-add gadget commutes past a list of control-bit updates**, provided every update
sits outside the gadget's workspace `[q, q+2·bits+1)` and is not the flag qubit. -/
theorem condAdd_commute_overlay (bits q_start N flagPos : Nat) (L : List (Nat × Bool)) (f : Nat → Bool)
    (hL : ∀ pb ∈ L, (pb.1 < q_start ∨ q_start + 2 * bits + 1 ≤ pb.1) ∧ pb.1 ≠ flagPos) :
    Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos) (overlay L f)
      = overlay L (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos) f) := by
  induction L with
  | nil => rfl
  | cons pb rest ih =>
      rw [overlay_cons]
      rw [sqir_conditionalAddConstGate_commute_update_outside_fun bits q_start N flagPos pb.1 pb.2
            (overlay rest f) (hL pb (List.mem_cons_self ..)).1 (hL pb (List.mem_cons_self ..)).2]
      rw [ih (fun pb' hpb' => hL pb' (List.mem_cons_of_mem _ hpb'))]
      rw [overlay_cons]

/-- **A conditional-sub gadget commutes past a list of control-bit updates** (same as add). -/
theorem condSub_commute_overlay (bits q_start N flagPos : Nat) (L : List (Nat × Bool)) (f : Nat → Bool)
    (hL : ∀ pb ∈ L, (pb.1 < q_start ∨ q_start + 2 * bits + 1 ≤ pb.1) ∧ pb.1 ≠ flagPos) :
    Gate.applyNat (sqir_conditionalSubConstGate bits q_start N flagPos) (overlay L f)
      = overlay L (Gate.applyNat (sqir_conditionalSubConstGate bits q_start N flagPos) f) := by
  unfold sqir_conditionalSubConstGate
  exact condAdd_commute_overlay bits q_start (2 ^ bits - N) flagPos L f hL

/-! ## §2. Value → bits (the binary representation read off the block is unique) -/

/-- The `i`-th bit of the decoded target value is the target qubit `q+2i+1`. -/
theorem cuccaro_target_val_testBit (q_start : Nat) (f : Nat → Bool) :
    ∀ bits i, i < bits → (cuccaro_target_val bits q_start f).testBit i = f (q_start + 2 * i + 1) := by
  intro bits
  induction bits with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      have hVk : cuccaro_target_val k q_start f < 2 ^ k := cuccaro_target_val_lt k q_start f
      show (cuccaro_target_val k q_start f + (if f (q_start + 2 * k + 1) then 2 ^ k else 0)).testBit i
        = f (q_start + 2 * i + 1)
      rcases Nat.lt_or_ge i k with hik | hik
      · -- i < k : the high `2^k` term does not affect bit i
        have hmod : (cuccaro_target_val k q_start f
              + (if f (q_start + 2 * k + 1) then 2 ^ k else 0)) % 2 ^ k
            = cuccaro_target_val k q_start f := by
          rcases f (q_start + 2 * k + 1) <;> simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hVk]
        have h1 : (cuccaro_target_val k q_start f
              + (if f (q_start + 2 * k + 1) then 2 ^ k else 0)).testBit i
            = ((cuccaro_target_val k q_start f
              + (if f (q_start + 2 * k + 1) then 2 ^ k else 0)) % 2 ^ k).testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [hik]
        rw [h1, hmod, ih i hik]
      · have hik' : i = k := by omega
        subst hik'
        cases hb : f (q_start + 2 * i + 1) with
        | false => simp [hb, Nat.testBit_lt_two_pow hVk]
        | true =>
            simp only [hb, if_true]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hVk]
            rfl

/-- The `i`-th bit of the decoded read value is the read qubit `q+2i+2`. -/
theorem cuccaro_read_val_testBit (q_start : Nat) (f : Nat → Bool) :
    ∀ bits i, i < bits → (cuccaro_read_val bits q_start f).testBit i = f (q_start + 2 * i + 2) := by
  intro bits
  induction bits with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      have hVk : cuccaro_read_val k q_start f < 2 ^ k := cuccaro_read_val_lt k q_start f
      show (cuccaro_read_val k q_start f + (if f (q_start + 2 * k + 2) then 2 ^ k else 0)).testBit i
        = f (q_start + 2 * i + 2)
      rcases Nat.lt_or_ge i k with hik | hik
      · have hmod : (cuccaro_read_val k q_start f
              + (if f (q_start + 2 * k + 2) then 2 ^ k else 0)) % 2 ^ k
            = cuccaro_read_val k q_start f := by
          rcases f (q_start + 2 * k + 2) <;> simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hVk]
        have h1 : (cuccaro_read_val k q_start f
              + (if f (q_start + 2 * k + 2) then 2 ^ k else 0)).testBit i
            = ((cuccaro_read_val k q_start f
              + (if f (q_start + 2 * k + 2) then 2 ^ k else 0)) % 2 ^ k).testBit i := by
          rw [Nat.testBit_mod_two_pow]; simp [hik]
        rw [h1, hmod, ih i hik]
      · have hik' : i = k := by omega
        subst hik'
        cases hb : f (q_start + 2 * i + 2) with
        | false => simp [hb, Nat.testBit_lt_two_pow hVk]
        | true =>
            simp only [hb, if_true]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hVk]
            rfl

/-! ## §3. General-input adder value lemma -/

/-- The ripple carry depends only on the carry-in and the block bits, so it is congruent under any
two states agreeing there. -/
theorem cuccaro_carry_congr (f f' : Nat → Bool) (q_start : Nat) :
    ∀ k, f q_start = f' q_start →
      (∀ j, j < k → f (q_start + 2 * j + 1) = f' (q_start + 2 * j + 1)) →
      (∀ j, j < k → f (q_start + 2 * j + 2) = f' (q_start + 2 * j + 2)) →
      cuccaro_carry f q_start k = cuccaro_carry f' q_start k := by
  intro k
  induction k with
  | zero => intro hq _ _; exact hq
  | succ n ih =>
      intro hq hb ha
      show Boolean.majority (cuccaro_carry f q_start n) (f (q_start + 2 * n + 1)) (f (q_start + 2 * n + 2))
        = Boolean.majority (cuccaro_carry f' q_start n) (f' (q_start + 2 * n + 1)) (f' (q_start + 2 * n + 2))
      rw [ih hq (fun j hj => hb j (by omega)) (fun j hj => ha j (by omega)),
          hb n (by omega), ha n (by omega)]

/-- **★ General-input adder value lemma. ★**  For ANY state `g`, the Cuccaro adder leaves the target
register holding `(target + read + carry-in) mod 2^bits`.  (The existing value lemmas are only for
`cuccaro_input_F`-shaped inputs; this lifts to arbitrary `g` via value→bits + carry congruence.) -/
theorem adder_target_val_general (bits q_start : Nat) (g : Nat → Bool) :
    cuccaro_target_val bits q_start (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g)
      = (cuccaro_target_val bits q_start g + cuccaro_read_val bits q_start g
          + (g q_start).toNat) % 2 ^ bits := by
  have hR : cuccaro_read_val bits q_start g < 2 ^ bits := cuccaro_read_val_lt bits q_start g
  have hV : cuccaro_target_val bits q_start g < 2 ^ bits := cuccaro_target_val_lt bits q_start g
  set R := cuccaro_read_val bits q_start g
  set V := cuccaro_target_val bits q_start g
  set cif := cuccaro_input_F q_start (g q_start) R V with hcifdef
  have hcif : cuccaro_target_val bits q_start (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) cif)
      = (R + V + (g q_start).toNat) % 2 ^ bits :=
    cuccaro_n_bit_adder_full_target_decode_carry bits q_start R V (g q_start) hR hV
  apply cuccaro_target_val_eq_sum_when_bits_match bits q_start (V + R + (g q_start).toNat) _
  intro i hi
  have hbit : Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) g (q_start + 2 * i + 1)
            = Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) cif (q_start + 2 * i + 1) := by
    rw [cuccaro_n_bit_adder_full_sum_bit bits q_start g i hi,
        cuccaro_n_bit_adder_full_sum_bit bits q_start cif i hi]
    have hcarry : cuccaro_carry g q_start i = cuccaro_carry cif q_start i := by
      apply cuccaro_carry_congr g cif q_start i
      · rw [hcifdef, cuccaro_input_F_at_c_in]
      · intro j hj; rw [hcifdef, cuccaro_input_F_at_b]
        exact (cuccaro_target_val_testBit q_start g bits j (by omega)).symm
      · intro j hj; rw [hcifdef, cuccaro_input_F_at_a]
        exact (cuccaro_read_val_testBit q_start g bits j (by omega)).symm
    rw [hcarry]
    congr 1
    · congr 1
      rw [hcifdef, cuccaro_input_F_at_b]; exact (cuccaro_target_val_testBit q_start g bits i hi).symm
    · rw [hcifdef, cuccaro_input_F_at_a]; exact (cuccaro_read_val_testBit q_start g bits i hi).symm
  rw [hbit, ← cuccaro_target_val_testBit q_start
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start) cif) bits i hi, hcif,
      Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  congr 1
  omega

/-! ## §5. Per-gadget FULL state equality (M1 layer 1).

`adder_target_val_general` etc. give the decoded VALUE; for the multi-gadget fold we need the FULL
funbool result so each step lands back in the canonical `cuccaro_input_F` form.  Assembled from the
existing decode / preservation / flag laws — no new arithmetic. -/

/-- **A conditional add-const gadget maps the encoded block to the encoded block, every qubit.**
On `update (cuccaro_input_F q_start false 0 x) flagPos flag` (target `x`, read `0`, carry `false`,
flag at `flagPos` outside the workspace) the gadget yields the identical encoding with target value
`(x + if flag then N else 0) % 2^bits`.  Reuses `..._target_decode`, `..._read_decode`,
`..._carry_in_restored`, `..._flag_preserved`, `..._preserves_outside`, and the value↔bit laws. -/
theorem condAdd_input_F_state_eq (bits q_start N x flagPos : Nat) (flag : Bool)
    (hbits : 1 ≤ bits) (hN : N < 2 ^ bits) (hx : x < 2 ^ bits)
    (h_flag_distinct : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos) :
    Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos)
        (update (cuccaro_input_F q_start false 0 x) flagPos flag)
      = update (cuccaro_input_F q_start false 0 ((x + if flag then N else 0) % 2 ^ bits)) flagPos flag := by
  have h2 : (0 : ℕ) < 2 ^ bits := Nat.two_pow_pos bits
  set V' := (x + if flag then N else 0) % 2 ^ bits with hV'
  have hV'lt : V' < 2 ^ bits := Nat.mod_lt _ h2
  -- the decoded outputs of the gadget (value form)
  have hTgt : cuccaro_target_val bits q_start
      (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos)
        (update (cuccaro_input_F q_start false 0 x) flagPos flag)) = V' :=
    sqir_conditionalAddConstGate_target_decode bits q_start N x flagPos flag hbits hN hx
      h_flag_distinct hflag_out
  have hRd : cuccaro_read_val bits q_start
      (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos)
        (update (cuccaro_input_F q_start false 0 x) flagPos flag)) = 0 :=
    sqir_conditionalAddConstGate_read_decode bits q_start N x flagPos flag hbits hN hx
      h_flag_distinct hflag_out
  funext q
  by_cases hqf : q = flagPos
  · rw [hqf, sqir_conditionalAddConstGate_flag_preserved bits q_start N x flagPos flag h_flag_distinct
          hflag_out, update_eq]
  · rw [update_neq _ _ _ _ hqf]
    by_cases hin : q_start ≤ q ∧ q < q_start + 2 * bits + 1
    · obtain ⟨hge, hlt⟩ := hin
      rcases Nat.even_or_odd (q - q_start) with ⟨k, hk⟩ | ⟨k, hk⟩
      · -- q - q_start = 2k : carry (k=0) or read bit (k≥1)
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · -- q = q_start : carry-in
          have hqeq : q = q_start := by omega
          rw [hqeq, sqir_conditionalAddConstGate_carry_in_restored bits q_start N x flagPos flag hbits hN
                hx h_flag_distinct hflag_out, cuccaro_input_F_at_c_in]
        · -- read bit i = k-1 : decoded read value is 0
          have hi : k - 1 < bits := by omega
          have hqeq : q = q_start + 2 * (k - 1) + 2 := by omega
          subst hqeq
          rw [cuccaro_input_F_at_a, Nat.zero_testBit,
              (cuccaro_read_val_testBit q_start
                (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos)
                  (update (cuccaro_input_F q_start false 0 x) flagPos flag)) bits (k - 1) hi).symm,
              hRd, Nat.zero_testBit]
      · -- q - q_start = 2k+1 : target bit i = k : decoded target value is V'
        have hi : k < bits := by omega
        have hqeq : q = q_start + 2 * k + 1 := by omega
        subst hqeq
        rw [cuccaro_input_F_at_b, ← hTgt]
        exact (cuccaro_target_val_testBit q_start
          (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos)
            (update (cuccaro_input_F q_start false 0 x) flagPos flag)) bits k hi).symm
    · -- outside the workspace : gadget preserves, and both encodings are false there
      have hout : q < q_start ∨ q_start + 2 * bits + 1 ≤ q := by omega
      have hdist : ∀ i, i < bits → q ≠ q_start + 2 * i + 2 := by
        intro i hi; rcases hout with h | h <;> omega
      rw [sqir_conditionalAddConstGate_preserves_outside bits q_start N flagPos q
            (update (cuccaro_input_F q_start false 0 x) flagPos flag) hdist hout,
          update_neq _ _ _ _ hqf,
          cuccaro_input_F_at_outside_eq_false q_start bits x q hout hx,
          cuccaro_input_F_at_outside_eq_false q_start bits V' q hout hV'lt]

/-- **A conditional sub-const gadget maps the encoded block to the encoded block, every qubit.**
Corollary of `condAdd_input_F_state_eq` via `sqir_conditionalSubConstGate = condAdd (2^bits - N)`
(two's complement).  Requires `0 < N` so the complement is `< 2^bits`. -/
theorem condSub_input_F_state_eq (bits q_start N x flagPos : Nat) (flag : Bool)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N < 2 ^ bits) (hx : x < 2 ^ bits)
    (h_flag_distinct : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos) :
    Gate.applyNat (sqir_conditionalSubConstGate bits q_start N flagPos)
        (update (cuccaro_input_F q_start false 0 x) flagPos flag)
      = update (cuccaro_input_F q_start false 0
          ((x + if flag then 2 ^ bits - N else 0) % 2 ^ bits)) flagPos flag := by
  unfold sqir_conditionalSubConstGate
  exact condAdd_input_F_state_eq bits q_start (2 ^ bits - N) x flagPos flag hbits
    (Nat.sub_lt (Nat.two_pow_pos bits) hN_pos) hx h_flag_distinct hflag_out

/-! ## §5b. Overlay extraction + per-gadget overlay step (M1 step 2).

The fold below keeps the state as `update (overlay L (cuccaro_input_F …)) flagPos flagVal` (current
control on top, the OTHER controls in `L`).  These lemmas move the gadget past `L` and update the
encoded value, reusing `condAdd_commute_overlay` / the per-gadget state-eq. -/

/-- **An update at `p` commutes past an overlay of controls not touching `p`.** -/
theorem update_overlay_comm (p : Nat) (b : Bool) (L : List (Nat × Bool)) (f : Nat → Bool)
    (hp : ∀ pb ∈ L, pb.1 ≠ p) :
    update (overlay L f) p b = overlay L (update f p b) := by
  induction L with
  | nil => rfl
  | cons pb rest ih =>
      rw [overlay_cons, overlay_cons,
          update_comm (overlay rest f) pb.1 p pb.2 b (hp pb (List.mem_cons_self ..)),
          ih (fun pb' hpb' => hp pb' (List.mem_cons_of_mem _ hpb'))]

/-- **Per-gadget overlay step (add).**  With the current control bit on top (`flagPos`/`flagVal`) and
the other controls in `L` (outside the workspace, distinct from `flagPos`), the conditional add-const
gadget updates the encoded target value to `(V + if flagVal then c else 0) % 2^bits` and leaves every
control untouched. -/
theorem condAdd_overlay_step (bits q_start c V flagPos : Nat) (flagVal : Bool) (L : List (Nat × Bool))
    (hbits : 1 ≤ bits) (hc : c < 2 ^ bits) (hV : V < 2 ^ bits)
    (h_flag_distinct : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos)
    (hL : ∀ pb ∈ L, (pb.1 < q_start ∨ q_start + 2 * bits + 1 ≤ pb.1) ∧ pb.1 ≠ flagPos) :
    Gate.applyNat (sqir_conditionalAddConstGate bits q_start c flagPos)
        (update (overlay L (cuccaro_input_F q_start false 0 V)) flagPos flagVal)
      = update (overlay L (cuccaro_input_F q_start false 0
          ((V + if flagVal then c else 0) % 2 ^ bits))) flagPos flagVal := by
  rw [update_overlay_comm flagPos flagVal L (cuccaro_input_F q_start false 0 V)
        (fun pb hpb => (hL pb hpb).2),
      condAdd_commute_overlay bits q_start c flagPos L
        (update (cuccaro_input_F q_start false 0 V) flagPos flagVal) hL,
      condAdd_input_F_state_eq bits q_start c V flagPos flagVal hbits hc hV h_flag_distinct hflag_out,
      ← update_overlay_comm flagPos flagVal L
        (cuccaro_input_F q_start false 0 ((V + if flagVal then c else 0) % 2 ^ bits))
        (fun pb hpb => (hL pb hpb).2)]

/-- **Per-gadget overlay step (sub).**  As `condAdd_overlay_step`, for the conditional sub-const
gadget (needs `0 < c`). -/
theorem condSub_overlay_step (bits q_start c V flagPos : Nat) (flagVal : Bool) (L : List (Nat × Bool))
    (hbits : 1 ≤ bits) (hc_pos : 0 < c) (hc : c < 2 ^ bits) (hV : V < 2 ^ bits)
    (h_flag_distinct : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2)
    (hflag_out : flagPos < q_start ∨ q_start + 2 * bits + 1 ≤ flagPos)
    (hL : ∀ pb ∈ L, (pb.1 < q_start ∨ q_start + 2 * bits + 1 ≤ pb.1) ∧ pb.1 ≠ flagPos) :
    Gate.applyNat (sqir_conditionalSubConstGate bits q_start c flagPos)
        (update (overlay L (cuccaro_input_F q_start false 0 V)) flagPos flagVal)
      = update (overlay L (cuccaro_input_F q_start false 0
          ((V + if flagVal then 2 ^ bits - c else 0) % 2 ^ bits))) flagPos flagVal := by
  rw [update_overlay_comm flagPos flagVal L (cuccaro_input_F q_start false 0 V)
        (fun pb hpb => (hL pb hpb).2),
      condSub_commute_overlay bits q_start c flagPos L
        (update (cuccaro_input_F q_start false 0 V) flagPos flagVal) hL,
      condSub_input_F_state_eq bits q_start c V flagPos flagVal hbits hc_pos hc hV h_flag_distinct
        hflag_out,
      ← update_overlay_comm flagPos flagVal L
        (cuccaro_input_F q_start false 0 ((V + if flagVal then 2 ^ bits - c else 0) % 2 ^ bits))
        (fun pb hpb => (hL pb hpb).2)]

/-! ## §6a. Binary decomposition: the LSB-first `testBit` sum recovers the value. -/

/-- **`Σ_{i<n} (if x.testBit i then 2^i) = x` for `x < 2^n`.**  Reuses `cuccaro_target_val` (which IS
that recursive sum) + `cuccaro_target_val_input` (the decode), avoiding bespoke bit arithmetic. -/
theorem range_testBit_pow_sum (n x : Nat) (hx : x < 2 ^ n) :
    ((List.range n).map (fun i => if x.testBit i then 2 ^ i else 0)).sum = x := by
  have bridge : ∀ k, ((List.range k).map (fun i => if x.testBit i then 2 ^ i else 0)).sum
      = cuccaro_target_val k 0 (cuccaro_input_F 0 false 0 x) := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        show cuccaro_target_val j 0 (cuccaro_input_F 0 false 0 x) + (if x.testBit j then 2 ^ j else 0)
          = cuccaro_target_val j 0 (cuccaro_input_F 0 false 0 x)
            + (if cuccaro_input_F 0 false 0 x (0 + 2 * j + 1) then 2 ^ j else 0)
        rw [cuccaro_input_F_at_b]
  rw [bridge n, cuccaro_target_val_input n 0 0 x false hx]

/-! ## §6. Offset (uncontrolled add-const) full state equality (M1 step 1). -/

/-- **The uncontrolled offset add-const gadget maps the encoded block to the encoded block.**
`applyNat (cuccaro_addConstGate bits q_start c) (cuccaro_input_F q_start false 0 x)
   = cuccaro_input_F q_start false 0 ((x + c) % 2^bits)` — every qubit.  Reuses the direct bit laws
`cuccaro_addConstGate_{target_bit,read_bit,carry_in_bit,preserves_outside_workspace_at}`. -/
theorem cuccaro_addConstGate_input_F_state_eq (bits q_start c x : Nat)
    (hc : c < 2 ^ bits) (hx : x < 2 ^ bits) :
    Gate.applyNat (cuccaro_addConstGate bits q_start c) (cuccaro_input_F q_start false 0 x)
      = cuccaro_input_F q_start false 0 ((x + c) % 2 ^ bits) := by
  have h2 : (0 : ℕ) < 2 ^ bits := Nat.two_pow_pos bits
  set V' := (x + c) % 2 ^ bits with hV'
  have hV'lt : V' < 2 ^ bits := Nat.mod_lt _ h2
  funext q
  by_cases hin : q_start ≤ q ∧ q < q_start + 2 * bits + 1
  · obtain ⟨hge, hlt⟩ := hin
    rcases Nat.even_or_odd (q - q_start) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hqeq : q = q_start := by omega
        rw [hqeq, cuccaro_addConstGate_carry_in_bit bits q_start c x, cuccaro_input_F_at_c_in]
      · have hi : k - 1 < bits := by omega
        have hqeq : q = q_start + 2 * (k - 1) + 2 := by omega
        rw [hqeq, cuccaro_addConstGate_read_bit bits q_start c x (k - 1) hi,
            cuccaro_input_F_at_a, Nat.zero_testBit]
    · have hi : k < bits := by omega
      have hqeq : q = q_start + 2 * k + 1 := by omega
      rw [hqeq, cuccaro_addConstGate_target_bit bits q_start c x k hi hc,
          cuccaro_input_F_at_b, hV', Nat.testBit_mod_two_pow]
      simp [hi]
  · have hout : q < q_start ∨ q_start + 2 * bits + 1 ≤ q := by omega
    rw [cuccaro_addConstGate_preserves_outside_workspace_at bits q_start c q
          (cuccaro_input_F q_start false 0 x) hout,
        cuccaro_input_F_at_outside_eq_false q_start bits x q hout hx,
        cuccaro_input_F_at_outside_eq_false q_start bits V' q hout hV'lt]

/-! ## §6b. Offset commutes past the controls; accumulator = mod of the addend sum. -/

/-- **The uncontrolled offset gadget commutes past an overlay of controls outside the workspace.** -/
theorem addConst_commute_overlay (bits q_start c : Nat) (L : List (Nat × Bool)) (f : Nat → Bool)
    (hL : ∀ pb ∈ L, pb.1 < q_start ∨ q_start + 2 * bits + 1 ≤ pb.1) :
    Gate.applyNat (cuccaro_addConstGate bits q_start c) (overlay L f)
      = overlay L (Gate.applyNat (cuccaro_addConstGate bits q_start c) f) := by
  induction L with
  | nil => rfl
  | cons pb rest ih =>
      rw [overlay_cons,
          cuccaro_addConstGate_commute_update_outside_workspace bits q_start c pb.1 pb.2
            (overlay rest f) (hL pb (List.mem_cons_self ..)),
          ih (fun pb' hpb' => hL pb' (List.mem_cons_of_mem _ hpb')), overlay_cons]

/-! ## §7. The conditional-gadget fold (M1 step 3).

A spec list `specs : List CG` abstracts the controlled add/sub gadgets; `cg_fold` proves that running
the whole `foldr seq I` over `specs.map gate` on `overlay (specs.map ctrl) (cuccaro_input_F … V0)`
accumulates the encoded value to `specs.foldl accum V0`, every control preserved. -/

/-- A conditional add/sub gadget spec: control position, control value, constant, add-vs-sub. -/
structure CG where
  pos : Nat
  val : Bool
  c : Nat
  isSub : Bool

/-- The gate realizing a spec (controlled add or controlled sub at `pos`). -/
def CG.gate (q_start width : Nat) (s : CG) : Gate :=
  if s.isSub then sqir_conditionalSubConstGate width q_start s.c s.pos
  else sqir_conditionalAddConstGate width q_start s.c s.pos

/-- The control-bit update a spec contributes to the overlay. -/
def CG.ctrl (s : CG) : Nat × Bool := (s.pos, s.val)

/-- The (mod-`2^width`) value the spec adds when its control fires (sub = add of complement). -/
def CG.addend (width : Nat) (s : CG) : Nat := if s.isSub then 2 ^ width - s.c else s.c

/-- Accumulator update for one spec. -/
def CG.accum (width : Nat) (V : Nat) (s : CG) : Nat :=
  (V + if s.val then CG.addend width s else 0) % 2 ^ width

/-- **The accumulator after the fold is the offset plus the (mod) sum of fired addends.** -/
theorem foldl_accum_eq (width : Nat) (specs : List CG) (V0 : Nat) (hV0 : V0 < 2 ^ width) :
    specs.foldl (CG.accum width) V0
      = (V0 + (specs.map (fun s => if s.val then CG.addend width s else 0)).sum) % 2 ^ width := by
  induction specs generalizing V0 with
  | nil => simp [Nat.mod_eq_of_lt hV0]
  | cons s rest ih =>
      have hV1 : CG.accum width V0 s < 2 ^ width := Nat.mod_lt _ (Nat.two_pow_pos width)
      rw [List.foldl_cons, ih (CG.accum width V0 s) hV1]
      simp only [List.map_cons, List.sum_cons]
      unfold CG.accum
      rw [Nat.mod_add_mod, Nat.add_assoc]

/-- **The whole gadget fold commutes past an update at a position outside every workspace and
distinct from every control.** -/
theorem cg_fold_commute_update (q_start width : Nat) (specs : List CG) (p : Nat) (v : Bool)
    (f : Nat → Bool)
    (hp : ∀ s ∈ specs, (p < q_start ∨ q_start + 2 * width + 1 ≤ p) ∧ p ≠ s.pos) :
    Gate.applyNat (List.foldr Gate.seq Gate.I (specs.map (CG.gate q_start width))) (update f p v)
      = update (Gate.applyNat (List.foldr Gate.seq Gate.I (specs.map (CG.gate q_start width))) f) p v := by
  induction specs generalizing f with
  | nil => simp [Gate.applyNat_I]
  | cons s rest ih =>
      simp only [List.map_cons, List.foldr_cons, Gate.applyNat_seq]
      have hs := hp s (List.mem_cons_self ..)
      have hstep : Gate.applyNat (CG.gate q_start width s) (update f p v)
          = update (Gate.applyNat (CG.gate q_start width s) f) p v := by
        have hLsingle : ∀ pb ∈ [(p, v)],
            (pb.1 < q_start ∨ q_start + 2 * width + 1 ≤ pb.1) ∧ pb.1 ≠ s.pos := by
          intro pb hpb; rw [List.mem_singleton] at hpb; subst hpb; exact hs
        unfold CG.gate
        by_cases hsub : s.isSub
        · simp only [hsub, if_true]
          simpa [overlay_cons, overlay_nil] using
            condSub_commute_overlay width q_start s.c s.pos [(p, v)] f hLsingle
        · simp only [hsub, if_false]
          simpa [overlay_cons, overlay_nil] using
            condAdd_commute_overlay width q_start s.c s.pos [(p, v)] f hLsingle
      rw [hstep, ih (Gate.applyNat (CG.gate q_start width s) f)
            (fun s' hs' => hp s' (List.mem_cons_of_mem _ hs'))]

/-- **★ The conditional-gadget fold accumulates the encoded value.** ★  Running the full controlled
add/sub gadget list on the overlaid encoded block updates the target value to `specs.foldl accum V0`
and preserves every control. -/
theorem cg_fold (q_start width : Nat) (specs : List CG) (V0 : Nat)
    (hw : 1 ≤ width) (hV0 : V0 < 2 ^ width)
    (hvalid : ∀ s ∈ specs, (s.pos < q_start ∨ q_start + 2 * width + 1 ≤ s.pos)
        ∧ (∀ i, i < width → s.pos ≠ q_start + 2 * i + 2) ∧ 0 < s.c ∧ s.c < 2 ^ width)
    (hdistinct : List.Pairwise (fun s s' : CG => s.pos ≠ s'.pos) specs) :
    Gate.applyNat (List.foldr Gate.seq Gate.I (specs.map (CG.gate q_start width)))
        (overlay (specs.map CG.ctrl) (cuccaro_input_F q_start false 0 V0))
      = overlay (specs.map CG.ctrl)
          (cuccaro_input_F q_start false 0 (specs.foldl (CG.accum width) V0)) := by
  induction specs generalizing V0 with
  | nil => simp [Gate.applyNat_I]
  | cons s rest ih =>
      have hs := hvalid s (List.mem_cons_self ..)
      have hpw := List.pairwise_cons.mp hdistinct
      -- the OTHER controls (rest) sit outside the workspace and are distinct from s.pos
      have hL : ∀ pb ∈ rest.map CG.ctrl,
          (pb.1 < q_start ∨ q_start + 2 * width + 1 ≤ pb.1) ∧ pb.1 ≠ s.pos := by
        intro pb hpb
        rw [List.mem_map] at hpb
        obtain ⟨s', hs'mem, hs'eq⟩ := hpb
        subst hs'eq
        exact ⟨(hvalid s' (List.mem_cons_of_mem _ hs'mem)).1, (hpw.1 s' hs'mem).symm⟩
      -- s.pos sits outside every rest workspace and is distinct from every rest control
      have hP : ∀ s' ∈ rest, (s.pos < q_start ∨ q_start + 2 * width + 1 ≤ s.pos) ∧ s.pos ≠ s'.pos :=
        fun s' hs' => ⟨hs.1, hpw.1 s' hs'⟩
      have hV1 : CG.accum width V0 s < 2 ^ width := Nat.mod_lt _ (Nat.two_pow_pos width)
      simp only [List.map_cons, List.foldr_cons, Gate.applyNat_seq, List.foldl_cons, overlay_cons,
        CG.ctrl]
      -- apply the head gadget via the per-gadget overlay step
      have hhead : Gate.applyNat (CG.gate q_start width s)
            (update (overlay (rest.map CG.ctrl) (cuccaro_input_F q_start false 0 V0)) s.pos s.val)
          = update (overlay (rest.map CG.ctrl)
              (cuccaro_input_F q_start false 0 (CG.accum width V0 s))) s.pos s.val := by
        unfold CG.gate CG.accum CG.addend
        by_cases hsub : s.isSub
        · simp only [hsub, if_true]
          exact condSub_overlay_step width q_start s.c V0 s.pos s.val (rest.map CG.ctrl) hw hs.2.2.1
            hs.2.2.2 hV0 hs.2.1 hs.1 hL
        · simp only [hsub, if_false]
          exact condAdd_overlay_step width q_start s.c V0 s.pos s.val (rest.map CG.ctrl) hw
            hs.2.2.2 hV0 hs.2.1 hs.1 hL
      rw [hhead, cg_fold_commute_update q_start width rest s.pos s.val
            (overlay (rest.map CG.ctrl) (cuccaro_input_F q_start false 0 (CG.accum width V0 s))) hP,
          ih (CG.accum width V0 s) hV1 (fun s' hs' => hvalid s' (List.mem_cons_of_mem _ hs')) hpw.2]

end FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect

#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.condAdd_commute_overlay
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.condSub_commute_overlay
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.cuccaro_target_val_testBit
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.cuccaro_read_val_testBit
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.adder_target_val_general
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.condAdd_input_F_state_eq
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.condSub_input_F_state_eq
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.cuccaro_addConstGate_input_F_state_eq
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.update_overlay_comm
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.condAdd_overlay_step
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.condSub_overlay_step
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.cg_fold_commute_update
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.cg_fold
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.addConst_commute_overlay
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.foldl_accum_eq
#verify_clean FormalRV.Audit.Gidney2025.EkeraHastadOracleCorrect.range_testBit_pow_sum
