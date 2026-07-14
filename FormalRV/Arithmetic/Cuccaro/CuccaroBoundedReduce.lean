/-
  FormalRV.Arithmetic.Cuccaro.CuccaroBoundedReduce -- the CONCRETE bounded
  conditional-subtract reduce gate `cuccaroBoundedReduceGate` (shared arithmetic
  layer), assembled by REUSE from the verified Cuccaro compare / conditional-sub
  pieces (NO new compare/subtract gate).

  ## The gate

  `cuccaroBoundedReduceGate bits q_start M flagPos`
    := compare(M) ; conditionalSub(M) ; compare(M)   (all at `q_start`, flag at `flagPos`)

  with `compare := sqir_style_compareConst_candidate` (the CLEAN comparator:
  prepare ; MAJ ; CX-to-flag ; MAJ-inv ; unprepare) and
  `conditionalSub := sqir_conditionalSubConstGate` (subtract `M` under the flag).
  The third `compare(M)` is the flag-uncompute RERUN.

  ## What is PROVEN here (the VALUE closes)

  `cuccaroBoundedReduceGate_target_decode`: on the clean single-flag input
  `update (cuccaro_input_F q_start false 0 acc) flagPos false` with `acc < 2 M`
  and `0 < M <= 2^bits`, the decoded target register holds

      acc % M   =   if M <= acc then acc - M else acc

  -- exactly the bounded (one-subtract, DIVMOD-FREE) modular reduction.  Proof:
  the clean comparator sets the flag to `decide (M <= acc)` while RESTORING the
  target register to `acc` (workspace_restored), the conditional-sub subtracts `M`
  iff the flag fires (`sqir_conditionalSubConstGate_target_decode`), and the
  arithmetic `(acc + (2^bits - M)) % 2^bits = acc - M` for `M <= acc < 2^bits`
  collapses to `acc % M`.

  ## The PROVEN OBSTRUCTION (why the flag-uncompute CANNOT clean the flag)

  `cuccaroBoundedReduceGate_flag_value`: after the WHOLE gate the flag ancilla at
  `flagPos` reads `decide (M <= acc)` -- it is NOT restored to its input value
  `false` whenever `M <= acc` (i.e. whenever a subtract actually happened).  The
  rerun comparator sees the ALREADY-REDUCED target `acc % M < M`, so it XORs
  `decide (M <= acc % M) = false` into the flag and leaves it UNCHANGED (still
  dirty), it does NOT uncompute it.

  This is not a proof gap: `boundedReduce_flag_not_recoverable` PROVES that the
  borrow flag `decide (M <= acc)` is NOT a function of the reduced value `acc % M`
  alone (`acc = 0` and `acc = M` both reduce to `0` but carry flags `false`/`true`),
  so NO gate reading only the reduced register can uncompute the flag.  Cleaning it
  requires extra retained information (the pre-reduce value / addend), i.e. an
  external mechanism -- exactly the documented exact-budget modular-reduction
  blocker (`CuccaroModReduce.lean`).

  ## Consequence for `ModReduceContract`

  `ModReduceContract` (WindowedModularGrayFold.lean) demands the reduce gate
  re-establish the FULL `StepInv`, which includes frame cleanliness at every
  position OUTSIDE the adder block -- in particular the external flag qubit must
  return to `false`.  Because this gate leaves the flag `= decide (M <= acc)`
  (dirty on the `M <= acc` branch, which IS reachable at `s = t = M-1`),
  `ModReduceContract` is NOT dischargeable by `cuccaroBoundedReduceGate` alone; the
  VALUE half closes here, the flag-clean half is the proven obstruction.

  This file is ASCII apart from the single core-Lean anonymous-constructor pattern
  `<k, hk>` in one `rcases` (unavoidable syntax, not gratuitous Unicode); the CFS
  deliverable file and the shared fold file are strictly pure ASCII.  No
  sorry/admit/axiom/native_decide.
-/
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroControlledModularAddCorrectness
import FormalRV.Arithmetic.Adder.Cuccaro
import FormalRV.Verifier.ProofGate

namespace FormalRV.BQAlgo

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## Section 1. The concrete bounded-reduce gate (REUSE, no new gate). -/

/-- **The concrete bounded conditional-subtract reduce gate.**
    `compare(M) ; conditionalSub(M) ; compare(M)` at workspace base `q_start`,
    flag at `flagPos` (outside the workspace).  Reuses the verified clean
    comparator `sqir_style_compareConst_candidate` and conditional subtract
    `sqir_conditionalSubConstGate` -- NO new compare/subtract gate is written. -/
def cuccaroBoundedReduceGate (bits q_start M flagPos : Nat) : Gate :=
  seq (sqir_style_compareConst_candidate bits q_start M flagPos)
      (seq (sqir_conditionalSubConstGate bits q_start M flagPos)
           (sqir_style_compareConst_candidate bits q_start M flagPos))

/-! ## Section 2. The clean comparator, on a GENERAL value, as a state equality.

  Reuses the three shared comparator laws (`_flag_general`,
  `_workspace_restored_at_general`, `_preserves_outside`) to package the whole
  clean comparator on `update (cuccaro_input_F q_start false 0 x) flagPos false`
  (any `x < 2^bits`) as `update (cuccaro_input_F q_start false 0 x) flagPos
  (decide (M <= x))` -- target/read/carry restored, flag XOR'd. -/

/-- **Clean comparator state-equality on a general value `x < 2^bits`.**  The
    comparator restores the whole workspace to the input encoding and leaves the
    flag holding `decide (M <= x)`.  (General-`x` analogue of
    `sqir_dirty_modadd_after_compare_state_eq_general`, which needs `x = a + c`
    with `a,c < M`; here `x` is unconstrained below `2^bits`.) -/
theorem compareConst_general_value_state_eq
    (bits q_start M x flagPos : Nat)
    (hM_pos : 0 < M) (hM : M <= 2 ^ bits) (hx : x < 2 ^ bits)
    (hflag_out : Or (flagPos < q_start) (q_start + 2 * bits + 1 <= flagPos)) :
    Gate.applyNat (sqir_style_compareConst_candidate bits q_start M flagPos)
        (update (cuccaro_input_F q_start false 0 x) flagPos false)
      = update (cuccaro_input_F q_start false 0 x) flagPos (decide (M <= x)) := by
  have h_input_at_flagPos : cuccaro_input_F q_start false 0 x flagPos = false :=
    cuccaro_input_F_at_outside_eq_false q_start bits x flagPos hflag_out hx
  have h_input_eq : update (cuccaro_input_F q_start false 0 x) flagPos false
                  = cuccaro_input_F q_start false 0 x := by
    funext q
    by_cases hq : q = flagPos
    . rw [hq, update_eq]; exact h_input_at_flagPos.symm
    . rw [update_neq _ _ _ _ hq]
  rw [h_input_eq]
  funext q
  by_cases hq : q = flagPos
  . rw [hq, update_eq]
    exact sqir_style_compareConst_candidate_flag_general bits q_start M x flagPos
      hM_pos hM hx hflag_out
  . rw [update_neq _ _ _ _ hq]
    by_cases h_q_workspace : And (q_start <= q) (q < q_start + 2 * bits + 1)
    . exact sqir_style_compareConst_candidate_workspace_restored_at_general bits q_start M
        flagPos _ hflag_out q h_q_workspace.1 h_q_workspace.2
    . have h_q_outside : Or (q < q_start) (q_start + 2 * bits + 1 <= q) := by
        by_cases h : q < q_start
        . exact Or.inl h
        . exact Or.inr (by omega)
      exact sqir_style_compareConst_candidate_frame_outside bits q_start M flagPos
        (cuccaro_input_F q_start false 0 x) q hq h_q_outside

/-! ## Section 3. The VALUE: the reduce gate decodes the target to `acc % M`. -/

/-- **The arithmetic collapse.**  For `M <= 2^bits` and `acc < 2 M` and
    `acc < 2^bits`, `(acc + (if decide (M <= acc) then 2^bits - M else 0)) % 2^bits
    = acc % M` -- one bounded subtract, divmod-free. -/
theorem boundedReduce_arith (bits M acc : Nat)
    (hM_pos : 0 < M) (hM : M <= 2 ^ bits) (hacc2 : acc < 2 * M) (haccp : acc < 2 ^ bits) :
    (acc + (if decide (M <= acc) then 2 ^ bits - M else 0)) % 2 ^ bits = acc % M := by
  by_cases h : M <= acc
  . rw [decide_eq_true h, if_pos rfl]
    -- acc + (2^bits - M) = acc - M + 2^bits, and acc - M < M <= 2^bits, so mod = acc - M = acc % M.
    have hsub_lt : acc - M < 2 ^ bits := by omega
    have hmod2 : (acc + (2 ^ bits - M)) % 2 ^ bits = acc - M := by
      have : acc + (2 ^ bits - M) = (acc - M) + 2 ^ bits := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod2]
    -- acc % M = acc - M since M <= acc < 2M.
    have : acc % M = acc - M := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : acc - M < M)]
    rw [this]
  . rw [decide_eq_false h, if_neg (by simp), Nat.add_zero, Nat.mod_eq_of_lt haccp,
        Nat.mod_eq_of_lt (by omega : acc < M)]

/-- **VALUE HEADLINE -- the reduce gate decodes the target to `acc % M`.**  On the
    clean single-flag input, `cuccaroBoundedReduceGate` leaves the decoded target
    register holding the bounded (one-subtract) modular reduction `acc % M`.  Proof
    by REUSE: clean comparator sets the flag and restores the target
    (`compareConst_general_value_state_eq`), conditional-sub subtracts `M` under the
    flag (`sqir_conditionalSubConstGate_target_decode`), the rerun comparator
    restores the target (`_workspace_restored_at_general`), then `boundedReduce_arith`. -/
theorem cuccaroBoundedReduceGate_target_decode
    (bits q_start M acc flagPos : Nat)
    (hbits : 1 <= bits) (hM_pos : 0 < M) (hM : M <= 2 ^ bits)
    (hacc2 : acc < 2 * M) (haccp : acc < 2 ^ bits)
    (hflag_out : Or (flagPos < q_start) (q_start + 2 * bits + 1 <= flagPos)) :
    cuccaro_target_val bits q_start
        (Gate.applyNat (cuccaroBoundedReduceGate bits q_start M flagPos)
          (update (cuccaro_input_F q_start false 0 acc) flagPos false))
      = acc % M := by
  have h_flag_distinct : forall i, i < bits -> Ne flagPos (q_start + 2 * i + 2) := by
    intro i hi; rcases hflag_out with h | h <;> omega
  -- Unfold the 3-gate composition.
  show cuccaro_target_val bits q_start
      (Gate.applyNat
        (seq (sqir_style_compareConst_candidate bits q_start M flagPos)
             (seq (sqir_conditionalSubConstGate bits q_start M flagPos)
                  (sqir_style_compareConst_candidate bits q_start M flagPos))) _) = _
  simp only [Gate.applyNat_seq]
  -- Leg 1: clean comparator sets flag, restores workspace.
  rw [compareConst_general_value_state_eq bits q_start M acc flagPos hM_pos hM haccp hflag_out]
  -- After leg 1 the state is `update (cuccaro_input_F q_start false 0 acc) flagPos (decide (M<=acc))`.
  set flag := decide (M <= acc) with hflagdef
  -- Leg 3 (outer rerun comparator) preserves each target-register position; then decode leg-2.
  have h_target : forall i, i < bits ->
      Gate.applyNat (sqir_style_compareConst_candidate bits q_start M flagPos)
        (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
          (update (cuccaro_input_F q_start false 0 acc) flagPos flag)) (q_start + 2 * i + 1)
        = Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
          (update (cuccaro_input_F q_start false 0 acc) flagPos flag) (q_start + 2 * i + 1) := by
    intro i hi
    exact sqir_style_compareConst_candidate_workspace_restored_at_general bits q_start M flagPos _
      hflag_out (q_start + 2 * i + 1) (by omega) (by omega)
  -- Decode the whole thing via the sum-when-bits-match lemma against `acc % M`.
  have hmodfit : acc % M < 2 ^ bits := by have := Nat.mod_lt acc hM_pos; omega
  have hfit : cuccaro_target_val bits q_start
      (Gate.applyNat (sqir_style_compareConst_candidate bits q_start M flagPos)
        (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
          (update (cuccaro_input_F q_start false 0 acc) flagPos flag)))
      = (acc % M) % 2 ^ bits := by
    apply cuccaro_target_val_eq_sum_when_bits_match bits q_start (acc % M)
    intro i hi
    rw [h_target i hi]
    -- Now decode leg-2 (conditional-sub) target bit `i`.
    have hsub_val : cuccaro_target_val bits q_start
        (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
          (update (cuccaro_input_F q_start false 0 acc) flagPos flag))
        = (acc + (if flag then 2 ^ bits - M else 0)) % 2 ^ bits :=
      sqir_conditionalSubConstGate_target_decode bits q_start M acc flagPos flag
        hbits hM_pos hM haccp h_flag_distinct hflag_out
    have hbit := cuccaro_target_val_testBit bits q_start
        (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
          (update (cuccaro_input_F q_start false 0 acc) flagPos flag)) i hi
    rw [<- hbit, hsub_val, hflagdef, boundedReduce_arith bits M acc hM_pos hM hacc2 haccp]
  rw [hfit, Nat.mod_eq_of_lt hmodfit]

/-! ## Section 4. The PROVEN obstruction: the flag is left dirty. -/

/-- **The borrow flag is NOT a function of the reduced value.**  For `M >= 1`,
    `acc = 0` and `acc = M` are both `< 2 M`, both reduce to `0 = acc % M`, yet
    carry DIFFERENT borrow flags `decide (M <= 0) = false` and
    `decide (M <= M) = true`.  Hence no gate reading only the reduced register can
    uncompute the flag: cleaning `decide (M <= acc)` is impossible from `acc % M`
    alone.  (This is the exact-budget modular-reduction blocker made precise.) -/
theorem boundedReduce_flag_not_recoverable (M : Nat) (hM_pos : 0 < M) :
    And ((0 : Nat) % M = M % M) (Ne (decide (M <= (0 : Nat))) (decide (M <= M))) := by
  refine And.intro (by rw [Nat.zero_mod, Nat.mod_self]) ?_
  have h0 : decide (M <= (0 : Nat)) = false := by rw [decide_eq_false]; omega
  have h1 : decide (M <= M) = true := by rw [decide_eq_true_iff]
  rw [h0, h1]; decide

/-- **FLAG OBSTRUCTION HEADLINE -- the reduce gate leaves the flag DIRTY.**  After
    the whole `cuccaroBoundedReduceGate`, the flag ancilla at `flagPos` reads
    `decide (M <= acc)`, NOT its input value `false`.  The rerun comparator sees
    the ALREADY-REDUCED target `acc % M < M`, so it XORs
    `decide (M <= acc % M) = false` into the flag -- leaving it UNCHANGED (still
    `decide (M <= acc)`), it does NOT uncompute it.  Combined with
    `boundedReduce_flag_not_recoverable`, this is why `ModReduceContract` (which
    demands the flag return clean) is NOT dischargeable by this gate alone. -/
theorem cuccaroBoundedReduceGate_flag_value
    (bits q_start M acc flagPos : Nat)
    (hbits : 1 <= bits) (hM_pos : 0 < M) (hM : M <= 2 ^ bits)
    (hacc2 : acc < 2 * M) (haccp : acc < 2 ^ bits)
    (hflag_out : Or (flagPos < q_start) (q_start + 2 * bits + 1 <= flagPos)) :
    Gate.applyNat (cuccaroBoundedReduceGate bits q_start M flagPos)
        (update (cuccaro_input_F q_start false 0 acc) flagPos false) flagPos
      = decide (M <= acc) := by
  have h_flag_distinct : forall i, i < bits -> Ne flagPos (q_start + 2 * i + 2) := by
    intro i hi; rcases hflag_out with h | h <;> omega
  show Gate.applyNat
      (seq (sqir_style_compareConst_candidate bits q_start M flagPos)
           (seq (sqir_conditionalSubConstGate bits q_start M flagPos)
                (sqir_style_compareConst_candidate bits q_start M flagPos))) _ flagPos = _
  simp only [Gate.applyNat_seq]
  -- Leg 1: sets flag to `decide (M <= acc)`, restores workspace.
  rw [compareConst_general_value_state_eq bits q_start M acc flagPos hM_pos hM haccp hflag_out]
  set flag := decide (M <= acc) with hflagdef
  -- Leg 2: conditional-sub preserves the flag.
  have h_leg2_flag : Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
      (update (cuccaro_input_F q_start false 0 acc) flagPos flag) flagPos = flag := by
    unfold sqir_conditionalSubConstGate
    exact sqir_conditionalAddConstGate_flag_preserved bits q_start (2 ^ bits - M) acc flagPos flag
      h_flag_distinct hflag_out
  -- Leg 2: conditional-sub target decodes to `acc % M` (via boundedReduce_arith).
  have h_leg2_target : cuccaro_target_val bits q_start
      (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
        (update (cuccaro_input_F q_start false 0 acc) flagPos flag)) = acc % M := by
    rw [sqir_conditionalSubConstGate_target_decode bits q_start M acc flagPos flag
          hbits hM_pos hM haccp h_flag_distinct hflag_out, hflagdef,
        boundedReduce_arith bits M acc hM_pos hM hacc2 haccp]
  -- Leg 2: conditional-sub read register decodes to 0.
  have h_leg2_read : cuccaro_read_val bits q_start
      (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
        (update (cuccaro_input_F q_start false 0 acc) flagPos flag)) = 0 := by
    unfold sqir_conditionalSubConstGate
    exact sqir_conditionalAddConstGate_read_decode bits q_start (2 ^ bits - M) acc flagPos flag
      hbits (by omega) haccp h_flag_distinct hflag_out
  -- Leg 2: carry-in restored to false.
  have h_leg2_carry : Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
      (update (cuccaro_input_F q_start false 0 acc) flagPos flag) q_start = false := by
    unfold sqir_conditionalSubConstGate
    exact sqir_conditionalAddConstGate_carry_in_restored bits q_start (2 ^ bits - M) acc flagPos flag
      hbits (by omega) haccp h_flag_distinct hflag_out
  -- So after leg 2 the state on the block equals `cuccaro_input_F q_start false 0 (acc % M)`,
  -- with the flag `= flag` at flagPos.  The rerun comparator (leg 3) XORs `decide (M <= acc%M)`.
  have h_state2 : Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
      (update (cuccaro_input_F q_start false 0 acc) flagPos flag)
      = update (cuccaro_input_F q_start false 0 (acc % M)) flagPos flag := by
    -- condSub = conditionalAddConst (2^bits - M); reuse the Audit-style bit reconstruction is not
    -- available here, so we assemble it from the target/read/carry/flag/outside laws.
    funext q
    by_cases hqf : q = flagPos
    . rw [hqf, h_leg2_flag, update_eq]
    . rw [update_neq _ _ _ _ hqf]
      by_cases hin : And (q_start <= q) (q < q_start + 2 * bits + 1)
      . have hge := hin.1
        have hlt := hin.2
        -- Parity split on the offset `q - q_start`.  (`rcases`/anonymous-constructor
        -- syntax `<k, hk>` below is core Lean, not gratuitous Unicode.)
        rcases Nat.even_or_odd (q - q_start) with ⟨k, hk⟩ | ⟨k, hk⟩
        . rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          . have hqeq : q = q_start := by omega
            rw [hqeq, h_leg2_carry, cuccaro_input_F_at_c_in]
          . have hi : k - 1 < bits := by omega
            have hqeq : q = q_start + 2 * (k - 1) + 2 := by omega
            subst hqeq
            rw [cuccaro_input_F_at_a, Nat.zero_testBit,
                <- cuccaro_read_val_testBit bits q_start
                  (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
                    (update (cuccaro_input_F q_start false 0 acc) flagPos flag)) (k - 1) hi,
                h_leg2_read, Nat.zero_testBit]
        . have hi : k < bits := by omega
          have hqeq : q = q_start + 2 * k + 1 := by omega
          subst hqeq
          rw [cuccaro_input_F_at_b,
              <- cuccaro_target_val_testBit bits q_start
                (Gate.applyNat (sqir_conditionalSubConstGate bits q_start M flagPos)
                  (update (cuccaro_input_F q_start false 0 acc) flagPos flag)) k hi,
              h_leg2_target]
      . have hout : Or (q < q_start) (q_start + 2 * bits + 1 <= q) := by omega
        have hdist : forall i, i < bits -> Ne q (q_start + 2 * i + 2) := by
          intro i hi; rcases hout with h | h <;> omega
        rw [sqir_conditionalSubConstGate_preserves_outside bits q_start M flagPos q
              (update (cuccaro_input_F q_start false 0 acc) flagPos flag) hdist hout,
            update_neq _ _ _ _ hqf,
            cuccaro_input_F_at_outside_eq_false q_start bits acc q hout haccp,
            cuccaro_input_F_at_outside_eq_false q_start bits (acc % M) q hout
              (by have := Nat.mod_lt acc hM_pos; omega)]
  rw [h_state2]
  -- Leg 3: clean comparator on `update (input (acc%M)) flagPos flag` XORs `decide (M <= acc%M)`.
  rw [sqir_style_compareConst_candidate_flag_xor bits q_start M (acc % M) flagPos flag hM_pos hM
        (by have := Nat.mod_lt acc hM_pos; omega) hflag_out]
  -- decide (M <= acc%M) = false since acc%M < M; so xor flag false = flag = decide (M<=acc).
  have hmodlt : acc % M < M := Nat.mod_lt acc hM_pos
  rw [show decide (M <= acc % M) = false from by rw [decide_eq_false]; omega]
  rw [Bool.xor_false]

/-! ## Section 5. Axiom audit. -/

#verify_clean compareConst_general_value_state_eq
#verify_clean boundedReduce_arith
#verify_clean cuccaroBoundedReduceGate_target_decode
#verify_clean boundedReduce_flag_not_recoverable
#verify_clean cuccaroBoundedReduceGate_flag_value

end FormalRV.BQAlgo
