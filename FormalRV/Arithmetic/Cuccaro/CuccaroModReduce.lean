import FormalRV.Arithmetic.Cuccaro.CuccaroCompare

/-!
# Forward/reverse split of the Cuccaro subtract-constant gate and a reduction blocker

This module factors the Cuccaro subtract-constant primitive into a forward-only half
`cuccaro_subConstForwardOnlyGate` (constant preparation then MAJ chain, the comparator of
`CuccaroCompare`) and a reverse-only half `cuccaro_subConstReverseOnlyGate` (reverse UMA chain then
unpreparation), proves both well-typed, and shows their composition agrees pointwise with the full
subtract (`cuccaro_subConst_forward_reverse_pointwise_eq`).
`cuccaro_subConstSkeleton_flag_value_at_use_point` states that between the halves the top carry
holds `decide (N ≤ x)`, and `cuccaro_subConstGate_not_modular_reduction` proves that the bare
subtract is not modular reduction when `x < N`; the accompanying analysis argues that a clean
exact-budget reduction needs an extra qubit.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## Forward-only and reverse-only sub gates -/

/-- **Forward-only Cuccaro subtract gate.**  Prepares the
two's-complement constant `K = 2^bits - N` in the read register, then
runs the MAJ chain.  Leaves the workspace in a dirty intermediate state
but exposes the comparison flag at position `q_start + 2*bits`.

This is the same gate as `cuccaro_compareConstForwardGate`
(`CuccaroCompare`), under a name that matches the subtraction
decomposition. -/
def cuccaro_subConstForwardOnlyGate (bits q_start N : Nat) : Gate :=
  cuccaro_compareConstForwardGate bits q_start N

/-- **Reverse-only Cuccaro subtract gate.**  Runs the reverse UMA chain
then unprepares the constant.  When run after the forward gate on the
same input, the composition computes the full clean subtract. -/
def cuccaro_subConstReverseOnlyGate (bits q_start N : Nat) : Gate :=
  seq (cuccaro_uma_chain_reverse bits q_start)
      (cuccaro_prepareConstRead bits q_start (2^bits - N))

/-! ## WellTyped for both halves -/

theorem cuccaro_subConstForwardOnlyGate_wellTyped
    (bits q_start N dim : Nat) (h : q_start + 2 * bits + 1 ≤ dim) :
    Gate.WellTyped dim (cuccaro_subConstForwardOnlyGate bits q_start N) :=
  cuccaro_compareConstForwardGate_wellTyped bits q_start N dim h

theorem cuccaro_subConstReverseOnlyGate_wellTyped
    (bits q_start N dim : Nat) (h : q_start + 2 * bits + 1 ≤ dim) :
    Gate.WellTyped dim (cuccaro_subConstReverseOnlyGate bits q_start N) := by
  refine ⟨?_, ?_⟩
  · exact cuccaro_uma_chain_reverse_wellTyped bits q_start dim h
  · exact cuccaro_prepareConstRead_wellTyped bits q_start (2^bits - N) dim h

/-! ## Decomposition: forward + reverse = full subtract.

We prove the pointwise equality at every position, via `applyNat`. The
two compositions differ structurally (left- vs right-associated seq),
so the equality holds only after `applyNat`. -/

/-- **Pointwise equality of forward ; reverse with the full subtract.** -/
theorem cuccaro_subConst_forward_reverse_pointwise_eq
    (bits q_start N : Nat) (f : Nat → Bool) (q : Nat) :
    Gate.applyNat
      (seq (cuccaro_subConstForwardOnlyGate bits q_start N)
            (cuccaro_subConstReverseOnlyGate bits q_start N)) f q
      = Gate.applyNat (cuccaro_subConstGate bits q_start N) f q := by
  -- Both LHS and RHS unfold to the same nested applyNat composition
  -- (up to associativity of seq under applyNat).
  show Gate.applyNat
      (seq (seq (cuccaro_prepareConstRead bits q_start (2^bits - N))
                (cuccaro_maj_chain bits q_start))
            (seq (cuccaro_uma_chain_reverse bits q_start)
                 (cuccaro_prepareConstRead bits q_start (2^bits - N)))) f q
    = Gate.applyNat
        (seq (cuccaro_prepareConstRead bits q_start (2^bits - N))
              (seq (seq (cuccaro_maj_chain bits q_start)
                        (cuccaro_uma_chain_reverse bits q_start))
                   (cuccaro_prepareConstRead bits q_start (2^bits - N)))) f q
  simp only [Gate.applyNat_seq]

/-! ## Flag-behavior theorem

The forward-only gate's top carry equals `decide (N ≤ x)`.  This is
`cuccaro_compareConstForward_top_carry` (`CuccaroCompare`), restated
under the subtract-decomposition naming. -/

/-- **Flag behavior of the forward-only subtract**: at the top carry
position, the value is `decide (N ≤ x)`. -/
theorem cuccaro_subConstForwardOnly_top_carry
    (bits q_start N x : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hx : x < 2^bits) :
    Gate.applyNat (cuccaro_subConstForwardOnlyGate bits q_start N)
        (cuccaro_input_F q_start false 0 x) (q_start + 2 * bits)
      = decide (N ≤ x) :=
  cuccaro_compareConstForward_top_carry bits q_start N x hN_pos hN hx

/-! ## Symbolic flag-controlled action theorem

For any candidate modular-reduction skeleton that consumes the flag
between forward and reverse, the control qubit's value at the moment
it is consumed must equal `decide (N ≤ x)`: querying the top carry
position of the forward gate's output, before any inserted gate
touches it, yields the flag. -/

/-- **Headline — flag-controlled action specification.**  At the point
of any "use the flag" operation that is inserted between forward and
reverse, the qubit at `q_start + 2 * bits` holds `decide (N ≤ x)`.

This is the contract any candidate modular-reduction skeleton must
satisfy. -/
theorem cuccaro_subConstSkeleton_flag_value_at_use_point
    (bits q_start N x : Nat)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hx : x < 2^bits) :
    Gate.applyNat
        (cuccaro_subConstForwardOnlyGate bits q_start N)
        (cuccaro_input_F q_start false 0 x) (q_start + 2 * bits)
      = decide (N ≤ x) :=
  cuccaro_subConstForwardOnly_top_carry bits q_start N x hN_pos hN hx

/-! ## Why exact-budget modular reduction needs an extra qubit

Modular reduction needs the borrow flag to conditionally adjust the
target.  Within the exact `2 * bits + 1` budget that adjustment is
either
- a controlled add by `N` with the flag as an additional control on
  each Toffoli, which composes to a 3-controlled gate not in the `Gate`
  IR, or
- a workspace re-encoding that needs an extra qubit to hold the
  intermediate state during the adjustment.

Candidate sequences built from the primitives here — the bare subtract
(which gives `(x - N) mod 2^bits`), the forward half alone (workspace
left dirty), forward ; `CX(flag, carry_in)` ; reverse, and the subtract
applied twice — do not give a clean `x mod N` for all `(bits, N, x)`.
The theorem below proves the first case. -/

/-- **Formal blocker: no candidate single-step modular reduction.**
The bare subtract-constant primitive does not compute modular
reduction.  Specifically, for any `bits`, `N` with `0 < N ≤ 2^bits`,
and `x ∈ [0, 2N)`, the bare subtract gives the wrong result whenever
`x < N`.

This is proved by reduction to the existing `cuccaro_subConstSpec_of_lt`
lemma: in the underflow case, the spec equals `x + 2^bits - N ≠ x` (in
general). -/
theorem cuccaro_subConstGate_not_modular_reduction
    (bits q_start N x : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N < 2^bits) (hx : x < N) :
    cuccaro_target_val bits q_start
        (Gate.applyNat (cuccaro_subConstGate bits q_start N)
          (cuccaro_input_F q_start false 0 x))
      ≠ x % N := by
  rw [cuccaro_subConstGate_target_decode bits q_start N x hN_pos (by omega)]
  rw [cuccaro_subConstSpec_of_lt bits N x (by omega) hx]
  -- LHS = x + 2^bits - N. RHS = x % N = x (since x < N).
  -- Need: x + 2^bits - N ≠ x. Equiv: 2^bits ≠ N. Have N < 2^bits.
  have h_xmodN : x % N = x := Nat.mod_eq_of_lt hx
  rw [h_xmodN]
  omega

end FormalRV.Arithmetic
