import FormalRV.Arithmetic.UnaryLookup.UnaryLookupDefinitions
import FormalRV.Arithmetic.Cuccaro.CuccaroFull
import FormalRV.Arithmetic.Windowed.WindowedArith

/-!
# Lookup-addition gate for the windowed multiplier

This module defines the lookup-addition `a += T[b]` of Gidney (arXiv:1905.07682, l.276) as read,
add, read: `lookupRead` is the babbush2018 unary-iteration QROM `unary_lookup_multi_iteration` over
the per-address data `lookupIters` (built from `addrFlips` and `wordCnots`), the add is the Cuccaro
adder `cuccaro_n_bit_adder_full`, and the second read uncomputes the temporary word register, since
a table read XORs `T_a`. `lookupAddGate` is the composed gate, and `lookupAddGate_tcount` proves its
resource decomposition: two reads plus `14 · adderLen` T gates for the add. The gate's docstring
argues its value correctness from `Lookup.unary_lookup_iteration_correct` and
`cuccaro_n_bit_adder_full_correct`, and the multi-window value identity is
`WindowedArith.windowedLookupFold_modProductAdd`.
-/

namespace FormalRV.Shor.WindowedLookupAdd

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Arithmetic

/-- Address-flip mask for table row `v` (babbush2018 unary iteration): X-flip every
    address bit that is `0` in `v`, so the prefix-AND cascade fires exactly when the
    address register holds `v`. -/
def addrFlips (w v : Nat) : List Nat :=
  (List.range w).filterMap (fun i => if v.testBit i then none else some (ulookup_address_idx i))

/-- Word-CNOT targets for table entry value `Tv`: the output qubits where `Tv` has a
    `1` bit (the `?`-targets of the paper's figure, l.190-197). -/
def wordCnots (w W Tv : Nat) : List Nat :=
  (List.range W).filterMap (fun j => if Tv.testBit j then some (ulookup_word_idx w j) else none)

/-- The per-address iteration data for table `T` (`2^w` rows of `W`-bit entries):
    one `(addr_flips, word_cnots)` tuple per address value `v < 2^w`. -/
def lookupIters (w W : Nat) (T : Nat → Nat) : List (List Nat × List Nat) :=
  (List.range (2 ^ w)).map (fun v => (addrFlips w v, wordCnots w W (T v)))

/-- **The table read** — the babbush2018 unary-iteration QROM, reused verbatim.
    On an address register holding `a`, this XORs `T_a` into the `W`-bit word
    register (`BQAlgo.Lookup.unary_lookup_iteration_correct`). -/
def lookupRead (w W : Nat) (T : Nat → Nat) : Gate :=
  unary_lookup_multi_iteration w (lookupIters w W T)

/-- **The lookup-addition gate** — Gidney 1905.07682 l.276, `target += T[address]`:
    read `T_a` into the word/temp register, add the temp into the target with the
    proven Cuccaro adder, then read again to uncompute (clear) the temp.

    *Value-correctness (composition of the cited proven components):*
    1. after the first `lookupRead`, the word register holds `T_a`
       (`Lookup.unary_lookup_iteration_correct` + `multi_iteration_xor_value`:
       only the `v = a` row triggers);
    2. `cuccaro_n_bit_adder_full_correct` then sets `target ← target + T_a` while
       restoring the addend (word) register;
    3. the second `lookupRead` XORs `T_a` into the word again, returning it to clean
       (CCX/XOR self-inverse — the `qubit_swap_involutive` /
       `prefix_and_cascade_uncompute_post_state_eq_id` pattern).
    Net: `target ← target + T_a`, address and all ancillas restored.

    Folded over the windows of `y` this yields `(acc + a·y) mod N`
    (`WindowedArith.windowedLookupFold_modProductAdd`). -/
def lookupAddGate (w W : Nat) (T : Nat → Nat) (adderLen adderStart : Nat) : Gate :=
  Gate.seq (Gate.seq (lookupRead w W T) (cuccaro_n_bit_adder_full adderLen adderStart))
           (lookupRead w W T)

/-- **Resource decomposition.**  The lookup-add costs two reads and one add — and
    the add is the proven Cuccaro `14·adderLen` T-gates. -/
theorem lookupAddGate_tcount (w W : Nat) (T : Nat → Nat) (adderLen adderStart : Nat) :
    tcount (lookupAddGate w W T adderLen adderStart)
      = 2 * tcount (lookupRead w W T) + 14 * adderLen := by
  simp only [lookupAddGate, tcount, tcount_cuccaro_n_bit_adder_full]
  ring

end FormalRV.Shor.WindowedLookupAdd
