import FormalRV.Arithmetic.Windowed.WindowedModN.Helpers
import FormalRV.Arithmetic.Windowed.WindowedModN.Comparators
import FormalRV.Arithmetic.Windowed.WindowedModN.CondSub
import FormalRV.Arithmetic.Windowed.WindowedModN.Reduction
import FormalRV.Arithmetic.Windowed.WindowedModN.Step
import FormalRV.Arithmetic.Windowed.WindowedModN.StepInvariant
import FormalRV.Arithmetic.Windowed.WindowedModN.Fold
import FormalRV.Arithmetic.Windowed.WindowedModN.Counts

/-!
# Per-window mod-N windowed multiplier

This module re-exports the `WindowedModN/` submodules, which build the windowed multiplier that reduces
mod `N` after every window, `acc ← (acc + T_j[v]) mod N` with `T_j[v] = a·(2^w)^j·v mod N`, as in Gidney
(arXiv:1905.07682), on the Cuccaro layout. `Helpers`, `Comparators`, `CondSub` and `Reduction` prove the
general-state reduction stages (`compareConstXor_state_general`, `condSub_state_general`, the
register-register comparator `regCompareXor` with `regCompareXor_state_general`, and `modNReduceFlag`);
`Step` defines the per-window step `modNLookupAddStep` and the circuit `windowedModNMulCircuit`.
`StepInvariant` and `Fold` prove the headline `windowedModNMulCircuit_correct` (the accumulator ends at
`(a · y) mod N` when `0 < w`, `0 < N`, `2·N ≤ 2^bits` and `y < 2^(w·numWin)`), and `Counts` gives the exact
T count `tcount_windowedModNMulCircuit`.

The product-adder multiplier of `WindowedCircuitCorrect` computes `(a·y) mod 2^bits`; this one computes
`(a·y) mod N` directly, on the same clean input family `mulInputOf cuccaroAdder w bits numWin y`.

## Per-window step

The Cuccaro comparator borrows the addend (read) register for its two's-complement constant, so the
QROM word is cleared before the constant comparison and read again for the flag uncompute:

    read(T) ; add ; unread(T)                -- acc ← acc + t   (t = T_j[v] < N)
    ; compareConst(N) → flag                 -- flag ^= [N ≤ acc]
    ; conditionalSub(N)                      -- acc ← acc mod N
    ; read(T) ; regCompareXor ; unread(T)    -- flag ^= [acc < t], so flag → 0

The uncompute works because, for `s, t < N`, `(s+t) mod N < t ⟺ N ≤ s+t`. `regCompareXor` is an
X-conjugated MAJ chain whose top carry of `¬acc + t` is `[acc < t]`. The reduction-stage lemmas hold for
an arbitrary state `f : Nat → Bool`, because the Cuccaro stage lemmas tied to the `cuccaro_input_F`
input family do not apply inside the windowed frame. The construction is Cuccaro-specific; the Gidney
`ModularAdder` pipeline has the same compare / conditional-subtract / uncompute shape but does not
instantiate it.
-/
