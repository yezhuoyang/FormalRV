import FormalRV.Arithmetic.MeasuredAdder

/-!
# Gidney 2025 subtract-with-underflow and fixup modular adder

This module defines `gidneyModAddFixup bits p c`, the `2.5n`-Toffoli modular adder `X += c (mod p)` of
Gidney 2025 (arXiv:2505.15917, main.tex L972–975), as an `EGate` built on the measured Gidney adder
`gidneyAdderMeasured`. At width `W = bits + 1` it subtracts `p - c` by adding `2^W - (p - c)` with
`addConstMeasured`, so the top target bit catches the underflow `x + c < p`; copies that bit to an
out-of-band flag at `adder_n_qubits W`; adds `p` back under the flag with `conditionalAddP`, which also
clears the top bit; and releases the flag by measurement. Constants are loaded into the read register by
the X cascade `loadConst`, and the conditional add uses the masked read `prepareMaskedP` instead of a CCCX.
The specification is `gidneyModAddFixupSpec p c x = (x + c) % p`.

The construction assumes `x < p` and `c < p`. Subtracting `p - c` leaves `x + c - p` in two's
complement. If `x + c ≥ p` there is no underflow, the flag is 0 and the result is already
`(x + c) % p`; if `x + c < p` the flag is 1 and adding `p` gives `x + c`. In both cases the low `bits`
bits hold `(x + c) % p`, and since both `x + c - p` and `x + c` are below `2^bits` the add-back also
returns the top bit to 0. Main.tex L977 compares this `2.5n` Toffoli cost with Berry's `3.5n`. This
module gives only the definition and the specification; it proves neither correctness nor a Toffoli
count.
-/

namespace FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.Arithmetic
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder

/-! ## §1. Boolean-level specification -/

/-- Spec for modular addition by a constant `c` under modulus `p`. -/
def gidneyModAddFixupSpec (p c x : Nat) : Nat := (x + c) % p

/-! ## §2. Loading a classical constant into the read register.

The measured adder adds the read register to the target. To add a CONSTANT `d`
we load `d` into the (clean) read register with an X-gate cascade (one X per set
bit of `d`), run the adder, then unload (X is involutive). This is the standard
"add constant" idiom, here over the MEASURED adder. -/

/-- Load `d` into the read register: `X (read_idx k)` for each `k < W` with
`d.testBit k`. Applied to a clean (`read = 0`) register it writes the bits of `d`;
applied again it clears them (X involutive). -/
def loadConst : Nat → Nat → Gate
  | 0,     _ => Gate.I
  | k + 1, d => Gate.seq (loadConst k d)
                  (if d.testBit k then Gate.X (read_idx k) else Gate.I)

/-- Add the constant `d` (mod `2^W`) to the target via the measured Gidney adder:
load `d` into the read register, run the measured adder, unload. Computes
`target := (target + d) % 2^W` with the read register restored to `0` and the carry
register released. -/
def addConstMeasured (W d : Nat) : EGate :=
  EGate.seq
    (EGate.seq (EGate.base (loadConst W d)) (gidneyAdderMeasured W 0))
    (EGate.base (loadConst W d))

/-! ## §3. The masked-constant conditional add of `p` controlled by the flag.

After the subtraction, the underflow is held in the in-band top target bit
`Q = target_idx bits`. The adder of the fixup stage REWRITES that top bit, so `Q`
cannot itself be used as the persistent control. Following the paper, we copy `Q`
into a FRESH out-of-band ancilla `flag` (one CX), and condition the fixup add on
`flag` — which the adder never touches, so the un-prepare cancels cleanly.

To add `p` iff `flag = 1` without any controlled-CCX we PREPARE the read register
with the masked constant `flag ∧ p.testBit i` (one CX per set bit of `p`, from
`flag` into `read_idx i`), run the ordinary measured adder, then UN-PREPARE (CX
involutive). The read register is clean before and after. -/

/-- Prepare the read register by XORing each `read_idx k` (for `k < W`) with
`flag ∧ p.testBit k`, where the control `flag` lives at qubit index `flagIdx`. A CX
cascade conditioned on the bit pattern of `p`. -/
def prepareMaskedP (flagIdx : Nat) : Nat → Nat → Gate
  | 0,     _ => Gate.I
  | k + 1, p =>
      Gate.seq (prepareMaskedP flagIdx k p)
               (if p.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)

/-- Conditional add of the constant `p` controlled by the qubit at `flagIdx`:
prepare the read register with the masked constant `flag ∧ p`, run the measured
Gidney adder at width `W`, un-prepare. Computes `target := (target + (if flag then p
else 0)) % 2^W` with the read register restored to `0` and carries released. -/
def conditionalAddP (W flagIdx p : Nat) : EGate :=
  EGate.seq
    (EGate.seq (EGate.base (prepareMaskedP flagIdx W p))
               (gidneyAdderMeasured W 0))
    (EGate.base (prepareMaskedP flagIdx W p))

/-! ## §4. The faithful Gidney-2025 subtract-fixup modular adder.

Width `W = bits + 1` (the `bits` value bits of `X` plus the extra top qubit `Q`
at `target_idx bits`). The clean input is `adder_input_F W 0 x` (read register `0`,
target = `x`, carries `0`); the fixup flag ancilla lives out-of-band at
`flagIdx = adder_n_qubits W = 3·W + 2` and starts at `false`.

Stage 1 — SUBTRACT `T2 = p − c`: `addConstMeasured W (2^W - (p-c))` computes
`target := (x + (2^W - (p-c))) % 2^W = x + c − p` (mod `2^W`). The top bit
`Q = target_idx bits` is the underflow flag (`Q = 1` iff `x + c < p`).

Stage 2 — COPY Q → flag: `CX (target_idx bits) flagIdx` lands the underflow into the
out-of-band ancilla, which the fixup adder will leave untouched.

Stage 3 — CONDITIONAL `+p`: `conditionalAddP W flagIdx p` adds `p` to the target iff
`flag = 1`, completing the modular reduction AND clearing the in-band `Q` to `0`
(both `x+c−p` and `x+c` are `< 2^bits`).

Stage 4 — UNCOMPUTE flag: `EGate.mz flagIdx` releases the ancilla by
measurement-based uncomputation (Toffoli-free), per the paper's step 3. -/
def gidneyModAddFixup (bits p c : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (EGate.seq
        (addConstMeasured (bits + 1) (2 ^ (bits + 1) - (p - c)))
        (EGate.base (Gate.CX (target_idx bits) (adder_n_qubits (bits + 1)))))
      (conditionalAddP (bits + 1) (adder_n_qubits (bits + 1)) p))
    (EGate.mz (adder_n_qubits (bits + 1)))

end FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
