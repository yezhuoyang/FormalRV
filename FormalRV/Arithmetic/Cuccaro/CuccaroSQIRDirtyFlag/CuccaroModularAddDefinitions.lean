import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd

/-!
# Clean and controlled SQIR-style modular add-constant gate definitions

This module defines the modular add-constant gates built on the dirty-flag candidate of
`CuccaroSQIRCondAdd`, with definitions only. `sqir_style_modAddConst_clean_candidate` appends a
comparison against `c` and an `X` on the flag to restore it, which is correct only for `0 < c`, and
`sqir_style_modAddConst_clean_gate` dispatches `c = 0` to the identity at the SQIR layout
`q_start = 2`, `flagPos = 1`. For the controlled version it defines the masked comparator
`sqir_controlledCompareConst`, the candidate `sqir_style_controlledModAddConst_candidate` and the
total wrapper `sqir_style_controlledModAddConst_gate`.
-/

namespace FormalRV.Arithmetic
open FormalRV.Framework
open FormalRV.Framework.Gate



/-! ## Clean modular-add candidate definition. -/

/-- **Clean modular add-constant candidate** for `0 < c < N`.

Structure: dirty-flag candidate ; compareConst(c) ; X(flagPos).
The compareConst(c) XORs `decide(c ≤ (x+c) % N) = ¬decide(N ≤ x+c)`
into the flag, then X negates.  Net flag effect:
  `flag → ¬(flag XOR decide(N ≤ x+c) XOR ¬decide(N ≤ x+c))
        = ¬(flag XOR true)
        = flag`,
so the flag is restored.  The cleanup also re-touches the target /
read / carry workspace, but by the comparator's workspace_restored
property these end up at the same values as the dirty-flag stage.

**Caveat on `c = 0`:** `compareConst(0)` cannot be implemented in
`bits` bits because `K = 2^bits` overflows the read register.  For
`c = 0` the modular add is the identity and the dirty flag is
already `false`; the clean candidate is correct only for `0 < c`, and
the wrapper `sqir_style_modAddConst_clean_gate` dispatches `c = 0` to
the identity. -/
def sqir_style_modAddConst_clean_candidate
    (bits q_start N c flagPos : Nat) : Gate :=
  seq (sqir_style_modAddConst_dirtyFlag_candidate bits q_start N c flagPos)
      (seq (sqir_style_compareConst_candidate bits q_start c flagPos)
           (Gate.X flagPos))

/-! ## Total clean SQIR mod-add-constant wrapper (including c = 0). -/

/-- **Total clean modular add-constant gate.**

Wraps the clean candidate (which requires `0 < c`) so that the `c = 0`
case dispatches to the identity gate.  This is the clean
mod-add-constant primitive at the SQIR-faithful layout `q_start = 2,
flagPos = 1, dim = sqir_modmult_rev_anc bits`. -/
def sqir_style_modAddConst_clean_gate (bits N c : Nat) : Gate :=
  if c = 0 then Gate.I else sqir_style_modAddConst_clean_candidate bits 2 N c 1

/-! ## Definitions: controlled compareConst, candidate, wrapper. -/

/-- **Controlled compareConst** — masked-prepare variant of
`sqir_style_compareConst_candidate`.  When `controlIdx = false`,
identity at every position; when `controlIdx = true`, equivalent to
`sqir_style_compareConst_candidate bits q_start c flagPos`. -/
def sqir_controlledCompareConst
    (bits q_start c controlIdx flagPos : Nat) : Gate :=
  seq (sqir_prepareMaskedConstRead bits q_start (2^bits - c) controlIdx)
      (seq (cuccaro_maj_chain bits q_start)
           (seq (Gate.CX (q_start + 2 * bits) flagPos)
                (seq (cuccaro_maj_chain_inv bits q_start)
                     (sqir_prepareMaskedConstRead bits q_start (2^bits - c) controlIdx))))

/-- **Controlled SQIR-style mod-N add-constant candidate** for `0 < c`. -/
def sqir_style_controlledModAddConst_candidate
    (bits q_start N c controlIdx flagPos : Nat) : Gate :=
  seq (sqir_conditionalAddConstGate bits q_start c controlIdx)
      (seq (sqir_style_compareConst_candidate bits q_start N flagPos)
           (seq (sqir_conditionalSubConstGate bits q_start N flagPos)
                (seq (sqir_controlledCompareConst bits q_start c controlIdx flagPos)
                     (Gate.CX controlIdx flagPos))))

/-- **Total controlled SQIR mod-N add-constant** wrapper handling `c = 0`. -/
def sqir_style_controlledModAddConst_gate
    (bits q_start N c controlIdx flagPos : Nat) : Gate :=
  if c = 0 then Gate.I
  else sqir_style_controlledModAddConst_candidate bits q_start N c controlIdx flagPos

end FormalRV.Arithmetic
