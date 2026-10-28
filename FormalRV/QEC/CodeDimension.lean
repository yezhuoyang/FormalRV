import FormalRV.QEC.CSSCode
import FormalRV.QEC.GF2Rank

/-!
# Logical-qubit count of a CSS code from its check matrices

This module defines `derivedK`, the number of logical qubits of a CSS code computed from its
parity-check matrices over GF(2) as `k = n − rank(H_X) − rank(H_Z)`, with `rank` from `GF2Rank`. It
belongs to the shared `QEC` layer so that a code construction derives `k` from its matrices instead
of asserting it.
-/

namespace FormalRV.QEC

open FormalRV.Framework.LDPC

/-- Logical-qubit count derived from a CSS code's parity matrices over GF(2):
    `k = n − rank(H_X) − rank(H_Z)`. -/
def derivedK (c : CSSCode) : Nat := c.n - rank c.hx - rank c.hz

end FormalRV.QEC
