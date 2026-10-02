import FormalRV.Verifier.ProofGate
import FormalRV.Verifier.ShorSpec

/-!
# FormalRV.Verifier

The verifier: an airtight, user-fixed specification of a correct Shor implementation on a
user-supplied LP code, plus the `#verify_clean` enforcement gate that REJECTS any submission
which is incomplete (`sorry`) or leans on an extra axiom.  Set the spec first; build the
construction second; the gate decides acceptance.

Acceptance concerns the submitted proposition and its proof assumptions. Source-specific
theorems bind the parsed program and assertions to the same command. Existing sound proofs
from lowered bodies and proofs composed with Hoare rules are both accepted; no particular
pattern of citations to callee assertions is required.
-/
