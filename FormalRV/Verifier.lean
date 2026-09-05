import FormalRV.Verifier.ProofGate
import FormalRV.Verifier.DepGate
import FormalRV.Verifier.ShorSpec

/-!
# FormalRV.Verifier

The verifier: an airtight, user-fixed specification of a correct Shor implementation on a
user-supplied LP code, plus the `#verify_clean` enforcement gate that REJECTS any submission
which is incomplete (`sorry`) or leans on an extra axiom.  Set the spec first; build the
construction second; the gate decides acceptance.

`DepGate` adds the CHAIN gate — `#chain_gate root cites [...] avoids [...]` — which accepts a
theorem only if its transitive constant closure CITES the parsed rows it claims to rest on and
AVOIDS the legacy proofs that bypass them: the mechanical form of "if a gadget spec is wrong, the
final theorem breaks".
-/
