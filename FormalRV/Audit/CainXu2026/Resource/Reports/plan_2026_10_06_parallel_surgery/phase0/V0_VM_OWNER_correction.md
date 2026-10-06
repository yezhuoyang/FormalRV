# VM owner's correction of V0 (2026-10-06)

Fact-checked by the VM owner's read-only agent against the working-tree `ftq_vm/ocaml/resource_vm.ml`
(sha1 0c7b5817…), with tiny VM runs where reading was ambiguous. Lines are working-tree lines.

## Wrong in V0 (sections 8.3 and 8.4)

"No capacity binds on the CainXu machine: limits are 10^12" is wrong. The machine file sets
`classical_data_bandwidth`, `ancilla_bandwidth` and `qubit_routing_bandwidth` to 10^6, not 10^12. `rate`
(line 78) takes the ceiling per statement and concurrent statements add (run: 4 parallel measures give
40 bits/us). Each one-bit measure and each count=1 request costs 1/us, so 260,775 simultaneous rows cost
260,775 bits/us, and 966,875 rows reach 97 % of the limit before the reservation. Whether it binds depends on
the helper's form: not established. D4 must not be decided on the "nothing binds" statement.

## Confirmed

- The headline: under background maintenance the VM double-charges qubits and services of a bound block, not
  runtime (interpret root 5047-5051; toy listing with 2 blocks and one round-helper call, background vs none:
  qubits 7/5, gates 15/1, decoders 7/1, classical 32/10, ancilla 60/20, runtime 1240/1240).
- The reservation is unconditional (maintenance_contracts 2823-2826, root 5049: gates, decoders, classical,
  ancilla; routing only if declared; factories never); an explicit round adds on top (4663-4668, 4686).
- No suspension mechanism exists (the only negative load is a `patch` release, 4688-4693; explicit/none forbid
  a contract, 2999-3001; round_body is measured once, 4954-4967). An undeclared mode is read as background (3003).
- A table-mask parity is accepted (family () 4700-4715; a bounded table through `--inputs` was not run).
- The decoder fields and the reading of `decoder_window_rounds`.
- Option A is an over-count relative to the same listing with the reservation lifted (every charge is a
  non-negative addend; the three conditions are reporting conditions, the code needs none).
- The arithmetic (248,430 qubits; 1.399).

## Omitted by V0; D4 should state

a. In default mode a caller is charged the helper's PRINTED contract, not the measurement (apply_contract
   3199-3239).
b. MAINTENANCE_RETAINED at 2212 runs only with classical memory on; the unconditional check is sweep 2552.
c. Classical memory is also switched on by `--output-records` / `--stored-tables` (5260-5261); the CainXu
   machine plus `spec maintenance` is then refused (2975).
d. With classical memory on, an unboundable parity family is refused (PARITY_FAMILY 4724), not hull-timed.
e. A streamed decode without `window_ns=` takes rounds x the base round (4641-4646).
f. The VM never checks that a merged round is listed for the bound blocks or the system ancilla.
g. Two soundness defects are open in the installed VM: reuse by translation can drop a fixed-position qubit
   (patch I, accepted, install pending) and a trip reading a LATER trip's record is not checked (found
   2026-10-06, fix in progress). A round helper with a fixed ancilla system and parameter-addressed blocks,
   called from loops, has exactly the reuse shape: do not rely on a VM verdict for it until those patches are
   installed.

Not checked by the VM owner: table_affine / Split_loop, the Python VM, compiler sites, the CainXu listing.
