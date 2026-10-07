# Returned syndrome timing at an opaque call boundary

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The scheduler now infers measurement-output identities and readiness offsets during its
existing local gadget analysis. A nested parent consumes the child's summary. The caller's
response check reads that summary and keeps the named call intact. It does not reopen the
callee to reconstruct measurement/decoder pairs.

[DecodeResponsePorts.lean](../../QParamSpecSys/Decode/DecodeResponsePorts.lean) provides the corresponding Lean interface:

- `Contract` equates the port list with all actual measurement outputs and their completion
  times under the specified machine. Missing and fabricated ports both violate the contract.
- `infer_correct` proves the reference leaf inference once for arbitrary primitive bodies and
  machines. `checked` validates proposed leaf metadata by equality with this reference. Parents
  use composition rules instead of running inference over expanded child bodies.
- `append` and `translated` compose saved local contracts without replaying child proofs.
- `within_span` bounds every readiness timestamp by a separately proved local completion bound.
- `boundary` discharges every crossing response obligation using the output summary.
- `compose_at` preserves the existing `DecodeResponseBounds.Preserves` predicate when call
  origins change, including moving a whole call earlier. Internal dependencies share an origin;
  crossing dependencies require explicit checks.

These supplement the canonical machine, ownership, SSA and protocol certificates. A response
summary does not certify a call's resource reservations, release behavior, or input readiness.
The OCaml summaries remain untrusted search metadata. Automatic production of these Lean
certificates for every supported compiler branch is still open. No new textual spec syntax is
introduced: machine, gadget and program resource clauses retain QParamSys/QParamSpecSys syntax.

## Hand calculations and independent checks

`sample(q, slot)` measures one borrowed qubit into one syndrome record. `wrapped` calls it at
500 ns. Two disjoint wrapper calls may overlap. With two decoders, both decode jobs start at
the wrapper's completion and take 2,000 ns.

| Measurement | Decoders | Serial source | Scheduled completion | Peak | Written lower bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1,000 ns | 2 | 7,000 ns | 3,500 ns | 2 qubits | 3,000 ns |
| 1,700 ns | 2 | 8,400 ns | 4,200 ns | 2 qubits | 3,700 ns |
| 1,000 ns | 1 | 7,000 ns | 5,500 ns | 2 qubits | 5,000 ns |

The written upper budgets remain the source's valid, looser budgets. The lower claims use
measurement plus unavoidable decoder service. They do not use the wrapper's 500 ns padding,
so they remain weaker than the concrete schedules. These new text files have independent VM
checks and local Lean response
contracts, not complete file resource certificates. Existing fully admitted LP2 extraction
files and their separate universal resource floors are reused and independently imported.

With one decoder, issuing both measurements immediately gives a resource-admitted 5,500 ns
candidate, but one syndrome waits 4,000 ns instead of the source's 2,000 ns. The additional
response audit rejects it. The optimizer now pairs each closed producer call with its decoder
and delays the second call to 2,000 ns. It still completes at 5,500 ns, with both responses
limited to 2,000 ns. The call keeps its full authored reservation; no internal idle gap is exposed.
Pairing currently excludes gadgets that allocate private qubits or transfer returned qubits.

`Local.lean` links the actual leaf/wrapper declarations to one proof parameterized by all
timings and the record identity. Nested summaries reuse that proof. Instances at offsets 2
and 10^18 both have 17 proof-body nodes; this checks instance sharing, not compiler complexity.

## Run the audit

Build `DecodeResponsePorts.lean` and `Local.lean`, exporting their `.olean` files and the logs
named in `audit.py`, with `ExitCode=0` recorded after successful completion. Build the six
compiler tests listed there under `compiler/_build_resource_review`, then run:

```sh
python FormalRV/Examples/DecoderPorts/audit.py
```

The audit regenerates seven nested examples and 29 extraction inputs, requires exact byte
agreement, runs the independent VM, and reimports the saved clean Lean declarations. It also
tests decoder capacity, classical bandwidth, qubit capacity, borrowed-qubit overlap, and early
decode rejection. It records input hashes and refuses changes during verification. Imported
root artifacts are checked, but every transitive Lean dependency is not rebuilt by this script.
Eight extraction snapshots were refreshed to include earlier releases in their unused
ancilla-data helper. Their executed schedules did not change; all eight full small certificates
and their lower-bound module were rebuilt for the exact refreshed inputs.

The current `AUDIT.json` records 63 clean-check invocations, four sharing checks, 22 VM tests,
six compiler regressions, and 36 byte-identical regenerated files. All eight extraction resource
observations and their all-service bounds were independently imported, together with the
separate universal LP2 lower bounds.

Conditional outputs, imported syndrome inputs, and arbitrary parametric caller analysis still
need interfaces. The new compiler inference rejects these instead of assuming ready records.
Full paper resource certificates remain 0/3. The main paper path is hierarchical contracts and
symbolic loop composition, not replay of the large GE2021 reference trace.

## Check this example

Run the [VM regression](../../../ftq_vm/test_decoder_ports.py) from the repository root:

```sh
python -m unittest ftq_vm.test_decoder_ports
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
