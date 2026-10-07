# Source-linked extraction with a colliding round parameter

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`compiler/test/extraction_scope.ml` compiles the supplied QEC files using the accompanying
`.machine` and `.sysspec` inputs. The original parameter `rv_r` is both the number of
rounds and the starting syndrome-record index. It must remain unchanged inside each
generated extraction-loop iteration. The old binder captured that record base.

| Code | Checks per round | Physical round time | Decoder latency | n=3 peak | n=3 time |
| --- | ---: | ---: | ---: | ---: | ---: |
| [[4,2,2]] | 2 | 7700 ns | 2000 ns | 5 qubits | 25100 ns |
| Steane [[7,1,3]] | 6 | 23100 ns | 3500 ns | 8 qubits | 72800 ns |

Every check has four data operands. Reset, routing and measurement each take 1000 ns;
four CNOTs take 800 ns; each X check adds a 100-ns H. Thus an X check takes 3900 ns
and a Z check 3800 ns. The two codes have respectively one and three checks of each
kind. Round time is derived from these operations. The final atomic decoder reads
2*n or 6*n original records and is charged for that actual payload.

`Certificate.lean` reuses the existing source-linked extraction command to check exact
QEC text, code interpretation, machine/specification input agreement, physical check
words, decoder records, storage, SSA and resource admission. The [[4,2,2]] loop theorem
also quantifies over all round counts and calls the extraction gadget opaquely; its
actual syndrome argument is always n + 2*i. The printed whole-program resource and
source-linked quantum certificates use n=3. They do not certify arbitrary noisy
decoder implementations or every branch of the OCaml compiler.

The VM checks n=0,1,2,3,5, every original record and retirement, restored capture, and
payload-dependent decoder bandwidth. A sparse ideal quantum audit checks a nonzero
[[4,2,2]] syndrome and the complete eight-branch Steane instrument on |0^7>. Its expected
Steane states are computed directly from the three source X-check projectors, including
branch probabilities and signs. Removing a CNOT changes that instrument.

The same compiler test separately checks surgery with an inherited nonzero data parent,
ancilla cursor, record cursor and clock named `rv_s`. This direct surgery regression is
not a full source-linked surgery certificate.

Validation: the final targeted Lean build passes (4083 jobs), including six explicit
example theorems and both source-linked extraction/resource certificate bundles.
The complete isolated OCaml regression suite passes, and the independent VM suite
passes all 490 tests. Proofs use only the existing standard axioms, without admissions.

## Check this example

The local [Certificate.lean](Certificate.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.ExtractionScope.Certificate
python -m unittest ftq_vm.test_extraction_scope
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
