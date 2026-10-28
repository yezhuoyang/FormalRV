# Actual Cain–Xu code extraction: native resource audit

These are concrete LP24 and BB18 syndrome-extraction implementations, compiled
from explicit `.qec` matrices with the native OCaml compiler and checked by the
independent OCaml VM. They are **components, not a full RSA-2048 execution**.
No Lean build or proof is used in this audit. [Current full-program findings](../../../../CainXu2026/Resource/README.md) have a separate scope.

The LP24 seed is read against `Library/2603.28627/source/main.tex`, equation
`seed_lp24`: a 3-by-7 monomial matrix over a length-91 circulant ring. It gives
5,278 data qubits, 1,911 X checks and 1,911 Z checks, all of weight 10. The
1,480 logical X/Z pairs are reused from `LP24BasisImport.lean` as numerical data.
The native compiler checks stabilizer commutation, signed rank, logical/check
commutation and the complete symplectic logical pairing; importing the numbers
does not bypass those checks.

BB18 uses the paper's length-31-by-4 bivariate polynomials, giving 248 data
qubits, 124 X checks and 124 Z checks of weight 6. The generated checks are
compared row-for-row with the existing concrete BB18 declaration in
`FormalRV/QEC/Codes/BB18.qec`; its ten logical pairs are reused and checked.
This declaration was preserved before deleting the incomplete architecture exercise.

The paper states **distance upper bounds** of 24 and 18. These inputs use those
numbers as selected repetition counts, without claiming a proved protection
distance, a noise threshold, or a fault-tolerance result for the emitted circuit.

## Recorded component resource bounds

| Code | Rounds | Peak physical qubits | Reservation horizon, including final decode |
|---|---:|---:|---:|
| LP24 | 1 | 8,147 | 3,828,147,000 ns |
| LP24 | 24 | 8,147 | 91,852,528,000 ns |
| BB18 | 1 | 436 | 250,373,000 ns |
| BB18 | 18 | 436 | 4,489,714,000 ns |

Every value is conditional on the explicit machine in `input.machine`, copied
from the existing Cain–Xu surface-7 component: 11,033 total qubits, 16 gate
slots, four decoder slots, and 1 bit/us or qubit/us for each of the three
bandwidths. These are fixed engineering assumptions, not measurements recovered
from the paper. Primitive durations remain explicit; no `cycle_ns` or
`factory_tiles` input is introduced. These extraction components do not request
magic states or instantiate a factory.

The compiler searches three scheduling priorities for each extraction helper.
Calls and repetition loops remain in the output. LP24's 24-round case represents
1,330,057 instructions through 55,423 visited summary nodes and one called gadget
instance. BB18's 18-round case represents 46,873 instructions through 2,608 nodes.
The service profile reserves its authored capacity throughout each call; it is
not an instantaneous utilization measurement. The written smoke-test budgets
are admission ceilings; the table reports the tighter body-derived bounds.

Recorded local measurements: LP24 compilation about 14 seconds; VM admission
about 12–16 seconds (a separate one-round run took 6.3 seconds). BB18 compilation
about 0.8 seconds; VM admission about 0.12 seconds. Timings depend on workstation
load. The same LP24 VM checks previously took about 52 seconds, and compilation
previously exceeded 180 seconds.

## Validation and reproduction

The resource VM's verdicts on the BB18 listings are cases of its test
([cainxu_code_blocks.cases](../../../../../../ftq_vm/ocaml/test/cases/cainxu_code_blocks.cases)).
Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_paper_code_constructions
```

The cases hold the one-round and the 18-round BB18 listing, which the VM validates at
250,373,000 ns and 4,489,714,000 ns with 436 qubits and no protocol finding, and seven
altered versions of the one-round circuit, which it refuses: insufficient qubits, no
decoder, zero classical, routing or preparation bandwidth (`CAPACITY_NOT_ADMITTED`), a
longer gate duration (`QUBIT_BUSY`), and an omitted ancilla release (`ANCILLA_LEAK`).
The LP24 listings (`extraction.sysprog`, `repeated.sysprog`) are not cases yet: the
Cain–Xu lane adds them with its pending change to those listings.

`AUDIT.json` in each code directory was written by
`scripts/vm_audits/audit_cainxu_code_blocks.py` and records the QEC, SysProg, machine,
specification, primary-paper, basis, compiler and evaluator hashes and the verdicts of
that run, the fourteen rejections of both codes included;
`compiler/examples/multicode/check_actual_codes.py` reads its `qec_sha256`.

The sparse LP construction is compared with an independent dense
polynomial-tensor/circulant implementation on forty small instances. Packed
logical parity is compared with both earlier sparse and dense implementations,
including mixed/signed Paulis and 5,278-bit operands. Last-use indexing is
compared with the previous conservative scan; unsupported alias/control shapes
retain that scan. These are executable tests, not a proof that no bugs exist.

## Remaining paper boundary

The PPM-first fixed-layout path now supports heterogeneous code families and a
generic logical transfer built from existing measurements and corrections. See
[its scope](../../../../../../docs/design/MULTICODE_LAYOUT.md). The paper's
memory–processor bridge/surgery circuits and the complete RSA workload using
these two codes have not been lowered and resource-admitted. Standalone extraction does not
include other simultaneously resident blocks, their maintenance, operation-zone
workspace or factory output lifetimes. Therefore these numbers cannot be summed
into a justified full-paper runtime or used as a full-paper gap factor.

Magic production may be an explicit VM system call, as requested. Its output
type/count, latency, factory slots, physical output/workspace and release must
remain declared; the permission does not supply an implementation for missing
memory or surgery operations.
