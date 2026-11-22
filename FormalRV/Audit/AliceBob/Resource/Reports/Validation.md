# Validation receipts, 2026-11-16

[Resource findings](../README.md) · [Layer runtimes](../Runtime/README.md) · [Runtime attribution](RUNTIME_ATTRIBUTION.md) · [Guide](../../README.md)

Target: the RSA-2048 estimate of [arXiv:2610.37839v1](https://arxiv.org/abs/2610.37839) on the
repetition-cat chip at distance 15. The audit is incomplete: the paper model, a logical program, its
measurement-level and encoded stages, and a system listing with the resource VM's verdict on the
machine of the seven-audit standard; the paper's factories, error fits and simultaneous lattice surgery
are not checked ([findings](../README.md)). These receipts are of the
resource side: the layer runtimes, the listing and its point. The stages are at the audit root; the
machine and the recipe are in [Inputs/Standard](../Inputs/Standard/README.md); the semantic receipts
are in [Semantic](../../Semantic/README.md). The LDPC-cat chip's stages (`AliceBobLdpc.{prog,qppm,qec}`),
its machine, listing and verdict (11.57 days a run on 23,619 qubits) have their own receipts in
[Inputs/Standard_ldpc_cat](../Inputs/Standard_ldpc_cat/README.md), the staged compiler's `cover-overlap`
line among them (52 covers in 36 units, no two that may face one qubit alive at once); no layer runtime
and no paper point is computed for that chip.

The tools were built from a clean archive of `ac842f1e8` (`git archive HEAD compiler ftq_vm`, OCaml
5.3.0, the opam switch's `dune`): `export_hierarchy.exe` md5 `cffdaa2f49999f252dc188e0ca0cc241`,
`qec_sys_staged.exe` md5 `3bb5c8ad522b2a2ee5da0338226e081e`.

| Check | Result and scope |
|---|---|
| `alicebob_cases.exe` (from `compiler/`) | `alicebob_cases: all checks pass`: the replay of the paper's closed forms against its published figures, the shot of 24,926,790,112 cycles among them, and the program's Toffoli count. |
| `export_hierarchy --hrs both` / `--hrs pin` on `Resource/Runtime/AliceBob.prog.runtime` | `ESTABLISHED`: the program's longest path, 18,753,241,878,000 ns (5.209 h), every one of the 824,213,094 source Toffolis scheduled (302,476,076 at the adder service, 521,737,018 at the lookup service), 2.4 s, 0.2 GB ([Runtime](../Runtime/README.md)). Before the planner kept every dependency across units (17 November 2026) the same walk gave 17,553,230,730,000 ns. |
| The same on `AliceBob.qppm.runtime` | `ESTABLISHED`: 98,920,823,407,000 ns (27.478 h) on `AliceBob.qppm` (md5 `4819be2f0397a4a932770e903d15c5b5`; before that change 96,736,099,630,000 ns); 60,401,732,865 joint measurements, 57,929,093,583 `\|Y+⟩` preparations, 824,213,094 CCZ-type preparations and 2,071 rotation T steps scheduled, the last two equal to the stage's census; 42 s, 0.7 GB. |
| The same on `AliceBob.qec.runtime` | Without a walk option: `NOT_ESTABLISHED: longest path: parallel plans are composed by their dependencies, not declared` (5.4 s). With `walk loop-runs`: `ESTABLISHED`, 50,216,930,236,000 ns (13.949 h) on `AliceBob.qec` (md5 `0eb64bb1a611a6a2e2d5a5cf225f0f4e`; before that change 49,734,322,623,000 ns), 824,213,094 CCZ requests against the same source census, 3.8 s, 0.6 GB. |
| The same on `AliceBobLdpc.prog.runtime`, `AliceBobLdpc.qppm.runtime` and `AliceBobLdpc.qec.runtime` (the LDPC-cat chip) | `ESTABLISHED` three times: 18,753,241,878,000 ns (5.209 h), 103,478,972,103,000 ns (28.744 h) on `AliceBobLdpc.qppm` (md5 `cb21704e44d7cce089d949053f0516cd`; 41 s, 0.5 GB) and, with `walk loop-runs`, 113,394,521,225,000 ns (31.498 h) on `AliceBobLdpc.qec` (md5 `f61ea7e3bb6c5916e945bc6c08f9cfb3`; 116 s, 11.8 GB), its 824,213,094 `\|CCZ⟩` requests equal to the source census. Before the walk read a covering family the encoded stage was refused: `NOT_ESTABLISHED: source events: unsupported QEC construct in timed macro gLoop1`. The six reports are of the binary with md5 `481f37eb` (a clean archive of `2b847179d`). Two cuts of one stage still differ by at most 0.34%, the finer the higher ([Runtime](../Runtime/README.md#the-cut-of-a-stage-into-units)). |
| `export_hierarchy --expected-attempts . Reports/HierarchicalRuntime/<stem>.expected_attempts.json Resource/Runtime/<stem>` for `AliceBob` and `AliceBobLdpc` | Both saved, every row `ESTABLISHED`. System rows: `Λ` = 0.1797, at least 0.1044 an attempt, 9.57 expected attempts and 5,385.8 h for the repetition-cat chip; `Λ` = 1.6996, at least 0.0228, 43.77 attempts and 12,155.6 h for the LDPC-cat chip. The two `.success` files give the reported 0.974 and 0.938 by the tool's formula ([Runtime](../Runtime/README.md#success-probability-row-by-row)). `shot_count_cases` checks the two rate records against the paper's fits. |
| `lake build FormalRV.Audit.AliceBob.Resource.Runtime.HierarchicalRuntime` | Exit 0 (3,289 jobs, 14 s): the services, the bounds, the days and the gaps of the table, with the standard axioms only (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`). `FormalRV/Targets/AliceBob.lean` imports the module. |
| `python3 scripts/check_duplication.py` | Every guard passes. |
| `python3 scripts/check_audit_layout.py` | `PASS`, no errors. The script checks four paper folders (CainXu2026, Gidney2025, GidneyEkera2021, Textbook); this audit is not among them. |
| `program_sources.py join FormalRV/Audit/AliceBob/AliceBob.sysprog`, and the same on `AliceBob.qec` | The listing: 1,356,114 bytes, md5 `fe23439b845cf62bd65bab138135c6ae`, the md5 the stored verdict and the standard's README name. The encoded stage: 330,968 bytes, md5 `0eb64bb1a611a6a2e2d5a5cf225f0f4e`. |
| `qec_sys_staged AliceBob.qec --machine Resource/Inputs/Standard/AliceBob.machine --maintenance background --point Resource/Inputs/Instance/rsa2048.inputs --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,layered-rounds,factory-holds,derive-contracts,cat-gates,cat-rotations-outside --report REPORT -o OUT.sysprog` | The installed listing byte for byte (md5 `fe23439b`); program contract 318,846 qubits and 2,025,009,740,062,490 ns; 379 s, 5.64 GB. The report names its inputs by md5 only: the encoded stage `0eb64bb1`, the machine `5db0555a` and the inputs `5d486b70`. |
| The stored verdict, [`Inputs/Standard/vm.json`](../Inputs/Standard/vm.json) | **`RESOURCE_VALIDATED`**, runtime 2,025,009,740,062,490 ns (23.44 days), peak 50,971 qubits, `--require-specs`, on the listing at the audit root; its provenance names the listing, machine and inputs above and the VM sources of the tree (`resource_vm.ml` sha1 `0a2ebfcc`, `symsum.ml` sha1 `0ef7819a`). Not run again here. The System row of the hierarchy is this verdict ([`AliceBob.system.json`](HierarchicalRuntime/AliceBob.system.json)). |
| `point_folder install-paper`, then `point_folder verify … --paper` | `INSTALLED`, verdict `RESOURCE_VALIDATED`; `PASS` at levels 1 and 2, and at level 3 with `--rerun` (the VM run again prints the stored verdict). See below. |

## The paper point

[`Resource/Reports/PaperPoint/`](PaperPoint/) is the paper point: `point_folder install-paper` writes it together
with the paper's listing as a stage folder in the machine layout, at the path its `--stage` names. The listing
at the audit root, `AliceBob.sysprog/`, is in that layout: its header member and `sources` name the member
`AliceBob.machine`, the machine declaration; the joined text is `fe23439b`.

With the machine, the inputs, the VM sources of the tree, the compile report of the row above and the stored
verdict:

```text
point_folder install-paper FormalRV/Audit/AliceBob/Resource/Reports/PaperPoint --root . \
  --stage FormalRV/Audit/AliceBob/AliceBob.sysprog \
  --machine FormalRV/Audit/AliceBob/Resource/Inputs/Standard/AliceBob.machine \
  --inputs FormalRV/Audit/AliceBob/Resource/Inputs/Instance/rsa2048.inputs \
  --listing FormalRV/Audit/AliceBob/AliceBob.sysprog --compile-report REPORT \
  --vm-json FormalRV/Audit/AliceBob/Resource/Inputs/Standard/vm.json
```

`INSTALLED`, verdict `RESOURCE_VALIDATED`; `point_folder verify … --paper` then gives `PASS` at
levels 1 and 2 (the stored files agree with each other and the verdict names the tree's VM sources).
Level 3 holds as well: `point_folder verify … --paper --rerun resource_vm.exe` runs the VM again with
the two variables the stored verdict records (`FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`,
`FORMALRV_VM_STRUCTURE_LIMIT=4000000000`) and the VM prints the stored verdict (`PASS`, "the VM was
run again and printed the stored verdict (level 3)", 8 s; VM binary sha1 `a9f5c1fb…`, built from
`resource_vm.ml` `0a2ebfcc`). Without those variables the VM was stopped after 10 minutes, at a
resident size of 15 GB, with no verdict.

The point's `.gitattributes` lines (`-text` for the point folder, the listing's stage folder and the inputs)
are in the repository's `.gitattributes`, as the other audits' are.
