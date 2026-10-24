# Textbook Shor and Gidney–Ekerå 2021 on one architecture, one compiler and one machine (2026-10-16)

This is the matched comparison behind the ResourceVC paper's Sec. IV E, "Co-design: two algorithms on one
architecture" (Table III), and SI Sec. D 3 (Table S18); ResourceVC commit `d0356e7`. Both programs
were compiled by the staged compiler at `5d5a84ae` and judged by the same VM. Everything except the algorithm is
the same:
- the distance-27 surface code;
- lattice surgery;
- the AutoCCZ, CCZ and T factory contracts;
- the 25 options of the Gidney–Ekerå paper point (`../../../../GidneyEkera2021/Resource/Reports/PaperPoint`);
- the machine.

The machine is `../../Inputs/register_tiles.machine` (md5 `2bad7922`): the title machine plus one distance-27
tile per logical qubit beyond Gidney–Ekerå's, 30,064,832 qubits.

| | Gidney–Ekerå 2021 | Textbook Shor | Ratio |
|---|---:|---:|---:|
| Code-level stage (joined md5) | `GE2021.qec` `efbc1648` | `Textbook.qec` `af3faef7` | |
| Point | `RuntimeGap/execution.inputs` `5cddf520` | `rsa2048.inputs` `12bf2b8b` | |
| Listing md5 | `85772763` | `be71c8aa` | |
| VM verdict | RESOURCE_VALIDATED | RESOURCE_VALIDATED | |
| Runtime bound (ns) | 1,229,886,184,782,823 (14.23 d) | 337,036,797,172,671,896 (3,900.9 d) | **274** |
| Peak physical qubits | 17,737,805 | 27,788,191 | 1.57 |
| Factories, decoders reserved | 27, 13,041 | 27, 18,875 | |
| AutoCCZ states (= Toffolis) | 2,714,641,288 | 1,582,217,736,192 | 583 |
| \|Y+⟩ requests | 3,263,976,709 | 550,549,230,017 | |
| Compiled time per Toffoli | 453 µs | 213 µs | 0.47 |
| Block-rounds | 10,874,530,802,099,119 | 5,152,925,648,864,041,534 | |
| Expected failures, 10⁻¹⁵ per logical-qubit round at d = 27 | 10.9 | 5,153 | 474 |
| Distance for < 1 expected failure, schedule held fixed | 31 (0.109) | 35 (0.515) | |
| `record_rewritten_before_read` | 0 | 0 | |
| Compile on an Apple M5 (24 GB) | 19 min, 9.5 GB | 66 min, 11.6 GB | |
| VM | 414 s, 4.6 GB | 126 s, 2.1 GB | |

The VM ran with `--validate-resources --require-specs`, the mode of the Gidney–Ekerå paper point; VM source
sha1 `b2e1ff91`. The textbook AutoCCZ count equals the Lean bound `shCEfree_ceil_rsa`, because the compiler and
the VM charge every constant bit as set.

**Title machine.**
- The Gidney–Ekerå listing compiled for `paper_title.machine` reproduces the paper point byte for byte (md5
  `48ca8503`, `ge2021_title.compile.report.json`). On the 30M machine its bound is 262,803 ns shorter, with the
  same peak. The extra tiles do not help the optimized program.
- The textbook program is refused there before scheduling, after 20 minutes of front-end passes in 10.9 GB
  (2026-10-16, same compiler and options): `C6 (machine qubits) refused: the data register (11949039 qubits)
  and the measure qubits of its maintained blocks (11932648) are 23881687 qubits, above the machine's
  19248768, before any ancilla is requested`. Its background maintenance would also reserve 16,391 decoders
  (one per block, as on the 30M machine), against the title machine's 12,276.

**Change from the stored listing `55aa870c`.** That listing was compiled before `52fb3677`, when each |Y+⟩ was
prepared by the `encodeYPlus` circuit. Now each |Y+⟩ is a request to the machine's `spec factory` (135 µs,
142,688 qubits of workspace). The effects:
- The runtime changes by 0.003%: the modular additions keep their timing, and the inverse transform grows from
  6.18 h to 8.58 h.
- The peak grows from 26,061,827 to 27,788,191 qubits.
- The factories held at once grow from 10 to 27.

The figures in `../../README.md` (10.68 years, 292× against 13.37 d at compiler `da7d0124`) predate both this
change and admission control. The ratio at the current compiler is 274×.

**Unchanged floors (Lean, `../../Logical/SystemBounds/TimeFloors.lean`).** These hold for any schedule:
- the magic states take 76.8 days at the Toffoli floor and 88.3 days at the ceiling, against 3.64 h for
  Gidney–Ekerå;
- the control wire takes 369.7 days.

Without logical error, the textbook run succeeds with probability at least 1.107 × 10⁻³, so at most 904 shots
are expected (`expected_shots_of_the_stage`).

## Reproduce

From the repository root at `5d5a84ae` or later with the same compiler, with `OPTS` the 25 options in the
compile reports:

    FORMALRV_HEAP_BUDGET_MB=8000 OCAMLRUNPARAM=s=8M,o=60 qec_sys_staged.exe FormalRV/Audit/Textbook/Textbook.qec \
      --machine FormalRV/Audit/Textbook/Resource/Inputs/register_tiles.machine --maintenance background \
      --point FormalRV/Audit/Textbook/Resource/Inputs/rsa2048.inputs -o textbook.sysprog --report r.json --opt $OPTS
    qec_sys_staged.exe FormalRV/Audit/GidneyEkera2021/GE2021.qec \
      --machine FormalRV/Audit/Textbook/Resource/Inputs/register_tiles.machine --maintenance background \
      --point FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs -o ge2021.sysprog --opt $OPTS
    OCAMLRUNPARAM=s=8M,o=60 resource_vm.exe LISTING --json --validate-resources --require-specs --provenance \
      --machine MACHINE --inputs POINT

The listings (8 and 7 MB) are not stored. The md5s above identify them.
