# The paper's machine: 1,000,000 qubits, the yoked workspace not charged

This is the cold Gidney2025 program compiled from the committed `.qppm` for the paper machine at its own
1,000,000 qubits (`../Paper/paper.machine`). In this program the phase gradient lives on the discrete-log
register's blocks (owner decision 2026-10-10; Lean repaired in `bdd1c8cc`). It replaces
[`../Counterfactual_q1500k_accx/`](../Counterfactual_q1500k_accx/README.md) (19.21 d, which needed 1,500,000
qubits). The [gap study §3.4](../../Reports/GAP_ATTRIBUTION.md#34-on-the-papers-machine-1000000-qubits-measured-2026-10-09)
records how the point was found and attributes its qubits against the paper's.

**Result (installed VM `9dabe3ba`, 2026-10-10).** On the paper machine, the listing as compiled is
**validated: 1,629,848,364,870,939 ns = 18.86 d, 994,486 peak qubits**, 5,514 under the limit. No machine
field is raised. The only contract of ours is `factory_autoccz`, as at the previous point.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 618 | 1,550 |
| Classical data, bits/µs | 819,726 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 315,123 | 461,136 |
| Ancilla supply, qubits/µs | 1,326,176 | 1,844,544 |
| Factories | 1 | 6 |

## What changed against the 1.5M point (19.21 d)

| Change | Where | Effect |
|---|---|---|
| The phase gradient serves only the final frequency measurement, after the modular exponentiation has returned the discrete-log register to \|0⟩. It now sits on that register's first `gradBits` rail-1 cells (`gradBase = dlogBase`). The separate gradient region `[0, expBase)` is gone | `.prog` specs of `main`, `gGradientPrep` and `gQftMeasure`; Lean `bdd1c8cc` | 415 hot blocks instead of 511; maintained baseline 950,641 instead of 1,070,545 |
| Every authored gadget is packed within the room the program leaves (1,000,000 − 950,641 = 49,359). The loose system specification gives each gadget `qubits: 10¹²` | staged option `program-room` (`c7a47bb1`) | the program's own peak stays at 43,845 |
| The round helpers that keep their routes are named up front, so the compile runs one pass instead of two | staged option `keep-routes` | 23 min instead of about 40 |

The runtime is 0.35 d below the previous point's. The listing has 206 merges instead of 262: the separate
gradient family and its gadget copies (`__Hot1`) are gone. This run does not split the 0.35 d by cause.

## Status of the figures

- **VM.** Installed VM `9dabe3ba` (source sha1 `f6c2b2bf…`), in measured-services mode with table arguments
  abstracted. Every figure is an upper bound over the table ranges.
- **Compile.** `prepare_qec` and the staged compiler at `c7a47bb1` (the staged compiler's sources are
  unchanged by `bdd1c8cc`; `ec78cce7` is byte-identical on the corpus). Every staged checker passed:
  - C2: 32,030 helper checks and 206 merges, 0 unverified;
  - C5: 34,020 separations proved, 0 not proved;
  - C6: 1,057,088 trip pairs examined, 29 loops not compared, 92 overlapping loops left to the VM,
    0 not proved;
  - C6 capacity: every scheduled segment within the machine's services and the live-ancilla budget.
- **Proof.** The `.prog` → `.qppm` stage is proved for this program: `FormalRV.Targets.Gidney2025` builds,
  and every `#verify_clean` is accepted. The `.qppm` → `.qec` chain has no Lean L4/L5 rule yet for `when !`
  and `|AutoCCZ>`, nor for the multi-family layout. The staged scheduler has no end-to-end Lean theorem.
  Factories are contracts.
- **Not charged.** The yoked code's outer checks are measured on one ancilla each, not through the extra row
  and column of workspace patches that yoked surface codes use. Charged, the program needs 1,050,388 qubits
  and the paper machine refuses it: [`../Counterfactual_q1051k_ws/`](../Counterfactual_q1051k_ws/README.md),
  the current point since 2026-10-10.

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec` from the committed `.qppm` (joined md5 `8e43c2fc…`) | `3448f8640db3bf6556e04bb0ab6b1f34` |
| `Gidney2025.sysprog/` | the listing as compiled, for 1,000,000 qubits | `09d6efeae71adbebcb060c6b68cac236` |
| `paper.machine` | the compiler's and the VM's machine, identical to `../Paper/paper.machine` | `99fe35c6…` |
| `gadgets.sysspec` | `Tools/Staged/make_paper_machine.py`'s loose system specification for this `.qec` | `cb8b7d5d…` |
| `gidney2025.layout` | the hot/cold layout: cold exponent `[0, expBase + m)`, one hot family above it | `5f214494…` |
| `spec.args` | the point's specialization (every base 96 below the previous point's, `gradBase = dlogBase = 1280`) | `b231e3c6…` |
| `execution.inputs` | the execution point; `recBase` and `recTop` 96 below the previous point's | `f4e9cabc…` |
| `vm_paper_q1M_9dabe3ba.json` | the installed VM's verdict: `RESOURCE_VALIDATED` | |

The yoked code is `../Counterfactual_q3M_cdb/yoked.qec/`. Read stage folders only through
`python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/PaperMachine_q1M`. Use LF-exact inputs (for example
`git -c core.autocrlf=false archive`); a CRLF checkout changes the joined md5s.

1. **The cold `.qec`** (about 2 min).

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $F/gidney2025.layout --codes-from <(join $C/yoked.qec) $(cat $F/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o cold.qec

2. **The listing** (23 min, about 8 GB), with the staged compiler as its 4 GiB-stack copy
   (`scripts/regenerate_paper_listings.py`, `big_stack_copy`), run with the working directory inside the
   repository:

       qec_sys_staged cold.qec --machine $F/paper.machine --system-spec $F/gadgets.sysspec \
         --maintenance background --point $F/execution.inputs -o g25.sysprog --opt pack-calls,unroll-small,\
       pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,\
       layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,\
       reserve-maintenance,local-rounds,peel-first,program-room,\
       keep-routes=surfaceRound__Surface+surfaceRoundLogicalAncilla__Surface

   Without `keep-routes` the compile runs twice and numbers its bound variables after the discarded first
   pass, so the listing differs from this one only by those names.

3. **The VM verdict** (about 9.5 min, about 5 GB), with a VM built from `9dabe3ba` or later:

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $F/execution.inputs

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
