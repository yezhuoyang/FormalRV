# Counterfactual machine: the paper machine with 1,500,000 qubits (AutoCCZ corrections, current point)

This is the cold Gidney2025 program compiled from the committed `.qppm` after the owner's switch to AutoCCZ
corrections (S-ACCX, 2026-10-09): each Toffoli window is one teleportation through a `|AutoCCZ>` state, whose
fixups become readout bases chosen after the decode, the method the paper cites for correcting teleported
Toffolis (l.1346). It replaces [`../Counterfactual_q1500k_parity/`](../Counterfactual_q1500k_parity/README.md)
(plain `|CCZ>` states, 28.42 d). The [gap study](../../Reports/GAP_ATTRIBUTION.md#6-counterfactual-measurements)
measured each step of the change.

**Result (installed VM `9dabe3ba`, 2026-10-09).** On the paper machine with `qubits` 1,500,000, every other
service limit the paper's, and an AutoCCZ factory contract of ours, the listing as compiled is **validated:
1,659,928,715,609,605 ns = 19.21 d, 1,114,390 peak qubits**.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 716 | 1,550 |
| Classical data, bits/µs | 907,694 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 372,915 | 461,136 |
| Ancilla supply, qubits/µs | 1,565,792 | 1,844,544 |
| Factories | 1 | 6 |

## What changed against the record-parity point (28.42 d)

Three costs of ours are gone. Each is measured on its own in the gap study:

| Change | Where | Runtime |
|---|---|---:|
| A dead port is read out transversally under the hot/cold layout, not measured by a merge (75 of 373 merges) | compiler `35e1e3df` | 25.84 d |
| Each Toffoli through `|AutoCCZ>`: no Clifford fixup touches the data (262 merges left) | `progc` table, Lean pins `compileKW false .auto` | 20.78 d |
| The ripple loops' first trip is split off (`peel-first`), so the adder's first cell no longer sets every trip's pitch | the staged recipe | **19.21 d** |

`N_T` and the Toffoli count are unchanged; each Toffoli now requests one `|AutoCCZ>` state instead of one `|CCZ>`.

## Status of the figures

- **VM.** Installed VM `9dabe3ba` (source sha1 `f6c2b2bf…`), in measured-services mode with table arguments
  abstracted, so every figure is an upper bound over the table ranges.
- **Compile.** `prepare_qec` at `35e1e3df`; the staged compiler built from `841514a1` with `35e1e3df`'s
  changes, whose staged-compiler sources are identical at the install commit. Every staged checker passed:
  C2 0 unverified; C5 has 34,297 separations proved, 0 not proved; C6 has 864,115 trip pairs examined,
  29 loops not compared and 91 overlapping loops left to the VM, which checked them.
- **Machine.** `paper_q1500k.machine` is `Paper/paper.machine` with `qubits` 1,500,000. Its `factory_autoccz`
  contract is ours: nine output blocks, the CCZ factory's 12 tiles plus 6 for the routing pairs, at the CCZ
  factory's 150 µs (`Tools/Staged/make_paper_machine.py`).
- **Not covered.** The `.qec` stage's Lean L4/L5 proof for `when !` and `|AutoCCZ>` is pending (as for GE2021),
  and so is the multi-family layout's. The staged `.qec` → `.sysprog` scheduler has no end-to-end Lean
  theorem. The OCaml VM does not independently require a completed route before each inter-patch gate.
  Factories are contracts.

## Files

| File | What it is | md5 of the joined text |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec` from the committed `.qppm` (joined md5 `2b38d9c2…`) | `81f028d82847a074858dae28cbe9c3f4` |
| `Gidney2025.sysprog/` | the listing as compiled, for 1,500,000 qubits | `f19ee68354656928bd8dbc4c96f44d40` |
| `paper_q1500k.machine` | the compiler's and the VM's machine (above) | |
| `vm_accx_q1500k_9dabe3ba.json` | the installed VM's verdict on the listing as compiled: `RESOURCE_VALIDATED` | |

The other inputs are those of [`../Counterfactual_q3M_cdb/`](../Counterfactual_q3M_cdb/README.md):
`yoked.qec/`, `gidney2025.sym.layout`, `spec.args`, `gadgets.sysspec` (md5 `174fddc5…`) and
`execution.cold.inputs` (md5 `8afdae63…`).

Read stage folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k_accx`. Use LF-exact inputs (for example
`git -c core.autocrlf=false archive`); a CRLF checkout changes the joined md5s.

1. **The cold `.qec`** (about 2 min).

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $C/gidney2025.sym.layout --codes-from <(join $C/yoked.qec) $(cat $C/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o cold.qec

2. **The listing** (37 min), with the staged compiler as its 4 GiB-stack copy
   (`scripts/regenerate_paper_listings.py`, `big_stack_copy`), run with the working directory inside the
   repository:

       qec_sys_staged cold.qec --machine $F/paper_q1500k.machine --system-spec $C/gadgets.sysspec \
         --maintenance background --point $C/execution.cold.inputs -o g25.sysprog --opt pack-calls,unroll-small,\
       pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,\
       layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,\
       reserve-maintenance,local-rounds,peel-first

3. **The VM verdict** (about 9.5 min, about 5 GB), with a VM built from `9dabe3ba` or later:

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $C/execution.cold.inputs

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
