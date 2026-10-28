# Gidney2025 · historical 3M-qubit experiment (2026-10-06)

[Resource guide](../../README.md) · [Later fixed-VM replay](../Counterfactual_q1500k/README.md) · [Paper machine](../Paper/README.md)

This folder preserves the inputs for replaying the first whole-program VM result for the cold,
fused Gidney2025 program: **63.1 days and 1,329,658 peak qubits** on a counterfactual machine. See
[`RUNTIME_ATTRIBUTION.md`](../../Reports/RUNTIME_ATTRIBUTION.md), section "First whole-program VM
result, cold storage with fused lookups".

**Status: historical and provisional.** Use the [later 1.5M-qubit run](../Counterfactual_q1500k/README.md) for the latest recorded comparison, which includes the listed VM fixes. Neither run validates the paper’s one-million-qubit target.

- The VM that produced the figure (9351f04a) predates two soundness fixes: reuse by translation (I,
  `14fe0459`) and record readiness (R1/R2, `a10cb1c0`). Under the fixed VM the figure may move.
- The `.qec` was produced by a pass whose Lean proof was open at this checkpoint (below).
- The VM ran in measured-services mode with rule E (abstract table arguments) on, so the figures are
  an envelope over the listed table ranges.
- Later cold listings and proofs must be checked on their own inputs; they do not retroactively certify this point.

## Files

| File | What it is | md5 of the joined text |
|---|---|---|
| `Gidney2025_cold_fan.qec/` | the cold `.qec` stage (yoked cold storage, stream-z, fused lookups) | `55b293af3d4538577e6e16f374d5b533` |
| `g25_fan3m.sysprog/` | the listing as compiled for 3,000,000 qubits | `08b6c8860470ed200a03a87a5e09d6ac` |
| `yoked.qec/` | the cold code's definition (`YokedSurface2D_d11_w16`), input to `prepare_qec --codes-from` | `f24e7ec18d893bd5e02d46a7d5d4753a` |
| `gidney2025.sym.layout` | hot/cold block layout, input to `prepare_qec --layout` | `15bfb02e661859c04d9dfe90b1d085de` |
| `spec.args` | the `--specialize` arguments of the paper point | `bdd6c48f6e58ed370f6607cd83faff66` |
| `execution.cold.inputs` | the VM's execution inputs (`--inputs`) | `8afdae6397a6c6d96d693a586573d586` |
| `paper_q3m.machine` | the compiler's machine input: `Paper/paper.machine` as it was before `c340c115` (no `decoder_window_rounds`), with `qubits` 3,000,000 | `d76513cc39ac2d2ed9c23d89301e988e` |
| `paper_q3m_cdb.machine` | the counterfactual machine of the 63.1 d run: the same with `classical_data_bandwidth` 2,000,000 bits/µs | `886a4e7dbd1b3f651d31ae509b5019de` |
| `gadgets.sysspec` | the compiler's system spec (the cold lane's, not `Paper/gadgets.sysspec`) | `174fddc5392f085e8627d6aa4f932d0c` |
| `vm_9351f04a_q3M.json` | VM verdict on the listing as compiled: `ERROR`, `classical_data_bandwidth: reservation 943298 exceeds limit 922272` | |
| `vm_9351f04a_q3M_cdb.json` | VM verdict with that one limit raised: `RESOURCE_VALIDATED`, `runtime_upper_bound_ns` 5,455,734,410,801,514, `peak_qubits_upper_bound` 1,329,658 | |

Read the stage folders only through the shared readers: `python -X utf8 scripts/program_sources.py join DIR OUT` (from the repository root)
writes the joined file.

## Reproducing the historical checkpoint

Use Bash with Python, Git, OCaml, Dune and Zarith. From the repository root, put all generated files in scratch:

```sh
repo="$PWD"
F="$repo/FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb"
work="$repo/compiler/_scratch/g25-replay-9351f04a"
mkdir -p "$work"
cd "$work"
```

Commands below run there. They replay historical compiler/VM revisions; a current executable may produce a different verdict. MD5 values of the stored stages were checked via the shared reader on 2026-10-07. Remove the scratch directory when finished.

**Fastest replay:** skip compiler regeneration and start at step 3 with the stored listing, then run step 4.

### 1. `.qppm` to the cold `.qec`: not reproducible with the committed compiler

`Gidney2025_cold_fan.qec` came from the `fuse-fanout` pass, Part A. On 2026-10-05 that pass existed
only as an uncommitted `prepare_qec` patch, with the empty-selection proof still open at that checkpoint. A clone
cannot regenerate this stage, so it is installed here. The command, for the record (it also needs the
patched `prepare_qec`):

```sh
prepare_qec "$repo/FormalRV/Audit/Gidney2025/Gidney2025.qppm" --code surface --distance 25 \
  --layout $F/gidney2025.sym.layout --codes-from yoked.qec $(cat $F/spec.args) \
  --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair --opt fuse-cx \
  --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout --requires -o Gidney2025_cold_fan.qec
```

Here `yoked.qec` is the shared-reader join of `$F/yoked.qec`; the command is provenance for the unavailable patch, not a working regeneration recipe. Without `--opt fuse-fanout`, the committed `prepare_qec`
produces the unfused cold program, which is a different program.

### 2. `.qec` to the listing (staged compiler at `1816cd96`)

The staged compiler is committed, so this downstream step can be reproduced from the stored `.qec` and a clone containing that revision. On 2026-10-06 the command
below, run with `qec_sys_staged` built from `1816cd96`, gave the installed listing byte for byte (md5
`08b6c886…`). It took 190 minutes with a peak of 1.9 GB.

```sh
mkdir -p c1816
git -C "$repo" archive 1816cd96 compiler | tar -x -C c1816
(cd c1816/compiler && dune build ./bin/qec_sys_staged.exe)
python "$repo/scripts/program_sources.py" join $F/Gidney2025_cold_fan.qec Gidney2025_cold_fan.qec
c1816/compiler/_build/default/bin/qec_sys_staged.exe Gidney2025_cold_fan.qec   --machine $F/paper_q3m.machine --system-spec $F/gadgets.sysspec -o g25_fan3m.sysprog --maintenance background   --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks
md5sum g25_fan3m.sysprog          # 08b6c8860470ed200a03a87a5e09d6ac
```

- No `--point` was given.
- On Linux and macOS, run `ulimit -s unlimited` first. At `1816cd96` the dune file still links with the
  Windows-only stack flag, so delete the `link_flags` line of `qec_sys_staged` in `c1816/compiler/bin/dune`
  before building there.

### 3. The counterfactual machine

The VM takes the machine from the listing's `machine` line. The 63.1 d run raised one limit,
`classical_data_bandwidth`, from 922,272 to 2,000,000 bits/µs. Apply the same one-line change to a
joined copy; the installed stage stays as compiled:

```sh
python "$repo/scripts/program_sources.py" join $F/g25_fan3m.sysprog g25_fan3m.sysprog
sed '2s/classical_data_bandwidth: 922272 bits\/us/classical_data_bandwidth: 2000000 bits\/us/' \
  g25_fan3m.sysprog > g25_fan3m_cdb.sysprog
md5sum g25_fan3m_cdb.sysprog      # 22b381a7ed6df63b076268e58131cbd7
```

### 4. The VM at `9351f04a`

```sh
mkdir -p vm9351
git -C "$repo" archive 9351f04a ftq_vm/ocaml | tar -x -C vm9351
dune build --root vm9351/ftq_vm/ocaml ./resource_vm.exe
FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
  vm9351/ftq_vm/ocaml/_build/default/resource_vm.exe g25_fan3m_cdb.sysprog \
  --inputs $F/execution.cold.inputs --validate-resources --json
```

- Expected: the JSON of `vm_9351f04a_q3M_cdb.json` (`RESOURCE_VALIDATED`,
  `runtime_upper_bound_ns` 5,455,734,410,801,514 = 63.1 d, `peak_qubits_upper_bound` 1,329,658), in
  about 5 minutes with a peak of about 4.3 GB.
- On `g25_fan3m.sysprog` as compiled, the same command gives `vm_9351f04a_q3M.json`.
- Running the current VM (`$repo/ftq_vm/ocaml` at HEAD) on the same file shows the effect of the later
  soundness fixes.

## Interpretation limits

The raised classical bandwidth was needed for this historical reservation envelope; the later fixed-VM, maintenance-aware schedule fits the unchanged bandwidth. Do not present this old refusal as a demonstrated bandwidth defect in the paper. Both the source-to-cold-stage proof boundary and the independent route-before-gate validation limit remain material; see the [paper gap table](../../../README.md#gaps-assumptions-and-differences).

**Listing.** The compiled listing `g25_fan3m.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
