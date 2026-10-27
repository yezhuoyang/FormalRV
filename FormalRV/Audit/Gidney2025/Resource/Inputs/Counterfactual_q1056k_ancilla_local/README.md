# Logical-ancilla rounds without routes: 1,056,000 qubits

No longer the current point: [`../Counterfactual_q1048k_prompt_releases/`](../Counterfactual_q1048k_prompt_releases/README.md) is this recipe with the staged option
`prompt-releases` (14.68 d on 1,048,000 qubits, peak 1,047,739).

This is [`../Counterfactual_q1055k_local/`](../Counterfactual_q1055k_local/README.md) with the extraction
rounds of the logical-ancilla blocks also taken as local to their block, so their gates request no route
(owner decision 2026-10-11: this point was the current one until 2026-10-12).
- **Why it was not so before.** A round on one planar patch needs no route (the staged option
  `local-rounds`) where the compiler's round-block check proves that the calling gadget holds the round's
  block as one encoded block until the round ends. The check did not prove 18 calls of the logical-ancilla
  round helper, 14 in `powerProductRelease` and 4 in `tailAfterPrimes`, and a helper keeps every route when
  one of its calls is not proved.
- **What changed.** Two additions to the check (compiler `5e6ae851`,
  [passes document, F68](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)); the program, the cold `.qec`
  and every other compiler pass are the same.
  - `powerProductRelease` lays its blocks out in k rows of 2^(k-1) - 1 slots. That a row's block lies below
    the blocks requested after the rows needs the product of two facts the check already had; it now forms
    that product.
  - `tailAfterPrimes` requests each trip's blocks among the ancillas that two calls earlier in the trip used.
    That the calls of the trip before are over when a trip requests its blocks is now compared on the printed
    times, which all start with one symbolic term; it was compared on a literal bound, which was 0.
  All 294 calls of the logical-ancilla round helper are proved, with the 183 data calls: no round helper of
  the surface code is routed, and `keep-routes` is not used.
- **What it costs.** Rounds that no longer queue for the routing service overlap more: 1,311 more qubits are
  live at the peak. Compiled for 1,055,000 qubits the VM refuses the listing (`CAPACITY_NOT_ADMITTED`:
  reservation 1,055,525). The machine is raised to 1,056,000 qubits; every other field is the same.

**Result (VM at `33982b32`).** On 1,056,000 qubits (`local_q1056k.machine`) the listing as compiled is
**validated: 1,269,245,457,103,649 ns = 14.69 d, 1,055,525 peak qubits**, one factory at a time, 1,167
decoders at the peak. That is 5.6% over the paper's one million qubits (the point before: 5.4%).

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| the stream point (both surface round helpers routed; the program before the repair) | 16.11 d | 64.30 s | 1,050,388 | 1,051,000 |
| data rounds without routes ([`../Counterfactual_q1055k_local/`](../Counterfactual_q1055k_local/README.md)) | 15.39 d | 61.29 s | 1,054,214 | 1,055,000 |
| this point (no surface round routed) | **14.69 d** | 58.50 s | **1,055,525** | 1,056,000 |

The run time falls by 4.56% (1,329,924,602,133,029 ns at the point before, as re-recorded for soundness
finding S15) and the peak rises by 0.12%.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,167 | 1,550 |
| Classical data, bits/µs | 874,818 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 322,960 | 461,136 |
| Ancilla supply, qubits/µs | 1,387,160 | 1,844,544 |
| Factories | 1 | 6 |

The routing service is still reserved to its limit by what keeps routes: the rounds of the yoked cold
storage and every gate between blocks.

## Status of the figures

- **Cold `.qec`.** [`../Counterfactual_q1055k_local/Gidney2025.qec/`](../Counterfactual_q1055k_local/README.md)
  (joined LF md5 `d425578f`), not copied here.
- **Compile.** The staged compiler at `5e6ae851`, at the instance `../Instance/rsa2048.inputs`, with the option
  list of `Counterfactual_q1055k_local` less `keep-routes`, in one pass. Every staged checker passed: C2 0
  unverified (36,023 helper checks, 206 merges); C5 38,013 separations, 0 not proved; C6 1,402,771 trip pairs
  examined, 29 loops not compared, 92 left to the VM, 0 not proved; the round-block check: 183 data
  calls inside the hot family's extent and 294 logical-ancilla calls on a block the calling gadget holds, 0
  not proved.
- **Guards.** Each of the listing's 106 guarded blocks starts at or after the end of its selector's read
  (soundness finding S15, compiler fix `7a7f335c`).
- **VM.** The resource VM at `33982b32`, at the same instance file, in measured-services mode, table
  arguments abstracted.
- **What the round-block check's verdict rests on.** For a logical-ancilla round call: the calling gadget
  requests the block as one encoded block (`request_ancilla ... patch`) before the call, and every operation
  of the gadget that may give ancillas back is proved apart from the block in space, or after the call's end,
  or over before the block's request, in the call's own trip and in every other trip of the loops around it.
  The proofs are the compiler's own (`Sysc_listing.round_blocks`, with the facts of `Sysc_prove`); the Lean
  side has the facts themselves (`FormalRV/Compile/SysPasses/ProverFacts.lean`), not the check. The VM of
  this verdict does not check a round's locality: a listing whose helper wrongly lost its routes would be
  under-charged for routing, and this check is what stands against that.
- **Carried conjuncts, streamed decodes, proof.** As at
  [`../Counterfactual_q1055k_local/`](../Counterfactual_q1055k_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1056k.machine` | `../Counterfactual_q1055k_local/local_q1055k.machine` with `qubits` 1,056,000 | `805089927498dd7ad2f66842ba9f2567` |
| `Gidney2025.sysprog/` | the listing as compiled | `7e99a06d2512e81408cfaad9cae57b7f` |
| `vm_local_q1056k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

The cold `.qec` and `spec.args` are `../Counterfactual_q1055k_local/`'s; `yoked_ws.qec/`, `gidney2025.layout`
and `gadgets.sysspec` are `../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`L=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1056k_ancilla_local`. Use LF-exact inputs.

1. **The cold `.qec`**: step 1 of `Counterfactual_q1055k_local`, or the join of `$L/Gidney2025.qec`.

2. **The listing** (about 4.5 min), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository. The option list is `Counterfactual_q1055k_local`'s without `keep-routes`:

       qec_sys_staged cold.qec --machine $F/local_q1056k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes

   `SYSC_L2B_ALL=1` prints every round call the round-block check does not prove (none).

3. **The VM verdict** (about 5 min):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
