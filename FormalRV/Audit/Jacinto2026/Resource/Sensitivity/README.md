# Jacinto 2026: the machine points

[Back to resource findings](../README.md)

The index of this paper's machine points (`docs/design/PROGRAM_STAGE_FOLDERS.md`, "Machine
points"). The paper point is the monolithic column on the machine of the seven-audit standard
([PaperPoint](../Reports/PaperPoint/), machine in [Inputs/Standard](../Inputs/Standard/README.md), inputs in
[Inputs](../Inputs/README.md)), installed by `point_folder install-paper --replace`. The other points vary
`monolithic.machine`, the machine before the standard, and tighten services that the paper leaves unstated: the decoders and their input rate, the
classical, ancilla and routing bandwidth and the route latency, and in one point the factories. Each
folder holds its machine, the paper point's execution inputs (`inputs.ref.json`), the compiler's
report, the listing and the VM's verdict, or only the report of a refused compile.

Every listing is compiled by the staged compiler at `b18dd39a3` from `Jacinto2026.qec` with the paper
point's 27 options. Where the VM refused a first plan with `CAPACITY_NOT_ADMITTED`, the machine was
compiled again with the compiler's `<service>-headroom=K` option, K at least the excess. The verdicts
were the VM's at `0e7da3f5b` (resource_vm.ml sha1 `36c8cf47`). On 3 November 2026 the four points with a listing were rerun on the VM of record (`resource_vm.ml` sha1 `070b95d3`, the #28 fix) and reinstalled by `point_folder install`: the same verdicts, runtimes and peaks, 692–810 CPU-s and 12–13 GB footprint each. On 6 November 2026 they were rerun on the VM of record `3e1d8ee4`: the same verdicts, runtimes and peaks, 795–1,053 CPU-s and 12–13 GB footprint each, and `source_record_reads` "not shown written" (at most 2,625,059,092 bits, none refused; the listings predate the source-record stores of f0391c323). On 9 November 2026 they were rerun on the VM of record `0a2ebfcc` with `OCAMLRUNPARAM=s=8M,o=40`, a memory setting: the same verdicts, runtimes, peaks and `source_record_reads`, 763–880 CPU-s and 7.6–8.1 GB footprint each; in each the contract of `jcMultiplication` counts 31 instances where it counted 30. `point_folder verify <point> --root . --rerun RESOURCE_VM` runs it again.
ResourceVC's supplement (table `j26-tightened`) also lists six machines that were compiled but not
judged by the VM (gate slots, ancilla bandwidth and classical bandwidth near the maintenance floor,
GE2021's classical bandwidth alone, 9,000 decoders, one factory); they have no folder here.

Background maintenance of the 8,280 distance-35 blocks reserves 8,280 decoders, 9,869,760 gates,
30,404,160 bits/us of classical bandwidth and 40,538,880 qubits/us of ancilla bandwidth (1,192 gates,
3,672 bits/us and 4,896 qubits/us per block); the floor settings sit just above it.

| point | verdict | note |
|---|---|---|
| PaperPoint | RESOURCE_VALIDATED | The monolithic column on the machine of the seven-audit standard (`Inputs/Standard`): runtime 3,895,886,506,273,748 ns (45.091 days), peak 22,786,922 qubits. The other points vary `monolithic.machine`, the machine before the standard (37.205 days). [Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict) |
| route_latency_1000 | RESOURCE_VALIDATED | `route_latency_ns` 1,000 (one code cycle, against 100): 5,541,222,159,847,226 ns (64.135 days, +72.4%), peak 22,786,922. Every round of a lattice-surgery merge routes, so a merge round of the adder takes 2,550 ns instead of 750. |
| decoders_12361_bandwidth_1224 | RESOURCE_VALIDATED | `decoders` 12,361 (one per tile) of `decoder_bandwidth` 1,224 bits/us (one block's syndrome per round): 3,778,199,541,184,573 ns (43.729 days, +17.5%), peak 22,786,922. |
| ge21_rule | RESOURCE_VALIDATED | GE2021's provisioning rule on this layout: `decoders` 12,361 of 1,224 bits/us, `classical_data_bandwidth` 33,726,410, `ancilla_bandwidth` 64,080,180, `qubit_routing_bandwidth` 1,862,784. Re-plan `classical-headroom=37000` (the first plan exceeded the classical bandwidth by 33,958 bits/us): 3,852,012,388,204,093 ns (44.583 days, +19.8%), peak 20,892,170. |
| floor_route_1000_factories_1 | RESOURCE_VALIDATED | Every unstated service just above maintenance (`classical_data_bandwidth` 31,300,000, `decoders` 9,000 of 1,224 bits/us, `max_parallel_gates` 11,000,000, `ancilla_bandwidth` 42,000,000, `qubit_routing_bandwidth` 1,862,784), `route_latency_ns` 1,000 and `factories` 1. Re-plan `classical-headroom=27000,decoder-headroom=10`: 6,279,671,302,599,985 ns (72.681 days, +95.4%), peak 20,524,970. |
| classical_bandwidth_6400000 | REFUSED | GE2021's rule with `classical_data_bandwidth` 6,400,000, one 0.8 TB/s network: the compiler refuses the machine, since maintenance alone needs 30,404,160 bits/us (8,280 blocks of 3,672). |
