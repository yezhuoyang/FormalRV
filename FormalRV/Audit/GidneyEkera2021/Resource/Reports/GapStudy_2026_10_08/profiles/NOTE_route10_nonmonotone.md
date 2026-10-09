# route_10 is slower than the 100 ns baseline: peak-sum routing charge in pipelined loops

Compiles: `g3/` (title machine, route_latency 100 ns) and `sweep3/route_10/` (same machine, 10 ns).
Both use the same compiler build, options (23), .qec md5 66d44d9c and point md5 5cddf5205.

| | 100 ns | 10 ns |
|---|---|---|
| span | 13.618 d | 14.452 d |
| hadamards contract runtime | 8,756,819 ns | 85,156,757 ns |
| hadamards trip pitch / depth | 2,813 ns / 86 | 28,049 ns / 9 |
| cxCascade depth (`- N + N-1` term) | 278 | 90 |
| hadamards qubit_routing_bandwidth | 1,858,950 | 1,749,600 |
| cxCascade / gExpAllMeasure / gModExpIdealLoaded routing | 573,390 / 899,850 / 1,858,950 | 1,842,300 / 1,858,500 / 1,862,000 |

The machine capacity is 1,862,784 qubits/us. At 10 ns every gadget that slowed down is at the routing cap. Gates, decoders and classical bandwidth all fall.

Mechanism (corrected after `route_profile.py`; profiles in `hadamards_route_profile_{100,10}ns.json`):
- A `hadamards` trip makes 162 routes: 3 groups of 27 steps, each step routing 69 qubits and 2 qubits.
- One trip's own peak is 690 qubits/us at 100 ns and 6,900 at 10 ns.
- With all trips overlapped at the listing's pitch, the true summed peak is 4,970 and 7,100 qubits/us.
- The contract charges 1,858,950 and 1,749,600, about 374× and 246× more.
- Per trip the charge is 194,400 at 10 ns = 27 × 72 × 1000 / 10: the inner 27-step loop (520 ns step, 1,345 ns body, at most 3 overlapping) is charged as if all 27 steps routed at once. The outer pipelining then multiplies that by the depth (P6 / F59: overlap × trip peak).
- So the depth comes out ≈ cap / (27 × 72 × 1000 / L), proportional to L.

The figure stays an upper bound, so this is a precision issue, not a soundness one. But it inverts the sensitivity (faster routing gives a longer runtime), and it already binds at the 100 ns baseline. A time-resolved routing charge for pipelined trips should shorten the baseline too.

Owner: compiler (formalrv-89). Until it changes, the report states route_10 as a property of the scheduler's model, not of the machine.
