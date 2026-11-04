# Noise profiles for the Stim exporter's tests

Hardware assumptions in the `.noise` language of
[STIM_LER_EXPORT.md](../../../../docs/design/STIM_LER_EXPORT.md). They are test inputs and platform
presets, not a paper's premise; a paper's stated noise model lives in that paper's
`Resource/Inputs/`.

| Profile | Source | Mapping to the schedule |
|---|---|---|
| `si1000.noise` | SI1000 (Gidney, Newman and McEwen, Quantum 6, 813, 2022): CZ `p`, one-qubit gates `p/10`, preparation flip `2p`, measurement flip `5p`, idle `p/10` per layer, `2p` on idle qubits during measurement and reset | One idle layer is the machine's `gate1q_ns`; the `2p` idling is a spectator rule on all live qubits per `measure_ns` and `reset_ns` that replaces the idle rate for the window, as SI1000's resonator idle replaces its idle noise. Overlapping readouts are one window. Routes are SWAP chains: `route_latency_ns / gate2q_ns` two-qubit gate times, each depolarizing the routed qubits with `p` |
| `uniform_depolarizing.noise` | Uniform circuit noise `p` on every operation, idle `p` per time step | One time step is the machine's `gate2q_ns`; routes as for `si1000` |
| `trapped_ion_qccd.noise` | Jones and Murali, arXiv:2510.23519, Table 1 and Sec. 5.1 (measurement `1e-3`, reset `5e-3`, `T2 = 2.2 s`, split/merge heating `n < 6`), gate error `p + A(2n + 1)` (Murali et al., arXiv:2004.04706) | A route is one reconfiguration charged the pessimistic split/merge heating (`n += 6`); a reset (a fresh, cooled ion) sets `n = 0`. `A` and the base gate errors are this test's values: the paper gives no number for `A` |

A route's per-qubit depolarizing probability `0.75 (1 − (1 − 4p/3)^h)` is `h` depolarizing channels of
probability `p` composed.
