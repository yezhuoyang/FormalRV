# Figure 5 forecast model: 10,000 neutral atoms, RSA-2048, one week

## Event

For year `y`, the plotted event is

`E_y = FormalRV system admission passes for an RSA-2048 Shor schedule using <=10,000 neutral atoms and <=604,800 s wall time.`

This is a **system-feasibility forecast**, conditional on algorithmic correctness and on a future logical-error/survival model. It must not be described as a measured probability or as a completed logical-error analysis.

## Conditional chain shown in panel A

The six curves are year-end Fermi estimates, in this order:

1. `A1`: at least 10,000 usable, controllable neutral-atom qubits can be assigned to the FormalRV zones.
2. `A2 | A1`: closed-loop decoder latency is at most 10 microseconds.
3. `A3 | A1,A2`: aggregate decoder service is at least 10 million syndrome decisions per second.
4. `A4 | A1..A3`: cultivation succeeds with probability at least 0.8 at the required output quality.
5. `A5 | A1..A4`: at least 1,654 successful CCZ states per second are delivered. The threshold is `10^9 / 604800 = 1653.44 s^-1`, rounded upward.
6. `A6 | A1..A5`: the compiled schedule, including transport, feed-forward, factory contention, and retry delays, fits in one week.

The numerical checker values and target gaps are tabulated separately in `figure5_formalrv_thresholds.csv`. In particular, the current formalized 13,000,000,000,000 microsecond runtime is 21.49 times the one-week bound, and the current 12 ms, 0.8-success CCZ assumption supplies 66.67 successful states/s versus the 1,653.44 states/s one-week threshold. These are model outputs/assumptions, not hardware measurements.

The highlighted curve is the chain-rule product

`P(E_y) = product_i P(A_i | A_1,...,A_{i-1})`.

Thus no independence assumption is needed. The order is fixed for elicitation and must be retained when updating the table.

## Panel B uncertainty envelope

The orange line is the base product. The lower and upper curves are structured Fermi sensitivity scenarios, not confidence intervals:

`P_conservative(E_y) = P_base(E_y)^1.35`

`P_optimistic(E_y) = P_base(E_y)^0.75`.

The 2030 base estimate is 1.026%, with a 0.207%--3.224% sensitivity interval. Replace the conditional inputs as new literature or verified FormalRV outputs become available; the CSV is the single plotting source.

## FormalRV bindings

- Atom count and zone allocation: `ZoneBudget.qianxu_10k_instance` and `ARCH_BOUNDS`.
- Decoder latency/deadline: decoder service fields and `DECODER_REACTION`.
- Decoder service/queue: `DECODER_OVERLOAD`.
- Syndrome transport: `SYNDROME_BANDWIDTH` (kept in the checker, omitted as a separate visible curve to limit clutter).
- Cultivation/factory success and retries: `MagicStateSpec.success_rate_x1e6`, retry policy, and magic-state events.
- CCZ delivery/window and port contention: `MAGIC_DEMAND_WINDOW` and `FACTORY_PORT_EXCLUSIVITY`.
- One-week wall time: compiled event timestamps and runtime bound, including gate, feed-forward, routing, and transport checks.

## Literature anchors

The plotted percentages are forecast judgments constrained by the primary-source milestones in `figure5_neutral_atom_literature_anchors.csv`; the milestones themselves are measured or published estimates, while the annual probabilities are not. This distinction should remain in the caption.
