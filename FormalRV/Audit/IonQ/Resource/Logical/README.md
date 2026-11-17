# IonQ 2026: the paper's accounting in Lean

[Paper guide](../../README.md) · [Resource](../README.md)

Exact arithmetic on numbers the paper prints. Each module takes the paper's inputs as stated and proves
that its sums, products and rounded entries follow; none measures a circuit. Build with
`lake build FormalRV.Targets.IonQ`.

| Module | Subject | Main statements |
|---|---|---|
| `PaperModel.lean` | Layers of `tab:component-accounting`, the conversion to time, the footprint of `tab:ecc-architecture-components`, the comparisons of the introduction | `layers_per_window_rows`, `layers_total`, `runtime_total`, `runtime_rows`, `subtotal_hours_entry`, `footprint_total`, `naive_toffoli_time`, `toffoli_count_convention` |
| `MeasurementModel.lean` | A logical measurement through a cat state: flip and miss probabilities, the vote margin, error and mean duration of the stopping rule; cat preparation and the two propositions on registers and bundles | `vote_margin`, `viterbi_error`, `viterbi_duration`, `edm_three_rounds`, `cat_prep_values`, `single_register_q102`, `two_registers_q66`, `two_bundles_per_stream` |
| `SyndromeCycle.lean` | Transport steps of a syndrome-extraction schedule of a generalized-bicycle code, by the rule that reproduces the Walking Cat paper's entries; the depth of a cycle; the factory criterion | `walking_cat_q102`, `walking_cat_q54`, `ionq_q102`, `ionq_q66`, `sec_depth_q102`, `sec_depth_q66`, `four_factories_need` |

| `SuccessModel.lean` | The five failure probabilities of "Logical failure probability" and their combination; the same as a sum of rates over locations; Mosca's bound for the order of secp256k1; the approximate-oracle bound; the per-run success probabilities and the expected number of runs | `logical_failure`, `n_sec`, `linear_budget`, `mosca_bound`, `oracle_bound`, `oracle_bound_rounded`, `end_to_end`, `end_to_end_heuristic`, `expected_runs` |

`SuccessModel` takes the five failure probabilities as the paper prints them (`0.2327`, `0.00378`, `0.0371`,
`7.64·10⁻⁵`, `7.32·10⁻⁴`); it does not derive them from the rates and the counts of locations, of which it
proves only the linear sum (`0.30731…`, against `0.2646` for the product form; numerically `1 − e^(−0.3073) ≈ 0.2646`). The bound
`(max 0 (√P − 2 p_f))²` that the chain uses is proved in
[Semantic/Success/ApproximateOracle.lean](../../Semantic/Success/ApproximateOracle.lean), and Mosca's bound
itself, with the `0.553` that follows at the paper's registers, in
[Semantic/Success](../../Semantic/README.md) (`IdealOracle.ideal_good`, `PaperPoint.paper_oracle_success`):
`mosca_bound` and `oracle_bound` here are the numbers of those theorems.

Not here: the Toffoli count of the authored program (counted by the source interpreter, see
[Resource](../README.md)), the factory's acceptance and restart chain, the derivation of each failure
probability from its rate and its count, and the reservoir sizing.
