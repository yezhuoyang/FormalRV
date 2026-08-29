# 2030 Fermi forecast

## Event being forecast

By 31 December 2030, a programmable fault-tolerant quantum computer uses a Shor-family algorithm to
factor a cryptographically relevant integer in less end-to-end wall-clock time than the best
publicly documented classical route, including repetitions needed for success.

This is intentionally narrower than “quantum advantage” and broader than “break RSA-2048.” The
definition should be fixed on the slide before anyone assigns probabilities.

## Editable prior

The worksheet treats the event as the product of five conditional gates. Independence is not
claimed; multiplication is a transparent Fermi bookkeeping device.

| Gate | Low | Base | High |
|---|---:|---:|---:|
| Hardware scale is available by 2030 | 5% | 20% | 40% |
| Logical survival supports the full workload | 2% | 10% | 35% |
| Decoder finishes within 1 ms | 25% | 55% | 85% |
| System and factory throughput suffice | 40% | 55% | 82% |
| The complete algorithm-to-device stack is integrated and verified | 25% | 60% | 80% |
| Its wall clock beats the best classical route | 50% | 80% | 90% |
| **Product** | **0.0013%** | **0.290%** | **7.03%** |

**Suggested meeting prior: 0.3%, with a deliberately wide 0.001%–7% scenario range.** This is a
subjective forecast, not a FormalRV result. The factor most likely to change after the missing model
lands is “logical survival supports the full workload.” The next revision should replace that row
with the integrated logical-failure probability inferred from Figure 3's selected distance and
Figure 4's shot requirement.

The exact editable values and products are in `forecast_2030_fermi.csv`.
