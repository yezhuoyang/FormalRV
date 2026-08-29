# Model behind the 3D Fermi forecast

For year `t` between 2026 and 2030, each conditional assumption is interpolated as

```text
p_i(t) = p_i(2026) + [p_i(2030) - p_i(2026)] ((t - 2026) / 4)^alpha_i.
```

| Assumption | 2026 | 2030 | alpha |
|---|---:|---:|---:|
| Hardware capacity | 3% | 20% | 1.55 |
| Full-workload logical survival | 1% | 10% | 2.10 |
| Decoder finishes within 1 ms | 20% | 55% | 1.25 |
| System and factory throughput | 20% | 55% | 1.60 |
| Verified integration | 25% | 60% | 1.35 |
| Quantum wall clock beats classical | 65% | 80% | 1.00 |

The emphasized forecast is

```text
p_overall(t) = product_i p_i(t).
```

This gives `p_overall(2026) = 0.000195%` and `p_overall(2030) = 0.2904%`. The Y axis is
logarithmic so the assumption curves and their much smaller product remain visible in one figure.
These probabilities are elicited priors for Fermi analysis, not empirical observations. The simple
product is a transparent factorization and does not represent correlations; a later probabilistic
model can replace it without changing the figure's data interface.
