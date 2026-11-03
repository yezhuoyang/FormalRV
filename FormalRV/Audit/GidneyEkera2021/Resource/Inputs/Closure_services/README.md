# Factory yield and table delivery (F28, F35)

[Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md) · evaluator: `service_check` (`compiler/bin/service_check.ml`)

The VM does not read these models. `service_check` judges them against the [stored machine](../../../GE2021.sysprog/GE2021.machine); it says whether the declared services could carry the paper's demand, not that a listing does.

| File | Demand | Assumed, not from the paper | Result |
|---|---|---|---|
| `GE2021.service` | 2.715×10⁹ states in the paper's 5.05 h, spread evenly | 1% rejected attempts (the paper's factories never fail in our contract) | `ADMITTED`: 3.77×10⁹ attempts, the bound on a stall below 10⁻³⁰⁰ |
| `GE2021.tables` | 606 × 2 × 418 tables of 1,024 entries of 2,086 bits, generated per use, an entry per 13.5 µs, two pieces at once | generation rate is not modelled: the tables arrive at the delivery rate | `ADMITTED`: 1.08×10¹² bits (135 GB) a run, 310 bits/µs against 17.9×10⁶ |

An even spread is the optimistic case: the demand comes in bursts.
