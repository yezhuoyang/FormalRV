# Shor's algorithm for discrete logarithms

[Shor guide](../README.md) · [Phase estimation](../../QPE/README.md)

In a cyclic group of order $`r`$ with $`Q=[d]G`$, the algorithm prepares
$`\sum_{a,b}|a\rangle|b\rangle|[a]G+[b]Q\rangle`$ and transforms both scalar registers. On the
group's characters the state is a uniform mixture, over $`k<r`$, of two independent phase
estimations, of $`k/r`$ and of $`(dk \bmod r)/r`$.

| Module | Statement |
|---|---|
| [TwoRegister.lean](TwoRegister.lean) | `dlogProb`: the outcome distribution as that mixture, for registers of any two widths. `dlog_good_outcome_prob_ge` (Mosca's bound): a good pair, each outcome one of the two nearest estimates of its phase for some $`k\neq 0`$, is read with probability at least $`\frac{r-1}{r}\left(\frac{8}{\pi^2}\right)^2`$. `good_first`: when $`2r<2^{n_1}`$ the first outcome determines $`k`$. `good_second`: the second confines $`dk \bmod r`$ to an interval of at most $`2r/2^{n_2}+1`$ integers. |
| [GoodEvent.lean](GoodEvent.lean) | The good pair as a source writes it. `goodTest`: the parser-expanded shape of the proposition-valued definition `iqGood(r, d, n1, n2, j, k)`, a bounded existential over the characters with the two estimates in floor arithmetic. `holds_goodTest_iff`: the expanded test holds exactly when the pair is `Good`. `mem_nearest_iff`: the two estimates on either side of `t/r` are `⌊2^n t/r⌋` and its successor modulo `2^n`. |

That `dlogProb` is the outcome distribution of the oracle state is proved where an oracle model
exists: [IonQ's ideal oracle](../../Audit/IonQ/Semantic/Success/IdealOracle.lean) (`prob_dlogOracle`).
The search among the candidates the second register leaves, and the step from a per-run probability
to a number of runs ([OrderFinding/RepeatedRuns](../OrderFinding/RepeatedRuns.lean)), are not part
of this module.
