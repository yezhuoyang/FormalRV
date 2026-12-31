# Shor: order finding, success probability and the shared circuit semantics

[FormalRV](../../README.md) · [Arithmetic](../Arithmetic/README.md) · [QPE](../QPE/README.md) · [QFT](../QFT/README.md) · [Paper audits](../Audit/README.md)

This folder holds the algorithm-level theory of the audits. It proves Shor's order-finding success bound
for any modular-multiplier oracle, discharges that oracle with verified multipliers from
[Arithmetic](../Arithmetic/README.md), and holds the number theory the paper audits cite:
Ekerå–Håstad's analysis, the two-register algorithm for discrete logarithms, totient bounds and
witnesses for the `requires` blocks of RSA-2048 instances. Two subfolders are shared infrastructure of
the program languages rather than Shor-specific: [Program/](Program/) lowers QParam's circuit
language `Circ` to `BaseCom` (`Circ.toBaseCom`), and [ProgramAdapters/](ProgramAdapters/) gives `Circ`
its denotational and measured semantics. A theorem here about a supplied oracle is not a proof about
a parsed paper program; the [paper audits](../Audit/README.md) make that connection.

## Example

For $`a = 7`$, $`N = 15`$ the powers $`7^k \bmod 15`$ run $`1, 7, 4, 13, 1`$, so the order is $`r = 4`$;
phase estimation reads phases near $`k/4`$, and continued fractions recover $`r`$ when $`\gcd(k, 4) = 1`$.
The general statement ([PostQFT/PostQFTCompletion.lean](PostQFT/PostQFTCompletion.lean)), with
$`\kappa = 4e^{-2}/\pi^2`$:

```
theorem Shor_correct_var
    (a r N m n anc : Nat) (u : Nat → BaseUCom (n + anc))
    (h_basic : BasicSetting a r N m n)
    (h_modmul : ModMulImpl a N n anc u)
    (h_wt : ∀ i, i < m → uc_well_typed (u i)) :
    probability_of_success a r N m n anc u ≥ κ / (Nat.log2 N : ℝ)^4
```

`BasicSetting` fixes $`0 < a < N`$, $`r`$ the order of $`a`$, $`N^2 < 2^m \le 2N^2`$ and $`N < 2^n \le 2N`$;
`ModMulImpl` asks that `u i` map $`|x\rangle|0\rangle`$ to $`|a^{2^i}x \bmod N\rangle|0\rangle`$ for every
$`x < N`$. `Shor_correct_verified` ([VerifiedShor/VerifiedShorTheorem.lean](VerifiedShor/VerifiedShorTheorem.lean))
supplies that oracle with the verified multiplier; what remains is the setting and an inverse of $`a`$ modulo $`N`$.

## Layout

| Path | Holds |
|---|---|
| [MainAlgorithm/](MainAlgorithm/README.md) | the SQIR-ported order-finding chain: QPE primitives, continued fractions, recovery of `r`, `ModMulImpl`, success probability |
| [OrderFinding/](OrderFinding/) | eigenstates and the orbit decomposition, totient lower bounds (`phi_n_over_n_lowerbound_proved`, `totient_div_ge_inv_invFact`), runs needed for one or several successes (`expected_shots_le`), a factor of `N` from an even order (`factor_of_order`) |
| [PostQFT/](PostQFT/), [PostQFT.lean](PostQFT.lean) | QPE on the modular-multiplier eigenstates; `QPE_MMI_correct` and `Shor_correct_var` |
| [VerifiedShor/](VerifiedShor/README.md), [VerifiedShor.lean](VerifiedShor.lean) | the verified SQIR-faithful multiplier family plugged into the chain, and windowed state equalities |
| [WindowedShorConnection/](WindowedShorConnection/), `Windowed*.lean` | the windowed multiplier family in the Shor bound (`windowed_shor_correct`); `WindowedComposed*` build Gidney–Ekerå's exponentiation as one `EGate` and relate its Toffoli count to the paper's total; `WindowedEndToEnd` states both |
| `MeasUncompute*.lean`, `Measured*.lean`, `EGate*.lean`, [CEvalSupportLift.lean](CEvalSupportLift.lean) | the measured IR `EGate` (measure-and-reset), its shift, lowering to PPM and density semantics; measurement-based AND and lookup uncompute as channels |
| [JonesToffoli.lean](JonesToffoli.lean) | Jones's four-T measured Toffoli as an exact coherent channel |
| [EkeraHastad/](EkeraHastad/README.md) | Ekerå–Håstad: the outcome distribution and its normalisation, good pairs, tail bound, lattice recovery, offset and factoring reductions |
| [CFS/](CFS/README.md) | Ekerå–Håstad Lemma 7, fibre overlap counts, coherent control of a `Gate` by a flag |
| [DiscreteLog/](DiscreteLog/README.md) | Shor's two-register algorithm for discrete logarithms and Mosca's bound (`dlog_good_outcome_prob_ge`) |
| [Witness/](Witness/README.md) | witnesses for `requires` blocks: Lucas certificates, tables, window products, and the generated RSA-2048 residue systems (`RSA2048Residue/`, `RSA2048ResidueAB/`, `RSA2048ResidueL16/`) |
| [Program/](Program/) | `Circ` infrastructure (`GateLangLower`, `WiresFootprint`, `Layering`, `Elaborate`, `CostSym`); the Lean-embedded vanilla program `shorProgram` with `shorGadgets`, pinned by `AuditManifest`; `GidneyPrograms`; the Gidney 2025 layout, cost model and residue arithmetic (`Gidney2025*`) |
| [ProgramAdapters/](ProgramAdapters/) | `Circ` semantics (`Semantics/`: `BaseCom` bridge, measured fragment, Born and pair rails), vanilla-program adapters, `BaseCom` CPTP and fold rules, the signed basis-action rail, GE2021 QROM and unlookup release channels |
| [GidneyInPlace/](GidneyInPlace/README.md) | reversibility of the `Gate` IR (`Gate/Def/GateReversible.lean`) |
| [Resource/](Resource/README.md), [StandardShor/](StandardShor/README.md) | a README each, pointing to the resource layer and to the verified textbook assembly; no Lean files |

`Program/SHOR_PROGRAM.md` and `Program/PROGRAM_{GE2021,GIDNEY2025}_EXACT.txt` are renderings of the
Lean-embedded programs whose generators are no longer in the repository.

## Entry points

- `Shor_correct_var`, `QPE_MMI_correct` ([PostQFT/PostQFTCompletion.lean](PostQFT/PostQFTCompletion.lean)).
- `Shor_correct_verified`, `Shor_correct_with_sqir_verified_modmult_usable` ([VerifiedShor/VerifiedShorTheorem.lean](VerifiedShor/VerifiedShorTheorem.lean)).
- `windowed_shor_correct_and_cost` ([WindowedEndToEnd.lean](WindowedEndToEnd.lean)): the success bound and the structural Toffoli count of the windowed construction in one statement.
- `expected_shots_le` ([OrderFinding/RepeatedRuns.lean](OrderFinding/RepeatedRuns.lean)): from the success probability of one run to the number of runs.
- `sum_ehProb_eq_one`, `recoverable_mass_ge` ([EkeraHastad/Normalization.lean](EkeraHastad/Normalization.lean)); `dlog_good_outcome_prob_ge` ([DiscreteLog/TwoRegister.lean](DiscreteLog/TwoRegister.lean)).
- `Circ.toBaseCom` ([Program/GateLangLower.lean](Program/GateLangLower.lean)) and `measANDUncompute` ([MeasuredANDUncompute.lean](MeasuredANDUncompute.lean)).
- `lucasOK_spec` ([Witness/Certificates.lean](Witness/Certificates.lean)).

## Check

Part of the folder is outside the default target: `EkeraHastad/`, `DiscreteLog/` and most of `Witness/`
are built by the paper targets that use them ([Targets](../Targets/README.md)).

```
lake build FormalRV.Shor.PostQFT FormalRV.Shor.VerifiedShor FormalRV.Shor.WindowedEndToEnd
lake build FormalRV.Shor.EkeraHastad.Normalization FormalRV.Shor.DiscreteLog.TwoRegister
python3 scripts/codemap/codemap.py area FormalRV/Shor
```
