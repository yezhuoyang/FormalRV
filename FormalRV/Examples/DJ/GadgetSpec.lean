import FormalRV.Examples.DJ.GadgetSpec.SpecFields
import FormalRV.Examples.DJ.GadgetSpec.LoweringAndCount
import FormalRV.Examples.DJ.GadgetSpec.KickbackAndReadOff
import FormalRV.Examples.DJ.GadgetSpec.SemanticRows
import FormalRV.Examples.DJ.GadgetSpec.DepthRow

/-!
# Deutsch–Jozsa as a `GadgetSpec`

This module states the Deutsch–Jozsa program `djProg` as a `FormalRV.QParamSpec.GadgetSpec`, one record field per
line of `FormalRV/QParamSpec/SPECS.md` §1: well-formedness `dj_W`, the semantic action `dj_S` over the record-band
read-off `probAllRecordsZero`, ancilla cleanliness `dj_A`, the resource count and depth `dj_R_count` and
`dj_R_depth`, and the non-vacuity clauses `dj_N_moves` and `dj_N_false_at`. `djSpec : DJObligations → GadgetSpec`
assembles the record from the obligations, and the file proves them (`dj_promise`, `dj_S_holds`, `dj_A_holds`,
`dj_R_holds`, `dj_R_depth_holds`, `dj_N_moves_holds`, `dj_W_is_satisfiable`), giving `djObligations_proved`,
`djSpecProved` and `dj_decides_constancy_final`, which says the program decides constancy of the oracle. Its

The parts, in order:

- `SpecFields` defines the program and the record's fields, proves the promise, assembles `djSpec`, and
  holds the vacuity findings, the `#guard` checks and the first verifier gate.
- `LoweringAndCount` proves groundness and lowering at abstract `n` and `a` and discharges the count
  line `dj_R_holds`.
- `KickbackAndReadOff` proves `dj_N_refuted_holds` and the phase-kickback and joint read-off calculus.
- `SemanticRows` proves `dj_S_holds`, `dj_A_holds` and `dj_N_moves_holds`.
- `DepthRow` proves `dj_R_depth_holds`, closes `djObligations_proved`, pins the read-off to the core's,
  and lists the limits of the claims.

`#guard` checks are small-scale sanity checks on the untrusted evaluator, and §11 lists what remains open.

## Record band

The program declares `program[q: rec + n, c: n]`, and the parser places a program's private 0-based classical
register directly above its qubit width, so record slot `i` is wire `rec + n + i`: the band base is
`djRecBase env = djRec env + djN env`, and `rec` itself is not a wire index. `recProj`, `probAllRecordsZero` and
the readout schedule take the band base as a parameter.

## Changes against `SPECS.md` §1

| line | `SPECS.md` §1 | here | direction |
|---|---|---|---|
| `W` | `n ≥ 1`; `a < 2ⁿ`; records disjoint from `[0,n]` | adds `W2` (`n + 1 ≤ dim`) and `W3` (`rec + n + n ≤ dim`) | stronger: `proj q dim b` at `q ≥ dim` is not the projector meant |
| promise | `a = 0` ⟹ constant, `a ≠ 0` ⟹ balanced, unproved | `dj_promise`, proved, as constant `↔ a = 0` | stronger: theorem, not hypothesis |
| `S` | probability that all `n` record slots read `0` | `probAllRecordsZero` = `Tr(P ρ Pᴴ)` over the record band from `pureOf dim (fun _ => false)` | sharpened: the probability is defined |
| `A` | target borrowed and returned in the minus state, not zero | `A1` inputs return to zero; `A2` target is in the minus state (`minusProj`); `A3` target is not zero | stronger |
| `R` count | `2n+2` H, `1` X, `n` meas, plus the oracle's cost as a parameter | `cliff = 3n + 2 + popCount_n(a)`, `meas = n` | corrected: `2n+1` H, plus the `n` readout fixups; the oracle is defined, so its cost is the popcount |
| `R` depth | `4 + depth(U_f) + 1` | `if p = 0 then 4 else p + 5`, `p = popCount_n(a)` | corrected |
| `N` moves | the two demo instances are maximally separated | an `∃` over two `W`-admitted environments, with `CB ≠ CC` | stronger: not an instance of `S` |
| `N` false at | `n = 0` | `n = 1, a = 2` | repaired: at `n = 0`, `W5` forces `a = 0` and `recProj` is `1`, a vacuity (§9) |

## Limits

`R`'s `meas = n` is the cost model's count: `cif` is priced at its body but lowers to `Com.meas`, so the lowered
program has `2n` measurement nodes. `A3` follows from `A2` up to normalisation of `ρ`, so it is not an independent
guard. `loopsLiveSource` does not see the oracle's own loop, because `loopsRun` has no `.call` arm; `W1` excludes
that zero-trip point.
-/
