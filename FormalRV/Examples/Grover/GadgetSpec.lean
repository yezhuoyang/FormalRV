import FormalRV.Examples.Grover.GadgetSpec.SpecFields
import FormalRV.Examples.Grover.GadgetSpec.GroundLowering
import FormalRV.Examples.Grover.GadgetSpec.ReadOffAndCost
import FormalRV.Examples.Grover.GadgetSpec.NonVacuity
import FormalRV.Examples.Grover.GadgetSpec.RecordMarginals
import FormalRV.Examples.Grover.GadgetSpec.DepthColumn
import FormalRV.Examples.Grover.GadgetSpec.AncillaLane

/-!
# Grover one-solution search as a `GadgetSpec`

This module states the one-solution Grover specification of `SPECS.md` §2 as field values of
`FormalRV.QParamSpec.GadgetSpec` for `groverProg` (the canonical
`FormalRV.QParamSpec.Programs.grover`, resolved in `groverGenv`) at the parameters `n k s anc rec`,
with inputs on `[0, n)`, ancillas on `[anc, anc + n - 2)` and records on `[rec + n, rec + 2n)`. It
defines the layout precondition `GroverW`, the semantic line `groverS` (the record-band marginal
`readsProb` equals `groverProb n k = sin²((2k+1) · groverAngle n)`), `groverA`, `groverRcount`,
`groverRdepth` and the non-vacuity clauses `groverNmoves` and `groverNfalse`, names the obligations
`grover_W`, `grover_S`, `grover_A`, `grover_R_count`, `grover_R_depth` and `grover_N`, and assembles
them with `groverSpec`. It proves `grover_W_holds`, `grover_R_count_holds` and `grover_N_holds`,
ties `readsProb` to the core Born read-off (`grover_readsProb_eq`), reduces the depth line to one
ripple hypothesis (`groverRdepthFixed_of_ripple`), and keeps compiled controls that pin the resource
and vacuity findings.

The parts, in order:

- `SpecFields` defines the program, its environment and fuel, and the fields `GroverW`, `groverS`,
  `groverA`, `groverRcount`, `groverRdepth`, `groverNmoves` and `groverNfalse`, keeps the compiled
  controls, names the obligations and assembles `groverSpec`.
- `GroundLowering` proves that every gadget elaborates ground and lowers, and discharges `grover_W`
  (`grover_W_holds`).
- `ReadOffAndCost` merges the two spellings of the Born read-off and discharges the cost line
  (`grover_R_count_holds`).
- `NonVacuity` refutes four of the disjuncts of `groverNfalse`, reduces `grover_N` to two
  record-band marginals and gives `ZeroAt` a transport calculus.
- `RecordMarginals` computes the `k = 0` and `k = 1` record-band marginals and proves
  `grover_N_holds`.
- `DepthColumn` reduces the depth line to the width line and then to one ripple hypothesis
  (`groverRdepthFixed_of_ripple`), with the positive instantiation controls.
- `AncillaLane` reduces `grover_A` to one commutation and pins `readsProb` to the core read-off
  (`grover_readsProb_eq`).

## Program and layout

The call closure of `groverProg` is `groverOracle → mcz → andChain`, all in
`FormalRV.QParamSpec.Oracles.exerciseGadgets`. Parameters: `n` input width, `k` iterations, `s` the
marked string, `anc` the AND-chain ancilla base, `rec`. The `.prog` declares the program's classical
register privately and 0-based (`program[q: rec + n, c: n]`), so record slot `c[i]` is wire
`(rec + n) + i`: the record band is `[rec + n, rec + 2n)`, not `[rec, rec + n)`. The `dim = 6`
configurations of `N` use `rec = 2`, so their layout is inputs `{0, 1}`, records `{4, 5}`.

## Sharpenings of the prose spec (cited by number below)

1. `W`: "ancilla band disjoint from the input band" becomes the ordered layout `n ≤ anc`,
   `anc + (n - 2) ≤ rec`, `rec + n + n ≤ dim`. A weakening: plain disjointness admits layouts this
   refuses. The `dim` bound, absent from the prose, keeps the record projector of `S` on real wires.
2. `W`: "the oracle realises the phase flip for exactly one `s`" is no hypothesis: `groverOracle` is
   defined and `s` is a number. Only `s < 2^n` survives, and it is decorative (§7).
3. `S`: "P(measure = s)" is the record-band marginal `tr(P_s · ρ_out)` (`readsProb`), not the
   diagonal entry of `ρ_out`; that stronger reading holds only if `A` holds, and the marginal keeps
   `S` and `A` independent.
4. `R` count includes the oracle's own cost: `groverOracle` contains a second `mcz`, so one
   iteration costs `4(n - 2)` Toffoli, twice the prose's count, and its X-mask costs
   `2·zeroBits(s, n)`.
5. `R` depth is stated in the Toffoli-layer model (`Layering.toffoliDepth`; Cliffords occupy no
   layer): `toffoliDepth = 4·k·(n - 2)` and `maxLayerWidth ≤ 1`, so the schedule has no parallelism.
6. `N`: the prose's "false at `k = 0`" is itself false. At `k = 0` the program gives `2^{-n}` and so
   does `sin²(θ)`; `n = 1` (`P = 1/2` at every `k`) and `n = 0` do not falsify the formula either.
   It is replaced by the disjunction `groverNfalse`.
7. `A` is "clean after `t` diffusions and a full record readout", read off the program run at
   `k := t`. A computational-basis measurement on the input and record bands cannot move ancilla
   population from `|1⟩` to `|0⟩`, so this implies the prose "clean after every diffusion"; that
   implication is argued, not proved.

## Residuals

- (a) `GadgetSpec.R_holds` asks for a symbolic cost of the non-elaborating `Circ.pevalAt`. For
  Grover that walk succeeds at `rknown := []` (`grover_symbolic_cost_is_available`), and the line is
  discharged in `FormalRV.Examples.Grover.SClose`. Pinning `n` in `rknown` buys nothing honest: at
  `n := 2` partial evaluation folds `mcz` to its chain-free `CZ 0 1` branch, a cost with zero
  Toffoli at any `n`. The dischargeable rail is `grover_R_count`, `Circ.cost?` on the elaborate at
  every parameter point (§13).
- (b) `GadgetSpec.loopsLive` is vacuous here: it applies `loopsRun` after `elabAt`, when no
  `forRange` is left, so it cannot see `k = 0` (`grover_loopsLive_is_vacuous`); on the source
  program the same walk refuses `k = 0` and `n = 0` (`grover_zero_trip_guard_is_alive_at_source`).
- (c) Both `R` lines are stated on the elaborate rather than on `Circ.pevalAt`. For depth there is
  no alternative: `toffoliDepth` returns `0`, not `none`, on a term it cannot walk (`0` on the
  call-bearing source against a true depth of `8`), so a depth line on an unelaborated term could be
  silently wrong.

At `n = 2` the `mcz` `ite` erases the AND chain, the ancilla band and every Toffoli, and `groverA`
is `∀ j < 0`; `grover_W_is_inhabited_with_a_live_chain` inhabits `W` at `n = 4`. `groverNmoves`
stays at `n = 2`, where Grover is exact, so the movement claim exercises no ancilla.
-/
