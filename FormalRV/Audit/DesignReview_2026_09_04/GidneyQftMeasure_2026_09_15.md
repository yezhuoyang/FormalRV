# The Gidney2025 semiclassical Fourier readout is proved: `gQftMeasure` (2026-09-15)

One row on the outcomes lane, seven modules, no source edit. `spec gQftMeasure` says: for every
outcome word `r < 2^w`, the coherent input

```
Σ x < 2^w . Σ k < 2^g . ω(-qftReadPhase(w,g,r,x) - k, 2^g)/(√2^w √2^g) ·
   |0⟩_rail0 ⊗ |k⟩_rail1 ⊗ |0⟩_rail2 ⊗ |x⟩_data ⊗ |0⟩_records
```

is carried by the unit to `Σ k . ω(-k, 2^g)/√2^g · |0⟩|k⟩|0⟩ ⊗ |wordRev(w,r)⟩_data` — the phase
gradient back in its eigenstate next to the reversed word — and the outcome band `c[cb, cb+w)`
reads `r` with probability one. The parsed `qftReadPhase` is
`Σ_u x_{w-1-u} · (r_u 2^(g-1) + Σ_{1 ≤ d < min(g,u+1)} r_{u-d} 2^(g-d-1))`: the Hadamard sign of
stage `u` plus the word that trip `u`'s kickback adds to the gradient.

| module | what it proves |
|---|---|
| `HoareAddNoCarryLabels` | the measured no-carry adder as a **label action**: the forward sweep and the cascade as `cxA`/`ccxA` folds, every reverse cell's release invariant `carry = read ∧ ¬target` on every label that reaches it (`rev_release_int`, `rev_release_first`), and the final rails (`final_read`, `final_target_sum` = bit `j` of `a + b`, `final_carry`, `final_rest`) |
| `HoareAddNoCarryCoherent` | the adder on a **pair** `|f⟩⟨g|` and on every superposition: each release cell is `MeasuredUncompute.phaseRelease_pair_cancel` (its phase fix `X Q1; CZ; X Q1` cancels because of the invariant), the released record is a fresh fair bit, later cells ride through earlier records' mixture by `cEval_mix`; `addNoCarry_superposition` : `c_eval adder (superOf S α F) = (1/2)^(g-1) • mix recs (superOf S α (addAct ∘ F))` |
| `HoareQftMeasureLowering` | the parsed body pinned (`shape`), the parsed call lowered at fuel `G + 26` to `command` = first stage ; `w-1` trips (kick ; adder at the gradient ; kick ; stage); `ComOK`; `ComAvoids` for every wire outside the gradient, the data word and the record band (`command_avoids`), and per trip outside its own adder records (`trip_avoids`, `OutsideTrip.of_other`) |
| `HoareQftMeasureState` | the state family's **labels** `lab sd sr x k` (top `sd` data wires read `r` reversed, `sr` outcome records hold it, rail 1 holds `k`), the kickback word `a u` and its bits (`a_testBit` through a bits-of-a-sum lemma), the kickback fold as a label action (`kickAct_spec`), the trip's label identity `kick ∘ addAct ∘ kick = (k ↦ (kickWord + k) % 2^g)` on rail 1 and nothing else (`trip_labels`), the phase `ω` with `ω_period` and `ω_half = -1`, the parsed phase word's peel `P u x = x_p·term u + P (u+1) x` (`P_split`), the stage split of the labels |
| `HoareQftMeasureSteps` | the channels on a label family: a record-controlled `CX` on a family with deterministic records (`cif_superOf`, `kick_superOf`), the gradient reindexing `Σ_k ω(PP-k) V((c+k) % 2^g) = ω(c) Σ_k ω(PP-k) V(k)` (`shift_sum`, a `Finset.sum_bij'` cyclic shift with `ω_period`), the Hadamard collapse of one stage wire (`H_pair`: the kicked phase `ω(a u)` times the parsed `ω(-(r_u 2^(g-1) + a u))` is the sign `(-1)^{r_u}`, so the two branches sum to `√2·|r_u⟩`), the stage (`stage_step`), the trip (`trip_step`: `state u ↦ (1/2)^(g-1) • mix recs (state (u+1))`), the chain (`command_eval`) |
| `HoareQftMeasureValues` | the five parsed columns pinned; the guard is the geometry; the bands are the wires (`mem_input_wires`, `mem_output_wires`); `qftReadPhase`, `wordRev` and both amplitudes evaluate to the family's numbers (`phase_value` through `gBit_app_value`, `evalF_min_any`, `valN_iteCmp_eq`; the two defines cost two fuel, so the row runs at `F + 2`); the writers write the labels (`in_basis`, `out_basis`); the two kets are the family's vectors at stage `0` and stage `w` (`input_vec`, `output_vec`) |
| `HoareQftMeasureRow` | `semantic`: `SemanticAt gQftReq gDefs (F+2) c dim command` — transport by forget-commutation (the unit avoids every wire the `assumes` does not name), the adder records forgotten by `forgetRest_normalized_mix`, the `ensures` marginal by a forget-congruence on labels agreeing off the forgotten wires (`forgetRest_superOf_congr`), the outcome cells read off the exact family (`final_cells`) and transferred by `satCells_of_forgetRest`; `parsed_contract`: the row under the binder `r < 2^w` and the row's own `requires`, bound to the actual parsed call |

## The mathematics, in one paragraph

After `s` stages the exact state is `(1/2)^{(s-1)(g-1)} · mix (adder records of trips < s)
(|ψ_s⟩⟨ψ_s|)` with `|ψ_s⟩ = Σ_{x < 2^(w-s)} Σ_{k < 2^g} ω(-P s x - k)/(√2^(w-s) √2^g) |lab s s x k⟩`.
Trip `u` kicks `a_u · x_q` (the stage wire `q = base + w - 1 - u` controls) onto rail 0, the adder
sends rail 1 to `(a_u x_q + k) % 2^g` (its records come out as a fresh uniform mixture), the unkick
clears rail 0, and re-indexing `k` turns the added word into the phase `ω(a_u x_q)`. The parsed
phase at stage `u` is `ω(-x_q (r_u 2^(g-1) + a_u))`, so the stage wire is left in
`(|0⟩ + (-1)^{r_u}|1⟩)/√2` — exactly the `|±⟩` the `gQftStage` row consumes — and `H` then the
record write leave it and record `cb + u` reading `r_u`. The final family is `|ψ_w⟩`: the gradient
`Σ_k ω(-k)|k⟩/√2^g` next to the data word `wordRev(w, r)` and the records `r`.

## What is NOT claimed

The row is the parsed one: exact (`err = none`), for the parsed coherent input only (it says
nothing about a general input's readout distribution), the outcome band `c[cb, cb+w)` and the
`ensures` only (the adder records are forgotten by the `ensures`, their mixture is what
`forgetRest_normalized_mix` removes). The stage row `gQftStage` is not consumed: the readout is
proved on its own lowered stages (the stage row's input is a product state that the actual
readout never has before its own trip runs). No resource line. Above the row: `gApproxModexp`
is the last Gidney2025 unit without an implementation theorem, and the third and fourth loops'
table laws are still not carried by `gOnePrime`/`gPrimes`/the program.

## Three things worth keeping

- **A measuring callee on a superposition is a pair theorem plus an invariant.** The adder's
  release cells are the record-distinct release idiom (`phaseRelease_pair_cancel`); the cancellation
  needs `carry = read ∧ ¬target` on every label reaching the cell, which is a statement about the
  label action of the cells that came before (`HoareAddNoCarryLabels.RevProps`), not about any
  particular input state.
- **Label bookkeeping by an explicit `if`-defined label function** (`lab`), with read lemmas per
  band and a `classify` lemma over the wires, was far cheaper than reasoning through the
  `writeBits`/`setAt` folds the parsed writers denote: the folds are met exactly once, in
  `in_basis`/`out_basis`.
- **A parsed lambda `fun j ↦ … (j : ℂ) …` elaborates as `fun (j : ℂ)` with the list coerced**
  (`Ket.wires` of a `Σ` is a `flatMap` over `do let a ← List.range n; pure ↑a`, not over
  `List.range n`); state membership lemmas through `simp only [List.bind_eq_flatMap, List.pure_def,
  List.mem_flatMap, List.mem_singleton]` rather than by `rfl`-unfolding the definition.

**Validation.** `lake --no-cache build FormalRV.Audit.Hoare` **4685 jobs, verified**, 1259 frozen inputs, 45 clean checks and 9 dependency gates all found accepting in the build log (`tmp/qft-validation.json`, log `tmp/qft-aggregate.log`); no source byte changed. Fresh implementation census afterwards (`tmp/impl-census-report-qft.json`): Gidney2025 49 spec rows, 48 with an implementation theorem, 1 without.

## What this leaves

Gidney2025 rows still without an implementation theorem: `gApproxModexp` (the top unit:
`scatterBand ⨾ gPrimes ⨾ tailAfterPrimes` on the coherent lane). Above it, the table laws of the
third and fourth loops must be carried by `gOnePrime`/`gPrimes`/the program before the chain can
discharge every row's `requires` upward.
