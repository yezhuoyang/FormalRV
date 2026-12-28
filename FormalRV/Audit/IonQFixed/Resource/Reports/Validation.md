# IonQFixed: validation

[Resources](../README.md) · [Paper guide](../../README.md)

What was run for IonQFixed and what it returned, on 2026-11-24, on branch `audit/ionq`.

## The source at the point (OCaml, finite regression)

```sh
dune build --root compiler ./analysis/ionq_source/ionq_source_cases.exe
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --fixed
```

The run interprets the parsed `FormalRV/Audit/IonQ/IonQ.prog` at secp256k1 with the record's parameters
`ng = 171`, `pad = 181`, `tr = 258`, `m = 504`, `nfix = 256` (`gcd_fixed` in
`compiler/analysis/ionq_source/ionq_source_cases.ml`). On three random inputs each, the recorded division
and multiplication are the field's, with no phase left. On three random accumulators and tables, the
point addition with a window of three bits is the sum on the curve, every other wire returns to zero and
no phase is left. The record is checked on the structured inputs on which it fails at the paper's point,
and every conjunct of the top `requires` is evaluated at the point. It printed (67 s):

```text
ionq source (fixed point): Toffolis record 328583, division replay 354222, multiplication replay 354222
ionq source (fixed point): point addition without lookups 2084340 Toffolis; 1792 wires at a window of 3 bits
record (Lean RecExact and RecGen) on structured inputs: u = 1..2000: 0 fail; p - u: 0 fail; u = 2^k, k < 256: 0 fail
ionq source: the top requires holds at the fixed point: 48 clauses, 1822 logical qubits, 68631724 wires and records
```

At the paper's point the same structured inputs fail 1,989, 2,000 and 219 times (`--gcd-structured`).
The 1,792 wires at a window of three bits are the program's width at that window; at the paper's windows
it is 1,822.

## The Lean failure predicates, sampled

```sh
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --fixed-fraction 100000
```

The OCaml transcription of the Lean predicates (`compiler/analysis/ionq_source/ionq_gcd_pred.ml`), on
10⁵ uniform inputs (335 s):

```text
record (Lean RecExact and RecGen): 100000 inputs u, 0 fail; Clopper-Pearson bound at 1 - 2^-129: 0.000894
division (Lean DivOk): 100000 pairs, 0 fail (record 0, replay 0, signs 0); Clopper-Pearson bound at 1 - 2^-129: 0.000894
multiplication (Lean MulOk): 100000 pairs, 0 fail (record 0, replay 0, signs 0); Clopper-Pearson bound at 1 - 2^-129: 0.000894
```

A sanity check of the model only: the record's exactness is proved for every input
(`IonQ/Semantic/Failure/GcdWorst.rb_worst`), and the replays fail on at most `2^−30` of their inputs a
step (`IonQ/Semantic/Failure/GcdCount`).

## Lean

```sh
lake build FormalRV.Targets.IonQFixed
```

builds with no `sorry` and standard axioms only. The verifier accepts `rb_worst`, `rb_fixed`, `pf_fixed`,
`fixed_value`, `fixed_at_paper_budget` and `ionq_fixed_mean_success_at_point`.
