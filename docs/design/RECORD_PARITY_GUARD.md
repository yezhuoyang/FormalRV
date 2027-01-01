# The record-parity guard

A measurement-based uncomputation often applies a phase correction whose condition is the parity of many
measured bits. Written as one `when` per bit, the correction runs once for each selected bit. The guard
`when ⊕` states the parity in the source, so the correction runs at most once. All four languages of the stack
have the construct.

## 1. Purpose

The unlookup of `GE2021.shared.prog` measures `W` output qubits. For each outcome that is 1, the phase
`CZ(ppLow + mL, ppHigh + mH)` is due at every cell of a grid whose table bit is 1. With one guard per outcome
this costs up to `W · 2^kL · 2^kH` CZ gates. The CZ gates commute and are their own inverses, so their product
applies one CZ per cell, exactly when an odd number of the selected outcomes are 1. One pass over the grid with
a parity guard costs `2^kL · 2^kH` CZ gates.

## 2. Source language

```
when ⊕ i < n . (c[e] ∧ P):
  body
```

The body runs once if `⊕_{i<n} (c[e(i)] ∧ P(i))` is 1, and not at all otherwise.

- `i` is bound in the record index `e` and in the mask `P`. The body must not read it.
- `P` is one positive predicate over parameters, tables and binders, without records.
- The body is one `X`, `Z`, `CX` or `CZ`: a gate that is its own inverse. The meaning in Lean relies on this
  (§7).
- The records `c[e(i)]` are written before the guard. If the unit of the guard does not write them, they are
  read from the kept source record register ([QPPM_TO_QEC_PASSES.md](QPPM_TO_QEC_PASSES.md) §8.8), as in the
  example of §3.
- The cost row charges the body once. The parity itself costs nothing.

| Refused | By |
|---|---|
| A range that is not `i < n`; a negated mask | Both readers (`Prog.parse_parity_guard`, `QParamSpec/Parser/StatementsAndSpecs.lean`) |
| A guard without a mask | The OCaml reader. The Lean reader takes the mask as true |
| A body that is not one of the four gates | The Lean reader |
| A body that reads the binder | The Lean reader; the OCaml scope check, as an unbound name |
| A binder with the name of an enclosing loop binder | The lowering to `.qec` (rule R-Parity in `lower_resolve.ml`) |
| A parity guard under a quantum control | The checker of `.prog` (`Prog_check`) |

## 3. Example

`GE2021.shared.prog/maskedPhaseParity.prog`:

```
gadget maskedPhaseParity[q: cb, c: cb + W](W, kL, kH, ppLow, ppHigh, tOff, cb):
  for 0 ≤ mL < 2^kL:
    for 0 ≤ mH < 2^kH:
      when ⊕ i < W . (c[cb + i] ∧ (Tbar[tOff*(W*2^kL) + i*2^kL + mL] >> mH) % 2 = 1):
        CZ(ppLow + mL, ppHigh + mH)
```

Its caller `ge2021UnlookPhaseup` measures the `W` qubits into `c[cb + i]` and then calls it. The specification
fixes the records to a basis value `r`, because reading a record dephases it:

```
spec maskedPhaseParity:
  ∀ r < 2^W . ∀α .
  requires  ppLow + 2^kL ≤ ppHigh  ∧  ppHigh + 2^kH ≤ cb  ∧  cb + W ≤ dim
  assumes   {{ Σ z < 2^dim . α(z) * |setReg(z, cb, W, r)⟩_q[0, dim) }}
```

The compiled gadget (`GE2021.qppm/maskedPhaseParity.qppm`) starts each cell with the parity and one ordinary
guard, whose body is the CZ as three π/4 rotations:

```
      parity m[7·mH+7·(mL·2^(kH))] <- ⊕ i < W . (c[cb+i] ∧ (Tbar[(W·tOff)·2^(kL)+i·2^(kL)+mL] >> mH) % 2 = 1)
      when m[7·mH+7·(mL·2^(kH))]:
        prepare |Y+> -> anc[3·mH+3·(mL·2^(kH))]
```

## 4. `.qppm`: the `parity` step

```
parity m[d] <- ⊕ i < n . (c[e] ∧ P)
when m[d]:
  body
```

Pass P6 writes the step (rule A-Par in `pass_alloc.ml`). It takes one fresh record `m[d]`, and the body takes
the records after it. The step reads the family `c[e(i)]`, writes `m[d]`, and has no quantum effect. In the AST
it is `Qppm_ast.ParityC`, in Lean `QParamPPMAST.parityC`. The guard on `m[d]` is an ordinary `when`.

## 5. `.qec`

```
parity c[d,d + 1) <- ⊕ i < n . (sel ∧ mask)
```

`sel` is the band of record bits whose parity is the outcome `c[e(i)]`, or `source c[e(i)]` when the unit does
not write the record. `mask` is `P` as an expression with value 0 or 1. The statement writes one new record bit,
and the following `when` reads that bit. The lowering refuses a family that does not resolve to one band per
value of `i`: `record-parity family … does not resolve to a per-trip band` (`lower_alloc.ml`).

The optional pass `record-fanout` turns a row of such guarded gates with one common control into the parities
and one fan-out product ([QPPM_TO_QEC_PASSES.md](QPPM_TO_QEC_PASSES.md) §8.5).

## 6. `.sysprog` and the resource VM

A small case from `ftq_vm/test_ocaml_record_parity.py`:

```
@300 ns  c[0:2] -> parity  bits=3  ⊕ rv_parity < 3 . (c[rv_parity:rv_parity] ∧ 1)  -> c[3]
```

The instruction is classical and has no quantum operands. It lasts one Pauli-frame update. Its read field is
the range that holds the family; `bits=N` is the number of bits that it reads. The record traffic is `N` bits
read and one bit written.

| Refusal code | Reason |
|---|---|
| `PARITY` | No `bits=N`; `N` is zero or larger than the read range; no family after `bits=N`; not exactly one record written |
| `PARITY_FAMILY` | The cells that the family reads cannot be bounded (with a classical memory) |

## 7. Meaning and proof in Lean

`Circ.cifPar v n rec cond body` is a constructor of the source language. It is not a derived form, because its
cost differs from the loop with the same meaning: `Circ.costN?` charges the body once, and the loop charges it
once per selected record.

- **Meaning.** `Circ.toBaseCom` lowers the guard to a chain: for each selected `k < n`, the body under the
  record `c[rec(k)]` (`toBaseCom_cifPar_foldl`). For a body `B` with `B² = 1`, the chain is `B` applied once if
  the parity is 1. No extra wire is needed. The lowering is defined for the bodies of `Circ.parBody` only,
  each of which is one unitary (`Circ.toBaseCom_of_parBody`).
- **Elaboration.** A parity whose body is such a gate and does not read the binder stays one node (`parKeeps`,
  `elab_cifPar_keep`), so the elaborated program also charges the body once. The record indices and the
  selection become literal tables (`GExpr.parTable`). Every other parity is unrolled (`elab_cifPar_unroll`).
  `GAt.cifPar_unfold` proves that the execution is that of the loop in both cases.
- **Compilation.** The `.qppm` step puts the parity on one fresh record, and the source has the chain.
  `parity_capsule` (`Descent/Passes/Observable/ObsParity.lean`) proves that the two agree for every observable
  on the data, with the error of the body, when the body is its own inverse and touches neither the selected
  records nor the parity record. `GP.parity` and `condPar_sound` carry this through the pass chain. The
  admission check `parBodyOK` establishes the conditions at a parameter point.

The CZ grid of the example costs `3 · 2^kL · 2^kH` Clifford gates, one CZ per cell
(`maskedPhaseParity_R_count_parsed_holds`).

## 8. Checks

| Test | What it checks |
|---|---|
| `compiler/test/qec_admission/record_parity_text.ml` | The guard compiles to the `.qppm` step and parses back; the `.qec` statement round-trips; three malformed guards are refused |
| `compiler/test/qppm_to_qec/surgery_semantics.ml` | On the state vector of the compiled circuit, the guarded qubit flips exactly when the masked parity is 1, for all eight masks of three bits; a circuit without the mask is detected |
| `compiler/test/qec_to_sys/guarded_parity.ml` | The template simulator of the system compiler runs a guarded operation when its parity record is 1 |
| `ftq_vm/test_ocaml_record_parity.py` | Time, traffic, record bandwidth and the refusals of the VM |

`cd compiler && dune test` runs the OCaml tests, `python3 -m unittest ftq_vm.test_ocaml_record_parity` the last.

## Limits

- The OCaml compiler does not check that the body is its own inverse. A program with another body compiles, but
  the Lean reader refuses it, so no theorem covers it.
- The admission check of the pass chain (`parLeaf`) accepts `X`, `CX` and `CZ`. A `Z` body passes the reader and
  not this check.
- The Lean proof covers the step down to `.qppm`. The passes from `.qppm` to `.qec` have no rule for `parity` in
  Lean, so a program with the guard has no certificate for that stage.
