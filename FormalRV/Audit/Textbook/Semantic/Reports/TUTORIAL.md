# How a specification in a `.prog` file is proved

[Back to the semantic reference](../README.md)

This tutorial shows how one line of [`Shor.prog`](../../../../Examples/Shor/Shor.prog) becomes a Lean theorem
about that file. The example is the `outcomes` line of the program,

```
Pr[ rFound(c[0,m), m, r, a, N) ] ≥ 4/(π²·K(N))        K(N) = the largest k with k! ≤ N
```

because its proof uses every part of the chain: the parser, the values of the `define`s, the lowering to
circuits, the density semantics and the analysis of order finding. It is written for a reader who adds a
program or proves one more line of an existing one.

## 1. State the theorem about the parsed text

Every theorem takes its subject from the parsed file: `shShorReq.outcomes`, `shDefs.find? "cfDen"`,
`GadgetEnv.find shGadgets "measurePhase"`. Nothing is typed again in Lean and then proved about the copy. A
copy can differ in meaning although it reads the same: `SProp'.holds` compares integers and subtracts exactly,
so a version of a `requires` line over the natural numbers is another statement.

A test: remove the hypothesis that mentions the parsed file. If the conclusion can still be proved, the theorem
is not about the file.

## 2. Fix the parse first

Before the proofs, one theorem for each parsed piece says what the parser returned, with proof `rfl`:

```lean
theorem sh_outcomes_pin :
    shShorReq.outcomes = Outcomes.prPred shPred CmpOp.ge vanillaShorBound := rfl
```

If somebody changes the line of the program, this theorem fails, and the later proofs cannot continue about the
old text. `sh_cfDen_lookup` does the same for the `define` of `cfDen`. Both are in
[`RequiresDecode.lean`](../Contracts/RequiresDecode.lean).

Some facts about the parse do not hold by `rfl`. The band list `shPred.cBands` recurses through the arguments
of an application, which does not reduce for a symbolic predicate. Such a fact is a lemma (`shPred_cBands`), or
a hypothesis that the caller proves.

## 3. Give each `define` its value

The predicate of the example calls five recursive `define`s. Each has one lemma with the parsed body on the
left and the library's definition on the right:

```lean
theorem sh_cfDen_value :
    ∀ (k F o d qp qc pp pc : Nat) (c : Ctx) (Ke Oe De QPe QCe : SExpr), …
      SExpr.evalF shDefs (F + (k + 1)) c (SExpr.app "cfDen" [Ke, Oe, De, QPe, QCe])
        = (((cf_aux k o d pp pc qp qc).2 : Nat) : ℂ)
```

`cf_aux` is the continued-fraction recursion that the proof of Shor's algorithm already uses. Do not write a
Lean version of the `define` in between: a theorem that relates the version to `cf_aux` says nothing about the
file until the version is also related to the parsed body.

- **Fuel.** `SExpr.evalF` takes a fuel argument. State the lemma at `F + k + c`, where `k` is the depth of the
  recursion and `c` a constant, and use the induction hypothesis at `F`. The constant counts the calls inside
  arguments: `sh_ofIter_value` needs `F + k + 4`, because a `cfStep` sits in an argument of `modexpF`. One term
  that occurs at two fuels needs two instances of the lemma.
- **Operators.** The lemmas `valN_sub`, `valN_pow`, `valN_mod`, `valN_fdiv`, `valN_iteCmp_ne` and others give
  the value of an operator from the values of its arguments. They are in
  [`Basis/Rail/NatValues.lean`](../../../../QParamSpec/Basis/Rail/NatValues.lean). A missing one is added there,
  not in the file of one program.

`rFound_is_r_found` then reads the whole predicate back: it holds exactly when the library's `r_found` is 1 on
the bit-reversed record.

## 4. Instantiate a theorem, do not repeat its proof

`shor_bound_of_peak`
([`RelaxedQPEModMulImpl.lean`](../../../../Shor/VerifiedShor/RelaxedQPEModMulImpl.lean)) states the analysis of
order finding for any probability `P` of the measured value:

```lean
theorem shor_bound_of_peak (a r N m n : Nat) (P : Nat → ℝ)
    (h_basic_r : BasicSettingRelaxed a r N m n)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hP_peak : ∀ i, i < r → P (s_closest m i r) ≥ 4 / (Real.pi ^ 2 * (r : ℝ))) :
    (∑ x ∈ Finset.range (2^m), r_found x m r a N * P x) ≥ κ / (Nat.log2 N : ℝ)^4
```

`Shor_correct_var_relaxed` is this theorem at the probability of one fixed circuit. A proof about another
program instantiates it at that program's probability. When a proof mentions a concrete object in only a few
places, state it for an arbitrary object with the properties used there.

## 5. Read the measurement on density matrices

- **Compare indices, not label functions.** The trace of `outerOf dim f g = |f⟩⟨g|` is 1 when
  `funbool_to_nat dim f = funbool_to_nat dim g` and 0 otherwise. Two label functions that agree on `[0, dim)`
  and differ later denote the same vector, so a condition `f = g` is too strong.
- **Do not assume that labels are injective.** The labels of Shor's state after modular exponentiation agree
  for all control words with the same power `aˣ mod N`. The interference between these terms gives the peaks of
  the distribution. A proof that treats the labels as distinct computes another probability.
- **Use the lemma for sums.** `bandProj_mul_f_to_vec` projects one basis state. For a superposition,
  `bandReadsProb_of_sum_outer`
  ([`FourierReadout.lean`](../../../../QParamSpec/Basis/Readout/FourierReadout.lean)) expands `|ψ⟩⟨ψ|` into a
  double sum of `outerOf` terms and removes those that do not contribute.

## 6. The whole chain

```
Shor.prog
   │  the parse, by rfl                                        section 2
   ▼
parsed expressions, predicates and program
   │  values of the defines, reading of the predicate          section 3
   ▼
cf_aux, OF_post, r_found
   │  lowering of the program to a circuit, gadget by gadget
   ▼
state before the readout  →  distribution of the record  →  probability P
   │                                                           sections 4 and 5
   ▼
vanillaShor_outcomes_at_blockCtx : specOutcomesOf shShorReq …
```

The last theorem ([`OutcomesRow.lean`](../Readout/Outcomes/OutcomesRow.lean)) is the `outcomes` line of the
parsed program. Its hypotheses are conditions on the numbers (`1 < N`, `2·N ≤ 2^bits`, `a·ainv mod N = 1`, sizes
of the registers) and the equation that names the elaborated circuit.

## 7. Steps for a new line

1. Fix the parsed line and every `define` that it calls by `rfl`.
2. Prove the value of each `define`, from the parsed body to the library's definition.
3. Search [`Basis/Rail`](../../../../QParamSpec/Basis/Rail.lean) for the operator lemmas, and add a missing one there.
4. Read the predicate back as a statement of the library.
5. Compute the state and its distribution.
6. Look for a theorem to instantiate before writing the analysis.
7. End the file with `#verify_clean` for the new theorem. It checks the axioms. It does not see hypotheses that
   no input satisfies, so also give one input that satisfies them.

## 8. Common errors

| Symptom | Cause | Remedy |
|---|---|---|
| `motive is not type correct` | A rewrite inside the condition of an `if`; its `Decidable` instance depends on it | Prove the conditions equivalent, then `if_congr` |
| An instance metavariable is stuck | `Finset.sum_eq_zero` was applied before the `if` on the right was reduced | `rw [ite_eq_right h]` first |
| The induction hypothesis does not match | `simp` rewrote `↑(x*y)` to `↑x * ↑y` | `simp only [...]` with the needed lemmas |
| `← Finset.mul_sum` does not apply | The factor depends on the summation index | Move the factor out term by term |
| Every name of an `open` line is unknown | One name of the list does not exist | Check the namespace of each name |
| A change of a `.prog` file has no effect | Lake decides by the content of the Lean file, not of the `.prog` file | Delete the `.olean` of the module that reads the program |
