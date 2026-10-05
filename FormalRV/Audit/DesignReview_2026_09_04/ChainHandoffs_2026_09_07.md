# Chain handoffs continuation, 2026-09-07

The requested endpoints are the canonical CainXu2026 and Gidney2025 `.prog`
programs. Neither full outcome chain is closed. This continuation changes no
`.qppm` files and introduces no new command or density semantics.

## CainXu2026: preparation reaches the arithmetic input

`HoareModExpInput` interprets the actual parsed modexp input tensor, including the
extra ancillary register, the wider padded data registers, spectators, control,
and fresh arithmetic records. Its `input_pin` is an equality against the parsed
`assumes`, not a separately authored input specification.

`HoareModExpInputLayout.geometry_of_top` derives this input layout from the actual
top requirement at the renamed call. In particular, `eBase = expWire`,
`anzBase = ancZone`, `ctrlIdx = ctrlWire`, and `cb = ctrlWire + 1`.

`HoarePreparationModExp.preparation_density` identifies the complete prepared
density with that input. It uses the existing finite-family collision-sum
reindexing interface. Off-diagonal terms are included; a support or diagonal-only
argument would not justify the following Fourier transform. The amplitude table
is constructed from the two finite cosets and exponent superposition.

`HoarePreparedIQFTChain.preparation_modexp_iqft` joins both coset calls, Hadamards,
primitive X, modexp, and IQFT using `Triple.seq` and consequence. It consumes the
three preparation rows and the guarded modexp/IQFT rows. It assumes no intermediate
state equality and no outcome probability. `HoareModExpTables.modexp_pre_of_top`
derives the complete modexp admission, including both table clauses, before that
row is used. Its array premises identify the source inputs with natural-valued
tables; they do not assert table correctness.
The target is equality of the retained IQFT output marginal, not the terminal
program outcome.

The accompanying `parsed_prefix_from_contracts` binds this to the first six
statements. `HoarePreparationLowering` removes the inherited `ArrEnv = []`
restriction: its coset, Hadamard, and IQFT adapters prove equality of the actual
elaborated circuits and reuse the existing GE lowerings for arbitrary arrays.
The six-statement source theorem now retains the caller's array environment.
The modexp command is supplied with its exact parsed-call lowering and guarded
row. A future unconditional endpoint must establish that row for the same arrays;
a contract for a differently instantiated command would not suffice.

`HoareModExpScalars` isolates and derives all 25 scalar conjuncts of admission.
Its remaining table guard is a structural projection of the parsed requirement,
with its quantifier shape checked, rather than a copied table specification.
`HoareModExpTables` derives those clauses by reindexing the top row's table bounds
and phase law over the actual nested loops. `phase_word_value` transports the
existing GE phase-word evaluator through six checked source definitions. There
is no new proof of phase-polynomial algebra. The final six-statement endpoint has
no extra table-admission premise.

## Gidney2025: missing mask budget repaired

The top guard previously bounded only
`P*W4*(Mtrunc(765770679491,20)-1) < trunc`. The coherent `gApproxModexp` row introduces
an independent `s < 2^maskBits` and writes `s + approxResidue(P,y)`. Its own guard
already required the mask to fit as well. The caller therefore did not supply the
callee's overflow condition.

The canonical top guard now states
`2^maskBits + P*W4*(Mtrunc(765770679491,20)-1) <= trunc`, with the existing
`trunc <= 2^f`. The correction is in `.prog`; the scalar condition is not hidden
in a Lean theorem hypothesis. The existing admissible witness has enough room:
`2 + 2*9*730294 = 13145294 <= 14000000`.

`HoareMaskAdmission` pins the same guard in both parsed rows, evaluates the actual
truncated-modulus definition, and proves the no-wrap consequence for every mask
value and bounded contribution. It does **not** yet prove the contribution bound
for the actual full arithmetic execution, the table laws, or a success probability.
The concrete overflow check demonstrates insufficiency of the old scalar budget;
it is not a claim that the paper's actual execution attains that example.

## Review findings

1. **Empty array environments in source adapters.** The older CainXu coset and
   IQFT lowering lemmas fix `[]`. The new composition fixes this through adapters
   to the existing arbitrary-array GE lowerings, with circuit equalities checked
   by Lean. The table-dependent modexp implementation still needs to be proved
   against its actual caller arrays.
2. **Overly broad imports couple the papers' builds.** Refreshing one Gidney2025
   source binding temporarily made the CainXu chain's imports unavailable, through
   shared modules that pull in paper-specific resource/semantic aggregations.
   Narrow these dependencies in a separate focused refactor. A shared finite-family
   proof should not require an unrelated paper's entire resource bindings.
3. **Proof-gate messages alone are not a build verdict.** A failed exploratory Lean
   invocation can print accepted dependency gates for later declarations. One failed
   input-proof invocation even printed an empty-axiom acceptance after earlier
   elaboration errors. The compiler still returned failure. Always require exit 0
   and the full module/aggregate result; do not grep acceptance lines to claim a proof.
   This is a reporting caveat, not evidence of a Lean kernel soundness failure.
4. **Hard-coded instance and missing laws in Gidney2025.** The source has hard-coded
   prime/log/CRT tables while `ehLogD` is independent. The top guard still does not
   supply the arithmetic row's prime-array and loop laws, or connect those tables to
   the claimed short logarithm. The mask repair alone cannot establish `Pr >= 1/8`.
5. **Source IO is invisible to ordinary Lake dependency tracking.** After a `.prog`
   edit, refresh its readers with `scripts/build/build_hoare.py`; an unchanged `.lean`
   timestamp is not evidence that its binding reflects the current source.
6. **Declaration existence is not chaining.** The remaining missing source rows
   and unproved child-to-parent compositions are independent of the six-statement
   CainXu result. Neither parser coverage, dependency gates, nor the final build
   count certify full outcome closure.
7. **Misleading wire name corrected.** The new prefix initially called
   `restWires`' result `retained`; it is now `discardedWires`. The resulting
   equality compares the retained marginal after forgetting those wires.

## Remaining full-chain obligations

- CainXu: identify the parsed modexp output with the existing arithmetic reference
  state at sufficient recursive evaluator fuel; consume the exponent-measurement
  row; compose the final readout and cleanup; transport the finite-coset Fourier
  probability bound into the exact parsed outcome. The child-gadget contract ladder
  also remains incomplete. Complete scalar/table admission does not discharge it.
- Gidney2025: the top row still lacks the arithmetic row's prime-array and loop
  laws. The coherent arithmetic and two Fourier measurement inputs are not joined,
  and the hard-coded arithmetic instance is not connected to `ehLogD`. The mask
  fix and existing Fourier admission do not prove the final success bound.

## Validation

All compiler invocations below returned exit code 0:

- Gidney2025 source refresh: `FormalRV.Audit.Hoare`, **4,194 jobs**, including
  the updated source-admissibility witness (`mask-admission-source-build.log`).
- New prefix and mask modules: **4,072 jobs** (`chain-handoffs-modules-build.log`).
- Aggregate after registering both endpoints: `FormalRV.Audit.Hoare`,
  **4,202 jobs** (`chain-handoffs-aggregate-build.log`).
- The final prefix contract-use gate consumes all three row-hypothesis groups.
  Its dependency gate cites all seven required proofs and avoids all three
  forbidden implementation-row shortcuts. All new public proofs pass the axiom gate.
- `git diff --check` passed for the edited tracked Lean/source/gap-map files.

The counts certify successful compilation, not either full outcome chain.
`ChainHandoffsValidation.json` records the final source hashes and explicitly
marks both full chains false. Previous-turn validation JSON remains historical.
