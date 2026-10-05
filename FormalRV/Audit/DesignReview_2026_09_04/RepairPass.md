# GE2021 repair pass — 2026-09-05

This pass repairs the source conditions exposed by the previous complete zero-table
counterexample. It does not claim that the complete positive success bound is proved.
The prior validation manifest remains an immutable record of the pre-repair result.

## Classification and changes

1. **Specification bug: arbitrary lookup tables.** The actual shared `.prog` now
   names a public invertible base `g`, its inverse `gInv`, and a modular value for
   every used `T` entry. The first exponent register controls powers of `g`; the
   second controls inverse powers of `g^(N+1)`. Each register's physical input bits
   are reversed by the existing IQFT, so the tables account for that reversal.
   The add-only second multiplication pass uses the negative modular inverse.
2. **Specification bug: unrestricted measured-unlookup corrections.** Every used
   `Tbar` word is now tied to the Boolean ANF of `T`, with the actual sparse word
   offsets read by the source. This is a constructive finite arithmetic condition,
   not an assumption about the quantum output or the desired success event.
3. **Specification bug: coset capacity.** The top requires `N*2^cm ≤ 2^bits`.
   New shared lemmas prove that actual prepared terms then retain their residue,
   and that distinct residue offsets have disjoint basis supports. The existing
   low-level preparation theorem modulo `2^bits` was correct and remains intact.
4. **Program mismatch: missing runway encoding.** The plain initial binary coset
   does not have the radix/encoding consumed by multiple runway pieces. Lean now
   checks a no-wrap example where prepared word 16 decodes as residue 8 instead of
   1, and a separate no-slack example where a piece carry is discarded. The current
   top contract explicitly permits the single-piece specialization only:
   `gSep = pieceLen = bits`. General runway gadgets remain available; restoring
   the optimized top path requires an actual coherent encoder and its error proof.
5. **Specification bug: incomplete factor conditions.** The two polynomial root
   equations admitted composites and repeated factors. Bounded prime tests and
   distinctness now appear in the actual source. `FactoringReduction.lean` proves
   `g^(p*q+1) = g^(p+q) mod (p*q)` for distinct primes and an invertible base,
   using Mathlib's Euler/totient results.
6. **Specification bug: overlong copy windows.** Rounding up a final multiplication
   window must not allow it to read beyond its source register. The top and three
   loaded-chain specs now require `numWinMul*wMul ≤ regWidth(...)`; the individual
   loaded lookup additionally requires its window to fit and its full source and
   target registers to be disjoint. Otherwise copy and uncopy can observe different
   source bits, leaving address garbage.
7. **Specification bug: no approximation margin.** Correct tables and nonwrapping
   preparation still left the small-padding domain too broad. A finite diagnostic
   with N=21, base 2, cm=1 and ehL=3 gives approximately 0.0751992 for the good event,
   while its ideal modular control gives approximately 0.5020865. These are numerical
   checks, not Lean probability theorems. The intended application of the paper's
   deviation estimate is `2*sqrt(K/2^cm)` for K single-piece lookup additions. The
   source now reserves an error margin: `1024*K ≤ 2^cm`, `K=2*numMults*numWinMul`,
   and a final target of **1/16**, spending 1/16 of the ideal model's 1/8 floor.
   The coefficient 2 comes from the paper; the estimator uses a conservative 4.
8. **Specification bug: arbitrary base order.** A further ideal-oracle diagnostic
   gives approximately 0.0838537 for N=77, base 15 of order five, and factor sum 18.
   Thus even the ideal 1/8 floor cannot simply be transferred to every nonidentity
   unit. The source now imposes an explicit sufficient noncollision condition:
   no positive power below `2^nA + ehD*(2^ehL - 1)` may equal one modulo N.
   `FactoringReduction.lean` proves that this guard makes the modular labels
   injective on the actual signed exponent interval. This is a deterministic
   supported-input restriction; random-base selection and its failure/fallback
   behavior are not implemented by this quantum program. The source also requires
   `1 ≤ ehL`, matching the nonzero-event analytic theorem's exponent-width hypothesis.
9. **Legacy proof-interface bug: a mismatched factoring convention.**
   `ShorSucceedsWithBoundedProbability.lean` still pinned GE2021 to 1/8 and copied
   another variant's `d = p + q - 2` convention. Its GE-specific consequences now
   use the parsed 1/16 target and `d = p + q`, with `p*(d-p) = N`. Their names
   explicitly mention the assumed outcome row and recovery. These are conditional
   conversions, not independent success or classical recovery proofs.

The shared program and canonical/draft IQFT definitions are preserved. The quantum
body has not been replaced by an abstract ideal modular operation. No grammar changes
or new basic quantum semantics are introduced.

## Regression and constructive input

The former `ZeroTableCounterexample.lean` is renamed `ZeroTableRegression.lean`.
Its execution proof remains useful: it executes the actual source and proves that
the good event has zero probability for zero tables. Its headline now proves that
the repaired parsed precondition **rejects** that input. It no longer asserts that
the current contract has an admitted counterexample.

`scripts/generators/ge2021_tables.py` constructs deterministic table data using efficient modular
exponentiation and a Boolean transform. Its data is untrusted until checked against
the parsed source; the script is not a replacement semantic evaluator. The N=15
small fixture uses bits=5, cm=1, g=2, gInv=8, 240 lookup words and 600 used
phase words; it demonstrates table construction but does not meet the final budget.
The intermediate N=15 budget fixture (bits=23, cm=19) also fails the later large-order
condition and is retained only as table/budget test data. The full-contract fixture
uses N=437=19*23, g=2 of order 198, factor sum 42, label span 170, bits=28, cm=19,
W=9, 448 lookup additions, and 5853 total physical/record wires. Its tables are
constructed from 16 scalar factors, not thousands of unrelated literals.
`TableContractRegression.lean` is the source-bound nonemptiness and
table-corruption regression owner. Its final validation status is recorded below.
Its complete direct Lean check now passes: `requires_holds` certifies every parsed
clause at N437, `parsed_contract_inhabited` packages that witness, and the two
negative tests reject zero truth words and a used phase-bit corruption independently.
The four transitive clean-proof gates accept only standard Lean axioms.

## What still needs proof

The finite coset is approximate under repeated modular multiplication. Initial
no-wrap capacity is not an error bound for the whole arithmetic chain. A proved quantitative
deviation estimate, coherent multiplication invariant, actual modular-output
distribution, and transfer to the nonzero good-pair bound remain necessary. Merely
repairing the missing source hypotheses does not discharge these obligations.
`ArithmeticBudget.lean` checks the numerical allocation, not that the circuit obeys
the deviation estimate. Do not present its probability-arithmetic lemma as an
end-to-end circuit correctness theorem.

The current intermediate multiplication specs describe narrow cleanup cutpoints;
they still do not supply the coherent encoded-data invariant needed after exponent
Hadamards. The single-piece restriction is an explicit interim scope restriction,
not a claimed implementation of the authors' optimized runway construction.

## Attribution

The primary-source comparison is in `AuthorComparisonRepair.md`. The authors'
published construction supplies modular powers/inverses, extra coset capacity,
runway encoding, and approximation analysis. The checked repository counterexample
does not satisfy those conditions. No defect in the authors' algorithm has been
established in this pass.

## Validation

`RepairValidation.json` records the final results and exact inputs. The historical
`SuccessBoundValidation.json` is unchanged.

- The initial full fresh-source repair build failed on stale GE 1/8 wrappers.
  Those wrappers were corrected and passed their direct check and later builds.
- The final GE source refresh passed: 3,982 Lake jobs. It refreshed 24 readers,
  including three conservatively selected unrelated `.spec` readers. The refined
  source filter now recognizes those files and selects 21 readers for a GE-only run.
- The ordinary `FormalRV.Audit.Hoare` integration build passed: 3,983 jobs, including
  `TableContractRegression`. All 690 recorded inputs, including 637 local Lean
  modules, stayed unchanged across this integration check.
- The complete parsed N437 contract and both independent corruption regressions
  passed four transitive clean-proof gates. The new arithmetic, encoding, padding,
  noncollision, and conditional-wrapper proof owners also passed the aggregate.
- The generator and source-reader filter checks passed. Generated data remains
  untrusted; the parsed Lean proof above is the acceptance authority.
- **PPM propagation did not pass.** The current Lean emitter refused `powerProduct`,
  `powerProductRelease`, and `gIdealIQFTRead`: their temporary-site footprints vary
  with an outer loop index, which the maintained `loopLayoutOK` guard rejects.
  The process nevertheless returned zero. No unsafe fallback or metadata-only
  rewrite was used; the existing GE `.qppm` remains stale, including its old 1/8 row.
- The final OCaml comparison reports **two byte-identical, one different, zero
  refused**. GE2021 differs; Gidney2025 and CainXu2026 match. This command also returns
  zero despite the difference. The result is recorded as a failed artifact check.

The checked QParamSpec/Hoare repair must not be presented as a validated PPM export
or a complete success proof. `CompilerBoundaryRepair.md` identifies the allocation
boundary and the existing narrower routes; none provides a verified parametric
replacement for the full GE artifact.

## Additional design findings

- `bits` is used as the total prepared binary word width, while the paper's modulus
  width and padding are separate quantities. Keep that distinction explicit in
  interfaces and fixtures; the legacy header's hardcoded parameter counts are also
  obsolete. A future naming migration should preserve compatibility deliberately.
- `Ninv` is modulo `2^bits`, whereas `gInv` is modulo `N`. Increasing padding can
  invalidate `Ninv` even when N and g are unchanged. The new fixture needs
  `Ninv=262907037`; its `gInv` is 219. Data generation now carries this distinction.
- Exact mathematical powers make the source contract shallow enough for fuel 64,
  but literal evaluation at cryptographic sizes is impractical. A later scalable
  implementation can check a repeated-squaring certificate with local equations;
  it must not silently truncate a recursive spec definition at the evaluator fuel.
- Source bindings still drag a large semantic dependency graph into focused checks.
  Preserve canonical definition owners and separate lightweight parsed bindings from
  resource/proof demonstrations when reducing this coupling. Do not add another
  independent hand-transcribed definition to avoid the build cost.
- The current OCaml `progc --check` reports differences but returns exit code zero.
  The initial repair check did exactly this after metadata changed. Validation must
  inspect the summary, not accept the process status alone. This CLI status issue
  is recorded separately from the GE circuit repairs.
- The fresh-source build temporarily makes some rebuilt object files unavailable.
  A concurrent direct emitter invocation encountered a missing DJ object; it must
  be retried after the owning build, not worked around with manually written oleans.
