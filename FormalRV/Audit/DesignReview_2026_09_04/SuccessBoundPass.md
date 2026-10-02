# Success bound pass: 2026-09-05

This is the historical pre-repair pass. Read `RepairPass.md` for the current source,
its budgeted 1/16 target, and `ZeroTableRegression.parsed_rejected_execution`.
The admitted-input counterexample and old manifest below describe the earlier source.

This pass answers the request to prove the actual full Shor success bound. A theorem about
an assumed output distribution is not treated as completion. The final source-fresh
validation and adapter repair are recorded in `SuccessBoundValidation.json`; earlier
pass manifests are historical snapshots.

## Mathematical work

`Shor/EkeraHastad/NonzeroSuccess.lean` proves the full finite nonzero good-event sum is at
least `1/8` in the existing integer-label Ekerå–Håstad probability formula. Its hypotheses
are `1 ≤ ell`, `2 ≤ m`, and `0 < d < 2^m`. The proof removes the zero first word from the
counted event and pays for that lost contribution using a nonzero zero-residue pair whose
interference lower bound is twice the ordinary one. The final event sums over all pairs;
it does not assume the desired probability or only count a hand-selected event.

The recovered modules are mathematical owners, not the old program-success capstone. See
`SuccessEventAnalysis.md` for provenance and the cyclic-group limitation. In particular,
the integer-label formula is not automatically the distribution of modular exponentiation.
Adding an impossible no-wrap condition to an RSA domain would not close this gap.

`Shor/EkeraHastad/SourceEvent.lean` uses the existing `SExpr.evalF` to prove that the
source's natural balanced-residue formula equals the analytic centered-residue absolute
value. Its seven gates passed direct Lean. `Audit/SuccessEventBindings.lean` checks the
actual definition bodies and nonzero event shape for all three sources and the GE draft;
these source pins are separate from identifying the circuit's probability distribution.

`QParamSpec/Basis/PhaseTable.lean` constructs Boolean ANF coefficients from a truth table
and proves the transform is involutive. This supplies an actual candidate construction
for the phase correction data. The natural-number packing and the source `Tbar` gate
instantiation still need their own equality proofs.

`QParamSpec/Basis/CosetBoundary.lean` proves a concrete boundary defect using the existing
coset circuit: when `cm = bits` and `N` is invertible modulo `2^bits`, every residue offset
prepares the same uniform state. `Audit/CosetBoundary.lean` binds this fact to actual GE
and Cain source calls. This is a preparation theorem, not yet a full-program refutation.

`QParamSpec/Basis/IQFTUniform.lean` proves the zero-processed-prefix/uniform-suffix loop
invariant using the existing inverse-QFT stage action. Its five clean-proof gates passed.
`GidneyEkera2021/HoareIQFTUniform.lean` applies that shared result to the source's two ladders,
arbitrary supported density matrices, and its Hoare loop rule. Its six clean-proof gates
also passed the ordinary Lake build, without introducing another interpreter.
`HoareSegCoh.lean` and `ZeroTableProgram.lean` similarly address actual zero-table source
steps. Their final checked status belongs in the validation report, not inferred here.

## Source and interface defects fixed

1. GE and Cain permitted `ehL = 0`, outside the nonzero-event analytic theorem's domain.
   Their source requires now say `1 ≤ ehL`. Gidney now requires positive `ehLogD` explicitly.
2. Gidney's `cb` was a physical address used as a surface classical slot. The event reader
   added `top` again. `cb` is now the surface offset already passed by the actual calls;
   physical spacing constraints use `top + cb` explicitly. The concrete witness changes
   from surface slot 34939 to 34644; its physical first record remains 34939.
3. Gidney's source requires bounded the bare exponent widths, not both physical event
   endpoints. They now bound the two actual endpoint expressions. The proof derives the
   event-window fit from parsed requires, removing the previous extra Lean `hwindow` premise.
4. `gProgC` has one owner beside `gGadgets` in `Resource/Bindings.lean`; semantic consumers
   need not import the complete resource calculation just to obtain the parsed program.
5. The hand-maintained 44-conjunct numerical witness mirror is obsolete. The maintained
   witness is checked against the actual parsed requires, including the new constraints.
6. Old comments overstated what finite constant-output experiments established and left
   the ideal nonzero-event margin unresolved. They now identify the proved analytic model
   and the concrete arithmetic/approximation transfer still required.
7. Existing IQFT lowering lemmas were unnecessarily fixed to the empty array environment.
   Their proofs are parameterized over the caller's array environment, retaining names and
   explicit arguments. IQFT does not inspect tables, but the surrounding program has them;
   this change removes an artificial composition obstacle without duplicating the lowering.
8. Removed `Audit/SpecSatImpliesShorFactors.lean` and its root import. Its headline factoring
   conclusions projected an already-assumed outcomes component of `specSat`, retained an
   arbitrary successful recovery-function hypothesis, and used `d = p+q-2` independently of
   the current source's `ehD = p+q` root equations. No proof body depended on these wrappers;
   the root now imports the substantive zero-output regression directly. Historical review
   notes retain references as evidence of the removed interface.
9. GE's draft bindings no longer live inside its inverse-QFT correctness proof. The new
   `HoareBindings.lean` retains their public namespace and owns the parsed environment,
   definitions, and draft spec. The actual measurement suffix imports this small owner.
10. Empty-array specialization also obstructed the reusable constant-preparation,
    multiplication, coset, and runway lowerings. Comparing a concrete source call under
    its real arrays with an empty-array theorem consumed over 11 GB in one elaboration.
    The existing lowerings now infer the array environment; their gate algorithms and
   semantic proofs are retained. The general Hadamard loop lowering already existed and
   is reused directly, avoiding a duplicate or changes to the large `Basis/Rail` owner.
11. The fresh audit found one resource-only caller whose literal arguments no longer
    determine the generalized array environment: `draft_body_wire_count` now calls
    `iqr_body_subst (aenv := [])` explicitly. Its footprint statement and circuit remain
    unchanged. This was an inference failure in the adapter, not a failed semantic claim.

## Complete parsed-program counterexample

`ZeroTableWitness.lean` checks every parsed top-level requires clause at N=15, distinct
factors 3 and 5, and zero T/Tbar. This is an actual source precondition certificate.
`HoareCopyWindow.lean` proves arbitrary-density cancellation of the actual width-one
copies around independent record mixtures. `HoareSegCoh.lean` proves the actual zero-table
QROM channel and constructs its lowering certificate, including all its record branches.

`ZeroTableCounterexample.parsed_counterexample` now passes the ordinary Lean build and
the transitive clean-proof gate. It proves all of the following together for the actual
parsed GE2021 draft:

- Every parsed `requires` clause holds at the shared N=15 witness.
- The input is exactly the parsed all-zero preparation and has trace one.
- The actual draft gadget environment and program lower at fuel 64 to the command used
  in the semantic proof.
- The parsed accepted event has probability exactly zero after that command.
- Consequently, the parsed `outcomes` column, which requires at least `1/8`, is false.

The canonical source and draft have equal program bodies and top-level specs, checked
in the same module. This is a counterexample to the current source claim, not a claim
against the published algorithm. It assumes no final distribution or gadget correctness
oracle. Only Lean's standard `propext`, `Quot.sound`, and `Classical.choice` remain in the
headline theorem's axiom report.

The proof reuses the existing semantics throughout. `ZeroTablePreparation` establishes
the loop's clean-cell assertion. `ZeroTableProgram` proves the actual loaded cell's
four-record mixture. `ZeroTableLoop` uses canonical sequence and range rules for all
48 cells, tracking the 192 fresh arithmetic records at wires 72–263. The inverse-QFT
proof then establishes zero exponent wires 59–64 and fresh exponent records 264–269.
`ZeroTableOutcome` executes the actual measurement/readout suffix and excludes every
accepted reading because its first word is zero.

The resumed ordinary build passes all 18 loaded-cell gates, 19 loop gates, three IQFT
composition gates, and 13 complete-program gates. Evidence is in
`success-resume-build.log` (loaded cell), `success-conclusion-build.log`, and
`success-final-assembly-build.log`. The first log also contains unrelated obsolete
call-capture example failures and superseded loop/composition failures; use the latter
two logs for the final composition. Source-fresh validation is recorded separately in
`SuccessBoundValidation.json` and `success-source-fresh-build.log`.

## Conditions that cannot be silently assumed

The top GE/Cain contracts constrain `T` by width but do not specify the required modular
products. `Tbar` is not tied to `T`. Zero tables satisfy these conditions. Several existing
intermediate prepared rows assume an all-zero exponent, even though the program reaches
them after Hadamards. A proof cannot use those prepared rows as universal local contracts.

Independent runway pieces implement addition modulo each piece width. Connecting this to
logical modular multiplication requires the actual encoded coset/runway invariant and its
finite-padding error budget. An exact modular arithmetic postcondition cannot be inserted
as if it followed from these bit-level addition lemmas.

The full success theorem is false under the present GE source preconditions. A positive
theorem requires a justified source repair as well as the circuit and error arguments.
Excluding only this numerical witness, requiring merely a nonzero table, or assuming
the desired final distribution would not supply the missing algorithm specification.

When a justified modular-table contract is added, the current witness's `requires_holds`
is expected to fail. Replace that certificate with a proof that the corrected requirements
reject the witness; retain useful generic circuit lemmas. Do not preserve a shadow copy
of the invalid source specification merely to keep the negative theorem compiling.

## Build and reviewability observation

A change to call-placement capture in another active task invalidated the shared semantic
closure during this pass. Normal rebuilding exposed and then recovered missing dependency
objects; no manually generated `.olean` files were used. Even a GE inverse-QFT check imports
DJ and Grover proof modules through the large shared `Audit/Vanilla/Proof.lean` owner. This
coupling makes small semantic changes expensive to validate. A later mechanical extraction
of existing Fourier, arithmetic, and binding owners would improve this without introducing
new semantics. Such an extraction must retain the existing theorem names and proof gates.
The resumed `Audit.Hoare` closure contains 631 local Lean modules and 71 source-binding
modules. Its fresh build spent 211 seconds rebuilding `Audit/Vanilla/Proof.lean` alone.
These are measurements of this working-tree validation, not general performance estimates.
The Gidney negative-witness module also imports cross-paper audit modules, so its local
record-window proof waits on GE and Cain source bindings. This dependency is not logically
needed by the Gidney result and should be removed by extracting the generic probability
lemmas to their shared owner.

## Resume check: obsolete call-capture import

The new final assembly originally imported `QParam/Ex5_CallCapture.lean` solely for
argument-value congruence. A normal build exposed many stale assertions there after
reverse-call support changed the elaborator. The maintained core
`QParam.Elab.elab_call_idM` already supplies the needed rule, including the non-reverse
name condition. The final proof now uses that rule directly and does not pull this
obsolete example into the canonical proof dependency graph. Repairing the entire old
example remains separate; it is not part of the success theorem's trust dependencies.

## Final validation

The canonical `Audit.Hoare` target passes with 3977 jobs. The forced source-fresh pass
rechecked 71 binding modules and accepted the complete counterexample; it found the
one array-inference error described above. After that verified adapter repair,
`lake --no-cache build FormalRV.Audit.Hoare` exited 0 using the freshly built bindings.
All `.prog` hashes were unchanged throughout both runs. The final compiler check
returned three byte-identical outputs, zero differences, and zero refusals.

`SuccessBoundValidation.json` preserves both build results, the single Lean input
change, the final source hashes, and the scope limits. This validates the maintained
Hoare audit target; it does not claim a complete repository or QEC pipeline build.
