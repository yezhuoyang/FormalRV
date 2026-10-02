# Gidney measurement composition and the remaining probability gap

Date: 2026-09-05. This pass changes no `.prog` clause, compiler artifact, basic command semantics,
resource semantics, axiom, or final success claim. The working tree's preexisting removal of the
historical Ekerå–Håstad development was preserved.

## Implemented and checked

`Audit/Gidney2025/HoareOutcomes.lean` adds an actual source-bound measurement endpoint and its
coherent extension. The proof path is the existing `c_eval`, the existing `mzCell` and `mzFold`,
the shared `Hoare.ExpMeasure.mzInto_pair_channel`, and the canonical `Triple.range` rule.

| Location | Result and exact scope |
| --- | --- |
| `HoareOutcomes.lean:38`, `mzDescending_lower` | The actual parsed call with its declared literal arguments `[W, base, stride, cb]` lowers to `mzChain`; there is no assumed source-lowering equation. Explicit fuel is `fuel + 6`, so the result cannot arise from a zero-fuel skipped call. |
| `HoareOutcomes.lean:58`, `mzDescending_pair` | A Hoare triple on an arbitrary basis pair, including off-diagonal pairs. The result is the outer product of the existing reset/record labels, multiplied by one iff every measured bit agrees and zero otherwise. Both input labels must have clean record slots. Bounds and cross-band separation are explicit. |
| `HoareOutcomes.lean:112`, `mzDescending_superposition` | The exact output for any finite coherent input `superOf`. Every surviving cross term is retained. No mixture assumption, normalization assumption, or final-probability premise is used. This is the measurement interface a coherent arithmetic-state proof can feed. |
| `HoareOutcomes.lean:137`, `mzFold_wire_zero` | Every released source wire is zero after the whole loop; later trips preserve earlier releases. |
| `HoareOutcomes.lean:159`, `mzDescending_prepared_semantic` | On the exact parsed prepared input, the parsed quantum reset assertion and parsed `Pr[c[cb,cb+W)=x] = 1` hold on the same output state. The source has no classical post clauses, which is checked rather than silently ignored. |
| `HoareOutcomes.lean:219`, `mzDescending_prepared_parsedCall` | One lowered command together with the preceding joint quantum/Born triple, attached to the actual parsed source call. It is at an explicitly instantiated `x` binder. |
| `HoareOutcomes.lean:246`, `mzDescending_kills_distinct` | Different measured words really remove the cross term. A reversible-copy substitute would fail this equation. |

These results are imported by `Audit/Gidney2025/HoareAudit.lean`; the seven new declarations
carry their own `#verify_clean` commands. All seven passed direct Lean checking, with only
`propext`, `Quot.sound`, and where needed `Classical.choice`. The public parsed endpoint has no
assumption of its desired outcome and does not reinterpret an outcome-only block as a quantum row.

The public parsed result is explicitly prepared. The source's assumes clause names only the data
band, whereas `Assertion.toVec` also initializes unnamed wires to zero. That initialization is
what provides clean records. It would be incorrect to advertise this as an unrestricted local
`BlockAt` on any state supported by the partial data-band assertion. `Ctx` expression-value pins
and `recBase = 0` remain visible; the latter aligns the source's absolute record slots with the
specification's classical-band interpretation. No context/state-record agreement is inferred.

The exact coherent extension is stronger than the prepared source row in a different direction:
it admits arbitrary finite amplitudes and labels, provided their actual record wires are clear.
It does not assert that the existing approximate-modular-exponentiation program produces a
particular EH state. That state theorem remains a separate obligation.

## Universal clean-record extension

A subsequent bounded extension removes the prepared-input restriction for the **quantum reset**
result. It uses the exported `Hoare.PairSupport.triple_of_pair_support` with the already proved
coherent `mzDescending_pair`; no diagonal-to-general-state inference is made.

- `HoareOutcomes.lean:263`, `mzDescending_universal`, proves
  `Triple (satCells cleanRecords) (mzChain ...) (satCells zeroSources)` for every surrounding
  matrix. The record list is `[(cb+k, false) | k < W]`, and the output list is
  `[(base+stride*k, false) | k < W]`. There is no assumed basis preparation, independence,
  purity, positivity, or normalization. The ordinary wire bounds, positive stride and source/
  record separation remain explicit.
- `HoareOutcomes.lean:298`, `mzDescending_universal_parsedCall`, returns the actual parsed call's
  lowering together with that universal contract.
- `HoareOutcomes.lean:314`, `mzDescending_local_assertions`, interprets the parsed source asserts:
  `parsed assumes AND actual clean-record support` implies `parsed ensures` after the actual
  command. The reset proof does not require the input data word to be fixed, so the parsed
  assumes conjunct is stronger than the core reset precondition. The required record cleanliness
  is exposed instead of being silently supplied by `Assertion.toVec`.

The reset conclusion is a support assertion, so its universal form appropriately also holds on
zero and nonnormalized matrices. No absolute Born lower bound is inferred from that support.
The probability-one readout theorem remains the separate prepared-input result described above.
The full program still owes a proof that its preceding arithmetic establishes fresh records at
this readout boundary; no such condition is assumed to follow from a ghost context value.

Direct Lean checking of the enlarged `HoareOutcomes.lean` exited 0 with **all ten** clean gates
accepted. The file was frozen and handed to the parent for its serialized normal build.

## Removed duplicate implementation

`Semantic/MzOutcomes.lean:136` previously defined its own recursive command chain and explained
that an old import problem forced the duplication. It now abbreviates the existing
`QParam.ExE.comAsc`. Its public type/name is retained for callers, with the same command shape.
`mzDescChan` at line 139 now derives its result with `Triple.range`, rather than a private recursive
proof. The invariant uses the existing `mzFold_slot_above` fact to show the next record is fresh.
The existing Born theorem consequently depends on the common range proof. No copy of the
measurement-cell matrix proof or extra command interpreter was added.

The preserved `hst` argument of `mzDescChan` is now reported unused: reset/record determinism
itself does not need distinct source wires; the later word-readback and coherent whole-word
statements do spend positive stride. It was retained to avoid unnecessary caller churn.

## Search of reusable success mathematics

Read-only search covered live `Shor/EkeraHastad`, `QFT/TwoRegisterQFT`, `Shor/WindowedShorConnection`,
`Shor/VerifiedShor`, Gidney's semantic/outcomes modules, and the older EH files in `git show HEAD`.
The two named EH/two-register folders currently contain README files only. Their README links
advertise removed source modules and are therefore stale. Historical code was inspected through
Git but was not restored into the user's heavily modified working tree.

The historical `Shor/EkeraHastad/EkeraEndToEnd.lean` provided these relevant interfaces:

```lean
ehProb_ge_of_good (ell m d j k)
  (hell : 1 <= ell) (hm : 2 <= m) (hdlt : d < 2^m)
  (hgood : EHGoodPair m ell d j k) :
  (2 : Real)^(-(ell + m + 2 : Int)) <= ehProb ell m d j k

ehShor_per_run_ge_eighth (ell m d)
  (hell : 1 <= ell) (hm : 2 <= m) (hd0 : 0 < d) (hdlt : d < 2^m) :
  (1/8 : Real) <=
    sum j in goodOutcomes ell m d, ehProb ell m d j (kPair ell m d j)
```

This is a transcription of the essential signatures, with ASCII spellings for readability;
it is not a new declaration. `goodOutcomes` filters every `j < 2^(ell+m)` by existence of a good
second word. It **includes zero**. The proof combines a count of at least `2^(ell+m-1)` with a
per-term lower bound of `2^-(ell+m+2)`, giving exactly `1/8`.

The historical `EkeraHastadCircuitMeasurement.lean` supplied `ehGate_per_run_ge_eighth` with the
same parameter hypotheses, but over a full two-register QFT measurement state built from
`ehInput` and `ehEnc`. Its target was the abstract integer function `x - y*d`, not the current
Gidney approximate residue arithmetic. The module explicitly documented that oracle seam.
`fiberCtrl_eq_conj_of_fibre_eq` is potentially reusable once a real target-fibre equality is
proved; it does not prove that equality for the actual Gidney circuit.

The live ordinary Shor bounds use a single-register order-finding event and a bound proportional
to `1/(log2 N)^4`; those interfaces do not prove this two-register short-log event.

## Concrete remaining obligations for the top `1/8`

1. **The currently specified event is different.** `Gidney2025.prog:329` conjoins EH goodness
   with a nonzero first word. The historical count includes the zero first word. Removing a
   counted term from a proof whose displayed lower estimate is exactly `1/8` does not preserve
   that estimate. A sharper nonzero count/mass argument or a separately bounded subtraction term
   is needed. This is an identified mismatch between theorem interfaces, not a proof that the
   intended mathematical bound is false.
2. **The circuit has no specified connection to `ehLogD`.** The name occurs in the top parameter
   list, its numerical upper bound, and the outcome predicate. No table equation or arithmetic
   invariant relates it to the function actually computed. One must state and prove the intended
   modular table relations, then derive the appropriate coherent target-state or fibre relation.
   Merely bounding table entries is not this relation.
3. **Parameter mapping and positivity need explicit treatment.** Historical `ell = my`,
   historical `m = mx - my`, and `d = ehLogD`. The source supplies `1 <= my`, `2 <= mx-my`, and
   `ehLogD < 2^(mx-my)`, but not the historical theorem's `0 < ehLogD`. Either the intended source
   domain must supply this or a theorem covering zero must be proved. Its absence alone is not a
   counterexample to the desired event bound.
4. **Approximate semiclassical QFT is not the historical exact QFT.** The actual source uses
   `gQftMeasure` with truncated gradient kickback, actual record layout and reversed word decoding.
   Its coherent implementation/error theorem must be related to the ideal two-register QFT.
   An ideal `1/8` bound without spare margin cannot simply absorb a positive approximation error.
5. **The basis-input QFT row is too weak for the algorithmic use.** The current `gQftMeasure`
   spec at source line 2091 has basis input and an outcome-only uniform distribution statement.
   Such a statement is insensitive to the phase correlations that distinguish QFT on an entangled
   arithmetic state. Its missing quantum ensures was not used as a `False` postcondition here.
6. **Top wrappers currently assume the central bound.**
   `FullSemanticCorrectness.lean:187` assumes `hMeasuredOutcomesRow`; the factor theorem at line
   219 also assumes it and classical recovery. `AllShorVersionsBornBound.lean:78` similarly
   projects an assumed row. These are conditional consequences, not success-probability proofs.

The constructive route is to keep the new coherent measurement step, prove the actual arithmetic
state/fibre contract, establish the approximate-QFT transfer with explicit error budget, and then
prove the exact nonzero event's analytic bound. Restoring removed historical files, weakening the
nonzero event, or assuming the final program probability would not discharge these obligations.

## Independent review of root's new shared interfaces

Read-only review of `QParamSpec/Hoare/MeasuredUncompute.lean` and `Hoare/Outcomes.lean` found no
soundness or vacuity blocker in their current statements.

- `phaseRelease_pair` uses the actual H / fresh record write / conditional phase-and-X sequence.
  Both record branches are preserved. The cancellation theorem spends source/record separation,
  clean records on both labels, the actual diagonal pair action of `P`, and a cancellation equation
  evaluated after setting the source and record to true. A basis-only action would not suffice.
  Scope remains one pair: applying this to a coherent source contract requires cancellation for
  all represented pairs and a source-lowering proof. It does not already prove any paper's unlookup.
- `bandReadsProb_nonneg` correctly needs positivity plus a distinct-wire list. Bounds and
  normalization are unnecessary for this nonnegativity claim. `eventReads_nonneg` supplies
  distinctness from the contiguous read band. Prepared-output positivity follows from the existing
  unconditional positivity-preservation theorem.
- `outcomes_of_goodMass` and `preparedOutcomes_of_goodMass` remove an unnecessary positivity oracle,
  but retain the accepted-mass lower bound as an assumption. They are sound transfer rules and
  must not be reported as derivations of the algorithm's success probability.

## Validation at lane handoff

- `LEAN_NUM_THREADS=2 lake env lean FormalRV/Audit/Gidney2025/Semantic/Readout/Outcomes/MzOutcomes.lean`: exit 0;
  preserved unused-argument warning described above.
- `LEAN_NUM_THREADS=2 lake env lean FormalRV/Audit/Gidney2025/Semantic/Readout/Outcomes/HoareOutcomes.lean`: exit 0;
  all seven hard axiom gates accepted.
- Parent reported normal Lake build of the migrated MzOutcomes passed and exported it.
- Parent owns normal compilation of the frozen new endpoint and source-fresh aggregate validation.
  No manual `.olean` export, concurrent Lake build, or compiler regeneration was performed by
  this lane in this pass.
