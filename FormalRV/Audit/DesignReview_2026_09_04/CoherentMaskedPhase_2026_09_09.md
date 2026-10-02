# Coherent masked-phase source contracts — 2026-09-09

This continuation repairs `maskedPhaseFlips` in the canonical GE2021, Gidney2025,
and CainXu2026 `.prog` sources. The GE2021 shared source also supplies the draft.
The language, gadget bodies, parameter guards, and resource formulas are unchanged.
No `.qppm` file is part of this change.

## The source defect

The previous row bound two fixed basis values and multiplied the output ket by
`(-1)^exponent`. In the density interpretation that scalar cancels against its
conjugate. Consequently the row could not distinguish the intended phase action
from the identity channel. An odd-exponent witness alone did not fix this: it
checked a scalar, not an observable relative phase. This was an incomplete
repository specification, not evidence of an error in any published paper.

Each original row now quantifies over an arbitrary amplitude function and sums
over both register values. The coefficient index `u + 2^(2^kL)*v` covers the joint
register space. The output places the prescribed sign inside the sums. This
retains relative phases between values instead of hiding them in a global sign.
The input and output both name the complete two bands; no spectator is silently
required to start at zero by the universal contract.

## Proof ownership and interfaces

- `GidneyEkera2021/Semantic/MaskedPhaseFlips.lean` retains the existing CZ-grid
  semantics. `mpf_basis_action` extracts the existing component calculation;
  `maskedPhaseFlips_correct` uses linearity to prove the new parsed amplitude row.
  Its public numeric/context signature is preserved for existing callers.
- `GidneyEkera2021/HoareMaskedPhaseFlips.lean` derives separation and fit from
  `requires`, proves the actual command avoids every omitted wire, and applies
  the shared `PreparedAt.block_of_avoids`. Its `parsed_block` relates the real
  five-argument gadget call to a guarded universal `Block`, for all amplitudes
  and arbitrary spectator states.
- `Audit/HoareMaskedPhaseContracts.lean` transports that proof to the actual
  Gidney2025 and CainXu source blocks, checking definition agreement and parsed
  call equality. It does not duplicate the implementation proof.
- `GidneyEkera2021/MaskedPhaseContractRegression.lean` proves that the actual
  source row and its universal `Block` reject the identity command. Its admitted
  input is `|0> + |10>` in the framework's basis indexing; the phase action gives
  `|0> - |10>`. The off-diagonal density entry `(0, 10)` changes from `1` to `-1`.
  It proves the guard is inhabited and that the output names every wire.
- Removed five unused prepared-path wrappers in `TransplantedLeafSpecs` and
  CainXu's `HoareLeafContracts`, plus their now-unused phase field-congruence
  wrapper. A repository-wide Lean reference search found no external consumers.
  Each paper's `HoareMaskedPhaseFlips.parsed_block` is the public source-call API.
  The shared GE implementation proof and source-field/definition checks remain.

## Review and remaining boundaries

1. Basis-state phase assertions are inadequate for coherent substitution.
   `powerProduct` and other intermediate rows must still be reviewed at that
   strength; a checked selected-bit support row is not a phase contract.
2. A standalone source contract does not establish that recursive callers
   consume it. The measured-unlookup implementation still has its existing pair
   proof. No unused premise or artificial dependency gate is added to pretend
   that this caller has already been migrated. Its registers can be entangled
   with the address and measurement history, so a pure local marginal cannot be
   assumed at that call. The next interface step is to derive local pair action
   from the universal amplitude row, using polarization and the existing channel
   linearity, then justify extension to the caller's spectator registers. This is
   a proof-rule/contract-consumption task, not a reason to add another evaluator
   or duplicate the existing CZ-grid basis proof in the caller.
3. The source survey remains GE2021 33 reachable / 0 missing rows, CainXu 50 / 25,
   and Gidney2025 50 / 23. Replacing three rows does not close missing declarations.
4. Gidney2025's outcome implementation remains open, including saved release
   masks, accumulated vent phases, missing compute-time unloop phases, coherent
   handoffs, arithmetic/table conditions, and the approximation/success estimate.
5. CainXu's proved canonical program call remains distinct from the standalone
   `cxModExp` row under its broader own guard.
6. The shared Hoare README still described CainXu's final probability as open
   and did not identify the new universal proof owners. Its endpoint guidance and
   proof-owner table have been corrected. Historical reports retain their dated
   claims; the current manifest is the status authority.

## Validation

- `phase-coherent-source-survey.json`: checked parser/survey, exit 0; the source
  coverage counts above are unchanged.
- `phase-universal-build-2.log`: shared universal contract, 3,859 jobs, exit 0.
- `phase-regression-check-13.log`: source and universal-Block identity rejection,
  with all clean-proof and dependency gates passing, exit 0.
- `phase-coherent-final-aggregate-3.log`: **Audit.Hoare, 4,475 jobs, exit 0**.
  This includes all final Lean edits, the wrapper removals, both paper adapters,
  and the integrated regression. No custom axiom or admitted proof was added.
- The source refresh invalidated the generated traces of all 68 reachable source
  binding modules. The first attempt failed on a misplaced module comment and
  was stopped after that was corrected. The intermediate aggregate then reached
  its root with the new regression import before that module had a build artifact;
  the final build recomputed the dependency graph and passed. Neither failed log
  is counted as successful validation.
- All five source hashes in `FullChainValidation.json` were checked against the
  final files. No `.prog` edit occurred after the source refresh. The only source
  edits in this continuation are the three strengthened phase rows.

The GE2021 and CainXu canonical semantic endpoints remain checked. Gidney2025's
outcome implementation and complete recursive source-contract closure remain open.
