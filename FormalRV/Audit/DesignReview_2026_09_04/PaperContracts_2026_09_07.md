# CainXu2026 and Gidney2025 contract continuation

Scope: semantic proofs for the canonical Audit `.prog` files. No `.prog`, `.qppm`,
grammar, evaluator or basic semantic definition was changed in this continuation.

## Actual obligations closed

* CainXu `cxIQFT`: `HoareIQFTContract.iqft_correct` proves its complete coherent
  state row under the actual parsed `cxDefs`. `iqft_block` promotes it using the
  already proved full-input-coverage rule. `iqft_program_stage` ties it to the
  actual sixth program statement, including the `ancZone` argument rename.
* Gidney2025 `maskedPhaseFlips`: `TransplantedLeafSpecs.Row.maskedPhaseFlips_correct`
  reuses the existing GE circuit proof, after proving agreement and closure of the
  definitions used by the two state columns. The parsed-call theorem also ties
  the circuit's `Tbar` table to the specification table.
* Gidney2025 `powerProduct`: `HoareLeafContracts.powerProduct_correct` proves every
  output-bit obligation at arbitrary width, by transporting the established GE
  row. Its parsed-call endpoint uses explicit arguments and the actual Gidney
  callee. Its source-guard endpoint decodes the numeric hypotheses from `requires`.

These are state-column claims; they do not silently include a resource certificate.
The two transplanted Gidney rows have no outcome assertion beyond `none`. Their
basis rows do not determine a coherent phase action inside the complete algorithm.

## CainXu contract composition

`HoareIQFTRequires.conditions_of_top` derives the six arithmetic conditions needed
by the existing IQFT circuit proof from the actual top precondition. It uses the
source's two-word lengths, alignment and layout. It does not claim the full extra
workspace guard of the callee has separately been re-encoded.

`HoareModExpIQFT.vector_pre` reifies an arbitrary predecessor vector using the
existing finite-family amplitude collector and computational basis. The IQFT's
parsed assumes is proved equal to that vector; no handoff equality is assumed.
`iqft_from_row` consumes the actual CainXu row at that constructed amplitude table.

`mod_post_names_exponent` reads the actual modexp output and proves that it names
every exponent wire. Consequently every discarded wire is an IQFT spectator.
`modexp_iqft_from_rows` composes the two actual rows by `Triple.seq`, using the
existing reset-frame theorem to handle old measurement records. Its dependency
gate excludes `gIdealIQFT_correct`, so the consumer cannot bypass its IQFT row.

The parsed pair endpoint binds the five renamed modexp formals (`lg`, `anzBase`,
`eBase`, `ctrlIdx`, `cb`) and the IQFT ancillary formal. It derives IQFT arithmetic
conditions from the top guard and discharges the IQFT row. Modexp's prepared row
remains an explicit hypothesis about the parsed statement-5 command. The result
starts at modexp's assumes, not the whole-program initial state, and establishes
the IQFT postcondition up to the old modexp records.

## Review findings and remaining work

1. The old definition-transport blockage was overstated. Well-founded equation
   lemmas suffice; locally generated bindings should be unfolded before `simp`.
   The misleading long diagnostic was replaced in `TransplantedLeafSpecs`.
2. Full coherent input coverage matters. Applying a prepared row again after
   prepending a second amplitude binder creates the wrong context. The new block
   proof instantiates the root-context row once.
3. Equal assertion syntax is not definition-environment equality. Both directions
   must account for the transitive `rev`/`bit` and `ppSpec`/`bit` dependencies.
4. Basis density correctness of a phase gadget does not prove relative phases.
   The Gidney leaf results must not be advertised as coherent arithmetic proofs.
5. CainXu still needs the coherent preparation/modexp connection, the actual
   QCLA modexp row implementation, its complete caller guard, and the terminal
   event/cleanup composition. The arithmetic reference-vector interpretation
   is still required for the final success bound.
6. Gidney2025 still lacks the canonical coherent accumulator contract, a `gPrimes`
   spec and a usable coherent QFT measurement contract. Its missing `ensures`
   currently makes the corresponding Hoare block impossible on an inhabited
   input domain; this was already checked by `HoareRequirements`.
7. Further source audit: CainXu and GE exponent-measurement `requires` separate
   `cb` from the two quantum bands but do not themselves state `cb + n <= dim`.
   The proved measurement drivers require that physical bound, and the program
   caller supplies it. Audit the standalone row before claiming its guard alone
   suffices; this continuation does not claim a new counterexample or repair.

Validation: the initial three-row/caller-condition build passed 3815 jobs in
`paper-call-contract-build.log`; pair integration passed 3900 jobs in
`paper-contract-integration-build.log`. The final `lake build FormalRV.Audit.Hoare`
passed **4184 jobs** in `paper-contract-aggregate-build.log`. All new theorem
endpoints passed clean-proof checks, and both CainXu composition gates passed.
The four canonical `.prog` source hashes match the earlier 4177-job checkpoint,
so this continuation required no source-reader refresh. Exact hashes and scope
are recorded separately in `PaperContractValidation.json`.
