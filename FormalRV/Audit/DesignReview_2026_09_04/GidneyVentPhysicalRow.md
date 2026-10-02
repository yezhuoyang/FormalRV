# Complete physical-state contract for `ventCorrectAt`

The corrected `.prog` row names the target quantum word and the physical classical record
word on both sides. Previously, `ventCorrectAt_prepared_parsedCall` established only its
quantum postcondition on the target writer's globally zero-padded prepared state. The two
record-input controls established that the corrected precondition was satisfiable, but did
not establish the complete row for arbitrary valid caller states.

`Gidney2025/HoareVent.lean` now proves that complete row through the existing `SemanticAt`
interface. `semantic_of_requires` decodes the actual parsed numeric requirement;
`semantic_row` retains both source value quantifiers; `parsed_bound_call_correct` supplies
the lowering of the actual `ventCorrectAt` call and its complete quantified contract for the
same command. Scalar agreement, physical dimension, and zero standalone record offset are
explicit input bindings. No geometry, channel equality, output-state, or phase law is a
caller-supplied correctness assumption.

The proof reuses the maintained `ventCell_pair` result and the shared range and supported
pair-lifting rules. Fixed target and record words make each admitted matrix unchanged, even
when unmentioned wires carry arbitrary states. Hence the physical record clause and valid
state are preserved together with the quantum clause. A local proof bridges unit-trace basis
support to the existing reset-based marginal meaning of the scalar-ket postcondition; it
does not introduce a new partial trace or channel semantics.

The source row fixes `y` before stating its global scalar. That scalar cancels in its density
matrix, so this complete physical-state contract alone does not discriminate an incorrect
global sign. The independent `Semantic/BitAndValue.lean` source evaluator and
`ventCorrectAt_phase` vector theorem remain the exact phase evidence. The new result does
not silently strengthen this basis row into an amplitude-family specification, and it makes
no claim about the complete Gidney2025 factoring program.

Validation: direct `lake env lean -M 6500 FormalRV/Audit/Gidney2025/Semantic/Cleanup/HoareVent.lean` exited 0.
All six clean gates passed with only the standard `propext`, `Quot.sound`, and
`Classical.choice` axioms. Log: `gidney-vent-direct8.log`. `HoareAudit` now imports the new
owner and checks its complete parsed-call theorem. The root-owned ordinary build of
`Gidney2025.HoareAudit` passed as part of the 3,971-job batch, including all six gates.
No `.prog`, grammar, `.qppm`, or compiler file changed in this task.

The stale `vc_assumes_names_only_target` docstring in `Semantic/VentCorrect.lean`
was corrected: records are fixed by the classical state assertion, not by a numeric
requirement. Its theorem statement and proof are unchanged.
