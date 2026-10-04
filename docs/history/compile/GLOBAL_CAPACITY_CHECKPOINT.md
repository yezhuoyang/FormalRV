# Global capacities across calls — 2026-09-17

The resource-first review exposed an actual missing-syndrome bug at the call boundary.
`GlobalCapacity/Captured.qppm` has three live Steane data blocks at its witness. Its `touch(n)`
gadget measures data block zero and never reads its scalar formal. Calling `touch(0)` nevertheless
captured the compiler-inserted global data width `n`. The old pipeline emitted **25** measurements.
Renaming only that unused formal to `d` emitted **61**: the omitted 36 are two idle blocks ×
three rounds × six stabilizer rows. The pre-fix QEC and system files are preserved under
`Examples/GlobalCapacity/Before`; they are counterexamples, not accepted release artifacts.

The existing family-interface containment check accepted this smaller captured extent. This is
why containment, scope checking, and preservation of implicit global dimensions are separate
obligations. A source-only free-variable analysis cannot see an implicit dependency inserted later.

## Shared native pass

`compiler/lib/qec_global_capacity.ml` derives its protected expressions from the actual program
data width and all typed program-family extents. It checks every syntactic call and loop in every
gadget and the program, including unused declarations and zero-trip bodies. Scalar actuals are
projected through the existing family-aware call interface. Every variable used by a protected
expression must remain unchanged when installing the callee bindings. Table-index and `tablemax`
bound dependencies are checked too; table names remain in their separate namespace.

Both public paths use this same pass: R1 checks its completed artifact before returning it; R2
checks supplied QEC before generating maintenance. Unsafe inputs receive a diagnostic suggesting
a distinct local name or passing the unchanged global parameter. Identity bindings remain accepted;
unrelated scalar shadowing remains accepted. This is conservative admission, not automatic alpha
renaming: a nontrivial but mathematically identical scalar actual may need simplification or a
different local name. No call ABI or loop unrolling was introduced.

## Lean boundary

`QecGlobalCapacity.raw_fixed` proves accepted simultaneous substitution leaves each protected
expression unchanged. `call_preserves` connects it to the existing caller-evaluated argument
binding semantics for all environments. `loop_absent`/`loop_preserves` prove invariance for every
loop iteration, rather than checking one witness. `check_sound` and `file_safe` derive the complete
structured admission facts from the finite checker. `Safe.call_dimensions` specializes them to
the actual projected call bindings.

The exported `capacity_files_checked` certificate extends the existing source/text/code,
extraction, native-plan and recursive-admission certificate. Its `dimensions` theorem covers all
declared bodies. `GlobalCapacity/Audit.lean` associates the historical QEC text with its checked
AST and demonstrates that the old scalar checker accepted it but the new pass refuses it.
The renamed Example receives a fresh complete native-plan certificate.

The existing `CallResources` native-plan fixture also captured the global logical-family extent
`1 + 3*e` when its gadget swapped formals `n,e`. Its old source and QEC are retained under
`GlobalCapacity/Before/CallResourcesCaptured.*`. The accepted fixture now uses local names
`trips,exponent`, retaining the same loop, rotation and reversed actual arguments. This is a
corrected declaration example, not a weakening of the checker. The release review also requires
the original source to be refused.

## Validation

- The generic preservation, projection and structured-checker proofs pass `#verify_clean`.
- The native capacity regression evaluates the actual emitted control tree: renamed and identity
  bindings both retain 61 measurements; constant data dimensions permit unrelated shadowing.
  It rejects source and direct-QEC bypasses, nested capture, zero-trip capture, table-bound capture
  and logical-family capture even when the data width is constant.
- The complete native test invocation found one failing old fixture (`CallResources`) and no
  other failures. After the local-name repair, the complete native-plan regression passes on all
  ten fixtures; the updated capacity regression passes too. No compiler behavior was changed
  after that full run, only the fixture, regression additions and explanatory comments.
- All 18 freshly regenerated corpus native-plan artifacts pass all **594** clean Lean checks,
  including complete source/code/text, native-plan, extraction, recursion, capacity and file-
  freshness obligations (`compiler/_scratch/global-capacity/corpus-lean.log`, exit 0).
  The historical/current capacity audit also passes (`audit-checked.log`, exit 0); the existing
  extraction and recursion audits pass after their saved certificates are regenerated.
  Four saved certificates
  and their QEC files regenerate exactly (normalizing only their output-path references); the
  saved capacity system fixture and historical AST export regenerate byte for byte.
- `ReviewQecExamples.ps1` includes the new audit, refusal, regeneration and freshness gates.
  The complete release script has not been rerun; this checkpoint does not claim that gate closed.

This closes the implicit-global-capacity capture bug class. It does **not** claim full OCaml
refinement or whole-program allocation composition. The latter still must connect accepted final
placements across sequence, loop, call and recursive frames to a whole-file resource bound.
