# Retained Gidney readout compiler admission

This milestone connects the two actual Gidney2025 readout gadget proofs to retained
calls. It does not certify a whole Shor artifact.

## Source proofs reused at the saved call

`GidneyReadoutCallTransport.original_source` takes the original QParam quantum and
outcome proofs, an explicit strided `Layout`, and `D+12*W < dim`. It returns one
actual execution of the saved `.call`, its parsed target quantum and outcome rows,
the parsed operation-count/error rows, physical record SSA/capacity, and the VM
access certificate. It requires no target semantic theorem from the client.

`GidneyReadoutCalls.generated` uses the existing compiler proof producer on the
retained source and target calls. Its library contains the raw compilation of the
actual source gadget. The saved gadget is parsed separately. Lookup, arity,
capture checks, source elaboration, saved scoping, local conditions and zero
compiler error are checked. The retained-call source elaborates to the original
gadget body with exactly one extra unit of structural fuel.

The saved-call/body denotation equality reuses the proved scoping equality. This
avoids expanding the quantum interpreter during proof checking. The focused
source-spec transport module checked in 16 seconds after this change.

## Caller allocation state

`GidneyReadoutCursor.packet` constructs a quantum compiler packet at arbitrary
incoming natural ancilla and private-record cursors `a` and `r`, and an arbitrary
existing classical binding map `cm`. No body packet or target semantics is a
premise. The existing producer supplies the packet after scalar layout admission.

The allocation is conservative and explicit:

| Quantity | Value |
| --- | --- |
| Protected data/public-record endpoint | `D` |
| Ancilla physical base | `D` |
| Incoming ancilla handle | `a` |
| Private record physical base | `D+a+3*W` |
| Incoming private record cursor | `r` |
| Syndrome wire | `M=D+a+12*W+r` |
| Admission condition | `M < dim` |
| Returned classical binding map | exactly `cm` |
| MX outgoing private record cursor | `r+9*W` |
| MZ outgoing private record cursor | `r` |
| MX outgoing ancilla cursor | `a+3*W` |
| MZ outgoing ancilla cursor | `a` |

The extra physical records include resets inserted by the real allocator. The
packet retains the existing local-frame and clean-resource guarantees, ready for
the existing sequence rule. This endpoint does not by itself prove the enclosing
program's record SSA or capacity declarations.

## Actual caller arguments and retained resource bounds

`GidneyReadoutCallBudgets.Arguments` contains four arbitrary `GExpr` arguments.
`source_arguments` proves their evaluation in the actual caller environment and
binding to the original source body. `budget` proves the saved retained call's
resource projection in any library whose first matching definition is the parsed
gadget. Measurement/frame upper bounds are `7*W` for MX and `W` for MZ, with no T
consumption. Here `W` is the actual first argument's evaluated value.

`execution_exists` constructs a finite resource execution and its bound. Thus the
budget does not rely on an unresolved call having no execution. This is resource
projection, not quantum execution or operand/capacity admission; those remain
separate certificates. All four arguments and exact arity are retained.

## Approximation and remaining scope

`GidneyReadoutCallTransport.approximate_source` preserves a nonzero input error
using `SpecErrorEmission.block none continuity input`. It does not prove the old
exact saved row from an approximate source. Compiler error is zero for these two
gadgets; inherited error is multiplied by the explicit continuity expression.
The existing continuity, input cleanliness and postcondition support obligations
remain premises of this general approximate endpoint.

Whole-program integration for Examples and the three Shor artifacts is still
open. In particular, the quantum endpoint is a formal-parameter call template;
the arbitrary-expression source/budget facts still need to be joined with target
substitution at enclosing call sites. Automatic inherited-error ceilings,
corpus-wide printed SSA/capacity admission and remaining specification columns
also remain open. No `.prog` or `.qppm` artifact is changed by this milestone.

## Validation

The cumulative target `GidneyRetainedAdmission` passed with 4,287 build jobs and
690 accepted tracked declarations, including 29 new declarations. All 21 audit
tests passed. Independent verification checked 966 dependency inputs, including
all 965 target inputs, with no mismatches, unrecorded inputs, missing/rejected
exports or unresolved literal paths. The source check completed at
`2026-09-11T01:12:26Z`; validation completed at `2026-09-11T01:12:31Z`.

Evidence is recorded in `GidneyRetainedAdmissionEvidence/`, including the manifest,
build log, exit code, independent source check and validation report. The manifest
SHA-256 is `a9c4e524483a29bcc36b4947f4c4854c570f1b007e55c906b39ef755a1e6b132`;
the build-log SHA-256 is
`1e2b9bdaf2ab3a418d0ae68972bb312685d7b737a9f5abd631fb398878b77226`.
