# Source batch to factory resource bounds — 2026-09-19

This closes the local R3 factory-accounting connection. It does not close M5 or the general
native-plan induction. No new OCaml defect was found or native implementation changed here.

Previously the delivery examples checked exact ports and supplied separately calculated
numeric work totals. `SystemMagicResources` now joins the actual QEC allocation/magic batch,
its complete emitted request list, and the independent physical resource certificate.
For arbitrary code width, source count and environments, it proves:

- The number of requests equals the evaluated source batch count.
- Every request has the correct species and complete encoded output: `n` qubits for T/Y,
  `3*n` for CCZ, without treating multi-logical packing as a smaller factory output.
- The resolved factory produces exactly that width and reserves its required workspace and
  minimum latency, using the same contract as the physical resource checker.
- On every service axis, source count times factory demand times minimum latency is a lower
  bound on actual work. The factory slot and declared internal service demands are both charged.
- That work bounds capacity times completion time, including any independently certified
  rescheduling of the same instructions. No separately computed work total is a hypothesis.

The checker is for a batch region, not an arbitrary whole program. Callers must still bind the
selected code and physical base to their source/artifact placement; the example does so using
the existing artifact definitions. The physical certificate charges the other emitted operations.
Factory output state/fidelity is the declared implementation contract. This introduces no
fault-tolerance claim, threshold assumption or new axiom.

## Actual artifacts and validation

`Examples/DeliveryPorts/SourceResources.lean` uses the existing parsed TSerial, CCZSerial,
TParallel, TSlowPrepare and TSlowFactory outputs plus the actual LP2/CCZ `MultiLogical` output.
It derives the T and CCZ 1000 factory-slot-nanosecond lower bounds from their source counts,
and all service-axis lower bounds for LP2's 5000 ns factory request. Mutation controls remove
one request, duplicate one request, or truncate its encoded qubit range. Each is rejected.
An empty batch requires no factory request.

- `compiler/_scratch/magic-resource-core-build.log`: normal Lake build passes, 3767 jobs;
  all nine generic clean-proof gates pass.
- `compiler/_scratch/magic-resource-examples.log`: normal Lake build passes, 4105 jobs;
  all twelve new artifact/negative-control clean-proof gates pass.
- `compiler/_scratch/magic-resource-direct-final.log`: fresh direct check passes all twelve
  gates again after integration. The review script parses successfully and edited tracked files
  pass the whitespace check.
- `compiler/_scratch/magic-resource-native.log`: native delivery extent controls pass;
  all eleven regenerated delivery fixture files match the saved files byte-for-byte.
- `compiler/_scratch/magic-resource-lp2-native.log`: actual LP2 source/machine/specification
  recompilation passes; both QEC and system artifacts match the saved files byte-for-byte.
  The intentional preparation-only fixture still reports 35 qubits and 6000 ns.

The example is imported by the root and included in both normal and direct fresh-file checks
in `ReviewQecExamples.ps1`. The complete root build and full release script were not run here.
Remaining closure obligations are general native-plan composition and emitted-syntax connection,
remaining selected-service/source connections, and the fixed full release matrix. The overall
engineering estimate remains 96%.
