# System resource-field reader — 2026-09-18

This closes concrete R4 reader defects. It does not close general symbolic resource
composition, opaque rotation implementation, or the complete release gate.

The system reader still split every comma in calls, physical sites, classical bands and
resource headers. `tablemax(table, bound)` invalidated that assumption. Native lowering
of the actual `Examples/ResourceComposition/Table.qppm`, with Cuccaro's authored machine
supplied explicitly, produced a valid resource header that Lean refused.

Gadget headers had a related, more serious defect. Splitting every square bracket could
interpret a nested table-bearing header as part of the gadget's name and lose its totals.
A malformed explicit header could also become an accepted gadget with absent totals.
The original five probes returned `false, false, false, false, true`: the last acceptance
did not mean that its name and resource declaration had been preserved.

The QEC and system readers now share `QParamQEC/DelimitedText.lean`. The existing QEC
splitter was moved without changing its algorithm; `File.splitTop` retains its public
name. A bracket-prefix reader preserves nested table reads. The system reader uses these
helpers for all resource-bearing comma lists and gadget capacities. Explicit totals must
parse successfully and contain exactly the four distinct required fields. Empty call
arguments, extra/duplicate fields and malformed nested expressions are refused.

Validation:

- Eight executable Lean controls cover the four list contexts, exact gadget name/totals,
  missing and duplicate capacity fields, and four malformed-list cases. These are parser
  regression checks, not a universal parser-correctness theorem.
- The existing QEC table-header kernel proofs and ordinary system round-trip suite pass.
- `Examples/ResourceComposition/TableReader.sysprog` is the actual native output of the
  existing Table source. It round-trips, and three kernel-checked theorems preserve its
  exact table-dependent header, rotation demand and retained loop.
- The final normal build passes all 2020 jobs (`tablemax-reader-accepted.log`, exit 0).
- The review script regenerates this native fixture and compares its bytes before checking
  it. The root import registers its proofs. Script syntax validation passes.

The borrowed machine only makes this a reproducible reader fixture. The file retains an
opaque rotation and unbound system tables; no physical service or timing certificate is
claimed for it. `TableFile.lean` remains the separate uniform QEC resource theorem.

Reproduce from the repository root:

```text
dune exec --root compiler bin/main.exe -- qec ../FormalRV/Examples/ResourceComposition/Table.qppm --machine ../FormalRV/Examples/Cuccaro/cuccaro.machine -o _scratch/TableReader.qec
lake build FormalRV.Examples.ResourceComposition.TableReader FormalRV.QParamSys.RoundTrip FormalRV.QParamQEC.TableMaxFileControls
```

The registered small-system reader check and the large Cuccaro check are recorded separately
in the corpus release checkpoint. This local fix cannot certify stale or unchecked artifacts.
