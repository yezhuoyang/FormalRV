# R1 second-round findings

Reviewed the frozen snapshot at `C:/Users/yezhu/AppData/Local/Temp/FormalRV-CompilationReview2-331e64fce4de44d29015d2941309ef01`. No compiler or example source was changed. Outputs here are reproduction artifacts, not replacements for canonical examples.

## P1: recursive calls get zero resource width, so caller and child reuse the same SSA identities

Canonical `Examples/Lookup/40_Lookup.qppm:168` recursively calls `unaryQROMSegCoh(d-1,...)` and then continues with new preparations. The compiled `Examples/Lookup/40_Lookup.qec:235` passes the child the bases `ancilla=144, LogicalAncilla=21, syndrome=1320, c=63`. Immediately afterward, lines 236–243 allocate `LogicalAncilla[21,22)`, allocate `ancilla[144,152)`, write `syndrome[1320,1392)`, and write `c[63,66)`. At `d=2` the child runs its `d=1` body and starts at local indices zero in all four resources. Its first accesses therefore overlap the parent's subsequent accesses. Its initial syndrome band becomes `[1320,1368)` and its first classical measurement becomes `[63,66)`.

`rules1.ml:1113–1130` lowers self-calls against a zero-width stub. The eventual body is kept without a second allocation pass; `rules1.ml:1150–1169` merely multiplies local widths by `d`. That also assumes one recursive child and an empty base case, although this actual gadget has two recursive children (`qppm:168,192`) and a nonzero lookup leaf. The emitted local code contains 39 logical allocations per internal node and up to `3*W` per leaf; its recurrence has a binary tree, not `d` nodes.

The full canonical numerical witness is `d=2,W=1,addrBase=0,ancBase=2,posBase=4,posStride=1,ctlW=5,dim=9,T[0..3]=0`. The program sets its source record base to `ctlW+1=6`; callee values are `segLen=1,segStride=base=tOff=0,cb=6`. These satisfy the source program's numerical preconditions (`qppm` final specification; `.prog:121–133` for the callee).

`agent_ppm_lookup_witness.qppm` is the frozen canonical file with only that witness added. Running the frozen compiler produces `agent_ppm_lookup_witness.log`: `SSA VIOLATED`, including parent `[1320,1392)` versus child `[1320,1368)`; `ancilla[8685] ALLOCATED TWICE`; and classical double writes. The independent address calculation above does not depend on the correctness of those checkers.

Correction: solve the actual resource recurrences including each branch and base case, then assign every recursive call a disjoint band using that solved width; refuse if this cannot be expressed. Scaling a final header cannot repair bases already embedded in the body.

## P1: caller-produced classical outcomes cannot cross a gadget boundary

Canonical Gidney2025 `.qppm:419–444` defines `mxDescending`, which writes each result to `c[cb+k]`; `.qppm:510–513` defines `ventCorrectAt`, which reads earlier results at `c[mBase+stride*b]`. These gadgets are used in the same cleanup chain: `gUnloop3Step` calls `mxDescending` at `.qppm:349`, its caller `gUnloop3HalfA` is called at `.qppm:372`, and the following `ventCorrectAt` call at `.qppm:373` addresses that cleanup record band.

R1 relocates each producer's logical result into a fresh transversal parity band. In canonical `.qec:51`, `mxDescending` writes local `c[k*12+9,k*12+12)`. But `.qec:102` keeps the consumer's original source index as local `c[mBase+stride*b,mBase+stride*b+1)`, losing both relocation and parity width. `rules1.ml:294–300` does this fallback for a slot not locally bound. Gadget contexts start with empty slot maps (`rules1.ml:1104–1110`), and the call interface (`rules1.ml:789–822`) neither transfers the producer's result map nor accepts a selector for the consumer's incoming result. The consumer additionally receives the current allocation cursor as its record base, although it reads an earlier allocation.

`agent_ppm_crosscall.qppm` extracts both gadgets verbatim from the frozen paper example and composes `mxDescending(1,0,1,40)` with `ventCorrectAt(40,1,1,1,1)`. The source writes and then reads the same `c[40]`. The generated QEC writes the result to `c[9,12)`, gives the consumer record base 12, and its unchanged local `c[40]` therefore becomes physical record `c[52]`. `agent_ppm_crosscall.log` reports `c[52] READ UNWRITTEN — consumed at program/ventCorrectAt/b=0, produced by nothing`. `condFlattened=0`, so this failure is independent of the first review's missing outer conditions.

Correction: represent measurement results as explicit logical result selectors or return a source-to-target relocation map from every call. Inputs must refer to the producer's band and decoding parity; they cannot be rebased as if they were outputs freshly allocated by the consumer.

## Probe commands

Use the frozen compiler executable, followed by:

```text
qec Audit/CompilationReviewRound2/agent_ppm_lookup_witness.qppm -o Audit/CompilationReviewRound2/agent_ppm_lookup_witness.qec
qec Audit/CompilationReviewRound2/agent_ppm_crosscall.qppm -o Audit/CompilationReviewRound2/agent_ppm_crosscall.qec
```

The compiler's `qec` command also emits an adjacent `.sysprog`. Logs are saved alongside both probes. The fresh `agent_ppm_lookup.qec` duplicates the canonical offending calls without adding witness metadata.
