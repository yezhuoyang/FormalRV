# GE2021 compiler acceptance boundary

Date: 2026-09-05. This was a read-only investigation of the final validation refusal.
No compiler, descent definition, source program, or generated QPPM artifact was changed.

## What the current Lean emitter can establish

The maintained source emitter refuses `powerProduct`, `powerProductRelease`, and
`gIdealIQFTRead`. The refusal is the conservative allocation check, not a failed
source parser or an invalid mathematical table witness.

`FormalRV/Descent/CoherentPPM.lean:638` defines `loopLayoutOK`: the lower bound,
incoming resource base, and one-iteration footprint must all be independent of
the new loop binder. Ascending loops apply this check at lines 706 and 722;
descending loops apply it at line 738. Accepted loops use
`base + (i-lo)*bodyPitch` and advance by `(hi-lo)*bodyPitch`. The regression
`FormalRV/Audit/CompilationApproximation_2026_09_05/LoopOrdinal.lean:108`
proves refusal of a varying pitch, while `accepted_layout_invariant` at line 129
states the supported stability property. See also `LoopAllocation.md:25` in that
same audit directory.

The rejected GE bodies exhibit exactly the unsupported pattern:

| Gadget | Actual source | Outer-index-dependent inner work |
|---|---|---|
| `powerProduct` | `FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog:868` | At outer index `i`, the inner loop has `2^i-1` CCX iterations. |
| `powerProductRelease` | Same source, line 885 | At outer index `i`, the measuring inner loop has `2^(k-1-i)-1` iterations. |
| `gIdealIQFTRead` | Same source, line 1039 | The controlled-rotation loop ends at `m*wExp+i`, so its length varies with outer index `i`. |

There is no maintained Lean route that accepts all three while preserving the
whole symbolic GE artifact:

- `Circ.toQParamPPMAST` delegates to the guarded pending compiler
  (`CoherentPPM.lean:765`). `lower`, `lowerIn`, `lowerPooled`, and `eventsOf` all
  call that same entry point (lines 1489, 1503, 1512, 1518). Pooling therefore
  cannot repair this refusal. Pooling also has a separate preparation-time and
  semantic limitation documented at lines 1423–1429.
- Scoped call expansion repeats the same guard in
  `FormalRV/QParamPPM/ScopedCalls.lean:97`, `:104`, and `:111`. It does not provide
  a varying-footprint allocation fallback.
- The narrower `Circ.toPPMSym` supports the X/CX/CCX-only `powerProduct` body
  (`FormalRV/Descent/Parametric.lean:51`). It defers allocation until elaboration
  through `lowerFlat` (line 87), with an existing semantic theorem in
  `FormalRV/Descent/ParametricDenote.lean:68`. However, its refusal arm at
  `Parametric.lean:56` includes H, Rz, measurement, classical conditionals,
  calls, and quantum controls. It cannot cover release or IQFT.
- Existing `elabAt` can instantiate and unroll finite loops
  (`FormalRV/QParam/Elab.lean:368`, `:374`, `:380`), after checking complete
  grounding and resolving calls. A resulting straight-line circuit can use the
  monotone allocator. This produces a concrete parameter instance, not the
  requested parametric source artifact or a new compiler-correctness theorem.
  The old `scripts/DumpGE2021Coherent.lean:35` imports the now-absent
  `FormalRV.Shor.Program.GE2021IdealQFT`, so that historical script is not a
  maintained fallback for the repaired source.

A future symbolic extension needs a proved binder-free upper bound, or a proved
prefix-sum allocation, integrated into the existing compiler and certificates.
Removing `loopLayoutOK` would restore the overlap risk the guard was introduced
to prevent.

## OCaml has a broader route, with a confirmed separate bug

`compiler/lib/ppmc.ml:366` implements `loop_arm`. It calls
`Prog.bound_over_e` at line 384 to choose an iteration-independent bound, then
uses the iteration ordinal and advances both ancilla and record cursors. This
broader route explains why OCaml accepts GE while Lean refuses it. The project
currently has no proof that its bound finder agrees with, or safely extends,
Lean's guarded allocation rule.

A new counterexample was confirmed using the existing compiled
`formalrv_compile.cma` in the installed OCaml 4.14.1 toplevel. No build was run.
The problematic arm is `compiler/lib/prog.ml:267`:

```ocaml
| GDiv (a, b) -> both
    (fun (la, ha) (lb, hb) -> (GDiv (la, hb), GDiv (ha, lb))) a b
```

It treats division as decreasing in the denominator even when the lower bound
of the denominator is zero. But `Prog.eval_e` explicitly defines division by
zero as zero (`compiler/lib/prog.ml:158`). Therefore, for `e=1/i` over
`0 <= i < 2`, `bound_over_e` returns `1/0`, which evaluates to zero, while
`e` at `i=1` evaluates to one. The actual toplevel result was:

```text
bound=1/0 evaluated_bound=0 actual_at_1=1
```

This reaches the allocator, not just a standalone arithmetic helper. Executing
`Ppmc.to_ppm` on the following AST, then enumerating `PrepMagic` sites with the
existing `Prog.eval_e`, produced duplicate resource preparation sites:

```ocaml
CSeq (
  CForRange ("i", GLit 0, GLit 2,
    CForRange ("j", GLit 0, GDiv (GLit 1, GVar "i"), CH (GLit 0))),
  CH (GLit 0))
```

```text
prepared_ancilla_sites=[0,1,2,0,1,2], unique=false
```

The first outer iteration is empty; the second performs one H. The following H
then reuses the same sites because the outer cursor advanced by the false zero
bound. A repair must reject a denominator interval containing zero or use a
bound justified for total natural-number division. This investigation does not
claim that this particular denominator pattern occurs in GE2021. It does show
why OCaml's broader acceptance cannot serve as a proved safe substitute for the
Lean refusal. The analogous `IdxExpr` arm at `compiler/lib/gexpr.ml:553` has a
different evaluator: index division by zero raises (`:121`), so the same silent
zero-bound conclusion must not be transferred to it without separate analysis.

## Final validation interpretation

The repaired source and its semantic/regression aggregate can pass Lean while
symbolic GE emission remains unsupported. The maintained emitter reports the
three refusals and returns without writing that artifact
(`scripts/emitters/EmitQppmExamples.lean:134`). A process exit code of zero does not mean
that every requested artifact was emitted. Similarly, the observed OCaml
`progc --check` result was two matching artifacts and one GE mismatch, with zero
refusals and exit code zero; it does not establish agreement for GE.

The existing GE `.qppm` was preserved as an older artifact. No claim of fresh GE
artifact generation, compiler equivalence, or final artifact validation follows
from these checks. The source-level proof results and this remaining compilation
boundary must be reported separately.

A minor documentation cleanup remains: `CoherentPPM.lean:679` still says loop
trips share sites and indexing is not implemented, although the guarded loop
arms below now index iterations. That historical comment should be brought into
line with the actual acceptance scope when the allocation owner next edits it.