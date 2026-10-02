# Third-loop caller storage admission

This continuation targets the canonical Gidney2025 `.prog`. The direct caller
layout check passed (`loop3-caller-layout-draft-4.log`), including all nine
clean-proof checks and three dependency gates. The fresh parent admission and
complete parsed input witness passed 3,790 jobs, exit 0
(`loop3-caller-admission-check-1.log`). The final **`Audit.Hoare` aggregate passed
4,578 jobs, exit 0** (`loop3-caller-aggregate-check-2.log`). All 37 reachable
Gidney source readers were freshly rebuilt. The new proof passed all nine clean
checks and all three dependency gates in this final aggregate. All 1,154 frozen
inputs still match (`loop3-caller-validation-inputs.json`): local Lean dependencies
of `Audit.Hoare` and the five canonical paper source files. The completed
validation record is `loop3-caller-validation-status.json`.
The preceding completed aggregate is the
[complete-loop checkpoint](Loop3CompleteContract_2026_09_10.md).

## Source defect and repair

The completed `gLoop3` implementation copies `W3a*w3` exponent bits and reads
residue windows through `W3b*w3`. Its source guard requires these windows to
fit. The guards of `gOnePrime`, `gPrimes`, `gApproxModexp` and `gidney2025` did
not supply either bound. Knowing `cl ≤ D` and `cl ≤ W3a*w3` does not imply
`W3a*w3 ≤ D`. Likewise, spacing for `ell+2` residue rail cells does not imply
spacing for an arbitrarily larger `W3b*w3` window region.

Added these two explicit QParamSpec clauses to all four existing parent rows:

- `W3a*w3 ≤ D`;
- `resBase + 3*(W3b*w3) ≤ helpBase`.

This restricts unsupported parameter choices; it does not identify a defect
in the paper's mathematical algorithm. The existing concrete admitted point
has `18 ≤ 21` and `211 ≤ 217`, respectively. Its theorem is rechecked against
the complete parsed guard, now 52 conjunction leaves. Circuit bodies,
assumes/ensures, resources, other rows, language and compiler are untouched.
`loop3-caller-source-preservation.json` checks that removing exactly the
four added clause pairs recovers all previous source bytes.

## Proof path

`HoareLoop3CallerLayout` reuses `HoareLoop3Layout.Layout`, the actual call in
`HoareUnloop3RecordSource`, and the existing source width/admission theorems.

- `forward_prefix_le_width` proves that the first three executed calls fit
  inside `cWidthPrimes(1)`, justifying each truncated subtraction.
- `layout_of_one_prime` derives all eighteen required layout fields solely
  from the parent source guard.
- `called_layout` identifies the actual third statement, actual parameter
  order, array-derived modulus and shifted local/persistent record bases.
- `layout_of_primes` applies the existing per-iteration parent admission,
  so this storage obligation is supplied for every executed prime index.

These are admission theorems. They do not yet apply the complete loop Block
inside a coherent prime-state proof and are not counted as new gadget
implementations or new semantic call applications.

The first aggregate pass also caught the deliberately pinned tail offset in
`TrivialCircuitFailsTheOutcomesColumn.lean`: the four final layout clauses now
start after 48 earlier conjuncts, rather than 46. Updated both the source pin
and its proof use. The four clauses and the nonzero-outcome regression remain
the same. The repaired regression passed its direct check
(`loop3-caller-outcome-regression-check-1.log`) and the final aggregate.
The first aggregate failure and exact two-index correction remain recorded in
the validation status and `loop3-caller-source-shape-fix.json`.

## Remaining issues found

1. Parent guards still omit the actual ANF-table equations required by both
   `gLoop1` and `gLoop3`. The top resource-admission witness uses
   `Tanf[j] = (7*j+3)%8`. It certifies the top requires, not these callee table
   equations. Adding table requirements must include a real table construction
   and a proved nonempty input domain; assuming them in Lean would not close
   the source chain.
2. A table guard needs adequate expression-evaluation fuel. For the existing
   third-loop witness, the ANF fold uses 16 selectors and 17 output bits:
   `anfFuel 4 17 16 = 309`, before wrapper overhead. The old top witness's
   evaluation fuel 64 cannot simply be reused for that stronger guard.
3. Basis-support loop Blocks do not preserve relative phases between different
   logical inputs. The coherent prime proof still needs measured record/data
   correlations and the reverse caller's phase-bearing state handoff.
4. The active gap map still listed the completed outer loop and final ensures
   as unfinished. Those entries are corrected. Historical reports retain their
   dated claims.
5. `Semantic/AnfFoldValue.lean` still mentions the removed
   `Arithmetic/PowerProductLookup/ANF.anf_eval_decodeReg` path. The maintained
   finite ANF inversion and packing lemmas are in
   `QParamSpec/Basis/PhaseTable.lean` and `PhaseTablePacking.lean`. Its historical
   “remaining work” comment is also stale: lookup and release support contracts
   now exist. Existing docstrings were left intact in this proof continuation.

6. Further caller inspection found a separate source guard mismatch:
   `gOnePrime` requires `accBase + 3*(f+2) ≤ resBase`, while both `gLoop4` and
   `gLoop4Step` require `resBase ≤ accBase`. Their actual call preserves these
   two arguments. For natural `f` these inequalities are incompatible. This
   is a specification admission defect; it is not evidence that the paper's
   arithmetic algorithm is false. The fourth-loop row needs its geometry
   repaired and its corresponding source proof rechecked.
7. The witness's ANF regions also need an overlap audit before constructing
   genuine tables. For prime 0, third-loop step `j=8,k=0` starts at
   `3072 + 16 + (8*8)*16 = 4112`. Fourth-loop step `j=2` starts at
   `4096 + 2*2*4 = 4112`. Both indices are executed at the current witness.
   The current fourth-loop requires does not relate its ANF data to the
   claimed `lookup4Val` either. A shared address does not by itself prove
   incompatible required coefficient values; that compatibility remains to
   be checked. A new semantic witness may need different table offsets.

8. Build/interface debt remains: parser-time `.prog` IO is not automatically
   tracked by Lake. This guard-only edit requires explicitly refreshing 37
   reachable source readers and rechecking many consumers. Large binding modules
   mix arithmetic definitions, gadget bodies and specs, so unchanged semantic
   proofs are rebuilt after small guard edits. A future build refactor should
   keep checked source binding while isolating stable definitions/bodies from
   individual spec rows; skipping refreshes would conceal stale proof inputs.
   The concrete first split is `Resource/Bindings.lean`: lines 39–49 currently
   put `gGadgets`, `gProgC`, `gDefs` and seven row bindings in one module.
   Extract the stable program/gadget/definition bindings into a source-core
   module, preserve their `ResourceProof` names through a re-export, and migrate
   semantics that only need those definitions to that narrower import.

9. `called_layout` proves argument and formal-parameter binding, not the
   whole enclosing call's command lowering. `HoareLoop3Contract.lower` lowers
   the actual body in its parameter environment. The caller still needs the
   corresponding literal-substitution lowering, respecting nested calls and
   loop binders. Reuse `elab_call_idM` and the existing capture/substitution
   infrastructure; do not assume that expression-level `CircIR.eval_subst`
   automatically proves an elaboration equivalence for arbitrary nested calls.
   This boundary is separate from table admission and coherent state transfer.

10. A second dependency-direction issue is concrete:
    `QParamSpec/Basis/IQFTUniform.lean` imports `Audit/Vanilla/Proof.lean` for
    the existing ladder lemmas. That audit module also owns corpus program
    bindings. Move the existing generic ladder proof into a stable shared
    module and have both the corpus audit and basis helper import it. This is
    a proof-ownership refactor, not a reason to introduce new QFT semantics.

Gidney's coherent outcome and full recursive coverage/use remain open.
Missing source rows remain Gidney 5, CainXu 22, GE2021 0.
