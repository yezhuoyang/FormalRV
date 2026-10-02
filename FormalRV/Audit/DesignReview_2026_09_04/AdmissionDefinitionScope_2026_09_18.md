# Arithmetic guard rebasing: checked define dependencies (2026-09-18)

The coherent readout source adds `mxClean(W, base, stride, cb, z)`. Its formal
`cb` parameter occurs in its body. The old admission proofs required **every**
source definition body to be syntactically fresh for `cb`. That blanket premise
is now false, although neither affected arithmetic guard calls the readout helpers.
This is a proof dependency integration failure, not a paper or transcription bug.

The repair preserves both public admission statements, all source clauses, the
circuit and every success bound. `HoareAdmissionDefinitions` selects 41 actual
parsed definitions and proves lookup agreement, closure under calls, and freshness.
`DefEnvHoldsCongr.holds_defEnv_congr` extends the maintained expression transport
theorem to complete source propositions, including bounded and amplitude binders.
Both sides use the existing QParamSpec interpreter. No alternate semantics or
unproved table-equality assumption is introduced.

`HoarePrimeStepAdmission.laws_shift` now checks that its complete law conjunction
calls only this closure. `HoareArithmeticAdmission.guard_rebase` requires the same
syntactic check, discharged for each of its six concrete guard uses; record-width
evaluation is transported through the checked closure as well. These are internal
dependency facts proved from the parsed syntax, not new program preconditions.

The read-only combined preflight passes its clean and dependency gates. Exact
candidate providers and results are in `tmp/admission-rebase-preflight-checked`.
The first aggregate's frozen inputs remain preserved. Normal module validation,
a fresh aggregate/census and canonical installation are still pending. This check
does not increase the strict closed-row count or establish a complete paper proof.


## Definition-scope repair installed and validated, 2026-09-18

The unchanged public prime-step and arithmetic admission claims now use the checked
41-definition closure. Normal module checks, the complete frozen aggregate, fresh
source bindings, the implementation census and post-install source refresh all pass.
The aggregate contains the complete proposition-transport and context-congruence gates.
No source obligation, circuit or success bound changes. This repair does not establish
an additional complete paper proof or an exact count of recursively closed rows.
Evidence: `tmp/readout-canonical-migration/canonical-installation/validation.json`.
