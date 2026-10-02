# Gidney2025 source vent contract repair

This is a bug in the repository's specification, not evidence of a defect in the author's
controlled-phase algorithm. No gadget body, language rule, or resource formula was changed.

## Confirmed contradictory input obligation

The former `ventCorrectAt` row quantified every `mr < 2^width`, then required one fixed
`Ctx.regs` band read to equal that `mr`. `SpecBlock.pre` applies the requires clause at every
bound assignment. At width one, its `mr=0` and `mr=1` instances demand the same value equal
both zero and one, independently of the numeric record store.

`VentPriorGuardDiagnostic.parsed_pre_rejected` proved this directly from the old parsed row,
with arbitrary `records : Nat → Bool`; its direct check passed with standard axioms only
(`gidney2025-vent-prior-guard-final4.log`, exit 0). The old source SHA256 was
`22CDE5A85A2FAD5013739E782A7D7130D0C7F0B033D6E74ADA77DED89338EEDD`.

The record equation now appears in the input and output classical state assertions. The
requires clause keeps its stride, bounds, and record/target separation conditions. Thus a
caller must establish record agreement on the physical input and retain it on the physical
output; assigning a value to `Ctx.regs` does not discharge that state obligation.

The existing standalone gadget lowering uses absolute `mBase` wires. Physical-state controls
therefore use the maintained gadget context with `rbase=0`, and expose that fact explicitly.
No alternative record-index semantics was introduced.

## Exact source phase expression

`Semantic/BitAndValue.lean` proves that the actual parsed recursive `bitAnd(n,x,y)` evaluates
to the existing `BasisRail.andNN n x y`, hence to `(x &&& y) % 2^n`. It reuses the existing bit
properties and `popCountBelow` evaluator. The final `vent_phase_matches_source` theorem uses
precisely the coefficient in the source postcondition, at explicit fuel `F + width + 2`.
All seven clean gates passed directly in `gidney2025-bitand-value-final.log` (exit 0).

This vector statement retains phase information for an explicit record/target assignment.
It does not infer arbitrary coherent feed-forward behavior from a basis-state density proof.
The full source `SemanticAt` contract, including every classical postcondition on all admitted
states, remains a separate obligation from the retained prepared quantum theorem.

## Direct validation

The repaired source parses and all four new clean gates pass, including the actual
assumes/ensures/record-field pins and `vc_two_record_inputs`
(`gidney2025-vent-record-repair-final4.log`, exit 0). The latter proves normalized physical
inputs for every admitted width-one record word, covering both zero and one. It also checks
that the selected record value belongs to the actual source binder range. The ordinary
source refresh is assigned to the parent task. The obsolete diagnostic scratch file was
removed after its old-source validation transcript and hash were retained.

`Gidney2025/HoareAudit.lean` imports the new phase-expression bridge, so the maintained source
audit checks both the repaired input interface and the exact parsed scalar.
