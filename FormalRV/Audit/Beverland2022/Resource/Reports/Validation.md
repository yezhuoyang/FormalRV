# Validation status — 2026-10-17

The target is the gate-based nanosecond, physical-error `10^-4` RSA-2048 point of
[2211.07629v1, Appendix F](https://arxiv.org/html/2211.07629v1). The audit is incomplete.

| Check | Result and scope |
|---|---|
| Existing OCaml `progc` | Generated 2,120 lines; the subsequent `--check` was line-identical, exit 0; source remains parametric |
| Existing OCaml `prepare_qec --code surface --distance 13 --requires` | Generated 1,610,481 bytes, exit 0; ordinary surface-code lowering, not the paper's PSSPC packing |
| Stage-folder conversion | Existing shared converter retained byte-identical joined text |
| Lean source bindings | `lake env lean Semantic/Bindings/Source.lean` passed, exit 0; three definitional-equality reuse theorems |
| Lean dedicated build target | `lake build FormalRV.Targets.Beverland2022` passed, exit 0, 3,718 jobs; receipt in `LeanBuild.log` |
| Final joint Lean build | Pinnacle and Beverland targets passed together, exit 0, 3,726 jobs, including presence facts preventing vacuous reuse equalities |
| Production system lowering | Refused: `missing required machine input react`; exit 1 |
| Resource VM | Not run: no admitted system listing or complete concrete inputs |

The production refusal is evidence of an enforced input boundary, not a physical resource
verdict. The omitted classical and routing services are listed in
[PaperPoint.json](../Inputs/PaperPoint.json). The machine declaration uses the paper's rounded
8.72M-qubit capacity; it does not silently replace that value with a derived count.

Reproduce logical generation from the repository root using the built `main.exe`:

```text
main.exe progc FormalRV/Audit/Beverland2022/Beverland2022.prog --write --force
prepare_qec.exe FormalRV/Audit/Beverland2022/Beverland2022.qppm --code surface --distance 13 --requires -o FormalRV/Audit/Beverland2022/Beverland2022.qec
main.exe lower FormalRV/Audit/Beverland2022 --machine FormalRV/Audit/Beverland2022/Resource/Inputs/paper_ns_e4.machine --check
lake env lean FormalRV/Audit/Beverland2022/Semantic/Bindings/Source.lean
```

Generation uses the existing compiler, parser, program-stage readers, code family, and
machine syntax. No new syntax, surrogate physical code, guessed unpublished algorithm
parameters, or default-filled machine is used.

The 83 imported GE2021 members use `../GidneyEkera2021/GE2021.shared.prog/<member>`,
relative to the logical stage's parent directory. Both OCaml and Lean loaders accept
this form, as does the existing audit-layout check. Changing from repository-relative
include spelling left the generated QPPM byte-identical; QEC input and output are unchanged.
`LeanSourceCheck.log` records the fresh source recheck after that path correction:
exit 0, no Lean diagnostics, with all three source-definition equalities checked again.

Required next work: instantiate a justified full arithmetic input; complete the top-level
semantic composition; implement and validate PSSPC Clifford elimination and packing;
bind factory supply, physical scheduling, classical services, and error budgets; then
compile a system listing and run the resource VM. Successful component generation does
not close any of those gaps by itself.
