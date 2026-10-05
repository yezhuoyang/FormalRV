# Final review of CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md (key: final_review, 2026-10-05)

Read-only on the repo. I checked the report against `System/Full/{runtime_at_paper_point.txt,
runtime_breakdown_at_paper_point.txt, final_compile_run3.report.txt, final_compile_run3.regen.log,
final_compile_run3.stderr.log:481, CainXu2026.machine, CainXu2026.sysspec, README.md}`, `main.tex`, `main.bbl`,
`resource_vm.ml:3481,3953`, `QEC_TO_SYS_PASSES.md:165-171`, `legacy_r2/rules2.ml:1998`, `PrintedSpec.lean:11-31`,
commit 7f621e65, and the eight notes/verify files.

## Re-checked and confirmed (no edit)
- Call-tree spans, multiplicities 606 / 2 / 418, shares 30.39 / 8.49 / 61.11 % of cxLaAt, 661,173x, 16.54 s.
- Component rows 1-6 and the 40.08 M d / 20.54 M d chain; S1-S4 ladder numbers against `attribution_model.out`
  and `attribution_verify_work/s4_check.out`.
- Checker table against report.txt l.1-68; contracts 4e18 ns (69 `runtime:` lines in the sysspec); VM budget
  checks at resource_vm.ml:3481 (GADGET_BUDGET) and :3953 (PROGRAM_BUDGET).
- `top_requires_holds` used nowhere but its own `#verify_clean`; printed spec carries pL N_L + pT N_T + pI N_I.
- Sensitivity numbers against sensitivity_notes/verify; 73,717x at P = 100; f^(-1/12) figures.

## Edits made (see the return value for the list)

## Open doubts
- 2,553,828 IQFT slots vs breakdown's "89,940 synthesized rotations": my count of distances 1-28
  (Σ_p min(p mod 2026, 28), p < 3029) is 84,000; the source of 89,940 is not in breakdown_work. Report now says
  "about 84,000, MODEL"; the per-kind synthLen tables were not read.
- S5 (x1.9) is a residual between two models plus obsolete-fork ratios; the 3.8-5.6e4 d range is the original
  per-unit model's range, not propagated through S4 (12.0-14.5) / 1.9, which would give 4.2-5.2e4 d.
- A3 owner: AUTHOR for the proxy's omission is sound; the split between "uncostable" and "a log-depth lookup would
  recover it" is unknown, so marked OPEN for that part.
- Full/README.md prints `--opt fuse-fanout` in the prepare_qec command while saying it was omitted; the installed
  .qec has no fused families, so the artifact matches the text. Repo doc to fix (OURS).
- The paper's lpmemlarge has 1,476 logicals (main.tex:450); our LP24 has 1,480. Not investigated.
