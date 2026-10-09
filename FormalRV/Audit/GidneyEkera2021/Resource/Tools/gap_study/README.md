# GE2021 gap and sensitivity study: tools

These scripts produce `../../Reports/GAP_AND_SENSITIVITY_2026_10_02.md` and its data in
`../../Reports/GapStudy_2026_10_08/`. They were written in a scratch tree and still resolve their inputs
relative to it. To run them from a clone, rebuild that layout first:

```
G=compiler/_scratch/ge2021-gaps-20261002
T=FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study
D=FormalRV/Audit/GidneyEkera2021/Resource/Reports/GapStudy_2026_10_08
mkdir -p $G/report2 $G/sweep3 $G/sweep3_vm $G/g3 $G/limits $G/mem_admission $G/papermodel
cp $T/{fill_report,make_tables,floor_thresholds,admission_shim}.py $T/report_template.md $G/report2/
cp -r $D/admission $G/report2/admission3; cp -r $D/terms $G/report2/terms
cp $T/{sweep3,section2,route_profile}.py $G/sweep3/; cp $T/vm_sweep3.py $G/sweep3_vm/; cp $T/points_v2.json $G/
for p in $D/sweep/*/; do mkdir -p $G/sweep3/$(basename $p); cp $p* $G/sweep3/$(basename $p)/; done
cp -r $D/previous/sweep_v2 $G/sweep_v2; cp $D/previous/admission_v2.json $G/mem_admission/
cp $T/fast_span.py $G/limits/; cp $T/papermodel/*.py $G/papermodel/; cp $D/papermodel/* $G/papermodel/
cp $D/baseline/span.txt $D/baseline/report.json $G/g3/; cp $D/baseline/compile_checks.txt $G/g3/compile.stdout
```

The compiled listings (about 7 MB each) are not committed. Regenerate them by recipe; each point's
`done.json` records the md5 to match:

- the baseline: `profiled_compile.py` (54 min), whose output goes to `$G/g3/out.sysprog`;
- each sweep point: `sweep3.py SLOTS point ...` (about 80 min per point; up to 3 at once with at least 9 GB
  free).

`papermodel/run_paper_model_sweep.py` imports the paper's own script as `estimate_costs_original`. Fetch
`anc/estimate_costs.py` from arXiv 1905.09749 and save it there under that name; it is not redistributed here.

| File | Purpose |
|---|---|
| `fill_report.py` | Runs the static admission calculator and the span terms per point, then fills `report_template.md` through `make_tables.py`. `--install` writes the report and the sweep JSON into Reports. |
| `make_tables.py` | Every number of the report: baseline, sweep table, expected runs, bounds table, noise terms. |
| `floor_thresholds.py` | The schedule-free lower bound per resource (report 6.5). |
| `admission_shim.py` | Runs `scripts/machine_admission/admission.py` on listings that print `service_window`. |
| `sweep3.py`, `section2.py`, `points_v2.json` | The 47 sweep points applied to the title machine, plus the section-2 machine. |
| `vm_sweep3.py` | Strict VM walk of the compiled sweep points. |
| `profiled_compile.py`, `strict_vm_walk.py` | The baseline compile (`SYSC_PROFILE=1`) and its strict VM walk, each with a memory gate. |
| `route_profile.py` | Routing profile of one pipelined gadget (the evidence for report item U12). |
| `vm_reproducer_leaf.py`, `vm_reproducer_slices.py` | Small VM performance reproducers (lookup depth d; window, multiplication and modexp slices; IQFT size). |
| `fast_span.py` | Span terms of one lookup addition, read from a listing. |
| `papermodel/` | The paper's runtime model, parameterised and swept. |
