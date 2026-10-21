# Gidney 2025 machine-parameter sensitivity: scripts

These scripts produced the 2026-10-15 study. The notes and its data are in
`../../Reports/Sensitivity_2026_10_15/`.

| Script | Role |
|---|---|
| `sweep.py` | Builds each setting's machine and matched `gadgets.sysspec` from the listing of record's point (`../../Inputs/Counterfactual_q1054k_guard_windows`). It compiles the fixed cold `.qec` with the 31 options and judges each listing with the resource VM (bounds-only, then full validation). It also runs the VM-set `<service>-headroom` loop. Commands: `prepare`, `baseline`, `run`, `headroom`, `validate`, `status`. |
| `collect.py` | Transcribes the native records into the figure-data JSON. It adds the program's expected runs per useful pair, the same for every verdict: the shot count is proved at the .qppm layer and ends there (`export_hierarchy.exe --expected-attempts ROOT OUT FormalRV/Audit/Gidney2025/Resource/Runtime/Gidney2025`, the .qppm's printed counts at the published rates with its idle locations over the PPM row's schedule; build `analysis/system_sensitivity/export_hierarchy.exe` in `compiler/`). |
| `plot_sensitivity.py` | Draws the main figure, the atlas and the two SI tables from that JSON. It needs matplotlib. |
| `build_evidence.py` | Packs inputs, logs and verdicts, but no listings, into a ZIP with a SHA-256 manifest. |

The work directory is `$G25_SENSITIVITY_DIR`, by default `compiler/_scratch/g25-sensitivity`, which
`.gitignore` excludes. The scripts find the repository root from their own location.
