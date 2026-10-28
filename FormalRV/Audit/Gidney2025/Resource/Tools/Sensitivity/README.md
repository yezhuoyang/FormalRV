# Gidney 2025 machine-parameter sensitivity: plotting

The 2026-10-15 study is recorded in `../../Reports/Sensitivity_2026_10_15/` (notes and data).

`plot_sensitivity.py` draws the main figure, the atlas and the two SI tables from the study's JSON (it needs
matplotlib). The GidneyEkera2021 and Cain–Xu plotters load its `render_grid` and `write_table`.

The sweep drivers (`sweep.py`, `collect.py`, `build_evidence.py`) ran once and were deleted on 2026-10-26; they
are in git at `e4d8062db`.
