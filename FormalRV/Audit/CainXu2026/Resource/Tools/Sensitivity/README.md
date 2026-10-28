# Cain–Xu machine-parameter sensitivity: plotting

The study of 2026-10-14 to 2026-10-22 is recorded in `../../Reports/Sensitivity_2026_10_22/` (data and notes).

| Script | Role |
|---|---|
| `plot.py` | Draws the atlas and the SI table from the study's JSON with the GidneyEkera2021 and Gidney 2025 renderers. `../../../../GidneyEkera2021/Resource/Tools/Sensitivity/plot_main.py` draws the paper's main figure, whose third row is this study's. |
| `cx_plan.py` | The pieces a listing is judged by: every top-level statement of `program`, and the statement that calls `cxIQFT` split into that gadget's eleven top-level statements. `../Reproduce/reproduce.sh` uses it. |

The sweep drivers (`mk_setting.py`, `run_setting16.sh`, `vm_full_pieces.sh`, `queue17.sh`, `collect.py`) ran once,
on Windows, and were deleted on 2026-10-26; they are in git at `e4d8062db`.
