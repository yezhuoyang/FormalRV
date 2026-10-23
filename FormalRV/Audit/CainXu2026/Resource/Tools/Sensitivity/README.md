# Cain–Xu machine-parameter sensitivity: scripts

These scripts produced the study of 2026-10-14 to 2026-10-22. Its data and notes are in
`../../Reports/Sensitivity_2026_10_22/`.

| Script | Role |
|---|---|
| `mk_setting.py` | Writes one setting: a copy of the baseline machine and system spec with one machine input changed (the spec's service ceilings that equal the baseline capacity follow it), and `setting.json`. |
| `run_setting16.sh` | Compiles a setting with the study's compiler and judges the listing. Mode `fullpieces`: `vm_full_pieces.sh`. When the VM counts a service above the machine (`CAPACITY_NOT_ADMITTED`), the excess is held back from what the compiler plans with (`<service>-headroom=K`, the listing keeps the machine) and the setting is compiled again, at most four attempts. |
| `vm_full_pieces.sh` | The full resource validation of a listing by the program's 18 pieces (`cx_plan.py`), three VM processes at a time, as the verdict of record was judged. A setting is `RESOURCE_VALIDATED` when every piece is; its time bound is the last statement's. |
| `cx_plan.py` | The pieces: every top-level statement of `program`, and the statement that calls `cxIQFT` split into that gadget's eleven top-level statements. |
| `queue17.sh` | Runs a list of settings one at a time (a compile takes 11 GB and three VM pieces up to 4.8 GB each, so they never overlap). |
| `collect.py` | Transcribes the native records into the figure-data JSON, in the Gidney 2025 study's format. |
| `plot.py` | Draws the atlas and the SI table from that JSON with the GidneyEkera2021 and Gidney 2025 renderers. `../../../../GidneyEkera2021/Resource/Tools/Sensitivity/plot_main.py` draws the paper's main figure, whose third row is this study's. |

The shell scripts and `mk_setting.py` are the files as run, on Windows with Git Bash. Their work directory
was `D:/formalrv_work/sens-20261014` (`PAPER/SETTING/` folders, `bin/sysc_flex.exe` the compiler of
`7d81cf63`, `bin/vm.exe` the VM of md5 `a95c6729`, `inputs/CX.inputs` the paper point as committed before
`c006a5ab`) and the one-zone `.qec` was `D:/formalrv_cx/zone1/out_var/CainXu2026.qec`; set those paths to
reproduce the study elsewhere. That `.qec` (md5 `7c6f8b0ad6b35afc553664e28be2eb41`) is the installed
`CainXu2026.qec/` with its member `cuccaroUMA.qec` as it was before `S-CCX-OPEN` (`55b84d33`): copy the stage
folder, replace that member by `git show 55b84d33^:FormalRV/Audit/CainXu2026/CainXu2026.qec/cuccaroUMA.qec`, and
join the folder with `scripts/program_sources.py join`.
`cx_plan.py` reads the listing through `scripts/program_sources.py`.
