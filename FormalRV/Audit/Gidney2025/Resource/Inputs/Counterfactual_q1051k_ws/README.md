# The cold code with its workspace, and its layout

[Resource guide](../../README.md) · [Installed result](../Standard/README.md) · [Gap study §3.3](../../Reports/GAP_ATTRIBUTION.md#33-the-cold-code-under-counts-its-outer-checks)

Inputs that the installed result, the memory-tails point and the sensitivity study share.

| File | What it is | md5 (LF) |
|---|---|---|
| `yoked_ws.qec/` | the yoked cold code `YokedSurface2D_d11_w16_ws` [[34969,194,44]] with the 33 patches in which its outer checks are measured, written by `scripts/generators/make_yoked_code.py --workspace` | `7bdbb581f2f46e8568ff822e97eec657` |
| `gidney2025.layout` | the hot and cold layout, with the cold family on that code | `c1f25960…` |
| `gadgets.sysspec` | the loose system specification written by `Tools/Staged/make_paper_machine.py`, the same as `PaperMachine_q1M`'s | `cb8b7d5d…` |

Read the stage folder only through `python3 scripts/program_sources.py join DIR OUT`. The commands that use these
files are in [`../Strict_q1054k_shares/`](../Strict_q1054k_shares/README.md#recipe) and
[`../Counterfactual_q1054k_guard_windows/`](../Counterfactual_q1054k_guard_windows/README.md#reproducing).
