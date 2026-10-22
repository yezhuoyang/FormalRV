"""Draw the ResourceVC main-text machine-parameter sensitivity figure: one row of four panels per
audited paper, each panel the change of that paper's per-attempt bound against one machine input, read
from the paper's own sweep data (the Gidney 2025 study's format: `baseline`, `groups`, `axes`).

The rows are ROWS below; a paper's row is added by adding its entry.
- Gidney 2025: the four inputs that study's plot_sensitivity.py ranks first, the largest absolute
  change at the nominal +/-10% endpoints among its consistent axes, which are the panels of its own main
  figure.
- Gidney-Ekera 2021: four inputs the paper does not state, chosen for the size of their effect at
  plausible settings. They are the Pauli-frame update latency, the decoder count, the syndrome bandwidth
  and the simultaneous gate slots.
- Cain-Xu 2026: the two primitive timings with the largest effect (two-qubit gate and measurement) and the
  two capacities whose cut the compiler refuses just below the baseline (gate slots, syndrome bandwidth).
  Its baseline is printed as its data's `display` (years); the others' in days.

Each panel is plot_atlas.draw_panel: the Gidney 2025 panel, on a log x scale where the tested values
span more than a factor of 4. The script lays out recorded values only.

    python plot_main.py [OUT_DIR]     (needs matplotlib)

OUT_DIR defaults to compiler/_scratch/ge21-sensitivity/figures, which .gitignore excludes. The paper
renders the file written there (figures/formalrv_sensitivity_main.pdf).
"""
from pathlib import Path
import json
import sys

import plot_atlas

g25 = plot_atlas.g25
ROOT = plot_atlas._ROOT
NAME = 'formalrv_sensitivity_main'


def g25_ranked(data):
    """The panels of the Gidney 2025 main figure, ranked as that study's plot_sensitivity.main ranks them."""
    axes = {a['id']: a for a in data['axes']}
    consistent = [a for g in data['groups'] if 'one field' not in g['title'].lower()
                  and 'optional' not in g['title'].lower() for a in g['axes']]
    return sorted(consistent, key=lambda i: -g25.endpoint_response(axes[i]))[:4]


ROWS = [
    {'paper': 'Gidney 2025', 'selection': 'largest change at ±10%',
     'data': ROOT / 'FormalRV/Audit/Gidney2025/Resource/Reports/Sensitivity_2026_10_15/g25_sensitivity_2026_10_15.json',
     'axes': g25_ranked},
    {'paper': 'Gidney–Ekerå 2021', 'selection': 'inputs the paper does not state',
     'data': ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Reports/SENSITIVITY_2026_10_15.json',
     'axes': ['pauli_frame_update_ns', 'decoders', 'classical_data_bandwidth', 'max_parallel_gates']},
    {'paper': 'Cain et al. 2026', 'selection': 'largest timing effects and capacity edges',
     'data': ROOT / 'FormalRV/Audit/CainXu2026/Resource/Reports/Sensitivity_2026_10_22/cx_sensitivity_2026_10_22.json',
     'axes': ['gate2q_ns', 'measure_ns', 'max_parallel_gates', 'classical_data_bandwidth']},
]


def main():
    out = (Path(sys.argv[1]) if len(sys.argv) > 1 else plot_atlas.OUT).resolve()
    out.mkdir(parents=True, exist_ok=True)
    plt = g25.plt
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'pdf.fonttype': 42})
    fig = plt.figure(figsize=(7.1, 1.95 * len(ROWS) + 0.35), layout='constrained', facecolor=g25.SURFACE)
    present = {'baseline'}
    for sub, row in zip(fig.subfigures(len(ROWS), 1, hspace=0.04), ROWS):
        data = json.loads(row['data'].read_text(encoding='utf-8'))
        axes = {a['id']: a for a in data['axes']}
        ids = row['axes'](data) if callable(row['axes']) else row['axes']
        base = data['baseline']['runtime_days']
        shown = data['baseline'].get('display', f'{base:.2f} d')
        sub.set_facecolor(g25.SURFACE)
        sub.suptitle(f"{row['paper']}: {row['selection']}  ·  baseline {shown}", x=0.01, ha='left',
                     fontsize=7.4, fontweight='bold', color=g25.INK)
        for k, (ax, aid) in enumerate(zip(sub.subplots(1, len(ids)), ids)):
            plot_atlas.draw_panel(ax, axes[aid], base)
            if k == 0:
                ax.set_ylabel(f'change from {shown}', fontsize=6.3, color=g25.SECONDARY, labelpad=2)
            present |= {'refused' if p['outcome'] in g25.REFUSALS else p['outcome']
                        for p in axes[aid]['points'] if not p.get('baseline')}
    handles = g25.legend_handles(present)
    fig.legend(handles=handles, loc='outside upper center', ncol=len(handles), frameon=False, fontsize=6.5,
               handletextpad=0.3, columnspacing=1.4)
    for ext in ('pdf', 'png'):
        fig.savefig(out / f'{NAME}.{ext}', dpi=220, facecolor=g25.SURFACE)
    print('wrote', out / f'{NAME}.pdf', '| rows:',
          '; '.join(f"{r['paper']}: {r['axes'](json.loads(r['data'].read_text(encoding='utf-8'))) if callable(r['axes']) else r['axes']}" for r in ROWS))


if __name__ == '__main__':
    main()
