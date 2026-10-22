"""Draw the Cain-Xu machine-parameter sensitivity atlas and SI table from the study's data file
(default ../../Reports/Sensitivity_2026_10_22/cx_sensitivity_2026_10_22.json).

The panels, legend, refusal strip, log scale and table format are those of the GidneyEkera2021 and
Gidney 2025 studies: this script loads FormalRV/Audit/GidneyEkera2021/Resource/Tools/Sensitivity/plot_atlas.py
(which loads the Gidney 2025 plot_sensitivity.py) and calls its `render_grid` and `write_table`. The
fifteen inputs fit one atlas of four rows. It lays out recorded values only.

    python plot.py [DATA.json] [OUT_DIR]     (needs matplotlib)

OUT_DIR defaults to compiler/_scratch/cx-sensitivity/figures, which .gitignore excludes. The ResourceVC
paper renders the files written there (figures/formalrv_cx_sensitivity_*).
"""
from pathlib import Path
import importlib.util
import json
import sys

_SRC = Path(__file__).resolve().parent
_ROOT = next(q for q in _SRC.parents if (q / 'lakefile.toml').is_file())
DATA = _SRC.parents[1] / 'Reports' / 'Sensitivity_2026_10_22' / 'cx_sensitivity_2026_10_22.json'
OUT = _ROOT / 'compiler' / '_scratch' / 'cx-sensitivity' / 'figures'
PREFIX = 'formalrv_cx_sensitivity'

_spec = importlib.util.spec_from_file_location(
    'ge21_plot_atlas', _ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Tools/Sensitivity/plot_atlas.py')
plot_atlas = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(plot_atlas)
g25 = plot_atlas.g25
g25.SHORT.update({'magic_state_latency_ns': 'Magic-state latency field', 'decoder_latency_ns': 'Decoder latency'})


def main():
    data_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else DATA
    out = (Path(sys.argv[2]) if len(sys.argv) > 2 else OUT).resolve()
    out.mkdir(parents=True, exist_ok=True)
    data = json.loads(data_path.read_text(encoding='utf-8'))
    g25.plt.rcParams.update({'font.family': 'DejaVu Sans', 'pdf.fonttype': 42})
    ids = [a for g in data['groups'] for a in g['axes']]
    # The shared renderers print the baseline in days; this baseline is read in years.
    base = data['baseline']
    days = f"change from {base['runtime_days']:.2f} d"
    Axes = g25.plt.Axes
    set_ylabel = Axes.set_ylabel
    Axes.set_ylabel = lambda self, label, *a, **k: set_ylabel(self, label.replace(days, f"change from {base['display']}"), *a, **k)
    try:
        g25.render_grid(data, ids, out / f'{PREFIX}_atlas', ncols=4)
    finally:
        Axes.set_ylabel = set_ylabel
    name = f'{PREFIX}_table.tex'
    g25.write_table(data, out / name, data['groups'])
    tex = (out / name).read_text(encoding='utf-8')
    tex = tex.replace(f"{base['runtime_days']:.3f}" + r'~d (', base['display'].replace(' ', '~') + ' (')
    (out / name).write_text(tex.replace('×', r'$\times$'), encoding='utf-8')
    print('wrote', ', '.join(sorted(p.name for p in out.glob(PREFIX + '*'))))


if __name__ == '__main__':
    main()
