"""Draw the GE2021 machine-parameter sensitivity atlas and SI tables from the sweep's data file
(default ../../Reports/SENSITIVITY_2026_10_15.json, its `baseline`, `groups` and `axes`).

The panels, legend, refusal strip and table format are the Gidney 2025 study's: this script loads
FormalRV/Audit/Gidney2025/Resource/Tools/Sensitivity/plot_sensitivity.py and calls its `render_grid`
and `write_table`. It changes three things only. An axis whose tested values span more than a factor
of 4 (routing latency runs from 1 ns to 10 us) is drawn on a log scale, its thousands as k. The GE2021
axes get short panel titles. The multiplier unit `x baseline` is printed as a times sign. It lays out
recorded values; it does not interpolate or estimate a refused point's runtime.

    python plot_atlas.py [DATA.json] [OUT_DIR]     (needs matplotlib)

OUT_DIR defaults to compiler/_scratch/ge21-sensitivity/figures, which .gitignore excludes. The
ResourceVC paper renders the files written there (figures/formalrv_ge21_sensitivity_*).
"""
from pathlib import Path
import importlib.util
import json
import sys

_SRC = Path(__file__).resolve().parent
_ROOT = next(q for q in _SRC.parents if (q / 'lakefile.toml').is_file())
DATA = _SRC.parents[1] / 'Reports' / 'SENSITIVITY_2026_10_15.json'
OUT = _ROOT / 'compiler' / '_scratch' / 'ge21-sensitivity' / 'figures'
PREFIX = 'formalrv_ge21_sensitivity'
LOG_SPAN = 4

_spec = importlib.util.spec_from_file_location(
    'g25_plot_sensitivity', _ROOT / 'FormalRV/Audit/Gidney2025/Resource/Tools/Sensitivity/plot_sensitivity.py')
g25 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(g25)
from matplotlib.ticker import FuncFormatter, LogLocator, NullLocator  # noqa: E402  (matplotlib.use ran above)

g25.UNIT_LABEL['x baseline'] = '× baseline'
g25.SHORT.update({
    'ge21_clock': 'Gate, measure, reset times',
    'ge21_decoder_bandwidth': 'Per-decoder bandwidth',
    'ge21_decoder_latency': 'Decoder latency',
    'ge21_decoder_latency_pool': 'Decoder latency, pool scaled',
    'ge21_factory_latency': 'Factory latency',
    'ge21_clock_rates': 'Faster clock, rates scaled',
})
_draw_linear = g25.draw_panel


def draw_panel(ax, axis, base_days):
    _draw_linear(ax, axis, base_days)
    xs = [p['value'] for p in axis['points'] if p['outcome'] in g25.RUNTIME_OUTCOMES | g25.REFUSALS]
    lo, hi = min(xs), max(xs)
    if hi / lo > LOG_SPAN:
        ax.set_xscale('log')
        ax.set_xlim(lo / 1.4, hi * 1.4)
        subs = (1.0,) if hi / lo > 300 else (1.0, 3.0) if hi / lo > 20 else (1.0, 2.0, 5.0)
        ax.xaxis.set_major_locator(LogLocator(base=10, subs=subs, numticks=12))
        ax.xaxis.set_minor_locator(NullLocator())
        ax.xaxis.set_major_formatter(FuncFormatter(lambda v, _: g25.compact_axis(v, True)))


g25.draw_panel = draw_panel


def main():
    data_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else DATA
    out = (Path(sys.argv[2]) if len(sys.argv) > 2 else OUT).resolve()
    out.mkdir(parents=True, exist_ok=True)
    data = json.loads(data_path.read_text(encoding='utf-8'))
    g25.plt.rcParams.update({'font.family': 'DejaVu Sans', 'pdf.fonttype': 42})
    groups = data['groups']
    g25.render_grid(data, [a for g in groups[:3] for a in g['axes']], out / f'{PREFIX}_atlas_1', ncols=4)
    g25.render_grid(data, [a for g in groups[3:] for a in g['axes']], out / f'{PREFIX}_atlas_2', ncols=4)
    for name, part in ((f'{PREFIX}_table.tex', groups[:3]), (f'{PREFIX}_table_2.tex', groups[3:])):
        g25.write_table(data, out / name, part)
        tex = (out / name).read_text(encoding='utf-8')
        (out / name).write_text(tex.replace('×', r'$\times$'), encoding='utf-8')
    print('wrote', ', '.join(sorted(p.name for p in out.glob(PREFIX + '*'))))


if __name__ == '__main__':
    main()
