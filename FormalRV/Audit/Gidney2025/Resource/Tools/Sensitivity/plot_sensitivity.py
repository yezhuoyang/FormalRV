"""Render the Gidney 2025 machine-parameter sweep recompiled by the admission-controlled compiler.

Reads the figure data (native compiler/VM records transcribed by collect.py; default the committed
Reports/Sensitivity_2026_10_15/g25_sensitivity_2026_10_15.json) and writes the main figure, the complete atlas and
the two SI outcome tables. It only lays out recorded values and converts units; it does not
interpolate, fit, rank refusals or estimate missing runtimes. Lines join adjacent recorded settings
for reading only. The ResourceVC paper renders the same files (figures/formalrv_g25_sensitivity*).

    python plot_sensitivity.py [DATA.json] [OUT_DIR]     (needs matplotlib)

OUT_DIR defaults to compiler/_scratch/g25-sensitivity/figures, which .gitignore excludes.
"""
from pathlib import Path
import json
import math

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FuncFormatter, MaxNLocator

import sys
_SRC = Path(__file__).resolve().parent
_ROOT = next(q for q in _SRC.parents if (q / 'lakefile.toml').is_file())
DATA = (Path(sys.argv[1]).resolve() if len(sys.argv) > 1
        else _SRC.parents[1] / 'Reports' / 'Sensitivity_2026_10_15' / 'g25_sensitivity_2026_10_15.json')
HERE = (Path(sys.argv[2]) if len(sys.argv) > 2 else _ROOT / 'compiler' / '_scratch' / 'g25-sensitivity' / 'figures').resolve()

INK, SECONDARY, MUTED = '#0b0b0b', '#52514e', '#8a8984'
GRID, SURFACE = '#e6e5e1', '#ffffff'
SERIES = '#2a78d6'          # categorical slot 1
REFUSED = '#c62f2f'         # status: critical
STRIP = '#f4f3f0'
RUNTIME_OUTCOMES = {'vm_resource_validated', 'vm_conditional_bound'}
REFUSALS = {'compiler_refusal', 'vm_refusal'}

SHORT = {
    'qubits': 'Physical qubits',
    'max_parallel_gates': 'Parallel gate slots',
    'factories': 'Factories',
    'decoders': 'Decoder workers',
    'classical_data_bandwidth': 'Classical bandwidth',
    'qubit_routing_bandwidth': 'Routing bandwidth',
    'ancilla_bandwidth': 'Ancilla bandwidth',
    'gate1q_ns': 'One-qubit gate',
    'gate2q_ns': 'Two-qubit gate',
    'measure_ns': 'Measurement',
    'reset_ns': 'Reset',
    'route_latency_ns': 'Routing latency',
    'pauli_frame_update_ns': 'Frame update',
    'magic_state_latency_ns': 'Magic hold window only',
    'magic_state_latency_coupled': 'CCZ factory latency',
    'classical_memory': 'Classical memory (undeclared at baseline)',
    'decoder_window_rounds': 'Decoder window',
    'decoder_bandwidth_coupled': 'Per-decoder bandwidth',
    'decoder_latency_coupled': 'Decoder latency overhead',
    'decoder_bandwidth': 'Decoder bandwidth field only',
    'decoder_latency_ns': 'Decoder latency scalar only',
    'decoder_model_overhead': 'Latency-function constant only',
    'decoder_model_slope': 'Latency-function slope only',
}
UNIT_LABEL = {'bits/us': 'bits/µs', 'qubits/us': 'qubits/µs'}


def compact(v):
    v = float(v)
    if abs(v) >= 1e6:
        return f'{v / 1e6:.3g}M'
    if abs(v) >= 1e4:
        return f'{v / 1e3:.4g}k'
    return f'{v:,.0f}' if v.is_integer() else f'{v:g}'


def compact_axis(v, big):
    """Tick labels in one style per axis: thousands as k once the axis reaches 10,000."""
    if abs(v) >= 1e12:
        return f'{v / 1e12:,.0f}T'
    if abs(v) >= 1e6:
        return f'{v / 1e6:.3g}M'
    if big and abs(v) >= 1000:
        return f'{v / 1e3:.4g}k'
    return f'{v:,.0f}' if float(v).is_integer() else f'{v:g}'


def percent_tick(v, _):
    if abs(v) < 1e-9:
        return '0%'
    return f'{v:+.0f}%' if abs(v) >= 1 else f'{v:+.1f}%'


def style_axes(ax):
    ax.set_facecolor(SURFACE)
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    for s in ('left', 'bottom'):
        ax.spines[s].set_color(GRID)
        ax.spines[s].set_linewidth(0.8)
    ax.tick_params(colors=SECONDARY, labelsize=6.5, length=2.5, width=0.6)
    ax.grid(axis='y', color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)


MIN_HALF_SPAN_PCT = 1.5   # a flat response stays visibly flat
INTEGER_AXES = {'factories', 'decoder_window_rounds', 'decoders'}


def draw_panel(ax, axis, base_days):
    """Change of the per-attempt bound from the shared baseline, in percent, against the tested
    input in its own unit. Refusals sit in the shaded strip with no runtime coordinate."""
    style_axes(ax)
    pts = axis['points']
    run = [p for p in pts if p['outcome'] in RUNTIME_OUTCOMES and p.get('runtime_days')]
    ref = [p for p in pts if p['outcome'] in REFUSALS]
    ys = [p['change_pct'] for p in run]
    # join adjacent recorded settings only; a refusal between two bounds breaks the line
    seg = []
    for p in sorted(pts, key=lambda p: p['value']) + [None]:
        if p is not None and p['outcome'] in RUNTIME_OUTCOMES and p.get('runtime_days'):
            seg.append(p)
        elif p is None or p['outcome'] in REFUSALS:
            if len(seg) > 1:
                ax.plot([q['value'] for q in seg], [q['change_pct'] for q in seg], color=SERIES,
                        lw=1.2, alpha=0.55, zorder=2, solid_capstyle='round')
            seg = []
    ax.axhline(0, color=MUTED, lw=0.6, zorder=1)
    for p in run:
        if p.get('baseline'):
            ax.plot(p['value'], 0, 'o', ms=6.2, mfc=INK, mec=SURFACE, mew=1.2, zorder=5)
        elif p['outcome'] == 'vm_resource_validated':
            ax.plot(p['value'], p['change_pct'], 'o', ms=5.0, mfc=SERIES, mec=SURFACE, mew=1.0, zorder=4)
        else:
            ax.plot(p['value'], p['change_pct'], 'D', ms=4.2, mfc=SURFACE, mec=SERIES, mew=1.1, zorder=4)
    lo, hi = min(ys + [0.0]), max(ys + [0.0])
    if hi - lo < 2 * MIN_HALF_SPAN_PCT:
        mid = (hi + lo) / 2
        lo, hi = min(lo, mid - MIN_HALF_SPAN_PCT), max(hi, mid + MIN_HALF_SPAN_PCT)
    span = hi - lo
    pad = 0.10 * span
    strip = 0.20 * span if ref else 0
    ax.set_ylim(lo - pad - strip, hi + pad)
    if ref:
        y0 = lo - pad - strip
        ax.axhspan(y0, y0 + strip * 0.8, color=STRIP, zorder=0, lw=0)
        for p in ref:
            ax.plot(p['value'], y0 + strip * 0.4, 'x', ms=5.2, mew=1.4, color=REFUSED, zorder=4)
    allx = [p['value'] for p in pts if p['outcome'] in RUNTIME_OUTCOMES | REFUSALS]
    xlo, xhi = min(allx), max(allx)
    xp = 0.06 * (xhi - xlo or 1)
    ax.set_xlim(xlo - xp, xhi + xp)
    ax.xaxis.set_major_locator(MaxNLocator(4, integer=axis['id'] in INTEGER_AXES, steps=[1, 2, 2.5, 5, 10]))
    big = xhi >= 10_000
    ax.xaxis.set_major_formatter(FuncFormatter(lambda v, _: compact_axis(v, big)))
    ax.yaxis.set_major_locator(MaxNLocator(4, steps=[1, 2, 5, 10]))
    ax.yaxis.set_major_formatter(FuncFormatter(percent_tick))
    unit = UNIT_LABEL.get(axis['unit'], axis['unit'])
    ax.set_title(SHORT.get(axis['id'], axis['title']).replace('\n', ' '), fontsize=7.0, color=INK, loc='left', pad=3)
    count = f'{len(run)} bounds' + (f', {len(ref)} refused' if ref else '')
    ax.set_xlabel(f'{unit}  ·  {count}', fontsize=6.1, color=SECONDARY, labelpad=1)


def legend_handles(present):
    """Legend entries for the evidence classes drawn in this figure only."""
    entries = [
        ('baseline', Line2D([], [], marker='o', ls='', ms=6, mfc=INK, mec=SURFACE, label='Baseline (full validation)')),
        ('vm_resource_validated', Line2D([], [], marker='o', ls='', ms=5, mfc=SERIES, mec=SURFACE,
                                         label='Full VM validation')),
        ('vm_conditional_bound', Line2D([], [], marker='D', ls='', ms=4.5, mfc=SURFACE, mec=SERIES, mew=1.1,
                                        label='Conditional VM bound')),
        ('refused', Line2D([], [], marker='x', ls='', ms=5, mew=1.4, color=REFUSED, label='Refused (no runtime)')),
    ]
    return [h for k, h in entries if k in present]


def endpoint_response(axis):
    """Largest |change| at the nominal 0.9x and 1.1x settings: the tested setting nearest each
    nominal multiplier (integer inputs keep their rounding, e.g. 5 and 7 of 6 factories). A refused
    endpoint has no numerical rank."""
    best = 0.0
    for target in (0.9, 1.1):
        side = [p for p in axis['points'] if not p.get('baseline') and (p['multiplier'] < 1) == (target < 1)
                and abs(p['multiplier'] - target) <= 0.1]
        if side:
            p = min(side, key=lambda p: abs(p['multiplier'] - target))
            if p['outcome'] in RUNTIME_OUTCOMES:
                best = max(best, abs(p['change_pct']))
    return best


def render_grid(data, ids, path, ncols, title=None):
    base = data['baseline']['runtime_days']
    axes_by_id = {a['id']: a for a in data['axes']}
    n = len(ids)
    nrows = math.ceil(n / ncols)
    fig, axs = plt.subplots(nrows, ncols, figsize=(7.1, 1.62 * nrows + 0.55), squeeze=False)
    for k, ax in enumerate(axs.flat):
        if k >= n:
            ax.set_visible(False)
            continue
        draw_panel(ax, axes_by_id[ids[k]], base)
        if k % ncols == 0:
            ax.set_ylabel(f'change from {base:.2f} d', fontsize=6.3, color=SECONDARY, labelpad=2)
    present = {'baseline'}
    for i in ids:
        for p in axes_by_id[i]['points']:
            if not p.get('baseline'):
                present.add('refused' if p['outcome'] in REFUSALS else p['outcome'])
    handles = legend_handles(present)
    fig.legend(handles=handles, loc='upper center', ncol=len(handles), frameon=False, fontsize=6.5,
               bbox_to_anchor=(0.5, 1.0), handletextpad=0.3, columnspacing=1.4)
    fig.tight_layout(rect=(0, 0, 1, 1 - 0.32 / (1.62 * nrows + 0.55)), h_pad=0.9, w_pad=0.7)
    for ext in ('pdf', 'png'):
        fig.savefig(path.with_suffix('.' + ext), dpi=220, facecolor=SURFACE)
    plt.close(fig)


def tex_pct(x):
    """A signed percentage with a typographic minus sign."""
    if abs(x) < 0.005:
        return r'0.00\%'
    return (r'$-$' if x < 0 else '+') + f'{abs(x):.2f}' + r'\%'


def write_table(data, path, groups, note=True):
    """Every tested setting of the given groups: its change in the per-attempt bound, or its refusal."""
    rows = []
    for group in groups:
        rows.append(r'\midrule' + '\n' + r'\multicolumn{4}{@{}l}{\textit{' + group['title'] + r'}}\\')
        for aid in group['axes']:
            a = next(x for x in data['axes'] if x['id'] == aid)
            cells = []
            for p in a['points']:
                if p.get('baseline'):
                    continue
                v = f"{p['value']:,}"
                if p['outcome'] in RUNTIME_OUTCOMES:
                    tag = '' if p['outcome'] == 'vm_resource_validated' else r'$^{\dagger}$'
                    if p.get('headroom'):
                        tag += r'$^{h}$'
                    cells.append(f"{v}: {tex_pct(p['change_pct'])}{tag}")
                elif p['outcome'] in REFUSALS:
                    cells.append(f"{v}: refused")
                else:
                    cells.append(f"{v}: not run")
            unit = UNIT_LABEL.get(a['unit'], a['unit']).replace('µ', r'$\mu$')
            rows.append(f"{a['title']} & {unit} & {a['baseline_value']:,} & " + '; '.join(cells) + r'\\')
    base = data['baseline']
    foot = ''
    if note:
        drawn = [p for g in groups for aid in g['axes'] for p in next(x for x in data['axes'] if x['id'] == aid)['points']]
        if any(p['outcome'] == 'vm_conditional_bound' for p in drawn):
            evidence = r'Unmarked values are full VM resource validations, and $^{\dagger}$marks conditional VM bounds.'
        else:
            evidence = r'Every value is a full VM resource validation.'
        if any(p.get('headroom') for p in drawn):
            evidence += r' $^{h}$Admitted after the VM-set headroom loop.'
        foot = (r'\multicolumn{4}{@{}p{0.97\textwidth}@{}}{\footnotesize Changes are relative to '
                + f"{base['runtime_days']:.3f}" + r'~d (' + f"{base['runtime_ns']:,}" + r'~ns). '
                + evidence + r'}\\' + '\n')
    tex = (r'\begin{tabular}{@{}p{0.22\textwidth}lr p{0.47\textwidth}@{}}' + '\n' + r'\toprule' + '\n'
           + r'\textbf{Machine input} & \textbf{Unit} & \textbf{Baseline} & '
           + r'\textbf{Tested value: change in the per-attempt bound}\\' + '\n'
           + '\n'.join(rows) + '\n' + r'\bottomrule' + '\n' + foot + r'\end{tabular}' + '\n')
    path.write_text(tex, encoding='utf-8')


def main():
    HERE.mkdir(parents=True, exist_ok=True)
    data = json.loads(DATA.read_text(encoding='utf-8'))
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'pdf.fonttype': 42})
    # The main panels rank declared inputs and paired axes; single-field diagnostics and the optional
    # memory capacity (referenced to a reported peak, not a declared value) are atlas-only.
    consistent = [a for g in data['groups'] if 'one field' not in g['title'].lower()
                  and 'optional' not in g['title'].lower() for a in g['axes']]
    ranked = sorted(consistent, key=lambda i: -endpoint_response(next(a for a in data['axes'] if a['id'] == i)))
    main_ids = ranked[:4]
    data.setdefault('figure', {})['main_parameters'] = main_ids
    render_grid(data, main_ids, HERE / 'formalrv_g25_sensitivity', ncols=4)
    page1 = [a for g in data['groups'][:3] for a in g['axes']]
    page2 = [a for g in data['groups'][3:] for a in g['axes']]
    render_grid(data, page1, HERE / 'formalrv_g25_sensitivity_atlas_1', ncols=4)
    render_grid(data, page2, HERE / 'formalrv_g25_sensitivity_atlas_2', ncols=4)
    write_table(data, HERE / 'formalrv_g25_sensitivity_table.tex', data['groups'][:3])
    write_table(data, HERE / 'formalrv_g25_sensitivity_table_2.tex', data['groups'][3:])
    print('main parameters (largest |change| at the nominal +/-10% endpoints):',
          [(i, round(endpoint_response(next(a for a in data['axes'] if a['id'] == i)), 3)) for i in main_ids])


if __name__ == '__main__':
    main()
