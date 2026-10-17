"""Replay of the closed-form parts of Zhou et al. 2025 (arXiv:2505.15907v1) for RSA-2048.

Run from the repository root:

    python FormalRV/Audit/Zhou2025/Resource/Tools/paper_model.py            # print the report
    python FormalRV/Audit/Zhou2025/Resource/Tools/paper_model.py --write    # also write AuthorModel.json
    python FormalRV/Audit/Zhou2025/Resource/Tools/paper_model.py --check    # compare with AuthorModel.json

Every number is either a value the paper states (with its locator in `PAPER`) or arithmetic on stated
values. Three counting conventions for the same algorithm are reported side by side:

* the paper's own figures (Sec. 3.6: 3e9 CCZ; Sec. 4.2: about 1.07e6 lookup-additions),
* Gidney and Ekera's estimator `estimate_costs.py`, which the paper says it used for its baselines
  (Sec. 4.2), evaluated at the paper's Table II parameters (the repository's copy,
  FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study/papermodel/estimate_costs_param.py),
* the Toffoli `define`s of the authored source (GE2021.shared.prog, used unchanged by
  Zhou2025.prog), evaluated at the same parameters. The Lean module
  Resource/Logical/ToffoliCount.lean proves that value from the parsed source.

Nothing here simulates atoms, decoders or a schedule. Standard library only.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import math
import sys
import warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
REPORT = ROOT / 'FormalRV/Audit/Zhou2025/Resource/Reports/AuthorModel.json'
ESTIMATOR = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study/papermodel/estimate_costs_param.py'

# Values the paper states, with their locators in arXiv:2505.15907v1 (main.tex).
PAPER = {
    'n': (2048, 'Sec. 3.2, Table II caption'),
    'w_exp': (3, 'Table II'),
    'w_mul': (4, 'Table II'),
    'r_sep': (96, 'Table II'),
    'r_pad': (43, 'Table II'),
    'code_distance': (27, 'Table II'),
    'max_factories': (192, 'Table II'),
    'p_phys': (1e-3, 'Sec. 3.4'),
    'p_th': (1e-2, 'Sec. 3.4'),
    'C': (0.1, 'Sec. 3.4, Eq. (2)'),
    'Lambda': (10.0, 'Sec. 3.4'),
    'alpha': (1 / 6, 'Sec. 3.4'),
    'ccz_count': (3e9, 'Sec. 3.6'),
    'ccz_budget': (0.05, 'Sec. 3.6'),
    'ccz_error_target': (1.6e-11, 'Sec. 3.6'),
    't_error_target': (7.7e-7, 'Sec. 3.6'),
    'p_out_coefficient': (28, 'Sec. 3.6, Eq. (8): p_out = 28 p_in^2'),
    'lookup_additions': (1.07e6, 'Sec. 4.2'),
    't_lookup_s': (0.17, 'Sec. 4.2'),
    't_add_s': (0.28, 'Sec. 4.2'),
    'reaction_time_s': (1e-3, 'Sec. 4.2'),
    'site_spacing_m': (12e-6, 'Table I'),
    'move_55um_s': (200e-6, 'Table I: 55 um in 200 us'),
    'headline_qubits': (19e6, 'Abstract; Sec. 1'),
    'headline_days': (5.6, 'Abstract; Sec. 1'),
    'gate_layer_per_round_s': (400e-6, 'Sec. 4.2: gates in a QEC cycle take around 400 us'),
    'patch_move_s': (500e-6, 'Sec. 4.2: moving a patch across a logical qubit takes around 500 us'),
}

# Choices the paper leaves open, used where a number needs them.
ASSUMED = {
    'n_e': (3029, 'Ekera-Hastad s = 1 with Delta = 20 (as GE2021 and its estimator); the paper names the '
                  'variant but not n_e (Sec. 3.2)'),
    'coset_padding': (43, 'equal to r_pad, as in GE2021 where one padding serves runways and coset; the '
                          'paper states only r_pad'),
}


def v(name):
    return PAPER[name][0] if name in PAPER else ASSUMED[name][0]


def ceil_div(x, y):
    return (x + y - 1) // y


def source_counts(bits, w_exp, w_mul, g_sep, cm, n_e):
    """The Toffoli `define`s of GE2021.shared.prog (lines cited in the Lean module), at one point."""
    piece_count = ceil_div(bits, g_sep)
    piece_len = g_sep + cm
    vw_width = (piece_count - 1) * (g_sep + 1) + piece_len
    num_mults = ceil_div(n_e, w_exp)
    num_win_mul = ceil_div(vw_width, w_mul)
    w = w_exp + w_mul
    toff_pp = lambda k: 2 ** k - k - 1
    toff_lookup_add = (2 ** w - 1) + piece_count * 2 * piece_len + toff_pp(w // 2) + toff_pp(w - w // 2)
    toff_fold_pair = 2 * (piece_count - 1) * 2 * (piece_len - g_sep + 1)
    la_chain = 2 * num_mults * (num_win_mul * toff_lookup_add + toff_fold_pair)
    b = bits + cm
    coset = cm * 2 * b + b * 2 * b + 2 * b
    insert = sum(2 * ((piece_count - p - 1) * g_sep + cm) for p in range(piece_count - 1))
    prep = 2 * (coset + insert)
    return {
        'piece_count': piece_count, 'piece_len': piece_len, 'num_mults': num_mults,
        'num_win_mul': num_win_mul, 'lookup_additions': 2 * num_mults * num_win_mul,
        'toffoli_per_lookup_addition': toff_lookup_add, 'toffoli_fold_pair': toff_fold_pair,
        'toffoli_multiplications': la_chain, 'toffoli_preparation': prep, 'toffoli_total': la_chain + prep,
    }


def ge_estimator():
    spec = importlib.util.spec_from_file_location('ge_estimate_costs_param', ESTIMATOR)
    module = importlib.util.module_from_spec(spec)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', SyntaxWarning)  # an unescaped '\\h' in its table printer
        spec.loader.exec_module(module)
    return module


def estimator_counts(ge, n_e):
    p = ge.Parameters(gate_err=v('p_phys'), reaction_time=v('reaction_time_s'), cycle_time=900e-6,
                      exp_window=v('w_exp'), mul_window=v('w_mul'), runway_sep=v('r_sep'),
                      code_distance=v('code_distance'), l1_distance=15, max_total_err=1.0, n=v('n'),
                      n_e=n_e, use_t_t_distillation=False, deviation_padding=v('r_pad'))
    dev = ge.compute_deviation_properties(p)
    adder_depth = dev.piece_len * 2 - 1
    lookup_depth = 2 ** (p.exp_window + p.mul_window) - 1
    unlookup_depth = 2 * math.sqrt(lookup_depth)
    toffoli = (adder_depth * dev.piece_count + lookup_depth + unlookup_depth) * dev.inner_loop_count
    return {'lookup_additions': dev.inner_loop_count, 'adder_toffoli_depth': adder_depth,
            'toffoli_total': toffoli, 'piece_count': dev.piece_count, 'piece_len': dev.piece_len}


def paper_formula_counts(n, n_e, g_exp, g_mul, g_sep, g_pad):
    """Gidney-Ekera's printed formulas (1905.09749 Sec. 'cost estimate'), with the window and runway
    values as parameters; FormalRV/Arithmetic/Windowed/WindowedCostModel.lean formalizes them."""
    lookup_additions = 2 * n * n_e / (g_exp * g_mul) * (g_sep + 1) / g_sep
    per = 2 * n + n * g_pad / g_sep + 2 ** (g_exp + g_mul)
    return {'lookup_additions': lookup_additions, 'toffoli_per_lookup_addition': per,
            'toffoli_total': lookup_additions * per}


def move_time(distance_m, acceleration):
    """Eq. (1): t = 2 sqrt(L / a)."""
    return 2 * math.sqrt(distance_m / acceleration)


def optimal_rounds_per_cnot(alpha, lam, printed):
    """Eq. (6) minimised over x (CNOTs per SE round); `printed` uses the printed denominator
    log^2((alpha x + 1) Lambda), otherwise log^2(Lambda / (alpha x + 1)), which follows from Eq. (4)."""
    C, p_targ = v('C'), 1e-12
    best = None
    grid = [10 ** (k / 200) for k in range(-300, 301)]
    for x in grid:
        denom = math.log((alpha * x + 1) * lam) if printed else math.log(lam / (alpha * x + 1))
        if denom <= 0:
            continue
        vol = math.log(x * p_targ / (2 * C)) ** 2 / denom ** 2 * (4 / x + 1)
        if best is None or vol < best[0]:
            best = (vol, x)
    x = best[1]
    return {'x_at_minimum': x, 'se_rounds_per_cnot': 1 / x, 'minimum_at_grid_edge': x in (grid[0], grid[-1])}


def report():
    ge = ge_estimator()
    n, n_e = v('n'), v('n_e')
    src = source_counts(n, v('w_exp'), v('w_mul'), v('r_sep'), v('coset_padding'), n_e)
    src_3072 = source_counts(n, v('w_exp'), v('w_mul'), v('r_sep'), v('coset_padding'), 3072)
    est = estimator_counts(ge, n_e)
    est_3072 = estimator_counts(ge, 3072)
    form = paper_formula_counts(n, n_e, v('w_exp'), v('w_mul'), v('r_sep'), v('r_pad'))
    accel = 2 * 55e-6 / (v('move_55um_s') / 2) ** 2
    d, l = v('code_distance'), v('site_spacing_m')
    budget = {}
    for label, count in (('paper', v('ccz_count')), ('paper_formula', form['toffoli_total']),
                         ('estimator', est['toffoli_total']), ('source', src['toffoli_total'])):
        target = v('ccz_budget') / count
        budget[label] = {
            'ccz_count': count,
            'failure_at_stated_target': count * v('ccz_error_target'),
            'per_ccz_target_for_5pct': target,
            'per_t_input_for_5pct': math.sqrt(target / v('p_out_coefficient')),
        }
    runtime = {
        'paper_s': v('lookup_additions') * (v('t_lookup_s') + v('t_add_s')),
        'adder_reaction_limited_s': est['adder_toffoli_depth'] * v('reaction_time_s'),
        'lookup_reaction_limited_s': (2 ** (v('w_exp') + v('w_mul')) - 1) * v('reaction_time_s'),
        'lookup_plus_unlookup_s': (2 ** (v('w_exp') + v('w_mul')) - 1 + 2 * math.sqrt(2 ** 7 - 1))
                                  * v('reaction_time_s'),
        'at_source_lookup_additions_s': src['lookup_additions'] * (v('t_lookup_s') + v('t_add_s')),
    }
    runtime['paper_days'] = runtime['paper_s'] / 86400
    runtime['at_source_lookup_additions_days'] = runtime['at_source_lookup_additions_s'] / 86400
    thresholds = {f'x={x}': v('p_th') / (v('alpha') * x + 1) for x in (1, 2, 3)}
    ler = {f'x={x}': 2 * v('C') / x * ((v('alpha') * x + 1) / v('Lambda')) ** ((d + 1) / 2) for x in (0.5, 1, 2)}
    eq6 = {f'alpha={a:.4f}': {'corrected': optimal_rounds_per_cnot(a, v('Lambda'), False),
                              'printed': optimal_rounds_per_cnot(a, v('Lambda'), True)}
           for a in (1 / 6, 1 / 3, 1 / 2)}
    baseline = {}
    for tr in (9e-3, 1e-3):
        e = ge.eh_rsa(n, v('p_phys'), reaction_time=tr, cycle_time=900e-6)
        baseline[f'reaction_{tr * 1e3:g}ms'] = {
            'megaqubits': e.total_megaqubits, 'days_per_attempt': e.total_hours / 24,
            'days_with_retry': e.total_hours / 24 / (1 - e.total_error), 'total_error': e.total_error,
            'toffoli': e.toffoli_count}
    return {
        'source': 'https://arxiv.org/abs/2505.15907v1',
        'evidence_kind': 'author-model replay and source-define evaluation; not a compiled schedule or VM admission',
        'paper': {k: {'value': val, 'locator': loc} for k, (val, loc) in PAPER.items()},
        'assumed': {k: {'value': val, 'why': why} for k, (val, why) in ASSUMED.items()},
        'counts': {'source_defines': src, 'source_defines_n_e_3072': src_3072,
                   'ge_estimator': est, 'ge_estimator_n_e_3072': est_3072,
                   'ge_printed_formulas': form},
        'ccz_budget': budget,
        'runtime': runtime,
        'movement': {'acceleration_m_s2': accel,
                     'moves_us': {name: move_time(L, accel) * 1e6 for name, L in
                                  (('l', l), ('sqrt2_l', math.sqrt(2) * l), ('d_l', d * l),
                                   ('sqrt2_d_l', math.sqrt(2) * d * l), ('2_d_l', 2 * d * l))}},
        'error_model': {'effective_threshold': thresholds, 'p_L_cnot_d27': ler,
                        'memory_p_L_per_round_d27': v('C') / v('Lambda') ** ((d + 1) / 2),
                        'eq6_optimum': eq6},
        'ge2021_baseline_900us_cycle': baseline,
    }


def rounded(x):
    if isinstance(x, float):
        return float(f'{x:.12g}')
    if isinstance(x, dict):
        return {k: rounded(y) for k, y in x.items()}
    if isinstance(x, list):
        return [rounded(y) for y in x]
    return x


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--write', action='store_true', help='write Resource/Reports/AuthorModel.json')
    ap.add_argument('--check', action='store_true', help='fail unless AuthorModel.json equals a fresh replay')
    args = ap.parse_args()
    data = rounded(report())
    text = json.dumps(data, indent=1, sort_keys=False) + '\n'
    if args.check:
        stored = REPORT.read_text(encoding='utf-8')
        if stored != text:
            sys.exit(f'{REPORT.relative_to(ROOT)} differs from a fresh replay')
        print(f'{REPORT.relative_to(ROOT)}: equal to a fresh replay')
        return
    if args.write:
        REPORT.parent.mkdir(parents=True, exist_ok=True)
        REPORT.write_text(text, encoding='utf-8')
    c = data['counts']
    print('lookup-additions: paper %.3g | GE estimator %d | GE formula %.0f | source %d' % (
        v('lookup_additions'), c['ge_estimator']['lookup_additions'], c['ge_printed_formulas']['lookup_additions'],
        c['source_defines']['lookup_additions']))
    print('Toffoli/CCZ:      paper %.3g | GE estimator %.4g | GE formula %.4g | source %d' % (
        v('ccz_count'), c['ge_estimator']['toffoli_total'], c['ge_printed_formulas']['toffoli_total'],
        c['source_defines']['toffoli_total']))
    for k, b in data['ccz_budget'].items():
        print(f'  {k:14s} failure at 1.6e-11/CCZ = {b["failure_at_stated_target"]:.4f}; '
              f'5% needs {b["per_ccz_target_for_5pct"]:.3g}/CCZ, T input {b["per_t_input_for_5pct"]:.3g}')
    r = data['runtime']
    print(f'runtime: paper model {r["paper_days"]:.3f} d; t_add reaction-limited {r["adder_reaction_limited_s"]:.3f} s; '
          f't_lookup reaction-limited {r["lookup_reaction_limited_s"]:.3f} s (+unlookup {r["lookup_plus_unlookup_s"]:.3f} s)')
    for k, e in data['error_model']['eq6_optimum'].items():
        print(f'Eq.(6) {k}: corrected optimum {e["corrected"]["se_rounds_per_cnot"]:.3f} SE rounds/CNOT; '
              f'printed form optimum at x={e["printed"]["x_at_minimum"]:.3g} (grid edge: {e["printed"]["minimum_at_grid_edge"]})')
    for k, b in data['ge2021_baseline_900us_cycle'].items():
        print(f'GE2021 estimator, 900 us cycle, {k}: {b["megaqubits"]:.1f} Mq, {b["days_per_attempt"]:.1f} d/attempt, '
              f'{b["days_with_retry"]:.1f} d with retries')


if __name__ == '__main__':
    main()
