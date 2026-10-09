"""Driver: evaluates Gidney-Ekera 2021's own cost model (anc/estimate_costs.py)
for n=2048 RSA (Ekera-Hastad, n_e=3029) at the paper defaults and under a machine sweep.
Uses estimate_costs_param.py (a parameterized COPY; the Library copy is untouched).
Output: paper_model_sweep.json next to this file."""
import json, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import estimate_costs_param as M
import estimate_costs_original as O

N = 2048
US = 1e-6
NE = (math.ceil(N / 2) - 1) + 2 * (math.ceil(N / 2) - 1 - 20)  # eh_rsa, lines 450-455


def breakdown(params, cost=None):
    """Re-derives every intermediate of estimate_algorithm_cost (lines 284-354)."""
    dev = M.compute_deviation_properties(params)
    fw, fh, fdepth = M.logical_factory_dimensions(params)
    ccz_time = fdepth * params.cycle_time * params.code_distance
    pairs = int(math.ceil(ccz_time / params.reaction_time / 2))
    pw, ph, pdist = M.board_logical_dimensions(params, dev.piece_len)
    adder_depth = dev.piece_len * 2 - 1
    lookup_depth = 2 ** (params.exp_window + params.mul_window) - 1
    unlookup_depth = 2 * math.sqrt(lookup_depth)
    t_add = adder_depth * params.reaction_time
    t_lookup = lookup_depth * params.code_distance * params.cycle_time / 2
    t_unlookup = unlookup_depth * params.code_distance * params.cycle_time / 2
    inner = t_add + t_lookup + t_unlookup
    total = inner * dev.inner_loop_count
    logical = pw * ph * dev.piece_count
    distill_area = pdist * dev.piece_count
    tof = (adder_depth * dev.piece_count + lookup_depth + unlookup_depth) * dev.inner_loop_count
    cycles = total / params.cycle_time
    topo = M.total_topological_error(unit_cells=(logical - distill_area) * cycles,
                                     code_distance=params.code_distance, gate_err=params.gate_err)
    dist = M.compute_distillation_error(tof_count=tof, params=params)
    tot_err = M.probability_union(topo, dist, dev.deviation_error, 1e-2)
    phys = logical * M.physical_qubits_per_logical_qubit(params.code_distance)
    hours = total / 3600
    dev_off = params.deviation_padding - int(math.ceil(math.log2(params.n ** 2 * params.n_e)))
    r = dict(
        d1=params.l1_distance, d2=params.code_distance, g_exp=params.exp_window, g_mul=params.mul_window,
        g_sep=params.runway_sep, g_pad=params.deviation_padding, dev_off=dev_off,
        tt_distill=params.use_t_t_distillation,
        factory_dims_w_h_depth=[fw, fh, fdepth], ccz_time_us=ccz_time / US,
        factory_pairs_per_piece=pairs, factories_total=2 * pairs * dev.piece_count,
        piece_width=pw, piece_height=ph, piece_count=dev.piece_count,
        board_w_x_h=[pw * dev.piece_count, ph], logical_qubits=logical, distillation_area=distill_area,
        distillation_area_fraction=distill_area / logical,
        phys_per_logical=M.physical_qubits_per_logical_qubit(params.code_distance),
        physical_qubits=phys, megaqubits=phys / 1e6,
        inner_loop_count=dev.inner_loop_count, adder_depth=adder_depth, lookup_depth=lookup_depth,
        unlookup_depth=unlookup_depth,
        measurement_depth_total=(adder_depth + lookup_depth + unlookup_depth) * dev.inner_loop_count,
        toffoli_count=tof,
        t_add_ms=t_add * 1e3, t_lookup_ms=t_lookup * 1e3, t_unlookup_ms=t_unlookup * 1e3, t_inner_ms=inner * 1e3,
        hours_add=t_add * dev.inner_loop_count / 3600, hours_lookup=t_lookup * dev.inner_loop_count / 3600,
        hours_unlookup=t_unlookup * dev.inner_loop_count / 3600,
        hours=hours, days=hours / 24, surface_code_cycles=cycles,
        err_topological=topo, err_distillation=dist, err_deviation=dev.deviation_error, err_postprocess=1e-2,
        err_total=tot_err, retry_risk_pct_ceil=math.ceil(100 * tot_err),
        expected_hours=hours / (1 - tot_err) if tot_err < 1 else None,
        volume_megaqubitdays=hours / 24 * phys / 1e6,
        expected_volume_megaqubitdays=(hours / 24 * phys / 1e6) / (1 - tot_err) if tot_err < 1 else None,
        lookup_step_us=params.code_distance * params.cycle_time / 2 / US,
        lookup_step_below_reaction_time=(params.code_distance * params.cycle_time / 2) < params.reaction_time,
    )
    if cost is not None:  # cross-check against the script's own return value
        assert abs(cost.total_hours - hours) < 1e-9 * max(1, hours), (cost.total_hours, hours)
        assert abs(cost.total_megaqubits - phys / 1e6) < 1e-9
        assert abs(cost.toffoli_count - tof) < 1
    return r


def paper_fixed_params(gate_err, reaction, cycle):
    # Paper table (main.tex:1155) row n=2048: d1=15 d2=27 dev_off=4 g_mul=5 g_exp=5 g_sep=1024
    return M.Parameters(gate_err=gate_err, reaction_time=reaction, cycle_time=cycle, exp_window=5, mul_window=5,
                        runway_sep=1024, code_distance=27, l1_distance=15, max_total_err=2.0, n=N, n_e=NE,
                        use_t_t_distillation=False,
                        deviation_padding=int(math.ceil(math.log2(N * N * NE)) + 4))


EXT = dict(l1_distances=list(range(5, 42, 2)), l2_distances=range(9, 102, 2))


def evaluate(label, cycle_us, reaction_us, gate_err):
    cyc, rea = cycle_us * US, reaction_us * US
    out = dict(label=label, cycle_time_us=cycle_us, reaction_time_us=reaction_us, gate_err=gate_err, n=N, n_e=NE)
    best = M.eh_rsa(N, gate_err, reaction_time=rea, cycle_time=cyc)
    out['optimizer_paper_grid'] = breakdown(best.params, best) if best else None
    best2 = M.eh_rsa(N, gate_err, reaction_time=rea, cycle_time=cyc, **EXT)
    out['optimizer_extended_grid'] = breakdown(best2.params, best2) if best2 else None
    out['fixed_paper_point'] = breakdown(paper_fixed_params(gate_err, rea, cyc))
    return out


def brief(c):
    p = c.params
    return dict(d1=p.l1_distance, d2=p.code_distance, g_exp=p.exp_window, g_mul=p.mul_window, g_sep=p.runway_sep,
                g_pad=p.deviation_padding, tt=p.use_t_t_distillation, toffoli_count=c.toffoli_count,
                total_error_ceiled=c.total_error, hours=c.total_hours, megaqubits=c.total_megaqubits,
                volume_megaqubitdays=c.total_volume_megaqubitdays,
                expected_hours=c.total_hours / (1 - c.total_error),
                expected_volume=c.total_volume_megaqubitdays / (1 - c.total_error),
                distillation_error=c.distillation_error, topological_error=c.topological_data_error,
                table_rounded=dict(volume=O.reduce_significant(c.total_volume_megaqubitdays),
                                   E_volume=O.reduce_significant(c.total_volume_megaqubitdays / (1 - c.total_error)),
                                   Mqb=O.reduce_significant(c.total_megaqubits),
                                   hours=O.reduce_significant(c.total_hours),
                                   E_hours=O.reduce_significant(c.total_hours / (1 - c.total_error)),
                                   B_tofs=O.reduce_significant(c.toffoli_count / 1e9)))


def row(tag, b):
    if b is None:
        return f'{tag}: NONE (no parameter set under 80% error)'
    eh = None if b['expected_hours'] is None else round(b['expected_hours'], 4)
    return (f"{tag}: h={b['hours']:.4g} Eh={eh} "
            f"Mq={b['megaqubits']:.4g} d1={b['d1']} d2={b['d2']} gexp={b['g_exp']} gmul={b['g_mul']} sep={b['g_sep']} "
            f"off={b['dev_off']} tt={b['tt_distill']} fact={b['factories_total']} board={b['board_w_x_h']} "
            f"err={b['err_total']:.4g} topo={b['err_topological']:.3g} dist={b['err_distillation']:.3g} "
            f"add/look/unl ms={b['t_add_ms']:.4g}/{b['t_lookup_ms']:.4g}/{b['t_unlookup_ms']:.4g} "
            f"hadd/hlook/hunl={b['hours_add']:.4g}/{b['hours_lookup']:.4g}/{b['hours_unlookup']:.4g} "
            f"tof={b['toffoli_count']:.5g} inner={b['inner_loop_count']} vol={b['volume_megaqubitdays']:.4g}")


def main():
    res = dict(meta=dict(
        source='Library/1905.09749/source/anc/estimate_costs.py (copied; parameterized copy = estimate_costs_param.py)',
        n=N, n_e=NE, python=sys.version,
        notes=['optimizer_paper_grid = script search grid unchanged (d1 5..23, d2 9..49), rank = megaqubits^1.2*hours/(1-err), max_total_err 0.8',
               'optimizer_extended_grid = same but d1 5..41, d2 9..101 (OUR extension, not in the paper)',
               'fixed_paper_point = d1=15,d2=27,g_exp=g_mul=5,g_sep=1024,dev_off=4 (main.tex:1155) with only the machine changed; error budget not enforced']))

    # (4) reproduce with the UNMODIFIED original (timedelta) and compare with the float copy
    res['headline_check'] = {
        'original_1e-3': brief(O.eh_rsa(N, 1e-3)), 'original_1e-4': brief(O.eh_rsa(N, 1e-4)),
        'paramcopy_1e-3': brief(M.eh_rsa(N, 1e-3)), 'paramcopy_1e-4': brief(M.eh_rsa(N, 1e-4))}
    simple = M.Parameters(gate_err=1e-3, reaction_time=10 * US, cycle_time=1 * US, exp_window=5, mul_window=5,
                          runway_sep=1024, code_distance=27, l1_distance=17, max_total_err=2.0, n=N, n_e=NE,
                          use_t_t_distillation=False, deviation_padding=int(math.ceil(math.log2(N * N * NE)) + 10))
    res['section3_simple_point_d1_17_d2_27_devoff10'] = breakdown(simple)
    res['section3_simple_point_ne_1p5n'] = breakdown(simple._replace(n_e=3072))

    runs = [evaluate('default', 1, 10, 1e-3)]
    for c in [0.1, 0.5, 1, 1.175, 2, 10, 100, 1000]:
        runs.append(evaluate('cycle_only', c, 10, 1e-3))
    for r in [1, 5, 10, 20, 100, 1000]:
        runs.append(evaluate('reaction_only', 1, r, 1e-3))
    for c, r in [(0.1, 1), (0.5, 5), (1.175, 10), (1.175, 20), (2, 20), (10, 100), (100, 1000), (1000, 10000),
                 (1, 100), (10, 10), (0.2, 0.1), (1000, 1000)]:
        runs.append(evaluate('joint', c, r, 1e-3))
    for p in [1e-4, 5e-4, 1e-3, 2e-3, 3e-3]:
        runs.append(evaluate('gate_err', 1, 10, p))
    for p, c, r in [(1e-4, 1.175, 10), (2e-3, 1.175, 10), (1e-4, 10, 100), (2e-3, 10, 100)]:
        runs.append(evaluate('joint_gate_err', c, r, p))
    res['runs'] = runs
    with open(os.path.join(HERE, 'paper_model_sweep.json'), 'w', encoding='utf-8') as f:
        json.dump(res, f, indent=1)

    print(json.dumps(res['headline_check'], indent=1))
    print(row('SEC3', res['section3_simple_point_d1_17_d2_27_devoff10']))
    print(row('SEC3ne', res['section3_simple_point_ne_1p5n']))
    for r in runs:
        print(f"## {r['label']} cycle={r['cycle_time_us']}us reaction={r['reaction_time_us']}us p={r['gate_err']}")
        print(row('  OPT', r['optimizer_paper_grid']))
        print(row('  EXT', r['optimizer_extended_grid']))
        print(row('  FIX', r['fixed_paper_point']))


if __name__ == '__main__':
    main()
