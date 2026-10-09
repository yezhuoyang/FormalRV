import json, os
H = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(H, 'paper_model_sweep.json'), encoding='utf-8'))


def g(x, n=4):
    return 'n/a' if x is None else f'{x:.{n}g}'


def line(r, key):
    b = r[key]
    head = f"| {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} |"
    if b is None:
        return head + ' INFEASIBLE (no grid point with total error < 0.8) |' + ' |' * 17
    return head + (f" {b['d1']} | {b['d2']} | {b['g_exp']}/{b['g_mul']} | {b['g_sep']} | {b['dev_off']} | "
                   f"{'T' if b['tt_distill'] else 'CCZ'} | {b['factories_total']} | {b['board_w_x_h'][0]}x{b['board_w_x_h'][1]} | "
                   f"{b['megaqubits']:.2f} | {g(b['hours_add'])} | {g(b['hours_lookup'])} | {g(b['hours_unlookup'])} | "
                   f"{g(b['hours'])} | {g(b['days'])} | {100*b['err_total']:.1f}% | {g(b['expected_hours'])} | "
                   f"{g(b['toffoli_count']/1e9)} | {g(b['expected_volume_megaqubitdays'])} |")


HDR = ('| cycle us | reaction us | p_gate | d1 | d2 | g_exp/g_mul | g_sep | dev_off | factory | #fact | board WxH | Mqb | h add | h lookup | h unlookup | h/run | days/run | retry risk | E[h] | Tof 1e9 | E[vol] Mqb-days |\n'
       '|' + '---|' * 21)
out = []
for key, title in [('optimizer_paper_grid', 'A. Paper optimizer, paper search grid (script unchanged except machine inputs)'),
                   ('fixed_paper_point', 'B. Paper RSA-2048 point held fixed (d1=15, d2=27, g=5/5, sep=1024, dev_off=4); only machine varies; error budget NOT enforced'),
                   ('optimizer_extended_grid', 'C. Paper optimizer, extended distance grid d1 5..41, d2 9..101 (OUR extension)')]:
    out.append(f'\n#### {title}\n')
    for lab in ['default', 'cycle_only', 'reaction_only', 'joint', 'gate_err', 'joint_gate_err']:
        out.append(f'\n*{lab}*\n\n' + HDR)
        for r in R['runs']:
            if r['label'] == lab:
                out.append(line(r, key))
out.append('\n#### D. Extra detail per run (paper-grid optimizer)\n')
out.append('| cycle us | reaction us | p_gate | t_add ms | t_lookup ms | t_unlookup ms | t_inner ms | inner loops | ccz_time us | pairs/piece | logical qubits | distill frac | err topo | err distill | err dev | lookup step us | lookup step < reaction? |\n|' + '---|' * 17)
for r in R['runs']:
    b = r['optimizer_paper_grid']
    if b is None:
        out.append(f"| {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} | INFEASIBLE |" + ' |' * 13)
        continue
    out.append(f"| {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} | {g(b['t_add_ms'])} | {g(b['t_lookup_ms'])} | {g(b['t_unlookup_ms'])} | {g(b['t_inner_ms'])} | {b['inner_loop_count']} | {g(b['ccz_time_us'])} | {b['factory_pairs_per_piece']} | {b['logical_qubits']} | {b['distillation_area_fraction']:.3f} | {g(b['err_topological'],3)} | {g(b['err_distillation'],3)} | {g(b['err_deviation'],3)} | {g(b['lookup_step_us'])} | {b['lookup_step_below_reaction_time']} |")
open(os.path.join(H, 'sweep_tables.md'), 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('\n'.join(out))
for k in ['section3_simple_point_d1_17_d2_27_devoff10', 'section3_simple_point_ne_1p5n']:
    b = R[k]
    print(k, {x: b[x] for x in ['board_w_x_h', 'logical_qubits', 'megaqubits', 'hours', 'err_total', 'err_topological', 'err_distillation', 'err_deviation', 'toffoli_count', 'inner_loop_count', 'surface_code_cycles', 'distillation_area_fraction', 't_inner_ms', 'measurement_depth_total', 'g_pad', 'factory_dims_w_h_depth', 'piece_width', 'piece_height']})
b = R['runs'][0]['optimizer_paper_grid']
print('default', json.dumps(b, indent=0))
