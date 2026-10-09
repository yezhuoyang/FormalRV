import json, os
H = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(H, 'paper_model_sweep.json'), encoding='utf-8'))


def g(x, n=4):
    return 'n/a' if x is None else f'{x:.{n}g}'


HDR = ('| sweep | cycle us | reaction us | p_gate | d1 | d2 | g_exp/g_mul | g_sep | dev_off | #fact | board WxH | Mqb | h add | h lookup | h unlookup | h/run | retry risk | E[h] | Tof 1e9 | E[vol] Mqb-days |\n'
       '|' + '---|' * 20)


def line(r, key):
    b = r[key]
    head = f"| {r['label']} | {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} |"
    if b is None:
        return head + ' INFEASIBLE: no grid point with total error < 0.8 |' + ' |' * 15
    return head + (f" {b['d1']} | {b['d2']} | {b['g_exp']}/{b['g_mul']} | {b['g_sep']} | {b['dev_off']} | "
                   f"{b['factories_total']} | {b['board_w_x_h'][0]}x{b['board_w_x_h'][1]} | "
                   f"{b['megaqubits']:.2f} | {g(b['hours_add'])} | {g(b['hours_lookup'])} | {g(b['hours_unlookup'])} | "
                   f"{g(b['hours'])} | {100*b['err_total']:.1f}% | {g(b['expected_hours'])} | "
                   f"{g(b['toffoli_count']/1e9)} | {g(b['expected_volume_megaqubitdays'])} |")


runs = R['runs'][1:]  # drop the duplicate 'default' (same as cycle_only 1/10)
A = [HDR] + [line(r, 'optimizer_paper_grid') for r in runs]
B = [HDR] + [line(r, 'fixed_paper_point') for r in runs]
C = [HDR] + [line(r, 'optimizer_extended_grid') for r in runs
             if json.dumps(r['optimizer_extended_grid']) != json.dumps(r['optimizer_paper_grid'])]
D = ['| cycle us | reaction us | p_gate | t_add ms | t_lookup ms | t_unlookup ms | t_inner ms | inner loops | ccz_time us | factory pairs/piece | logical qubits | distill area frac | err topo | err distill | err dev | lookup step us | lookup step < reaction? |\n|' + '---|' * 17]
for r in runs:
    b = r['optimizer_paper_grid']
    if b is None:
        D.append(f"| {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} | INFEASIBLE |" + ' |' * 13)
        continue
    D.append(f"| {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} | {g(b['t_add_ms'])} | {g(b['t_lookup_ms'])} | {g(b['t_unlookup_ms'])} | {g(b['t_inner_ms'])} | {b['inner_loop_count']} | {g(b['ccz_time_us'])} | {b['factory_pairs_per_piece']} | {b['logical_qubits']} | {b['distillation_area_fraction']:.3f} | {g(b['err_topological'],3)} | {g(b['err_distillation'],3)} | {g(b['err_deviation'],3)} | {g(b['lookup_step_us'])} | {b['lookup_step_below_reaction_time']} |")
E = ['| cycle us | reaction us | p_gate | #fact | board | Mqb | err topo | err distill | err total |\n|' + '---|' * 9]
for r in runs:
    b = r['fixed_paper_point']
    E.append(f"| {r['cycle_time_us']} | {r['reaction_time_us']} | {r['gate_err']:g} | {b['factories_total']} | {b['board_w_x_h'][0]}x{b['board_w_x_h'][1]} | {b['megaqubits']:.2f} | {g(b['err_topological'],3)} | {g(b['err_distillation'],3)} | {g(b['err_total'],4)} |")

notes = os.path.join(H, '..', 'notes', 'paper_cost_model.md')
s = open(notes, encoding='utf-8').read()
for tag, t in [('A', A), ('B', B), ('C', C), ('D', D), ('E', E)]:
    mark = f'<<TABLE_{tag}>>'
    assert mark in s, mark
    s = s.replace(mark, '\n'.join(t))
open(notes, 'w', encoding='utf-8').write(s)
print(len(s))
