"""Write the Gidney2025 paper system machine and the staged compiler's loose system specification.

usage: python make_paper_machine.py PROGRAM.qec OUT_DIR

Every number is derived below from main.tex (Library/2505.15917/source/main.tex) by the rule of the
GE2021 system machine (FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap): shared fields
match the paper; each extension capacity is the steady-state demand of the paper's own board as
the VM charges it.  The derivation table is in ../../Inputs/Paper/README.md.
"""
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[6] / 'scripts'))
from program_sources import read_program

qec, out = sys.argv[1], sys.argv[2]
d = 25                                  # l.1161: "a distance of 25"
tile = 2 * (d + 1) ** 2                 # l.1162: 2(25+1)^2 = 1352 physical qubits per hot patch
block = d * d                           # the .qec block Surface [[625,1,25]]: a delivered state's data qubits
measure_per_tile = d * d - 1            # 624 measure qubits per d=25 patch, one round per cycle
qubits = 1_000_000                      # l.1174-1176: 897,864 reported as one million with slack
board_tiles = qubits // tile            # 739 tile-equivalents of the one-million-qubit board
patches = 7 * 18 + 8 * 18 + 1280        # fig. space-overview: compute, hot storage, cold logicals
routing_tiles = 3 * 18 + 6 * 6          # compute workspace columns (l.1170-1171) + hot-storage corridors (figure)
cycle_ns = 1000                         # l.1158, l.1223: 1 us surface code cycle
window_rounds = 10                      # owner decision 2026-10-06: decoder_window_rounds (OURS)
factories = 6                           # l.1171: six magic state factories
ccz_rounds = 150                        # l.1189: 114.7 rounds per CCZ, rounded up to 150
factory_tiles = 3 * 4                   # l.1171: each factory covers 3 x 4 hot patches
t_rounds = -(-30000 // tile)            # l.1185-1186: 30,000 qubit-rounds per cultivated T, on one tile (OURS: the paper's own T supply is not a factory)

gates = board_tiles * measure_per_tile
machine = ("machine { qubits: %d total, factories: %d total, max_parallel_gates: %d total, decoders: %d total, "
           "decoder_bandwidth: %d bits/us, decoder_window_rounds: %d total, classical_data_bandwidth: %d bits/us, qubit_routing_bandwidth: %d qubits/us, "
           "ancilla_bandwidth: %d qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, "
           "route_latency_ns: 100 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: %d ns, "
           "pauli_frame_update_ns: 40 ns }") % (
    qubits, factories, gates, patches, measure_per_tile, window_rounds, 2 * gates, routing_tiles * tile, 4 * gates,
    ccz_rounds * cycle_ns)
fac = ("  resource {{ output_qubits: {o} total, workspace_qubits: {w} total, latency: {l} ns, gates: {g} total, "
       "decoders: {k} total, classical_data_bandwidth: {c} bits/us, qubit_routing_bandwidth: {o} qubits/us }}")
with open(out + "/paper.machine", "w", encoding="utf-8", newline="\n") as f:
    f.write(machine + "\n\nspec factory:\n")
    f.write(fac.format(o=block, w=tile, l=t_rounds * cycle_ns, g=measure_per_tile, k=1, c=2 * measure_per_tile) + "\n\n")
    # The workspace is the factory's tiles WITHOUT the tiles its output lands on (owner decision
    # 2026-10-13).  A listing requests the output blocks before the state and holds them, with their
    # maintenance, while the factory works; the paper's 3 x 4 area contains the state until it leaves
    # (l.1171, l.1580).  With the whole area as workspace the output's tiles were counted twice during
    # the 150 us of production.  The services below are still those of every tile (OURS, an over-count
    # that binds nothing).
    f.write("spec factory_ccz:\n")
    f.write(fac.format(o=3 * block, w=(factory_tiles - 3) * tile, l=ccz_rounds * cycle_ns,
                       g=factory_tiles * measure_per_tile, k=factory_tiles,
                       c=2 * factory_tiles * measure_per_tile) + "\n")
    # |AutoCCZ> (owner decision 2026-10-09: the program's Toffolis are S-ACCX): the CCZ state and one
    # routing pair per possible CZ fixup, nine blocks.  OURS: the paper corrects through delayed-choice
    # routing qubits it does not tally as a factory (l.1346-1349); the pairs are prepared beside the
    # factory on six more tiles, at the CCZ factory's latency (the fixup overlaps the routing of the
    # factory's output, as for GE2021's AutoCCZ contract).
    auto_tiles = factory_tiles + 6
    f.write("\nspec factory_autoccz:\n")
    f.write(fac.format(o=9 * block, w=(auto_tiles - 9) * tile, l=ccz_rounds * cycle_ns,
                       g=auto_tiles * measure_per_tile, k=auto_tiles,
                       c=2 * auto_tiles * measure_per_tile) + "\n")

fields = dict((k.strip(), v.strip()) for k, v in (e.split(":", 1) for e in machine[len("machine {"):-1].split(",")))
num = lambda k: int(fields[k].split()[0])
caps = ("gates: {g} total, factories: {f} total, decoders: {d} total, classical_data_bandwidth: {c} bits/us, "
        "qubit_routing_bandwidth: {r} qubits/us, ancilla_bandwidth: {a} qubits/us").format(
    g=num("max_parallel_gates"), f=num("factories"), d=num("decoders"), c=num("classical_data_bandwidth"),
    r=num("qubit_routing_bandwidth"), a=num("ancilla_bandwidth"))
names = re.findall(r"^gadget ([A-Za-z0-9_!]+)\[", read_program(qec), re.M)
names = [g for g in names if not g.startswith("surfaceRound")]
with open(out + "/gadgets.sysspec", "w", encoding="utf-8", newline="\n") as f:
    for g in names:
        f.write(f"spec {g}:\n  resource {{ qubits: 1000000000000 total, runtime: 1000000000000000000 ns, {caps} }}\n")
    f.write("spec program:\n  resource { qubits_min: 1 total, qubits: 1000000000000 total, "
            "runtime_min: 1 ns, runtime: 1000000000000000000 ns }\n")
print("wrote", out + "/paper.machine", out + "/gadgets.sysspec", len(names), "contracts")
print(machine)
