"""Loose inputs for staged-compiler runs on the paper programs.

usage: python make_staged_inputs.py PROGRAM.qec BASE.machine N_BLOCK OUT_STEM
writes OUT_STEM.machine (BASE's machine line + factory contracts sized to the code block N)
and OUT_STEM.sysspec (one contract per gadget and round helper, services at the machine's
capacities, qubits and runtime effectively unbounded).
"""
import pathlib, re, sys
sys.path.insert(0, str(next(q for q in pathlib.Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())))
from scripts.program_sources import read_program

qec, base, n, stem = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
text = open(base, encoding="utf-8").read()
mline = next(l for l in text.splitlines() if l.startswith("machine {"))
fields = dict((k.strip(), v.strip()) for k, v in (e.split(":", 1) for e in mline[len("machine {"):-1].split(",")))
num = lambda k: int(fields[k].split()[0])
lat = num("magic_state_latency_ns")
fac = ("  resource {{ output_qubits: {o} total, workspace_qubits: {w} total, latency: {l} ns, gates: 1 total, "
       "decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }}")
with open(stem + ".machine", "w", encoding="utf-8", newline="\n") as f:
    f.write(mline + "\n\nspec factory:\n" + fac.format(o=n, w=16 * n, l=lat) + "\n\n")
    f.write("spec factory_ccz:\n" + fac.format(o=3 * n, w=48 * n, l=lat) + "\n")
    # AutoCCZ (GE2021 main.tex 773-775): nine blocks, the CCZ factory's workspace plus the
    # fix-up boxes (6 rows per 2 x 8 factory rows, ledger "AutoCCZ Toffolis"), same latency
    f.write("\nspec factory_autoccz:\n" + fac.format(o=9 * n, w=48 * n * 22 // 16, l=lat) + "\n")

caps = ("gates: {g} total, factories: {f} total, decoders: {d} total, classical_data_bandwidth: {c} bits/us, "
        "qubit_routing_bandwidth: {r} qubits/us, ancilla_bandwidth: {a} qubits/us").format(
    g=num("max_parallel_gates"), f=num("factories"), d=num("decoders"), c=num("classical_data_bandwidth"),
    r=num("qubit_routing_bandwidth"), a=num("ancilla_bandwidth"))
names = re.findall(r"^gadget ([A-Za-z0-9_!]+)\[", read_program(qec), re.M)
# round helpers are compiler-introduced: their contracts are derived from their compiled bodies
names = [g for g in names if not g.startswith("surfaceRound")]
with open(stem + ".sysspec", "w", encoding="utf-8", newline="\n") as f:
    for g in names:
        f.write(f"spec {g}:\n  resource {{ qubits: 1000000000000 total, runtime: 1000000000000000000 ns, {caps} }}\n")
    f.write("spec program:\n  resource { qubits_min: 1 total, qubits: 1000000000000 total, "
            "runtime_min: 1 ns, runtime: 1000000000000000000 ns }\n")
print("wrote", stem + ".machine", stem + ".sysspec", len(names), "contracts")
