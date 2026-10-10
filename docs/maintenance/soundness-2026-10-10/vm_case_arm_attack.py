"""Attack the skip-arm / bounded-case rules: a `case` form must be refused when some reachable
arm choice, written out, is refused.  Usage: python attack.py VM.exe OUTDIR"""
import json, os, subprocess, sys
from pathlib import Path
VM, OUT = sys.argv[1], Path(sys.argv[2]); OUT.mkdir(parents=True, exist_ok=True)
NL = "\n"
MACH = ("machine { qubits: %d total, factories: 2 total, max_parallel_gates: 100000 total, decoders: 6400 total, "
        "classical_data_bandwidth: 320000 bits/us, qubit_routing_bandwidth: 40000 qubits/us, ancilla_bandwidth: 100000000 qubits/us, "
        "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 300 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, "
        "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 40 ns }")
def listing(body, qubits=100000, regs="[data: 8, ancilla: 8, c: 8, syndrome: 0]"):
    return (MACH % qubits + NL + "spec program:" + NL + "  resource { qubits: %d total, runtime: 1000000000 ns }" % qubits + NL +
            "program" + regs + ":" + NL + body.strip(NL) + NL)
INPUTS = "Tb=bound[16,0,1]" + NL
CONFIGS = [("default", {}, []), ("measured", {"FORMALRV_VM_ACTUAL_SERVICES": "1"}, []),
           ("default+cm", {}, ["--classical-memory"]), ("measured+cm", {"FORMALRV_VM_ACTUAL_SERVICES": "1"}, ["--classical-memory"])]
def run(name, text, inputs=None):
    p = OUT / (name + ".sysprog"); p.write_text(text, encoding="utf-8", newline="")
    res = {}
    for cname, env, extra in CONFIGS:
        args = [VM, str(p), "--json", "--validate-resources"] + extra
        if inputs:
            ip = OUT / (name + ".inputs"); ip.write_text(inputs, encoding="utf-8", newline=""); args += ["--inputs", str(ip)]
        e = dict(os.environ); e.pop("FORMALRV_VM_ACTUAL_SERVICES", None); e.update(env)
        r = subprocess.run(args, capture_output=True, env=e, timeout=300)
        try: j = json.loads(r.stdout.decode("utf-8", "replace"))
        except Exception: j = {"status": "NOJSON", "code": r.stderr.decode()[:200]}
        res[cname] = "ok q=%s t=%s" % (j.get("peak_qubits_upper_bound"), j.get("runtime_upper_bound_ns")) if j.get("status") == "RESOURCE_VALIDATED" else "%s: %s" % (j.get("code"), str(j.get("message"))[:110])
    return res
CASES = {}
# A1: a record written only in the arm, read after the case; bounded selector (both labels reachable)
arm_rec = """
    1:
      @0 ns  measure  basis=Z  data[0]  -> c[0]
      @300 ns  c[0] -> decode_syndrome  rounds=1
    0:
      skip"""
CASES["A1_record_after_case"] = dict(
    case=listing("  case 1 - (1 - Tb[0]%2):" + arm_rec + NL + "  @5000 ns  c[0] -> pauli_frame_update  X data[1]"),
    inputs=INPUTS,
    flats={"taken": listing("  @0 ns  measure  basis=Z  data[0]  -> c[0]\n  @300 ns  c[0] -> decode_syndrome  rounds=1\n  @5000 ns  c[0] -> pauli_frame_update  X data[1]"),
           "skip": listing("  @5000 ns  c[0] -> pauli_frame_update  X data[1]")})
# A2: the same with an exact binder selector inside a loop (trip 0 takes skip), case not the sole statement
CASES["A2_record_binder_loop"] = dict(
    case=listing("""  for 0 <= i < 2 every 10000 ns:
    case 1 - (1 - i):
      1:
        @0 ns  measure  basis=Z  data[i]  -> c[i]
        @300 ns  c[i] -> decode_syndrome  rounds=1
      0:
        skip
    @5000 ns  c[i] -> pauli_frame_update  X data[4]"""),
    inputs=None,
    flats={"exact": listing("""  @5000 ns  c[0] -> pauli_frame_update  X data[4]
  @10000 ns  measure  basis=Z  data[1]  -> c[1]
  @10300 ns  c[1] -> decode_syndrome  rounds=1
  @15000 ns  c[1] -> pauli_frame_update  X data[4]""")})
# A3: the arm releases a parent allocation; after the case the parent allocates another qubit.
# Capacity = 8 data + 1 ancilla: only the taken arm fits.
CASES["A3_release_in_arm"] = dict(
    case=listing("""  @0 ns  request_ancilla  count=1  ancilla[0]
  case 1 - (1 - Tb[0]%2):
    1:
      @500 ns  release_ancilla  count=1  ancilla[0]
    0:
      skip
  @1000 ns  request_ancilla  count=1  ancilla[1]
  @2000 ns  release_ancilla  count=1  ancilla[1]""", qubits=9),
    inputs=INPUTS,
    flats={"taken": listing("""  @0 ns  request_ancilla  count=1  ancilla[0]
  @500 ns  release_ancilla  count=1  ancilla[0]
  @1000 ns  request_ancilla  count=1  ancilla[1]
  @2000 ns  release_ancilla  count=1  ancilla[1]""", qubits=9),
           "skip": listing("""  @0 ns  request_ancilla  count=1  ancilla[0]
  @1000 ns  request_ancilla  count=1  ancilla[1]
  @2000 ns  release_ancilla  count=1  ancilla[1]""", qubits=9)})
# A4: the arm consumes a qubit busy window that a later parent gate relies on being free? (control: arm uses data[0] late)
CASES["A4_arm_busy_overlap"] = dict(
    case=listing("""  case 1 - (1 - Tb[0]%2):
    1:
      @0 ns  H  data[0]
      @25 ns  H  data[0]
    0:
      skip
  @10 ns  H  data[0]""", ),
    inputs=INPUTS,
    flats={"taken": listing("  @0 ns  H  data[0]\n  @10 ns  H  data[0]\n  @25 ns  H  data[0]"),
           "skip": listing("  @10 ns  H  data[0]")})
# A5: record written in the parent, rewritten only in the arm, read after: the read must wait for the arm's decode
CASES["A5_rewrite_in_arm"] = dict(
    case=listing("""  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @300 ns  c[0] -> decode_syndrome  rounds=1
  case 1 - (1 - Tb[0]%2):
    1:
      @3000 ns  measure  basis=Z  data[1]  -> c[0]
      @3300 ns  c[0] -> decode_syndrome  rounds=1
    0:
      skip
  @3400 ns  c[0] -> pauli_frame_update  X data[2]"""),
    inputs=INPUTS,
    flats={"taken": listing("""  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @300 ns  c[0] -> decode_syndrome  rounds=1
  @3000 ns  measure  basis=Z  data[1]  -> c[0]
  @3300 ns  c[0] -> decode_syndrome  rounds=1
  @3400 ns  c[0] -> pauli_frame_update  X data[2]"""),
           "skip": listing("""  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @300 ns  c[0] -> decode_syndrome  rounds=1
  @3400 ns  c[0] -> pauli_frame_update  X data[2]""")})
CASES["A6_release_in_arm_capacity"] = dict(
    case=listing("""  @0 ns  request_ancilla  count=1  ancilla[0]
  case 1 - (1 - Tb[0]%2):
    1:
      @500 ns  release_ancilla  count=1  ancilla[0]
    0:
      @5000 ns  release_ancilla  count=1  ancilla[0]
  @1000 ns  request_ancilla  count=1  ancilla[1]
  @2000 ns  release_ancilla  count=1  ancilla[1]""", qubits=9),
    inputs=INPUTS,
    flats={"arm1": listing("""  @0 ns  request_ancilla  count=1  ancilla[0]
  @500 ns  release_ancilla  count=1  ancilla[0]
  @1000 ns  request_ancilla  count=1  ancilla[1]
  @2000 ns  release_ancilla  count=1  ancilla[1]""", qubits=9),
           "arm0": listing("""  @0 ns  request_ancilla  count=1  ancilla[0]
  @1000 ns  request_ancilla  count=1  ancilla[1]
  @2000 ns  release_ancilla  count=1  ancilla[1]
  @5000 ns  release_ancilla  count=1  ancilla[0]""", qubits=9)})
bad = 0
for name, c in CASES.items():
    rc = run(name + ".case", c["case"], c["inputs"])
    rf = {k: run(name + "." + k, v) for k, v in c["flats"].items()}
    print("==", name)
    for cfg in rc:
        flats = {k: rf[k][cfg] for k in rf}
        wrong = rc[cfg].startswith("ok") and any(not v.startswith("ok") for v in flats.values())
        bad += wrong
        print("  %-12s case: %-60s | %s%s" % (cfg, rc[cfg][:60], "; ".join("%s: %s" % (k, v[:70]) for k, v in flats.items()), "   <== WRONG ADMISSION" if wrong else ""))
print("wrong admissions:", bad)
