"""Run scripts/machine_admission/admission.py on listings that print `service_window: a .. b ns`.

usage: python admission_shim.py MACHINE LISTING INPUTS [admission.py options]

The installed calculator predates the generated per-gadget contracts (derive-contracts), whose specs carry
`service_window: a .. b ns`.  Its reader treats that field as symbolic and skips every such spec, the round
helper's included, so it refuses the listing ("no round helper contract matches `spec maintenance`").
This shim reads the field as two integers (service_window_lo, service_window_hi) and changes nothing else.
No rule of the calculator reads either name; the idle rows use the maintenance contract and the round
helper's qubits, runtime and rates.  The proper fix belongs in admission.py (its owner); this file is a
stop-gap for the report and goes when that fix lands.
"""
import pathlib, re, sys

ROOT = next(q for q in pathlib.Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT / 'scripts/machine_admission'))
import admission as A

_orig = A.parse_resource
_WIN = re.compile(r'service_window:\s*(\d+)\s*\.\.\s*(\d+)\s*ns')


def parse_resource(line):
    return _orig(_WIN.sub(r'service_window_lo: \1 ns, service_window_hi: \2 ns', line))


A.parse_resource = parse_resource

if __name__ == '__main__':
    sys.exit(A.main(sys.argv[1:]))
