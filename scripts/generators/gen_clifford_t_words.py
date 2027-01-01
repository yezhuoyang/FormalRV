"""Generate compiler/lib/qppm_to_qec/rotations/clifford_t_words.ml from FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean.

The Lean file holds the kernel-checked Clifford+T words `cert e neg` for rotations by +-pi/2^e,
4 <= e <= 32, as item codes `8*ax + 2*k + neg` (ax 0 = P, 1 = Q, 2 = Y; k = 1 Pauli, 2 pi/4,
3 pi/8).  The OCaml module carries the same codes, so the compiler lowers a synthesized rotation
to exactly the word `ctPolicy` certifies.

Usage: python scripts/generators/gen_clifford_t_words.py [OUTPUT]   (default: compiler/lib/qppm_to_qec/rotations/clifford_t_words.ml)
"""
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
SOURCE = ROOT / "FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean"
TARGET = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "compiler/lib/qppm_to_qec/rotations/clifford_t_words.ml"

text = SOURCE.read_text(encoding="utf-8")
words = {}
for m in re.finditer(r"def w(\d+)([pn]) : WordCert where\s+e := (\d+)\s+neg := (true|false)\s+"
                     r"codes := \[([^\]]*)\]", text):
    e, neg = int(m.group(3)), m.group(4) == "true"
    if int(m.group(1)) != e or (m.group(2) == "n") != neg:
        raise SystemExit(f"word name w{m.group(1)}{m.group(2)} disagrees with its fields")
    codes = [int(x) for x in m.group(5).split(",") if x.strip()]
    for c in codes:
        if c // 8 > 2 or (c % 8) // 2 not in (1, 2, 3):
            raise SystemExit(f"w{e}{m.group(2)}: item code {c} is not a Pauli, pi/4 or pi/8 rotation")
    words[(e, neg)] = codes
table = {}
for m in re.finditer(r"\|\s*(\d+),\s*(true|false)\s*=>\s*some\s+w(\d+)([pn])", text):
    table[(int(m.group(1)), m.group(2) == "true")] = (int(m.group(3)), m.group(4) == "n")
expected = {(e, neg) for e in range(4, 33) for neg in (False, True)}
if set(words) != expected or set(table) != expected or any(table[k] != k for k in table):
    raise SystemExit("CliffordTCerts.lean does not define exactly one word per (e, neg), 4 <= e <= 32")

digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
lines = [
    "(* GENERATED - do not edit by hand.  Producer: scripts/generators/gen_clifford_t_words.py from",
    "   FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean (sha256 " + digest + ").",
    "",
    "   The kernel-checked Clifford+T words of `ctPolicy` for rotations by +-pi/2^e, 4 <= e <= 32,",
    "   as item codes 8*ax + 2*k + neg: ax 0 = P (the request axis), 1 = Q (the next Pauli on the",
    "   axis's first wire), 2 = Y (i*Q*P); k 1 = Pauli, 2 = pi/4, 3 = pi/8. *)",
    "",
    "let source_sha256 = \"" + digest + "\"",
    "",
    "let words : ((int * bool) * int array) list = [",
]
for (e, neg) in sorted(words):
    codes = words[(e, neg)]
    body = ";".join(str(c) for c in codes)
    lines.append(f"  (({e}, {'true' if neg else 'false'}), [|{body}|]);")
lines += [
    "]",
    "",
    "(** The certified word for a rotation by [+-pi/2^e], when `ctPolicy` synthesizes one. *)",
    "let cert (e : int) (neg : bool) : int array option = List.assoc_opt (e, neg) words",
    "",
]
TARGET.write_text("\n".join(lines), encoding="utf-8", newline="\n")
print(f"wrote {TARGET} ({len(words)} words, source sha256 {digest[:16]})")
