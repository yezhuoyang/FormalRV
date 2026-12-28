#!/usr/bin/env python3
r"""Compute a paired logical basis of a CSS code and write it as a Lean data file.

For a code printed by scripts/emitters/DumpCodeMatrices.lean this computes over GF(2)

    lz = a basis of ker(H_X) / rowspace(H_Z)
    lx = a basis of ker(H_Z) / rowspace(H_X), paired so that dot(lx_i, lz_j) = delta_ij

and checks the result (`paired_bases`).  The Lean file holds the rows as data and states no theorem
about them.  With --certificate it also defines the `LogicalBasis` and states its validity, which the
kernel decides; that is feasible for small codes only.

Usage:
    lake env lean --run scripts/emitters/DumpCodeMatrices.lean > code_matrices.txt
    python scripts/validation/find_logicals.py code_matrices.txt lpTiny \
        FormalRV/QEC/Codes/LiftedProduct/LPTinyBasisImport.lean lpTinyImported \
        [--certificate FormalRV.QEC.Algebraic.lpTiny]
"""
import argparse
import ast


# ---------- GF(2) linear algebra (bitset rows: int with bit j = column j) ----------

def to_bits(row):
    v = 0
    for j, b in enumerate(row):
        if b:
            v |= 1 << j
    return v


class Echelon:
    """Incremental GF(2) echelon form over bitset rows (pivot = lowest set bit)."""

    def __init__(self, rows=()):
        self.piv = {}  # pivot column -> reduced row
        for r in rows:
            self.add(r)

    def reduce(self, v):
        """FULLY reduce v (clear every pivot column), return (v, lowest free col).
        Stored rows have lowest set bit = their pivot, so a low-to-high scan
        with rescan-after-XOR fully reduces."""
        first = None
        w = v
        while w:
            c = (w & -w).bit_length() - 1
            if c in self.piv:
                v ^= self.piv[c]
                w = v & ~((1 << (c + 1)) - 1)
            else:
                if first is None:
                    first = c
                w &= ~(1 << c)
        return (v, first) if v else (0, None)

    def add(self, v):
        v, c = self.reduce(v)
        if v == 0:
            return False
        for c2, r2 in self.piv.items():
            if r2 >> c & 1:
                self.piv[c2] = r2 ^ v
        self.piv[c] = v
        return True

    @property
    def rank(self):
        return len(self.piv)


def kernel_basis_bits(rows, n):
    """Basis of ker over GF(2) for bitset rows with n columns."""
    e = Echelon(rows)
    pivots = sorted(e.piv)
    red = [e.piv[c] for c in pivots]
    pivset = set(pivots)
    basis = []
    for f in range(n):
        if f in pivset:
            continue
        v = 1 << f
        for i, p in enumerate(pivots):
            if red[i] >> f & 1:
                v |= 1 << p
        basis.append(v)
    return basis


def dot_bits(a, b):
    return (a & b).bit_count() & 1


def quotient_basis_bits(ker, mod_rows):
    """Filter ker to vectors independent mod rowspace(mod_rows), incrementally."""
    e = Echelon(mod_rows)
    out = []
    for v in ker:
        if e.add(v):
            out.append(v)
    return out


def gf2_inv_bits(rows, k):
    """Invert a k x k GF(2) matrix given as bitset rows; returns bitset rows."""
    aug = [rows[i] | (1 << (k + i)) for i in range(k)]
    for c in range(k):
        piv = next((i for i in range(c, k) if aug[i] >> c & 1), None)
        if piv is None:
            raise SystemExit("pairing matrix singular - bases not dual")
        aug[c], aug[piv] = aug[piv], aug[c]
        for i in range(k):
            if i != c and aug[i] >> c & 1:
                aug[i] ^= aug[c]
    return [r >> k for r in aug]


def paired_bases(hx_l, hz_l, n):
    hx = [to_bits(r) for r in hx_l]
    hz = [to_bits(r) for r in hz_l]
    lz = quotient_basis_bits(kernel_basis_bits(hx, n), hz)
    lx = quotient_basis_bits(kernel_basis_bits(hz, n), hx)
    assert len(lz) == len(lx), "k mismatch (%d vs %d)" % (len(lz), len(lx))
    k = len(lz)
    P = [to_bits([dot_bits(lx[i], lz[j]) for j in range(k)]) for i in range(k)]
    Pinv = gf2_inv_bits(P, k)
    lx2 = []
    for i in range(k):
        v = 0
        for j in range(k):
            if Pinv[i] >> j & 1:
                v ^= lx[j]
        lx2.append(v)
    ex, ez = Echelon(hx), Echelon(hz)
    for i, x in enumerate(lx2):
        assert all(dot_bits(r, x) == 0 for r in hz), "lx not in ker hz"
        assert ex.reduce(x)[0] != 0, "lx in rowspace hx"
        for j, z in enumerate(lz):
            assert dot_bits(x, z) == (1 if i == j else 0), "pairing failed"
    for z in lz:
        assert all(dot_bits(r, z) == 0 for r in hx), "lz not in ker hx"
        assert ez.reduce(z)[0] != 0, "lz in rowspace hz"
    return lz, lx2


# ---------- I/O ----------

def parse_dump(path, want):
    # PowerShell `>` emits UTF-16 LE with BOM; plain tools emit UTF-8.
    enc = "utf-16" if open(path, "rb").read(2) in (b"\xff\xfe", b"\xfe\xff") else "utf-8"
    code = {}
    name = None
    key = None
    buf = []
    depth = 0
    for line in open(path, encoding=enc):
        line = line.strip()
        if key is None and line.startswith("CODE "):
            _, name, n = line.split()
            if name == want:
                code["n"] = int(n)
        elif key is None and name == want and (line.startswith("HX ") or line.startswith("HZ ")):
            key = "hx" if line.startswith("HX ") else "hz"
            buf = [line[3:]]
            depth = line.count("[") - line.count("]")
            if depth == 0:
                key, buf = _finish(code, key, buf)
        elif key is not None:
            buf.append(line)
            depth += line.count("[") - line.count("]")
            if depth == 0:
                key, buf = _finish(code, key, buf)
        if "hx" in code and "hz" in code:
            return code
    return code


def _finish(code, key, buf):
    code[key] = ast.literal_eval(
        " ".join(buf).replace("true", "1").replace("false", "0"))
    return None, []


DOC = """/-!
# A logical basis of the lifted-product code `{code}`, as data

Generated by `{generator}`; do not edit by hand.

Row `i` of `{base}_lxBits` and of `{base}_lzBits` is the logical X and the
logical Z operator of logical qubit `i`, for the {k:,} logical qubits of a code on {n:,} physical
qubits.  A row is a bit set written as a hexadecimal number: bit `j` is physical qubit `j`.
{form}
The generator writes the file only after these checks on all rows:

* every logical X commutes with every Z check, and every logical Z with every X check;
* logical X `i` and logical Z `j` anticommute exactly when `i = j`;
* no logical operator is a product of checks.

{trust}
-/
"""

BODY = """
namespace FormalRV.QEC.Codes.LP

/-- Logical Z operators as bit sets, one per logical qubit. -/
def {base}_lzBits : List Nat :=
  [{lzs}]

/-- Logical X operators as bit sets, row `i` paired with row `i` of `{base}_lzBits`. -/
def {base}_lxBits : List Nat :=
  [{lxs}]
"""

CERTIFICATE_IMPORTS = """import FormalRV.QEC.Logical
import FormalRV.QEC.FrontendAlgebraic
import FormalRV.QEC.BasisCodec

"""

CERTIFICATE = """
/-- The basis as operators of the code. -/
def {base}Basis : LogicalBasis {lean_code} {k} :=
  \u27e8fun i => bitsToVec {n} ({base}_lxBits.getD i.val 0),
   fun i => bitsToVec {n} ({base}_lzBits.getD i.val 0)\u27e9

theorem {base}Basis_valid : {base}Basis.valid = true := by decide
"""


def render(code, base, generator, lz, lx, n, form="", lean_code=None):
    """The Lean data file for the rows `lz` and `lx`, integers with bit `j` for qubit `j`."""
    k = len(lz)
    trust = ("The code is small enough for the kernel to repeat the first two: `%sBasis_valid`." % base
             if lean_code else "These are checks of the generator.  No theorem here states them.")
    hexes = lambda rows: ",\n   ".join("0x%x" % v for v in rows)  # noqa: E731
    text = DOC.format(code=code, generator=generator, base=base, k=k, n=n, form=form, trust=trust)
    text += BODY.format(base=base, lzs=hexes(lz), lxs=hexes(lx))
    if lean_code:
        text = CERTIFICATE_IMPORTS + text.replace("LP\n\n/--", "LP\n\nopen FormalRV.QEC\n\n/--", 1)
        text += CERTIFICATE.format(base=base, lean_code=lean_code, k=k, n=n)
    return text + "\nend FormalRV.QEC.Codes.LP\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("dump")
    ap.add_argument("code")
    ap.add_argument("lean_file")
    ap.add_argument("base")
    ap.add_argument("--certificate", metavar="LEAN_CODE", help="the Lean name of the code; adds the kernel certificate")
    args = ap.parse_args()
    c = parse_dump(args.dump, args.code)
    lz, lx = paired_bases(c["hx"], c["hz"], c["n"])
    text = render(args.code, args.base, "scripts/validation/find_logicals.py", lz, lx, c["n"],
                  lean_code=args.certificate)
    with open(args.lean_file, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print(f"{args.code}: k = {len(lz)} -> {args.lean_file}")


if __name__ == "__main__":
    main()
