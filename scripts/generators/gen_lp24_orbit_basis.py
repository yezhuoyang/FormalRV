"""Generate the LP24 logical basis in orbit form: FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean.

Owner decision 2026-10-07 (adopt option O6, design
FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/ADOPTION_O6.md, decision A1: the
basis is replaced in place). The lift shift

    sigma: q -> 91 (q // 91) + (q % 91 + 1) % 91

maps the LP24 checks to checks. The logical classes hold 16 free orbits of length 91 and 24 classes fixed by
sigma. The basis written here is

    logZ[16 s + o] = sigma^s(zseed_o),  logX[16 s + o] = sigma^s(xseed_o)    (o < 16, s < 91)
    logZ[1456 + f], logX[1456 + f]                                             (f < 24, fixed classes)

with the 16 Z seeds read from scripts/generators/lp24_orbit_zseeds.json. Everything else is computed from the
paper's checks (scripts/vm_audits/audit_cainxu_code_blocks.py lp_checks, seed and lift 91), not from any earlier
basis:

  1. a paired basis (lz0, lx0) of ker H_X / row H_Z and ker H_Z / row H_X, used only as coordinates;
  2. the 24 fixed Z classes: the kernel of sigma + 1 on Z classes, reduced modulo the 16 free orbits;
  3. the X rows: the dual classes of the Z basis (rows of (B^T)^-1); the dual of label (o, s) is sigma^s of the
     dual of (o, 0) because the pairing is shift-invariant;
  4. representatives: each X seed, fixed X row and fixed Z row is reduced in weight greedily by checks of its
     own type (the class never changes).

Checks before the file is written (as recorded in the file's header): the CSS condition; every logX in
ker H_Z and every logZ in ker H_X; the pairing logX[i] . logZ[j] = delta_ij over all 1,480^2 pairs; every
logical non-trivial (the Z rows are independent modulo row H_Z, the X rows modulo row H_X); and the covariance
logZ/X[16 ((s + 1) mod 91) + o] = sigma(logZ/X[16 s + o]) as operators.

Usage: python scripts/generators/gen_lp24_orbit_basis.py [--check]   (--check: verify, do not write)
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.validation.find_logicals import Echelon, gf2_inv_bits, kernel_basis_bits, quotient_basis_bits  # noqa: E402
from scripts.vm_audits.audit_cainxu_code_blocks import SEED, lp_checks  # noqa: E402

OUT = ROOT / 'FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean'
SEEDS = ROOT / 'scripts/generators/lp24_orbit_zseeds.json'
ELL, NORB, N, K, NFREE = 91, 58, 5278, 1480, 16
NFIX = K - NFREE * ELL
M91 = (1 << ELL) - 1


def rot(m, c):
    out = 0
    for o in range(NORB):
        f = (m >> (ELL * o)) & M91
        if f:
            out |= (((f << c) | (f >> (ELL - c))) & M91) << (ELL * o)
    return out


def par(a, b):
    return (a & b).bit_count() & 1


def bits_of(support):
    v = 0
    for q in support:
        v |= 1 << q
    return v


def ones(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b


def xor_all(rows):
    v = 0
    for r in rows:
        v ^= r
    return v


def reduce_weight(v, checks):
    better = True
    while better:
        better = False
        for s in checks:
            w = v ^ s
            if w.bit_count() < v.bit_count():
                v, better = w, True
    return v


def build():
    hx_s, hz_s = lp_checks(SEED, ELL)
    hx, hz = [bits_of(r) for r in hx_s], [bits_of(r) for r in hz_s]
    assert all(not par(a, b) for a in hx for b in hz), 'CSS condition fails'
    for chk in (hx, hz):
        S = set(chk)
        assert all(rot(s, 1) in S for s in chk), 'sigma does not map the checks to checks'
    # 1. coordinates: any paired basis
    lz0 = quotient_basis_bits(kernel_basis_bits(hx, N), hz)
    lx0 = quotient_basis_bits(kernel_basis_bits(hz, N), hx)
    assert len(lz0) == len(lx0) == K, (len(lz0), len(lx0))
    P = [sum(1 << j for j in range(K) if par(lx0[i], lz0[j])) for i in range(K)]
    Pinv = gf2_inv_bits(P, K)
    lx0 = [xor_all(lx0[j] for j in ones(Pinv[i])) for i in range(K)]
    zc = lambda op: sum(1 << j for j in range(K) if par(op, lx0[j]))  # noqa: E731  Z-class coordinates
    # 2. orbits of the seeds and the fixed classes (eliminations keyed by the highest bit)
    zseed = [bits_of(s) for s in json.loads(SEEDS.read_text())['zseed']]
    assert len(zseed) == NFREE and all(not par(z, r) for z in zseed for r in hx), 'a Z seed is not a Z logical'
    piv = {}

    def add(v):
        while v:
            h = v.bit_length() - 1
            if h not in piv:
                piv[h] = v
                return True
            v ^= piv[h]
        return False
    orbit = [[zc(rot(zseed[o], s)) for o in range(NFREE)] for s in range(ELL)]
    assert all(add(orbit[s][o]) for s in range(ELL) for o in range(NFREE)), 'the seeds do not give 1,456 classes'
    images = [zc(rot(lz0[i], 1)) ^ (1 << i) for i in range(K)]                 # (sigma + 1) e_i
    kpiv, kernel = {}, []
    for i in range(K):
        v, tr = images[i], 1 << i
        while v:
            h = v.bit_length() - 1
            if h not in kpiv:
                kpiv[h] = (v, tr)
                break
            v, tr = v ^ kpiv[h][0], tr ^ kpiv[h][1]
        else:
            kernel.append(tr)
    fixed = [c for c in kernel if add(c)]
    assert len(fixed) == NFIX, (len(fixed), NFIX)
    # 3. X duals: rows of (B^T)^-1
    B = [orbit[s][o] for s in range(ELL) for o in range(NFREE)] + fixed
    BT = [sum(1 << i for i in range(K) if (B[i] >> j) & 1) for j in range(K)]
    BTinv = gf2_inv_bits(BT, K)
    # 4. representatives
    xseed = [reduce_weight(xor_all(lx0[j] for j in ones(BTinv[o])), hx) for o in range(NFREE)]
    xfix = [reduce_weight(xor_all(lx0[j] for j in ones(BTinv[NFREE * ELL + f])), hx) for f in range(NFIX)]
    zfix = [reduce_weight(xor_all(lz0[j] for j in ones(fixed[f])), hz) for f in range(NFIX)]
    logZ = [rot(zseed[o], s) for s in range(ELL) for o in range(NFREE)] + zfix
    logX = [rot(xseed[o], s) for s in range(ELL) for o in range(NFREE)] + xfix
    return hx, hz, logX, logZ


def check(hx, hz, logX, logZ):
    assert all(not par(x, r) for x in logX for r in hz), 'a logX is not in ker H_Z'
    assert all(not par(z, r) for z in logZ for r in hx), 'a logZ is not in ker H_X'
    bad = sum(1 for i in range(K) for j in range(K) if par(logX[i], logZ[j]) != (i == j))
    assert bad == 0, '%d pairings differ from delta' % bad
    for rows, stabs in ((logZ, hz), (logX, hx)):
        e = Echelon(stabs)
        base = e.rank
        assert all(e.add(r) for r in rows) and e.rank == base + K, 'a logical is trivial or dependent'
    for rows in (logZ, logX):
        for s in range(ELL):
            for o in range(NFREE):
                assert rows[NFREE * ((s + 1) % ELL) + o] == rot(rows[NFREE * s + o], 1), 'not covariant'


HEADER = """/-
  FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean — GENERATED by
  scripts/generators/gen_lp24_orbit_basis.py (UNTRUSTED external GF(2) computation).  Vectors are stored as Nat
  bitset hex literals and decoded by `FormalRV.QEC.bitsToVec` (lossless).

  THE ORBIT BASIS (owner decision 2026-10-07, option O6, design
  FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/ADOPTION_O6.md).  The lift shift
  sigma: q -> 91 (q / 91) + (q % 91 + 1) % 91 maps the checks to checks, and
    logZ[16 s + o] = sigma^s(zseed_o),  logX[16 s + o] = sigma^s(xseed_o)   (o < 16, s < 91),
    logZ[1456 + f], logX[1456 + f]                                            (f < 24, classes fixed by sigma).
  The Z seeds are in scripts/generators/lp24_orbit_zseeds.json; everything else is computed from the paper's
  checks.

  ★★ OWNER'S RULING, 2026-08-25: *"We can find a basis for these 3 codes, no need to find the
  optimal one, numerically find, and just accept that they are basis, no need to use Lean to
  prove!!!!"*  So this file carries DATA and NO certificate theorem.

  WHAT WAS CHECKED, NUMERICALLY, BEFORE THIS FILE WAS WRITTEN (all passed):
    • the CSS condition — every `hx` row commutes with every `hz` row;
    • every `logX[i]` is in `ker H_Z`, every `logZ[i]` is in `ker H_X`;
    • the symplectic pairing is EXACT: `⟨X̄ᵢ, Z̄ⱼ⟩ = δᵢⱼ` over all 1480² pairs;
    • every logical is NON-TRIVIAL — the Z rows are independent modulo the Z-check row space and the X rows
      modulo the X-check row space;
    • covariance: row 16 ((s + 1) mod 91) + o is sigma of row 16 s + o, as an operator, on both sides.

  Do not edit by hand.
-/
import FormalRV.QEC.Logical
import FormalRV.QEC.Instances
import FormalRV.QEC.BasisCodec

-- kernel recursion headroom for any downstream `decide` over width-5278 vectors
set_option maxRecDepth 2000000

namespace FormalRV.QEC.Codes.LP

open FormalRV.QEC

/-- Imported logical-Z bitsets (1480 logical qubits), in orbit form. -/
def lp24Imported_lzBits : List Nat :=
  [{lzs}]

/-- Imported logical-X bitsets, the dual of the Z rows (delta pairing), in orbit form. -/
def lp24Imported_lxBits : List Nat :=
  [{lxs}]

def lp24Imported_lz : List FormalRV.Framework.LDPC.BoolVec :=
  lp24Imported_lzBits.map (bitsToVec 5278)

def lp24Imported_lx : List FormalRV.Framework.LDPC.BoolVec :=
  lp24Imported_lxBits.map (bitsToVec 5278)

/-- The imported PAIRED basis (naive sequential indexing: logical `i` is the
    `i`-th basis vector — the audit convention). -/
def lp24ImportedBasis : LogicalBasis FormalRV.QEC.Instances.lp24 1480 :=
  ⟨fun i => lp24Imported_lx.getD i.val [], fun i => lp24Imported_lz.getD i.val []⟩

end FormalRV.QEC.Codes.LP
"""


def main():
    t0 = time.time()
    hx, hz, logX, logZ = build()
    check(hx, hz, logX, logZ)
    w = lambda rows: sorted(r.bit_count() for r in rows)  # noqa: E731
    print('LP24 orbit basis: checks passed; Z rows %d / %d / %d (sum %d), X rows %d / %d / %d (sum %d); %.0f s'
          % (w(logZ)[0], w(logZ)[K // 2], w(logZ)[-1], sum(w(logZ)), w(logX)[0], w(logX)[K // 2], w(logX)[-1],
             sum(w(logX)), time.time() - t0))
    if '--check' not in sys.argv:
        sep = ',\n   '
        text = HEADER.replace('{lzs}', sep.join('0x%x' % v for v in logZ)).replace('{lxs}', sep.join('0x%x' % v for v in logX))
        OUT.write_text(text, encoding='utf-8', newline='\n')
        print('written', OUT.relative_to(ROOT))


if __name__ == '__main__':
    main()
