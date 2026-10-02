"""Independent check of the Lean word certificates.

Reads the codes, eta and t straight from CliffordTCerts.lean.  Decodes items with the Lean rule
(code = 8*axis + 2*k + neg), then builds the word's 2x2 matrix in 60-digit arithmetic.  It uses
P = Z, Q = X, Y = i*Q*P, rotOf(th, M) = cos th * 1 - i sin th * M, and applies the first item
first.  The result is compared with the target rotOf(+-pi/2^e, P).

The error reported is the exact worst case of ||tr(O (U rho U^H - V rho V^H))|| over every
observable -1 <= O <= 1 and every state rho, including states entangled with other wires.  This
is the diamond distance of the two unitary channels, 2*sin(D/2), where D is the eigenphase spread
of V^H U.  The certified eps must be at least this value.
"""
import re, sys
import mpmath as mp

mp.mp.dps = 60
src = open(sys.argv[1], encoding='utf-8').read()
I = mp.mpc(0, 1)
Z = mp.matrix([[1, 0], [0, -1]])
X = mp.matrix([[0, 1], [1, 0]])
Y = I * X * Z
ONE = mp.eye(2)


def rot(th, M):
    return mp.cos(th) * ONE - I * mp.sin(th) * M


def frac(s):
    s = s.strip().strip('()').split(':')[0].strip()
    if '/' in s:
        a, b = s.split('/')
        return mp.mpf(int(a)) / mp.mpf(int(b))
    return mp.mpf(int(s))


worst_ratio = 0
rows = []
for m in re.finditer(r'def (w\d+[pn]) : WordCert where(.*?)(?=\ndef |\Z)', src, re.S):
    name, body = m.group(1), m.group(2)
    e = int(re.search(r'e := (\d+)', body).group(1))
    neg = re.search(r'neg := (\w+)', body).group(1) == 'true'
    codes = [int(x) for x in re.search(r'codes := \[([^\]]*)\]', body).group(1).split(',')]
    eta = frac(re.search(r'eta := (\([^)]*\))', body).group(1))
    t = frac(re.search(r't := (\([^)]*\))', body).group(1))
    eps = 2 * eta + t * eta + 1 / t
    U = ONE
    for c in codes:
        ax = {0: Z, 1: X}.get(c // 8, Y)
        k = (c % 8) // 2
        th = -mp.pi / 2 ** k if c % 2 == 1 else mp.pi / 2 ** k
        assert k in (1, 2, 3), (name, c)
        U = rot(th, ax) * U
    thT = -mp.pi / 2 ** e if neg else mp.pi / 2 ** e
    V = rot(thT, Z)
    W = V.H * U
    ev = mp.eig(W)[0]
    ph = [mp.arg(z) for z in ev]
    D = abs(ph[0] - ph[1])
    D = min(D, 2 * mp.pi - D)
    true = 2 * mp.sin(D / 2)
    tcount = sum(1 for c in codes if (c % 8) // 2 == 3)
    ratio = true / eps
    worst_ratio = max(worst_ratio, ratio)
    rows.append((name, e, len(codes), tcount, true, eps, ratio))
    assert true <= eps, f'{name}: true error {true} exceeds certified eps {eps}'

print(f"{'word':6} {'e':>3} {'len':>5} {'T':>4} {'true error':>12} {'certified eps':>14} {'true/eps':>9}")
for name, e, n, tc, true, eps, ratio in rows:
    print(f"{name:6} {e:>3} {n:>5} {tc:>4} {mp.nstr(true, 4):>12} {mp.nstr(eps, 4):>14} {mp.nstr(ratio, 3):>9}")
print("min relative slack (eps-true)/eps:", mp.nstr(min(1 - r[6] for r in rows), 3), " max:", mp.nstr(max(1 - r[6] for r in rows), 3))
print(f"{len(rows)} words; every certified eps >= the exact worst-case error; max true/eps = {mp.nstr(worst_ratio, 3)}")
