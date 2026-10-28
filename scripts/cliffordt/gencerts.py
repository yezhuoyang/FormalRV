"""Generate Clifford+T word certificates for ExactQuat.WordCert, checked in exact arithmetic
by a Python mirror of the Lean `WordCert.check`, and emit them as a Lean module.

usage: gencerts.py EMIN EMAX EPS OUT.lean [NAMESPACE]
"""
import sys, math
from fractions import Fraction as Fr
import mpmath as mp
import pygridsynth

mp.mp.dps = 80
PREC = 2 ** 220          # dyadic precision of brackets

def isqrt_floor(x: Fr, scale=PREC) -> Fr:
    """largest l = n/scale with l*l <= x, l >= 0"""
    n = math.isqrt((x.numerator * scale * scale) // x.denominator)
    l = Fr(n, scale)
    while l * l > x:
        n -= 1; l = Fr(n, scale)
    return l

def isqrt_ceil(x: Fr, scale=PREC) -> Fr:
    n = math.isqrt((x.numerator * scale * scale) // x.denominator) + 1
    h = Fr(n, scale)
    while h * h < x:
        n += 1; h = Fr(n, scale)
    return h

# ---------------- gamma brackets ----------------
sl = isqrt_floor(Fr(2)); sh = isqrt_ceil(Fr(2))
gl = isqrt_floor(2 + sl); gh = isqrt_ceil(2 + sh)
GAMMA = (sl, sh, gl, gh)

def gamma_check():
    return (0 <= sl and sl * sl <= 2 and 2 <= sh * sh and 0 <= sh and 0 <= gl and
            gl * gl <= 2 + sl and 2 + sh <= gh * gh and 0 <= gh)

# ---------------- Dy arithmetic (mirror of Lean) ----------------
def dy_shift(x, j): return (x[0] << j, x[1] << j, x[2] << j, x[3] << j, x[4] + j)
def dy_add(x, y):
    a = dy_shift(x, max(0, y[4] - x[4])); b = dy_shift(y, max(0, x[4] - y[4]))
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4])
def dy_neg(x): return (-x[0], -x[1], -x[2], -x[3], x[4])
def dy_sub(x, y): return dy_add(x, dy_neg(y))
def dy_mul(x, y):
    c0 = x[0]*y[0]; c1 = x[0]*y[1] + x[1]*y[0]; c2 = x[0]*y[2] + x[1]*y[1] + x[2]*y[0]
    c3 = x[0]*y[3] + x[1]*y[2] + x[2]*y[1] + x[3]*y[0]
    c4 = x[1]*y[3] + x[2]*y[2] + x[3]*y[1]; c5 = x[2]*y[3] + x[3]*y[2]; c6 = x[3]*y[3]
    return (c0 - 2*c4 - 8*c6, c1 - 2*c5, c2 + 4*c4 + 14*c6, c3 + 4*c5, x[4] + y[4])
DZ = (0, 0, 0, 0, 0); DONE = (1, 0, 0, 0, 0)
COS = {1: DZ, 2: (-2, 0, 1, 0, 1), 3: (0, 1, 0, 0, 1)}
SIN = {1: DONE, 2: (-2, 0, 1, 0, 1), 3: (0, -3, 0, 1, 1)}

def qd_mul(u, v):
    a1, b1, c1, d1 = u; a2, b2, c2, d2 = v
    m = dy_mul
    return (dy_sub(dy_sub(dy_sub(m(a1, a2), m(b1, b2)), m(c1, c2)), m(d1, d2)),
            dy_sub(dy_add(dy_add(m(a1, b2), m(b1, a2)), m(c1, d2)), m(d1, c2)),
            dy_add(dy_add(dy_sub(m(a1, c2), m(b1, d2)), m(c1, a2)), m(d1, b2)),
            dy_add(dy_sub(dy_add(m(a1, d2), m(b1, c2)), m(c1, b2)), m(d1, a2)))

def decode(n):
    ax = {0: 'p', 1: 'q'}.get(n // 8, 'y'); return ax, (n % 8) // 2, n % 2 == 1

def item_quat(code):
    ax, k, neg = decode(code)
    c = COS[k]; s = dy_neg(SIN[k]) if neg else SIN[k]
    return {'p': (c, s, DZ, DZ), 'q': (c, DZ, s, DZ), 'y': (c, DZ, DZ, s)}[ax]

def word_q(codes):
    q = (DONE, DZ, DZ, DZ)
    for c in codes:
        q = qd_mul(item_quat(c), q)
    return q

def term_lo(n, l, h): return n * l if n >= 0 else n * h
def term_hi(n, l, h): return n * h if n >= 0 else n * l
def dy_lo(x):
    return (x[0] + term_lo(x[1], gl, gh) + term_lo(x[2], 2 + sl, 2 + sh) +
            term_lo(x[3], gl * (2 + sl), gh * (2 + sh))) / Fr(2 ** x[4])
def dy_hi(x):
    return (x[0] + term_hi(x[1], gl, gh) + term_hi(x[2], 2 + sl, 2 + sh) +
            term_hi(x[3], gl * (2 + sl), gh * (2 + sh))) / Fr(2 ** x[4])

def mul_lo(a, b, c, d): return min(min(a * c, a * d), min(b * c, b * d))
def mul_hi(a, b, c, d): return max(max(a * c, a * d), max(b * c, b * d))

# ---------------- chain of nested radicals ----------------
def chain(n):
    L = [(Fr(0), Fr(0))]
    for _ in range(n):
        l, h = L[-1]
        L.append((isqrt_floor(2 + l), isqrt_ceil(2 + h)))
    return L

def chain_ok(L):
    for p, q in zip(L, L[1:]):
        if not (0 <= q[0] and q[0] * q[0] <= 2 + p[0] and 2 + p[1] <= q[1] * q[1] and 0 <= q[1]):
            return False
    return True

# ---------------- gridsynth words -> codes ----------------
AS_ROT = {'T': [(0, 3, False)], 'S': [(0, 2, False)], 'X': [(1, 1, False)],
          'H': [(0, 1, False), (2, 2, False)], 'W': []}   # (axis p=0,q=1,y=2 ; k ; neg)

def code(ax, k, neg): return ax * 8 + k * 2 + (1 if neg else 0)

def mat(g):
    I = mp.mpc(0, 1)
    return {'H': mp.matrix([[1, 1], [1, -1]]) / mp.sqrt(2), 'T': mp.matrix([[1, 0], [0, mp.exp(I * mp.pi / 4)]]),
            'S': mp.matrix([[1, 0], [0, I]]), 'X': mp.matrix([[0, 1], [1, 0]]),
            'W': mp.exp(I * mp.pi / 4) * mp.eye(2)}[g]

def phase_dist(A, B):
    t = sum(mp.conj(A[i, j]) * B[i, j] for i in range(2) for j in range(2))
    D = A * (t / abs(t)) - B
    return mp.sqrt(sum(abs(D[i, j]) ** 2 for i in range(2) for j in range(2)) / 2)

def word_codes(e, eps):
    phi = mp.pi / mp.mpf(2) ** e
    I = mp.mpc(0, 1)
    target = mp.matrix([[mp.exp(-I * phi), 0], [0, mp.exp(I * phi)]])
    gates = pygridsynth.gridsynth_gates(theta=2 * phi, epsilon=mp.mpf(eps))
    def prod(gs):
        M = mp.eye(2)
        for g in gs: M = M * mat(g)
        return M
    seq = gates if phase_dist(prod(gates), target) <= phase_dist(prod(gates[::-1]), target) else gates[::-1]
    codes = []
    for g in reversed(seq):             # application order
        codes += [code(*r) for r in AS_ROT[g]]
    return codes

def invert(codes):
    """the inverse word: reversed, each rotation negated"""
    return [c ^ 1 for c in reversed(codes)]

def certify(e, neg, codes, L):
    q = word_q(codes)
    a_lo, a_hi = dy_lo(q[0]), dy_hi(q[0]); b_lo, b_hi = dy_lo(q[1]), dy_hi(q[1])
    cosL, cosH = L[e - 1][0] / 2, L[e - 1][1] / 2
    s_lo = isqrt_floor(2 - L[e - 2][1]); s_hi = isqrt_ceil(2 - L[e - 2][0])
    sinLo, sinHi = (-(s_hi / 2), -(s_lo / 2)) if neg else (s_lo / 2, s_hi / 2)
    dlo = mul_lo(a_lo, a_hi, cosL, cosH) + mul_lo(b_lo, b_hi, sinLo, sinHi)
    dhi = mul_hi(a_lo, a_hi, cosL, cosH) + mul_hi(b_lo, b_hi, sinLo, sinHi)
    if dlo > 0:
        eta0 = 1 - dlo * dlo
    elif dhi < 0:
        eta0 = 1 - dhi * dhi
    else:
        raise ValueError(f"e={e} neg={neg}: inner product interval straddles 0")
    # round eta up to a dyadic with 64 significant bits
    k = max(0, -math.floor(math.log2(float(eta0))) + 60) if eta0 > 0 else 200
    eta = Fr(math.ceil(eta0 * 2 ** k), 2 ** k)
    t = Fr(1) / Fr(math.isqrt(max(1, int(eta.denominator // max(1, eta.numerator))))) if eta > 0 else Fr(10 ** 12)
    # t ~ 1/sqrt(eta)
    t = Fr(int(1 / math.sqrt(float(eta))), 1) if eta > 0 else Fr(10 ** 12)
    eps_c = 2 * eta + t * eta + 1 / t
    # mirror of the Lean check
    ok = (gamma_check() and all((n % 8) // 2 in (1, 2, 3) for n in codes) and chain_ok(L) and
          2 <= e <= len(L) and L[0][0] <= 0 <= L[0][1] and 0 <= s_lo and s_lo * s_lo <= 2 - L[e - 2][1]
          and 2 - L[e - 2][0] <= s_hi * s_hi and 0 <= s_hi and t > 0 and eta >= 0 and
          ((dlo > 0 and 1 - dlo * dlo <= eta) or (dhi < 0 and 1 - dhi * dhi <= eta)))
    assert ok, f"check fails e={e} neg={neg}"
    return {'e': e, 'neg': neg, 'codes': codes, 'sinL': s_lo, 'sinH': s_hi, 'eta': eta, 't': t,
            'eps': eps_c}

def lean_q(x: Fr) -> str:
    return f"({x.numerator} / {x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"

def main():
    emin, emax, eps, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    ns = sys.argv[5] if len(sys.argv) > 5 else 'FormalRV.Descent.Passes.CliffordTWords'
    L = chain(emax)
    certs = []
    for e in range(emin, emax + 1):
        codes = word_codes(e, eps)
        for neg in (False, True):
            c = certify(e, neg, invert(codes) if neg else codes, L)
            certs.append(c)
            print(f"e={e} neg={neg}: {len(c['codes'])} rotations, eta={float(c['eta']):.3e}, "
                  f"eps={float(c['eps']):.3e}", flush=True)
    import os
    base = os.path.dirname(out)
    ns = 'FormalRV.Descent.Passes.CliffordT.CliffordTCerts'
    NL = "\n"
    with open(os.path.join(base, 'CliffordTCerts.lean'), 'w', encoding='utf-8') as f:
        f.write("import FormalRV.Descent.Passes.ExactQuat" + NL + NL)
        f.write("/-!" + NL + "# Clifford+T words for the rotations by `±π/2^e`, `4 ≤ e ≤ " + str(emax) + "`" + NL + NL
                + "Data only: `gridsynth` words (precision " + eps + "), rewritten as rotations by `π/2`, `π/4`," + NL
                + "`π/8` about the three Paulis of a pair, with rational brackets. Nothing here is trusted:" + NL
                + "`CliffordTChecks*` check every certificate in the kernel." + NL + "-/" + NL + NL)
        f.write("set_option autoImplicit false" + NL + "set_option maxRecDepth 100000" + NL + NL)
        f.write("namespace " + ns + NL + NL + "open FormalRV.Descent.Passes.ExactQuat" + NL + NL)
        f.write("def gammaCert : GammaCert :=" + NL + "  ⟨" + lean_q(sl) + "," + NL + "   " + lean_q(sh) + ","
                + NL + "   " + lean_q(gl) + "," + NL + "   " + lean_q(gh) + "⟩" + NL + NL)
        f.write("def chainCert : List (ℚ × ℚ) := [" + NL)
        f.write(("," + NL).join("  (" + lean_q(l) + ", " + lean_q(h) + ")" for l, h in L))
        f.write("]" + NL + NL)
        for c in certs:
            nm = "w" + str(c['e']) + ("n" if c['neg'] else "p")
            f.write("def " + nm + " : WordCert where" + NL + "  e := " + str(c['e']) + NL
                    + "  neg := " + ("true" if c['neg'] else "false") + NL
                    + "  codes := " + str(c['codes']) + NL + "  chain := chainCert.take " + str(c['e']) + NL
                    + "  sinL := " + lean_q(c['sinL']) + NL + "  sinH := " + lean_q(c['sinH']) + NL
                    + "  eta := " + lean_q(c['eta']) + NL + "  t := " + lean_q(c['t']) + NL + NL)
        f.write("/-- The certificate for each depth and sign. -/" + NL + "def cert : ℕ → Bool → Option WordCert" + NL)
        for c in certs:
            f.write("  | " + str(c['e']) + ", " + ("true" if c['neg'] else "false") + " => some w" + str(c['e'])
                    + ("n" if c['neg'] else "p") + NL)
        f.write("  | _, _ => none" + NL + NL + "end " + ns + NL)
    chunks = [(emin, 13), (14, 23), (24, emax)]
    for i, (lo, hi) in enumerate(chunks, 1):
        with open(os.path.join(base, 'CliffordTChecks' + str(i) + '.lean'), 'w', encoding='utf-8') as f:
            f.write("import FormalRV.Descent.Passes.CliffordT.CliffordTCerts" + NL + NL)
            f.write("/-! Kernel checks of the word certificates for `" + str(lo) + " ≤ e ≤ " + str(hi) + "`. -/" + NL + NL)
            f.write("set_option autoImplicit false" + NL + "set_option maxRecDepth 100000" + NL + NL)
            f.write("namespace " + ns + NL + NL + "open FormalRV.Descent.Passes.ExactQuat" + NL + NL)
            for c in certs:
                if lo <= c['e'] <= hi:
                    nm = "w" + str(c['e']) + ("n" if c['neg'] else "p")
                    f.write("theorem " + nm + "_check : " + nm + ".check gammaCert = true := by decide +kernel" + NL + NL)
            f.write("end " + ns + NL)
    print("wrote", out)

if __name__ == '__main__':
    main()
