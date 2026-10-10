"""S2 design check: transcribe the Gidney2025.prog header arithmetic and compare with the paper.

Part A (toy instance): the header's own defines (lk1, lookup1, pyLoop1, dlogAfter, resAt,
contribOf, lookup4Val, accContrib, approxResidue), evaluated literally, against
  (1) the true value g^x h^y mod N,
  (2) the paper's construction: window tables holding dlogs of the window product REDUCED mod N
      (main.tex 933-937), accumulator reduced mod N>>t (main.tex 302-305, 387).
Part B (the repo's RSA-2048 point): L, log_N L, Delta_N(L), and for random exponents the exact
(untruncated) CRT value the program's residues encode, X(e) mod L mod N, against g^x h^y mod N.

Run: python check_item2.py <repo-or-worktree-root>
"""
import math
import random
import re
import sys
from pathlib import Path


def bit(e, k):
    return (e >> k) % 2


def pow_mod(b, ex, md):
    return 0 if md <= 1 else pow(b, ex, md)


def dev(a, b, n):
    d = (a - b) % n
    return min(d, n - d) / n


# ---------------------------------------------------------------- Part A: toy, literal header
def primitive_root(p):
    fs = set()
    x, d = p - 1, 2
    while d * d <= x:
        while x % d == 0:
            fs.add(d)
            x //= d
        d += 1
    if x > 1:
        fs.add(x)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g


def dlog(g, a, p):
    t, x = {}, 1
    for e in range(p - 1):
        t.setdefault(x, e)
        x = x * g % p
    return t[a % p]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


class Toy:
    """One toy instance with the program's parameter names."""

    def __init__(self, seed):
        rnd = random.Random(seed)
        self.p_, self.q_ = 1019, 1031            # N = 1050589, 21 bits
        self.modN = self.p_ * self.q_
        self.baseG = 5
        self.d = rnd.randrange(2, 1000)
        self.baseH = pow(self.baseG, self.d, self.modN)
        self.mx, self.my = 8, 4
        self.m = self.mx + self.my                 # 12 exponent bits
        self.w1 = 3
        self.W1 = -(-self.m // self.w1)            # 4 windows
        self.ell = 10
        self.f = 14
        self.shT = self.modN.bit_length() - self.f  # paper: t = len N - f
        self.Mtrunc = self.modN // 2 ** self.shT
        self.w4 = 3
        self.W4 = -(-(self.ell + 1) // self.w4)
        # multipliers per exponent bit (reduced mod N, as the program's requires states)
        self.M = [pow(self.baseG, 2 ** k, self.modN) for k in range(self.mx)] + \
                 [pow(self.baseH, 2 ** k, self.modN) for k in range(self.my)]
        # window products reduced mod N (the paper's "combined product")
        self.Wp = [[self.win_prod(j, a) for a in range(2 ** self.w1)] for j in range(self.W1)]
        cands = [p for p in range(2 ** (self.ell - 1), 2 ** self.ell) if is_prime(p)
                 and all(x % p for x in self.M)
                 and all(x % p for row in self.Wp for x in row)]
        # smallest prime set with L >= N^W1 (the paper's windowed bound), then search for a
        # small Delta_N(L) by random variation (Assumption 1)
        best = None
        for _ in range(4000):
            ps = rnd.sample(cands, len(cands))
            L, P = 1, []
            for p in ps:
                P.append(p)
                L *= p
                if L >= self.modN ** self.W1:
                    break
            dv = dev(L, 0, self.modN)
            if best is None or dv < best[0]:
                best = (dv, sorted(P))
            if dv < 2.0 ** -self.f:
                break
        self.devL, self.Pmod = best
        self.P = len(self.Pmod)
        self.L = math.prod(self.Pmod)
        self.Gpr = [primitive_root(p) for p in self.Pmod]
        # per-bit dlog tables DLG / DLH (the program's arrays)
        self.DLG = [dlog(self.Gpr[i], self.M[k], p) for i, p in enumerate(self.Pmod)
                    for k in range(self.mx)]
        self.DLH = [dlog(self.Gpr[i], self.M[self.mx + k], p) for i, p in enumerate(self.Pmod)
                    for k in range(self.my)]
        # per-window dlog table DLW (the repair)
        self.DLW = [dlog(self.Gpr[i], self.Wp[j][a], p) for i, p in enumerate(self.Pmod)
                    for j in range(self.W1) for a in range(2 ** self.w1)]
        self.cl = self.ell
        self.D = self.cl + max(1, self.m.bit_length())

    def win_prod(self, j, a):
        x = 1
        for b in range(self.w1):
            k = j * self.w1 + b
            if k < self.m and bit(a, b):
                x = x * self.M[k] % self.modN
        return x

    # ---- header defines, literally (Gidney2025.prog header lines 37-51, 88, 175-179)
    def dgAt(self, i, k):
        return self.DLG[i * self.mx + k]

    def dhAt(self, i, k):
        idx = i * self.my + k
        return self.DLH[idx] if idx < len(self.DLH) else 0

    def dAtD(self, nP, i, k):
        return 0 if nP <= i else self.dgAt(i, k)

    def dAtH(self, nP, i, k):
        return 0 if nP <= i else self.dhAt(i, k)

    def dAtEH(self, nP, mxW, i, k):
        return self.dAtD(nP, i, k) if k < mxW else self.dAtH(nP, i, k - mxW)

    def dPrevEH(self, nP, mxW, i, k):
        return 0 if i == 0 else self.dAtEH(nP, mxW, i - 1, k)

    def lk1(self, b, nP, mxW, DW, wW, i, j, addr):
        if b == 0:
            return 0
        b -= 1
        prev = self.lk1(b, nP, mxW, DW, wW, i, j, addr)
        if bit(addr, b) == 1:
            return (prev + (self.dAtEH(nP, mxW, i, j * wW + b) + 2 ** DW
                            - self.dPrevEH(nP, mxW, i, j * wW + b) % 2 ** DW)) % 2 ** DW
        return prev

    def lookup1(self, nP, mxW, DW, wW, i, j, addr):
        return self.lk1(wW, nP, mxW, DW, wW, i, j, addr)

    def pyLoop1(self, nP, mxW, DW, wW, WW, i, x0, y, look):
        x = x0
        for j in range(WW):
            x = (x + look(nP, mxW, DW, wW, i, j, (y >> j * wW) % 2 ** wW)) % 2 ** DW
        return x

    def dlogAfter(self, i, y, look):
        x = 0
        for ii in range(i):
            x = self.pyLoop1(self.P, self.mx, self.D, self.w1, self.W1, ii, x, y, look)
        return x

    def resAt(self, i, y, look):
        return pow_mod(self.Gpr[i], self.dlogAfter(i + 1, y, look), self.Pmod[i])

    def contribOf(self, LL, p):
        return (LL // p) * pow_mod(LL // p, p - 2, p)

    def lookup4Val(self, wW, i, j, addr):
        return ((self.contribOf(self.L, self.Pmod[i]) * 2 ** (j * wW) * addr
                 % self.L % self.modN) >> self.shT) % self.Mtrunc

    def accContrib(self, i, r):
        return sum(self.lookup4Val(self.w4, i, j, (r >> j * self.w4) % 2 ** self.w4)
                   for j in range(self.W4))

    def approxResidue(self, y, look):
        return sum(self.accContrib(i, self.resAt(i, y, look)) for i in range(self.P))

    # ---- the repair: lookup1 from the window-dlog table DLW (telescoped like the original)
    def dwAt(self, nP, i, j, a):
        return 0 if nP <= i else self.DLW[(i * self.W1 + j) * 2 ** self.w1 + a]

    def lookup1W(self, nP, mxW, DW, wW, i, j, addr):
        prev = 0 if i == 0 else self.dwAt(nP, i - 1, j, addr)
        return (self.dwAt(nP, i, j, addr) + 2 ** DW - prev % 2 ** DW) % 2 ** DW

    # ---- reference values
    def truth(self, y):
        x, h = y % 2 ** self.mx, y >> self.mx
        return pow(self.baseG, x, self.modN) * pow(self.baseH, h, self.modN) % self.modN

    def crt_value(self, y, look):
        return sum(self.resAt(i, y, look) * self.contribOf(self.L, p)
                   for i, p in enumerate(self.Pmod)) % self.L


def part_a(seed=1):
    T = Toy(seed)
    print(f"[A] toy: N={T.modN} (len {T.modN.bit_length()}), m={T.m} (mx={T.mx}, my={T.my}), "
          f"w1={T.w1}, W1={T.W1}, |P|={T.P}, ell={T.ell}")
    print(f"    log_N L = {math.log(T.L, T.modN):.2f}  (N^W1 needs {T.W1}; per-bit unreduced "
          f"product needs up to {T.m});  Delta_N(L) = {T.devL:.2e} vs 2^-f = {2.0 ** -T.f:.2e}")
    print(f"    f={T.f}, t=shT={T.shT}, Mtrunc=N>>t={T.Mtrunc}, P*W4={T.P * T.W4} additions")
    look_prog, look_rep = T.lookup1, T.lookup1W
    n_exact_prog = n_exact_rep = 0
    dev_prog_unred, dev_prog_red, dev_rep_red = [], [], []
    for y in range(2 ** T.m):
        tr = T.truth(y)
        # exact CRT value encoded by the residues
        if T.crt_value(y, look_prog) % T.modN == tr:
            n_exact_prog += 1
        if T.crt_value(y, look_rep) % T.modN == tr:
            n_exact_rep += 1
        ap = T.approxResidue(y, look_prog)
        ar = T.approxResidue(y, look_rep)
        dev_prog_unred.append(dev(ap << T.shT, tr, T.modN))
        dev_prog_red.append(dev((ap % T.Mtrunc) << T.shT, tr, T.modN))
        dev_rep_red.append(dev((ar % T.Mtrunc) << T.shT, tr, T.modN))
    tot = 2 ** T.m
    print(f"    residues encode g^x h^y mod N exactly: program tables {n_exact_prog}/{tot}, "
          f"window-dlog tables {n_exact_rep}/{tot}")
    for name, ds in [("program, accumulator unreduced (today)", dev_prog_unred),
                     ("program tables, accumulator mod N>>t", dev_prog_red),
                     ("window tables + accumulator mod N>>t (repair)", dev_rep_red)]:
        print(f"    max/mean Delta_N({name}) = {max(ds):.3e} / {sum(ds) / len(ds):.3e}")
    bound = T.P * T.W4 * 2 * 2.0 ** -T.f + T.P * T.W4 * T.devL
    print(f"    paper-style bound A*(2*2^-f + Delta_N(L)) with A=|P|*W4: {bound:.3e}")
    # check the per-bit product size claim: popcount(y) > log_N L happens
    big = sum(1 for y in range(tot) if math.prod(T.M[k] for k in range(T.m) if bit(y, k)) >= T.L)
    print(f"    exponents whose unreduced per-bit product X(e) >= L: {big}/{tot}")


# ---------------------------------------------------------------- Part B: RSA-2048 point
def parse_lean_list(text, name):
    m = re.search(r"def " + name + r" : List ℕ := \[(.*?)\]", text, re.S)
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def part_b(root):
    wit = Path(root) / "FormalRV/Shor/Witness"
    rsa = (wit / "RSA2048.lean").read_text(encoding="utf-8")
    p = math.prod(parse_lean_list(rsa, "pFactors")) + 1
    q = math.prod(parse_lean_list(rsa, "qFactors")) + 1
    N = p * q
    ehM = 1023
    ehD = (p + q) // 2 - 1 - 2 ** ehM
    g = 5
    h = pow(g, ehD, N)
    primes = []
    for c in sorted((wit / "RSA2048Residue").glob("Chunk*.lean")):
        primes += [int(a) for a in re.findall(r"^\s*\((\d+), \d+, \[", c.read_text(encoding="utf-8"), re.M)]
    L = math.prod(primes)
    m, mx, my, w1, f, shT_now = 1280, 1152, 128, 6, 33, 2032
    W1 = -(-m // w1)
    lnL = L.bit_length()
    print(f"[B] RSA-2048 point: |P|={len(primes)}, len L = {lnL} bits, log_N L ~ {lnL / 2048:.2f}, "
          f"L >= N^W1 (W1={W1}): {L >= N ** W1}")
    dL = dev(L, 0, N)
    print(f"    Delta_N(L) = {dL:.3e}  (paper Assumption 1 / eq. requireddeviation needs < 2^-f = "
          f"{2.0 ** -f:.3e})")
    print(f"    N >> shT: today shT={shT_now} -> {N >> shT_now} ({(N >> shT_now).bit_length()} bits); "
          f"paper t = len N - f = {2048 - f} -> {N >> (2048 - f)} ({(N >> (2048 - f)).bit_length()} bits)")
    xs = [pow(g, 2 ** k, N) for k in range(mx)]
    ys = [pow(h, 2 ** k, N) for k in range(my)]
    M = xs + ys
    rnd = random.Random(20261010)

    def prod_tree(v):
        while len(v) > 1:
            v = [v[i] * v[i + 1] if i + 1 < len(v) else v[i] for i in range(0, len(v), 2)]
        return v[0] if v else 1

    for trial in range(3):
        e = rnd.getrandbits(m)
        x, yy = e % 2 ** mx, e >> mx
        truth = pow(g, x, N) * pow(h, yy, N) % N
        X = prod_tree([M[k] for k in range(m) if bit(e, k)])
        Xw = prod_tree([math.prod(M[j * w1 + b] for b in range(w1)
                                  if j * w1 + b < m and bit(e, j * w1 + b)) % N
                        for j in range(W1)])
        print(f"    e#{trial}: popcount {bin(e).count('1')}, len X(e) = {X.bit_length()} bits "
              f"(> len L: {X.bit_length() > lnL}); "
              f"Delta_N(X mod L mod N, truth) = {dev(X % L % N, truth, N):.3f}; "
              f"window-reduced product < L: {Xw < L}, equals truth mod N: {Xw % L % N == truth}")


if __name__ == "__main__":
    part_a()
    if len(sys.argv) > 1:
        part_b(sys.argv[1])
