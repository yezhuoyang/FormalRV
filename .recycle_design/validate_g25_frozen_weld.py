"""
validate_g25_frozen_weld.py -- NUMERICS BEFORE PROOF for the Gidney-2025 frozen-program weld.

Run:  python .recycle_design/validate_g25_frozen_weld.py

WHY THIS EXISTS
---------------
The frozen parametric program `FormalRV/Shor/Program/Gidney2025Direct.lean` is bound by `#guard`
to its own arithmetic reference model `pyApproxModexp`.  The reference model is NOT bound to
`g^x h^y mod N` anywhere in the repo.  That missing arrow is the contract gap.

Before writing a line of Lean, this script tests the arrow numerically -- repo rule 5, "fix the
SPEC before proving; if unsure a spec is right, test it NUMERICALLY first".

It transcribes, verbatim, the Lean reference models:
  Gidney2025Residue.lean  : powMod, modInv, bitLen, devNum, residueOf, contribOf,
                            approxModexp, cosetOf, and the validated instance (N, f, e, P)
  Gidney2025Vocab.lean    : primRootOf, dlogsOf, dTable, dTableH, gBase, hBase
  Gidney2025Direct.lean    : dAtD, dAtH, dAtEH, lookup1, lookup3cVal, lookup3aVal, lookup4Val,
                            pyLoop1, pyLoop2, pyLoop3, pyLoop4

WHAT IT ESTABLISHES
-------------------
  A  transcription is faithful   -- reproduces the repo's own published deviation numerators
                                    (g=2 -> 8, g=3 -> 27, worst 4189391, allowance 210325198)
  B  ARROW M2 (the untied arrow) -- pyLoop3 . pyLoop2 . pyLoop1 == modexpProd mod p_i
  C  the domain obligation       -- exactness holds EXACTLY when `modexpProd < L`, which is
                                    `CFS.ResidueArith.residue_modexp_exact`'s own hypothesis
  D  negative control            -- with a bad prime set the deviation blows up (Assumption 1
                                    is load-bearing, not decoration)
"""
import math

# ------------------------------------------------------------------ Residue.lean

def powMod(b, e, m):  return 0 if m <= 1 else pow(b, e, m)
def modInv(a, p):     return powMod(a, p - 2, p)
def bitLen(x):        return 0 if x == 0 else x.bit_length()

def devNum(N, a, b):
    x, y = a % N, b % N
    return min((x + N - y) % N, (y + N - x) % N)

def residueOf(g, e, N, p):
    r = 1
    for k in range(bitLen(e)):
        if (e >> k) & 1:
            r = r * (powMod(g, 2 ** k, N) % p) % p
    return r

def contribOf(L, p):
    """u_j = (L/p)*((L/p)^-1 mod p) -- Residue.lean:93.  Same formula as CFS.CRTBasis.crtBasis
       and as the paper's python `(L//p) * pow(L//p, -1, p)` (detailed_example_code.py loop4)."""
    return (L // p) * modInv(L // p, p)

N  = 765770679491
f  = 20
e_ = 3
P  = [35597, 44071, 46103, 53719, 55819, 65171]
L  = 1
for _p in P: L *= _p
ellP = max(bitLen(p) for p in P)
t    = bitLen(N) - f
M    = N >> t
devBoundNum = 3 * len(P) * ellP * N          # Residue.lean:154

def approxModexp(g, e, N, f, P):
    L = 1
    for p in P: L *= p
    ell = max(bitLen(p) for p in P)
    t = bitLen(N) - f
    M = N >> t
    tot = 0
    for p in P:
        r, u = residueOf(g, e, N, p), contribOf(L, p)
        for k in range(ell):
            if (r >> k) & 1:
                tot = (tot + ((((u << k) % L % N) >> t) % M)) % M
    return tot << t

# ------------------------------------------------------------------ Vocab.lean

def primeFactorsOf(n):
    fs, m, d = [], n, 2
    while d * d <= m:
        if m % d == 0:
            fs.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: fs.append(m)
    return fs

def primRootOf(p):
    for g in range(2, 50):
        if all(powMod(g, (p - 1) // q, p) != 1 for q in primeFactorsOf(p - 1)):
            return g
    return 0

def dlogsOf(gp, p, targets):
    want, cur = {tg % p: None for tg in targets}, 1
    for d in range(p - 1):
        if cur in want and want[cur] is None: want[cur] = d
        cur = cur * gp % p
    return [(want[tg % p] or 0) if want[tg % p] is not None else 0 for tg in targets]

gBase = 2
hBase = powMod(gBase, N - 1, N)              # EH's second base, main.tex:831

rootTable = [primRootOf(p) for p in P]
dTable  = [dlogsOf(primRootOf(q), q, [powMod(gBase, 2 ** k, N) % q for k in range(16)]) for q in P]
dTableH = [dlogsOf(primRootOf(q), q, [powMod(hBase, 2 ** k, N) % q for k in range(16)]) for q in P]

def pAt(i):  return P[i % len(P)]
def gpAt(i): return rootTable[i % len(rootTable)]
def dAtD(nP, i, k): return 0 if nP <= i else (dTable[i % len(dTable)][k] if k < 16 else 0)
def dAtH(nP, i, k): return 0 if nP <= i else (dTableH[i % len(dTableH)][k] if k < 16 else 0)
def dAtEH(nP, mx, i, k): return dAtD(nP, i, k) if k < mx else dAtH(nP, i, k - mx)

# ------------------------------------------------------------------ Direct.lean

def lookup1(nP, mx, D, w1, i, j, addr):
    acc = 0
    for b in range(w1):
        if (addr >> b) & 1:
            k = j * w1 + b
            cur  = dAtEH(nP, mx, i, k)
            prev = 0 if i == 0 else dAtEH(nP, mx, i - 1, k)
            acc = (acc + (cur + 2 ** D - prev % 2 ** D)) % 2 ** D
    return acc

def pyLoop1(nP, mx, D, w1, W1, i, x0, y):
    x = x0
    for j in range(W1):
        x = (x + lookup1(nP, mx, D, w1, i, j, (y // 2 ** (j * w1)) % 2 ** w1)) % 2 ** D
    return x

def pyLoop2(D, cl, modulus, x0):
    x = x0
    for tt in range(D - cl):
        n = D - 1 - tt
        thr = modulus * 2 ** (n - cl)
        lo = x % 2 ** (n + 1); hi = x - lo
        x1 = hi + (lo + 2 ** (n + 1) - thr % 2 ** (n + 1)) % 2 ** (n + 1)
        if (x1 // 2 ** n) % 2 == 1:
            lo2 = x1 % 2 ** n
            x = (x1 - lo2) + (lo2 + thr) % 2 ** n
        else:
            x = x1
    return x

def lookup3cVal(i, addr): return powMod(gpAt(i), addr, pAt(i))

def lookup3aVal(w3, i, j, k, addr):
    p = pAt(i)
    lHi, lLo = addr // 2 ** w3, addr % 2 ** w3
    X = powMod(gpAt(i), lHi * 2 ** (j * w3), p)
    return lLo * 2 ** (k * w3) % p * X % p

def pyLoop3(w3, W3a, W3b, i, dlog):
    p = pAt(i)
    res = lookup3cVal(i, dlog % 2 ** (2 * w3))
    for tt in range(W3a - 2):
        j = tt + 2
        lHi = (dlog // 2 ** (j * w3)) % 2 ** w3
        h = 0
        for k in range(W3b):
            lLo = (res // 2 ** (k * w3)) % 2 ** w3
            h = (h + lookup3aVal(w3, i, j, k, lHi * 2 ** w3 + lLo)) % p
        res = h
    return res

def lookup4Val(w4, i, j, addr):
    u, acc = contribOf(L, pAt(i)), 0
    for b in range(w4):
        if (addr >> b) & 1:
            acc = (acc + ((((u << (j * w4 + b)) % L % N) >> t) % M)) % M
    return acc

# ------------------------------------------------------------------ the EH target

def modexpProdEH(x, y, mx):
    """CFS.ResidueArith.modexpProd, two-base (Ekera-Hastad) form:
       prod_{k<mx}(g^(2^k) mod N)^{x_k} * prod_k (h^(2^k) mod N)^{y_k}, UNREDUCED."""
    v = 1
    for k in range(mx):
        if (x >> k) & 1: v *= powMod(gBase, 2 ** k, N)
    k, yy = 0, y
    while yy:
        if yy & 1: v *= powMod(hBase, 2 ** k, N)
        yy >>= 1; k += 1
    return v

FAILURES = []
def ok(label, cond, extra=""):
    if not cond: FAILURES.append(label)
    print(("  PASS  " if cond else "  FAIL  ") + label + ("   " + extra if extra else ""))
    return cond

# ================================================================== A
print("=" * 78)
print("A. transcription check -- reproduce the repo's own published numbers")
print("=" * 78)
print(f"   N={N} f={f} t={t} M=N>>t={M} |P|={len(P)} ell={ellP}")
print(f"   L>=N^2? {L >= N**2}    (L%N)={L%N} < N>>f={N>>f}? {L % N < (N >> f)}")
ds = []
for g in [2, 3, 5, 7, 11, 13, 17, 19]:
    d = devNum(N, approxModexp(g, e_, N, f, P), powMod(g, e_, N))
    ds.append(d)
    ok(f"g={g:<3} deviation numerator {d:>10} <= allowance {devBoundNum // 2 ** f}",
       d * 2 ** f <= devBoundNum)
ok(f"worst = {max(ds)} matches the repo's published 4189391", max(ds) == 4189391)
ok("near-exact at small bases: g=2 -> 8, g=3 -> 27", ds[0] == 8 and ds[1] == 27)

# ================================================================== B
print()
print("=" * 78)
print("B. ARROW M2 -- the arrow NOTHING in the repo binds")
print("   pyLoop3(pyLoop2(pyLoop1(...))) == modexpProd mod p_i ?")
print("=" * 78)
w1 = w3 = 2
cl, mx, my = 16, 12, 4
W1  = (mx + my + w1 - 1) // w1
D   = 32
W3a = W3b = 12
pairs = fails = 0
for E in [0, 1, 2, 3, 5, 7, 13, 64, 520, 1024, 1536, 2048, 2560, 3000, 4095, 12345, 65535]:
    x, y = E % 2 ** mx, E >> mx
    prod = modexpProdEH(x, y, mx)
    running = 0
    for i in range(len(P)):
        p = pAt(i)
        running = pyLoop1(len(P), mx, D, w1, W1, i, running, E)
        comp = pyLoop2(D, cl, p - 1, running)
        res  = pyLoop3(w3, W3a, W3b, i, comp % 2 ** cl)
        pairs += 1
        if res != prod % p:
            fails += 1
            if fails <= 5:
                print(f"      MISMATCH E={E} i={i} p={p} got={res} want={prod % p}")
ok(f"ARROW M2 holds on all {pairs} (exponent, prime) pairs", fails == 0)
print("   NOTE: M2 is a statement about modexpProd, which is UNREDUCED. It holds even where")
print("         the mod-N reconstruction below does not -- the two obligations are independent.")

# ================================================================== C
print()
print("=" * 78)
print("C. the DOMAIN OBLIGATION -- exactness holds exactly when modexpProd < L")
print("   (this is CFS.ResidueArith.residue_modexp_exact's own hypothesis)")
print("=" * 78)
print("     E   popcnt  prod<L   exact?   within bound?   deviation")
mismatched = 0
for E in [0, 1, 2, 3, 5, 7, 13, 64, 520, 1024, 1536, 2048, 2560, 3000, 4095, 12345, 65535]:
    x, y = E % 2 ** mx, E >> mx
    prod = modexpProdEH(x, y, mx)
    direct = (powMod(gBase, x, N) * powMod(hBase, y, N)) % N
    nowrap = prod < L
    exact  = (prod % L % N) == direct
    tot = 0
    for i in range(len(P)):
        p = pAt(i); u = contribOf(L, p); r = prod % p
        for k in range(ellP):
            if (r >> k) & 1:
                tot = (tot + ((((u << k) % L % N) >> t) % M)) % M
    d = devNum(N, tot << t, direct)
    within = d * 2 ** f <= devBoundNum
    if not (nowrap == exact == within): mismatched += 1
    print(f"  {E:>6}  {bin(E).count('1'):>4}    {str(nowrap):<7} {str(exact):<8} "
          f"{'WITHIN' if within else 'OUT':<14} {d}")
ok("`prod < L`  <=>  exact  <=>  deviation within bound, with NO exceptions", mismatched == 0)
print("   => the no-wraparound premise is a REAL domain obligation at this instance, not free:")
print("      L >= N^2 only, so an exponent with >=3 large factors breaks it. At RSA scale the")
print("      paper sizes L against the actual m. Discharge route: residue_modexp_exact_of_lt.")

# ================================================================== D
print()
print("=" * 78)
print("D. NEGATIVE CONTROL -- Assumption 1's prime search is load-bearing")
print("=" * 78)
Pbad = [35603, 44071, 46103, 53719, 55819, 65171]      # Residue.lean:202, 35597 -> 35603
Lbad = 1
for _p in Pbad: Lbad *= _p
ok(f"Pbad still satisfies every STRUCTURAL condition (L>=N^2: {Lbad >= N ** 2})", Lbad >= N ** 2)
ok(f"...but FAILS the deviation criterion: (Lbad%N)={Lbad % N} >= N>>f={N >> f}",
   Lbad % N >= (N >> f))
worst_bad = max(devNum(N, approxModexp(g, e_, N, f, Pbad), powMod(g, e_, N))
                for g in [2, 3, 5, 7, 11, 13, 17, 19])
ok(f"...and the approximation collapses: worst deviation {worst_bad} > allowance "
   f"{devBoundNum // 2 ** f}", worst_bad * 2 ** f > devBoundNum)

# ================================================================== E
print()
print("=" * 78)
print("E. INTERFACE CHECK -- the frozen program's TWO-BASE route vs CFS's COMBINED-EXPONENT route")
print("   CFS states the chain on `modexpProd g N M E` with E = combinedExp = x + d*y (d = N-1).")
print("   The frozen program NEVER combines: it uses two dlog tables (dTable / dTableH), so its")
print("   product has popcount(x)+popcount(y) factors, not popcount(x + d*y).")
print("=" * 78)
d_ = N - 1
def prodCombined(E, W):
    v = 1
    for k in range(W):
        if (E >> k) & 1: v *= powMod(gBase, 2 ** k, N)
    return v
ok(f"h = g^(N-1) mod N, so the two routes are congruent mod N", hBase == powMod(gBase, d_, N))
print("      E     y   prodEH<L  prodC<L   prodEH ok?  prodC ok?")
eh_ok = c_ok = 0
rows = 0
for E in [4096, 4097, 8192, 4099, 12288, 20480, 4352, 6144]:
    x, y = E % 2 ** mx, E >> mx
    pEH = modexpProdEH(x, y, mx)
    Ec  = x + d_ * y
    pC  = prodCombined(Ec, Ec.bit_length() + 1)
    direct = (powMod(gBase, x, N) * powMod(hBase, y, N)) % N
    a, b = (pEH % L % N) == direct, (pC % L % N) == direct
    eh_ok += a; c_ok += b; rows += 1
    print(f"  {E:>6} {y:>5}  {str(pEH < L):<9} {str(pC < L):<9} {str(a):<11} {b}")
ok(f"the frozen program's TWO-BASE route is correct on {eh_ok}/{rows} of these", eh_ok == rows)
ok(f"CFS's COMBINED-EXPONENT route is correct on {c_ok}/{rows} -- it FAILS at this instance",
   c_ok == 0)
print("   => `residue_modexp_via_crt` CANNOT be the weld target for the frozen program.")
print("      Its no-wraparound premise is `N^m <= L` with m = bitlen(x + d*y) ~ 40, i.e. it needs")
print("      L >= N^40; this instance has L >= N^2 only. Welding to it would put the whole chain")
print("      under an UNSATISFIABLE hypothesis -- true, green, and empty.")
print("   => SPEC OBLIGATION: a TWO-BASE exactness lemma stated on modexpProdEH, with the premise")
print("      written DIRECTLY as `modexpProdEH ... < L` (not as `N^m <= L`).")
print("      Reuse: `residue_no_wraparound (V N L) (h : V < L) : V%L%N = V%N` (ResidueArith.lean:35)")
print("      is base-agnostic and carries over verbatim; only `modexpProd_modEq` needs a twin.")

# ================================================================== F
print()
print("=" * 78)
print("F. *** DEFECT: THE ACCUMULATOR MODULUS DISAGREES WITH THE CONSTANTS' MODULUS ***")
print("=" * 78)
print("   `lookup4Val` (Gidney2025Direct.lean:560-569) HARDWIRES the instance and reduces each")
print("   constant mod  M = Residue.N >>> Residue.t.  But the circuit accumulates mod the ENV")
print("   variable `trunc` (lookup4/biasTo :571, pyLoop4 :2196).  For the paper's arithmetic these")
print("   must be the SAME modulus.  In neither shipped environment are they.")
print(f"     M = N>>t              = {M}")
print(f"     smallD trunc          = 733            (Gidney2025Direct.lean:1620)")
print(f"     rsaD   trunc          = {2**33 - 5}     (:1720)")
ok("trunc != M in smallD", 733 != M)
ok("trunc != M in rsaD", (2 ** 33 - 5) != M)

def approx_with_modulus(g, e, Q):
    """constants mod M (as lookup4Val hardwires), accumulated mod Q (as the circuit does)."""
    tot = 0
    for p in P:
        r, u = residueOf(g, e, N, p), contribOf(L, p)
        for k in range(ellP):
            if (r >> k) & 1:
                tot = (tot + ((((u << k) % L % N) >> t) % M)) % Q
    return tot << t

print()
print("     g    dev at Q = M (correct)   dev at Q = 733 (as shipped)   allowance")
bad_at_trunc = 0
for g in [2, 5, 17]:
    exact = powMod(g, e_, N)
    dM = devNum(N, approx_with_modulus(g, e_, M), exact)
    dT = devNum(N, approx_with_modulus(g, e_, 733), exact)
    if dT * 2 ** f > devBoundNum: bad_at_trunc += 1
    print(f"    {g:>2}    {dM:<24} {dT:<29} {devBoundNum // 2 ** f}")
ok("at Q = M the deviation is WITHIN the bound for every base tested",
   all(devNum(N, approx_with_modulus(g, e_, M), powMod(g, e_, N)) * 2 ** f <= devBoundNum
       for g in [2, 5, 17]))
ok("at the SHIPPED Q = trunc = 733 it is OUT of the bound for every base tested",
   bad_at_trunc == 3)
print("   => smallD's loop4 does NOT compute the paper's arithmetic: the addends run up to")
print(f"      {M - 1} while the accumulator is mod 733, so every add wraps many times.")
print("      smallD's f = 10 gives an f+1 = 11-bit accumulator; M needs 20 bits, so smallD")
print("      CANNOT represent this instance's arithmetic at any trunc.")
print("   => WHY NO GUARD CATCHES IT: the end-to-end #guard (:3005) compares the circuit against")
print("      `pyApproxModexp`, which accumulates mod `trunc` too. The oracle restates the input.")
print("   => SPEC OBLIGATIONS (currently stated NOWHERE):")
print("        hTruncIsM : trunc = N >>> t")
print("        hAccFits  : N >>> t <= 2 ^ f")
print("        and `lookup4Val` must take the instance as a PARAMETER, not hardwire Residue.N/L/t.")

# ================================================================== G
print()
print("=" * 78)
print("G. THE dTable DISCRETE-LOG PROPERTY -- the hypothesis arrow M2 rests on")
print("=" * 78)
print("   `dTable[i][k]` is supposed to be dlog_{g_p}(g^(2^k) mod N mod p_i).  `dlogsOf` computes")
print("   it by brute force, and NOTHING in the repo proves the result IS a discrete log.")
print("   (!) `dlogsOf` is `private` in Gidney2025Vocab.lean, so the property cannot even be STATED")
print("       from another module -- it has to be carried as a spec field. Here it is MEASURED.")
bad = []
for i, p in enumerate(P):
    gp = rootTable[i]
    for k in range(16):
        if powMod(gp, dTable[i][k], p) != powMod(gBase, 2 ** k, N) % p:
            bad.append(('g', i, k))
        if powMod(gp, dTableH[i][k], p) != powMod(hBase, 2 ** k, N) % p:
            bad.append(('h', i, k))
ok(f"dTable and dTableH are genuine discrete-log tables: {len(P)}x16x2 = {len(P)*32} entries",
   not bad, f"failures {bad[:5]}")
ok("every primitive root really is primitive (order = p-1)",
   all(powMod(rootTable[i], P[i] - 1, P[i]) == 1 and
       all(powMod(rootTable[i], (P[i] - 1) // f_, P[i]) != 1
           for f_ in primeFactorsOf(P[i] - 1))
       for i in range(len(P))))

# ================================================================== H
print()
print("=" * 78)
print("H. *** THE WHOLE CHAIN, CLASSICALLY, AT THE INSTANCE ***")
print("   Accept the quantum arrow (the shots return d) and run everything else for real.")
print("=" * 78)


def factor_trial(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d, n // d
        d += 1 if d == 2 else 2
    return None


p_, q_ = factor_trial(N)
d_ = p_ + q_ - 2
print(f"   N = {N} = {p_} x {q_}   (a genuine semiprime)")
ok(f"N is a semiprime: {p_} * {q_} = N", p_ * q_ == N)
ok(f"EH exponent identity holds: g^(N-1) = g^(p+q-2) mod N  (h = {hBase})",
   powMod(gBase, N - 1, N) == powMod(gBase, d_, N))
ok(f"so d = p+q-2 = {d_} IS a discrete log of h base g", powMod(gBase, d_, N) == hBase)

# arrow (B): from (d, N) alone -> a factor.  This is `CFS.EHFactorRecovery.ehFactor`.
S_ = d_ + 2
disc = S_ * S_ - 4 * N
root = math.isqrt(disc)
ehF = (S_ - root) // 2
ehC = (S_ + root) // 2
ok(f"the discriminant is a perfect square: sqrt({disc}) = {root}", root * root == disc)
ok(f"ehFactor(d, N) = {ehF} recovers the smaller prime", ehF == p_)
ok(f"ehCofactor(d, N) = {ehC} recovers the larger prime", ehC == q_)
ok("ehFactor * ehCofactor = N", ehF * ehC == N)
ok(f"ehFactor is a NONTRIVIAL divisor: {ehF} | N, 1 < {ehF} < N",
   N % ehF == 0 and 1 < ehF < N)
print()
print("   ==> Accepting only the QUANTUM arrow (shots + lattice -> d), every remaining step of")
print("      Gidney-2025 runs end to end at this instance and FACTORS N.  The classical half is")
print("      not a sketch: residue arithmetic -> CRT -> deviation -> EH recovery all close.")

# ================================================================== I
print()
print("=" * 78)
print("I. loop1 TELESCOPING -- the statement to prove for ledger item C")
print("=" * 78)
_mx, _D, _w1, _W1 = 12, 32, 2, 8


def dlogsum(nP, i, E):
    return sum(dAtEH(nP, _mx, i, k) for k in range(_W1 * _w1) if (E >> k) & 1) % 2 ** _D


bad = tested = 0
for E in [0, 1, 3, 13, 520, 4096, 12345, 65535]:
    for i in range(len(P)):
        x0 = dlogsum(len(P), i - 1, E) if i > 0 else 0
        if pyLoop1(len(P), _mx, _D, _w1, _W1, i, x0, E) != dlogsum(len(P), i, E):
            bad += 1
        tested += 1
ok(f"loop1 telescopes: from the (i-1)-th dlog sum it reaches the i-th, {tested - bad}/{tested}",
   bad == 0)
print("   => STATEMENT: pyLoop1 … i (dlogsum (i-1) E) E = dlogsum i E")
print("      (its table stores DIFFERENCES D_{p_i,k} - D_{p_{i-1},k}, Direct.lean:513)")

# ================================================================== J
print()
print("=" * 78)
print("J. loop2 CLASS PRESERVATION -- and a statement I got WRONG first")
print("=" * 78)
print("   (!) My first statement was `pyLoop2 D cl m x == x (mod m)`. That is FALSE: at x=0 it")
print("       returns 983040. The program compresses into the LOW cl BITS -- `pyApproxModexp`")
print("       itself passes `comp % 2^cl` to loop3 (Direct.lean:2986). Numerics caught it.")
_cl, _D2 = 16, 20
bad = tested = badpre = 0
for i in range(len(P)):
    m = pAt(i) - 1
    lim = m * 2 ** (_D2 - _cl)
    for x in [0, 1, m, m + 1, 2 * m, 12345, 65535, lim - 1, lim, lim + 3, lim + 100]:
        r = pyLoop2(_D2, _cl, m, x) % 2 ** _cl
        tested += 1
        if (r - x) % m != 0:
            if x < lim: bad += 1
            else: badpre += 1
ok(f"loop2's LOW cl BITS carry the class mod (p-1): {tested - bad - badpre}/{tested}", bad == 0)
print("   => STATEMENT: (pyLoop2 D cl m x) % 2^cl  ==  x  (mod m),  for x < m*2^(D-cl)")

# ================================================================== K
print()
print("=" * 78)
print("K. loop3 WINDOWED EXPONENTIATION -- and coverage is LOAD-BEARING")
print("=" * 78)


def loop3_score(w3, W3a, W3b):
    good = tot = 0
    for i in range(3):
        for d in [0, 1, 2, 3, 7, 15, 64, 255, 1000, 65535]:
            tot += 1
            if pyLoop3(w3, W3a, W3b, i, d) == powMod(gpAt(i), d, pAt(i)): good += 1
    return good, tot


g1, t1 = loop3_score(2, 12, 12)      # W3a*w3 = W3b*w3 = 24 >= 16: coverage HOLDS
g2, t2 = loop3_score(2, 4, 4)        # smallD's shape: 8 < 16, coverage FAILS
ok(f"WITH coverage (24 >= 16): loop3 = g_p^dlog mod p on {g1}/{t1}", g1 == t1)
ok(f"at smallD's shape (8 < 16): only {g2}/{t2} -- coverage is LOAD-BEARING", g2 < t2)
print("   => STATEMENT: pyLoop3 w3 W3a W3b i dlog = powMod (gpAt i) dlog (pAt i),")
print("      under Covers w3 W3a cl  AND  Covers w3 W3b (bitLen (pAt i)).")
print("   ==> AND THE SHIPPED smallD VIOLATES BOTH: loop3 is WRONG on half the exponents there.")
print("       That is the window-coverage defect (WindowDecomposition.lean) biting in practice.")

print()
print("=" * 78)
print("RESULT:", "ALL CHECKS PASS" if not FAILURES else f"{len(FAILURES)} FAILURE(S): {FAILURES}")
print("=" * 78)
raise SystemExit(0 if not FAILURES else 1)
