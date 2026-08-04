#!/usr/bin/env python3
"""
Is  instantiate genv aenv fuel env (c.substE sigma)
  = instantiate genv aenv fuel (sigmaEval sigma env ++ env) c   ?

This is the ONE missing lemma blocking `lookupPPBody_reads_logical_table` from being quoted at a
real call site (`instantiate`'s `.call` arm produces the LEFT shape; the lift is stated on the
RIGHT).  Before writing it in Lean, find out whether it is even TRUE, and under exactly what side
condition.

Faithful models of GateLang.lean:
  GExpr.subst / GPred.subst / Circ.substE   :373-394   (note the loop-binder FILTER at :390)
  Circ.instantiate                          :1164-1205
"""

# ───────────────────────── GExpr ─────────────────────────
def V(s): return ('var', s)
def L(n): return ('lit', n)
def Add(a, b): return ('add', a, b)
def Mul(a, b): return ('mul', a, b)
def Pow(a, b): return ('pow', a, b)
def Idx(n, i): return ('idx', n, i)

BIN = {'add': lambda x, y: x + y, 'sub': lambda x, y: max(0, x - y),
       'mul': lambda x, y: x * y, 'div': lambda x, y: x // y if y else 0,
       'pow': lambda x, y: x ** y, 'mod': lambda x, y: x % y if y else 0}


def eval_e(e, env, aenv):
    t = e[0]
    if t == 'var':
        for (k, v) in env:                      # List.find? = FIRST match
            if k == e[1]:
                return v
        return 0
    if t == 'lit':
        return e[1]
    if t == 'idx':
        for (k, f) in aenv:
            if k == e[1]:
                return f(eval_e(e[2], env, aenv))
        return 0
    return BIN[t](eval_e(e[1], env, aenv), eval_e(e[2], env, aenv))


def subst_e(e, sig):
    t = e[0]
    if t == 'var':
        for (k, v) in sig:
            if k == e[1]:
                return v
        return e
    if t == 'lit':
        return e
    if t == 'idx':
        return ('idx', e[1], subst_e(e[2], sig))
    return (t, subst_e(e[1], sig), subst_e(e[2], sig))


# ───────────────────────── GPred ─────────────────────────
def TestBit(c, n): return ('testBit', c, n)


def eval_p(p, env, aenv):
    if p[0] == 'testBit':
        return bool((eval_e(p[1], env, aenv) >> eval_e(p[2], env, aenv)) & 1)
    if p[0] == 'isZero':
        return eval_e(p[1], env, aenv) == 0
    return eval_e(p[1], env, aenv) != 0


def subst_p(p, sig):
    if p[0] == 'testBit':
        return ('testBit', subst_e(p[1], sig), subst_e(p[2], sig))
    return (p[0], subst_e(p[1], sig))


# ───────────────────────── Circ ─────────────────────────
SKIP = ('skip',)
def X(q): return ('X', q)
def CX(a, b): return ('CX', a, b)
def CCX(a, b, c): return ('CCX', a, b, c)
def H(q): return ('H', q)
def Meas(q, c): return ('measure', q, c)
def Cif(c, b): return ('cif', c, b)
def CZ(a, b): return ('ctrl', a, ('Rz', b, L(0)))
def Call(n, args): return ('call', n, tuple(args))
def Seq(*cs):
    r = cs[-1]
    for c in reversed(cs[:-1]):
        r = ('seq', c, r)
    return r
def Ite(p, a, b): return ('ite', p, a, b)
def ForRange(v, lo, hi, b): return ('forRange', v, lo, hi, b)
def ForRangeDown(v, hi, b): return ('forRangeDown', v, hi, b)


def substE(c, sig):
    t = c[0]
    if t == 'skip':
        return c
    if t in ('X', 'H'):
        return (t, subst_e(c[1], sig))
    if t in ('CX', 'Rz', 'measure'):
        return (t, subst_e(c[1], sig), subst_e(c[2], sig))
    if t == 'CCX':
        return (t, subst_e(c[1], sig), subst_e(c[2], sig), subst_e(c[3], sig))
    if t in ('cif', 'ctrl', 'embed'):
        return (t, subst_e(c[1], sig), substE(c[2], sig))
    if t == 'seq':
        return (t, substE(c[1], sig), substE(c[2], sig))
    if t == 'ite':
        return (t, subst_p(c[1], sig), substE(c[2], sig), substE(c[3], sig))
    if t in ('prim', 'call'):
        return (t, c[1], tuple(subst_e(a, sig) for a in c[2]))
    if t == 'inv':
        return (t, substE(c[1], sig))
    if t in ('forRange', 'forRangeH'):
        s2 = [p for p in sig if p[0] != c[1]]            # ← the BINDER FILTER (:390)
        return (t, c[1], subst_e(c[2], sig), subst_e(c[3], sig), substE(c[4], s2))
    if t == 'forRangeDown':
        s2 = [p for p in sig if p[0] != c[1]]
        return (t, c[1], subst_e(c[2], sig), substE(c[3], s2))
    raise ValueError(t)


def find(genv, n):
    for g in genv:
        if g['name'] == n:
            return g
    return None


def inst(genv, aenv, fuel, env, c):
    if fuel == 0:
        return c
    f = fuel - 1
    t = c[0]
    if t == 'call':
        g = find(genv, c[1])
        if g is None:
            return c
        args = [L(eval_e(a, env, aenv)) for a in c[2]]
        return inst(genv, aenv, f, env, substE(g['body'], list(zip(g['params'], args))))
    if t == 'prim':
        return (t, c[1], tuple(L(eval_e(a, env, aenv)) for a in c[2]))
    if t == 'ite':
        return inst(genv, aenv, f, env, c[2] if eval_p(c[1], env, aenv) else c[3])
    if t == 'seq':
        return ('seq', inst(genv, aenv, f, env, c[1]), inst(genv, aenv, f, env, c[2]))
    if t in ('cif', 'ctrl', 'embed'):
        return (t, L(eval_e(c[1], env, aenv)), inst(genv, aenv, f, env, c[2]))
    if t in ('forRange', 'forRangeH'):
        lo, hi = eval_e(c[2], env, aenv), eval_e(c[3], env, aenv)
        cells = [inst(genv, aenv, f, [(c[1], lo + k)] + env, c[4]) for k in range(max(0, hi - lo))]
        if t == 'forRange':
            r = SKIP
            for cell in cells:
                r = ('seq', r, cell)
        else:
            r = SKIP
            for cell in reversed(cells):
                r = ('seq', cell, r)
        return r
    if t == 'forRangeDown':
        hi = eval_e(c[2], env, aenv)
        r = SKIP
        for k in reversed(range(hi)):
            r = ('seq', r, inst(genv, aenv, f, [(c[1], k)] + env, c[3]))
        return r
    if t in ('X', 'H'):
        return (t, L(eval_e(c[1], env, aenv)))
    if t in ('CX', 'Rz', 'measure'):
        return (t, L(eval_e(c[1], env, aenv)), L(eval_e(c[2], env, aenv)))
    if t == 'CCX':
        return (t, L(eval_e(c[1], env, aenv)), L(eval_e(c[2], env, aenv)), L(eval_e(c[3], env, aenv)))
    if t == 'skip':
        return c
    raise ValueError(t)


# ─────────────────── the FROZEN gadget bodies ───────────────────
# GidneyPrograms.lean:399-410
ppBody = Seq(
    X(V("ppBase")),
    CX(V("addrBase"), Add(V("ppBase"), L(1))),
    ForRange("i", L(1), V("k"), Seq(
        CX(Add(V("addrBase"), V("i")), Add(V("ppBase"), Pow(L(2), V("i")))),
        ForRange("S", L(1), Pow(L(2), V("i")),
                 CCX(Add(V("ppBase"), V("S")), Add(V("addrBase"), V("i")),
                     Add(Add(V("ppBase"), V("S")), Pow(L(2), V("i"))))))))

# Bodies.lean:51-72
relBody = Seq(
    ForRangeDown("i", V("k"),
                 ForRange("S", L(1), Pow(L(2), V("i")), Seq(
                     H(Add(Add(V("ppBase"), V("S")), Pow(L(2), V("i")))),
                     Meas(Add(Add(V("ppBase"), V("S")), Pow(L(2), V("i"))),
                          Add(Add(V("ppBase"), V("S")), Pow(L(2), V("i")))),
                     Cif(Add(Add(V("ppBase"), V("S")), Pow(L(2), V("i"))),
                         Seq(CZ(Add(V("ppBase"), V("S")), Add(V("addrBase"), V("i"))),
                             X(Add(Add(V("ppBase"), V("S")), Pow(L(2), V("i"))))))))),
    ForRange("i", L(0), V("k"),
             CX(Add(V("addrBase"), V("i")), Add(V("ppBase"), Pow(L(2), V("i"))))),
    X(V("ppBase")))

# Gidney2025Vocab.lean:32-47
lookupPPBody = Seq(
    Call("powerProduct", [V("a"), V("addrBase"), V("ppBase")]),
    ForRange("S", L(0), Pow(L(2), V("a")),
             ForRange("jOut", L(0), V("W"),
                      Ite(TestBit(Idx("Tanf", Add(V("tOff"), V("S"))), V("jOut")),
                          CX(Add(V("ppBase"), V("S")),
                             Add(V("posBase"), Mul(V("posStride"), V("jOut")))),
                          SKIP))),
    Call("powerProductRelease", [V("a"), V("addrBase"), V("ppBase")]))

LPP_PARAMS = ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff"]
GENV = [{'name': "powerProduct", 'params': ["k", "addrBase", "ppBase"], 'body': ppBody},
        {'name': "powerProductRelease", 'params': ["k", "addrBase", "ppBase"], 'body': relBody},
        {'name': "lookupPP", 'params': LPP_PARAMS, 'body': lookupPPBody}]


def check(genv, aenv, fuel, body, params, vals, env_outer=()):
    """LHS = instantiate(substE body sigma)  vs  RHS = instantiate at the extended env."""
    sig = list(zip(params, [L(v) for v in vals]))
    lhs = inst(genv, aenv, fuel, list(env_outer), substE(body, sig))
    rhs = inst(genv, aenv, fuel, list(zip(params, vals)) + list(env_outer), body)
    return lhs == rhs, lhs, rhs


def gates(c):
    if c[0] == 'seq':
        return gates(c[1]) + gates(c[2])
    return [] if c[0] == 'skip' else [c]


# ═══════════════════════ EXPERIMENTS ═══════════════════════
print("=" * 74)
print("E1  the commutation, on the FROZEN lookupPP body")
print("=" * 74)
import itertools, random
tbl = lambda z: (z * 2654435761) % 251
aenv = [("Tanf", tbl)]
ok = bad = 0
for a in (1, 2, 3):
    for W in (1, 2, 3):
        for (addrB, ppB, posB, posS, tOff) in itertools.product((0, 5), (16,), (40, 100), (1, 3), (0, 4)):
            same, lhs, rhs = check(GENV, aenv, 12, lookupPPBody, LPP_PARAMS,
                                   [a, W, addrB, ppB, posB, posS, tOff])
            ok, bad = (ok + 1, bad) if same else (ok, bad + 1)
            if not same:
                print(f"  MISMATCH a={a} W={W} addrB={addrB} ppB={ppB} posB={posB} "
                      f"posS={posS} tOff={tOff}")
print(f"  agree {ok}/{ok + bad}   (emitted circuits compared STRUCTURALLY, not just by wire count)")
_, ex, _ = check(GENV, aenv, 12, lookupPPBody, LPP_PARAMS, [2, 2, 0, 16, 40, 3, 0])
print(f"  sanity: a=2,W=2 emits {len(gates(ex))} gates (non-trivial: cascade+pp+release)")

print()
print("=" * 74)
print("E2  is it TRUE IN GENERAL?  adversarial shapes")
print("=" * 74)

# (a) a parameter whose NAME COLLIDES with a loop binder
collide = ForRange("i", L(0), L(3), X(V("i")))
same, lhs, rhs = check(GENV, [], 6, collide, ["i"], [7])
print(f"  (a) param name == loop binder  'i'      : {'AGREE' if same else 'DIVERGE'}")

# (b) a CALLEE with a FREE variable that also appears in sigma
genv_free = GENV + [{'name': "leaky", 'params': ["k"],
                     'body': X(Add(V("k"), V("ppBase")))}]   # ppBase is NOT a param of `leaky`
caller = Call("leaky", [V("a")])
same_b, lhs_b, rhs_b = check(genv_free, [], 6, caller, ["a", "ppBase"], [1, 16])
print(f"  (b) callee free var shadowed by sigma   : {'AGREE' if same_b else 'DIVERGE'}")
print(f"        substE route emits {lhs_b}")
print(f"        env    route emits {rhs_b}")

# (c) the same, but the callee is WELL-SCOPED (free var is one of its params)
genv_ws = GENV + [{'name': "clean", 'params': ["k", "ppBase"],
                   'body': X(Add(V("k"), V("ppBase")))}]
caller_c = Call("clean", [V("a"), V("ppBase")])
same_c, _, _ = check(genv_ws, [], 6, caller_c, ["a", "ppBase"], [1, 16])
print(f"  (c) callee well-scoped                  : {'AGREE' if same_c else 'DIVERGE'}")

print()
print("=" * 74)
print("E3  do the FROZEN gadgets satisfy the side condition E2(b) needs?")
print("=" * 74)


def free_vars(c, bound=()):
    t = c[0]

    def fe(e, bnd):
        if e[0] == 'var':
            return set() if e[1] in bnd else {e[1]}
        if e[0] == 'lit':
            return set()
        if e[0] == 'idx':
            return fe(e[2], bnd)
        return fe(e[1], bnd) | fe(e[2], bnd)

    def fp(p, bnd):
        return fe(p[1], bnd) | (fe(p[2], bnd) if p[0] == 'testBit' else set())

    if t == 'skip':
        return set()
    if t in ('X', 'H'):
        return fe(c[1], bound)
    if t in ('CX', 'Rz', 'measure'):
        return fe(c[1], bound) | fe(c[2], bound)
    if t == 'CCX':
        return fe(c[1], bound) | fe(c[2], bound) | fe(c[3], bound)
    if t in ('cif', 'ctrl', 'embed'):
        return fe(c[1], bound) | free_vars(c[2], bound)
    if t == 'seq':
        return free_vars(c[1], bound) | free_vars(c[2], bound)
    if t == 'ite':
        return fp(c[1], bound) | free_vars(c[2], bound) | free_vars(c[3], bound)
    if t in ('prim', 'call'):
        return set().union(*[fe(a, bound) for a in c[2]]) if c[2] else set()
    if t == 'inv':
        return free_vars(c[1], bound)
    if t in ('forRange', 'forRangeH'):
        return fe(c[2], bound) | fe(c[3], bound) | free_vars(c[4], tuple(bound) + (c[1],))
    if t == 'forRangeDown':
        return fe(c[2], bound) | free_vars(c[3], tuple(bound) + (c[1],))
    raise ValueError(t)


allok = True
for g in GENV:
    fv = free_vars(g['body'])
    extra = fv - set(g['params'])
    allok &= not extra
    print(f"  {g['name']:22s} free={sorted(fv)}  outside params: {sorted(extra) or 'NONE'}")
print(f"  => every frozen gadget in lookupPP's closure is WELL-SCOPED: {allok}")

print()
print("=" * 74)
print("E4  random stress, incl. nested calls and a table that varies")
print("=" * 74)
random.seed(11)
ok = bad = 0
for _ in range(400):
    a = random.randint(1, 3)
    W = random.randint(1, 4)
    vals = [a, W, random.randint(0, 9), random.randint(20, 30),
            random.randint(50, 70), random.choice([1, 2, 3]), random.randint(0, 8)]
    t2 = lambda z, s=random.randint(1, 9999): (z * s + 17) % 4096
    same, _, _ = check(GENV, [("Tanf", t2)], 12, lookupPPBody, LPP_PARAMS, vals)
    ok, bad = (ok + 1, bad) if same else (ok, bad + 1)
print(f"  agree {ok}/{ok + bad}")

print()
print("=" * 74)
print("E5  fuel sensitivity — does the equality hold at EVERY fuel?")
print("=" * 74)
for fuel in range(0, 13):
    same, lhs, _ = check(GENV, aenv, fuel, lookupPPBody, LPP_PARAMS, [2, 2, 0, 16, 40, 3, 0])
    print(f"  fuel={fuel:2d}  agree={same}  emitted gates={len(gates(lhs))}")
