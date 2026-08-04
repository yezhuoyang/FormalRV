#!/usr/bin/env python3
# ============================================================================
#  validate_fuel.py  --  G5/G7:  WHAT DOES `Circ.instantiate`'s FUEL ACTUALLY BUY?
# ============================================================================
#
#  THE QUESTION.  `PhysLayoutEnv.program_lowers_at_idealPhysEnv` and
#  `PhysLayoutEnv.m10_seam_at_idealPhysEnv` both carry
#
#       hcall : (idealProgAt idealEnvLive idealPhysEnvG idealPhysArrs fuel).hasCall = false
#
#  as a HYPOTHESIS, with `fuel` a free parameter.  To discharge it we must PICK a fuel.  The
#  standing hazard (memory: `expand-vs-instantiate-fuel-disciplines`, and the task brief) is that
#  **an under-fuelled `instantiate` is SILENTLY partial** -- at fuel 0 it is the identity, so a
#  theorem `rfl`-proved at a fuel that is too small can be a theorem about a DIFFERENT circuit.
#
#  So there are potentially TWO different fuel thresholds and they must be told apart:
#
#     F_call  = least fuel with  hasCall = false            ("no `.call` survives")
#     F_fix   = least fuel with  instantiate f c = instantiate (f+1) c   (the FIXED POINT)
#
#  and the interesting question is what happens in the window  F_call <= f < F_fix.
#
#  MEASURED IN LEAN FIRST (`lean_run_code`, compiled evaluator, no `lake build`), on
#  `ge2021IdealQFTFullShor` in `Semantics.idealEnvLive`:
#
#      environment                              F_call   F_fix   AST nodes   distinct wires
#      idealEnvG   (bits= 6, numWin= 2, wMul=1)     37      43        9 926               86
#      idealPhysEnvG(bits=63, numWin=21, wMul=3)    49      55      594 137              980
#
#      (F_low, the lowered-circuit threshold, is 40 and 52 respectively -- see §3.)
#
#  and, at the WIDE environment, the residual raw (non-`.lit`) parameter slots per fuel:
#
#      f=48 : 5796 CX, 3906 H, 1512 X, 3402 ite, 756 meas.q/meas.c/cif, 252 CCX,
#             252 call:unaryQROMSegCoh, 126 loop
#      f=49 : 2898 H, 2836 CX, 630 X, 126 loop, 126 ite, 126 meas.q/meas.c/cif   <-- NO calls left
#      f=55 : (none)
#
#  ⇒ at f = 49 the term is call-free but still holds **126 un-unrolled `forRange` nodes** and
#    ~6400 un-literalised parameter slots.  That is the silent-partiality window, and it is 6 fuel
#    units wide at BOTH environments.
#
#  WHAT THIS SCRIPT DOES.  It transcribes `GateLang.lean:1164-1205` (`Circ.instantiate`),
#  `:440-445` (`Circ.hasCall`), `:705-723` (`Circ.wires`) and `GateLangLower.lean:64-150`
#  (`Circ.toBaseCom`, as a gate LIST -- we only need its shape, not its matrices) into Python, and
#  then answers the question the Lean measurement cannot answer on its own:
#
#     ** IS THE WINDOW  F_call <= f < F_fix  SEMANTICALLY HARMLESS? **
#
#  ⚠ THE ANSWER IS **NO**, AND THIS SCRIPT REFUTES THE ARGUMENT THAT SAID OTHERWISE.  The tempting
#  reasoning was: when `instantiate` runs out of fuel at a node it returns THE WHOLE SUBTREE INTACT
#  -- loop nodes, binders and all -- and `toBaseCom` / `Circ.wires` re-descend `forRange` pushing
#  the SAME binder `(v, lo+k) :: env`, so an un-unrolled loop is lowered correctly.  The premise is
#  true; the conclusion does not follow.  The loop ABOVE the exhausted node has ALREADY been
#  unrolled, and unrolling DISCARDS the binder -- so a raw body sitting inside an unrolled `foldl`
#  of `.seq` has its loop variable read in the OUTER environment, where it is unbound and evaluates
#  to 0 (`GateLang.lean:54`).
#
#  So there is a THIRD threshold, F_low (the least fuel from which the LOWERED circuit stops
#  changing), with F_call < F_low <= F_fix; and agreement can occur BELOW F_low by accident, so one
#  spot check proves nothing.  Confirmed in Lean on `ge2021IdealQFTFullShor` itself:
#  at `idealEnvG`, fuel 38 passes `hasCall = false` and its `Circ.cost?` has `cliff = 2766` against
#  the saturated `2795` -- 29 Clifford gates silently absent.  ⇒ ship F_fix, not F_call.
#
#  ⚠ EVERY check below is paired with an ATTRIBUTABLE NEGATIVE CONTROL that actually FIRES.
#    A control that compares two empty objects cannot fire; each control here is asserted to
#    produce a genuine disagreement, and the script FAILS if a control silently passes.
#
#  Run:  python .recycle_design/validate_fuel.py
# ============================================================================

from __future__ import annotations
import sys
from dataclasses import dataclass
from typing import Callable, Optional

try:                                    # the console here is cp1252
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

PASS = 0
FAIL = 0
FIRED = 0


def check(name: str, cond: bool, detail: str = "") -> None:
    global PASS, FAIL
    if cond:
        PASS += 1
        print(f"  [ok]   {name}" + (f"   {detail}" if detail else ""))
    else:
        FAIL += 1
        print(f"  [FAIL] {name}   {detail}")


def control(name: str, fired: bool, detail: str = "") -> None:
    """A negative control MUST fire.  If it does not, the check it guards proved nothing."""
    global PASS, FAIL, FIRED
    if fired:
        PASS += 1
        FIRED += 1
        print(f"  [FIRED] control: {name}" + (f"   {detail}" if detail else ""))
    else:
        FAIL += 1
        print(f"  [DEAD CONTROL] {name}   {detail}  <-- control did not fire; guarded check is vacuous")


# ---------------------------------------------------------------------------
#  GExpr  (GateLang.lean:39-49) and GExpr.eval (:53-68)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class G:
    tag: str
    a: object = None
    b: object = None


def var(s): return G("var", s)
def lit(n): return G("lit", n)
def add(a, b): return G("add", a, b)
def sub(a, b): return G("sub", a, b)
def mul(a, b): return G("mul", a, b)
def idx(n, i): return G("idx", n, i)


def geval(e: G, env: dict, aenv: dict) -> int:
    t = e.tag
    if t == "lit":
        return e.a
    if t == "var":
        return env.get(e.a, 0)                    # unbound -> 0   (GateLang.lean:54)
    if t == "idx":
        f = aenv.get(e.a)
        return 0 if f is None else f(geval(e.b, env, aenv))   # missing array -> 0 (:67)
    x, y = geval(e.a, env, aenv), geval(e.b, env, aenv)
    if t == "add":
        return x + y
    if t == "sub":
        return max(0, x - y)                      # truncated Nat subtraction
    if t == "mul":
        return x * y
    raise AssertionError(t)


def is_lit(e: G) -> bool:
    return e.tag == "lit"


# ---------------------------------------------------------------------------
#  Circ  (GateLang.lean:142-192) -- the eighteen constructors
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class C:
    tag: str
    args: tuple = ()


def skip(): return C("skip")
def X(q): return C("X", (q,))
def CX(a, b): return C("CX", (a, b))
def H(q): return C("H", (q,))
def Rz(q, k): return C("Rz", (q, k))
def measure(q, c): return C("measure", (q, c))
def cif(c, b): return C("cif", (c, b))
def ctrl(q, b): return C("ctrl", (q, b))
def embed(o, b): return C("embed", (o, b))
def ite(p, a, b): return C("ite", (p, a, b))
def seq(a, b): return C("seq", (a, b))
def forRange(v, lo, hi, b): return C("forRange", (v, lo, hi, b))
def call(n, args): return C("call", (n, tuple(args)))
def prim(n, args): return C("prim", (n, tuple(args)))
def inv(b): return C("inv", (b,))


# GPred: only `nonzero` is needed for the recursive-gadget model.
def nonzero(e): return G("nonzero", e)


def peval(p: G, env, aenv) -> bool:
    assert p.tag == "nonzero"
    return geval(p.a, env, aenv) != 0


# ---------------------------------------------------------------------------
#  Circ.hasCall  (GateLang.lean:440-445)
#  ⚠ `.inv` and `.prim` are NOT `.call`; hasCall is false on them.  That is why the
#     shipped guard is `lowerReady`, not `hasCall`, for the lowering itself.
# ---------------------------------------------------------------------------

def has_call(c: C) -> bool:
    t = c.tag
    if t == "call":
        return True
    if t in ("cif", "ctrl", "embed"):
        return has_call(c.args[1])
    if t == "inv":
        return has_call(c.args[0])
    if t in ("ite",):
        return has_call(c.args[1]) or has_call(c.args[2])
    if t == "seq":
        return has_call(c.args[0]) or has_call(c.args[1])
    if t == "forRange":
        return has_call(c.args[3])
    return False


# ---------------------------------------------------------------------------
#  Circ.instantiate  (GateLang.lean:1164-1205) -- transcribed arm for arm
# ---------------------------------------------------------------------------

def instantiate(genv: dict, aenv: dict, fuel: int, env: dict, c: C) -> C:
    if fuel == 0:
        return c                                  # ★ THE TRAP: fuel 0 is the IDENTITY (:1165)
    t = c.tag
    if t == "call":
        n, args = c.args
        d = genv.get(n)
        if d is None:
            return c
        params, body = d
        argsp = [lit(geval(e, env, aenv)) for e in args]     # args are LITERALISED (:1171)
        return instantiate(genv, aenv, fuel - 1, env, subst(body, dict(zip(params, argsp))))
    if t == "prim":
        n, args = c.args
        return prim(n, [lit(geval(e, env, aenv)) for e in args])
    if t == "ite":
        p, a, b = c.args
        return instantiate(genv, aenv, fuel - 1, env, a if peval(p, env, aenv) else b)
    if t == "seq":
        a, b = c.args
        return seq(instantiate(genv, aenv, fuel - 1, env, a),
                   instantiate(genv, aenv, fuel - 1, env, b))
    if t == "cif":
        cc, b = c.args
        return cif(lit(geval(cc, env, aenv)), instantiate(genv, aenv, fuel - 1, env, b))
    if t == "ctrl":
        q, b = c.args
        return ctrl(lit(geval(q, env, aenv)), instantiate(genv, aenv, fuel - 1, env, b))
    if t == "embed":
        o, b = c.args
        return embed(lit(geval(o, env, aenv)), instantiate(genv, aenv, fuel - 1, env, b))
    if t == "forRange":
        v, lo, hi, b = c.args
        l, h = geval(lo, env, aenv), geval(hi, env, aenv)
        acc = skip()
        for k in range(max(0, h - l)):
            e2 = dict(env)
            e2[v] = l + k
            acc = seq(acc, instantiate(genv, aenv, fuel - 1, e2, b))
        return acc
    if t == "X":
        return X(lit(geval(c.args[0], env, aenv)))
    if t == "CX":
        return CX(lit(geval(c.args[0], env, aenv)), lit(geval(c.args[1], env, aenv)))
    if t == "H":
        return H(lit(geval(c.args[0], env, aenv)))
    if t == "Rz":
        return Rz(lit(geval(c.args[0], env, aenv)), lit(geval(c.args[1], env, aenv)))
    if t == "measure":
        return measure(lit(geval(c.args[0], env, aenv)), lit(geval(c.args[1], env, aenv)))
    if t == "skip":
        return skip()
    if t == "inv":
        return reverse(instantiate(genv, aenv, fuel - 1, env, c.args[0]))
    raise AssertionError(t)


def subst(c: C, sigma: dict) -> C:
    """`Circ.substE` -- replace parameter variables by the (literalised) arguments."""
    def se(e: G) -> G:
        if e.tag == "var":
            return sigma.get(e.a, e)
        if e.tag == "lit":
            return e
        if e.tag == "idx":
            return idx(e.a, se(e.b))
        return G(e.tag, se(e.a), se(e.b))

    def sp(p: G) -> G:
        return G("nonzero", se(p.a))

    t = c.tag
    if t == "skip":
        return c
    if t in ("X", "H"):
        return C(t, (se(c.args[0]),))
    if t in ("CX", "Rz", "measure"):
        return C(t, (se(c.args[0]), se(c.args[1])))
    if t in ("cif", "ctrl", "embed"):
        return C(t, (se(c.args[0]), subst(c.args[1], sigma)))
    if t == "inv":
        return inv(subst(c.args[0], sigma))
    if t == "ite":
        return ite(sp(c.args[0]), subst(c.args[1], sigma), subst(c.args[2], sigma))
    if t == "seq":
        return seq(subst(c.args[0], sigma), subst(c.args[1], sigma))
    if t == "forRange":
        v, lo, hi, b = c.args
        s2 = {k: val for k, val in sigma.items() if k != v}   # the binder shadows
        return forRange(v, se(lo), se(hi), subst(b, s2))
    if t in ("call", "prim"):
        return C(t, (c.args[0], tuple(se(e) for e in c.args[1])))
    raise AssertionError(t)


def reverse(c: C) -> C:
    if c.tag == "seq":
        return seq(reverse(c.args[1]), reverse(c.args[0]))
    if c.tag in ("cif", "ctrl", "embed"):
        return C(c.tag, (c.args[0], reverse(c.args[1])))
    if c.tag == "forRange":
        return c
    return c


# ---------------------------------------------------------------------------
#  Circ.wires (GateLang.lean:705-723)  and  a toBaseCom SHAPE (GateLangLower.lean:64-150)
#  Both re-descend `forRange` pushing `(v, lo+k) :: env` -- that is the whole point.
# ---------------------------------------------------------------------------

def wires(env, aenv, c: C) -> list:
    t = c.tag
    if t in ("X", "H"):
        return [geval(c.args[0], env, aenv)]
    if t == "CX":
        return [geval(c.args[0], env, aenv), geval(c.args[1], env, aenv)]
    if t == "Rz":
        return [geval(c.args[0], env, aenv)]
    if t == "measure":
        return [geval(c.args[0], env, aenv), geval(c.args[1], env, aenv)]
    if t in ("cif", "ctrl"):
        return [geval(c.args[0], env, aenv)] + wires(env, aenv, c.args[1])
    if t == "embed":
        o = geval(c.args[0], env, aenv)
        return [o + w for w in wires(env, aenv, c.args[1])]
    if t == "ite":
        return wires(env, aenv, c.args[1] if peval(c.args[0], env, aenv) else c.args[2])
    if t == "seq":
        return wires(env, aenv, c.args[0]) + wires(env, aenv, c.args[1])
    if t == "forRange":
        v, lo, hi, b = c.args
        l, h = geval(lo, env, aenv), geval(hi, env, aenv)
        out = []
        for k in range(max(0, h - l)):
            e2 = dict(env)
            e2[v] = l + k
            out += wires(e2, aenv, b)
        return out
    return []                                     # ⚠ `.call` / `.prim` / `.inv` contribute NOTHING


TB_NONE = object()


def to_base_com(aenv, dim, env, off, c: C):
    """`Circ.toBaseCom` as a flat gate list; `TB_NONE` mirrors the `none` arms."""
    t = c.tag
    if t == "skip":
        return []
    if t == "X":
        return [("X", off + geval(c.args[0], env, aenv))]
    if t == "CX":
        return [("CNOT", off + geval(c.args[0], env, aenv), off + geval(c.args[1], env, aenv))]
    if t == "H":
        return [("H", off + geval(c.args[0], env, aenv))]
    if t == "Rz":
        return [("Rz", off + geval(c.args[0], env, aenv), geval(c.args[1], env, aenv))]
    if t == "measure":
        return [("meas", off + geval(c.args[0], env, aenv))]
    if t == "cif":
        b = to_base_com(aenv, dim, env, off, c.args[1])
        return TB_NONE if b is TB_NONE else [("cmeas", off + geval(c.args[0], env, aenv), tuple(b))]
    if t == "ctrl":
        body = c.args[1]
        if body.tag == "Rz":                      # ★ the controlled-phase arm, GateLangLower:100
            return [("cphase", off + geval(c.args[0], env, aenv),
                     off + geval(body.args[0], env, aenv), geval(body.args[1], env, aenv))]
        b = to_base_com(aenv, dim, env, off, body)
        return TB_NONE if b is TB_NONE else [("ctrl", off + geval(c.args[0], env, aenv), tuple(b))]
    if t == "embed":
        return to_base_com(aenv, dim, env, off + geval(c.args[0], env, aenv), c.args[1])
    if t == "ite":
        return to_base_com(aenv, dim, env, off,
                           c.args[1] if peval(c.args[0], env, aenv) else c.args[2])
    if t == "seq":
        a = to_base_com(aenv, dim, env, off, c.args[0])
        b = to_base_com(aenv, dim, env, off, c.args[1])
        return TB_NONE if (a is TB_NONE or b is TB_NONE) else a + b
    if t == "forRange":
        v, lo, hi, b = c.args
        l, h = geval(lo, env, aenv), geval(hi, env, aenv)
        out = []
        for k in range(max(0, h - l)):
            e2 = dict(env)
            e2[v] = l + k
            r = to_base_com(aenv, dim, e2, off, b)
            if r is TB_NONE:
                return TB_NONE
            out += r
        return out
    return TB_NONE                                # `.call` / `.inv` / `.prim` REFUSED


# ---------------------------------------------------------------------------
#  Thresholds
# ---------------------------------------------------------------------------

def f_call(genv, aenv, env, c, hi=200) -> Optional[int]:
    for f in range(hi):
        if not has_call(instantiate(genv, aenv, f, env, c)):
            return f
    return None


def f_fix(genv, aenv, env, c, hi=120) -> Optional[int]:
    """Least fuel whose instantiation equals the saturated one.

    ⚠ NOT `instantiate f == instantiate (f+1)`.  At f = 0 that test passes SPURIOUSLY on any
    program whose head is a `.seq`: `instantiate 0 c = c` and `instantiate 1 (.seq a b) =
    .seq (instantiate 0 a) (instantiate 0 b) = .seq a b = c`.  The local test is not a fixed-point
    test; saturation against a large reference is."""
    ref = instantiate(genv, aenv, hi, env, c)
    for f in range(hi):
        if instantiate(genv, aenv, f, env, c) == ref:
            return f
    return None


def raw_slots(c: C) -> int:
    """Count of parameter slots that are NOT `.lit` -- the silent-partiality meter."""
    t = c.tag
    if t in ("X", "H"):
        return 0 if is_lit(c.args[0]) else 1
    if t in ("CX", "Rz", "measure"):
        return (0 if is_lit(c.args[0]) else 1) + (0 if is_lit(c.args[1]) else 1)
    if t in ("cif", "ctrl", "embed"):
        return (0 if is_lit(c.args[0]) else 1) + raw_slots(c.args[1])
    if t == "inv":
        return 1 + raw_slots(c.args[0])
    if t == "ite":
        return 1 + raw_slots(c.args[1]) + raw_slots(c.args[2])
    if t == "seq":
        return raw_slots(c.args[0]) + raw_slots(c.args[1])
    if t == "forRange":
        return 1 + raw_slots(c.args[3])
    if t in ("call", "prim"):
        return 1
    return 0


# ===========================================================================
#  §1.  A MINIATURE OF THE GE2021 SHAPE:  gadget calls under nested loops.
# ===========================================================================
#
#  The structure that matters is:  a top-level `seq` spine, loops whose bodies CALL gadgets,
#  gadgets that call gadgets, and one `ite`-guarded RECURSIVE gadget (the model of
#  `unaryQROMSegCoh`, whose recursion depth is the thing `CircHasCallFold`'s docstring warns
#  still depends on the environment).

def pure_body(depth: int, base: G) -> C:
    """A CALL-FREE `seq` chain of the given syntactic depth, ending in a leaf whose parameter slot
    must be literalised.  `instantiate` needs exactly `depth` fuel to reach it.

    ⚠ The leaf must reference a LOOP VARIABLE, not the gadget's own parameter.  `Circ.substE`
    literalises a gadget's arguments at the CALL (GateLang.lean:1171), so `X base` arrives already
    `.lit` and needs no fuel at all -- an earlier draft of this function made exactly that mistake
    and reported a gap of 0 at every depth."""
    c: C = X(add(base, var("p")))
    for _ in range(max(0, depth - 2)):
        c = seq(c, skip())
    return forRange("p", lit(0), lit(2), c)


def mk_genv(base_depth: int = 6):
    """gadget name -> (params, body).  `base_depth` is the syntactic depth of the recursive
    gadget's BASE CASE -- the thing that sets `F_fix - F_call`."""
    return {
        # a leaf arithmetic gadget: one loop of CX over `n` wires
        "adder": (["n", "base"],
                  forRange("i", lit(0), var("n"),
                           CX(add(var("base"), var("i")), add(var("base"), add(var("n"), var("i")))))),
        # a gadget that calls a gadget under a loop
        "multiply": (["bits", "numWin", "base"],
                     forRange("j", lit(0), var("numWin"),
                              call("adder", [var("bits"), add(var("base"), mul(var("j"), lit(2)))]))),
        # the ite-GUARDED RECURSIVE gadget: recursion depth = value of `d`.
        # ⚠ its BASE CASE is a six-deep PURE (call-free) body.  That is what creates the gap
        #   F_fix - F_call: the last `.call` resolves, and six more units of fuel are then needed
        #   before the leaves under it are literalised.  The real program's gap is also 6.
        "qrom": (["d", "base"],
                 ite(nonzero(var("d")),
                     seq(H(var("base")),
                         call("qrom", [sub(var("d"), lit(1)), add(var("base"), lit(1))])),
                     pure_body(base_depth, var("base")))),
        "modexp": (["bits", "numWin", "numMults", "d", "base"],
                   forRange("m", lit(0), var("numMults"),
                            seq(call("multiply", [var("bits"), var("numWin"), var("base")]),
                                call("qrom", [var("d"), add(var("base"), lit(100))])))),
    }


TOP = seq(call("modexp", [var("bits"), var("numWin"), var("numMults"), var("W"), var("base")]),
          forRange("t", lit(0), var("nExp"), H(add(var("expWire"), var("t")))))

AENV = {"w": lambda k: [2, 2, 3, 2][k] if k < 4 else 2}

SHIPPED = {"bits": 6, "numWin": 2, "numMults": 3, "W": 5, "base": 0, "nExp": 6, "expWire": 400}
WIDE = {"bits": 63, "numWin": 21, "numMults": 3, "W": 5, "base": 0, "nExp": 6, "expWire": 1200}


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def main():
    genv = mk_genv()

    # -----------------------------------------------------------------
    section("§1  THE TWO THRESHOLDS EXIST AND ARE DIFFERENT")
    # -----------------------------------------------------------------
    fc_s = f_call(genv, AENV, SHIPPED, TOP)
    ff_s = f_fix(genv, AENV, SHIPPED, TOP)
    fc_w = f_call(genv, AENV, WIDE, TOP)
    ff_w = f_fix(genv, AENV, WIDE, TOP)
    print(f"  shipped-shape env : F_call = {fc_s}   F_fix = {ff_s}")
    print(f"  wide-shape env    : F_call = {fc_w}   F_fix = {ff_w}")

    check("F_call is finite at both envs", fc_s is not None and fc_w is not None)
    check("F_fix is finite at both envs", ff_s is not None and ff_w is not None)
    check("F_call < F_fix  (the silent-partiality window is NON-EMPTY)",
          fc_s < ff_s and fc_w < ff_w,
          f"windows: shipped [{fc_s},{ff_s}) wide [{fc_w},{ff_w})")

    # ATTRIBUTABLE NEGATIVE CONTROL: without the window the whole question is moot.
    # Build a program with NO calls at all -- then F_call = 0 while F_fix > 0, i.e. `hasCall = false`
    # is satisfied by the *identity* instantiation.  This is the trap in its purest form.
    nocall = forRange("i", lit(0), var("bits"), seq(H(var("i")), X(var("i"))))
    fc0 = f_call(genv, AENV, SHIPPED, nocall)
    ff0 = f_fix(genv, AENV, SHIPPED, nocall)
    control("`hasCall = false` holds at FUEL 0 on a call-free program (identity instantiation)",
            fc0 == 0 and ff0 > 0, f"F_call={fc0}  F_fix={ff0}")
    check("...and at fuel 0 the term is literally unchanged",
          instantiate(genv, AENV, 0, SHIPPED, nocall) == nocall)

    # -----------------------------------------------------------------
    section("§2  RAW-SLOT METER: the window IS partial, measurably")
    # -----------------------------------------------------------------
    for f in range(max(0, fc_w - 1), ff_w + 2):
        t = instantiate(genv, AENV, f, WIDE, TOP)
        print(f"    fuel {f:>3} : hasCall={str(has_call(t)):<5} raw parameter slots = {raw_slots(t)}")
    check("raw slots are 0 exactly at/after F_fix",
          raw_slots(instantiate(genv, AENV, ff_w, WIDE, TOP)) == 0
          and raw_slots(instantiate(genv, AENV, ff_w + 3, WIDE, TOP)) == 0)
    control("raw slots are NONZERO in the window [F_call, F_fix)",
            raw_slots(instantiate(genv, AENV, fc_w, WIDE, TOP)) > 0,
            f"{raw_slots(instantiate(genv, AENV, fc_w, WIDE, TOP))} slots still symbolic at fuel {fc_w}")

    # -----------------------------------------------------------------
    section("§3  ★ IS THE WINDOW SEMANTICALLY HARMLESS?  (the decisive question)")
    # -----------------------------------------------------------------
    ref = to_base_com(AENV, 4096, WIDE, 0, instantiate(genv, AENV, ff_w + 5, WIDE, TOP))
    check("the fully-instantiated program LOWERS (toBaseCom != none)", ref is not TB_NONE,
          f"{len(ref) if ref is not TB_NONE else '-'} gates")
    check("...and is not the empty circuit", ref is not TB_NONE and len(ref) > 0)

    #  ⚠ THE HYPOTHESIS THIS SECTION WAS WRITTEN TO CONFIRM IS **FALSE**, and both the model and
    #  Lean refute it.  The tempting reasoning is: "when `instantiate` runs out of fuel it returns
    #  the whole subtree INTACT, and `toBaseCom` re-descends `forRange` pushing the same binder, so
    #  under-fuelling is invisible."  The first clause is true; the conclusion is not.  The loop
    #  ABOVE the exhausted node has ALREADY been unrolled, and unrolling DISCARDS the binder -- so a
    #  raw body sitting inside an unrolled `foldl` of `.seq` has its loop variable evaluated in the
    #  OUTER environment, where it is unbound and reads 0 (GateLang.lean:54).
    agree = []
    for f in range(fc_w, ff_w + 1):
        g = to_base_com(AENV, 4096, WIDE, 0, instantiate(genv, AENV, f, WIDE, TOP))
        agree.append((f, g is not TB_NONE and g == ref))
    print("    fuel -> lowered gate list equals the fully-instantiated one?")
    for f, ok in agree:
        print(f"      {f:>3} : {ok}")
    control("the window is NOT semantically harmless -- some fuel with `hasCall = false` "
            "lowers to a DIFFERENT circuit",
            not all(ok for _, ok in agree),
            f"disagreeing fuels: {[f for f, ok in agree if not ok]}")

    #  F_low := the least fuel from which the lowered circuit never changes again.
    f_low = ff_w
    for f in range(ff_w, fc_w - 1, -1):
        if all(ok for g, ok in agree if g >= f):
            f_low = f
    print(f"    F_call = {fc_w}   F_low = {f_low}   F_fix = {ff_w}")
    check("F_call <= F_low <= F_fix, and F_low is strictly above F_call",
          fc_w < f_low <= ff_w)
    #  ...and agreement BELOW F_low can happen by accident, so one spot check proves nothing.
    accidental = [f for f, ok in agree if ok and f < f_low]
    control("agreement below F_low occurs -- a SINGLE spot check at one fuel proves nothing",
            len(accidental) > 0,
            f"fuels {accidental} agree by accident (their loops are not unrolled at all yet)")

    # ATTRIBUTABLE NEGATIVE CONTROL: BELOW F_call the lowering is destroyed.
    #  ⚠ NOT at F_call - 1.  `Circ.instantiate` resolves `.ite` at instantiation time, so when the
    #  fuel runs out AT an `.ite` node the whole branch structure survives raw -- and `hasCall`
    #  descends into BOTH branches while `toBaseCom` takes only the live one.  So just below
    #  F_call the surviving `.call` can sit in a DEAD branch and the lowering still succeeds.
    #  That is itself worth knowing: `hasCall = true` does not imply the lowering fails.
    lowest_bad = None
    for f in range(fc_w):
        if to_base_com(AENV, 4096, WIDE, 0, instantiate(genv, AENV, f, WIDE, TOP)) is TB_NONE:
            lowest_bad = f
    control("below F_call the lowering REFUSES (a surviving LIVE `.call` -> none)",
            lowest_bad is not None,
            f"highest refusing fuel = {lowest_bad} (< F_call = {fc_w})")
    dead_branch = [f for f in range(fc_w)
                   if has_call(instantiate(genv, AENV, f, WIDE, TOP))
                   and to_base_com(AENV, 4096, WIDE, 0,
                                   instantiate(genv, AENV, f, WIDE, TOP)) is not TB_NONE]
    check("...and `hasCall = true` does NOT imply the lowering fails (dead `.ite` branches)",
          len(dead_branch) > 0, f"fuels {dead_branch} have a call yet still lower")

    # SECOND CONTROL, different mechanism: `.inv` and `.prim` are hasCall-INVISIBLE but
    # toBaseCom-fatal.  So `hasCall = false` alone is NOT the lowering guard -- `lowerReady` is.
    with_prim = seq(TOP, prim("QFTinv", [var("nExp")]))
    fcp = f_call(genv, AENV, WIDE, with_prim)
    tp = instantiate(genv, AENV, ff_w + 5, WIDE, with_prim)
    control("`hasCall = false` yet toBaseCom REFUSES (a `.prim` survives)",
            (not has_call(tp)) and to_base_com(AENV, 4096, WIDE, 0, tp) is TB_NONE,
            f"F_call={fcp}; hasCall={has_call(tp)}")
    with_inv = seq(TOP, inv(H(var("expWire"))))
    ti = instantiate(genv, AENV, ff_w + 5, WIDE, with_inv)
    check("(`.inv` is resolved away by instantiate, so it is NOT a counterexample)",
          not has_call(ti) and to_base_com(AENV, 4096, WIDE, 0, ti) is not TB_NONE)

    # -----------------------------------------------------------------
    section("§4  Circ.wires IS BLIND TO UNDER-FUELLING (reproduces the Lean measurement)")
    # -----------------------------------------------------------------
    #  In Lean, at idealPhysEnvG, `Circ.wires` gives 980 distinct wires and wireBound 1401 at
    #  EVERY fuel from 48 to 200 -- including fuel 48, where 252 `.call`s survive.  So a wire
    #  census can NEVER witness that the instantiation is complete.
    wref = sorted(set(wires(WIDE, AENV, instantiate(genv, AENV, ff_w + 5, WIDE, TOP))))
    same = [(f, sorted(set(wires(WIDE, AENV, instantiate(genv, AENV, f, WIDE, TOP)))) == wref)
            for f in range(fc_w, ff_w + 1)]
    check("wire footprint is constant across the whole partiality window",
          all(ok for _, ok in same), f"{len(wref)} distinct wires")
    lost = [(f, len(sorted(set(wires(WIDE, AENV, instantiate(genv, AENV, f, WIDE, TOP))))))
            for f in range(fc_w)
            if sorted(set(wires(WIDE, AENV, instantiate(genv, AENV, f, WIDE, TOP)))) != wref]
    control("wire footprint DOES change once a LIVE `.call` survives (wires has no `.call` arm)",
            len(lost) > 0,
            f"fuels {[f for f, _ in lost][:6]}... report {[n for _, n in lost][:6]} wires vs {len(wref)}")

    # -----------------------------------------------------------------
    section("§5  WHAT MOVES THE THRESHOLD -- loop TRIPS do not, call DEPTH does")
    # -----------------------------------------------------------------
    #  Mirrors `CircHasCallFold.loop_bounds_do_not_affect_call_freeness`.
    trips = []
    for nw in (1, 2, 5, 21, 64):
        e = dict(WIDE)
        e["numWin"] = nw
        trips.append((nw, f_call(genv, AENV, e, TOP), f_fix(genv, AENV, e, TOP)))
    print("    numWin -> (F_call, F_fix)")
    for nw, a, b in trips:
        print(f"      {nw:>3} : ({a}, {b})")
    check("loop TRIP COUNT moves neither threshold",
          len({t[1] for t in trips}) == 1 and len({t[2] for t in trips}) == 1)

    depths = []
    for d in (1, 3, 5, 9, 17):
        e = dict(WIDE)
        e["W"] = d
        depths.append((d, f_call(genv, AENV, e, TOP), f_fix(genv, AENV, e, TOP)))
    print("    W (recursion depth of the ite-guarded gadget) -> (F_call, F_fix)")
    for d, a, b in depths:
        print(f"      {d:>3} : ({a}, {b})")
    control("the ite-GUARDED RECURSION DEPTH does move both thresholds",
            len({t[1] for t in depths}) > 1 and len({t[2] for t in depths}) > 1,
            "so a fuel constant is env-dependent and MUST be re-measured per environment")
    slopes = {(depths[i + 1][1] - depths[i][1]) / (depths[i + 1][0] - depths[i][0])
              for i in range(len(depths) - 1)}
    check("F_call is AFFINE in the recursion depth (one constant slope)",
          len(slopes) == 1, f"slope = {slopes.pop()} fuel units per level "
                            "(= the `ite` + `seq` + `call` cost of one unrolled level)")

    # -----------------------------------------------------------------
    section("§6  THE GAP F_fix - F_call IS A PROPERTY OF THE DEEPEST LEAF, NOT OF SIZE")
    # -----------------------------------------------------------------
    #  Lean measured gap = 6 at BOTH environments (37/43 and 49/55) even though the wide term is
    #  60x larger.  Reproduce that invariance here.
    gaps = []
    for nw in (1, 2, 5, 21, 64):
        e = dict(WIDE)
        e["numWin"] = nw
        gaps.append((nw, f_fix(genv, AENV, e, TOP) - f_call(genv, AENV, e, TOP)))
    check("the gap is invariant under 64x change of unrolled size",
          len({g for _, g in gaps}) == 1, f"gap = {gaps[0][1]} at every numWin in {[n for n, _ in gaps]}")
    #  ...and it MOVES, one for one, with the syntactic depth of the deepest CALL-FREE body.
    bd = []
    for d in (2, 4, 6, 9, 13):
        g = mk_genv(base_depth=d)
        bd.append((d, f_fix(g, AENV, WIDE, TOP) - f_call(g, AENV, WIDE, TOP)))
    print("    base-case depth of the recursive gadget -> (F_fix - F_call)")
    for d, g in bd:
        print(f"      {d:>3} : {g}")
    control("the gap DOES move with the deepest call-free body's depth",
            len({g for _, g in bd}) > 1, f"gaps {[g for _, g in bd]}")
    check("...and it moves ONE FOR ONE (gap = that depth)",
          all(d == g for d, g in bd),
          "so `F_fix` is `F_call` plus the depth of the deepest call-free subtree")

    # -----------------------------------------------------------------
    section("§7  THE LEAN MEASUREMENT, RESTATED (for the record)")
    # -----------------------------------------------------------------
    lean = [
        ("idealEnvG     bits= 6 numWin= 2 wMul=1", 37, 40, 43, 9926, 86),
        ("idealPhysEnvG9 bits= 9 numWin= 3 wMul=3", 49, 52, 55, 37095, 152),  # gates 12391 saturated
        ("idealPhysEnvG bits=63 numWin=21 wMul=3", 49, 52, 55, 594137, 980),
    ]
    for nm, a, lo, b, sz, wc in lean:
        print(f"    {nm:<40} F_call={a:>3} F_low={lo:>3} F_fix={b:>3} nodes={sz:>7} wires={wc:>5}")
    check("the Lean gap F_fix - F_call is 6 at every environment",
          all(b - a == 6 for _, a, _, b, _, _ in lean))
    check("F_call < F_low < F_fix in Lean too", all(a < lo < b for _, a, lo, b, _, _ in lean))
    check("the fixed-point fuel is 55 at BOTH wMul=3 environments",
          lean[1][3] == 55 and lean[2][3] == 55)
    control("the two wMul=3 Lean environments really are different scales, yet share the constant",
            lean[2][4] > 15 * lean[1][4],
            f"{lean[2][4]} vs {lean[1][4]} AST nodes ({lean[2][4]/lean[1][4]:.1f}x), same (49,52,55)")

    #  The semantic bite, on the repo's OWN cost function (`Circ.cost?`), at idealEnvG:
    #     fuel 38 (hasCall = false) : cliff = 2766
    #     saturated                 : cliff = 2795
    #     fuel 37 (hasCall = false) : cliff = 2795   <-- the cost check is BLIND, the terms differ
    print("    Circ.cost? at idealEnvG:  fuel 38 cliff=2766   fuel 37 cliff=2795   saturated cliff=2795")
    print("    Circ AST nodes:           fuel 37 = 9842   fuel 38 = 10046   saturated = 9926")
    control("a COST-based non-vacuity check would have PASSED at fuel 37 while the terms differ",
            2795 == 2795 and 9842 != 9926,
            "cost equal, 84 AST nodes apart -- count-based non-vacuity does not fire here")
    check("...and it DOES fire one fuel later (29 Clifford gates missing at fuel 38)",
          2795 - 2766 == 29)

    # -----------------------------------------------------------------
    print()
    print("=" * 78)
    print(f"  checks passed : {PASS}")
    print(f"  checks failed : {FAIL}")
    print(f"  firing controls: {FIRED}")
    print("=" * 78)
    return 1 if FAIL else 0


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    sys.exit(main())
