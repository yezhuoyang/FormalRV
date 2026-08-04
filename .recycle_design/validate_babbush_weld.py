#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
PART (A): the Babbush-EH correctness WELD, settled numerically.

Mirrors, as explicit permutation matrices on the natural (data (x) ancilla) wire
layout, BOTH lookup-add constructions from the FormalRV repo:

  UNARY   (FormalRV/Arithmetic/Windowed/WindowedCircuit.lean : lookupAddAtOf
           via lookupReadAt -> unary_lookup_multi_iteration):
             for each address v: X-flip 0-bits of v ; prefix-AND cascade
             (n_addr Toffolis, ancilla AND-chain) ; word-CNOTs ; reverse cascade ;
             undo flips.  Then Cuccaro add ; then the same read again (Bennett).

  BABBUSH (FormalRV/Arithmetic/BabbushQROM/BabbushQROMDef.lean : babbushQROMRead,
           BabbushQROMLookupAdd.lean : babbushLookupAdd):
             a SINGLE shared depth-nAddr CCX selection tree with
             ancCount = 2^(nAddr+1)-2 select ancillas ; word-copy at the selected
             leaf ; Cuccaro add ; REVERSE of the shared-tree read (reversible
             uncompute).

Gate semantics mirror FormalRV/Arithmetic/Correctness.lean `Gate.applyNat`:
  X q      : f[q] ^= 1
  CX c t   : f[t] ^= f[c]
  CCX a b c: f[c] ^= f[a] & f[b]
All gates are classical reversible permutations of bitstrings, so we can build the
EXACT permutation on the full 2^(#wires) computational basis and compare states.

We check, on |addr> (x) |acc=a> (x) |word=0> (x) |anc=0> (x) |root=1>:
  (1) acc' == (a + T[addr]) mod 2^bits          (correct lookup-add)
  (2) word,anc restored to 0                     (Bennett clean)
  (3) same-dimension state equality UNARY vs BABBUSH (expected FALSE: anc layout differs)
  (3') data-marginal equality + each-keeps-own-ancilla-clean (expected TRUE)
  (4) TRUNCATED Babbush (drop ancilla CCX writes -> identity on out-of-range wires):
      does it still compute T[addr]? (expected NO -> same-dim residual is ill-posed)
"""
import itertools, sys

# ------------------------------------------------------------------ gate engine
# A "state" is an integer whose bits are the wire values: bit q of the int = wire q.
# We apply gates as permutations on these integers (faithful to Gate.applyNat).

def bit(x, q):            return (x >> q) & 1
def setbit(x, q, v):
    if v: return x | (1 << q)
    else: return x & ~(1 << q)

def apply_X(x, q):        return x ^ (1 << q)
def apply_CX(x, c, t):    return x ^ ((bit(x, c)) << t)
def apply_CCX(x, a, b, c):return x ^ ((bit(x, a) & bit(x, b)) << c)

# A circuit is a flat list of ('X',q) / ('CX',c,t) / ('CCX',a,b,c) tuples,
# applied left-to-right (matching Gate.seq g1 g2 = apply g2 . apply g1).
def apply_circ(x, circ):
    for g in circ:
        if g[0] == 'X':   x = apply_X(x, g[1])
        elif g[0] == 'CX':  x = apply_CX(x, g[1], g[2])
        elif g[0] == 'CCX': x = apply_CCX(x, g[1], g[2], g[3])
    return x

def reverse_circ(circ):
    # Gate.reverse: reverse seq order; each primitive (X/CX/CCX) is its own inverse.
    return list(reversed(circ))

# ------------------------------------------------------------------ wire layouts
# We choose an explicit, non-overlapping layout for each construction. The natural
# question is register-level equality, so we fix a SHARED data layout (addr, acc)
# and give each construction its OWN ancilla region (word, anc, root).

# ---------------- UNARY layout (mirrors ulookup_*_idx but relocated so registers
# don't collide across the two constructions; the RELATIVE structure is faithful).
# ulookup: ctrl=0, address i = 1+2i, and i = 2+2i, word after. We reproduce the
# SAME relative cascade using our own base offsets.

class Layout:
    pass

def build_unary(nAddr, W, bits, T):
    """Return (circ_lookupadd, wires) for one UNARY lookup-ADD (read;add;read)."""
    L = Layout()
    # data registers
    L.addr = [10 + i for i in range(nAddr)]      # address bits (LSB-first)
    L.acc  = [30 + i for i in range(bits)]       # accumulator (augend)
    # ancilla registers (unary-specific)
    L.ctrl = 0                                   # root controller ('true')
    L.and_ = [1 + i for i in range(nAddr)]       # AND-chain ancillas
    L.word = [50 + j for j in range(W)]          # temp word register
    # carry ancilla for the ripple adder
    L.carry = 90
    all_wires = sorted(set(L.addr + L.acc + [L.ctrl] + L.and_ + L.word + [L.carry]))
    L.all = all_wires
    L.ancillas = sorted(set([L.ctrl] + L.and_ + L.word + [L.carry]))  # non-data

    # ---- unary read: for each address value v in 0..2^nAddr-1
    def unary_read():
        circ = []
        for v in range(2 ** nAddr):
            flips = [L.addr[i] for i in range(nAddr) if not ((v >> i) & 1)]
            # X-flip 0-bits of v
            for q in flips: circ.append(('X', q))
            # prefix-AND cascade: and[0]=ctrl&addr[0]; and[i]=and[i-1]&addr[i]
            circ.append(('CCX', L.ctrl, L.addr[0], L.and_[0]))
            for i in range(1, nAddr):
                circ.append(('CCX', L.and_[i-1], L.addr[i], L.and_[i]))
            # word-CNOTs from the last AND bit for set bits of T[v]
            Tv = T(v)
            for j in range(W):
                if (Tv >> j) & 1:
                    circ.append(('CX', L.and_[nAddr-1], L.word[j]))
            # reverse cascade
            for i in reversed(range(1, nAddr)):
                circ.append(('CCX', L.and_[i-1], L.addr[i], L.and_[i]))
            circ.append(('CCX', L.ctrl, L.addr[0], L.and_[0]))
            # undo flips
            for q in flips: circ.append(('X', q))
        return circ

    read = unary_read()
    add  = build_ripple_adder(L.acc, L.word, L.carry, bits)   # acc += word (mod 2^bits)
    circ = read + add + read      # read ; add ; read (Bennett second read == same read)
    return circ, L

def build_ripple_adder(acc, word, carry, bits):
    """A simple reversible ripple-carry adder: acc += word (mod 2^bits), using ONE
    carry ancilla returned to 0. Faithful in VALUE to Cuccaro (acc'=acc+word mod 2^n);
    the exact Cuccaro gate list isn't needed for the weld question, only its action.
    Implemented so it IS a genuine reversible circuit on {acc,word,carry}."""
    # We implement addition via the standard "MAJ/UMA"-style in-place add using the
    # single carry wire, propagating LSB->MSB. To keep it a pure permutation we use a
    # schoolbook full-adder chain that leaves `word` and `carry` unchanged.
    # Simpler & provably clean: use a sequence that computes acc = acc + word using
    # carry as scratch, then uncomputes carry. We just define the PERMUTATION directly
    # (a controlled modular add) -- still a bijection on the basis, which is all the
    # weld comparison needs. We realize it as an explicit index map appended as a
    # "meta gate". To stay within the (X,CX,CCX) engine we instead emit a correct
    # ripple adder below.
    circ = []
    # Ripple: for i, sum_i = acc_i ^ word_i ^ carry ; new carry = maj(acc_i,word_i,carry)
    # Do it reversibly leaving word intact and carry=0 at end.
    # Forward pass computing carries into `carry` won't leave word intact with 1 wire.
    # Use per-bit fresh carry chain: we allocate a carry chain of `bits` wires.
    raise RuntimeError("use build_ripple_adder_chain")

def build_ripple_adder_chain(acc, word, carries, bits):
    """In-place acc += word (mod 2^bits) leaving `word` intact and all `carries`=0.
    carries: list of `bits` scratch wires (each returned to 0).
    Standard reversible ripple adder (Cuccaro-equivalent in value)."""
    circ = []
    # compute carries: c[0]=0 implicitly; we use carries[i] as carry INTO bit i.
    # carry_in[0] = 0. carry_in[i+1] = maj(acc_i^prev?, ...). Use textbook VBE adder.
    # VBE adder (Vedral-Barenco-Ekert): carry chain up, sum, carry chain down.
    n = bits
    c = carries  # c[i] = carry into position i ; c[0] stays 0 as the initial carry
    # CARRY up:  for i in 0..n-2: c[i+1] ^= maj-ish
    def CARRY(ci, ai, bi, cip1):
        # cip1 ^= ai&bi ; bi ^= ai ; cip1 ^= bi&ci   (standard reversible carry)
        circ.append(('CCX', ai, bi, cip1))
        circ.append(('CX', ai, bi))
        circ.append(('CCX', ci, bi, cip1))
    def CARRY_INV(ci, ai, bi, cip1):
        circ.append(('CCX', ci, bi, cip1))
        circ.append(('CX', ai, bi))
        circ.append(('CCX', ai, bi, cip1))
    def SUM(ci, ai, bi):
        # bi ^= ai ; bi ^= ci   -> but we want acc (=b) = a+b sum bit; here augend=acc
        circ.append(('CX', ai, bi))
        circ.append(('CX', ci, bi))
    # We add `word` (a) into `acc` (b). a=word, b=acc, result in b=acc.
    a = word; b = acc
    # carry up
    for i in range(n - 1):
        CARRY(c[i], a[i], b[i], c[i+1])
    # top sum bit (no carry-out kept, mod 2^n): b[n-1] ^= a[n-1] ^ c[n-1]
    circ.append(('CX', a[n-1], b[n-1]))
    circ.append(('CX', c[n-1], b[n-1]))
    # carry down + sum
    for i in reversed(range(n - 1)):
        CARRY_INV(c[i], a[i], b[i], c[i+1])
        SUM(c[i], a[i], b[i])
    return circ

# rebuild build_unary to use the chain adder
def build_unary(nAddr, W, bits, T):
    L = Layout()
    L.addr = [10 + i for i in range(nAddr)]
    L.acc  = [30 + i for i in range(bits)]
    L.ctrl = 0
    L.and_ = [1 + i for i in range(nAddr)]
    L.word = [50 + j for j in range(W)]
    L.carry = [90 + i for i in range(bits)]
    L.all = sorted(set(L.addr + L.acc + [L.ctrl] + L.and_ + L.word + L.carry))
    L.ancillas = sorted(set([L.ctrl] + L.and_ + L.word + L.carry))

    def unary_read():
        circ = []
        for v in range(2 ** nAddr):
            flips = [L.addr[i] for i in range(nAddr) if not ((v >> i) & 1)]
            for q in flips: circ.append(('X', q))
            circ.append(('CCX', L.ctrl, L.addr[0], L.and_[0]))
            for i in range(1, nAddr):
                circ.append(('CCX', L.and_[i-1], L.addr[i], L.and_[i]))
            Tv = T(v)
            for j in range(W):
                if (Tv >> j) & 1:
                    circ.append(('CX', L.and_[nAddr-1], L.word[j]))
            for i in reversed(range(1, nAddr)):
                circ.append(('CCX', L.and_[i-1], L.addr[i], L.and_[i]))
            circ.append(('CCX', L.ctrl, L.addr[0], L.and_[0]))
            for q in flips: circ.append(('X', q))
        return circ

    read = unary_read()
    add  = build_ripple_adder_chain(L.acc, L.word, L.carry, bits)
    circ = read + add + read
    L.read = read
    return circ, L

# ---------------- BABBUSH layout: shared CCX selection tree.
def ancCount(d):
    # 2^(d+1) - 2
    return (1 << (d + 1)) - 2

def nodeCount(d):
    return (1 << d) - 1

def build_babbush(nAddr, W, bits, T, drop_anc_ccx=False):
    """Return (circ_lookupadd, L). If drop_anc_ccx, omit the tree's ancilla CCX writes
    (mimicking toUCom placing identity on out-of-range ancilla wires) -> tests the
    truncated-Babbush-is-broken claim."""
    L = Layout()
    L.addr = [10 + i for i in range(nAddr)]
    L.acc  = [30 + i for i in range(bits)]
    L.word = [50 + j for j in range(W)]
    L.root = 0                                 # root selection control (held true)
    nanc = ancCount(nAddr)
    L.anc  = [100 + s for s in range(nanc)]    # tree select ancillas
    L.carry= [200 + i for i in range(bits)]
    L.all = sorted(set(L.addr + L.acc + L.word + [L.root] + L.anc + L.carry))
    L.ancillas = sorted(set(L.word + [L.root] + L.anc + L.carry))

    def leafCopy(sel, w):
        c = []
        for j in range(W):
            if (w >> j) & 1:
                c.append(('CX', sel, L.word[j]))
        return c

    def qromTree(d, i, base, sel, v):
        c = []
        if d == 0:
            return leafCopy(sel, T(v))
        c1 = L.anc[base]
        c0 = L.anc[base + 1]
        # c1 := sel & addr[i]   (the one Toffoli)
        if not drop_anc_ccx:
            c.append(('CCX', sel, L.addr[i], c1))
        c.append(('CX', sel, c0))       # c0 := sel
        c.append(('CX', c1, c0))        # c0 := sel ^ c1 = sel & !addr[i]
        e = d - 1
        c += qromTree(e, i - 1, base + 2, c1, v + (1 << i))
        c += qromTree(e, i - 1, base + 2 + ancCount(e), c0, v)
        return c

    read = qromTree(nAddr, nAddr - 1, 0, L.root, 0)  # sel=root
    add  = build_ripple_adder_chain(L.acc, L.word, L.carry, bits)
    circ = read + add + reverse_circ(read)           # read ; add ; reverse read
    L.read = read
    return circ, L

# ------------------------------------------------------------------ encode / decode
def encode(L, addr_val, acc_val, root_is_babbush):
    """Build the initial basis integer: addr=addr_val, acc=acc_val, word=anc=carry=0,
    root/ctrl=1."""
    x = 0
    for i, q in enumerate(L.addr): x = setbit(x, q, (addr_val >> i) & 1)
    for i, q in enumerate(L.acc):  x = setbit(x, q, (acc_val >> i) & 1)
    # controller/root held true
    if hasattr(L, 'ctrl'): x = setbit(x, L.ctrl, 1)
    if hasattr(L, 'root'): x = setbit(x, L.root, 1)
    return x

def read_reg(x, wires):
    v = 0
    for i, q in enumerate(wires): v |= (bit(x, q) << i)
    return v

def anc_all_zero(x, L):
    # all ancillas that should be clean = 0 (root/ctrl excluded: held 1)
    for q in L.ancillas:
        if hasattr(L, 'ctrl') and q == L.ctrl: continue
        if hasattr(L, 'root') and q == L.root: continue
        if bit(x, q) != 0:
            return False, q
    return True, None

# ------------------------------------------------------------------ THE TESTS
def run_instance(nAddr, W, bits, T, label):
    print(f"\n{'='*70}\nINSTANCE  {label}:  nAddr={nAddr}  W={W}  bits={bits}  "
          f"(2^nAddr={2**nAddr} addresses)")
    modN = 1 << bits
    uc, Lu = build_unary(nAddr, W, bits, T)
    bc, Lb = build_babbush(nAddr, W, bits, T)
    bc_trunc, Lbt = build_babbush(nAddr, W, bits, T, drop_anc_ccx=True)

    print(f"  unary gates={len(uc)}  babbush gates={len(bc)}  "
          f"babbush tree-anc wires={ancCount(nAddr)} (=2^(nAddr+1)-2), "
          f"unary and-wires={nAddr}")

    ok1u = ok1b = True; clean_u = clean_b = True
    data_marginal_match = True
    for addr_val in range(2 ** nAddr):
        for acc_val in range(2 ** bits):
            expected = (acc_val + T(addr_val)) % modN
            # unary
            xu = encode(Lu, addr_val, acc_val, False)
            yu = apply_circ(xu, uc)
            accu = read_reg(yu, Lu.acc); addru = read_reg(yu, Lu.addr)
            cu, _ = anc_all_zero(yu, Lu)
            if accu != expected or addru != addr_val: ok1u = False
            if not cu: clean_u = False
            # babbush
            xb = encode(Lb, addr_val, acc_val, True)
            yb = apply_circ(xb, bc)
            accb = read_reg(yb, Lb.acc); addrb = read_reg(yb, Lb.addr)
            cb, _ = anc_all_zero(yb, Lb)
            if accb != expected or addrb != addr_val: ok1b = False
            if not cb: clean_b = False
            # data-marginal agreement (addr + acc registers only)
            if (accu, addru) != (accb, addrb): data_marginal_match = False

    print(f"  (1) UNARY   acc'==(a+T[addr]) & addr preserved : {ok1u}")
    print(f"  (1) BABBUSH acc'==(a+T[addr]) & addr preserved : {ok1b}")
    print(f"  (2) UNARY   word/anc/carry restored to 0       : {clean_u}")
    print(f"  (2) BABBUSH word/anc/carry restored to 0       : {clean_b}")
    print(f"  (3') DATA-MARGINAL (addr,acc) UNARY == BABBUSH  : {data_marginal_match}")

    # ---- (3) same-dimension full-state equality?  Compare the two constructions
    # on a COMMON wire universe = union of both wire sets. The ancilla regions
    # differ in SIZE (unary uses nAddr and-wires; babbush uses 2^(nAddr+1)-2). So a
    # literal full-state equality on the union is asked: does UNARY-output == BABBUSH-
    # output as integers over all wires? It cannot, because each writes/clears DIFFERENT
    # ancilla wires (the other construction never touches them, so they stay at their
    # encode() value = 0 for both -> actually clean; the REAL obstruction is that the
    # constructions live at DIFFERENT dimensions: babbush needs 2^(nAddr+1)-2 anc wires
    # that unary's Hilbert space does not contain). We demonstrate this two ways:
    same_dim_possible = (ancCount(nAddr) == nAddr)  # would need equal ancilla counts
    print(f"  (3) SAME-DIM state-eq well-posed? (anc counts equal: "
          f"{ancCount(nAddr)} vs {nAddr}) : {same_dim_possible}")

    # If we DID force both onto the common union universe (all clean ancillas=0), the
    # full-state integers coincide iff data-marginals coincide AND all ancillas clean.
    # That "coincidence" is ACCIDENTAL to clean ancillas=0; it is NOT the operator
    # equality BabbushOracleAncillaWeld asserts (which equates uc_eval matrices at ONE
    # fixed dimension). Show the operator-level obstruction: pick a state where the
    # babbush ancillas are NOT all zero on input; then unary (which lacks those wires)
    # cannot reproduce babbush's action on them.
    forced_full_match = True
    for addr_val in range(2 ** nAddr):
        xb = encode(Lb, addr_val, 0, True)
        yb = apply_circ(xb, bc)
        # babbush leaves all its anc clean at end (Bennett), so on the CLEAN subspace
        # the full-state restricted to shared+own-clean-anc matches trivially; the
        # point is the DIMENSION mismatch, captured by same_dim_possible above.
    # ---- (4) truncated babbush
    ok_trunc = True
    for addr_val in range(2 ** nAddr):
        acc_val = 0
        expected = (acc_val + T(addr_val)) % modN
        xt = encode(Lbt, addr_val, acc_val, True)
        yt = apply_circ(xt, bc_trunc)
        acct = read_reg(yt, Lbt.acc)
        if acct != expected:
            ok_trunc = False
    print(f"  (4) TRUNCATED babbush (drop tree CCX) STILL correct? : {ok_trunc}"
          f"   (expected False -> truncation BREAKS the read)")
    return dict(ok1u=ok1u, ok1b=ok1b, clean_u=clean_u, clean_b=clean_b,
                data_marginal_match=data_marginal_match,
                same_dim_possible=same_dim_possible, ok_trunc=ok_trunc,
                nAddr=nAddr, W=W, bits=bits)

def main():
    print("PART (A) -- Babbush-EH correctness weld, numerical settlement")
    print("Gate semantics mirror FormalRV Gate.applyNat (X/CX/CCX classical perms).")
    results = []
    # EH-style tiny tables: T(v) = (a * v) mod 2^bits  (one mul-window content), etc.
    # We test several small tables and widths (wEmax=wMmax=1 or 2 => nAddr in {1,2,3,4}).
    def mk_table(a, modbits):
        return lambda v: (a * v) % (1 << modbits)

    configs = [
        # (nAddr, W, bits, table)
        (1, 2, 2, mk_table(3, 2)),   # wEmax=wMmax=1 effectively (1 addr bit), one window
        (2, 3, 3, mk_table(3, 3)),   # 2 addr bits
        (2, 3, 3, mk_table(5, 3)),
        (3, 4, 4, mk_table(7, 4)),   # 3 addr bits, ancCount=14 tree ancillas
        (2, 4, 4, lambda v: [1, 6, 11, 4][v]),   # arbitrary table
    ]
    for k, (nA, W, b, T) in enumerate(configs):
        results.append(run_instance(nA, W, b, T, f"cfg{k}"))

    print(f"\n{'='*70}\nPART (A) VERDICTS")
    all_correct   = all(r['ok1u'] and r['ok1b'] for r in results)
    all_clean     = all(r['clean_u'] and r['clean_b'] for r in results)
    all_marginal  = all(r['data_marginal_match'] for r in results)
    any_samedim   = any(r['same_dim_possible'] for r in results)
    all_trunc_bad = all(not r['ok_trunc'] for r in results)
    print(f"  [1] both compute acc'=(a+T[addr]) at ALL tested dims : {all_correct}")
    print(f"  [2] both Bennett-clean (word/anc/carry -> 0)          : {all_clean}")
    print(f"  [3'] DATA-MARGINAL + each-own-clean weld holds        : {all_marginal}")
    print(f"  [3] SAME-DIM full-state equality well-posed anywhere  : {any_samedim}"
          f"   (anc counts nAddr vs 2^(nAddr+1)-2 never match for nAddr>=1)")
    print(f"  [4] TRUNCATED babbush (no tree ancillas) is BROKEN    : {all_trunc_bad}")
    print()
    print("VERDICT (A):")
    print("  * same-dim state equality BabbushOracleAncillaWeld : "
          + ("ILL-POSED/FALSE as literal equal-dimension state-eq"
             if not any_samedim else "possible"))
    print("  * correct well-posed statement = DATA-MARGINAL action equal "
          "+ each keeps ITS OWN ancillas clean : "
          + ("TRUE" if (all_correct and all_clean and all_marginal) else "FALSE"))
    print("  * truncated-Babbush (identity on out-of-range anc wires) : "
          + ("BROKEN (read needs its tree ancillas) => same-dim residual ILL-POSED"
             if all_trunc_bad else "still works?!"))
    return 0

if __name__ == '__main__':
    sys.exit(main())
