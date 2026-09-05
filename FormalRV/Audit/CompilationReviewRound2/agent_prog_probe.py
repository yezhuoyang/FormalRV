"""Independent source-to-PPM checks: branch channels, not emitter byte identity.

The dictionary recipes are copied from ppmc.ml so this probe checks their
mathematics against standard gates using NumPy matrix multiplication. The
measurement implementation is independent: actual projectors, prepared states,
and partial inner products, with all outcomes included.
"""
import itertools
import json
import hashlib
from pathlib import Path
import numpy as np

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
H = (X + Z) / np.sqrt(2)


def axis(n, factors):
    """Tensor order q0,q1,... (q0 is most significant)."""
    ans = np.ones((1, 1), dtype=complex)
    for q in range(n):
        ans = np.kron(ans, dict(factors).get(q, I2))
    return ans


def raw_branch(P, angle, a, b):
    d = len(P)
    ket = np.array([1, np.exp(1j * angle)]) / np.sqrt(2)
    xb = np.array([1, (-1) ** b]) / np.sqrt(2)
    prep = np.kron(np.eye(d), ket.reshape(2, 1))
    read = np.kron(np.eye(d), xb.reshape(1, 2))
    proj = (np.eye(2 * d) + (-1) ** a * np.kron(P, Z)) / 2
    return read @ proj @ prep


def quarter(P, neg):
    return [np.linalg.matrix_power(P, a ^ b ^ neg) @ raw_branch(P, np.pi / 2, a, b)
            for a, b in itertools.product(range(2), repeat=2)]


def injection(P, neg):
    out = []
    for a, b in itertools.product(range(2), repeat=2):
        base = np.linalg.matrix_power(P, b) @ raw_branch(P, np.pi / 4, a, b)
        repaired = [corr @ base for corr in quarter(P, False)] if a else [base]
        if neg:
            repaired = [corr @ k for k in repaired for corr in quarter(P, True)]
        out.extend(repaired)
    return out


def superop(ks):
    return sum((np.kron(k.conj(), k) for k in ks))


def rotation_channel(n, neg, depth, factors):
    P = axis(n, factors)
    if depth == 0:
        return superop([np.eye(2 ** n)])
    if depth == 1:
        return superop([P])
    if depth == 2:
        return superop(quarter(P, neg))
    if depth == 3:
        return superop(injection(P, neg))
    theta = (-1 if neg else 1) * np.pi / 2 ** depth
    return superop([np.cos(theta) * np.eye(len(P)) - 1j * np.sin(theta) * P])


def h_rots(q):
    return [(False, 2, [(q, Z)]), (False, 2, [(q, X)]), (False, 2, [(q, Z)])]


def cx_rots(c, t):
    return [(False, 2, [(c, Z), (t, X)]),
            (True, 2, [(c, Z)]), (True, 2, [(t, X)])]


def ccz_rots(a, b, c):
    return [(False, 3, [(q, Z)]) for q in (a, b, c)] + [
        (True, 3, [(u, Z), (v, Z)]) for u, v in ((a, b), (a, c), (b, c))
    ] + [(False, 3, [(a, Z), (b, Z), (c, Z)])]


def circuit_channel(n, rots):
    result = np.eye(4 ** n, dtype=complex)
    for neg, depth, factors in rots:
        result = rotation_channel(n, neg, depth, factors) @ result
    return result


def controlled_x(n, controls, target):
    out = np.zeros((2 ** n, 2 ** n), dtype=complex)
    for x in range(2 ** n):
        flip = all(x & (1 << (n - 1 - c)) for c in controls)
        y = x ^ ((1 << (n - 1 - target)) if flip else 0)
        out[y, x] = 1
    return out


def run():
    results = {}
    root = Path(__file__).resolve().parents[2]
    grover_path = root / "Examples/Grover/ex_Grover.qppm"
    grover_text = grover_path.read_text(encoding="utf-8-sig")
    mcz = grover_text.split("gadget mcz(n, anc):", 1)[1].split("gadget andChain", 1)[0]
    and_chain = grover_text.split("gadget andChain(n, anc):", 1)[1].split("program[", 1)[0]
    assert "    andChain(n, anc) @ id()" in mcz
    assert "    uncompute andChain(n, anc) @ id()" in mcz
    assert "gadget !rev!andChain" not in grover_text
    straight_prefix = and_chain.split("  for ", 1)[0]
    assert straight_prefix.count("prepare |T>") == 7
    assert "magicT: 7+(n-2-1)·7, synthEps: 0" in grover_text.split("spec mcz:", 1)[1].split("spec andChain:", 1)[0]
    pauli_path = root / "Examples/PauliCond/93_PauliCond.qppm"
    pauli_text = pauli_path.read_text(encoding="utf-8-sig")
    assert "frame: n, magicT: 0, synthEps: 0, bound: exact" in pauli_text
    results["artifact_sha256"] = {
        str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (grover_path, pauli_path)}
    cases = [("X", 1, [(False, 1, [(0, X)])], X),
             ("H", 1, h_rots(0), H),
             ("CX", 2, cx_rots(0, 1), controlled_x(2, [0], 1)),
             ("CCX", 3, h_rots(2) + ccz_rots(0, 1, 2) + h_rots(2),
              controlled_x(3, [0, 1], 2))]
    for k in (0, 1, 2, 3, 5):
        target = np.diag([1, np.exp(-1j * np.pi / 2 ** k)])
        cases.append((f"Rz(k={k})", 1, [(True, k + 1, [(0, Z)])], target))
        cp = [(True, k + 2, [(0, Z)]), (True, k + 2, [(1, Z)]),
              (False, k + 2, [(0, Z), (1, Z)])]
        cases.append((f"ctrl Rz(k={k})", 2, cp,
                      np.diag([1, 1, 1, np.exp(-1j * np.pi / 2 ** k)])))
    for name, n, rots, expected in cases:
        error = float(np.max(np.abs(circuit_channel(n, rots) - superop([expected]))))
        assert error < 1e-12, (name, error)
        results[name] = {"channel_max_abs_error": error, "pass": True}

    # Inverse-call accounting, from shipped ex_Grover.qppm: n=3 gives one
    # Toffoli in andChain, called once forward and once in reverse by mcz.
    n = 3
    declared_t = 7 + max(0, max(0, n - 2) - 1) * 7
    actual_t = 2 * (n - 2) * 7
    assert declared_t == 7 and actual_t == 14
    results["inverse_call_magic_count"] = {"n": n, "declared": declared_t,
                                             "required_by_two_calls": actual_t}
    # Isolate consequences of treating the unknown !rev!andChain call as empty
    # in the existing Lean eventsStep consumer, granting other leaves exact.
    # Little-endian source addresses q0,q1,q2 and carry q3 here.
    state = 0b0011
    forward = state ^ (1 << 3)
    source_after_uncompute = forward ^ (1 << 3)
    events_after_missing_call = forward
    assert source_after_uncompute == 3 and events_after_missing_call == 11
    results["inverse_missing_consumer"] = {
        "input_basis": state, "source_output_basis": source_after_uncompute,
        "output_if_unresolved_call_is_dropped": events_after_missing_call,
        "scope": "conditional witness for Lean eventsStep; OCaml R1 explicitly refuses inverse"}
    results["exact_bound_mismatch"] = [
        {"n": n, "cst": c, "declared_exact_frames": n,
         "executed_frames": sum((c >> i) & 1 for i in range(n))}
        for n, c in ((4, 0), (3, 5), (4, 15))]
    return results


if __name__ == "__main__":
    result = run()
    text = json.dumps(result, indent=2)
    Path(__file__).with_suffix(".json").write_text(text + "\n", encoding="utf-8")
    print(text)
