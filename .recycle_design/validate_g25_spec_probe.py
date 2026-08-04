#!/usr/bin/env python3
"""
SPEC PROBE for the Lean `AccumSpecAll` design.

The Lean spec currently says a gadget maps

    enc e a  ->  enc e ((a + c e) % M)

with ONE encoding `enc : exponent -> accumulator -> machine state`.  That is only meaningful if, at
the program points where the spec is applied, the machine state really IS a function of
(exponent, accumulator) and of nothing else.

This script measures that on the exact simulator of `validate_g25_vent_phase.py`, at two candidate
granularities:

  (A) ROUND boundaries      — after `unloop2` for each prime i
  (B) WINDOW boundaries     — after each `loop4` window gadget, inside a round

At each point it collects, for every basis state of the superposition, the tuple

    (e, resultValue, everything-else)

and asks:
  Q1  is `everything-else` a function of `e` alone?      (if not: `enc e a` is not enough)
  Q2  is it the SAME function at every point?            (if not: `enc` must be POINT-INDEXED)
  Q3  is the state determined by (e, resultValue)?       (the property the Lean spec assumes)

Run:  python validate_g25_spec_probe.py
"""

from __future__ import annotations

import sys

import validate_g25_vent_phase as V


def probe(config_name: str = "tiny", seed: int = 5) -> dict:
    conf = V.CONFIGS[config_name]()
    brk = V.Broken("none")
    import random
    qpu = V.QPU(random.Random(seed))
    Q_exponent = qpu.alloc_quint(conf.m, scatter=True, scatter_range=1 << conf.m)
    Q_dlog = qpu.alloc_quint(conf.len_dlog_accumulator)
    Q_result = qpu.alloc_quint(conf.len_accumulator + 1, scatter=True,
                               scatter_range=1 << conf.mask_bits)
    vent = [V.VentTable([0] * (1 << conf.window1)) for _ in range(conf.num_windows1)]

    snapshots: list[tuple[str, list[tuple]]] = []

    def snap(label: str) -> None:
        """Record (e, resultValue, other-live-wires) for every basis state."""
        keep = set(Q_exponent.qids) | set(Q_result.qids)
        others = sorted(q for q in qpu.live if q not in keep)
        rows = []
        for k, a in qpu.state.items():
            if abs(a) <= 1e-12:
                continue
            rows.append((Q_exponent.val(k), Q_result.val(k),
                         tuple((k >> q) & 1 for q in others)))
        snapshots.append((label, rows))

    snap("start")
    for i in range(len(conf.periods)):
        p = conf.periods[i]
        V.loop1(qpu, Q_dlog, Q_exponent, conf, i, vent)
        Qc = V.loop2(qpu, Q_dlog, p - 1, p.bit_length())
        Qres = V.loop3(qpu, conf, Qc, i, brk)
        # (B) WINDOW boundaries: step through loop4 one window at a time
        trunc = conf.truncated_modulus
        for j in range(conf.num_windows4):
            Q_k = Qres[j * conf.window4:][: conf.window4]
            table = conf.lookup4[(i, j)].venting_into_new_table()
            table2 = [trunc - v for v in table.table]
            qpu.lookup_add(Q_result, table, Q_k, -1, f"loop4[i={i},j={j}]")
            Q_result[:-1].add_const_controlled(Q_result[-1], trunc)
            lo, addr = Q_result[:-1], Q_k
            if Q_result[-1].mx_rz():
                qpu.z(lambda k: lo.val(k) >= table2[addr.val(k)])
            vv = table.vent
            qpu.z(lambda k: vv.bits[addr.val(k)] == 1)
            snap(f"window i={i} j={j}")
        V.unloop3(qpu, Qres, conf, Qc, i, brk)
        V.unloop2(qpu, Q_dlog, p - 1, p.bit_length())
        snap(f"ROUND end i={i}")

    V.loop1(qpu, Q_dlog, Q_exponent, conf, len(conf.periods), vent)
    Q_dlog.del_by_equal_to(0)
    for j in range(conf.num_windows1):
        Q_k = Q_exponent[j * conf.window1:][: conf.window1]
        vj = vent[j]
        qpu.z(lambda k, vj=vj, Q_k=Q_k: vj.bits[Q_k.val(k)] == 1)
    snap("FINAL")

    return {"conf": conf, "snapshots": snapshots}


def analyse(res: dict) -> int:
    snaps = res["snapshots"]
    print(f"{len(snaps)} program points probed\n")

    fail = 0
    per_point_fn: dict[str, dict[int, tuple]] = {}

    print("Q1  is the rest of the machine a function of the EXPONENT alone, at each point?")
    for label, rows in snaps:
        byE: dict[int, set] = {}
        for e, _v, other in rows:
            byE.setdefault(e, set()).add(other)
        bad = {e: o for e, o in byE.items() if len(o) > 1}
        ok = not bad
        if not ok:
            fail += 1
        print(f"   [{'OK  ' if ok else 'FAIL'}] {label:<20} "
              f"{len(rows)} states, {len(byE)} exponents"
              + ("" if ok else f"  <-- exponent {next(iter(bad))} has {len(next(iter(bad.values())))} "
                               f"different rest-states"))
        if ok:
            per_point_fn[label] = {e: next(iter(o)) for e, o in byE.items()}

    print("\nQ2  is it the SAME function at every point?  (if not, `enc` must be POINT-INDEXED)")
    labels = list(per_point_fn)
    if len(labels) >= 2:
        base = per_point_fn[labels[0]]
        differing = [l for l in labels[1:]
                     if any(per_point_fn[l].get(e) != base.get(e) for e in base)]
        if differing:
            print(f"   [DIFFER] {len(differing)}/{len(labels)-1} later points disagree with "
                  f"'{labels[0]}'")
            print(f"            e.g. '{differing[0]}'")
            for e in sorted(base)[:3]:
                print(f"              e={e}: {base[e]}  vs  {per_point_fn[differing[0]][e]}")
            print("   => a SINGLE `enc e a` CANNOT describe all these points.")
        else:
            print("   [SAME] one function suffices at every point.")

    print("\nQ3  is the machine state determined by (exponent, resultValue)?")
    for label, rows in snaps:
        seen: dict[tuple, set] = {}
        for e, v, other in rows:
            seen.setdefault((e, v), set()).add(other)
        bad = {k: o for k, o in seen.items() if len(o) > 1}
        ok = not bad
        if not ok:
            fail += 1
        print(f"   [{'OK  ' if ok else 'FAIL'}] {label:<20} "
              f"{len(seen)} (e,result) pairs" + ("" if ok else "  <-- NOT determined"))
    return fail


def main() -> int:
    print("=" * 92)
    print("SPEC PROBE — is the machine state a function of (exponent, accumulator)?")
    print("=" * 92)
    total = 0
    for name in ("tiny", "tiny2"):
        print(f"\n### config {name} ###")
        total += analyse(probe(name))
    print("\n" + "=" * 92)
    print("Q1/Q3 failures:", total)
    return 0


if __name__ == "__main__":
    sys.exit(main())
