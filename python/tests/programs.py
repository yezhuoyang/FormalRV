"""One program at each layer, used by several tests."""

from formalrv import (
    IDENTITY,
    PLUS,
    T_STATE,
    ZERO,
    Prog,
    Qec,
    Qppm,
    Sys,
    X,
    Z,
    anc,
    ancilla,
    c,
    data,
    dim,
    ite,
    ket,
    logic,
    logic_ancilla,
    m,
    minus,
    pr,
    q,
    surface,
    syndrome,
    total,
)


def reset() -> Prog:
    """`FormalRV/Examples/MeasureReset/reset.prog`."""
    prog = Prog()
    prog.code(surface(d=3))

    @prog.program
    def reset():
        prog.wires(q=1, c=1)
        prog.measure(0, into=c[0])
        with prog.when(c[0]):
            prog.x(0)

    @prog.spec(reset)
    def _():
        b = prog.forall(b=2)
        prog.requires(1 <= dim)
        prog.assumes(ket(b, q[0]))
        prog.ensures(ket(0, q[0]) & (c[0] == b))
        prog.outcomes(pr(c[0] == b) == 1)
        prog.resource(
            toffoli=0, t=0, clifford=1, rot=0, meas=1, depth=2, toffdepth=0, ops=2, qubits=1
        )

    return prog


def deutsch_jozsa() -> tuple:
    """The Deutsch-Jozsa program with its size `n` and hidden string `a`."""
    prog = Prog()
    n, a = prog.param.n, prog.param.a

    @prog.map
    def id():
        return lambda i: i

    @prog.define
    def bit(e, k):
        return (e >> k) % 2

    @prog.define
    def ones(n, a):
        return total(n, lambda i: bit(a, i))

    @prog.define
    def layers(n, a):
        return ite(ones(n, a) == 0, 4, ones(n, a) + 5)

    @prog.gadget
    def oracle(n, a):
        prog.wires(q=n + 1)
        with prog.loop(0, n) as i:
            with prog.if_((a >> i) % 2 == 1):
                prog.cx(i, n)

    @prog.program
    def dj():
        prog.wires(q=n + 1, c=n)
        with prog.loop(0, n) as i:
            prog.h(i)
        prog.x(n)
        prog.h(n)
        prog.call(oracle, n, a, at=id())
        with prog.loop(0, n) as i:
            prog.h(i)
        with prog.loop(0, n) as i:
            prog.measure(i, into=c[i])
            with prog.when(c[i]):
                prog.x(i)

    @prog.spec(dj)
    def _():
        prog.requires(0 < n, n + 1 + n <= dim, a < 2**n)
        prog.assumes(ket(0, q[0 : n + 1]))
        prog.ensures(ket(0, q[0:n]) * minus(q[n]))
        prog.outcomes(pr(c[0:n] == a) == 1)
        prog.resource(
            toffoli=0,
            t=0,
            clifford=3 * n + 2 + ones(n, a),
            rot=0,
            meas=n,
            depth=layers(n, a),
            qubits=n + 1,
        )

    return prog, n, a


def joint_measurement() -> Qppm:
    """Two T states used by joint measurements, then one X X measurement."""
    qppm = Qppm()
    qppm.code(surface(d=3))

    @qppm.gadget
    def use_port(wire, port, record):
        qppm.prepare(T_STATE, into=anc[port])
        qppm.measure(Z(q[wire]) * Z(anc[port]), into=m[record])
        qppm.measure(X(anc[port]), into=m[record + 1])
        with qppm.when(m[record + 1]):
            qppm.frame(Z(q[wire]))

    @qppm.program
    def main():
        qppm.wires(q=2, c=2)
        with qppm.loop(0, 2) as i:
            qppm.call(use_port, i, i, 2 * i, at=IDENTITY)
        qppm.measure(X(q[0]) * X(q[1]), into=c[0])

    return qppm


def read_z() -> Qec:
    """Logical Z of one distance-3 block, measured by lattice surgery."""
    qec = Qec(surface(d=3))

    @qec.program
    def main():
        qec.registers(blocks=1, c=6, ancilla=31)
        qec.alloc(ancilla[0:1])
        qec.prepare(PLUS, into=ancilla[0:1])
        qec.alloc(ancilla[1:7])
        seam = qec.merge(Z(logic[0]), link=ancilla[0:1], checks=ancilla[1:7], into=c[0:6])
        qec.extract(seam, rounds=3, using=ancilla[7:31], into=syndrome[0:24])
        qec.decode(syndrome[0:24], rounds=3)
        qec.decode(c[0:6], rounds=3)
        qec.split(seam)
        qec.frame(X(logic[0]), on=c[4:6])

    return qec


def bell_blocks(gate: str = "cx") -> Qec:
    """Two blocks joined by a transversal gate, one round of checks each, then read in Z."""
    qec = Qec(surface(d=3))

    @qec.gadget
    def link(a):
        qec.registers(blocks=2, ancilla=16)
        getattr(qec, gate)(logic[a], logic[a + 1])
        for k in (0, 8):
            block = logic[a + k // 8]
            qec.extract(block, rounds=1, using=ancilla[k : k + 8], into=syndrome[k : k + 8])
            qec.decode(syndrome[k : k + 8], rounds=1)

    @qec.program
    def main():
        qec.registers(blocks=2, c=6, ancilla=16)
        qec.prepare(PLUS, into=logic[0])
        qec.prepare(ZERO, into=logic[1])
        qec.call(link, 0)
        for k in (0, 3):
            qec.measure(Z(logic[k // 3]), into=c[k : k + 3])
            qec.decode(c[k : k + 3], rounds=1)

    return qec


def two_t_states() -> Qec:
    """`joint_measurement` as the compiler writes it on blocks: a gadget that uses one T state."""
    qec = Qec(surface(d=3))

    def surgery(product, *, at, to, checks, ports):
        """One joint measurement; its registers start at the four given places."""
        qec.alloc(ancilla[at : at + 1])
        qec.prepare(PLUS, into=ancilla[at : at + 1])
        qec.alloc(ancilla[at + 1 : at + 7])
        link, band = ancilla[at : at + 1], ancilla[at + 1 : at + 7]
        seam = qec.merge(product, link=link, checks=band, into=c[to : to + 6], proved=True)
        syndromes = syndrome[checks : checks + 24 * ports]
        qec.extract(seam, rounds=3, using=ancilla[at + 7 : at + 7 + 24 * ports], into=syndromes)
        qec.decode(syndromes, rounds=3)
        qec.decode(c[to : to + 6], rounds=3)
        qec.split(seam)

    @qec.gadget
    def use_port(wire):
        qec.registers(blocks=2, c=72, ancilla=86, logical_ancilla=2)
        qec.alloc(logic_ancilla[0:1])
        qec.magic(T_STATE, into=logic_ancilla[0:1])
        surgery(Z(logic[wire]) * Z(logic_ancilla[0]), at=0, to=0, checks=0, ports=2)
        surgery(X(logic_ancilla[0]), at=55, to=6, checks=48, ports=1)
        qec.frame(Z(logic[wire]), on=c[10:12])

    @qec.program
    def main():
        qec.registers(blocks=2, c=192, ancilla=227, logical_ancilla=2)
        with qec.loop(0, 2) as i:
            qec.call(
                use_port, i, ancilla=i * 86, logical_ancilla=i, syndrome=i * 72, records=i * 12
            )
        surgery(X(logic[0]) * X(logic[1]), at=172, to=24, checks=144, ports=2)

    return qec


def move() -> Qec:
    """Block 0 moved to block 1: a joint measurement, then a read whose record is stored."""
    qec = Qec(surface(d=3))

    @qec.program
    def main():
        qec.registers(blocks=2, c=9, ancilla=55)
        qec.prepare(ZERO, into=logic[1])
        qec.alloc(ancilla[0:1])
        qec.prepare(PLUS, into=ancilla[0:1])
        qec.alloc(ancilla[1:7])
        product = X(logic[0]) * X(logic[1])
        link, band = ancilla[0:1], ancilla[1:7]
        seam = qec.merge(product, link=link, checks=band, into=c[0:6], proved=True)
        qec.extract(seam, rounds=3, using=ancilla[7:55], into=syndrome[0:48])
        qec.decode(syndrome[0:48], rounds=3)
        qec.decode(c[0:6], rounds=3)
        qec.split(seam)
        qec.frame(Z(logic[1]), on=c[4:6])
        qec.measure(Z(logic[0]), into=c[6:9])
        qec.decode(c[6:9], rounds=1)
        kept = qec.store(c[6:9], into=c[0])
        with qec.when(kept):
            qec.frame(X(logic[1]))

    return qec


def bell(machine) -> Sys:
    """Two physical qubits entangled and measured."""
    sys = Sys(machine)

    @sys.program
    def main():
        sys.registers(data=2, c=2)
        sys.route(data[0], data[1], at=0)
        sys.h(data[0], at=1000)
        sys.cnot(data[0], data[1], at=1025)
        sys.measure_z(data[0], into=c[0], at=1075)
        sys.measure_z(data[1], into=c[1], at=1625)

    @sys.spec(main)
    def _():
        sys.resource(qubits=2, runtime=2175)

    return sys


def timed(machine) -> Sys:
    """Three physical qubits: a timed gadget, a T state from a factory and a record parity."""
    sys = Sys(machine)

    @sys.gadget
    def flip(k):
        sys.registers(data=3, c=4, duration=75)
        sys.x(data[k], at=0)
        sys.s(data[k], at=25)
        sys.sdg(data[k], at=50)

    @sys.program
    def main():
        sys.registers(data=3, c=4, ancilla=828)
        with sys.loop(0, 3, every=0) as i:
            sys.h(data[i], at=0)
        sys.route(data[0], data[1], at=25)
        sys.cy(data[0], data[1], at=1025)
        sys.request_ancilla(ancilla[0:9], at=1075)
        sys.request_magic(T_STATE, into=ancilla[0:9], workspace=ancilla[9:828], at=1325)
        sys.release_ancilla(ancilla[0:828], at=136325)
        sys.call(flip, 2, at=136325)
        with sys.loop(0, 3, every=0) as i:
            sys.measure_z(data[i], into=c[i], at=136500)
        sys.decode(c[0:3], rounds=1, at=137050)
        sys.parity(3, lambda v: (c[v], 5 // 2**v % 2), into=c[3], at=147050)
        sys.frame(X(data[1]), on=c[3], at=147075)
        sys.frame(Z(data[2]), at=147100)

    @sys.spec(flip)
    def _():
        sys.resource(qubits=3, runtime=75)

    @sys.spec(main)
    def _():
        sys.resource(qubits=831, runtime=147125, factories=1, decoders=1)

    return sys
