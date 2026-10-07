"""A listing description and its three printed forms (loop, flat_calls, flat_inline).

Statements carry their expressions in holes: `H  data[<<2*k + 1>>]`.  The loop form prints the
expression, a written-out form prints its value at the trip.  No form contains a `#` comment.
"""
from dataclasses import dataclass, field
from typing import List, Optional, Union

from .expr import bare, evaluate, fill

NL = chr(10)

MACHINE = dict(qubits=100000, factories=2, max_parallel_gates=100000, decoders=6400,
               classical_data_bandwidth=320000, qubit_routing_bandwidth=40000, ancilla_bandwidth=100000000,
               gate1q_ns=25, gate2q_ns=50, measure_ns=300, reset_ns=250, route_latency_ns=100,
               decoder_latency_ns=2000, magic_state_latency_ns=5000, pauli_frame_update_ns=40)
_UNITS = dict(qubits='total', factories='total', max_parallel_gates='total', decoders='total',
              classical_data_bandwidth='bits/us', qubit_routing_bandwidth='qubits/us', ancilla_bandwidth='qubits/us')
_FACTORY = ('spec factory:' + NL + '  resource { output_qubits: 1 total, workspace_qubits: 2 total, latency: 5000 ns, '
            'gates: 1 total, decoders: 1 total, classical_data_bandwidth: 1 bits/us, qubit_routing_bandwidth: 1 qubits/us }' + NL)


@dataclass
class Op:
    """A primitive statement at time `t` (an expression) of its frame's trip."""
    t: Union[int, str]
    text: str


@dataclass
class Call:
    t: Union[int, str]
    gadget: str
    args: List[Union[int, str]]


@dataclass
class Loop:
    """`for lo <= var < hi every period ns:`; with `step` (an expression that may read `var`) a step loop."""
    var: str
    lo: int
    hi: int
    period: int
    body: list
    step: Optional[str] = None


@dataclass
class Gadget:
    name: str
    formals: List[str]
    span: int
    body: list
    spec: Optional[str] = None        # the text after `resource`, braces included


@dataclass
class Case:
    name: str
    body: list
    gadgets: List[Gadget] = field(default_factory=list)
    data: int = 64
    ancilla: int = 1000
    records: int = 64
    syndrome: int = 0
    machine: dict = field(default_factory=lambda: dict(MACHINE))
    runtime: int = 1000000000
    tables: dict = field(default_factory=dict)       # explicit tables: name -> list of naturals
    meta: dict = field(default_factory=dict)

    # ---- printing ----
    def _header(self):
        m = self.machine
        fields = ', '.join('%s: %d %s' % (k, m[k], _UNITS.get(k, 'ns')) for k in m)
        return 'machine { ' + fields + ' }' + NL + _FACTORY

    def _registers(self):
        return '[data: %d, ancilla: %d, c: %d, syndrome: %d]' % (self.data, self.ancilla, self.records, self.syndrome)

    def _program(self, lines):
        return ('spec program:' + NL + '  resource { qubits: %d total, runtime: %d ns }' % (self.machine['qubits'], self.runtime) + NL +
                'program' + self._registers() + ':' + NL + ''.join(l + NL for l in lines))

    def _gadgets(self):
        out = []
        for g in self.gadgets:
            if g.spec:
                out.append('spec %s:' % g.name + NL + '  resource ' + g.spec + NL)
            out.append('gadget %s%s(%s) spans %d ns:' % (g.name, self._registers(), ', '.join(g.formals), g.span) + NL +
                       ''.join(l + NL for l in _symbolic(g.body, 1)))
        return ''.join(out)

    def inputs(self):
        """The --inputs file text, or None."""
        if not self.tables:
            return None
        return NL.join('%s=[%s]' % (k, ','.join(str(x) for x in v)) for k, v in self.tables.items()) + NL

    def loop(self):
        return self._header() + self._gadgets() + self._program(_symbolic(self.body, 1))

    def flat_calls(self):
        """Program-level loops unrolled; calls kept, with numbers for arguments."""
        return self._header() + self._gadgets() + self._program(
            ['  @%d ns  %s' % (t, text) for t, text in self.events(inline=False)])

    def flat_inline(self):
        """Everything written out: no loop, no call, no gadget."""
        return self._header() + self._program(['  @%d ns  %s' % (t, text) for t, text in self.events(inline=True)])

    # ---- the written-out statements ----
    def events(self, inline=True):
        """(time, statement) of every primitive (and, with inline=False, every program-level call), in source order."""
        gadgets = {g.name: g for g in self.gadgets}
        out = []

        def walk(body, env, t0):
            for s in body:
                if isinstance(s, Op):
                    out.append((t0 + evaluate(s.t, env, self.tables), fill(s.text, env, self.tables)))
                elif isinstance(s, Call):
                    at = t0 + evaluate(s.t, env, self.tables)
                    args = [evaluate(a, env, self.tables) for a in s.args]
                    if inline:
                        g = gadgets[s.gadget]
                        walk(g.body, dict(zip(g.formals, args)), at)
                    else:
                        out.append((at, 'call %s(%s)' % (s.gadget, ', '.join(str(a) for a in args))))
                elif isinstance(s, Loop):
                    offset = 0
                    for v in range(s.lo, s.hi):
                        inner = dict(env)
                        inner[s.var] = v
                        walk(s.body, inner, t0 + offset)
                        offset += s.period if s.step is None else evaluate(s.step, inner, self.tables)
                else:
                    raise TypeError(s)
        walk(self.body, {}, 0)
        # by time; statements of one instant keep their source order (trip order), so an earlier
        # trip's release precedes a later trip's request at the same instant
        return sorted(out, key=lambda e: e[0])


def _symbolic(body, depth):
    pad = '  ' * depth
    lines = []
    for s in body:
        if isinstance(s, Op):
            lines.append('%s@%s ns  %s' % (pad, s.t, bare(s.text)))
        elif isinstance(s, Call):
            lines.append('%s@%s ns  call %s(%s)' % (pad, s.t, s.gadget, ', '.join(str(a) for a in s.args)))
        elif isinstance(s, Loop):
            if s.step is None:
                lines.append('%sfor %d <= %s < %d every %d ns:' % (pad, s.lo, s.var, s.hi, s.period))
            else:
                lines.append('%sfor %d <= %s < %d step %s ns:' % (pad, s.lo, s.var, s.hi, s.step))
            lines.extend(_symbolic(s.body, depth + 1))
        else:
            raise TypeError(s)
    return lines
