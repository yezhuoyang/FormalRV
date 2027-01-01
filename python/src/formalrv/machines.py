"""Machines to start from.  `dataclasses.replace(machines.EXAMPLE, qubits=20_000)` varies one.

`EXAMPLE` is for blocks of nine qubits, the surface code at distance 3; `example(25)` is the same
machine for blocks of 25, with more qubits and higher data rates."""

from __future__ import annotations

from dataclasses import replace

from .machine import Factory, Machine

EXAMPLE_FACTORY = Factory(
    output_qubits=9,
    workspace_qubits=819,
    latency=135000,
    classical_data_bandwidth=8,
    qubit_routing_bandwidth=2,
)

EXAMPLE = Machine(
    qubits=9739,
    decoders=5,
    factories=1,
    classical_data_bandwidth=128,
    qubit_routing_bandwidth=16,
    ancilla_bandwidth=64,
    max_parallel_gates=1,
    gate1q_ns=25,
    gate2q_ns=50,
    measure_ns=550,
    reset_ns=250,
    route_latency_ns=1000,
    decoder_latency_ns=10000,
    magic_state_latency_ns=135000,
    pauli_frame_update_ns=25,
    factory=EXAMPLE_FACTORY,
)


QUBITS = ("qubits", "output_qubits", "workspace_qubits")
RATES = ("classical_data_bandwidth", "qubit_routing_bandwidth", "ancilla_bandwidth")


def example(block: int) -> Machine:
    """`EXAMPLE` for a code with `block` data qubits: 25 for the surface code at distance 5.

    Its qubits and its data rates grow with the block; its latencies stay.  A block of fewer than
    nine qubits has the data rates of `EXAMPLE`.
    """

    def grown(record, **others):
        for names, size in ((QUBITS, block), (RATES, max(block, 9))):
            kept = [name for name in names if hasattr(record, name)]
            others |= {name: -(-getattr(record, name) * size // 9) for name in kept}
        return replace(record, **others)

    return grown(EXAMPLE, factory=grown(EXAMPLE_FACTORY))


NARROW_LINK = replace(EXAMPLE, classical_data_bandwidth=64)

EIGHT_QUBITS = Machine(
    qubits=8,
    decoders=2,
    factories=2,
    classical_data_bandwidth=32,
    qubit_routing_bandwidth=4,
    ancilla_bandwidth=10,
    max_parallel_gates=2,
    gate1q_ns=100,
    gate2q_ns=200,
    measure_ns=300,
    reset_ns=1000,
    route_latency_ns=1000,
    decoder_latency_ns=2000,
    magic_state_latency_ns=5000,
    pauli_frame_update_ns=50,
    factory=Factory(
        output_qubits=1,
        workspace_qubits=2,
        latency=5000,
        classical_data_bandwidth=1,
        qubit_routing_bandwidth=1,
    ),
)

# As the Explorer offers them: identifier, machine, title, description.
PRESETS = (
    (
        "profile",
        EXAMPLE,
        "Example machine · 9,739 qubits",
        "The timing profile of FormalRV’s small examples: 25 ns gates, 550 ns measurement, "
        "10 µs decoding, one magic-state factory.",
    ),
    (
        "narrow",
        NARROW_LINK,
        "Narrow classical link · 64 bits/µs",
        "The example machine with half the classical data bandwidth.",
    ),
    (
        "test",
        EIGHT_QUBITS,
        "Test machine · 8 qubits",
        "An artificial machine with round numbers: 100 ns gates, 300 ns measurement, "
        "2 µs decoding, two gate slots, two decoders, two factories.",
    ),
)
