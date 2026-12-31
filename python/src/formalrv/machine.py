"""`Machine`: the hardware a system program is timed and checked against."""

from __future__ import annotations

from dataclasses import dataclass, field, fields


def _amount(unit: str, default: int | None = None):
    if default is None:
        return field(metadata={"unit": unit})
    return field(default=default, metadata={"unit": unit})


def _entries(record) -> str:
    return ", ".join(
        f"{f.name}: {getattr(record, f.name)} {f.metadata['unit']}"
        for f in fields(record)
        if "unit" in f.metadata
    )


def machine_source(machine) -> str:
    """The text of a machine: a `Machine`, or a document with a paper's machine."""
    if not hasattr(machine, "source"):
        raise TypeError(f"{machine!r} is not a machine; start from frv.machines.EXAMPLE")
    return machine.source()


@dataclass(frozen=True, kw_only=True)
class Factory:
    """What one magic-state factory delivers, needs and takes."""

    output_qubits: int = _amount("total")
    workspace_qubits: int = _amount("total")
    latency: int = _amount("ns")
    gates: int = _amount("total", 1)
    decoders: int = _amount("total", 1)
    classical_data_bandwidth: int = _amount("bits/us")
    qubit_routing_bandwidth: int = _amount("qubits/us")

    def source(self) -> str:
        """The contract as it stands in a `.machine` file."""
        return f"spec factory:\n  resource {{ {_entries(self)} }}\n"


@dataclass(frozen=True, kw_only=True)
class Machine:
    """Capacities, bandwidths and latencies; every time is in nanoseconds."""

    qubits: int = _amount("total")
    decoders: int = _amount("total")
    factories: int = _amount("total")
    classical_data_bandwidth: int = _amount("bits/us")
    qubit_routing_bandwidth: int = _amount("qubits/us")
    ancilla_bandwidth: int = _amount("qubits/us")
    max_parallel_gates: int = _amount("total")
    gate1q_ns: int = _amount("ns")
    gate2q_ns: int = _amount("ns")
    measure_ns: int = _amount("ns")
    reset_ns: int = _amount("ns")
    route_latency_ns: int = _amount("ns")
    decoder_latency_ns: int = _amount("ns")
    magic_state_latency_ns: int = _amount("ns")
    pauli_frame_update_ns: int = _amount("ns")
    factory: Factory | None = None

    def source(self) -> str:
        """The machine as a `.machine` file."""
        text = f"machine {{ {_entries(self)} }}\n"
        return text if self.factory is None else text + self.factory.source()
