"""Shared fixtures: the example machine, and skipping where the compiler is not installed."""

import pytest

from formalrv import Factory, Machine, ToolchainError
from formalrv.toolchain import locate


@pytest.fixture
def machine():
    return Machine(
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
        factory=Factory(
            output_qubits=9,
            workspace_qubits=819,
            latency=135000,
            classical_data_bandwidth=8,
            qubit_routing_bandwidth=2,
        ),
    )


@pytest.fixture
def toolchain():
    try:
        for stage in ("formalrv-qppm", "formalrv-qec", "formalrv-sys", "formalrv-vm"):
            locate(stage)
    except ToolchainError as missing:
        pytest.skip(str(missing))
