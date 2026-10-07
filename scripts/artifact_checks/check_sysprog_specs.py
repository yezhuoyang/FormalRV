#!/usr/bin/env python3
"""Check specification coverage, not resource admission, for every Examples .sysprog."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "scripts") not in sys.path:
    sys.path.append(str(ROOT / "scripts"))  # also when a test loads this file by path
from program_sources import iter_programs, read_program_bytes


def stage_text(path: Path, encoding: str = "utf-8") -> str:
    """`path.read_text(encoding)` of a program stage that may be a folder (scripts/program_sources.py)."""
    return read_program_bytes(path).decode(encoding).replace("\r\n", "\n").replace("\r", "\n")


TIMINGS = {
    "gate1q_ns": "gate1q", "gate2q_ns": "gate2q", "measure_ns": "measure",
    "reset_ns": "request_ancilla", "route_latency_ns": "transit",
    "decoder_latency_ns": "decode_syndrome", "magic_state_latency_ns": "request_magic",
    "pauli_frame_update_ns": "pauli_frame_update",
}
CAPACITIES = ("qubits", "factories", "max_parallel_gates", "decoders",
              "classical_data_bandwidth", "qubit_routing_bandwidth", "ancilla_bandwidth")
FACTORY = ("factory_output_qubits", "factory_workspace_qubits", "factory_latency_ns",
           "factory_gates", "factory_decoders", "factory_classical_bits_us",
           "factory_routing_qubits_us")

MACHINE_UNITS = {
    **{key: "total" for key in ("qubits", "factories", "decoders", "routes",
                               "max_parallel_gates", "decoder_count", "decoder_window_rounds")},
    **{key: "ns" for key in (*TIMINGS, "transport_ns", "ancilla_prep_ns")},
    **{key: "bits/us" for key in ("classical_data_bandwidth", "decoder_bandwidth", "bandwidth")},
    "qubit_routing_bandwidth": "qubits/us",
    "ancilla_bandwidth": "qubits/us",
    "classical_memory": "bits",
}


def machine_quantity(key: str, text: str) -> int:
    if key not in MACHINE_UNITS:
        raise ValueError(f"unknown machine field {key}")
    tokens = text.split()
    if len(tokens) == 1:
        raise ValueError(f"missing unit for {key}")
    if len(tokens) != 2:
        raise ValueError(f"expected value and explicit unit for {key}")
    number, unit = tokens
    if unit not in ("total", "ns", "us", "bits", "bits/us", "qubits/us"):
        raise ValueError(f"unknown unit {unit} for {key}")
    expected = MACHINE_UNITS[key]
    if unit != expected and not (expected == "ns" and unit == "us"):
        raise ValueError(f"wrong dimension {unit} for {key}; expected {expected}")
    if not re.fullmatch(r"[0-9]+", number):
        raise ValueError(f"expected nonnegative decimal integer for {key}")
    return int(number) * (1000 if unit == "us" else 1)


def resource_field(scope: str, key: str) -> tuple[str, str]:
    factory = {"output_qubits": ("factory_output_qubits", "qubits"),
               "workspace_qubits": ("factory_workspace_qubits", "qubits"),
               "latency": ("factory_latency_ns", "gate1q_ns"),
               "gates": ("factory_gates", "qubits"), "decoders": ("factory_decoders", "qubits"),
               "classical_data_bandwidth": ("factory_classical_bits_us", "classical_data_bandwidth"),
               "qubit_routing_bandwidth": ("factory_routing_qubits_us", "qubit_routing_bandwidth"),
               "classical_memory": ("factory_classical_memory_bits", "classical_memory")}
    if scope == "factory":
        if key not in factory:
            raise ValueError(f"unknown factory resource {key}")
        return factory[key]
    prefix = "" if scope == "program" else scope + "_"
    if key == "qubits":
        return prefix + "peak_qubits_max", "qubits"
    if key == "runtime":
        return prefix + "runtime_ns_max", "gate1q_ns"
    if key in ("pending_syndrome_bits", "returned_ancilla_qubits"):
        return prefix + key, "qubits"
    if key == "classical_memory":
        return prefix + "classical_memory_bits_max", "classical_memory"
    if scope != "program" and key in ("gates", "factories", "decoders",
            "classical_data_bandwidth", "qubit_routing_bandwidth", "ancilla_bandwidth"):
        return prefix + "reserved_" + key, (
            "qubits" if key in ("gates", "factories", "decoders") else key)
    legacy = ("bandwidth_bits_us", "runtime_ns", "peak_qubits", "peak_width", "peak_decoders",
              "peak_factories", "peak_routes", "peak_gates", "overlap")
    if scope == "program" and key in legacy:
        return key, ("gate1q_ns" if key == "runtime_ns" else
                     "classical_data_bandwidth" if key == "bandwidth_bits_us" else "qubits")
    raise ValueError(f"unknown resource {key} in spec {scope}")


def named_specs(text: str) -> tuple[dict, list, list]:
    fields, names, errors = {}, [], []
    pending = None
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if pending is not None:
            name, pending = pending, None
            match = re.fullmatch(r"resource\s+\{(.*)\}", line)
            if not raw[:1].isspace() or not match:
                errors.append(f"line {number}: spec {name} requires an indented resource clause")
                continue
            for entry in match[1].split(","):
                try:
                    key, value = entry.split(":", 1)
                    field, dimension = resource_field(name, key.strip())
                    if field in fields:
                        raise ValueError(f"duplicate resource {field}")
                    fields[field] = machine_quantity(dimension, value)
                except ValueError as error:
                    errors.append(f"line {number}: {error}")
            if name not in ("factory", "program"):
                service_keys = [name + "_reserved_" + key for key in
                                ("gates", "factories", "decoders", "classical_data_bandwidth",
                                 "qubit_routing_bandwidth", "ancilla_bandwidth")]
                if any(key in fields for key in service_keys) and not all(
                        key in fields for key in service_keys):
                    errors.append(f"line {number}: incomplete service profile in spec {name}")
        elif line.startswith("spec "):
            match = re.fullmatch(r"spec\s+([^\s:{}]+):", line)
            if not match:
                errors.append(f"line {number}: expected spec name:")
                continue
            pending = match[1]
            if pending in names:
                errors.append(f"line {number}: duplicate spec {pending}")
            names.append(pending)
        elif raw[:1].isspace() and line.startswith("resource "):
            errors.append(f"line {number}: orphan resource clause")
    if pending is not None:
        errors.append(f"spec {pending} missing resource clause")
    return fields, names, errors


def inspect(text: str) -> dict:
    # Machine blocks may span lines; each value still needs its own explicit unit.
    text = re.sub(r"(?m)^machine\s*\{[^}]*\}",
                  lambda match: " ".join(line.split("#", 1)[0].strip()
                                        for line in match[0].splitlines()), text)
    fields: dict[str, dict[str, int]] = {"machine": {}, "spec": {}}
    spec_fields, spec_names, errors = named_specs(text)
    fields["spec"] = spec_fields
    gadgets: list[str] = []
    holds: dict[str, int] = {}
    machine_blocks = 0
    header_factories = None
    cycle_ns = None
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        if line.startswith("# holds "):
            for key, value in re.findall(r"(\w+)=(\d+)", line):
                if key in holds:
                    errors.append(f"line {number}: duplicate hold {key}")
                holds[key] = int(value)
        if line.startswith("# schedule "):
            match = re.search(r"\bfactories=(\d+)\b", line)
            if match:
                header_factories = int(match[1])
        if line.startswith("# cycle = "):
            match = re.fullmatch(r"# cycle = (\d+) (ns|us|µs|ms|s)", line)
            if match:
                cycle_ns = int(match[1]) * {"ns": 1, "us": 1000, "µs": 1000,
                                           "ms": 1000000, "s": 1000000000}[match[2]]
        match = re.match(r"gadget\s+([^\s\[(]+)", line)
        if match:
            gadgets.append(match[1])
        line = line.split("#", 1)[0].strip()
        if line.startswith("spec "):
            continue
        match = re.match(r"^(machine|spec)\b", line)
        if not match:
            continue
        kind = match[1]
        machine_blocks += kind == "machine"
        block = re.fullmatch(r"(?:machine|spec)\s*\{(.*)\}", line)
        if not block:
            errors.append(f"line {number}: malformed {kind} block (use one line)")
            continue
        for entry in block[1].split(","):
            pair = re.fullmatch(r"\s*([^:\s,{}]+)\s*:\s*(.*?)\s*", entry)
            if not pair:
                errors.append(f"line {number}: malformed {kind} field {entry!r}")
                continue
            key = pair[1]
            try:
                if kind == "machine":
                    value = machine_quantity(key, pair[2])
                elif re.fullmatch(r"[0-9]+", pair[2]):
                    value = int(pair[2])
                else:
                    raise ValueError(f"malformed spec value {pair[2]!r}")
            except ValueError as error:
                errors.append(f"line {number}: {error}")
                continue
            if key in fields[kind]:
                errors.append(f"line {number}: duplicate {kind} field {key}")
            fields[kind][key] = value
    machine, spec = fields["machine"], fields["spec"]
    if machine_blocks != 1:
        errors.append(f"expected one machine block, found {machine_blocks}")
    for key in (*CAPACITIES, *TIMINGS):
        if key not in machine:
            errors.append(f"missing machine field {key}")
    # Program files carry no `#` comments by default (owner decision 2026-10-02): the machine block
    # is the source of the timings and factory count.  A `# holds`/`# schedule` header that is
    # present is still read, and must agree with it.
    if holds:
        for key, hold in TIMINGS.items():
            if hold not in holds or machine.get(key) != holds[hold]:
                errors.append(f"machine {key} must match # holds {hold}")
    if header_factories is not None and machine.get("factories") != header_factories:
        errors.append("machine factories must match # schedule factories")
    if cycle_ns is not None:
        errors.append("independent # cycle input is forbidden; QEC cycle duration is derived")
    if len(gadgets) != len(set(gadgets)):
        errors.append("duplicate gadget names")
    for name in spec_names:
        if name not in ("program", "factory") and name not in gadgets:
            errors.append(f"spec {name} has no matching gadget")
    if any(name in gadgets for name in ("program", "factory")):
        errors.append("program and factory are reserved specification scopes")
    for scope in [""] + [name + "_" for name in gadgets]:
        for suffix in ("peak_qubits_max", "runtime_ns_max"):
            if scope + suffix not in spec:
                errors.append(f"missing spec field {scope + suffix}")
    for key in FACTORY:
        if key not in spec:
            errors.append(f"missing factory assumption {key}")
    if spec.get("factory_latency_ns") != machine.get("magic_state_latency_ns"):
        errors.append("factory latency assumption must match this machine's magic hold")
    missing_profiles = [name for name in gadgets if not all(
        name + "_reserved_" + axis in spec for axis in (
            "gates", "factories", "decoders", "classical_data_bandwidth",
            "qubit_routing_bandwidth", "ancilla_bandwidth"))]
    return {"gadgets": gadgets, "gadgets_without_service_profiles": missing_profiles,
            "machine": machine, "cycle_ns": cycle_ns,
            "spec_fields": spec, "errors": errors}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT / "FormalRV/Examples")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    files = iter_programs(args.root, "*.sysprog")
    rows = []
    for path in files:
        row = {"path": str(path.relative_to(args.root)),
               **inspect(stage_text(path, "utf-8-sig"))}
        if path.with_suffix(".qppm").exists():
            row["errors"].extend(check_input(path.with_suffix(".machine"), row))
            qec = path.with_suffix(".qec")
            if not qec.exists():
                row["errors"].append("missing QEC artifact for program-body comparison")
            else:
                row["errors"].extend(check_program_body(stage_text(qec, "utf-8-sig"),
                                                       stage_text(path, "utf-8-sig")))
        rows.append(row)
    failures = sum(bool(row["errors"]) for row in rows)
    for row in rows:
        for error in row["errors"]:
            print(f"{row['path']}: {error}", file=sys.stderr)
    if args.json:
        args.json.write_text(json.dumps({"files": len(files), "failures": failures,
                                        "listings": rows}, indent=2) + "\n", encoding="utf-8")
    if not files:
        print("No .sysprog files found; refusing empty coverage.", file=sys.stderr)
        return 1
    print(f"Specification coverage: {len(files)} files, "
          f"{sum(len(row['gadgets']) for row in rows)} gadgets, {failures} incomplete files.")
    print(f"Gadgets without complete service profiles: "
          f"{sum(len(row['gadgets_without_service_profiles']) for row in rows)}; "
          "calls to these cannot pass strict service admission.")
    print("Coverage checks declarations and timing consistency; it does not prove resource admission.")
    return int(failures != 0)


def check_program_body(qec: str, system: str) -> list[str]:
    """Catch an erased checked-in program. Full parsing/lowering is checked separately."""
    def body(text: str) -> list[str]:
        lines = text.splitlines()
        headers = [i for i, line in enumerate(lines) if line.startswith("program[")]
        if len(headers) != 1:
            raise ValueError("expected exactly one explicit program header")
        result = []
        for line in lines[headers[0] + 1:]:
            content = line.split("#", 1)[0].strip()
            if not content:
                continue
            if not line[:1].isspace():
                break
            result.append(content)
        if not result:
            raise ValueError("program body is missing")
        return result

    try:
        source_body, target_body = body(qec), body(system)
    except ValueError as error:
        return [f"program preservation: {error}"]
    if source_body != ["skip"] and target_body == ["skip"]:
        return ["program preservation: nonempty QEC program was replaced by skip"]
    if source_body == ["skip"] and target_body != ["skip"]:
        return ["program preservation: empty QEC program acquired an executable body"]
    return []


def check_input(path: Path, listing: dict) -> list[str]:
    """A compiled example's input and printed machine must describe the same target."""
    if not path.exists():
        return [f"missing compiler machine input {path.name}"]
    text = "\n".join(line.split("#", 1)[0] for line in
                     path.read_text(encoding="utf-8-sig").splitlines())
    blocks = re.findall(r"machine\s*\{([^}]*)\}", text)
    if len(blocks) != 1:
        return [f"{path.name}: expected one machine input declaration"]
    fields = {}
    errors = []
    for token in blocks[0].split(","):
        pair = re.fullmatch(r"\s*([^:\s]+)\s*:\s*(.*?)\s*", token, re.S)
        if not pair:
            errors.append(f"{path.name}: malformed input field {token}")
            continue
        if pair[1] in fields:
            errors.append(f"{path.name}: duplicate input field {pair[1]}")
        try:
            fields[pair[1]] = machine_quantity(pair[1], pair[2])
        except ValueError as error:
            errors.append(f"{path.name}: {error}")
    fields = {TIMINGS.get(key, {"decoder_latency_ns": "react"}.get(key, key)): value
              for key, value in fields.items()}
    if "decode_syndrome" in fields:
        fields["react"] = fields["decode_syndrome"]
    for printed, source in {**{key: key for key in CAPACITIES}, **TIMINGS}.items():
        if source not in fields or fields[source] != listing["machine"].get(printed):
            errors.append(f"{path.name}: input {source} disagrees with printed {printed}")
    if "react" not in fields:
        errors.append(f"{path.name}: missing decoder latency")
    factory_fields, _, factory_errors = named_specs(path.read_text(encoding="utf-8"))
    errors.extend(factory_errors)
    for key in FACTORY:
        if factory_fields.get(key) != listing["spec_fields"].get(key):
            errors.append(f"{path.name}: factory contract {key} disagrees with listing")
    return errors


if __name__ == "__main__":
    raise SystemExit(main())
