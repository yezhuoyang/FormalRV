#!/usr/bin/env python3
"""Exercise the real compiler's required machine input and regeneration behavior."""
import argparse
import re
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    args = parser.parse_args()
    executable = args.compiler.resolve()
    profile = (ROOT / "FormalRV/Examples/DJ/DJ.machine").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="formalrv-machine-input-") as directory:
        work = Path(directory).resolve()
        assert work.parent == Path(tempfile.gettempdir()).resolve()
        source = work / "input.qppm"
        source.write_text((ROOT / "compiler/examples/tinject.qppm").read_text(encoding="utf-8"),
                          encoding="utf-8")
        full, partial, changed = [work / (name + ".machine")
                                  for name in ("full", "partial", "changed")]
        full.write_text(profile, encoding="utf-8")
        partial.write_text("machine { gate1q_ns: 25 ns }\n", encoding="utf-8")
        changed.write_text(profile.replace("reset_ns: 250 ns", "reset_ns: 500 ns")
                           .replace("workspace_qubits: 819 total", "workspace_qubits: 18 total"), encoding="utf-8")

        def run(arguments, accepted=True):
            result = subprocess.run([str(executable), *map(str, arguments)], capture_output=True,
                                    text=True, encoding="utf-8", cwd=ROOT)
            assert (result.returncode == 0) == accepted, result.stdout + result.stderr
            return result

        for name, machine, accepted in (("missing", None, False), ("partial", partial, False),
                                        ("explicit", full, True), ("changed", changed, True)):
            target = work / (name + ".qec")
            arguments = ["sys", source, "-o", target]
            if machine:
                arguments += ["--machine", machine]
            run(arguments, accepted)
            assert target.with_suffix(".sysprog").exists() == accepted
        first = (work / "explicit.sysprog").read_text(encoding="utf-8")
        second = (work / "changed.sysprog").read_text(encoding="utf-8")
        assert "reset_ns: 250" in first and "reset_ns: 500" in second
        assert "ancilla_bandwidth: 64 qubits/us" in first
        assert "workspace_qubits: 819 total" in first and "workspace_qubits: 18 total" in second
        assert "cycle_ns" not in first and "factory_tiles" not in first and "# cycle" not in first
        assert first.count("spec factory:") == 1
        ops = lambda text: [line for line in text.splitlines() if line.lstrip().startswith("@")]
        assert ops(first) != ops(second), "machine changed only metadata"

        for name, old, new, message in (
                ("ancilla_missing", ", ancilla_bandwidth: 64 qubits/us", "", "ancilla_bandwidth"),
                ("ancilla_units", "ancilla_bandwidth: 64 qubits/us",
                 "ancilla_bandwidth: 64 bits/us", "wrong dimension"),
                ("unitless", "reset_ns: 250 ns", "reset_ns: 250", "missing unit"),
                ("dimension", "reset_ns: 250 ns", "reset_ns: 250 total", "wrong dimension"),
                ("unknown_unit", "reset_ns: 250 ns", "reset_ns: 250 cycles", "unknown unit")):
            bad = work / (name + ".machine")
            assert old in profile, f"mutation did not match: {name}"
            bad.write_text(profile.replace(old, new), encoding="utf-8")
            refused = run(["sys", source, "--machine", bad, "-o", work / (name + ".qec")], False)
            assert message in refused.stdout + refused.stderr
            assert not (work / (name + ".sysprog")).exists()
        for key, value in (("cycle_ns", "1000 ns"), ("factory_tiles", "91 total")):
            bad = work / (key + ".machine")
            bad.write_text(profile.replace("machine {", f"machine {{ {key}: {value},"), encoding="utf-8")
            run(["sys", source, "--machine", bad, "-o", work / (key + ".qec")], False)
        missing_factory = work / "missing_factory.machine"
        missing_factory.write_text(profile.split("spec factory:")[0], encoding="utf-8")
        refused = run(["sys", source, "--machine", missing_factory,
                       "-o", work / "missing_factory.qec"], False)
        assert "explicit spec factory" in refused.stdout + refused.stderr
        converted = work / "converted.machine"
        converted.write_text(profile.replace("route_latency_ns: 1000 ns", "route_latency_ns: 1 us")
                             .replace(", ", ",\n  "), encoding="utf-8")
        run(["sys", source, "--machine", converted, "-o", work / "converted.qec"])
        assert ops((work / "converted.sysprog").read_text(encoding="utf-8")) == ops(first)

        source.with_suffix(".machine").write_text(profile, encoding="utf-8")
        gadget = re.search(r"(?m)^gadget\s+([^\s[(]+)", first)
        assert gadget, "CLI fixture must exercise named gadget specification preservation"
        gadget_contract = (f"spec {gadget[1]}:\n"
                           "  resource { qubits: 9739 total, runtime: 1000000000 ns }")
        source.with_suffix(".sysprog").write_text(first +
            "\nspec program:\n  resource { qubits: 9739 total, runtime: 1000000000 ns }\n" +
            gadget_contract + "\n", encoding="utf-8")
        run(["lower", work, "--write", "--force"])
        run(["lower", work, "--check"])
        regenerated = source.with_suffix(".sysprog").read_text(encoding="utf-8")
        assert sum(line.startswith("machine {") for line in regenerated.splitlines()) == 1
        assert "spec program:\n  resource { qubits: 9739 total, runtime: 1000000000 ns }" in regenerated
        assert gadget_contract in regenerated
        assert regenerated.index("spec program:") < regenerated.index("program[")
        assert regenerated[regenerated.index("spec program:"):].splitlines()[2].startswith("program[")
        assert "# [rv] PROGRAM: lowered from the source program entry point." in regenerated
        source.with_suffix(".sysprog").write_text(regenerated.replace(
            "qubits: 9739 total, ", "qubits: 9739 total,\n  "), encoding="utf-8")
        run(["lower", work, "--write", "--force"])
        run(["lower", work, "--check"])
        run(["sys", source, "--machine"], accepted=False)
        before = source.with_suffix(".sysprog").read_bytes()
        run(["lower", work, "--machine", changed, "--write", "--force"], accepted=False)
        assert source.with_suffix(".sysprog").read_bytes() == before, "conflict overwrote artifact"
        factory_only = work / "factory_only.machine"
        factory_only.write_text(profile.replace("workspace_qubits: 819 total",
                                                "workspace_qubits: 17 total"), encoding="utf-8")
        refused = run(["lower", work, "--machine", factory_only, "--write", "--force"], accepted=False)
        assert "factory contract disagrees" in refused.stdout + refused.stderr
        assert source.with_suffix(".sysprog").read_bytes() == before
        source.write_text(profile + "\n" + source.read_text(encoding="utf-8"), encoding="utf-8")
        run(["sys", source, "--machine", full], accepted=False)
        library = work / "library.qppm"
        library.write_text("code surface d=3\ngadget leaf():\n  frame Z data[0]\n", encoding="utf-8")
        run(["sys", library, "--machine", full, "-o", work / "library.qec"])
        library_output = library.with_suffix(".sysprog").read_text(encoding="utf-8")
        assert "# [rv] LIBRARY: source has no program entry point; skip is intentional." in library_output
        assert "gadget leaf" in library_output and library_output.rstrip().endswith("skip")
    print("Machine CLI: missing/partial inputs refused; explicit inputs affect instructions; "
          "regeneration preserves specs and emits one machine; conflicting inputs are refused.")


if __name__ == "__main__":
    main()
