"""Where a compiled program can fail, and what a fault does.

`done.noise()` looks at a compile twice.  The logical layer is the `.qppm`: every measurement and
every prepared state is a location that fails with a small probability, and the compiler reports
what each fault does to the later outcomes.  The physical layer is the `.sysprog`: a hardware
profile puts a channel after every gate and on every waiting qubit of one round of error
correction, at the times of the schedule.

The locations, the paths of the faults and the noisy circuit come from the program
`formalrv-noise`, and the two bounds are theorems of Lean.  The rates are the user's.
"""

from __future__ import annotations

import json
import math
import os
import re
import tempfile
from collections import Counter
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from functools import cached_property
from numbers import Real
from pathlib import Path
from typing import TYPE_CHECKING

from .correspondence import end_of, units_of, walk
from .mathematics import Layout
from .rewriting import statement
from .toolchain import CompileError, ToolchainError, run
from .web import Explained, page

if TYPE_CHECKING:
    from .compilation import Compilation, Verdict

HARDWARE = ("si1000", "uniform_depolarizing", "trapped_ion_qccd", "neutral_atom")
THEOREMS = {
    "sum": "FormalRV.Descent.Passes.LocatedAs.close",
    "independent": "FormalRV.Descent.Passes.fault_event_ge",
    "runs": "FormalRV.Descent.Passes.expected_runs_le",
}
_RATE = {"prepare": "logical", "measure": "logical", "rotate": "synthesis"}


@dataclass(frozen=True)
class Rates:
    """The probability that a location fails.

    `logical` is for a logical measurement or a |Y+⟩ (pL), `magic` for a |T⟩ or |CCZ⟩ (pT), and
    `idle` for one block during one round (pI).
    """

    logical: float
    magic: float
    idle: float

    def __post_init__(self):
        for name, rate in vars(self).items():
            if not 0 <= rate < 1:
                raise ValueError(f"the rate {name} = {rate} is no probability below 1")


@dataclass(frozen=True)
class Fault:
    """A fault at a location: a Pauli operator after it, or a wrong outcome."""

    what: str
    events: tuple[Mapping, ...]  # the later steps that it makes go wrong
    wrong: tuple[str, ...]  # outcomes of the program that have the wrong value at the end
    error: tuple[str, ...]  # Pauli operators left on the program's own qubits
    scratch: tuple[str, ...]  # what is wrong with the helpers, which nobody reads again
    lost: Mapping | None  # the step from which the fault is no longer a Pauli operator

    @property
    def harmless(self) -> bool:
        """Whether every outcome and every qubit of the program ends as without the fault."""
        return not (self.wrong or self.error or self.lost)

    def __str__(self) -> str:
        left = [f"wrong outcomes {', '.join(self.wrong)}"] * bool(self.wrong)
        left += [f"error {' '.join(self.error)}"] * bool(self.error)
        left += [self.lost["why"]] if self.lost else []
        return f"{self.what}: {'; '.join(left) or 'no harm'}"


@dataclass(frozen=True)
class Location:
    """A statement of the `.qppm` that can fail."""

    number: int
    kind: str  # logical, magic or synthesis
    what: Layout
    unit: int
    statement: int
    line: int | None
    source: tuple[int, ...]
    times: int | None  # how often it runs, if the sizes are known
    charge: str  # for a synthesised rotation, the locations of its word
    faults: tuple[tuple[Mapping, tuple[Fault, ...]], ...] = ()  # for each time that it runs


@dataclass(frozen=True, repr=False)
class Round:
    """One round of error correction as a noisy circuit, between a preparation and a readout."""

    stim: str = field(repr=False)  # the circuit in the language of Stim
    summary: Mapping = field(repr=False)
    profile: str = ""

    @cached_property
    def moments(self) -> tuple[dict, ...]:
        """The gates and the channels at each time of the schedule."""
        times = iter(self.summary["moments_ns"])
        moments = [{"time": next(times), "items": []}]
        for line in self.stim.splitlines():
            said = _INSTRUCTION.match(line.strip())
            if line.strip() == "TICK":
                moments.append({"time": next(times), "items": []})
            elif said and said[1] not in _BOOKKEEPING:
                moments[-1]["items"].append(_instruction(*said.groups()))
        return tuple(moments)

    @cached_property
    def faults(self) -> dict[str, float]:
        """The expected number of faults in the circuit, by their origin."""
        total: Counter[str] = Counter()
        for moment in self.moments:
            for item in moment["items"]:
                if item["origin"]:
                    total[item["origin"]] += item["probability"] * len(item["targets"])
        return dict(total.most_common())

    def __str__(self) -> str:
        out = [
            f"One round of {self.summary['gadget']} with the profile {self.summary['profile']}: "
            f"{self.summary['qubits']} qubits, {self.summary['duration_ns']:,} ns",
            f"  {sum(self.faults.values()):.3g} faults are expected, by their origin:",
        ]
        return "\n".join(out + [f"    {name:<10} {n:.3g}" for name, n in self.faults.items()])

    __repr__ = __str__


_INSTRUCTION = re.compile(r"([A-Z_0-9]+)(?:\[(\w+)\])?(?:\(([^)]*)\))?\s*(.*)$")
_BOOKKEEPING = {"DETECTOR", "OBSERVABLE_INCLUDE", "QUBIT_COORDS", "SHIFT_COORDS"}
_MEASURED = {"M", "MX", "MY", "MZ", "MR", "MRX"}


def _instruction(name: str, origin: str | None, numbers: str | None, targets: str) -> dict:
    """An instruction of Stim; a channel on several targets acts on each one, or on each pair."""
    values = [float(x) for x in (numbers or "").split(",") if x.strip()]
    wires = [int(x) for x in re.findall(r"\d+", targets)]
    if name in _MEASURED:
        origin = "measure" if values else None
    size = 2 if name in ("CX", "CZ", "CY", "DEPOLARIZE2", "PAULI_CHANNEL_2") else 1
    return {
        "name": name,
        "origin": origin,
        "probability": sum(values),
        "values": values,
        "targets": [wires[k : k + size] for k in range(0, len(wires), size)],
    }


@dataclass(frozen=True, repr=False)
class Noise(Explained):
    """The noise model of a compile.

    A notebook shows the program with its locations drawn in: choose one, and a fault there, and the
    page shows which outcomes it makes wrong and what is left of it.  `print(noise)` gives the
    locations and the bounds, `noise.round` the physical circuit with its channels.
    """

    name: str
    rates: Rates
    success: float
    locations: tuple[Location, ...]
    blocks: int | None  # rounds of all blocks, as the resource VM counts them
    most: bool  # whether `blocks` is only an upper bound
    layers: Mapping[str, str] = field(repr=False)
    units: tuple[dict, ...] = field(default=(), repr=False)
    refused: str = ""
    circuit: Round | str = ""  # or why there is none
    summary: str = ""
    comments: Mapping[int, str] = field(default_factory=dict)

    @property
    def round(self) -> Round:
        """One round of error correction with the channels of the hardware profile."""
        if isinstance(self.circuit, str):
            raise ValueError(self.circuit)
        return self.circuit

    def count(self, kind: str) -> int | None:
        """How many locations of a kind the run has; None if the program does not say."""
        if kind == "idle":
            return self.blocks
        total = 0
        for one in self.locations:
            if one.kind == kind:
                if one.times is None:
                    return None
                total += one.times
        return total

    @property
    def terms(self) -> dict[str, tuple[int | None, float]]:
        """The number of locations and their rate, for every kind."""
        return {kind: (self.count(kind), rate) for kind, rate in vars(self.rates).items()}

    @property
    def loss(self) -> float:
        """L = Σ q, by which the probability of an outcome can fall, whatever the noise is."""
        return sum((count or 0) * rate for count, rate in self.terms.values())

    @property
    def budget(self) -> float:
        """Λ = Σ q/(1 − q), for faults that are independent of each other."""
        return sum((count or 0) * rate / (1 - rate) for count, rate in self.terms.values())

    @property
    def success_at_least(self) -> float:
        """exp(−Λ)·b: the least success probability of one run, for independent faults."""
        return math.exp(-self.budget) * self.success

    def annotate(self, summary: str = "", locations: Mapping[int, str] | None = None) -> Noise:
        """The same with comments, for locations by their numbers; the page marks them as such."""
        locations = locations or {}
        if unknown := set(locations) - {one.number for one in self.locations}:
            raise ValueError(f"there is no location {', '.join(map(str, sorted(unknown)))}")
        comments = {**self.comments, **locations}
        return replace(self, summary=summary or self.summary, comments=comments)

    def __str__(self) -> str:
        out = [f"In short (AI comment): {self.summary}", ""] if self.summary else []
        out.append(
            f"The noise model of {self.name or 'the program'}: "
            f"{len(self.locations)} statements can fail"
        )
        for one in self.locations:
            where = f"line{'s' * (len(one.source) > 1)} {', '.join(map(str, one.source))}"
            often = (
                "" if one.times == 1 else f", {one.times} times" if one.times is not None else ""
            )
            out.append(
                f"  {f'({one.number})':>5}  {one.what!s:<24} {_SYMBOL[one.kind]}{often}"
                + f"    [{where}]" * bool(one.source)
            )
            if comment := self.comments.get(one.number):
                out.append(f"         AI comment: {comment}")
        out += ["", *self._bounds()]
        if isinstance(self.circuit, Round):
            out += ["", str(self.circuit)]
        elif self.circuit:
            out += ["", f"No physical circuit: {self.circuit}"]
        return "\n".join(out)

    __repr__ = __str__

    def _bounds(self) -> Iterator[str]:
        names = {
            "logical": "logical measurements and |Y+⟩ states",
            "magic": "|T⟩ and |CCZ⟩ states",
            "idle": "rounds of a block",
        }
        for kind, (count, rate) in self.terms.items():
            said = "not counted" if count is None else f"{count:,}"
            said = "at most " * (kind == "idle" and self.most) + said
            yield f"  {said:>16} {names[kind]} at {_SYMBOL[kind]} = {rate:g}"
        if self.refused:
            yield f"  The run was not followed: {self.refused}"
        least = self.success_at_least
        runs = 1 / least if least else math.inf
        yield f"  L = Σ q = {self.loss:.3g},  Λ = Σ q/(1−q) = {self.budget:.3g}"
        yield f"  Any noise:           Pr ≥ b − L                = {self.success - self.loss:.6g}"
        yield f"  Independent faults:  Pr ≥ exp(−Λ)·b            = {least:.6g}"
        yield f"  Runs on average:     at most 1/(exp(−Λ)·b)     = {runs:.6g}"
        yield f"  with b = {self.success:g}, the success probability of the program without noise."
        missing = [names[kind] for kind, (count, _) in self.terms.items() if count is None]
        missing += ["synthesised rotations"] * any(x.kind == "synthesis" for x in self.locations)
        if missing:
            yield f"  Not in these sums, as they were not counted: {', '.join(missing)}."

    @property
    def _title(self) -> str:
        return f"noise model of {self.name or 'the program'}"

    def page(self) -> str:
        """The interactive page, as a web page that needs no other file."""
        return page("noise", self._state())

    def _state(self) -> dict:
        circuit = self.circuit
        return {
            "summary": self.summary,
            "name": self.name,
            "rates": vars(self.rates),
            "success": self.success,
            "blocks": self.blocks,
            "most": self.most,
            "refused": self.refused,
            "theorems": THEOREMS,
            "layers": {key: self.layers[key] for key in ("prog", "qppm") if key in self.layers},
            "units": self.units,
            "locations": [
                vars(one)
                | {
                    "what": f"<math>{one.what.mathml()}</math>",
                    "comment": self.comments.get(one.number, ""),
                    "faults": [
                        {"trip": trip, "faults": [vars(fault) for fault in faults]}
                        for trip, faults in one.faults
                    ],
                }
                for one in self.locations
            ],
            "round": {"moments": circuit.moments, "summary": circuit.summary, "stim": circuit.stim}
            if isinstance(circuit, Round)
            else None,
            "missing": circuit if isinstance(circuit, str) else "",
        }


_SYMBOL = {"logical": "pL", "magic": "pT", "idle": "pI", "synthesis": "a synthesised rotation"}


def noise_of(
    done: Compilation, rates: Rates, success: float, hardware: str | Path, constants: Mapping
) -> Noise:
    """The noise model of a compile; `Compilation.noise` says what the arguments are."""
    if not 0 < success <= 1:
        raise ValueError(f"success = {success} is no probability")
    layers = done.trace["layers"]
    if "qppm" not in layers:
        raise ValueError("the compile has no `.qppm`, whose statements are the locations")
    rewriting = done.rewriting
    try:
        circuit: Round | str = _round(done, hardware, constants)
    except (CompileError, ToolchainError) as refusal:
        circuit = str(refusal)
    with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
        path = Path(folder) / "program.qppm"
        path.write_text(layers["qppm"], encoding="utf-8", newline="\n")
        sizes = done.trace["options"]["inputs"].split()
        report = json.loads(_asked("logical", path, *(x for one in sizes for x in ("--bind", one))))
    places = {(kind, name): line for (kind, name), line in units_of(layers["qppm"]).items()}
    came = _sources(rewriting) if rewriting else {}
    text = layers["qppm"].split("\n")
    own = _registers(text)
    units: list[dict] = []
    locations: list[Location] = []
    runs: dict[tuple[int, int], list] = {}
    for one in report["locations"]:
        faults = tuple(_fault(x, own) for x in one["faults"])
        runs.setdefault((one["unit"], one["statement"]), []).append((one["trip"], faults))
    for number, unit in enumerate(report["units"]):
        head = places[unit["kind"], unit["name"]]
        found: list[int | None] = [
            one.first for one in walk(head.inside) if not one.text.endswith(":")
        ]
        if len(found) != len(unit["statements"]):
            found = [None] * len(unit["statements"])
        units.append(
            {
                "kind": unit["kind"],
                "name": unit["name"],
                "place": (head.first, end_of(head)),
                "lines": found,
            }
        )
        for at, (one, line) in enumerate(zip(unit["statements"], found, strict=True)):
            charged = {one["logical"], one["magic"]} != {"0"} and one["kind"] != "call"
            if not charged:
                continue
            kind = "magic" if one["magic"] == "1" else _RATE[one["kind"]]
            locations.append(
                Location(
                    len(locations) + 1,
                    kind,
                    statement(text[line - 1]) if line else statement(one["kind"]),
                    number,
                    at,
                    line,
                    came.get(line, ()) if line else (),
                    one["times"],
                    f"{one['logical']} + {one['magic']}" if kind == "synthesis" else "",
                    tuple(runs.get((number, at), ())),
                )
            )
    return Noise(
        rewriting.bodies[0].name if rewriting else "",
        rates,
        success,
        tuple(locations),
        *_block_rounds(done.verdict),
        layers,
        tuple(units),
        report["refused"] or "",
        circuit,
    )


def _registers(text: Sequence[str]) -> set[str]:
    """The registers that the program declares; the compiler adds others as helpers."""
    head = next((line for line in text if line.startswith("program")), "[]")
    return set(re.findall(r"(\w+)\s*:", head[head.index("[") : head.rindex("]")]))


def _fault(said: Mapping, own: set[str]) -> Fault:
    paulis = re.findall(r"[XYZ] \w+\[\d+\]", said["error"])

    def declared(name: str) -> bool:
        return name.split("[")[0].split(" ")[-1] in own

    wrong, error = tuple(filter(declared, said["records"])), tuple(filter(declared, paulis))
    scratch = tuple(name for name in (*said["records"], *paulis) if not declared(name))
    return Fault(said["fault"], tuple(said["events"]), wrong, error, scratch, said["lost"])


def _block_rounds(verdict: Verdict | None) -> tuple[int | None, bool]:
    """The rounds of all blocks, and whether the number is only an upper bound.

    A schedule that writes its rounds out has no count of its own.  Every round then holds the data
    qubits of its block for its whole length, so the qubit·time of the run bounds their number.
    """
    if verdict is None or not verdict.valid:
        return None, False
    place = verdict.report["location"]
    if (rounds := place["block_rounds"]) is not None:
        return int(rounds), False
    held = [
        int(one["borrowed_data_qubits"]) * int(one["span_ns"])
        for one in verdict.report.get("maintenance_rounds") or ()
    ]
    shortest = min(held, default=0)
    return (int(place["qubit_ns_all"]) // shortest, True) if shortest else (None, False)


def _sources(rewriting) -> dict[int, tuple[int, ...]]:
    """The source lines of each line of the `.qppm`."""
    return {
        line: step.source
        for body in rewriting.bodies
        for step in body.steps
        if step.stage == "qec"
        for part in step.parts
        for line in range(part.upper[0], part.upper[1] + 1)
    }


def _asked(*arguments) -> str:
    done = run("formalrv-noise", *arguments)
    if done.returncode:
        raise CompileError((done.stderr or done.stdout).strip().removeprefix("sys_stim: "))
    return done.stdout


def _profile(hardware: str | Path, constants: Mapping) -> str:
    """The text of a noise profile, with other values for its constants."""
    for name, value in constants.items():
        if not isinstance(value, Real) or not math.isfinite(value):
            raise TypeError(f"{name} = {value!r} is not a number")
    path = Path(hardware)
    if str(hardware) in HARDWARE:
        folders = [Path(__file__).parent / "bin"]
        if home := os.environ.get("FORMALRV_HOME"):
            folders.append(Path(home) / "compiler/test/fixtures/sys_stim")
        found = [one for folder in folders if (one := folder / f"{hardware}.noise").is_file()]
        if not found:
            raise ToolchainError(f"the noise profile {hardware} is not installed")
        path = found[0]
    elif not path.is_file():
        raise ValueError(
            f"there is no noise profile {str(hardware)!r}: write {', '.join(HARDWARE)}, or the "
            "path of a `.noise` file"
        )
    text = path.read_text(encoding="utf-8")
    for name, value in constants.items():
        text, count = re.subn(rf"(?m)^(\s*const {name} = ).*$", rf"\g<1>{float(value)!r}", text)
        if not count:
            known = ", ".join(re.findall(r"(?m)^\s*const (\w+) =", text))
            raise ValueError(f"the profile has no constant {name}; it has {known}")
    return text


def _round(done: Compilation, hardware: str | Path, constants: Mapping) -> Round:
    profile = _profile(hardware, constants)
    layers = done.trace["layers"]
    listing = layers.get("sysprog", "")
    called = re.search(r"(?m)^maintenance explicit (\w+)\(", listing)
    if not called:
        raise CompileError("the compile has no schedule with a round of error correction")
    code = re.search(r"(?m)^\s+(\w+)\s.*\[\[", layers["qec"])
    choice = re.search(r"(?m)^code\s+(\w+)\s+d\s*=\s*(\d+)", layers["qppm"])
    name, distance = (choice[1], choice[2]) if choice else (code[1] if code else "surface", "3")
    with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
        paths = {key: Path(folder) / f"round.{key}" for key in ("sysprog", "noise", "stim", "json")}
        paths["sysprog"].write_text(listing, encoding="utf-8", newline="\n")
        paths["noise"].write_text(profile, encoding="utf-8", newline="\n")
        experiment = ("--gadget", called[1], "--code", name, "--distance", distance)
        length = ("--rounds", 1, "--basis", "Z", "--noise", paths["noise"])
        results = ("-o", paths["stim"], "--summary", paths["json"])
        try:
            _asked("memory", paths["sysprog"], *experiment, *length, *results)
        except CompileError as refusal:
            about = f"{paths['noise']}:"
            if not str(refusal).startswith(about):
                raise
            why = re.sub(r"^(?=\d+:)", " line ", str(refusal).removeprefix(about))
            given = "".join(f", {name}={value}" for name, value in constants.items())
            raise ValueError(f"the noise profile {hardware}{given}:{why}") from None
        summary = json.loads(paths["json"].read_text(encoding="utf-8"))
        summary["listing"] = paths["sysprog"].name  # not the folder, which holds the user's name
        return Round(paths["stim"].read_text(encoding="utf-8"), summary, profile)
