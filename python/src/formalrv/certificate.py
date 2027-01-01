"""Lean's proof that the files of one compile mean the program they came from: `done.check()`.

The compiler is not trusted.  Lean reads the `.prog`, the `.qppm` and the `.qec` of a compile, runs
its own copy of the compiler's rules, and compares the texts.  The theorems of
`FormalRV/Compile/Passes/Link/Files.lean` then say what the comparison proves: no measurement can
tell the compiled files from the program.  This module writes the statements for one compile, and
shows what Lean answered as an `Argument`.  It judges nothing itself.
"""

from __future__ import annotations

import json
import re
import tempfile
from collections.abc import Mapping
from dataclasses import dataclass, replace
from pathlib import Path
from string import Template
from typing import TYPE_CHECKING

from .argument import Argument, assembled, recorded, unit_text, written
from .lean import RESULT, Lean, LeanError, Theorem
from .proving import evaluate, main_program

if TYPE_CHECKING:
    from .compilation import Compilation

PAGE = "compile.md"
CODE = re.compile(r"(?m)^code surface d=3$")  # the code whose certificate the library has

# How deeply the statements of a program may be nested when Lean unrolls it.
DEPTH = 5000

QPPM = """\
import FormalRV.Compile.Passes.Link.Files
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax
$imports
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Compiled

open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParam.GateLang FormalRV.QParamPPM
open FormalRV.Descent.Passes FormalRV.QParamSpecPPM FormalRV.Compile FormalRV.Compile.Passes
open FormalRV.Compile.Passes.Layout FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.Passes.Link
open scoped ComplexOrder

prog_def source from $prog
prog_env gadgets from $prog
qppm_file_def qppm from $qppm

/-- The sizes. -/
def sizes : VarEnv := [$sizes]

/-- The qubits of the source, then its records. -/
abbrev data : ℕ := $data

/-- How many resource states and how many measurements the `.qppm` program uses. -/
abbrev used : ℕ × ℕ := eval% ((groundFit Synthesis.truncate qppm.gadgets $depth $depth [] data
  1000000 2000000 sizes qppm.prog).getD (0, 0))

run_meta Lean.logInfo <| "$result" ++
  (Lean.Json.mkObj [("states", used.1), ("measurements", used.2)]).compress

/-- The wires of the comparison: the data, the resource states, the results, and one to compute
parities on. -/
abbrev wires : ℕ := data + used.1 + used.2 + 1

/-- Which wire holds what; $blocks more logical qubits are the ancillas of the `.qec`. -/
abbrev layout : Link.Layout := filesLayout ($qubits + $blocks) $qubits data used.1 used.2

/-- The `.qppm` program and its gadgets are what the rules give for the source. -/
theorem qppm_is_the_compilation :
    (compileK source).map printed = some qppm.prog ∧ compileGadgets gadgets = some qppm.gadgets :=
  ⟨by qppm_kernel_rfl, by qppm_kernel_rfl⟩

/-- The rules cover the source at these sizes. -/
theorem covered : PrintedFrom gadgets source qppm.gadgets qppm.prog [] sizes data used.1 used.2
    50 $depth $depth where
  program := qppm_is_the_compilation.1
  gadgets := qppm_is_the_compilation.2
  closed := by qppm_kernel_rfl
  shifts := by qppm_kernel_rfl
  rotations := by qppm_kernel_rfl
  admitted := by qppm_kernel_rfl
  fits := by qppm_kernel_rfl

/-- The `.qppm` program, as a channel, means the source. -/
theorem qppm_means_source : ∃ actual Cs : BaseCom wires,
    groundDenote Synthesis.truncate qppm.gadgets $depth $depth [] wires data (data + used.1)
      (data + used.1 + used.2) sizes qppm.prog = some actual ∧
    GAt gadgets [] wires sizes 0 source Cs ∧
    OCapsule wires data (data + used.1 + used.2) (data + used.1) (data + used.1 + used.2) actual
      (c_eval Cs) 0 :=
  covered.channel

theorem layout_ok : layout.OK := by constructor <;> decide

theorem shift_clean :
    (shiftClean qppm.prog && qppm.gadgets.all fun g ↦ shiftClean g.body) = true := by
  qppm_kernel_rfl

/-- Every result is read after it is written, and every resource state is used once. -/
theorem walked : ((inst qppm.gadgets [] $depth sizes qppm.prog).bind
    fun G ↦ link layout {} 0 (QParamPPMAST.seqAll G)).isSome = true := by
  decide +kernel

/-- The branches of the `.qppm` program, one for each sequence of results, mean the source. -/
theorem branches_mean_source : ∃ Cs : BaseCom wires, GAt gadgets [] wires sizes 0 source Cs ∧
    ∀ ρ : DensityMat wires, ρ.PosSemidef → CleanStart layout ρ → ∀ fuel, $depth ≤ fuel →
      ∃ S, Instrument.eval (CanonicalPreparation.sourceLeaf $qubits ($qubits + $blocks))
          qppm.gadgets fuel { env := sizes, aenv := [] } qppm.prog (input layout ρ) = .ok S ∧
        ∀ O : Square wires, DObs data O →
          Matrix.trace (O * c_eval Cs ρ) = Matrix.trace (O * placed layout S) :=
  ChannelMeans.branches (D := data) (b := used.1) (r := used.2) qppm_means_source layout_ok
    shift_clean walked
"""

QEC = """
open FormalRV.CompilerArtifactTests.SurfaceCodeReceipt in
/-- The code of the certificate: [[9,1,3]]. -/
abbrev surface : FormalRV.QParamQEC.Syntax.CodeBlock := code

/-- Its certificate: the checks commute, and the logical operators obey the laws of a qubit. -/
abbrev certificate : CertifiedCodeBlock.Certificate surface :=
  FormalRV.CompilerArtifactTests.SurfaceCodeReceipt.receipt

artifact_string_def text from $qec
artifact_qec_def qec := ArtifactRead.target text

/-- Three rounds of checks in every surgery. -/
def protocol : Protocol :=
  ⟨surface.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩

/-- The `.qec` program uses the code that has the certificate. -/
theorem code_is_certified : qec.codes = [surface] := by decide +kernel

/-- The `.qec` program and its gadgets are what the layout rules give for the `.qppm`. -/
theorem qec_is_the_compilation : validateProgram "LogicData" protocol surface.stabs.length
    surface.k qppm.gadgets qppm.prog qec.gadgets qec.body = true := by
  decide +kernel

/-- Every operator of the `.qec` program lies on its blocks. -/
theorem laid_out : LaidOutFrom surface $qubits $blocks "LogicData" protocol qppm.gadgets qppm.prog
    qec.gadgets qec.body [] sizes $depth where
  rounds := by decide
  valid := qec_is_the_compilation
  fuel := by decide +kernel
  operands := by decide +kernel
  body := qokB_of_distinct (fam := "LogicData") (by decide) certificate.checked (by decide +kernel)

/-- The `.qec` program means the source, on code words. -/
theorem qec_means_source : ∃ Cs : BaseCom wires, GAt gadgets [] wires sizes 0 source Cs ∧
    ∀ ρ : DensityMat wires, ρ.PosSemidef → CleanStart layout ρ → ∀ r y : ℕ → Bool, ∃ Γ' S T,
      run (blocksModel certificate $qubits $blocks) qec.gadgets $depth
          (qenv { env := sizes, aenv := [], base := 0 }) qec.body
          ⟨encoded (multiBlock certificate $qubits $blocks "LogicData") (input layout ρ).quantum,
            r, y, .idle, fun _ _ ↦ false⟩ = .ok T ∧
      Layout.Sim (multiBlock certificate $qubits $blocks "LogicData")
        (qenv { env := sizes, aenv := [], base := 0 }) Γ' S T ∧
      ∀ O : Square wires, DObs data O →
        Matrix.trace (O * c_eval Cs ρ) = Matrix.trace (O * placed layout S) :=
  LaidOutFrom.blocks certificate (by decide) (cd := $qubits) (ca := $blocks) (D := data)
    (b := used.1) (r := used.2) (by decide) branches_mean_source laid_out
"""
QEC_IMPORTS = """\
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.SurfaceCodeReceipt
"""

# What it means that Lean refuses a theorem, or one line of it.
REFUSED = {
    "qppm_is_the_compilation": "Lean's copy of the rules gives another .qppm for this program",
    "closed": "a gadget uses a name that is not its own",
    "shifts": "a call moves its wires by a shift, which the theorem about the rules leaves out",
    "rotations": "the program has a rotation by a small angle, which the compiler leaves for a "
    "synthesis; the theorem is about programs without one",
    "admitted": "the theorem about the rules does not cover this program at these sizes",
    "fits": "the program is nested too deeply, or it reads a result that it never writes",
    "walked": "the step from the .qppm to its branches leaves out a condition on a result 0, a "
    "parity of records and |AutoCCZ⟩",
    "code_is_certified": "the .qec declares another code than the one with a certificate",
    "qec_is_the_compilation": "Lean's copy of the layout rules gives another .qec",
    "laid_out": "an operator of the .qec lies outside its blocks",
}


@dataclass(frozen=True)
class _Files:
    """The files of one compile, and the numbers that the statements about them need."""

    layers: Mapping[str, str]
    sizes: Mapping[str, int]
    name: str
    qubits: int
    records: int
    blocks: int  # of the code, for ancillas

    @classmethod
    def of(cls, done: Compilation) -> _Files:
        layers = {layer: text for layer, text in done.trace["layers"].items() if layer != "sysprog"}
        if not {"prog", "qppm"} <= set(layers):
            raise ValueError("Lean compares compiled files with their .prog; compile a Prog")
        found = re.findall(r"(\w+)\s*=\s*(\d+)", done.trace["options"]["inputs"])
        sizes = {name: int(value) for name, value in found}
        names = re.findall(r"(?m)^program (\w+)\[", layers["prog"])
        name = names[-1] if names else "program"
        ancillas = re.search(r"(?m)^program\[.*\w+\[(.+?)\] LogicalAncilla", layers.get("qec", ""))
        blocks = evaluate(ancillas[1], sizes) if ancillas else 0
        return cls(layers, sizes, name, *main_program(layers["prog"], name, sizes), blocks)

    @property
    def certified(self) -> bool:
        """Whether the library has a certificate for the code of the `.qec`."""
        return "qec" in self.layers and CODE.search(self.layers["prog"]) is not None

    def main(self, layer: str) -> dict[str, str]:
        """The main program of a layer, by its name; the compiled ones have none."""
        name = self.name if layer == "prog" else "program"
        return {name: unit_text(self.layers[layer], name)}

    def ask(self, lean: Lean) -> _Answer:
        """State the theorems in Lean, and see which of them it accepts."""
        with tempfile.TemporaryDirectory(prefix="formalrv-") as folder:
            paths = {}
            for layer, text in self.layers.items():
                path = Path(folder) / f"main.{layer}"
                path.write_text(text, encoding="utf-8", newline="\n")
                paths[layer] = json.dumps(path.as_posix())
            text = Template(QPPM + QEC * self.certified).substitute(
                paths,
                imports=QEC_IMPORTS * self.certified,
                sizes=", ".join(f'("{size}", {value})' for size, value in self.sizes.items()),
                data=self.qubits + self.records,
                qubits=self.qubits,
                blocks=self.blocks,
                depth=DEPTH,
                result=RESULT,
            )
            shown = re.findall(r"(?m)^theorem: (.*)$", written(PAGE))
            names = [name for name in shown if f"\ntheorem {name.split('.')[1]} " in text]
            return _Answer(text, *lean.accepted(text, *names))


@dataclass(frozen=True)
class _Answer:
    """What Lean said about the statements for one compile."""

    text: str
    theorems: Mapping[str, Theorem]  # those that it accepts
    results: list
    errors: list

    @property
    def refusal(self) -> str:
        """Why Lean refuses the first statement that it refuses, in words."""
        first = min(self.errors, key=lambda error: error["pos"]["line"])
        above = "\n".join(self.text.split("\n")[: first["pos"]["line"]])
        named = re.findall(r"(?m)^(?:theorem|  (?=\w+ := by)) ?(\w+)", above)
        return REFUSED.get(named[-1] if named else "", first["data"].strip().split("\n")[0])


def certificate_of(done: Compilation, lean: Lean) -> Argument:
    """What Lean proves about the files of a compile, laid out for a reader."""
    files = _Files.of(done)
    answer = files.ask(lean)
    if "Compiled.qppm_means_source" not in answer.theorems:
        raise LeanError(f"no proof that the .qppm means the program: {answer.refusal}")
    last = "qec" if "Compiled.qec_means_source" in answer.theorems else "qppm"
    stops = []
    if "qec" in files.layers and last != "qec":
        why = answer.refusal if files.certified else "Lean has a certificate for surface(d=3) only"
        stops = [f"Nothing is proved about the `.qec` file: {why}."]
    counts = next(one for one in answer.results if one and "states" in one)
    words = {
        "file": files.name,
        "last": last,
        "data": _count(files.qubits, "qubit")
        + (f" and {_count(files.records, 'record')}" if files.records else ""),
        "qubits": _count(files.qubits, "qubit"),
        "states": _count(counts["states"], "resource state"),
        "measurements": _count(counts["measurements"], "measurement"),
    }
    argument = assembled(
        "compile",
        _worded(words, answer.theorems, stops),
        {
            "revision": "",
            "units": {layer: files.main(layer) for layer in files.layers},
            "theorems": {name: recorded(found) for name, found in answer.theorems.items()},
        },
    )

    def again(lean: Lean) -> list[Theorem]:
        theorems = files.ask(lean).theorems
        return [theorems[fact.theorem] for fact in argument.facts]

    return replace(argument, again=again)


def _count(number: int, noun: str) -> str:
    return f"{number:,} {noun}{'s' * (number != 1)}"


def _worded(words: Mapping[str, str], known, stops: list[str]) -> str:
    """The text of the page, with the words for `<word>`, and only the facts that are known."""
    text = re.sub(r"<(\w+)>", lambda found: words[found[1]], written(PAGE))
    head, *parts = re.split(r"(?m)^(?=## )", text)
    kept = [head.replace("open: ", "".join(f"open: {why}\n" for why in stops) + "open: ", 1)]
    for part in parts:
        opening, *facts = re.split(r"(?m)^(?=### )", part)
        named = {one: re.findall(r"(?m)^theorem: (.*)$", one) for one in facts}
        facts = [one for one in facts if all(name in known for name in named[one])]
        kept += [opening, *facts] if facts else []
    return "".join(kept)
