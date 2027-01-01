"""FormalRV: write, compile, check and draw fault-tolerant quantum programs."""

from . import dirac, examples, machines
from .algorithm import IDENTITY, shift
from .argument import Argument, proofs
from .codes import surface
from .compilation import Compilation, Verdict
from .document import Document
from .explorer import Explorer, explore
from .expr import (
    anc,
    ancilla,
    c,
    cos,
    data,
    dim,
    every,
    exp,
    floor,
    iff,
    ilog2,
    implies,
    iota,
    isqrt,
    ite,
    ket,
    log2,
    m,
    max_,
    min_,
    minus,
    num,
    omega,
    pi,
    plus,
    pr,
    product,
    q,
    sin,
    some,
    sqrt,
    syndrome,
    total,
)
from .lean import ClaimError, Lean, LeanError, Theorem
from .machine import Factory, Machine
from .manual import guide
from .names import absent as _absent
from .papers import designs, papers
from .pauli import X, Y, Z, angle, logic, logic_ancilla
from .prog import Prog
from .proof import Proof
from .qec import PLUS, Y_PLUS, ZERO, Qec
from .qppm import AUTO_CCZ_STATE, CCZ_STATE, T_STATE, Y_STATE, Qppm
from .system import Sys
from .toolchain import CompileError, ToolchainError

__all__ = [
    "AUTO_CCZ_STATE",
    "CCZ_STATE",
    "IDENTITY",
    "PLUS",
    "T_STATE",
    "X",
    "Y",
    "Y_PLUS",
    "Y_STATE",
    "Z",
    "ZERO",
    "Argument",
    "ClaimError",
    "Compilation",
    "CompileError",
    "Document",
    "Explorer",
    "Factory",
    "Lean",
    "LeanError",
    "Machine",
    "Prog",
    "Proof",
    "Qec",
    "Qppm",
    "Sys",
    "Theorem",
    "ToolchainError",
    "Verdict",
    "anc",
    "ancilla",
    "angle",
    "c",
    "cos",
    "data",
    "designs",
    "dim",
    "dirac",
    "every",
    "examples",
    "exp",
    "explore",
    "floor",
    "guide",
    "iff",
    "ilog2",
    "implies",
    "iota",
    "isqrt",
    "ite",
    "ket",
    "log2",
    "logic",
    "logic_ancilla",
    "m",
    "machines",
    "max_",
    "min_",
    "minus",
    "num",
    "omega",
    "papers",
    "pi",
    "plus",
    "pr",
    "product",
    "proofs",
    "q",
    "shift",
    "sin",
    "some",
    "sqrt",
    "surface",
    "syndrome",
    "total",
]


def __getattr__(name: str):
    """`__version__`; of any other name, say that it is not here and what was probably meant."""
    if name == "__version__":
        from importlib import metadata  # here, since it takes as long as the rest of the package

        try:
            return metadata.version("formalrv")
        except metadata.PackageNotFoundError:  # a copy that is not installed
            return "unknown"
    of_a_program = {verb: f"prog.{verb}(...), of a program" for verb in ("compile", "source")}
    raise AttributeError(_absent(name, "formalrv", __all__, of_a_program))


def load_ipython_extension(shell) -> None:
    """``%load_ext formalrv``: ``%%ask`` for your own AI agent, and ``%%lean``."""
    from .notebook import load_ipython_extension as load

    load(shell)


def unload_ipython_extension(shell) -> None:
    """``%unload_ext formalrv``."""
    from .notebook import unload_ipython_extension as unload

    unload(shell)
