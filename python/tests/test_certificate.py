"""Lean's proof that the files of a compile mean the program, and what it refuses."""

from dataclasses import replace

import pytest
from test_rewriting import shared, teleport

from formalrv import LeanError, Prog, examples, surface
from formalrv.certificate import _Files

pytestmark = pytest.mark.usefixtures("toolchain")


def edited(done, layer: str, old: str, new: str):
    """The same compile with an error in one of its files."""
    layers = done.trace["layers"]
    assert old in layers[layer]
    changed = {**layers, layer: layers[layer].replace(old, new, 1)}
    return replace(done, trace={**done.trace, "layers": changed})


def flip() -> Prog:
    """A program without a `code` line."""
    prog = Prog()

    @prog.program
    def flip():
        prog.wires(q=1)
        prog.h(0)

    return prog


def test_the_files_and_their_numbers():
    files = _Files.of(shared().compile())
    assert (files.name, files.qubits, files.records, files.blocks) == ("demo", 3, 1, 16)
    assert files.certified
    assert not _Files.of(flip().compile(code=surface(d=5))).certified
    files = _Files.of(examples.pauli_call.compile())
    assert (files.name, files.sizes, files.qubits) == ("program", {"n": 3, "cst": 5}, 3)


def test_the_compiler_writes_what_lean_would_write():
    text = teleport().compile().qppm.source()
    assert "prepare |Y+> -> anc[0]\n" in text and "anc[0+" not in text


def test_a_compile_without_a_source():
    with pytest.raises(ValueError, match="compile a Prog"):
        examples.joint_zz.compile().check(lean=object())


def test_all_layers(lean):
    done = shared().compile()
    proof = done.check(lean)
    assert [fact.after for fact in proof.facts] == [(), (1,), (2,), (3,), (), (), (4, 6)]
    assert str(proof.claim) == "tr(O ⟦ demo.qec ⟧ρ) = tr(O ⟦ demo.prog ⟧ρ)"
    assert "16 resource states" in str(proof[2]) and "48 measurements" in str(proof[2])
    assert "with no axioms of its own (asked just now)" in proof.holds
    state = proof._state()
    assert list(state["units"]) == ["prog", "qppm", "qec"]
    assert "for 0 <= i < 2:" in state["units"]["qec"]["program"]
    assert not any(one["link"] for one in state["facts"])
    commented = proof.annotate(steps={3: "The two files agree."})
    assert "AI comment: The two files agree." in str(commented[3])


def test_an_error_of_the_compiler_is_found(lean):
    done = edited(teleport().compile(), "qppm", "measure Z q[1] Z", "measure Z q[0] Z")
    with pytest.raises(LeanError, match=r"gives another \.qppm"):
        done.check(lean)


def test_an_error_in_the_last_step_leaves_the_first(lean):
    frame = "frame on c[4,6) {}[LogicData[1][0]]"
    done = edited(teleport().compile(), "qec", frame.format("Z"), frame.format("X"))
    proof = done.check(lean)
    assert proof.open[0].endswith("Lean's copy of the layout rules gives another .qec.")
    assert "qec" not in str(proof.claim)
    assert not any("qec_means" in fact.theorem for fact in proof.facts)


def test_a_small_angle_is_not_covered(lean):
    prog = Prog()
    prog.code(surface(d=3))

    @prog.program
    def small():
        prog.wires(q=1)
        prog.rz(0, 4)

    with pytest.raises(LeanError, match="rotation by a small angle"):
        prog.compile().check(lean)


def test_a_code_given_to_compile(lean):
    proof = flip().compile(code=surface(d=3)).check(lean)
    assert str(proof.claim) == "tr(O ⟦ flip.qec ⟧ρ) = tr(O ⟦ flip.prog ⟧ρ)"


def test_another_distance_stops_at_the_measurements(lean):
    proof = flip().compile(code=surface(d=5)).check(lean)
    assert "surface(d=3) only" in proof.open[0]
    assert len(proof.facts) == 4
