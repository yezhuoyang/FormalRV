"""The long proofs: what is written, what Lean recorded, and what a reader sees."""

import json
import re

import pytest

import formalrv
from formalrv import argument, proofs
from formalrv.argument import SOURCES, Argument
from formalrv.mathematics import broken, read

NAMES = [one.name for one in proofs]


@pytest.fixture(params=NAMES)
def proof(request) -> Argument:
    return getattr(proofs, request.param)


def test_they_are_found_by_name():
    assert formalrv.proofs is proofs
    assert dir(proofs) == sorted(NAMES)
    assert str(proofs).count("\n") == len(NAMES) - 1
    with pytest.raises(AttributeError, match="there are shor, "):
        _ = proofs.grover


def test_every_theorem_is_recorded(proof):
    written = argument.written(f"{proof.name}.md")
    record = json.loads(argument.written(f"{proof.name}.json"))
    theorems = re.findall(r"(?m)^theorem: (.*)$", written)
    assert sorted(record["theorems"]) == sorted(theorems)
    assert [fact.theorem for fact in proof.facts] == theorems
    for fact in proof.facts:
        assert fact.record["statement"].startswith(fact.theorem)
        assert re.fullmatch(r"FormalRV/.*\.lean#L\d+-L\d+", fact.record["place"])


def test_a_theorem_comes_after_those_that_it_uses(proof):
    for fact in proof.facts:
        assert all(used < fact.number for used in fact.after)


def test_the_claim_rests_on_the_layers():
    """What Lean's proof terms say of the last theorem about the files of the example."""
    compiled = proofs.compiler
    found, todo = set(), [20]
    while todo:
        after = compiled[todo.pop()].after
        todo += set(after) - found
        found |= set(after)
    layers = {compiled[n].place.layer for n in found if compiled[n].place}
    assert layers == {"prog", "qppm", "qec"}


def test_no_axiom_but_those_of_lean(proof):
    assert "with no axioms of its own" in proof.holds


def test_the_text_shows_every_part(proof):
    text = str(proof)
    for fact in proof.facts:
        assert f"({fact.number}) " in text
    assert "Not shown here:" in text
    assert "`" not in text and "$" not in text
    assert proof[1].record["statement"] in str(proof[1])


def test_the_page_has_the_program_and_the_links(proof):
    state = proof._state()
    for fact, one in zip(proof.facts, state["facts"], strict=True):
        assert one["link"] == f"{SOURCES}{proof.revision}/{fact.record['place']}"
        assert one["shows"].startswith("<math>")
        if place := fact.place:
            lines = proof.units[place.layer][place.unit].split("\n")
            assert all(0 < n <= len(lines) for n in place.lines)
    assert proof.title in proof.page()


def test_comments_are_marked():
    said = proofs.shor.annotate("In short.", steps={3: "Because <a> has an inverse."})
    assert "In short (AI comment): In short." in str(said)
    assert "AI comment: Because <a> has an inverse." in str(said[3])
    assert not proofs.shor.comments
    with pytest.raises(ValueError, match="no fact 99"):
        proofs.shor.annotate(steps={99: "?"})
    with pytest.raises(IndexError):
        _ = proofs.shor[0]


@pytest.mark.parametrize(
    ("text", "plain", "latex"),
    [
        ("x^{2} + a_k", "x^2 + a_k", "{x}^{2}+{a}_{k}"),
        (r"\frac{1}{\sqrt{r}}", "1/√r", r"\frac{1}{\sqrt{r}}"),
        ("P̄ S = S P̄", "P̄ S = S P̄", r"\bar{P}\,S=S\,\bar{P}"),
        (r"gcd(k, r) \text{ is one}", "gcd(k, r)  is one", None),
    ],
)
def test_the_short_notation(text, plain, latex):
    formula = read(text)
    assert str(formula) == plain
    assert latex is None or formula.latex().replace(" ", "") == latex.replace(" ", "")


def test_a_long_formula_may_break_at_a_gap():
    pieces = broken(read(r"p = 1   \text{for every }k"))
    assert [str(piece) for piece in pieces] == ["p", " = 1   ", "for every k"]


def test_a_formula_that_cannot_be_read():
    for text in (r"\nothing{x}", "x}"):
        with pytest.raises(ValueError):
            read(text)


@pytest.mark.parametrize("name", NAMES)
def test_lean_still_says_so(name, lean):
    now = getattr(proofs, name).check(lean)
    assert "asked just now" in now.holds
