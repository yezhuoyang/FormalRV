#!/usr/bin/env python3
r"""Replace Lean's Unicode with LaTeX equivalents in chapter PROSE.

    python tools/fix_prose_unicode.py          # report only
    python tools/fix_prose_unicode.py --write  # apply

WHY NOT newunicodechar.  Binding these codepoints with \newunicodechar makes them ACTIVE
characters.  The book contains 29 display listings that are dense in exactly these
characters, and routing every one of them through the active-character machinery made the
whole-book build so slow that a pass which previously took ~90 seconds no longer finished in
1200.  It fixed the glyphs and destroyed the build time.

So the substitution happens in the SOURCE instead, once, where it costs nothing at runtime.

WHAT IS SKIPPED.  Anything inside a listing environment, and any \leansnip/\progsnip line —
display listings get their Unicode handled by extract.py + tools/glyphmap.json, and must keep
the characters Lean actually uses.  Only running prose is rewritten.
"""
import io
import re
import sys
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
DIRS = ("front", "part1", "part2", "part3", "back")

# Only the characters that actually failed to typeset in body text.
SUBS = {
    "α": r"\(\alpha\)",   "β": r"\(\beta\)",    "γ": r"\(\gamma\)",
    "δ": r"\(\delta\)",   "ε": r"\(\varepsilon\)", "θ": r"\(\theta\)",
    "κ": r"\(\kappa\)",   "λ": r"\(\lambda\)",  "μ": r"\(\mu\)",
    "π": r"\(\pi\)",      "ρ": r"\(\rho\)",     "σ": r"\(\sigma\)",
    "φ": r"\(\varphi\)",  "ψ": r"\(\psi\)",     "ω": r"\(\omega\)",
    "Γ": r"\(\Gamma\)",   "Σ": r"\(\Sigma\)",
    "ℕ": r"\(\mathbb{N}\)", "ℤ": r"\(\mathbb{Z}\)", "ℝ": r"\(\mathbb{R}\)",
    "ℂ": r"\(\mathbb{C}\)", "ℓ": r"\(\ell\)",
    "∀": r"\(\forall\)",  "∃": r"\(\exists\)",  "¬": r"\(\neg\)",
    "∧": r"\(\wedge\)",   "∨": r"\(\vee\)",     "≠": r"\(\neq\)",
    "≡": r"\(\equiv\)",   "≤": r"\(\leq\)",     "≥": r"\(\geq\)",
    "∈": r"\(\in\)",      "⊆": r"\(\subseteq\)",
    "→": r"\(\rightarrow\)", "←": r"\(\leftarrow\)", "↔": r"\(\leftrightarrow\)",
    "⇒": r"\(\Rightarrow\)", "↦": r"\(\mapsto\)", "∘": r"\(\circ\)",
    "⊗": r"\(\otimes\)",  "∑": r"\(\sum\)",     "·": r"\(\cdot\)",
    "×": r"\(\times\)",
    "⟨": r"\(\langle\)",  "⟩": r"\(\rangle\)",
    "⌈": r"\(\lceil\)",   "⌉": r"\(\rceil\)",
    "₀": r"\(_0\)", "₁": r"\(_1\)", "₂": r"\(_2\)", "₃": r"\(_3\)",
    "ₙ": r"\(_n\)", "ₖ": r"\(_k\)",
    "²": r"\(^2\)", "³": r"\(^3\)", "⁴": r"\(^4\)", "⁵": r"\(^5\)",
    "⁶": r"\(^6\)", "⁹": r"\(^9\)", "ⁿ": r"\(^n\)",
    "⨾": r"\(\comp\)", "⨟": r"\(\comp\)", "†": r"\(^{\dagger}\)",
}

SKIP_ENV = re.compile(r"\\(begin|end)\{(lstlisting|leanfrag|leanbare|progbare|verbatim)\}")
# \id{...} is a plain monospace font switch into DejaVu Sans Mono, which HAS these glyphs —
# and in a Lean crib sheet the reader should see Lean's own characters in Lean's own face,
# not a maths italic.  Leave those lines alone.
SKIP_LINE = re.compile(r"\\(leansnip|progsnip|lstinline|li|id)\b|\\input\{snippets")


def main() -> int:
    write = "--write" in sys.argv
    total, touched = 0, []
    for d in DIRS:
        for f in sorted((BOOK / d).glob("*.tex")):
            lines = io.open(f, encoding="utf-8", newline="\n").readlines()
            out, inside, n = [], False, 0
            for ln in lines:
                m = SKIP_ENV.search(ln)
                if m:
                    inside = m.group(1) == "begin"
                    out.append(ln)
                    continue
                if inside or SKIP_LINE.search(ln):
                    out.append(ln)
                    continue
                new = ln
                for ch, rep in SUBS.items():
                    if ch in new:
                        n += new.count(ch)
                        new = new.replace(ch, rep)
                out.append(new)
            if n:
                total += n
                touched.append((f.relative_to(BOOK).as_posix(), n))
                if write:
                    io.open(f, "w", encoding="utf-8", newline="\n").writelines(out)

    for name, n in touched:
        print(f"  {name}: {n}")
    print(f"{'rewrote' if write else 'would rewrite'} {total} characters in {len(touched)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
