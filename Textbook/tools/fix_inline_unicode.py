#!/usr/bin/env python3
r"""One-off: rewrite \li{...} containing non-ASCII into a form that compiles.

\li is \lstinline; a non-ASCII character inside it kills the build with
"! Improper alphabetic constant" (see tools/lint_inline_unicode.py).

\id{...} is a plain monospace font switch with no listings machinery, so it takes any
character the code face has.  DejaVu Sans Mono has all of these EXCEPT the composition
operator, which becomes maths via \comp.
"""
import io
from pathlib import Path

BOOK = Path(__file__).resolve().parent.parent
COMP = "\u2a3e"   # the one character DejaVu Sans Mono lacks

REPL = {
    "back/appendix_lean.tex": [
        ("\\li{A \u2192 B}", "\\id{A \u2192 B}"),
        ("\\li{\u2200 x, P x}", "\\id{\u2200 x, P x}"),
        ("\\li{\u2203 x, P x}", "\\id{\u2203 x, P x}"),
        ("\\li{P \u2227 Q}", "\\id{P \u2227 Q}"),
        ("\\li{P \u2228 Q}", "\\id{P \u2228 Q}"),
        ("\\li{\u00ac P}", "\\id{\u00ac P}"),
        ("\\li{P \u2192 Q}", "\\id{P \u2192 Q}"),
        ("\\li{P \u2194 Q}", "\\id{P \u2194 Q}"),
        ("\\li{\u27e8a, b\u27e9}", "\\id{\u27e8a, b\u27e9}"),
        ("\\li{c " + COMP + " d}", "\\(c \\comp d\\)"),
        ("\\li{\u27e8rfl, rfl\u27e9}", "\\id{\u27e8rfl, rfl\u27e9}"),
    ],
    "back/appendix_notation.tex": [
        ("\\li{" + COMP + "}", "\\(\\comp\\)"),
    ],
}


def main() -> None:
    for rel, subs in REPL.items():
        p = BOOK / rel
        s = io.open(p, encoding="utf-8", newline="\n").read()
        n = 0
        for a, b in subs:
            if a in s:
                s = s.replace(a, b)
                n += 1
            else:
                print(f"  NOT FOUND in {rel}: {a}")
        io.open(p, "w", encoding="utf-8", newline="\n").write(s)
        print(f"{rel}: {n}/{len(subs)} replaced")


if __name__ == "__main__":
    main()
