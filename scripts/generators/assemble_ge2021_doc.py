"""Splice the generated program listing into docs/GE2021_PROGRAM.md.

Two-step regeneration:

    LEAN_NUM_THREADS=2 lake env lean scripts/emitters/print_ge2021.lean   # -> docs/GE2021_PROGRAM.pp.txt
    python scripts/generators/assemble_ge2021_doc.py                        # -> docs/GE2021_PROGRAM.md

The prose sections of the .md are hand-written and are NOT touched.  Only the region between the
BEGIN/END markers is replaced, so this is idempotent: run it as often as you like.

On the first run the placeholder `@@PROGRAM@@` is consumed and replaced by the marker block.
Exits non-zero (and changes nothing) if neither the placeholder nor the markers are present, so a
malformed document is never silently half-written.
"""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
MD = ROOT / "docs" / "GE2021_PROGRAM.md"
PP = ROOT / "docs" / "GE2021_PROGRAM.pp.txt"

BEGIN = "<!-- BEGIN GENERATED — scripts/emitters/print_ge2021.lean, do not hand-edit -->"
END = "<!-- END GENERATED -->"
PLACEHOLDER = "@@PROGRAM@@"


def main() -> int:
    if not PP.exists():
        print(f"missing {PP} — run scripts/emitters/print_ge2021.lean first", file=sys.stderr)
        return 1

    listing = PP.read_text(encoding="utf-8").rstrip("\n")
    if "```" in listing:
        print("listing contains a fence delimiter; refusing to embed", file=sys.stderr)
        return 1

    block = f"{BEGIN}\n\n```text\n{listing}\n```\n\n{END}"
    doc = MD.read_text(encoding="utf-8")

    if PLACEHOLDER in doc:
        doc = doc.replace(PLACEHOLDER, block)
    elif BEGIN in doc and END in doc:
        head = doc[: doc.index(BEGIN)]
        tail = doc[doc.index(END) + len(END):]
        doc = head + block + tail
    else:
        print(
            f"{MD} has neither {PLACEHOLDER} nor the BEGIN/END markers — nothing spliced",
            file=sys.stderr,
        )
        return 1

    MD.write_text(doc, encoding="utf-8")
    print(f"spliced {len(listing.splitlines())} generated lines into {MD.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
