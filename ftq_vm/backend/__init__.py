"""FTQ-VM backend — ⚠ TWO UNRELATED VMs LIVE IN THIS PACKAGE.  Know which one you are reading.

They share the namespace, the name `VMError`, and the word "VM", and they share NO code.  A reader
who opens `models.py` (780 lines of pydantic schemas) will reasonably think it is the model under
audit.  It is not.

  ── THE PARAMETRIC VM — the artifact the two review documents describe ──────────────────────────
     system_params.py   ★ THE ONE DECLARATION.  `SystemParams`; every preset lives here, and
                        `parametric.Machine` / `reaction.ReactionModel` are DERIVED VIEWS of it.
                        Everything computable is a `@property`, so no quantity is stored twice.
     parse_listing.py   the printed-form parser (Lean emits it, this reads it back)
     parametric.py      the EXPANDER: every event, no shortcut.  Obviously correct, hopeless at scale
     summary.py         the SUMMARIZER: walks the program; the one trusted at RSA-2048
     causality.py       syndrome records, decode obligations, magic provenance
     reaction.py        reaction time DERIVED from a declared classical system
     factory_geometry.py  the CCZ factory's area and latency, from GE2021's own script
     faults.py          the closed fault-kind registry
     solver.py expr.py poly.py   the symbolic machinery (affine forms, polyhedra, Faulhaber sums)
     diagnose.py        reporting only — no engine reads it
     difftest.py crosscheck_*.py roundtrip.py   the harnesses that make the above checkable
     tests/test_parameter_sensitivity.py   ★ every field of `SystemParams` must be able to change an
                        answer.  Five were declared and could not; a sixth was read only inside a
                        fault's message string.  A parameter that cannot bind reads as a knob and is
                        a decoration, which is the same rule the fault registry applies to checks.

  ── THE LEGACY DEVICE-PROGRAM VM — an earlier, unrelated engine ─────────────────────────────────
     models.py loader.py simulator.py checker.py device_program.py
     factory.py gates.py stats.py certificate.py check_certificate.py report.py tui.py cli.py
     It has its OWN error type (`VMErrorKind`, a typed enum) and its own program format
     (`DEVICE-PROGRAM 1.0`, eight opcodes, no loops).  ~4,300 lines.  Nothing in the parametric VM
     imports it, and no figure in `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` comes from it.

⚠ WHY THIS IS DECLARED RATHER THAN FIXED BY MOVING FILES.  Relocating the legacy engine to
`ftq_vm/legacy/` is the right end state and is NOT done here: most of the 188 legacy tests import it
by its current path, and a rename that large during an active review would bury exactly the diffs a
reviewer needs to follow.  The split is declared instead, because the defect was that a reader had
no way to tell the two apart — this file was one line long, naming only the legacy half.
"""
