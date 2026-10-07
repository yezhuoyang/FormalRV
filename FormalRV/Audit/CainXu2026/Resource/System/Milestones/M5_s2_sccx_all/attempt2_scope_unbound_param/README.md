# Compile-attempt record

**Historical compile attempt.** Read this record with its own input and compiler revision. [The system guide](../../../README.md) identifies the later accepted M6 milestone and its remaining checks; this attempt supplies no full resource verdict.

Second M5 attempt (2026-10-07 00:43 to 03:36, 10,389 s): refused right after P6 by the P7 scope check,
`scope: mulAccConst/span: unbound parameter qecParam11` (sys_scope.ml). qecParam11 is a formal of
ctrlAddConst passed to cPrepMasked's per-block (`over`) family merge; the span emitted for the
per-block merge apparently still names its caller's formal one level up. Staged-compiler defect,
reported to its owner (formalrv-89). No listing, no dump. P6 9,448 s (unaryQROMSegCoh 6,718 s).
