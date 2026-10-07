# Compile-attempt record

**Historical compile attempt.** Read this record with its own input and compiler revision. [The system guide](../../../README.md) identifies the later accepted M6 milestone and its remaining checks; this attempt supplies no full resource verdict.

First M5 attempt (2026-10-06 21:44 to 2026-10-07 00:39, 10,519 s): refused after P6 with
`missing system resource contract for maskedPhaseParity`. The S2 edit renamed the gadget
maskedPhaseFlips -> maskedPhaseParity, and Full/CainXu2026.sysspec still named the old one. Fixed
by renaming that entry (same loose contract as before). No listing, no dump. Measured on the way:
front end to C5 55 min; P6 9,441 s, of which unaryQROMSegCoh 6,590 s (was 11,690 s in M4).
