# Compile-attempt record

**Historical compile attempt.** Read this record with its own input and compiler revision. [The system guide](../../../README.md) identifies the later accepted M6 milestone and its remaining checks; this attempt supplies no full resource verdict.

Started 2026-10-06 06:42 at a9865274, stopped by me at about 08:30 during P6 (68 of 83 units scheduled).
Reason: the staged compiler's owner reported that 1816cd96 (contained in a9865274) can refuse an unpacked
call after P6 with a false "exceeds the live-qubit budget" (it compared an address width, not qubits held);
fixed in c0eb276e (F58). Restarted from c0eb276e instead of risking the remaining hours. No verdict here.
