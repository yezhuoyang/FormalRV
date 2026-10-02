# Frozen malformed decoder outputs

Captured with the old production `Rules2.compile` before shared service-port validation.
The paired QEC files are the actual source ASTs printed by the production QEC printer.
Do not regenerate these negative controls.

- `reversed`: an authored decoder reading `[3,2)` disappeared as `skip`.
- `symbolic_reversed`: `[n+1,n)` produced a loop whose trip count is zero for every natural n.
- `missing`: an authored decoder without an input band became a system decoder with no reads.

Capture command on the old compiler: `test/service_ports.exe --before DIRECTORY`.
The new compiler refuses all three. `ServicePortsAudit.lean` reads the first and third actual
system files and checks omission/empty input and protocol refusal. The symbolic theorem
proves the printed trip-count arithmetic for every n; it does not claim a formal parse of
the paired QEC file or a whole-file symbolic simulation.
