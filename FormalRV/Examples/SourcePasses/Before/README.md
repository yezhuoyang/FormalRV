# Frozen pre-admission bug

These files were captured from the actual public OCaml parser and R1 compiler before source
pass extraction. `choose(x, x)` was accepted with no gadget refusals and both scalar formals
were emitted into QEC. The call supplies different values for those two positions.

Source admission now refuses this ambiguous interface before any lowering-plan callback.
Do not regenerate these files. The Lean audit independently reads the source and checks the
interface refusal; the saved QEC records what the old compiler actually emitted.
