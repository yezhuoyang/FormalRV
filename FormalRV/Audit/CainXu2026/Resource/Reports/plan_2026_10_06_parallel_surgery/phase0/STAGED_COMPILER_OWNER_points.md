# Points from the staged compiler's owner on the lowering (2026-10-06, after reading design 3.5, 3.6, 4)

Input to the phase-0 gate. No blocker to "no new `.sysprog` op". Three points to settle in phase 0, two reuse
suggestions, one note on D4.

## To settle

1. **Bridge qubits make a round a cross-helper object.** Slot 0 touches all bridges; slot v+1 touches bridge v.
   - Ordering: L1's acyclicity rule and C2's helper check are per helper today. The order that makes the round
     measure commuting rows is a property of the pair of calls, and nothing checks it across calls. The
     "open / bridge gates / close" form does not remove this. Options: (a) a per-system L1 rule that reads the
     bridge gates of all slots' calls of one round together (a new L1 rule); (b) bridge gates emitted in the
     caller, between the calls, with helpers cut into open and close halves, and L1 checking the caller's round
     as a whole against the system's rows. The owner prefers (b). **V1 must decide between (a) and (b), not
     only find an order.**
   - Scheduling: P6 sees slot 0's call and each port call sharing cells (the bridges), so K6/C6 serialise every
     port slot against the data slot unless the bridge cells are passed so P6 sees which window of each call
     touches them (the port-window mechanism of packed calls). With bridge gates inside the helpers the 65 calls
     of a round are expected to serialise against slot 0. **The cost model needs a line for this.**
2. **Mixed-letter rows through the round templates.** C2 `check_helper` simulates and L1 has the mixed-letter
   acyclicity condition, but `colour-rounds` and `layered-rounds` (in every paper's option list) choose gate
   orders with CSS-shaped assumptions and have not been run on a non-CSS code at this scale. **Add to phase 0
   (needs a compiler run, so after the running compile): one mid-scale part through P2 with the GE option list;
   does the layered template accept it or fall back to the serial ladder (22 layers becoming hundreds)?**
3. **Outcome parities.** A mask that is a table read is expressible today in the IR
   (`Parity (binder, n, mask, bands, dst, bits)`), printed `⊕ v < n . (c[…] ∧ mask)`; L3 follows the bits whose
   table entry is 1 and needs the table's values at check time (listing tables have them). What the VMs accept
   is V0. Avoid the 780,000-line chain form: P6 places every operation.

## Reuse

- Represent a part internally as a derived `Code.block` (n = block n + part ancillas, stabs = the printed rows
  in printed order): helper generation, `helper_checks`, C2's helper check, L1's per-check rule, load
  measurement and the printed contract then come from existing functions; "identical slots share one helper"
  is the existing per-code helper naming. The certificate (A-S*) stays new.
- C6 trips: give the slots' blocks through a quantified `requires` (distinct bound blocks); the prover uses
  such clauses since 6e3e8f8e/b40d5433 and F55's literal-bound rule covers per-round cells. Expect zero
  unverified; a non-zero count is a defect to fix.

## D4

`reserve-maintenance` (multi-family since 15a13251) reserves the bound blocks' base rounds for the whole
program, so under it a window is double-charged in P6's capacity as well as in the VM. Sound and consistent
with the VM, but it stretches windows. D4 should say whether the reserve may be lifted for bound blocks during
a window.
