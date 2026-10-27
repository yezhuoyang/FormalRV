import FormalRV.Compile.Passes.Allocation.AllocationSound.Walk
import FormalRV.Compile.Passes.Allocation.AllocationSound.Rules
import FormalRV.Compile.Passes.Allocation.AllocationSound.Main

/-!
# The layout rules allocate soundly

`Allocation` states what the allocations of a printed program must satisfy: every allocation
site fresh, every ancilla allocated before use and in scope, every band sized to the
measurements that consume it.  This module proves that every program the layout rules produce
passes that walk, at every parameter point: the rules place every band at the cursors and move
the cursors past it, so the ledger's bands all lie below the cursors (`Good`).

The parts, in order: `Walk` (the invariant, statements, walking programs, the surgery block,
loops and cursors), `Rules` (each layout rule allocates soundly), `Main` (conversion keeps the
walk, the main theorem `lays_alloc`, calls, and `ledger_sound` for printed programs).
-/
