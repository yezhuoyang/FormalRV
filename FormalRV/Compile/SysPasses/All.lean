import FormalRV.Compile.SysPasses.Syscall
import FormalRV.Compile.SysPasses.SyscallOrder
import FormalRV.Compile.SysPasses.Reorder
import FormalRV.Compile.SysPasses.Layout
import FormalRV.Compile.SysPasses.Capacity
import FormalRV.Compile.SysPasses.Ladder
import FormalRV.Compile.SysPasses.Records
import FormalRV.Compile.SysPasses.Keep
import FormalRV.Compile.SysPasses.Census
import FormalRV.Compile.SysPasses.Order
import FormalRV.Compile.SysPasses.Allocation
import FormalRV.Compile.SysPasses.Spans
import FormalRV.Compile.SysPasses.Trips
import FormalRV.Compile.SysPasses.Certificate
import FormalRV.Compile.SysPasses.Monotone
import FormalRV.Compile.SysPasses.ProverFacts
import FormalRV.Compile.SysPasses.Chain

/-!
# The staged `.qec → .sysprog` checkers' soundness, every module

Design: `docs/design/QEC_TO_SYS_PASSES.md` (the Lean table in §7).  Imported by `FormalRV.lean`,
so the shared build keeps these modules green.
-/
