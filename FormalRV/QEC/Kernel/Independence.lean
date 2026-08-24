/-
  FormalRV.QEC.Kernel.Independence
  ────────────────────────────────
  **THE TWO COLUMNS ARE INDEPENDENT — PROVED, NOT ARRANGED.**

  `Kernel/Syntax.lean` fixes one parametric AST.  `Kernel/Resource.lean` says what a program
  COSTS; `Kernel/Exec.lean` says what it DOES.  Neither imports the other, and that is a real
  guarantee: it makes "a resource proof cannot lean on a correctness proof" a property of the
  import graph, checkable by `grep`, in the spirit of
  `Contract/README.md` R11 and `Shor/ProgramAdapters/CircCostLoops.lean:6-25`.

  But an import-graph guarantee is a statement about PROVENANCE, not about CONTENT.  It rules out
  one column's proofs citing the other's; it does not rule out one column's VALUES being recoverable
  from the other's.  If they were, the separation would be bookkeeping: you could compute the cost
  from the semantics, and a "resource verification" would secretly be a correctness verification.

  This module — the ONLY one permitted to import both — closes that gap.  It proves the columns are
  independent in the strong sense: **neither is a function of the other.**

      resource_does_not_determine_execution   §2
      execution_does_not_determine_resource   §3

  Each is a non-existence statement, not merely "two programs differ": there is NO function at all
  from one column's readings to the other's.  Both are witnessed by two-line programs, so the
  reader can check the witnesses by inspection.

  ## Why each direction is the physically right statement

  * **§2** — two programs that occupy the same tiles, run the same cycles and issue the same
    syscalls can still leave the machine in different states.  Cost is blind to WHERE a patch is.
  * **§3** — a program that allocates a patch and frees it again leaves NO trace in the final
    state, yet genuinely occupied tiles while it ran.  Semantics is blind to TRANSIENT demand.

  The second is the one that matters for resource estimation: peak demand is exactly the quantity a
  final-state semantics cannot see, and it is the quantity a machine must actually provide.

  ## The structural half, for the record (checkable by `grep`, not proved here)

      Resource.lean  mentions no `Kern`, `KernOK`, `step`, `exec`, `run`, `runLoop`
      Exec.lean      mentions no `progCycles`, `progPeakTiles`, `progSyscalls`, `stmtTiles`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.Resource
import FormalRV.QEC.Kernel.Exec
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.Independence

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Exec

/-! ## §1. The witnesses.

Four programs, all two statements or fewer, on the same board and the same start state. -/

/-- Symbolic one-tile regions at two DIFFERENT positions.  `evalRegion` sends them to
`ResourceKernel.pA` and `pB`. -/
def rA : RegionE := (.cells [(.lit 0, .lit 0)])
def rB : RegionE := (.cells [(.lit 0, .lit 2)])

/-- Bring a patch online at `rA`. -/
def allocA : QECProg := .stmt (.alloc rA)
/-- Bring a patch online at `rB` — same size, different place. -/
def allocB : QECProg := .stmt (.alloc rB)

/-- Allocate a patch and immediately retire it.  Net effect on the machine: none. -/
def allocFree : QECProg := .seq (.stmt (.alloc rA)) (.stmt .free)

/-- The environment is irrelevant to every witness; all bounds are literals. -/
def e0 : String → Nat := fun _ => 0

/-! ## §2. ★ RESOURCE DOES NOT DETERMINE EXECUTION.

The concrete executions first, each by `rfl` — closed computation on a four-patch board. -/

theorem allocA_exec : exec tinyBoard e0 allocA emptyKern = some ⟨[pA], none, false, 0⟩ := rfl
theorem allocB_exec : exec tinyBoard e0 allocB emptyKern = some ⟨[pB], none, false, 0⟩ := rfl

/-- `allocA` and `allocB` agree on EVERY resource column. -/
theorem witnesses_agree_on_resource :
    progCycles e0 allocA = progCycles e0 allocB
    ∧ progPeakTiles e0 allocA = progPeakTiles e0 allocB
    ∧ progSyscalls e0 allocA = progSyscalls e0 allocB := by
  refine ⟨rfl, rfl, rfl⟩

/-- ...and they are not the same program: the tile they occupy differs. -/
theorem witnesses_differ_syntactically : allocA ≠ allocB := by
  intro h
  simp [allocA, allocB, rA, rB] at h

/-- **★ BUT THEY EXECUTE DIFFERENTLY.**  The final states put the live patch in different places. -/
theorem witnesses_differ_on_execution :
    exec tinyBoard e0 allocA emptyKern ≠ exec tinyBoard e0 allocB emptyKern := by
  rw [allocA_exec, allocB_exec]
  intro h
  have hk : ([pA] : List Region) = [pB] := by
    injection h with h'
    exact congrArg Kern.live h'
  exact absurd hk (by decide)

/-- **★★ THE RESOURCE READING DOES NOT DETERMINE THE EXECUTED STATE.**
There is NO function from the resource triple `(cycles, peak tiles, syscalls)` to the executed
state — because two programs share a triple and differ in outcome.

Consequence for the pipeline: a resource verification, however complete, can never be
re-interpreted as a correctness verification.  They answer different questions about one AST. -/
theorem resource_does_not_determine_execution :
    ¬ ∃ F : Nat × Nat × Nat → Option Kern,
        ∀ (p : QECProg) (env : String → Nat),
          exec tinyBoard env p emptyKern
            = F (progCycles env p, progPeakTiles env p, progSyscalls env p) := by
  rintro ⟨F, hF⟩
  have hA := hF allocA e0
  have hB := hF allocB e0
  obtain ⟨hc, ht, hs⟩ := witnesses_agree_on_resource
  rw [hc, ht, hs] at hA
  exact witnesses_differ_on_execution (hA.trans hB.symm)

/-! ## §3. ★ EXECUTION DOES NOT DETERMINE RESOURCE.

The sharper direction.  `allocFree` allocates a patch and frees it: the machine ends exactly where
it started (`free` is `live.tail`), so the semantics cannot distinguish it from `skip`.  Its PEAK
TILE DEMAND is not zero, and a machine providing zero tiles could not run it. -/

theorem allocFree_exec : exec tinyBoard e0 allocFree emptyKern = some emptyKern := rfl
theorem skip_exec : exec tinyBoard e0 QECProg.skip emptyKern = some emptyKern := rfl

/-- **★ THE SAME EXECUTION.**  `allocFree` and `skip` both leave the machine untouched. -/
theorem allocFree_executes_as_skip :
    exec tinyBoard e0 allocFree emptyKern = exec tinyBoard e0 QECProg.skip emptyKern := by
  rw [allocFree_exec, skip_exec]

/-- ...and it really does run — this is not two refusals being equal. -/
theorem allocFree_runs : (exec tinyBoard e0 allocFree emptyKern).isSome = true := by
  rw [allocFree_exec]; rfl

/-- **★ BUT NOT THE SAME COST.**  `allocFree` occupies a tile while it runs; `skip` never does. -/
theorem allocFree_costs_more_than_skip :
    progPeakTiles e0 allocFree = 1 ∧ progPeakTiles e0 QECProg.skip = 0 := by
  refine ⟨rfl, rfl⟩

/-- **★★ THERE IS NO FUNCTION FROM THE EXECUTED STATE TO THE PEAK TILE DEMAND.**

This is the direction that matters for resource estimation.  Peak demand is precisely what a
final-state semantics cannot recover: a program can allocate, use and release an arbitrarily large
region and end where it began.  So a correctness proof — however strong — never entails a space
bound, and the resource column is not redundant. -/
theorem execution_does_not_determine_resource :
    ¬ ∃ G : Option Kern → Nat,
        ∀ (p : QECProg) (env : String → Nat),
          progPeakTiles env p = G (exec tinyBoard env p emptyKern) := by
  rintro ⟨G, hG⟩
  have h1 := hG allocFree e0
  have h2 := hG QECProg.skip e0
  rw [allocFree_executes_as_skip] at h1
  obtain ⟨ha, hs⟩ := allocFree_costs_more_than_skip
  rw [ha] at h1
  rw [hs] at h2
  omega

/-! ## §4. ★ THE SAME, FOR THE CYCLE COLUMN.

Peak tiles is the most striking case, but the point is not special to it: transient work of any
kind is invisible to a final-state semantics once it is undone. -/

/-- Two programs, same final state, different syscall counts: `request … release` is a no-op on the
machine and two system calls on the ledger. -/
def reqRel : QECProg := .seq (.stmt (.request rB)) (.stmt .release)

theorem reqRel_exec : exec tinyBoard e0 reqRel emptyKern = some emptyKern := rfl

theorem reqRel_executes_as_skip :
    exec tinyBoard e0 reqRel emptyKern = exec tinyBoard e0 QECProg.skip emptyKern := by
  rw [reqRel_exec, skip_exec]

/-- **★ TWO SYSCALLS, INVISIBLE TO THE SEMANTICS.**  The system calls happened; the final state does
not record them.  This is why the syscall column had to be a walk over the PROGRAM TEXT — and why
`request`/`release` being AST nodes is load-bearing rather than cosmetic. -/
theorem syscalls_invisible_to_execution :
    progSyscalls e0 reqRel = 2
    ∧ progSyscalls e0 QECProg.skip = 0
    ∧ exec tinyBoard e0 reqRel emptyKern = exec tinyBoard e0 QECProg.skip emptyKern := by
  refine ⟨rfl, rfl, reqRel_executes_as_skip⟩

/-! ## §5. ★ AND THEY ARE BOTH NON-TRIVIAL.

Two independent columns are worthless if either is constant.  §5 pins that neither is. -/

/-- The resource column separates programs. -/
theorem resource_is_not_constant :
    progPeakTiles e0 allocFree ≠ progPeakTiles e0 QECProg.skip := by
  obtain ⟨ha, hs⟩ := allocFree_costs_more_than_skip
  rw [ha, hs]; omega

/-- The execution column separates programs. -/
theorem execution_is_not_constant :
    exec tinyBoard e0 allocA emptyKern ≠ exec tinyBoard e0 allocB emptyKern :=
  witnesses_differ_on_execution

/-- **THE SUMMARY.**  Both columns are non-constant, and neither determines the other.  That is the
precise sense in which resource verification and correctness verification are independent
activities over one frozen program. -/
theorem columns_are_independent :
    (¬ ∃ F : Nat × Nat × Nat → Option Kern,
        ∀ (p : QECProg) (env : String → Nat),
          exec tinyBoard env p emptyKern
            = F (progCycles env p, progPeakTiles env p, progSyscalls env p))
    ∧ (¬ ∃ G : Option Kern → Nat,
        ∀ (p : QECProg) (env : String → Nat),
          progPeakTiles env p = G (exec tinyBoard env p emptyKern)) :=
  ⟨resource_does_not_determine_execution, execution_does_not_determine_resource⟩

/-! ## §6. THE GATE. -/

#verify_clean allocA_exec
#verify_clean allocB_exec
#verify_clean witnesses_agree_on_resource
#verify_clean witnesses_differ_syntactically
#verify_clean witnesses_differ_on_execution
#verify_clean resource_does_not_determine_execution
#verify_clean allocFree_exec
#verify_clean skip_exec
#verify_clean allocFree_executes_as_skip
#verify_clean allocFree_runs
#verify_clean allocFree_costs_more_than_skip
#verify_clean execution_does_not_determine_resource
#verify_clean reqRel_exec
#verify_clean reqRel_executes_as_skip
#verify_clean syscalls_invisible_to_execution
#verify_clean resource_is_not_constant
#verify_clean execution_is_not_constant
#verify_clean columns_are_independent

end FormalRV.QEC.Kernel.Independence
