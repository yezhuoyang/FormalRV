import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Syscall
import FormalRV.QEC.Syscall.PPMContract
import FormalRV.Verifier.ProofGate

/-!
# High-rate surgery: one seam measuring several logical operators

This module compares one batched seam measuring a list of logical targets (`surgeryBatchBlock`,
built on `mergeBatch`) with one seam per target (`serialBlocks`): both count one PPM per target, but
the batch costs `d` cycles where the serial form costs `d` per target, for every target list and
distance (`batch_cycles`, `serial_cycles`, `high_rate_speedup`, `speedup_is_strict`). These are
identities about the cost walk only: `columns_cannot_tell_real_from_fake` shows that the columns
coincide for `[a, b]` and `[a, a]`, `duplicate_batch_is_a_fake_speedup` pins the resulting fake
speedup, and Cain–Xu's gadget obligations are not discharged here. `progMaxBatch` and
`providerCovers` require a surgery provider whose parallelism covers the widest batch, and the
low-rate provider `lowRateSequential` refuses every batched program (`lowRate_refuses_batched`)
while accepting serial ones (`lowRate_accepts_serial`). `batch_corridor_is_the_union` shows that the
batch requests one corridor over the union of its targets' patches.

## Source

Cain–Xu (arXiv:2603.28627) build their headline architectures on low-rate surgery,
`dim ker H_X'ᵀ = 1`, which measures one logical operator per gadget (main.tex:437), and name
sequential PPM execution as their bottleneck (main.tex:226). Their time-efficient architecture rests
on high-rate surgery, `dim ker H_X'ᵀ = t > 1`, where one gadget measures up to `t` logical operators
of disjoint logical support in one `τ_s` window, the ancilla being a union of disjoint graph-based
ancilla systems (main.tex:439, :766).

## Cost model

`Resource.stmtCycles` charges time only at `.extract`, and a surgery block emits one `.extract d`
per seam, so a merge over `k` patches already costs `d`, not `k · d`. `QECStmt.mergeBatch` only adds
a way to say that one seam carries several operators; `evalStmt` grounds it as one merge over the
union of the targets' patches, as it does `condMerge`, so the reference monitor has no batch rule.

## Why §2 is not a physical speedup

`mergeBatch` accepts any target list: the same operator five times gives `progPPMs = 5` at
`progCycles = d`. No well-formedness predicate on `List LTarget` gates §2's `high_rate_speedup` and
`speedup_is_strict`, so they must not be quoted as a speedup; the rank column `progPPMRank`
(`QEC/Semantics/BatchRank.lean`) is the count that a duplicated batch does not inflate. Logical
disjointness would still only be necessary: Cain–Xu's gadget obligations (merged-code distance
`Θ(d)`, qLDPC preservation, `τ_s = Θ(d)`) are instantiated in the paper only at `t = 1`, the paper
gives no construction for an arbitrary non-overlapping set, and nothing here discharges them. A
batched program can be claimed only after exhibiting a provider with `parallelism > 1` and
discharging `SurgeryProviderOK` for it.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.QEC.Semantics.BS

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Syscall

/-! ## §1. The two blocks. -/

/-- One seam measuring one logical operator — the low-rate gadget, in `LTarget` form. -/
def surgeryOneBlock (L : Layout) (d : IdxExpr) (t : LTarget) : QECProg :=
  .seq (.stmt (.request (L.corridor (LTarget.patches t))))
    (.seq (.stmt (.mergeOp t))
      (.seq (.stmt (.extract d))
        (.seq (.stmt .split)
          (.seq (.stmt .release) (.stmt (.decode d))))))

/-- **One seam measuring `k` logical operators** — the high-rate gadget.  Structurally the
same six-node block; only the merge statement and the corridor's extent differ, the corridor now
spanning the union of every target's patches, which is the paper's own union-ancilla reading. -/
def surgeryBatchBlock (L : Layout) (d : IdxExpr) (ts : List LTarget) : QECProg :=
  .seq (.stmt (.request (L.corridor (ts.flatMap LTarget.patches))))
    (.seq (.stmt (.mergeBatch ts))
      (.seq (.stmt (.extract d))
        (.seq (.stmt .split)
          (.seq (.stmt .release) (.stmt (.decode d))))))

/-- `k` low-rate gadgets, one after another — what the model could express before. -/
def serialBlocks (L : Layout) (d : IdxExpr) : List LTarget → QECProg
  | [] => .skip
  | t :: ts => .seq (surgeryOneBlock L d t) (serialBlocks L d ts)

/-! ## §2. The speedup, ∀ target list and ∀ distance. -/

/-- The batched block costs one surgery window, whatever the batch width. -/
theorem batch_cycles (L : Layout) (d : IdxExpr) (env : String → Nat) (ts : List LTarget) :
    progCycles env (surgeryBatchBlock L d ts) = d.eval env := by
  show 0 + (0 + (d.eval env + (0 + (0 + 0)))) = d.eval env
  omega

/-- ...and measures every operator in it. -/
theorem batch_ppms (L : Layout) (d : IdxExpr) (env : String → Nat) (ts : List LTarget) :
    progPPMs env (surgeryBatchBlock L d ts) = ts.length := by
  show 0 + (ts.length + (0 + (0 + (0 + 0)))) = ts.length
  omega

/-- **And it is still one seam** — so the routing monitor, the space column and
`compileStmt_cycle_count`'s `cycles = seams · d` law all keep their meaning. -/
theorem batch_seams (L : Layout) (d : IdxExpr) (env : String → Nat) (ts : List LTarget) :
    progMerges env (surgeryBatchBlock L d ts) = 1 := by
  show 0 + (1 + (0 + (0 + (0 + 0)))) = 1
  omega

/-- The serial form measures the same operators... -/
theorem serial_ppms (L : Layout) (d : IdxExpr) (env : String → Nat) :
    ∀ (ts : List LTarget), progPPMs env (serialBlocks L d ts) = ts.length
  | [] => rfl
  | t :: ts => by
      show progPPMs env (surgeryOneBlock L d t) + progPPMs env (serialBlocks L d ts) = _
      rw [serial_ppms L d env ts]
      show 0 + (1 + (0 + (0 + (0 + 0)))) + ts.length = (t :: ts).length
      rw [List.length_cons]
      omega

/-- ...and pays a full surgery window for each. -/
theorem serial_cycles (L : Layout) (d : IdxExpr) (env : String → Nat) :
    ∀ (ts : List LTarget), progCycles env (serialBlocks L d ts) = ts.length * d.eval env
  | [] => by show 0 = 0 * d.eval env; omega
  | t :: ts => by
      show progCycles env (surgeryOneBlock L d t) + progCycles env (serialBlocks L d ts) = _
      rw [serial_cycles L d env ts]
      show 0 + (0 + (d.eval env + (0 + (0 + 0)))) + ts.length * d.eval env
          = (t :: ts).length * d.eval env
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- **Quarantined — see §7.**  This is an identity about the cost walk.  It becomes a speedup
claim only once `ts` is known well-formed (pairwise logically disjoint, nonempty); with duplicates
it reports a speedup that does not exist.

**The high-rate speedup (conditional on well-formedness).**  Same logical operators measured,
`k`-fold less time — ∀ target list, ∀ layout, ∀ distance, ∀ environment.  This is the statement the
model previously could not make, and it is now a theorem rather than an aspiration. -/
theorem high_rate_speedup (L : Layout) (d : IdxExpr) (env : String → Nat) (ts : List LTarget) :
    progPPMs env (surgeryBatchBlock L d ts) = progPPMs env (serialBlocks L d ts)
    ∧ progCycles env (serialBlocks L d ts)
        = ts.length * progCycles env (surgeryBatchBlock L d ts) := by
  refine ⟨?_, ?_⟩
  · rw [batch_ppms, serial_ppms]
  · rw [serial_cycles, batch_cycles]

/-- **And the speedup is strict once the batch is wide.** -/
theorem speedup_is_strict (L : Layout) (d : IdxExpr) (env : String → Nat) (ts : List LTarget)
    (hk : 2 ≤ ts.length) (hd : 0 < d.eval env) :
    progCycles env (surgeryBatchBlock L d ts) < progCycles env (serialBlocks L d ts) := by
  rw [batch_cycles, serial_cycles]
  have : 2 * d.eval env ≤ ts.length * d.eval env := Nat.mul_le_mul_right _ hk
  omega

/-! ## §3. The batch runs, and the ledger is general. -/

/-- **A batched block passes the kernel's syscall discipline**, at every batch and every
distance — the scan's new arm mirrors `mergeOp` exactly, because one batch is one seam. -/
theorem batch_syscallOK (L : Layout) (d : IdxExpr) (ts : List LTarget) :
    FormalRV.QEC.Kernel.Syscall.syscallOK (surgeryBatchBlock L d ts) = true := rfl

/-- **Operators measured is never below seams opened**, on every statement but one — the ledger
in which the speedup is visible.  Equality for every pre-existing statement; a batch is where they
part.  The hypothesis excludes the empty batch, which the control below exhibits. -/
theorem stmtPPMs_ge_stmtMerges (s : QECStmt) (hne : ∀ ts, s = .mergeBatch ts → ts ≠ []) :
    stmtMerges s ≤ stmtPPMs s := by
  cases s with
  | alloc _ => exact Nat.le_refl 0
  | free => exact Nat.le_refl 0
  | request _ => exact Nat.le_refl 0
  | mergeOp _ => exact Nat.le_refl 1
  | condMerge _ _ _ => exact Nat.le_refl 1
  | mergeBatch ts =>
      have h := hne ts rfl
      show 1 ≤ ts.length
      cases ts with
      | nil => exact absurd rfl h
      | cons _ _ => simp
  | extract _ => exact Nat.le_refl 0
  | split => exact Nat.le_refl 0
  | release => exact Nat.le_refl 0
  | decode _ => exact Nat.le_refl 0
  | magic _ _ => exact Nat.le_refl 0
  -- The deferred-Clifford-frame arms (`Syntax.lean` §frameUpd/condFrame/ppmRot): none opens a seam
  -- and none measures a logical operator, so both `Resource.lean` counters price them at 0.
  | frameUpd _ => exact Nat.le_refl 0
  | condFrame _ _ => exact Nat.le_refl 0
  | ppmRot _ _ _ _ _ _ _ => exact Nat.le_refl 0

/-- **The one exception, exhibited.**  An empty batch opens a seam and measures nothing.  The
ledger excludes it by hypothesis rather than absorbing it silently, and a well-formedness pass
should reject it outright — a seam that measures no operator is not a physical gadget. -/
theorem empty_batch_is_degenerate :
    stmtMerges (.mergeBatch []) = 1 ∧ stmtPPMs (.mergeBatch []) = 0 := ⟨rfl, rfl⟩

/-! ## §4. The honesty gate — a batch needs a provider that can serve it. -/

/-- Width of the widest batch a statement contains. -/
def stmtBatchWidth : QECStmt → Nat
  | .mergeBatch ts => ts.length
  | _ => 0

/-- **The widest batch in a program** — the degree `t` a provider must exhibit to serve it. -/
def progMaxBatch : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtBatchWidth s
  | .seq a b => max (progMaxBatch a) (progMaxBatch b)
  | .forRange _ _ _ b => progMaxBatch b
  -- Zero, and `QECProg.hasCall` is what makes that safe to write.  This walk takes no gadget
  --   environment, so it cannot see a callee's batch width — the body is deliberately not in the
  --   node.  A program whose widest batch sits inside a gadget therefore reports `0` here, which is
  --   the "provider needs no degree at all" answer.  `QECProg.call`'s own docstring names the rule:
  --   a cost is only meaningful on a program with `hasCall = false`, so `resolve` first.
  | .call _ _ => 0

theorem progMaxBatch_batchBlock (L : Layout) (d : IdxExpr) (ts : List LTarget) :
    progMaxBatch (surgeryBatchBlock L d ts) = ts.length := by
  show max 0 (max ts.length (max 0 (max 0 (max 0 0)))) = ts.length
  simp

/-- A program of low-rate gadgets contains no batch at all. -/
theorem progMaxBatch_serial (L : Layout) (d : IdxExpr) :
    ∀ (ts : List LTarget), progMaxBatch (serialBlocks L d ts) = 0
  | [] => rfl
  | t :: ts => by
      show max (progMaxBatch (surgeryOneBlock L d t)) (progMaxBatch (serialBlocks L d ts)) = 0
      rw [progMaxBatch_serial L d ts]
      show max (max 0 (max 0 (max 0 (max 0 (max 0 0))))) 0 = 0
      simp

/-- **The gate.**  A program may be run only by a provider whose parallelism covers its widest
batch.  This is the clause that keeps the §2 speedup honest. -/
def providerCovers (S : SurgeryProvider) (p : QECProg) : Bool :=
  decide (progMaxBatch p ≤ S.parallelism)

/-- **The repository's only provider refuses every batched program.**  `lowRateSequential` has
`parallelism = 1` — the paper's low-rate surgery — so nothing built today may claim the high-rate
speedup.  Exhibiting a `t > 1` provider and discharging `SurgeryProviderOK` is the outstanding work,
and the paper does not do it either (`main.tex:778`, "future work can benchmark and optimize logical
gadgets for measuring parallel PPMs"). -/
theorem lowRate_refuses_batched (p : QECProg) (h : 2 ≤ progMaxBatch p) :
    providerCovers lowRateSequential p = false := by
  unfold providerCovers
  have : lowRateSequential.parallelism = 1 := rfl
  simp only [decide_eq_false_iff_not, this]
  omega

/-- ...and it accepts every serial program, so the refusal is attributable to the batch and not to
the provider being useless. -/
theorem lowRate_accepts_serial (L : Layout) (d : IdxExpr) (ts : List LTarget) :
    providerCovers lowRateSequential (serialBlocks L d ts) = true := by
  unfold providerCovers
  rw [progMaxBatch_serial L d ts]
  decide

/-- **And a degree-`t` provider accepts batches up to `t`** — the positive half, so the gate is
a real hinge rather than a blanket refusal. -/
theorem wide_provider_accepts (S : SurgeryProvider) (L : Layout) (d : IdxExpr) (ts : List LTarget)
    (h : ts.length ≤ S.parallelism) :
    providerCovers S (surgeryBatchBlock L d ts) = true := by
  unfold providerCovers
  rw [progMaxBatch_batchBlock]
  exact decide_eq_true h

/-! ## §5. What the batch costs in space — the trade, not a free lunch. -/

/-- **The corridor spans the union.**  Time is flat in the batch width; the routing corridor is
not.  `L.corridor` is applied to every target's patches, so a wider batch demands a wider corridor —
which is exactly the paper's `|𝒜| = O(|P̄| log³|P̄|)` scaling with the combined support, and the
reason `serveBatch` charges the provider for the summed weight. -/
theorem batch_corridor_is_the_union (L : Layout) (d : IdxExpr) (ts : List LTarget) :
    surgeryBatchBlock L d ts
      = .seq (.stmt (.request (L.corridor (ts.flatMap LTarget.patches))))
          (.seq (.stmt (.mergeBatch ts))
            (.seq (.stmt (.extract d))
              (.seq (.stmt .split)
                (.seq (.stmt .release) (.stmt (.decode d)))))) := rfl

/-! ## §7. The hole, pinned.

Written in the same increment as the defect, so it cannot be lost.  These are `#guard`-style facts
about the cost walk, and each one is a reason §2 may not be quoted as a physical speedup. -/

/-- A single logical operator, spanning two patches. -/
def oneOp : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]

/-- **The same operator five times is scored as five.**  `progPPMs = 5` at `progCycles = d`, so
§2's ledger reports a five-fold speedup for measuring one operator five times.  This is the hole a
well-formedness predicate on `List LTarget` must close; until then §2 is a cost-walk identity and
nothing more. -/
theorem duplicate_batch_is_a_fake_speedup (L : Layout) (env : String → Nat) :
    progPPMs env (surgeryBatchBlock L (.lit 25) [oneOp, oneOp, oneOp, oneOp, oneOp]) = 5
    ∧ progCycles env (surgeryBatchBlock L (.lit 25) [oneOp, oneOp, oneOp, oneOp, oneOp]) = 25 := by
  refine ⟨?_, ?_⟩
  · show 0 + (5 + (0 + (0 + (0 + 0)))) = 5
    omega
  · show 0 + (0 + (25 + (0 + (0 + 0)))) = 25
    omega

/-- **And the cost walk cannot see the difference.**  A genuine two-operator batch and a
duplicated one-operator batch have identical columns — so no theorem in §2 distinguishes a real
speedup from a fabricated one.  That is precisely why the predicate must live at the syntax, not in
a docstring. -/
theorem columns_cannot_tell_real_from_fake (L : Layout) (env : String → Nat) (a b : LTarget) :
    progPPMs env (surgeryBatchBlock L (.lit 25) [a, b])
      = progPPMs env (surgeryBatchBlock L (.lit 25) [a, a])
    ∧ progCycles env (surgeryBatchBlock L (.lit 25) [a, b])
      = progCycles env (surgeryBatchBlock L (.lit 25) [a, a]) := by
  refine ⟨rfl, rfl⟩

/-! ## §6. The gate. -/

#verify_clean batch_cycles
#verify_clean batch_ppms
#verify_clean batch_seams
#verify_clean serial_ppms
#verify_clean serial_cycles
#verify_clean high_rate_speedup
#verify_clean speedup_is_strict
#verify_clean batch_syscallOK
#verify_clean stmtPPMs_ge_stmtMerges
#verify_clean empty_batch_is_degenerate
#verify_clean progMaxBatch_batchBlock
#verify_clean progMaxBatch_serial
#verify_clean lowRate_refuses_batched
#verify_clean lowRate_accepts_serial
#verify_clean wide_provider_accepts
#verify_clean batch_corridor_is_the_union
#verify_clean duplicate_batch_is_a_fake_speedup
#verify_clean columns_cannot_tell_real_from_fake

end FormalRV.QEC.Semantics.BS
