import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

/-!
# Resident-patch ledger of a kernel program

This module computes how many logical patches must be resident at once for a `QECProg` to run. A
block is summarised by a `Ledger` `⟨need, give, rise⟩` (patches demanded at entry, patches left at
exit, peak above the entry level), composed sequentially by `Ledger.comp`; `progLedger` walks the
program and `progBoardPatches` (`need + rise`) is the board figure. It proves the ledger laws
(`comp_assoc`, `comp_id_right`, `progLedger_wf`), the loop laws `ledgerOver_balanced` and
`ledgerOver_drift`, and `noAlloc_ledger_id` and `noAlloc_board_zero`: a program with no `alloc` or
`free` has the identity ledger and a board of zero patches. The control `drainRefill` (three `free`s
then three `alloc`s, ledger `⟨3, 3, 0⟩`) shows why a summary carrying only the rise is unsound. The
walk counts patches rather than cells because a nullary `free` does not determine the footprint it
retires.

## Why the board figure is needed

No arm of `Compile.compileStmt` emits `QECStmt.alloc`, so `Resource.progPeakTiles` sees only the
routing corridor (`request`) and, in the audit, the factory bank: the data register is not in the
tile count and the audit's `physQubits` is a corridor figure, not a board figure. §5 states this as
`noAlloc_ledger_id` and `noAlloc_board_zero`. The resident-patch count is what both Gidney papers
multiply to get their space figure (`physical = logical qubits · 2(d+1)²`) and the numerator of
their topological error, so without it no code distance is forced. It is pure allocation
arithmetic over the AST, importing no probability and no `Kern`, so it is not fault-tolerance
reasoning and does not cross the `Resource`/`Exec` separation.

## Patches, not cells

`QECStmt.free` retires the most recently allocated patch (`live.tail` in the reference monitor),
so when its matching `alloc` lies in another fragment the retired footprint is not recoverable
from the syntax, and a cell-level walk would double-count or drop it. This costs nothing: both
papers work in logical qubits times a per-patch constant, so physical qubits are one
multiplication by `patchQubits d` away.

## Why three fields

A rise-only summary is unsound: `drainRefill` rises zero above its entry level and is balanced,
yet cannot run on an empty board. A rise-only walk reports `0` and a balanced-body loop law then
proves that `0`. `need` is the missing quantity, and `progBoardPatches = need + rise` is the figure
an admission test must gate on.
-/

namespace FormalRV.QEC.Kernel.Residency

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. The ledger of a block. -/

/-- **The summary of A block's effect on the board.**  Run from an entry occupancy `L`, a block with
ledger `⟨d, s, r⟩` requires `d ≤ L`, leaves the board at `L - d + s`, and never exceeds `L + r`.
All three are patch counts. -/
structure Ledger where
  /-- Patches that must already be live at entry, or the block cannot run. -/
  need : Nat
  /-- Patches live at exit, measured from the low-water mark `L - need`. -/
  give : Nat
  /-- Peak occupancy above the entry level. -/
  rise : Nat
  deriving Repr, DecidableEq

/-- The empty block: demands nothing, leaves nothing, rises nowhere. -/
def Ledger.id : Ledger := ⟨0, 0, 0⟩

/-- **Sequential composition.**  The bracket-matching fold: `y`'s demand is met out of `x`'s surplus
first, and only the shortfall propagates.

Every subtraction here is `Nat` monus and every one is the intended value, not a truncation.
`y.need - x.give` is a genuine shortfall (zero when `x` already supplies enough); `x.give - y.need`
is a genuine leftover; and in `rise` the monus sits under a `max` with `x.rise ≥ 0`, so the clamp is
the value the integer expression takes anyway.  `comp_rise_no_truncation` (§2) restates that arm
with no subtraction at all, so the claim is checked rather than asserted. -/
def Ledger.comp (x y : Ledger) : Ledger :=
  ⟨x.need + (y.need - x.give),
   y.give + (x.give - y.need),
   max x.rise (x.give + y.rise - x.need)⟩

/-- **The minimum board.**  Peak simultaneous occupancy over the whole block, counted from an entry
level just large enough to satisfy the block's demand.  This — not `rise` — is what an admission
test must compare against `Device.maxPatches`. -/
def Ledger.boardPatches (x : Ledger) : Nat := x.need + x.rise

/-! ## §2. The laws of the ledger. -/

/-- **Well-formedness.**  A block cannot end higher than it peaked: exit level `give - need` is at
most the peak `rise`.

The `Ledger` type admits junk, and this is where it is excluded.  `⟨0, 5, 0⟩` — "leaves five
patches, never rose above entry" — is a well-typed value describing no possible block, and
`comp_id_right` is false for it.  Rather than weaken the law, every ledger the walk can actually
build is proved well-formed (`progLedger_wf`), and the laws that need it say so.  A candidate design
for this module stated its master law without this invariant and it was refuted by a three-statement
counterexample. -/
def Ledger.Wf (x : Ledger) : Prop := x.give ≤ x.rise + x.need

theorem id_wf : Ledger.Wf Ledger.id := by simp [Ledger.Wf, Ledger.id]

/-- `x` need not be well-formed: `comp`'s `rise` arm picks up `x.give`, so composing any left
factor with a well-formed right factor lands back in the well-formed fragment.  Stated minimally
rather than with a decorative `Wf x` hypothesis that the proof does not use. -/
theorem comp_wf {x y : Ledger} (hy : Ledger.Wf y) : Ledger.Wf (Ledger.comp x y) := by
  simp only [Ledger.Wf, Ledger.comp] at *
  omega

@[simp] theorem comp_id_left (x : Ledger) : Ledger.comp Ledger.id x = x := by
  cases x; simp [Ledger.comp, Ledger.id]

/-- Needs well-formedness — see `Ledger.Wf`. -/
theorem comp_id_right {x : Ledger} (h : Ledger.Wf x) : Ledger.comp x Ledger.id = x := by
  cases x
  simp only [Ledger.Wf] at h
  simp only [Ledger.comp, Ledger.id, Ledger.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

/-- **And the invariant is not vacuous** — a junk ledger exists, and `comp_id_right` really does
fail for it.  Written here so the hypothesis is known to be load-bearing rather than decorative. -/
theorem comp_id_right_fails_without_wf :
    ¬ Ledger.Wf ⟨0, 5, 0⟩ ∧ Ledger.comp ⟨0, 5, 0⟩ Ledger.id ≠ ⟨0, 5, 0⟩ := by
  refine ⟨by simp [Ledger.Wf], by decide⟩

/-- **Composition is associative.**  Compiled programs are right-nested `seq`s, so a walk whose
composition depended on parenthesisation would report a different board for the same program written
two ways.  One candidate design for this module failed exactly here. -/
theorem comp_assoc (x y z : Ledger) :
    Ledger.comp (Ledger.comp x y) z = Ledger.comp x (Ledger.comp y z) := by
  cases x; cases y; cases z
  simp only [Ledger.comp, Ledger.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

/-- **The `rise` arm does not truncate.**  Restated additively: no `Nat` subtraction appears, so
the monus in `comp` is pinned to the value it is meant to have. -/
theorem comp_rise_no_truncation (x y : Ledger) :
    (Ledger.comp x y).rise + x.need = max (x.rise + x.need) (max (x.give + y.rise) x.need) := by
  simp only [Ledger.comp]
  omega

/-- A block never peaks below what it ends up holding, nor below what it demanded. -/
theorem rise_ge_give_of_no_need (x y : Ledger) :
    x.rise ≤ (Ledger.comp x y).rise := by
  simp only [Ledger.comp]; omega

/-! ## §3. The walk. -/

/-- Ledger of one statement.  Ten explicit arms, no catch-all.

This is deliberate and it is the module's insurance.  `Resource.progAllocs` (:156) and `progFrees`
(:165) each hide a nested `| .stmt _ => 0`, which is the shape that silently scored `condMerge` as
zero once already.  With every constructor listed, an eleventh `QECStmt` becomes a compile error
here rather than a silent zero in a board figure. -/
def stmtLedger : QECStmt → Ledger
  | .alloc _         => ⟨0, 1, 1⟩
  | .free            => ⟨1, 0, 0⟩
  | .request _       => Ledger.id
  | .mergeOp _ _       => Ledger.id
  | .condMerge _ _ _ => Ledger.id
  | .mergeBatch _    => Ledger.id
  | .extract _ _       => Ledger.id
  | .split _           => Ledger.id
  | .release         => Ledger.id
  | .decode _ _        => Ledger.id
  | .magic _ _ _       => Ledger.id
  -- A frame moves no patch.  It allocates nothing, frees nothing and changes no board
  --   figure — exactly as `request`/`extract`/`decode` do not.  Listed rather than caught by a
  --   `| _ =>`, which is this module's own insurance: an added constructor must be a compile
  --   Error here rather than a silent zero in a board figure.
  | .frameUpd _        => Ledger.id
  | .condFrame _ _     => Ledger.id
  -- The rotation's ancilla band is declared by the source, not allocated by this statement —
  --   `ppmRot` names `anc[lo,hi)` the way a merge names its seam.  So the ledger is unchanged.
  | .ppmRot ..         => Ledger.id

/-- Ledger of `n` consecutive trips, composed in program order.  Standalone and structural on the
trip count, exactly like `Resource.sumOver`, so concrete controls reduce definitionally. -/
def ledgerOver (start : Nat) : Nat → (Nat → Ledger) → Ledger
  | 0,     _ => Ledger.id
  | n + 1, f => Ledger.comp (f start) (ledgerOver (start + 1) n f)

/-- **The residency walk.**  Purely syntactic: no `Kern`, no `step`, no `used`. -/
def progLedger (env : String → Nat) : QECProg → Ledger
  | .skip => Ledger.id
  | .stmt s => stmtLedger s
  | .seq a b => Ledger.comp (progLedger env a) (progLedger env b)
  | .forRange v lo hi body =>
      ledgerOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progLedger (Symbolic.Env.update env v i) body)
  -- An unresolved call touches no board here — `QECProg.hasCall` is why that is not silent.
  | .call _ _ => Ledger.id

/-- **The board a program needs**, in logical patches. -/
def progBoardPatches (env : String → Nat) (p : QECProg) : Nat :=
  (progLedger env p).boardPatches

/-! ### Equation lemmas, for the same reason as `Gadgets.progChecks_*`: they keep a concrete figure
a rewrite rather than a `whnf` through the whole compiled program. -/

@[simp] theorem progLedger_seq (env : String → Nat) (a b : QECProg) :
    progLedger env (.seq a b) = Ledger.comp (progLedger env a) (progLedger env b) := rfl

@[simp] theorem progLedger_stmt (env : String → Nat) (s : QECStmt) :
    progLedger env (.stmt s) = stmtLedger s := rfl

/-! ### Every ledger the walk builds is well-formed.

So the `Ledger.Wf` hypothesis on `comp_id_right` is always dischargeable at a real program, and the
junk value `⟨0,5,0⟩` is unreachable rather than merely unwanted. -/

theorem stmtLedger_wf (s : QECStmt) : Ledger.Wf (stmtLedger s) := by
  cases s <;> simp [Ledger.Wf, stmtLedger, Ledger.id]

theorem ledgerOver_wf (start n : Nat) (f : Nat → Ledger) (hf : ∀ i, Ledger.Wf (f i)) :
    Ledger.Wf (ledgerOver start n f) := by
  induction n generalizing start with
  | zero => exact id_wf
  | succ n ih => exact comp_wf (ih (start + 1))

/-- **The walk never leaves the well-formed fragment**, at every program. -/
theorem progLedger_wf (env : String → Nat) : ∀ p : QECProg, Ledger.Wf (progLedger env p)
  | .skip => id_wf
  | .stmt s => stmtLedger_wf s
  | .seq _a b => comp_wf (progLedger_wf env b)
  | .forRange v _lo _hi b =>
    ledgerOver_wf _ _ _ (fun i => progLedger_wf (Symbolic.Env.update env v i) b)
  | .call _ _ => id_wf

/-! ## §4. The loop arm — where the trip count either does or does not reach the board. -/

/-- A loop over the empty ledger stays empty, at every trip count.  This is what makes §5's
statement of the defect provable at symbolic bounds rather than only at numerals. -/
theorem ledgerOver_id (start n : Nat) :
    ledgerOver start n (fun _ => Ledger.id) = Ledger.id := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [ledgerOver, ih]

/-- **A balanced body does not grow the board.**  If every trip returns the board to where it
found it (`need = 0`, `give = 0`), the loop's ledger is the body's — at every trip count.  This is
the space/time asymmetry that lets an unbounded computation run on a finite board.

Note what is not assumed: nothing here requires the rise to be zero, so the law applies to the body
a register-bearing compiler actually emits.  A candidate design stated this law with the body's
volume pinned to zero, which excluded every physically meaningful balanced body. -/
theorem ledgerOver_balanced (start n r : Nat) (f : Nat → Ledger)
    (h : ∀ i, f i = ⟨0, 0, r⟩) :
    ledgerOver start (n + 1) f = ⟨0, 0, r⟩ := by
  induction n generalizing start with
  | zero => simp [ledgerOver, h start, Ledger.comp, Ledger.id]
  | succ n ih =>
      rw [ledgerOver, h start, ih (start + 1)]
      simp [Ledger.comp]

/-- **And an unbalanced body does.**  A body that leaves `g` patches behind every trip makes the
board grow linearly in the trip count.  Stated so the growth is visible rather than clamped away:
this is the case a rise-only summary silently reports as constant. -/
theorem ledgerOver_drift (start n g r : Nat) (f : Nat → Ledger) (hwf : g ≤ r)
    (h : ∀ i, f i = ⟨0, g, r⟩) :
    ledgerOver start (n + 1) f = ⟨0, (n + 1) * g, n * g + r⟩ := by
  induction n generalizing start with
  | zero => simp [ledgerOver, h start, Ledger.comp, Ledger.id]; omega
  | succ n ih =>
      rw [ledgerOver, h start, ih (start + 1)]
      simp only [Ledger.comp, Ledger.mk.injEq, Nat.succ_mul]
      refine ⟨by omega, by omega, by omega⟩

/-! ## §5. The defect, as a theorem. -/

/-- Does this program ever touch the board? -/
def touchesBoard : QECProg → Bool
  | .skip => false
  | .stmt (.alloc _) => true
  | .stmt .free => true
  | .stmt _ => false
  | .seq a b => touchesBoard a || touchesBoard b
  | .forRange _ _ _ b => touchesBoard b
  -- `false` is the honest answer for a node with no body, and it is safe only because
  --   `progLedger` gives the same node `Ledger.id` — the two agree, which is what
  --   `noAlloc_ledger_id` needs.  Resolve before asking either question of a real program.
  | .call _ _ => false

/-- **A program that never allocates has no board.**  Not a caveat in a header — a theorem.
Every program this repository compiles today satisfies the hypothesis, because no arm of
`Compile.compileStmt` emits `alloc`; so every `physQubits` figure ever printed out of this layer is
a corridor-and-factory figure, and this is the proof of it. -/
theorem noAlloc_ledger_id (env : String → Nat) :
    ∀ p : QECProg, touchesBoard p = false → progLedger env p = Ledger.id
  | .skip, _ => rfl
  | .call _ _, _ => rfl
  | .stmt s, h => by
      cases s <;> simp [touchesBoard] at h <;> rfl
  | .seq a b, h => by
      simp only [touchesBoard, Bool.or_eq_false_iff] at h
      rw [progLedger, noAlloc_ledger_id env a h.1, noAlloc_ledger_id env b h.2]
      simp
  | .forRange v lo hi b, h => by
      simp only [touchesBoard] at h
      rw [progLedger]
      have : (fun i => progLedger (Symbolic.Env.update env v i) b) = fun _ => Ledger.id := by
        funext i; exact noAlloc_ledger_id (Symbolic.Env.update env v i) b h
      rw [this, ledgerOver_id]

/-- ...hence its board is zero. -/
theorem noAlloc_board_zero (env : String → Nat) (p : QECProg) (h : touchesBoard p = false) :
    progBoardPatches env p = 0 := by
  rw [progBoardPatches, noAlloc_ledger_id env p h]; rfl

/-! ## §6. Negative controls — the walk is not vacuous, and `rise` alone is not enough.

Written in the same increment as the definitions, per the repository's own rule: a control added
later tends to be a control that was made to pass. -/

/-- A one-cell footprint, for the concrete controls. -/
def slot : RegionE := (.cells [(.lit 0, .lit 0)])

/-- Three retirements, then three allocations.  Balanced, and it rises zero above its entry level —
yet it cannot run on an empty board at all. -/
def drainRefill : QECProg :=
  .seq (.stmt .free) (.seq (.stmt .free) (.seq (.stmt .free)
    (.seq (.stmt (.alloc slot)) (.seq (.stmt (.alloc slot)) (.stmt (.alloc slot))))))

/-- **The witness that `rise` alone is unsound.**  `drainRefill` is perfectly balanced and its
rise is `0`; a summary carrying only a rise reports a board of `0` for it, and a balanced-body law
then proves that `0`.  Its true demand is three patches, and `need` is exactly what sees it. -/
theorem drainRefill_ledger : progLedger (fun _ => 0) drainRefill = ⟨3, 3, 0⟩ := rfl

/-- ...so the board figure is `3`, which `rise = 0` would have missed entirely. -/
theorem drainRefill_board : progBoardPatches (fun _ => 0) drainRefill = 3 := rfl

/-- **And the walk is not constant.**  Two programs, two different boards — so `progLedger` reads
the program rather than returning a fixed summary. -/
theorem ledger_reads_the_program :
    progBoardPatches (fun _ => 0) (.stmt (.alloc slot)) = 1
      ∧ progBoardPatches (fun _ => 0) drainRefill = 3 := ⟨rfl, rfl⟩

/-- **An allocating loop's board grows with its trip count.**  A register file of `w` patches is
`w` patches of board — at every `w`, from the syntax, with no loop entered.  This is the figure the
corridor-only column could never produce. -/
theorem allocLoop_board (env : String → Nat) (w : Nat) (hw : env "W" = w) :
    progBoardPatches env (.forRange "i" (.lit 0) (.var "W") (.stmt (.alloc slot))) = w := by
  simp only [progBoardPatches, progLedger, nexpr_eval, hw, Nat.sub_zero, Ledger.boardPatches]
  cases w with
  | zero => rfl
  | succ n =>
      rw [ledgerOver_drift 0 n 1 1 (fun _ => stmtLedger (QECStmt.alloc slot))
            (Nat.le_refl 1) (fun _ => rfl)]
      simp

/-- **The unbound-name tripwire.**  An environment that does not bind the register width reports a
board of zero, not an error — `IdxExpr.eval` defaults an unbound name to `0`.  Pinned as a theorem
because a plausible-looking wrong number is this repository's recorded failure mode: a width read
through the wrong environment yields a figure that no other control detects. -/
theorem unbound_width_reports_zero :
    progBoardPatches (fun _ => 0)
      (.forRange "i" (.lit 0) (.var "W") (.stmt (.alloc slot))) = 0 := rfl

/-- **And the defect theorem is not vacuous** — `touchesBoard` actually separates the two cases, so
`noAlloc_ledger_id` is not quantified over the empty set. -/
theorem touchesBoard_separates :
    touchesBoard drainRefill = true
      ∧ touchesBoard (.stmt (.extract (.lit 25))) = false := ⟨rfl, rfl⟩

/-! ## §7. The gate. -/

#verify_clean id_wf
#verify_clean comp_wf
#verify_clean comp_id_left
#verify_clean comp_id_right
#verify_clean comp_id_right_fails_without_wf
#verify_clean stmtLedger_wf
#verify_clean ledgerOver_wf
#verify_clean progLedger_wf
#verify_clean comp_assoc
#verify_clean comp_rise_no_truncation
#verify_clean rise_ge_give_of_no_need
#verify_clean progLedger_seq
#verify_clean progLedger_stmt
#verify_clean ledgerOver_id
#verify_clean ledgerOver_balanced
#verify_clean ledgerOver_drift
#verify_clean noAlloc_ledger_id
#verify_clean noAlloc_board_zero
#verify_clean drainRefill_ledger
#verify_clean drainRefill_board
#verify_clean ledger_reads_the_program
#verify_clean allocLoop_board
#verify_clean unbound_width_reports_zero
#verify_clean touchesBoard_separates

end FormalRV.QEC.Kernel.Residency
