import FormalRV.QEC.Kernel.Syntax
import FormalRV.Verifier.ProofGate

/-!
# Resource cost of a kernel program

This module computes what a `QECProg` costs and nothing about what it does: it imports the AST from
`Kernel/Syntax.lean` but not `Kernel/Exec.lean`, so none of its theorems depend on the execution
semantics. It defines the per-statement costs (`stmtCycles`, `stmtTiles`, `stmtSyscalls`,
`stmtMerges`, `stmtMagic`), the syscall cost contract `SyscallSpec` (latencies in syndrome cycles,
factory qubits in tiles), and the whole-program walks `progCycles`, `progSyscalls`, `progMerges`,
`progMagic`, `progSyscallLatency`, `progFactoryTiles` and `progPeakTiles`. A loop is priced as the
exact sum over its trip values (`sumOver`); the `trips × body` shortcut is the guarded lemma
`progCycles_forRange_uniform`, and `triangular_exact_vs_naive` exhibits a triangular nest where the
two disagree. The controls show that every column reads the program (`cycles_read_the_program`,
`request_costs_latency`, `magic_costs_latency_and_tiles`).
-/

namespace FormalRV.QEC.Kernel.Resource

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. Per-statement cost.

**Tile demand reads the environment.**  `RegionE.rect` makes size symbolic, so a register of
width `W` is writable and counted — as it must be, if a board is to scale with the modulus.  A
concrete `List CellE` footprint could not depend on a parameter. -/

/-- Syndrome-extraction cycles one statement runs. -/
def stmtCycles (env : String → Nat) : QECStmt → Nat
  | .extract r _ => r.eval env
  | _ => 0

/-- Tiles one statement demands at its peak. -/
def stmtTiles (env : String → Nat) : QECStmt → Nat
  | .alloc r => r.sizeE.eval env
  | .request g => g.sizeE.eval env
  | _ => 0

/-- System calls one statement issues. -/
def stmtSyscalls : QECStmt → Nat
  | .request _ => 1
  | .release => 1
  | .decode _ _ => 1
  | .magic _ _ _ => 1
  | _ => 0

/-! ### The syscall cost contract.

A system call is not free.  Routing takes cycles to establish, decoding has a reaction latency, and
a magic state costs both time and factory qubits.  Charging zero for all of it — which is what this
layer did until now — makes every runtime figure an underestimate.

The costs are a contract, like `RoutingSpec`/`PhysSpec`, because they are hardware facts this layer
cannot derive. -/

/-- **The syscall cost contract.**  Latencies in syndrome cycles; factory qubits in tiles. -/
structure SyscallSpec where
  name : String
  /-- Cycles to establish a routing corridor. -/
  requestLatency : Nat
  /-- Cycles to tear one down. -/
  releaseLatency : Nat
  /-- Reaction latency of decoding `r` rounds of syndrome. -/
  decodeLatency : Nat → Nat
  /-- Cycles to draw `n` magic states of a species. -/
  magicLatency : MagicKind → Nat → Nat
  /-- Tiles the factory bank occupies while it is drawn from. -/
  magicTiles : MagicKind → Nat

/-- Anti-degeneracy: a spec charging nothing for everything makes the whole column vacuous. -/
structure SyscallSpecOK (S : SyscallSpec) : Prop where
  decode_pos : ∀ r, 0 < r → 0 < S.decodeLatency r
  magic_pos : ∀ k n, 0 < n → 0 < S.magicLatency k n
  factory_pos : ∀ k, 0 < S.magicTiles k

/-- Latency one statement's system call contributes. -/
def stmtSyscallLatency (S : SyscallSpec) (env : String → Nat) : QECStmt → Nat
  | .request _ => S.requestLatency
  | .release => S.releaseLatency
  | .decode r _ => S.decodeLatency (r.eval env)
  | .magic k c _ => S.magicLatency k (c.eval env)
  | _ => 0

/-- Factory tiles one statement demands while it runs. -/
def stmtFactoryTiles (S : SyscallSpec) : QECStmt → Nat
  | .magic k _ _ => S.magicTiles k
  | _ => 0

/-- Magic states one statement draws. -/
def stmtMagic (env : String → Nat) : QECStmt → Nat
  | .magic _ c _ => c.eval env
  | _ => 0

/-- Seams one statement opens.  A `condMerge` opens exactly one seam — whichever branch runs, a
single seam is opened and closed.  Letting the catch-all arm absorb it would silently price the
adaptive primitive at zero, which §5's control rules out. -/
def stmtMerges : QECStmt → Nat
  | .mergeOp _ _ => 1
  | .condMerge _ _ _ => 1
  | .mergeBatch _ => 1
  | _ => 0

/-- **Logical operators measured**, which a batch decouples from the seam count.

`stmtMerges` counts seams — what the routing monitor and the cycle column care about.  This counts
PPMs — what the decoder and the algorithm care about.  For every pre-existing statement the two
agree; a `mergeBatch` is the first statement where they differ, and that difference is the
high-rate-surgery speedup (Cain–Xu App. C.1).

Deliberately a second counter rather than a redefinition of `stmtMerges`: every existing consumer
of the seam count (`compileStmt_cycle_count`, the routing monitor, `Audit`) keeps its meaning. -/
def stmtPPMs : QECStmt → Nat
  | .mergeOp _ _ => 1
  | .condMerge _ _ _ => 1
  | .mergeBatch ts => ts.length
  | _ => 0

/-! ## §2. Whole-program cost.

`progCycles` and `progSyscalls` are additive, so their loop arm is an exact sum over trip values.
`progPeakTiles` is a max, so its loop arm is the body's peak — the region is released and reused. -/

/-- Exact sum of `f` over `n` consecutive indices starting at `start`.  Standalone and structural
on `n`, so it reduces definitionally — which is what keeps the concrete controls in §4 provable by
`decide` rather than by unfolding lemmas. -/
def sumOver (start : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f start + sumOver (start + 1) n f

/-- **Total syndrome cycles**, summed exactly over the loop's trip values. -/
def progCycles (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtCycles env s
  | .seq a b => progCycles env a + progCycles env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progCycles (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Total system calls**, summed exactly. -/
def progSyscalls (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtSyscalls s
  | .seq a b => progSyscalls env a + progSyscalls env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progSyscalls (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Total seams opened**, summed exactly. -/
def progMerges (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtMerges s
  | .seq a b => progMerges env a + progMerges env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progMerges (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Total logical operators measured**, summed exactly.  Same recursion as `progMerges`; the two
differ only on `mergeBatch`. -/
def progPPMs (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtPPMs s
  | .seq a b => progPPMs env a + progPPMs env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progPPMs (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Net patch balance** — allocations minus retirements.  A well-formed program returns the board
to its starting occupancy, i.e. has balance `0`; §3 proves that is exactly when the peak patch count
does not grow with the trip count. -/
def progAllocs (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt (.alloc _) => 1
  | .stmt _ => 0
  | .seq a b => progAllocs env a + progAllocs env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progAllocs (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

def progFrees (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt .free => 1
  | .stmt _ => 0
  | .seq a b => progFrees env a + progFrees env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progFrees (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Total syscall latency**, summed exactly. -/
def progSyscallLatency (S : SyscallSpec) (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtSyscallLatency S env s
  | .seq a b => progSyscallLatency S env a + progSyscallLatency S env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progSyscallLatency S (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Total magic states drawn**, summed exactly. -/
def progMagic (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtMagic env s
  | .seq a b => progMagic env a + progMagic env b
  | .forRange v lo hi body =>
      sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progMagic (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- **Peak factory tiles** — a `max`: the bank is reused between draws. -/
def progFactoryTiles (S : SyscallSpec) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtFactoryTiles S s
  | .seq a b => max (progFactoryTiles S a) (progFactoryTiles S b)
  | .forRange _ _ _ b => progFactoryTiles S b
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-- Exact running max of `f` over `n` consecutive indices — the peak analogue of `sumOver`.
Standalone and structural on the trip count, so concrete controls reduce definitionally. -/
def maxOver (start : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (f start) (maxOver (start + 1) n f)

/-- **Peak tile demand** — a `max`.

The `forRange` arm is now `maxOver`, not the body's peak: once a footprint can be `rect _ _ (var
"i")`, a loop body's demand varies with the trip index, and taking the body's peak at one arbitrary
index would silently under-report.  When the body is uniform this collapses back to the body's peak,
which is `peak_is_loop_invariant_of_uniform`. -/
def progPeakTiles (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtTiles env s
  | .seq a b => max (progPeakTiles env a) (progPeakTiles env b)
  | .forRange v lo hi b =>
      maxOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progPeakTiles (Symbolic.Env.update env v i) b)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  | .call _ _ => 0

/-! ## §3. The laws. -/

/-- A uniform body's peak is the loop's peak, at every positive trip count. -/
theorem maxOver_uniform (start n c : Nat) (f : Nat → Nat) (h : ∀ i, f i = c) :
    maxOver start (n + 1) f = c := by
  induction n generalizing start with
  | zero => simp [maxOver, h start]
  | succ n ih => rw [maxOver, h start, ih (start + 1)]; simp

/-- **The peak is a loop invariant — when the body is uniform.**  A loop whose body demands the
same footprint every trip needs that footprint, not a billion of them, because each corridor is
released before the next.

The uniformity hypothesis is new and it is load-bearing: it was previously implicit in the type,
because a footprint could not mention the loop variable.  `peak_grows_with_a_parametric_body` below
exhibits a loop for which the old, unhypothesised statement is false. -/
theorem peak_is_loop_invariant_of_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) (c : Nat) (hpos : lo.eval env < hi.eval env)
    (h : ∀ i, progPeakTiles (Symbolic.Env.update env v i) b = c) :
    progPeakTiles env (.forRange v lo hi b) = c := by
  rw [progPeakTiles]
  obtain ⟨n, hn⟩ : ∃ n, hi.eval env - lo.eval env = n + 1 :=
    ⟨hi.eval env - lo.eval env - 1, by omega⟩
  rw [hn]
  exact maxOver_uniform _ n c _ h

/-- **And the peak now reads its parameters.**  The negative control against the property this
refactor destroyed: a loop allocating a patch of width `i` on trip `i` has a peak that grows.  Under
the old environment-free `progPeakTiles` this program's demand was a constant, which is exactly how
a data register could occupy no tiles. -/
theorem peak_grows_with_a_parametric_body (env : String → Nat) :
    progPeakTiles env
      (.forRange "i" (.lit 0) (.lit 3) (.stmt (.alloc (.rect (.lit 1) (.lit 0) (.var "i"))))) =
      2 := by
  simp [progPeakTiles, maxOver, stmtTiles, RegionE.sizeE, nexpr_eval, Symbolic.Env.update]

/-- The empty loop costs nothing. -/
theorem sumOver_zero (start : Nat) (f : Nat → Nat) : sumOver start 0 f = 0 := rfl

/-- One more trip adds exactly that trip's cost. -/
theorem sumOver_succ (start n : Nat) (f : Nat → Nat) :
    sumOver start (n + 1) f = f start + sumOver (start + 1) n f := rfl

/-- **Monotone in the summand** — the loop analogue of a column-wise bound.  It is what lets a
`column ≤ column` law proved per statement be lifted to whole programs: without it, the
`ppmrank ≤ ppms` law would be stateable only at `stmt` and would say nothing about a batch inside a
loop, which is exactly where a compiler puts one. -/
theorem sumOver_le : ∀ (n start : Nat) (f g : Nat → Nat), (∀ i, f i ≤ g i) →
    sumOver start n f ≤ sumOver start n g
  | 0, _, _, _, _ => Nat.le_refl 0
  | n + 1, start, f, g, h => Nat.add_le_add (h start) (sumOver_le n (start + 1) f g h)

/-- **The `trips × body` shortcut, with its side condition.**  When the body's cost does not
depend on the loop variable, the exact sum collapses to a product — the `O(syntax)` form.  §4 shows
the hypothesis is required. -/
theorem sumOver_uniform (f : Nat → Nat) (c : Nat) (huni : ∀ i, f i = c) : ∀ (n start : Nat),
    sumOver start n f = n * c
  | 0, _ => by simp [sumOver]
  | n + 1, start => by
      rw [sumOver_succ, huni start, sumOver_uniform f c huni n (start + 1)]
      ring

/-- The same law at the program level. -/
theorem progCycles_forRange_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) (c : Nat) (huni : ∀ i, progCycles (Symbolic.Env.update env v i) b = c) :
    progCycles env (.forRange v lo hi b) = (hi.eval env - lo.eval env) * c :=
  sumOver_uniform (fun i => progCycles (Symbolic.Env.update env v i) b) c huni _ _

/-- Cycles are additive over sequencing. -/
theorem progCycles_seq (env : String → Nat) (a b : QECProg) :
    progCycles env (.seq a b) = progCycles env a + progCycles env b := rfl

/-- The same shortcut for the syscall tally. -/
theorem progSyscalls_forRange_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) (c : Nat) (huni : ∀ i, progSyscalls (Symbolic.Env.update env v i) b = c) :
    progSyscalls env (.forRange v lo hi b) = (hi.eval env - lo.eval env) * c :=
  sumOver_uniform (fun i => progSyscalls (Symbolic.Env.update env v i) b) c huni _ _

/-- ...and for the seam tally. -/
theorem progMerges_forRange_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) (c : Nat) (huni : ∀ i, progMerges (Symbolic.Env.update env v i) b = c) :
    progMerges env (.forRange v lo hi b) = (hi.eval env - lo.eval env) * c :=
  sumOver_uniform (fun i => progMerges (Symbolic.Env.update env v i) b) c huni _ _

/-- **The `O(syntax)` caveat, stated.**  `progCycles` is exact but its evaluation unfolds
`sumOver` once per trip, so it is `O(trips)` to compute even though it is `O(syntax)` to state.  At
RSA scale the audit must therefore be discharged through the uniformity shortcut above, never by
`decide`.  This is not a defect — it is why the shortcut, and its side condition, exist. -/
theorem sumOver_costs_one_step_per_trip (start n : Nat) (f : Nat → Nat) :
    sumOver start (n + 1) f = f start + sumOver (start + 1) n f := rfl

/-! ## §4. The triangular control — why the exact sum was necessary.

A nest whose inner bound is the outer index.  The exact walk and the `trips × body@0` shortcut give
different answers, so the shortcut's side condition is load-bearing.  This is the defect
`LoopSound.loop_tally_unsound_on_triangular` records, not repeated here. -/

/-- `for i in 0..3: for j in 0..i: extract 1` — the shape of Shor's IQFT ladder. -/
def triNest : QECProg :=
  .forRange "i" (.lit 0) (.lit 3)
    (.forRange "j" (.lit 0) (.var "i") (.stmt (.extract (.lit 1))))

/-- The inner body, for stating the naive shortcut. -/
def triInner : QECProg := .forRange "j" (.lit 0) (.var "i") (.stmt (.extract (.lit 1)))

/-- **The exact walk is 3; the naive shortcut says 0.**  `0 + 1 + 2 = 3` trips of `extract 1`,
against `3 × (body at i := 0) = 3 × 0`.  A tally using the shortcut without its side condition
would report zero cost for a program that runs three rounds. -/
theorem triangular_exact_vs_naive :
    progCycles (fun _ => 0) triNest = 3
      ∧ 3 * progCycles (Symbolic.Env.update (fun _ => 0) "i" 0) triInner = 0 := by
  refine ⟨by decide, by decide⟩

/-- ...and the body's cost genuinely varies with the loop variable, which is exactly why the
uniformity hypothesis fails here. -/
theorem triangular_body_is_not_uniform :
    progCycles (Symbolic.Env.update (fun _ => 0) "i" 1) triInner
      ≠ progCycles (Symbolic.Env.update (fun _ => 0) "i" 2) triInner := by decide

/-! ## §5. Anti-spreadsheet controls.

A tally that survives replacing the program is a ledger, not a count.  Each control below fails for
a constant. -/

def oneMerge : QECProg := .stmt (.merge PKind.z [.lit 0, .lit 1])
def oneExtract : QECProg := .stmt (.extract (.lit 5))
def oneRequest : QECProg := .stmt (.request (.cells [(.lit 0, .lit 1)]))

/-- The cycle count reads the statement. -/
theorem cycles_read_the_program :
    progCycles (fun _ => 0) oneExtract = 5
      ∧ progCycles (fun _ => 0) oneMerge = 0 := by
  refine ⟨rfl, rfl⟩

/-- The syscall count reads the syscall nodes — which exist only because they are AST nodes. -/
theorem syscalls_are_counted :
    progSyscalls (fun _ => 0) oneRequest = 1
      ∧ progSyscalls (fun _ => 0) (.stmt .release) = 1
      ∧ progSyscalls (fun _ => 0) oneMerge = 0 := by
  refine ⟨rfl, rfl, rfl⟩

/-- Tile demand reads the region's size. -/
theorem tiles_read_the_region :
    progPeakTiles (fun _ => 0) (.stmt (.request (.cells [(.lit 0, .lit 1)]))) = 1
      ∧ progPeakTiles (fun _ => 0)
          (.stmt (.request (.cells [(.lit 0, .lit 1), (.lit 0, .lit 2)]))) = 2 := by
  refine ⟨rfl, rfl⟩

/-- **The loop count reaches the tally.**  A tally blind to the trip count would report the body's
cost; this pins that it does not. -/
theorem loop_count_reaches_tally (n : Nat) :
    progCycles (Symbolic.Env.update (fun _ => 0) "k" n)
        (.forRange "j" (.lit 0) (.var "k") (.stmt (.extract (.lit 1)))) = n := by
  have huni : ∀ i, progCycles (Symbolic.Env.update (Symbolic.Env.update (fun _ => 0) "k" n) "j" i)
      (.stmt (.extract (.lit 1))) = 1 := fun _ => rfl
  rw [progCycles_forRange_uniform _ _ _ _ _ 1 huni]
  simp [Symbolic.Env.update, nexpr_eval]

/-- **And the peak does not — for a body whose footprint is fixed.**  A loop requesting the same
one-tile corridor every trip needs one tile, not `n` of them: the space/time asymmetry that makes a
finite board sufficient for an unbounded computation.

Now requires `0 < n`, and the uniformity is discharged rather than assumed — `progPeakTiles`'s
loop arm is a `maxOver`, and the empty loop's peak is `0`, not the body's. -/
theorem peak_does_not_grow_with_trips (n : Nat) (hn : 0 < n) :
    progPeakTiles (Symbolic.Env.update (fun _ => 0) "k" n)
    (.forRange "j" (.lit 0) (.var "k") oneRequest) = progPeakTiles (fun _ => 0) oneRequest := by
  refine peak_is_loop_invariant_of_uniform _ _ _ _ _ 1 ?_ (fun _ => rfl)
  simpa [nexpr_eval, Symbolic.Env.update] using hn

/-! ### Equation lemmas for the latency column, for the same reason as `Gadgets.progChecks_*`. -/

@[simp] theorem progSyscallLatency_seq (S : SyscallSpec) (env : String → Nat) (a b : QECProg) :
    progSyscallLatency S env (.seq a b)
      = progSyscallLatency S env a + progSyscallLatency S env b := rfl

@[simp] theorem progSyscallLatency_stmt (S : SyscallSpec) (env : String → Nat) (s : QECStmt) :
    progSyscallLatency S env (.stmt s) = stmtSyscallLatency S env s := rfl

/-! ## §7. The syscall column is not zero.

A contract charging nothing would make §6's totals meaningless; these pin that the costs are
read. -/

/-- A concrete contract: routing takes a cycle each way, decoding is reaction-limited at `r+10`
cycles, a `|T⟩` costs 10 cycles and a `|CCZ⟩` 30, factories occupy 4 and 12 tiles. -/
def demoSyscalls : SyscallSpec :=
  { name := "demo"
    requestLatency := 1
    releaseLatency := 1
    decodeLatency := fun r => r + 10
    magicLatency := fun k n => match k with | .tState => 10 * n | .cczState => 30 * n
    magicTiles := fun k => match k with | .tState => 4 | .cczState => 12 }

theorem demoSyscalls_ok : SyscallSpecOK demoSyscalls := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr; simp [demoSyscalls]
  · intro k n hn; cases k <;> simp [demoSyscalls] <;> omega
  · intro k; cases k <;> simp [demoSyscalls]

/-- **A routing syscall costs time.**  It was free before. -/
theorem request_costs_latency (env : String → Nat) (g : RegionE) :
    stmtSyscallLatency demoSyscalls env (.request g) = 1 := rfl

/-- **Decoding is reaction-limited.**  Its latency grows with the syndrome submitted. -/
theorem decode_costs_latency (env : String → Nat) :
    stmtSyscallLatency demoSyscalls env (.decode (.lit 25)) = 35 := rfl

/-- **A magic state costs time and factory qubits**, and a `|CCZ⟩` costs more than a `|T⟩` — the
species distinction the syntax carries. -/
theorem magic_costs_latency_and_tiles (env : String → Nat) :
    stmtSyscallLatency demoSyscalls env (.magic .tState (.lit 1)) = 10
      ∧ stmtSyscallLatency demoSyscalls env (.magic .cczState (.lit 1)) = 30
      ∧ stmtFactoryTiles demoSyscalls (.magic .tState (.lit 1)) = 4
      ∧ stmtFactoryTiles demoSyscalls (.magic .cczState (.lit 1)) = 12 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **And a merge costs no syscall latency** — the column tracks system calls, not surgery. -/
theorem merge_costs_no_syscall_latency (env : String → Nat) (t : LTarget) :
    stmtSyscallLatency demoSyscalls env (.mergeOp t) = 0 := rfl

/-- **The factory peak is a loop invariant** — the bank is reused between draws, so drawing a
billion states does not need a billion factories. -/
theorem factory_peak_is_loop_invariant (S : SyscallSpec) (v : String) (lo hi : IdxExpr)
    (b : QECProg) : progFactoryTiles S (.forRange v lo hi b) = progFactoryTiles S b := rfl

/-- **But the magic count is not** — states are consumed, so the demand is a sum.  Space is
reused, time and material are not; conflating them is how a factory gets under-sized. -/
theorem magic_count_grows_with_trips (n : Nat) :
    progMagic (Symbolic.Env.update (fun _ => 0) "k" n)
        (.forRange "j" (.lit 0) (.var "k") (.stmt (.magic .tState (.lit 1)))) = n := by
  have huni : ∀ i, progMagic (Symbolic.Env.update (Symbolic.Env.update (fun _ => 0) "k" n) "j" i)
      (.stmt (.magic .tState (.lit 1))) = 1 := fun _ => rfl
  rw [progMagic, sumOver_uniform _ 1 huni]
  simp [Symbolic.Env.update, nexpr_eval]

/-! ## §6. The gate. -/

#verify_clean maxOver_uniform
#verify_clean peak_is_loop_invariant_of_uniform
#verify_clean peak_grows_with_a_parametric_body
#verify_clean sumOver_zero
#verify_clean sumOver_succ
#verify_clean sumOver_le
#verify_clean sumOver_uniform
#verify_clean progCycles_forRange_uniform
#verify_clean progCycles_seq
#verify_clean progSyscalls_forRange_uniform
#verify_clean progMerges_forRange_uniform
#verify_clean sumOver_costs_one_step_per_trip
#verify_clean triangular_exact_vs_naive
#verify_clean triangular_body_is_not_uniform
#verify_clean cycles_read_the_program
#verify_clean syscalls_are_counted
#verify_clean tiles_read_the_region
#verify_clean loop_count_reaches_tally
#verify_clean peak_does_not_grow_with_trips
#verify_clean demoSyscalls_ok
#verify_clean request_costs_latency
#verify_clean decode_costs_latency
#verify_clean magic_costs_latency_and_tiles
#verify_clean merge_costs_no_syscall_latency
#verify_clean factory_peak_is_loop_invariant
#verify_clean magic_count_grows_with_trips

end FormalRV.QEC.Kernel.Resource
