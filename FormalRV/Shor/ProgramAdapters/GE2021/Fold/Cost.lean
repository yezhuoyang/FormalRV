/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Cost
  ──────────────────────────────────────────────
  SYNTAX tier.  THE RESOURCE COLUMN for Arm A's two fold levels.

  ## ⚠ A PLAN ROW REFUTED BY MEASUREMENT — read this first

  `HANDOFF_GE2021_PLAN.md` §3 Arm A says of `gMultiplyAddRw`:

      resource | cost_forRange_const @ CircCostLoops.lean:141 | **Right rule here.**
      Body is a plain forRange over one gc "gLaRwAt" adding no gates.

  **It is not the right rule, and the reason is a real property of the program.**  RE-MEASURED
  2026-08-12 at `w=3, W=6, bits=6, gSep=2, pieceLen=3, qStart=0, m=0, numWin=2, tSize=1`:

      window 0 : { t := 182, toff := 26, cliff := 166, rot := 0, meas := 14 }
      window 1 : { t := 182, toff := 26, cliff := 158, rot := 0, meas := 14 }
      the fold : { t := 364, toff :=  52, cliff := 324, rot := 0, meas := 28 }

  `166 ≠ 158`.  The per-window cost is NOT constant, because each window reads a DIFFERENT
  table slice — `tOff = (m·numWin + k)·tSize` — and `maskedPhaseFlips` branches on table bits
  (`Circ.ite (GPred.testBit (idx "Tbar" …) …)`).  The number of masked phase flips is therefore
  DATA-dependent, and so is the Clifford count.  `cost_forRange_const`'s hypothesis
  `∀ k, body.costN? … = some C` is unsatisfiable for this loop, so applying it would have produced
  a vacuously-quantified theorem.

  What IS constant is the **Toffoli** count: the masked flips are Clifford, so `toff = 26` in both
  windows and `52 = 2 · 26` in the fold.  Toffolis are the papers' headline metric, and
  `CircCostLoops.toff_forRange_const` — added this session — is the rule that wants only that.

  ## ⚠★★★★★ WHY THESE NUMBERS MOVED, AND WHAT IT COST THE OLD REFUTATION (2026-08-12)

  The measured-unlookup **table-slice repair** changed two things this module measures:

  1. `GidneyPrograms.arrs` now binds `Tbar` to `tbarFamGE tSrc 1 2 10` — a slice-INDEXED family —
     where it bound the single-slice `tbarGE tSrc 1 2`.  Window 0's Cliffords go `163 → 166`, and
     that delta is entirely the array binding: the emitted circuit at `tOff = 0` is unchanged, but
     `demoEnv` has `W = 6`, so the unlookup reads `Tbar` rows `0 … 11` and the family decodes rows
     `10, 11` as slice 1 (⚠ see the fragility note below).
  2. `ge2021Unlookup` now receives the slice, so window 1's fixup is built from table slice 1 rather
     than slice 0: `164 → 158` Cliffords.  **That change is the repair**, not a side effect.

  ⚠ **THE OLD REFUTATION DID NOT SURVIVE, AND ITS SHAPE WAS WRONG.**  `shipped_fold_cost_is_not_a_
  scale` said `¬ ∃ C, fold = costScale 2 C`, discharged by parity: `2·C.cliff = 327` is impossible
  because 327 is odd.  At the repaired program the fold's Clifford count is **324 = 2 · 162** —
  so that ∃ now HAS a witness and the theorem is FALSE, even though the per-window costs are 166
  and 158 and **neither is 162**.  The parity argument was never the content; it was an accident of
  the old numbers.  §5 now states the property `cost_forRange_const` actually needs — the per-window
  cost is not constant — and keeps the aggregate coincidence as an explicit trap
  (`shipped_fold_is_a_scale_of_a_cost_no_window_has`).

  ⚠ **A FRAGILITY THE REPAIR INTRODUCED, RECORDED HERE BECAUSE THIS MODULE IS WHERE IT SHOWS.**
  `ge2021Unlookup` emits row `tOff·(W·2^⌊w/2⌋) + i·2^⌊w/2⌋`, while `arrs` decodes with a HARD-CODED
  `rowsPerSlice = 10`.  Those agree only when `W · 2^⌊w/2⌋ = 10`, which holds at the shipped
  `fullEnvG` (`W = 5, w = 3`) and NOT at this module's `demoEnv` (`W = 6` ⇒ 12).  So the numbers
  above are the honest cost of the shipped program read at a configuration whose table stride does
  not match `arrs`'.  They are still a real cost of a real term — which is all this module claims —
  but they are not a slice-consistent one, and a semantic obligation about `demoEnv` would be.

  ## What is proved here

  * `mulAddFold_toff` — ∀-parameter: the window fold's Toffoli count is `numWin · T`, given a
    per-window Toffoli count `T` and an index-DEPENDENT per-window cost.
  * `mulAddFold_cost_const` — the full vector, under the strictly stronger constant-cost
    hypothesis.  True, and inapplicable to the shipped gadget; kept because a caller working at a
    single table slice does have it, and because keeping it next to the refutation is what stops
    the mistake being made again.
  * `mulSeq_cost` / `mulSeq_toff` — ∀-parameter: the two-pass multiplication, by one `cost_seq`.
  * §4 — the rules FIRING on the real expanded gadget, kernel-checked, not on a synthetic stand-in.

  ## What is NOT proved, and why

  The per-window hypotheses are **hypotheses**.  Discharging them at symbolic `w` needs the QROM's
  ∀-depth Toffoli count `2^w − 1`, which does not exist (plan item 17) and cannot be got at by
  `Circ.expand`: `unaryQROMSeg` is self-recursive under an `ite`, so `expand` leaves a residual
  `.call` at every fuel and `cost?` is `none` for symbolic `w`.  Carrying it as a named hypothesis
  is the honest form, and it is what lets everything above proceed.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies
open FormalRV.Shor.ProgramAdapters.CircCostLoops

set_option autoImplicit false
set_option maxRecDepth 1000000

/-! ## §1. ★ The window fold — the Toffoli count, at all parameters -/

/-- **★ `gMultiplyAddRw`'s TOFFOLI COUNT IS `numWin · T`**, for any loop body whose per-window
Toffoli count is `T` — even when its Clifford count varies with the window, which the shipped one's
does.

`f` carries the per-window cost VECTOR index-dependently; only its `.toff` projection is required
constant.  That is the weakest hypothesis under which the claim is true, and the only one a caller
can discharge against the real program. -/
theorem mulAddFold_toff (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (f : Nat → Cost) (T : Nat)
    (hb : ∀ k, laB.costN? 0 (("k", (0 : Nat) + k) :: env) aenv = some (f k))
    (hT : ∀ k, (f k).toff = T) :
    (((mulAddFold numWinE laB).costN? 0 env aenv).map (·.toff))
      = some (numWinE.eval env aenv * T) := by
  have h := toff_forRange_const env aenv "k" (.lit 0) numWinE laB f T hb hT
  simpa using h

/-- The full cost VECTOR, under the stronger constant-cost hypothesis.

⚠ The shipped `gLaRwAt` does NOT satisfy `hb` — see the module header and `§3`.  This is the rule
for a caller that has pinned the table slice, and it is stated so that the difference between the
two hypotheses is visible in the API rather than only in a comment. -/
theorem mulAddFold_cost_const (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB : Circ)
    (C : Cost) (hb : ∀ k, laB.costN? 0 (("k", (0 : Nat) + k) :: env) aenv = some C) :
    (mulAddFold numWinE laB).costN? 0 env aenv
      = some (costScale (numWinE.eval env aenv) C) := by
  have h := cost_forRange_const env aenv "k" (.lit 0) numWinE laB C hb
  simpa using h

/-! ## §2. ★ The multiplication — two passes, one `cost_seq` -/

/-- **★ `gMultiplicationRw`'s cost is the sum of its two passes'**, at all parameters.  The `m`
dependence is only through the table slice, which is cost-free at this level: it enters the passes
as `2m` and `2m+1` and never leaves the arguments. -/
theorem mulSeq_cost (env : VarEnv) (aenv : ArrEnv) (pass0 pass1 : Circ) (x y : Cost)
    (h0 : pass0.costN? 0 env aenv = some x) (h1 : pass1.costN? 0 env aenv = some y) :
    (mulSeq pass0 pass1).costN? 0 env aenv = some (x + y) :=
  cost_seq env aenv pass0 pass1 x y h0 h1

/-- …and its Toffoli count adds. -/
theorem mulSeq_toff (env : VarEnv) (aenv : ArrEnv) (pass0 pass1 : Circ) (x y : Cost)
    (h0 : pass0.costN? 0 env aenv = some x) (h1 : pass1.costN? 0 env aenv = some y) :
    (((mulSeq pass0 pass1).costN? 0 env aenv).map (·.toff)) = some (x.toff + y.toff) := by
  rw [mulSeq_cost env aenv pass0 pass1 x y h0 h1]
  rfl

/-- **★ The whole multiplication's Toffoli count, from the window count alone.**  Both passes run
`numWin` windows at the same per-window Toffoli count, so the multiplication is `2 · numWin · T` —
the shape the paper's ledger uses. -/
theorem mulSeq_toff_of_folds (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (laB0 laB1 : Circ)
    (x y : Cost) (T : Nat)
    (h0 : (mulAddFold numWinE laB0).costN? 0 env aenv = some x)
    (h1 : (mulAddFold numWinE laB1).costN? 0 env aenv = some y)
    (hx : x.toff = numWinE.eval env aenv * T) (hy : y.toff = numWinE.eval env aenv * T) :
    (((mulSeq (mulAddFold numWinE laB0) (mulAddFold numWinE laB1)).costN? 0 env aenv).map (·.toff))
      = some (2 * (numWinE.eval env aenv * T)) := by
  rw [mulSeq_toff env aenv _ _ x y h0 h1, hx, hy]
  ring_nf

/-! ## §3. THE CONFIGURATION the numbers in the header were measured at -/

/-- A small but genuine configuration: three address bits, six-bit modulus, two runway pieces of
length 3, two windows. -/
def demoEnv : VarEnv :=
  [("w",3),("W",6),("bits",6),("gSep",2),("pieceLen",3),("qStart",0)
  ,("m",0),("numWin",2),("tSize",1),("ctrl",5000),("cb",6000)]

/-- The window callee, EXPANDED at `demoEnv` — a real term with a real QROM, adder and phaseup in
it.  `Circ.instantiate` resolves `unaryQROMSeg`'s recursion because `w` is concrete here; at
symbolic `w` it cannot, which is exactly plan item 17. -/
def demoLaBody : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
    FormalRV.Shor.Program.GidneyPrograms.arrs 60000 demoEnv
    (laCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen") (.var "qStart")
      (.var "m") (.var "numWin") (.var "tSize") (.var "ctrl") (.var "cb"))

/-- **★ The expansion is complete** — no residual `.call`.  Without this the cost below would be
the trap's zero, not the gadget's count. -/
theorem demoLaBody_hasCall : demoLaBody.hasCall = false := by rfl

/-- **★ …and it is a REAL lookup-addition**: 26 Toffolis, 166 Clifford gates and 14 measurements.
`toff ≠ 0` is the non-degeneracy fact — a Toffoli-free "lookup-add" would be a no-op.

⚠ `cliff` was 163 before the 2026-08-12 table-slice repair; see the header for the decomposition. -/
theorem demoLaBody_cost :
    demoLaBody.costN? 0 (("k", 0) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
      = some { t := 182, toff := 26, cliff := 166, rot := 0, meas := 14 } := by rfl

/-! ## §4. ★ The rules FIRE on the real gadget

`mulAddFold_toff` applied to `demoLaBody`: `numWin · T = 2 · 26 = 52`, kernel-checked end to end.
This is the anti-vacuity evidence — the ∀-parameter theorem is not merely well-formed. -/

/-- The per-window hypothesis, discharged on the real expanded body.  ⚠ `demoLaBody` froze its
table-slice `ite`s at `k = 0` during instantiation, so its cost genuinely does not read `k`; the
SHIPPED fold instantiates a separate body per window and therefore does not have this property for
`cliff` — §5. -/
theorem demoLaBody_cost_const (k : Nat) :
    demoLaBody.costN? 0 (("k", (0 : Nat) + k) :: demoEnv)
        FormalRV.Shor.Program.GidneyPrograms.arrs
      = some { t := 182, toff := 26, cliff := 166, rot := 0, meas := 14 } := by rfl

/-- **★★ THE PAYOFF.**  The window fold over the real expanded lookup-addition has Toffoli count
`numWin · 26 = 52`, by the ∀-parameter rule and nothing else. -/
theorem demoFold_toff :
    (((mulAddFold (.var "numWin") demoLaBody).costN? 0 demoEnv
        FormalRV.Shor.Program.GidneyPrograms.arrs).map (·.toff)) = some 52 := by
  have h := mulAddFold_toff demoEnv FormalRV.Shor.Program.GidneyPrograms.arrs
    (.var "numWin") demoLaBody
    (fun _ => { t := 182, toff := 26, cliff := 166, rot := 0, meas := 14 }) 26
    demoLaBody_cost_const (fun _ => rfl)
  simpa using h

/-- …and the two-pass multiplication doubles it: `2 · numWin · 26 = 104`. -/
theorem demoMul_toff :
    (((mulSeq (mulAddFold (.var "numWin") demoLaBody)
              (mulAddFold (.var "numWin") demoLaBody)).costN? 0 demoEnv
        FormalRV.Shor.Program.GidneyPrograms.arrs).map (·.toff)) = some 104 := by
  rw [mulSeq_toff demoEnv FormalRV.Shor.Program.GidneyPrograms.arrs _ _
    { t := 364, toff := 52, cliff := 332, rot := 0, meas := 28 }
    { t := 364, toff := 52, cliff := 332, rot := 0, meas := 28 } (by rfl) (by rfl)]
  rfl

/-! ## §5. ⚠ THE REFUTATION — `cost_forRange_const` does not apply to the shipped fold

`Circ.instantiate` UNROLLS a `forRange` and evaluates every `ite` at the bound index
(`GateLang.lean:1173–1177`, `:1165–1167`), so the shipped fold's two windows are DIFFERENT terms
and the table-driven masked phase flips differ between them.  Measured: window 0 costs 166
Cliffords and window 1 costs 158.

⚠★★★★★ **RESTATED 2026-08-12, and the restatement is the point.**  What stood here was
`shipped_fold_cost_is_not_a_scale : ¬ ∃ C, fold = costScale 2 C`, discharged by parity (`2·C.cliff =
327` is impossible).  At the repaired program the fold costs **324 = 2 · 162** Cliffords, so that ∃
has a witness and the statement is FALSE — while the per-window costs are 166 and 158 and neither
is 162.  ⇒ the aggregate-scale phrasing was testing a CONSEQUENCE that can hold by arithmetic
accident, not the hypothesis `cost_forRange_const` actually needs.  §5 now refutes the hypothesis
directly, and keeps the coincidence as a named trap so the old phrasing cannot come back. -/

/-- The shipped `gMultiplyAddRw`, instantiated at `demoEnv`. -/
def demoFoldShipped : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
    FormalRV.Shor.Program.GidneyPrograms.arrs 60000 demoEnv
    (mulAddCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen") (.var "qStart")
      (.var "m") (.var "numWin") (.var "tSize") (.var "ctrl") (.var "cb"))

theorem demoFoldShipped_hasCall : demoFoldShipped.hasCall = false := by rfl

/-- **★ The measured cost of the shipped fold.**  `toff = 52 = 2·26` — the Toffoli count DOES
scale.  `cliff = 324 ≠ 2·166 = 332` — the Clifford count does NOT. -/
theorem demoFoldShipped_cost :
    demoFoldShipped.costN? 0 demoEnv FormalRV.Shor.Program.GidneyPrograms.arrs
      = some { t := 364, toff := 52, cliff := 324, rot := 0, meas := 28 } := by rfl

/-- The shipped fold's LOOP BODY at window `k`, expanded — the term whose cost
`cost_forRange_const`'s hypothesis quantifies over. -/
def demoWindow (k : Nat) : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
    FormalRV.Shor.Program.GidneyPrograms.arrs 60000 (("k", k) :: demoEnv)
    (laCall (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen") (.var "qStart")
      (.var "m") (.var "numWin") (.var "tSize") (.var "ctrl") (.var "cb"))

theorem demoWindow0_cost :
    (demoWindow 0).costN? 0 (("k", 0) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
      = some { t := 182, toff := 26, cliff := 166, rot := 0, meas := 14 } := by rfl

theorem demoWindow1_cost :
    (demoWindow 1).costN? 0 (("k", 1) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
      = some { t := 182, toff := 26, cliff := 158, rot := 0, meas := 14 } := by rfl

/-- `demoLaBody` IS window 0 on the cost column — so §4's rules fired on the fold's own first
window, not on a lookalike.  (`demoLaBody` instantiates at `demoEnv`, where `k` is unbound and
`GExpr.eval` sends it to `0` — `GateLang.lean:57`.)

⚠ Stated on the COST rather than as `demoLaBody = demoWindow 0`: the term-level equation is also
true, but its `rfl` overruns the kernel stack at this `maxRecDepth`, and a proof that cannot be
checked is not a proof. -/
theorem demoLaBody_cost_is_window_zero_cost :
    demoLaBody.costN? 0 (("k", 0) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
      = (demoWindow 0).costN? 0 (("k", 0) :: demoEnv)
          FormalRV.Shor.Program.GidneyPrograms.arrs := by
  rw [demoLaBody_cost, demoWindow0_cost]

/-- **★★ THE REFUTATION, in the kernel — stated on the hypothesis it refutes.**

`cost_forRange_const` needs `∀ k, body_k.costN? … = some C` for a single `C`.  The shipped fold's
windows cost 166 and 158 Cliffords, so no such `C` exists.

Consequence: `cost_forRange_const` is the WRONG rule for `gMultiplyAddRw`, and `toff_forRange_const`
is the right one.  Stated as a Prop so the plan row it corrects cannot quietly come back. -/
theorem shipped_fold_body_cost_is_not_constant :
    ¬ ∃ C : Cost, ∀ k : Nat,
        (demoWindow k).costN? 0 (("k", k) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
          = some C := by
  rintro ⟨C, hC⟩
  have h0 := hC 0
  have h1 := hC 1
  rw [demoWindow0_cost] at h0
  rw [demoWindow1_cost] at h1
  have e0 : (166 : Nat) = C.cliff := congrArg (fun o => (o.getD {}).cliff) h0
  have e1 : (158 : Nat) = C.cliff := congrArg (fun o => (o.getD {}).cliff) h1
  omega

/-- ⚠★★★★★ **THE TRAP THE OLD PHRASING FELL INTO — kept as a permanent negative control.**

The fold's cost *is* `costScale 2 C` for `C = {t := 182, toff := 26, cliff := 162, rot := 0,
meas := 14}` — and **neither window costs that**.  So "the aggregate is a scale" is compatible with
"the per-window cost is not constant": an aggregate-level ∃ can be satisfied by arithmetic accident.

Until 2026-08-12 the refutation above was phrased as `¬ ∃ C, fold = costScale 2 C` and discharged by
parity (the Clifford count was 327, odd).  The table-slice repair moved it to 324 and the phrasing
became false.  This theorem records why it was the wrong shape in the first place. -/
theorem shipped_fold_is_a_scale_of_a_cost_no_window_has :
    demoFoldShipped.costN? 0 demoEnv FormalRV.Shor.Program.GidneyPrograms.arrs
        = some (costScale 2 { t := 182, toff := 26, cliff := 162, rot := 0, meas := 14 })
      ∧ (demoWindow 0).costN? 0 (("k", 0) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
        ≠ some { t := 182, toff := 26, cliff := 162, rot := 0, meas := 14 }
      ∧ (demoWindow 1).costN? 0 (("k", 1) :: demoEnv) FormalRV.Shor.Program.GidneyPrograms.arrs
        ≠ some { t := 182, toff := 26, cliff := 162, rot := 0, meas := 14 } := by
  refine ⟨?_, ?_, ?_⟩
  · rw [demoFoldShipped_cost]; decide
  · rw [demoWindow0_cost]; decide
  · rw [demoWindow1_cost]; decide

/-- …and the Toffoli count, by contrast, IS exactly twice one window's — so the refutation is about
the Clifford column specifically and not a general failure of the fold. -/
theorem shipped_fold_toff_does_scale :
    ((demoFoldShipped.costN? 0 demoEnv
        FormalRV.Shor.Program.GidneyPrograms.arrs).map (·.toff)) = some (2 * 26) := by
  rw [demoFoldShipped_cost]
  rfl

end FormalRV.Shor.ProgramAdapters.GE2021FoldCost

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.mulAddFold_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.mulAddFold_cost_const
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.mulSeq_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.mulSeq_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.mulSeq_toff_of_folds
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoLaBody_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoLaBody_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoLaBody_cost_const
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoFold_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoMul_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoFoldShipped_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoFoldShipped_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoWindow0_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoWindow1_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.demoLaBody_cost_is_window_zero_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.shipped_fold_body_cost_is_not_constant
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.shipped_fold_is_a_scale_of_a_cost_no_window_has
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldCost.shipped_fold_toff_does_scale
