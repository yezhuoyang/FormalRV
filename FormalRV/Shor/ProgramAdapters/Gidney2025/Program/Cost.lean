/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Cost
  ────────────────────────────────────────────────────
  ★ TIER 4 — RESOURCE for `gLoop1`: the parametric Toffoli count, at ∀ window count.

  ## Why this is the FOURTH tier and not the first

  Resource is a property of the emitted TERM, so it needs no interpretation — which is why the
  hierarchy could have started here.  It is fourth because it needs the TIER-0 spec to say what `D`
  and `winW` ARE (and the consolidation showed the first draft got `D`'s register wrong three times),
  and because the paper's count is stated per-window, so it needs `numWin` to be a spec field rather
  than an accident of a call site.

  ## ★★★ THE SHAPE THIS TIER IS FORCED INTO, and why it is the honest one

  `Circ.cost?` returns `Option Cost` and an un-inlined `Circ.call` costs **`none`** (`GateLang` §9 —
  "an opaque named unitary must never read as a silent zero").  Every direct gadget is built from
  `gc = Circ.call`.  And instantiating is not available: `Contracts.lean` records that `decide` on the
  instantiated `gLoop1` overflows the kernel stack at the smallest valid configuration.

  So the cost column cannot be "evaluate the term".  It is instead **compositional**: given each
  callee's cost, the loop's cost is `numWin ×` the body's.  That is what `§2` proves, via
  `CircCostLoops.toff_forRange_const` — the repo's own rule for exactly this situation ("the TOFFOLI
  count of a loop whose body's Toffoli count is constant, even when its FULL cost vector is not").

  ★ REUSE, NOT REINVENTION.  `CircCostLoops` already existed and `Contract.Instances.CircSyntax`'s
  `costModel` had, per the project handoff, **zero consumers repo-wide**.  This module adds no
  private counting framework — the repo's standing rule against paper-local cost machinery.

  ## What is PROVED here and what is NAMED

  PROVED: the loop identity `toff = numWin · T` for any body whose per-window Toffoli count is `T`,
  and the paper's closed form for `T` once the five callee counts are supplied.

  NAMED, not proved: the five callee counts themselves (`cxCascade`, `lookupPP`,
  `gidneyAddNoCarry`, `mxDescending`).  Those are the CALLEES' obligation, and discharging them is
  their own gadgets' tier-4 job — not something to smuggle in here as an axiom or a `#guard`.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Spec
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Layout

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.Cost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircCostLoops
open FormalRV.Shor.ProgramAdapters.Gidney2025.Spec

set_option autoImplicit false

/-! ## §1. The paper's count, as arithmetic

Read off the callees' own docstrings, which are the paper's numbers:

  * `cxCascade`        — CX only, **0** Toffoli;
  * `lookupPP`         — "power-product lookup: **2^a − a − 1** Toffoli, measured X-basis release"
                         (`Gidney2025Vocab.lean:33`), at `a := winW`;
  * `gidneyAddNoCarry` — "mod-2^n measured Gidney adder, carry-out discarded: **n−1** Toffoli
                         (the paper's addCost)" (`:65`), at `n := D`;
  * `mxDescending`     — `H` + `mz` only, **0** Toffoli.

So one window costs `(2^winW − winW − 1) + (D − 1)`, and the loop costs `numWin` times that. -/

/-- **The lookup's Toffoli count** at window width `w` — the paper's `2^w − w − 1`. -/
def lookupToff (w : Nat) : Nat := 2 ^ w - w - 1

/-- **The adder's Toffoli count** at accumulator width `D` — the paper's `addCost = D − 1`. -/
def adderToff (D : Nat) : Nat := D - 1

/-- **★ ONE WINDOW's Toffoli count.**  The two Clifford callees contribute nothing. -/
def bodyToff (c : LoopOneCfg) : Nat := lookupToff c.winW + adderToff c.load.count

/-- **★★★ `gLoop1`'s Toffoli count** — the paper's loop1 cost, parametric in the layout. -/
def loopToff (c : LoopOneCfg) : Nat := c.numWin * bodyToff c

/-! ## §2. ★★★ THE LOOP IDENTITY, ∀ WINDOW COUNT

The one thing this tier can prove without evaluating a circuit: a `forRange` whose body has a
constant Toffoli count costs the trip count times that.  Everything paper-specific is in the
HYPOTHESIS `hb`/`hT`, which is the callees' obligation. -/

/-- **★★★ THE LOOP'S TOFFOLI COUNT IS `numWin · T`**, for any body whose per-window Toffoli count is
`T` — even when its full cost VECTOR varies with the window (which it does: `lookupPP` branches on
table data at a per-window offset, so the Clifford count is index-dependent while the Toffoli count
is not).

This is `CircCostLoops.toff_forRange_const` applied at `gLoop1`'s loop shape, with `lo := 0`. -/
theorem loop_toff_of_body (env : VarEnv) (aenv : ArrEnv) (numWinE : GExpr) (body : Circ)
    (f : Nat → Cost) (T : Nat)
    (hb : ∀ k, body.costN? 0 (("j", (0 : Nat) + k) :: env) aenv = some (f k))
    (hT : ∀ k, (f k).toff = T) :
    (((Circ.forRange "j" (GExpr.lit 0) numWinE body).costN? 0 env aenv).map (·.toff))
      = some (numWinE.eval env aenv * T) := by
  have h := toff_forRange_const env aenv "j" (GExpr.lit 0) numWinE body f T hb hT
  simpa using h

/-- **★★ AND AT THE PAPER'S BODY COUNT** the closed form is `loopToff c`.

The hypothesis is exactly "one window costs `bodyToff c` Toffolis", i.e. the five callee counts
combined.  Discharging it belongs to the callees' own tier 4; naming it here is the honest boundary,
not a gap being papered over. -/
theorem loop_toff_paper (c : LoopOneCfg) (env : VarEnv) (aenv : ArrEnv) (body : Circ)
    (f : Nat → Cost)
    (hnum : (GExpr.lit c.numWin).eval env aenv = c.numWin)
    (hb : ∀ k, body.costN? 0 (("j", (0 : Nat) + k) :: env) aenv = some (f k))
    (hT : ∀ k, (f k).toff = bodyToff c) :
    (((Circ.forRange "j" (GExpr.lit 0) (GExpr.lit c.numWin) body).costN? 0 env aenv).map (·.toff))
      = some (loopToff c) := by
  rw [loop_toff_of_body env aenv (GExpr.lit c.numWin) body f (bodyToff c) hb hT, hnum]
  rfl

/-! ## §3. ★ THE COUNT IS NON-TRIVIAL — otherwise this tier certifies a free gadget

A resource theorem about a gadget whose count is `0` says nothing.  §3 records exactly when the count
is positive, and exhibits the boundary rather than assuming it away. -/

/-- The arithmetic the positivity needs: `n + 2 ≤ 2^n` for `n ≥ 2`.  `Nat.lt_two_pow_self` gives only
`n + 1 ≤ 2^n`, which is one short of what `2^n − n − 1 > 0` requires. -/
theorem two_add_le_two_pow (n : Nat) (h : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero => norm_num
  | succ k ih =>
      have hdouble : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]; ring
      have hih := ih (by omega)
      omega

/-- ★ At `winW ≥ 2` the lookup alone costs at least one Toffoli, so the whole loop does. -/
theorem loopToff_pos (c : LoopOneCfg) (h : c.Valid) (hw : 2 ≤ c.winW) : 0 < loopToff c := by
  have hn : 0 < c.numWin := LoopOneCfg.numWin_pos h
  have hl : 0 < lookupToff c.winW := by
    unfold lookupToff
    have hge := two_add_le_two_pow c.winW hw
    omega
  have : 0 < bodyToff c := by unfold bodyToff; omega
  exact Nat.mul_pos hn this

/-- ★★ THE BOUNDARY, exhibited: at `winW = 1` the lookup is FREE (`2^1 − 1 − 1 = 0`), so a
one-bit window buys no Toffoli at all and the whole cost comes from the adder.  Recorded because a
reader comparing against the paper needs to know the count degenerates there — and because
`Layout.cfg1` sits at exactly that point. -/
theorem lookupToff_one : lookupToff 1 = 0 := by decide

/-- …so at the concrete layout the loop's whole count is the adder's. -/
theorem cfg1_loopToff : loopToff Layout.cfg1 = 1 := by decide

/-- ★ And the count GROWS as the paper says it should — exponentially in the window width. -/
theorem lookupToff_grows : lookupToff 2 = 1 ∧ lookupToff 3 = 4 ∧ lookupToff 4 = 11 := by decide

/-! ## §4. ★★ `gLoop2Step`'s Toffoli count — exactly `2n`

Read off the callees:

  * `addConstMeasured [n+1, θ, cb]` = `loadConst ; gidneyAddMeasured ; loadConst`.  `loadConst` is `X`
    only (0 Toffoli); `gidneyAddMeasured` is "THE measured Gidney adder … (**n Toffoli**)"
    (`GidneyPrograms.lean:130`) at width `n+1` ⇒ **n+1**.
  * `conditionalAddPNC [n, flag, p, cb]` = `prepMaskedP ; gidneyAddNoCarry ; prepMaskedP`.
    `prepMaskedP` is `CX` only (0); `gidneyAddNoCarry` is `n−1` (`Gidney2025Vocab.lean:65`) ⇒ **n−1**.

Total `(n+1) + (n−1) = 2n` — and the two Clifford sandwiches contribute nothing, which is exactly
why the load/unload structure is free in the paper's accounting. -/

/-- The subtract half: `gidneyAddMeasured` at width `n+1`. -/
def stepSubToff (n : Nat) : Nat := n + 1

/-- The gated add-back half: `gidneyAddNoCarry` at width `n`. -/
def stepAddToff (n : Nat) : Nat := n - 1

/-- **★★★ `gLoop2Step`'s Toffoli count.** -/
def stepToff (c : LoopTwoStepCfg) : Nat := stepSubToff c.n + stepAddToff c.n

/-- **★★★ AND IT IS EXACTLY `2n`** at every valid step.  A closed form, not a bound — so it can be
compared against the paper directly.

⚠ DOCSTRING CORRECTED 2026-07-29: this said "`n ≥ 1`, since `cl < n`".  `cl < n` is the clause the
TENTH BUG removed — `cl = n` is a step BOTH loops run.  The bound now comes from the twelfth bug's
`2 ≤ n`, which is what the proof actually uses (`LoopTwoStepCfg.n_two_le`). -/
theorem stepToff_eq (c : LoopTwoStepCfg) (h : c.Valid) : stepToff c = 2 * c.n := by
  have hn := LoopTwoStepCfg.n_two_le h
  unfold stepToff stepSubToff stepAddToff
  omega

/-- ⚠ THE CLOSED FORM FAILS AT `n = 0`: there the add-back register is empty,
`stepAddToff 0 = 0 - 1 = 0` in `Nat`, and the count is the 1-bit subtract alone — `1`, not `2·0 = 0`.

`n = 0` is no longer a VALID configuration (the twelfth bug added `2 ≤ n`, because the adder's
hardcoded wires escape a narrower band), so `stepToff_eq` derives its bound from `Valid` again.  This
theorem is kept as the record of WHY the arithmetic needs the bound at all — `gLoop2` at `cl = 0` does
emit such a step, so the program reaches a configuration the spec correctly refuses. -/
theorem stepToff_at_zero : stepToff { n := 0, cl := 0, modulus := 3, base := 0 } = 1 := by decide

/-- ★ …hence positive: the step is never free.  Contrast `gLoop1`, whose count DEGENERATES to the
adder's at `winW = 1` because the lookup is free there. -/
theorem stepToff_pos (c : LoopTwoStepCfg) : 0 < stepToff c := by
  unfold stepToff stepSubToff
  omega

/-- The count at the concrete step: `n = 4` ⇒ `8`. -/
theorem step1_toff : stepToff Layout.step1 = 8 := by decide

/-! ## §5. ★★★★★ `gLoop2` / `gUnloop2`'s TOTAL — and a CROSS-CHECK against a real oracle

§4 gives the count of ONE step.  The loop total was missing, and that is not a cosmetic gap: the whole
point of loop2 is that the register SHRINKS each pass, so `iters × (cost of one step)` is the wrong
answer and only a sum over the schedule is right.

## ★★★★★ THE ORACLE — this tier finally has one

Every count in §1 and §4 was read off a CALLEE'S DOCSTRING.  Docstrings are not evidence in this repo,
and that made TIER 4 the weakest column here.  The program itself supplies a better oracle:
`Gidney2025Direct.lean:1747` defines

    toffOf e ae c = ((Circ.instantiate envD ae 800000 e c).cost e ae).toff

— an AST walk over the FULLY INSTANTIATED term — and `:1826` pins `oL2 == 572` and `oU2 == 572` at the
RSA environment.  That is independent of every docstring, and of this folder.

At that environment `cl = 21` (`:1707`) and `D = 32`, the latter forced by the program's own paper row
`pL2 = (D − cl) · 2(D − 1) = 682` (`:1786`): `(D − 21)(D − 1) = 341 = 11 · 31`.

The closed form below gives, at `D = 32, cl = 21`:

    2 · (31 + 30 + ⋯ + 21) = 2 · 286 = 572        ✓ EXACTLY `oL2`

So §4's per-step `2n` is confirmed against the emitted circuit, not against prose.  `loop2Toff_rsa`
records the check as a theorem so it cannot silently rot.

## ★★★ AND THE PAPER'S TABLE IS AN OVERCOUNT HERE — the program says so first

The paper's row charges `2(D−1)` for EVERY pass (`pL2 = lenm · 2 · ad D`), i.e. it prices all
`D − cl` iterations at the WIDEST one.  `Gidney2025Direct.lean:1794-1797` states the residual and
attributes it: *"loop2 572 vs 682 UNDER: py SHRINKS the register each pass (`n -= 1`); the table's row
uses a UNIFORM `ℓ+len m`. This program emits py's version."*

★ This is NOT a resource gap in the sense the standing rule forbids.  The rule is that the CIRCUIT must
be the paper's circuit; it is — the shrinking schedule is what the paper's own python emits
(`:800-805`). The difference is in the paper's ACCOUNTING, and the direction matters: the paper
over-charges itself, so the circuit is cheaper than advertised. `paper_row_overcharges` proves the
inequality in general rather than leaving it as a comment. -/

/-- The step count at width `n`, as a function of the width alone. -/
def stepToffAt (n : Nat) : Nat := stepSubToff n + stepAddToff n

theorem stepToffAt_eq (n : Nat) (h : 1 ≤ n) : stepToffAt n = 2 * n := by
  unfold stepToffAt stepSubToff stepAddToff; omega

theorem stepToff_eq_stepToffAt (c : LoopTwoCfg) (n : Nat) :
    stepToff (c.stepAt n) = stepToffAt n := rfl

/-! ### The two Gauss sums, subtraction-free so `omega` can finish them -/

/-- ★★ `Σ_{t<m} 2(base + t) = 2m·base + m² − m`, stated additively to keep `Nat` subtraction out. -/
theorem sum_asc (base m : Nat) :
    ((List.range m).map (fun t => 2 * (base + t))).sum + m = 2 * m * base + m * m := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
      have e2 : 2 * (k + 1) * base = 2 * k * base + 2 * base := by ring
      omega

/-- ★★ `Σ_{t<m} 2(top − t) = 2m·top − m² + m`, likewise additive.  `m ≤ top + 1` keeps every
subtraction faithful. -/
theorem sum_desc (top m : Nat) (h : m ≤ top + 1) :
    ((List.range m).map (fun t => 2 * (top - t))).sum + m * m = 2 * m * top + m := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hk : k ≤ top + 1 := by omega
      have hkt : k ≤ top := by omega
      have hih := ih hk
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
      have e2 : 2 * (k + 1) * top = 2 * k * top + 2 * top := by ring
      have hs : top - k + k = top := by omega
      omega

/-! ### The two loop totals -/

/-- **★★★ `gLoop2`'s total Toffoli count** — a SUM over the descending schedule, not a product. -/
def loop2Toff (c : LoopTwoCfg) : Nat :=
  ((List.range c.iters).map (fun t => stepToffAt (c.loop2N t))).sum

/-- **★★★ `gUnloop2`'s total** — the ascending schedule. -/
def unloop2Toff (c : LoopTwoCfg) : Nat :=
  ((List.range c.iters).map (fun t => stepToffAt (c.unloop2N t))).sum

/-- ★★★ THE CLOSED FORM for `gUnloop2`: `2·iters·cl + iters² − iters`. -/
theorem unloop2Toff_closed (c : LoopTwoCfg) (h : c.Valid) :
    unloop2Toff c + c.iters = 2 * c.iters * c.cl + c.iters * c.iters := by
  have hcl := LoopTwoCfg.cl_two_le h
  have hmap : ((List.range c.iters).map (fun t => stepToffAt (c.unloop2N t)))
      = ((List.range c.iters).map (fun t => 2 * (c.cl + t))) := by
    refine List.map_congr_left ?_
    intro t _
    show stepToffAt (c.cl + t) = 2 * (c.cl + t)
    exact stepToffAt_eq _ (by omega)
  unfold unloop2Toff
  rw [hmap]
  exact sum_asc c.cl c.iters

/-- ★★★ THE CLOSED FORM for `gLoop2`, over the DESCENDING schedule. -/
theorem loop2Toff_closed (c : LoopTwoCfg) (h : c.Valid) :
    loop2Toff c + c.iters * c.iters = 2 * c.iters * (c.D - 1) + c.iters := by
  have hcl := LoopTwoCfg.cl_two_le h
  have hlt := LoopTwoCfg.cl_lt_D h
  have hit : c.iters = c.D - c.cl := rfl
  have hmap : ((List.range c.iters).map (fun t => stepToffAt (c.loop2N t)))
      = ((List.range c.iters).map (fun t => 2 * ((c.D - 1) - t))) := by
    refine List.map_congr_left ?_
    intro t ht
    have htl : t < c.iters := by simpa using List.mem_range.mp ht
    rw [hit] at htl
    show stepToffAt ((c.D - 1) - t) = 2 * ((c.D - 1) - t)
    exact stepToffAt_eq _ (by omega)
  unfold loop2Toff
  rw [hmap]
  refine sum_desc (c.D - 1) c.iters ?_
  rw [hit]; omega

/-- ★★★★★ THE INVERSE LOOP COSTS EXACTLY THE SAME — it visits the same widths in the opposite order.
Confirms the program's own numbers, which pin `oL2 == 572` AND `oU2 == 572` (`:1826`). -/
theorem loop2Toff_eq_unloop2Toff (c : LoopTwoCfg) (h : c.Valid) :
    loop2Toff c = unloop2Toff c := by
  have h1 := loop2Toff_closed c h
  have h2 := unloop2Toff_closed c h
  have hlt := LoopTwoCfg.cl_lt_D h
  have hi : 0 < c.iters := LoopTwoCfg.iters_pos h
  have hit : c.iters = c.D - c.cl := rfl
  -- Eliminate every `Nat` subtraction FIRST: with `iters = j+1` and `D = cl+j+1` both closed forms
  -- become polynomials, and the two `ring` bridges below are all `omega` needs.
  obtain ⟨j, hj⟩ : ∃ j, c.iters = j + 1 := ⟨c.iters - 1, by omega⟩
  have hD : c.D - 1 = c.cl + j := by omega
  rw [hD, hj] at h1
  rw [hj] at h2
  have e1 : 2 * (j + 1) * (c.cl + j) = 2 * (j + 1) * c.cl + 2 * ((j + 1) * j) := by ring
  have e2 : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := by ring
  omega

/-! ### ★★★★★ THE CROSS-CHECK against the program's own AST walk -/

/-- The RSA configuration the program's cost guard uses: `D = 32`, `cl = 21` (`:1707`, `:1786`). -/
def rsaLoop2 : LoopTwoCfg := { D := 32, cl := 21, modulus := 35597, base := 0 }

/-- ★ It is a valid loop configuration — `35597 < 2^21`, `2 ≤ 21`, `21 < 32`. -/
theorem rsaLoop2_valid : rsaLoop2.Valid := by decide

/-- ★★★★★ **THE FORMULA MATCHES THE PROGRAM'S AST COST WALK.**  `Gidney2025Direct.lean:1826` pins
`oL2 == 572` and `oU2 == 572`, computed by instantiating the term and walking it — independent of every
docstring this tier's numbers were read from, and independent of this folder.  Both totals are `572`.

★ THIS IS THE FIRST INDEPENDENT VALIDATION OF A COUNT IN THIS TIER. -/
theorem loop2Toff_rsa : loop2Toff rsaLoop2 = 572 ∧ unloop2Toff rsaLoop2 = 572 := by
  constructor <;> decide

/-- ★★ …and the eleven per-step widths really do descend `31 … 21`, so the match is not a coincidence
of two different schedules summing alike. -/
theorem rsaLoop2_schedule :
    (List.range 11).map rsaLoop2.loop2N = [31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21] ∧
    rsaLoop2.iters = 11 := by
  constructor <;> decide

/-! ### ★★★ THE PAPER'S ROW IS AN OVERCOUNT, PROVED

The paper's table prices every pass at the widest width. -/

/-- The paper's `pL2 = lenm · 2 · ad D` (`Gidney2025Direct.lean:1785`). -/
def paperLoop2Toff (c : LoopTwoCfg) : Nat := c.iters * (2 * (c.D - 1))

/-- ★ At the RSA configuration: `11 · 62 = 682`, matching the program's `pL2 == 682` (`:1826`). -/
theorem paperLoop2Toff_rsa : paperLoop2Toff rsaLoop2 = 682 := by decide

/-- ★★★★★ **THE CIRCUIT IS NEVER MORE EXPENSIVE THAN THE PAPER'S ROW**, at every valid configuration.
The residual is the paper's uniform-width accounting, and it errs in the paper's own disfavour — so the
program is paper-faithful as a CIRCUIT while being cheaper than the paper's own ledger.

Proof: every pass costs `2n` with `n ≤ D−1`, and the row charges `2(D−1)` for each. -/
theorem paper_row_overcharges (c : LoopTwoCfg) (h : c.Valid) :
    loop2Toff c ≤ paperLoop2Toff c := by
  have h1 := loop2Toff_closed c h
  have hi : 0 < c.iters := LoopTwoCfg.iters_pos h
  have hsq : c.iters ≤ c.iters * c.iters := Nat.le_mul_of_pos_left _ hi
  -- `omega` sees `(2*iters)*(D-1)` and `iters*(2*(D-1))` as UNRELATED atoms; `ring` links them.
  have e : 2 * c.iters * (c.D - 1) = c.iters * (2 * (c.D - 1)) := by ring
  unfold paperLoop2Toff
  omega

/-- ★★ …and at the RSA configuration the gap is exactly `110`, which is the program's own reported
residual `572 vs 682`. -/
theorem paper_gap_rsa : paperLoop2Toff rsaLoop2 - loop2Toff rsaLoop2 = 110 := by decide

/-- ★★★ THE OVERCOUNT IS NOT VACUOUS — it is STRICT whenever the loop runs more than one pass, because
only the first pass runs at the full width `D−1`.  A `≤` that could be equality everywhere would say
nothing about the paper's accounting. -/
theorem paper_row_strictly_overcharges (c : LoopTwoCfg) (h : c.Valid) (h2 : 2 ≤ c.iters) :
    loop2Toff c < paperLoop2Toff c := by
  have h1 := loop2Toff_closed c h
  have hsq : c.iters + c.iters ≤ c.iters * c.iters := by
    calc c.iters + c.iters = 2 * c.iters := by ring
      _ ≤ c.iters * c.iters := Nat.mul_le_mul_right _ h2
  have e : 2 * c.iters * (c.D - 1) = c.iters * (2 * (c.D - 1)) := by ring
  unfold paperLoop2Toff
  omega


/-! ### ★★★ THE REAL LOOP'S TOFFOLI TOTAL

`smallD`'s `D = 20`, `cl = 16` ⇒ four steps at widths `19, 18, 17, 16`. -/

/-- ★★★ `2·(19+18+17+16) = 140`, and the closed form agrees: `2·4·16 + 4·4 - 4 = 140`. -/
theorem realLoop_toff : loop2Toff Spec.realLoop = 140 ∧ unloop2Toff Spec.realLoop = 140 := by
  constructor <;> decide

/-- ★★ …and the paper's uniform-width row charges `4 · 2·19 = 152`, so it overcharges the real loop by
`12`. -/
theorem realLoop_paper_gap :
    paperLoop2Toff Spec.realLoop = 152 ∧
    paperLoop2Toff Spec.realLoop - loop2Toff Spec.realLoop = 12 := by
  constructor <;> decide

/-! ## §6. ★★★★★ `gLoop3`'s TOFFOLI COUNT — a SECOND oracle-validated total

`gLoop2`'s total was checked against the program's own AST walk (`oL2 == 572`).  `gLoop3` admits the same
check, and this time BOTH numbers — ours and the paper's row — are pinned in the file, so the residual
between them is validated too rather than merely attributed.

## The program's own two numbers

`Gidney2025Direct.lean:1783` defines the paper's row, with `lk x = 2^x − x − 1`, `ad x = x − 1`,
`ba = 2·w3`:

    pL3 = lk ba + (W3a − 2) · W3b · (2 · ad ell + lk ba)

and `:1826` pins `oL3 == 3522` (the AST walk over the instantiated term) against `pL3 == 3452`.  The file
attributes the `+70` at `:1798-1800`: *"loop3 3522 vs 3452 +70 = 2 × 35 steps: the keystone runs on
`ell+1` wires (the borrow headroom a subtract-and-read needs); the row charges `ad(ℓ)`."*

## ★★★★★ BOTH REPRODUCE EXACTLY, from the structure

At `rsaD` (`:1707-1709`): `w3 = 3`, `W3a = 7`, `W3b = 7`, `ell = 21`, so `ba = 6`, `lk 6 = 57`, and the
loop runs `(7−2)·7 = 35` steps.

  * the paper charges `2 · ad(ell) = 2 · 20 = 40` per step ⇒ `57 + 35 · (40 + 57) = 57 + 3395 = 3452`
  * the circuit runs the keystone at width `ell+1`, i.e. `2 · ad(ell+1) = 2 · 21 = 42`
    ⇒ `57 + 35 · (42 + 57) = 57 + 3465 = 3522`

★ So the entire residual is `2` Toffoli per step, and `loop3_residual_is_two_per_step` proves that in
general — the attribution becomes a theorem instead of a comment.

⇒ THIS IS AN OVERCOUNT IN THE OTHER DIRECTION FROM `gLoop2`'s: here the CIRCUIT costs more than the
paper's row, because the paper prices the keystone one bit too narrow.  It is not a resource gap of the
forbidden kind — the circuit is the paper's circuit (the extra bit is the borrow headroom a
subtract-and-read structurally needs) — but unlike loop2 it does NOT err in the paper's favour, and that
is worth stating plainly. -/

/-- The keystone's per-step adder cost, at the width the CIRCUIT uses: `2 · ad(ell+1) = 2·ell`. -/
def keystoneToff (ell : Nat) : Nat := 2 * ell

/-- The keystone's per-step cost as the PAPER's row prices it: `2 · ad(ell) = 2(ell−1)`. -/
def paperKeystoneToff (ell : Nat) : Nat := 2 * (ell - 1)

/-- Steps in `gLoop3`'s double loop: `j ∈ [2, W3a)` outer, `k ∈ [0, W3b)` inner. -/
def loop3Steps (c : Spec.LoopThreeCfg) : Nat := (c.numWinA - 2) * c.numWinB

/-- **★★★ `gLoop3`'s Toffoli count** — the startup lookup plus one lookup and one keystone per step. -/
def loop3Toff (c : Spec.LoopThreeCfg) : Nat :=
  lookupToff (2 * c.w3) + loop3Steps c * (keystoneToff c.ell + lookupToff (2 * c.w3))

/-- The paper's row for the same loop. -/
def paperLoop3Toff (c : Spec.LoopThreeCfg) : Nat :=
  lookupToff (2 * c.w3) + loop3Steps c * (paperKeystoneToff c.ell + lookupToff (2 * c.w3))

/-- ★★★★★ **THE RESIDUAL IS EXACTLY `2` PER STEP**, at every configuration — the file's `+70`
attribution, proved rather than asserted.  Needs only `1 ≤ ell`, which `Valid` gives via `2 ≤ ell`. -/
theorem loop3_residual_is_two_per_step (c : Spec.LoopThreeCfg) (h : 1 ≤ c.ell) :
    loop3Toff c = paperLoop3Toff c + 2 * loop3Steps c := by
  have hk : keystoneToff c.ell = paperKeystoneToff c.ell + 2 := by
    simp only [keystoneToff, paperKeystoneToff]; omega
  simp only [loop3Toff, paperLoop3Toff, hk]
  ring_nf

/-- ★★★ …hence the circuit is at least as expensive as the paper's row, strictly so once the loop runs
at all.  ⚠ The OPPOSITE direction from `gLoop2`, where the paper overcharges itself. -/
theorem loop3_costs_at_least_the_paper_row (c : Spec.LoopThreeCfg) (h : 1 ≤ c.ell) :
    paperLoop3Toff c ≤ loop3Toff c := by
  rw [loop3_residual_is_two_per_step c h]; omega

theorem loop3_strictly_exceeds_paper_row (c : Spec.LoopThreeCfg) (h : 1 ≤ c.ell)
    (hs : 0 < loop3Steps c) : paperLoop3Toff c < loop3Toff c := by
  rw [loop3_residual_is_two_per_step c h]; omega

/-! ### ★★★★★ THE CROSS-CHECK against the program's AST walk -/

/-- The `rsaD` loop3 configuration: `w3 = 3`, `ell = 21`, `W3a = W3b = 7` (`:1707-1709`), with a layout
sized to satisfy every clause — the table needs `(7·7 + 1)·2^6 = 3200` rows. -/
def rsaLoop3 : Spec.LoopThreeCfg :=
  { w3 := 3, ell := 21, numWinA := 7, numWinB := 7
    dlog := ⟨0, 21, 3⟩          -- numWinA*w3 = 21 value bits, span [0,61)
    res  := ⟨61, 22, 3⟩         -- ell+1 = 22 value bits, span [61,125)
    addr := ⟨125, 6, 1⟩         -- 2*w3 wires
    pp   := ⟨131, 64, 1⟩        -- 2^(2*w3) = 64 rows
    help := ⟨195, 69, 1⟩        -- 3*(ell+2) = 69 wires
    tOff := 0
    tableLen := 3200 }

theorem rsaLoop3_valid : rsaLoop3.Valid := by decide

/-- ★★ 35 steps, matching `(W3a − 2)·W3b = 5·7`. -/
theorem rsaLoop3_steps : loop3Steps rsaLoop3 = 35 := by decide

/-- ★★★★★ **BOTH NUMBERS REPRODUCE THE PROGRAM'S OWN, EXACTLY.**  `Gidney2025Direct.lean:1826` pins
`oL3 == 3522` and `pL3 == 3452`; the residual is `70 = 2 × 35`.

★ This is the SECOND independently-validated count in this tier (after `gLoop2`'s `572`), and the first
where the paper's row is validated too — so the attribution of the residual is checked, not assumed. -/
theorem loop3Toff_rsa :
    loop3Toff rsaLoop3 = 3522 ∧
    paperLoop3Toff rsaLoop3 = 3452 ∧
    loop3Toff rsaLoop3 - paperLoop3Toff rsaLoop3 = 70 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★★ …and the residual really is `2` per step at these numbers, via the general theorem rather than
by evaluation — so the two routes agree. -/
theorem loop3_rsa_residual_via_general :
    loop3Toff rsaLoop3 = paperLoop3Toff rsaLoop3 + 2 * loop3Steps rsaLoop3 :=
  loop3_residual_is_two_per_step rsaLoop3 (by decide)

/-- ★★ The startup lookup alone costs `lk 6 = 57`, so the count is not dominated by a degenerate term. -/
theorem rsaLoop3_startup_cost : lookupToff (2 * rsaLoop3.w3) = 57 := by decide

/-- ★★★ AND THE COUNT IS POSITIVE AND NON-DEGENERATE: `w3 = 3` means the lookup genuinely costs, unlike
`gLoop1`'s `winW = 1` boundary where it is free. -/
theorem rsaLoop3_toff_pos : 0 < loop3Toff rsaLoop3 := by decide

/-! ## §7. ★★★★★ `gLoop4` AND `gUnloop3` — the third and fourth oracle-validated totals

Both reproduce the program's own AST-walk numbers EXACTLY, from the leaf counts.  The leaves, read off
the emitted bodies:

    lookupToff w      = 2^w − w − 1        `powerProduct` (`GidneyPrograms.lean:278-289`);
                                           `powerProductRelease` is Toffoli-FREE (`:318-331`)
    gidneyAddNoCarry n = n − 1             (`Gidney2025Vocab.lean:64-72`, no `gidneyLast`)
    gidneyModAddBack b = b                 its internal `conditionalAddPNC (b+1)` (`:193-201`)
    gidneyCompare n    = n                 FULL `gidneyForward` (`:236-238`), so `n` not `n−1`
    ventToff w         = lookupToff (w/2) + lookupToff (w − w/2)   the SPLIT power-product pair

## ⚠⚠ AND ONE THING THAT MUST NOT BE GENERALISED

The paper's phaseup column is `ph x = Nat.sqrt (2^x)`, and it AGREES with the emitted `ventToff` at
`w = 5` and `w = 6` — which are the only widths `rsaD` uses (`w4 = 5`, `2·w3 = 6`).  It is a COINCIDENCE
of those two widths and nothing more:

    w        1   2   3   4   5   6    7    8
    ph       1   2   2   4   5   8   11   16
    ventToff 0   0   1   2   5   8   15   22

`phaseup_agreement_does_not_generalise` pins BOTH the agreement at 5 and 6 AND its failure at 7 — in
both directions.  A theorem quantified over `w` here would be false, and the temptation to write one is
exactly why the boundary is stated as a refutation rather than left as a remark. -/

/-- `gidneyCompare n`'s Toffoli count: `n`, not `n−1`, because it runs the FULL forward sweep including
`gidneyLast` (`Gidney2025Vocab.lean:236-238`). -/
def compareToff (n : Nat) : Nat := n

/-- The SPLIT power-product pair a `ventPhaseup` builds: two halves of widths `w/2` and `w − w/2`. -/
def ventToff (w : Nat) : Nat := lookupToff (w / 2) + lookupToff (w - w / 2)

/-- The paper's phaseup column, `ph x = ⌊√(2^x)⌋` (`Gidney2025Direct.lean:1765`), TABULATED.

⚠ Taken as data rather than recomputed: `Nat.sqrt` is defined by well-founded recursion, so the kernel
cannot reduce `Nat.sqrt 32` and `decide` fails on it.  The values below are `⌊√(2^w)⌋` for
`w = 0 … 8` — `1, 1, 2, 2, 4, 5, 8, 11, 16` — and only `w = 5` and `w = 6` are used by `rsaD`. -/
def paperPhaseupTable : List Nat := [1, 1, 2, 2, 4, 5, 8, 11, 16]

/-- The tabulated value at width `w`. -/
def paperPhaseup (w : Nat) : Nat := paperPhaseupTable.getD w 0

/-- ★★★★★ THE AGREEMENT IS A COINCIDENCE OF TWO WIDTHS.  The emitted `ventToff` equals the paper's
column at `5` and `6` — the only widths `rsaD` uses (`w4 = 5`, `2·w3 = 6`) — and DISAGREES at `7` and
`8`, in both directions (`15 > 11`, `22 > 16`).  Stated as a refutation precisely so no one is tempted to
quantify it over `w`. -/
theorem phaseup_agreement_does_not_generalise :
    ventToff 5 = paperPhaseup 5 ∧ ventToff 6 = paperPhaseup 6 ∧
    ventToff 7 ≠ paperPhaseup 7 ∧ ventToff 8 ≠ paperPhaseup 8 ∧
    paperPhaseup 5 = 5 ∧ paperPhaseup 6 = 8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### ★★★ `gLoop4` -/

/-- **★★★ ONE `gLoop4Step`**: the subtract lookup, the split keystone's two adders, the `cif` body's
second lookup and comparison, and the vent. -/
def loop4StepToff (w4 f : Nat) : Nat :=
  lookupToff w4                            -- :974  the subtract's cube
  + f                                      -- :977  gidneyModAddSub f
  + f                                      -- :979  gidneyModAddBack f
  + (lookupToff w4 + compareToff (f + 1))  -- :984-987  the cif body's lookup + comparison
  + ventToff w4                            -- :993  the vent's split pair

/-- **★★★ `gLoop4`** — `W4` windows, one step each (`:1002-1005`). -/
def loop4Toff (W4 w4 f : Nat) : Nat := W4 * loop4StepToff w4 f

/-- The paper's row `pL4 = (W4 · (5·ad f + 3·lk w4 + 2·ph w4)) / 2` (`Gidney2025Direct.lean:1787`). -/
def paperLoop4Toff (W4 w4 f : Nat) : Nat :=
  (W4 * (5 * (f - 1) + 3 * lookupToff w4 + 2 * paperPhaseup w4)) / 2

/-- ★★★★★ **BOTH REPRODUCE THE PROGRAM'S PINNED NUMBERS.**  At `rsaD`'s `W4 = 5, w4 = 5, f = 33`:
one step is `26 + 33 + 33 + (26+34) + 5 = 157`, so the loop is `5 · 157 = 785 = oL4` (`:1833`), against
the paper's `(5 · 248)/2 = 620 = pL4` (`:1834`). -/
theorem loop4Toff_rsa :
    loop4StepToff 5 33 = 157 ∧ loop4Toff 5 5 33 = 785 ∧ paperLoop4Toff 5 5 33 = 620 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ★★ …and the residual is `165 = 5 · 33`, which the file attributes to `Circ.costN?` charging the
`cif` body UNCONDITIONALLY where the paper's row weights it `1/2` (`:1795-1797`). -/
theorem loop4_residual_rsa : loop4Toff 5 5 33 - paperLoop4Toff 5 5 33 = 165 := by decide

/-- ★★★ …AND IN THE PAPER'S OWN UNIT (the `cif` body at half weight) the two agree to ~2%: the file
pins `635` against `620` (`:1836`).  `toffInCif = 60 · 5 = 300`, so `(2·785 − 300)/2 = 635`. -/
theorem loop4_in_paper_unit : (2 * loop4Toff 5 5 33 - 300) / 2 = 635 := by decide

/-! ### ★★★ `gUnloop3` -/

/-- **★★★ ONE `gUnloop3Step`**: the lookup, the keystone at width `ell+1`, the `cif` body's lookup and
comparison, and the vent. -/
def unloop3StepToff (w3 ell : Nat) : Nat :=
  lookupToff (2 * w3)                          -- the cube lookup
  + 2 * ell                                    -- the keystone at width ell+1
  + (lookupToff (2 * w3) + compareToff (ell + 1))  -- the cif body
  + ventToff (2 * w3)                          -- the vent

/-- Steps in `gUnloop3`: TWO passes over the `(W3a−2)·W3b` grid. -/
def unloop3Steps (W3a W3b : Nat) : Nat := (W3a - 2) * 2 * W3b

/-- **★★★ `gUnloop3`** — every step, plus the trailing cleanup vent. -/
def unloop3Toff (w3 ell W3a W3b : Nat) : Nat :=
  unloop3Steps W3a W3b * unloop3StepToff w3 ell + ventToff (2 * w3)

/-- The paper's row `pU3 = ((W3a−2)·2·W3b·(5·ad ell + 3·lk ba + 2·ph ba))/2 + ph ba` (`:1786`). -/
def paperUnloop3Toff (w3 ell W3a W3b : Nat) : Nat :=
  (unloop3Steps W3a W3b
    * (5 * (ell - 1) + 3 * lookupToff (2 * w3) + 2 * paperPhaseup (2 * w3))) / 2
  + paperPhaseup (2 * w3)

/-- ★★★★★ **BOTH REPRODUCE THE PROGRAM'S PINNED NUMBERS.**  At `rsaD`'s `w3 = 3, ell = 21, W3a = W3b = 7`:
one step is `57 + 42 + (57+22) + 8 = 186`, there are `5·2·7 = 70` steps, so the total is
`70·186 + 8 = 13028 = oU3` (`:1833`), against the paper's `20090/2 + 8 = 10053 = pU3` (`:1834`). -/
theorem unloop3Toff_rsa :
    unloop3StepToff 3 21 = 186 ∧ unloop3Steps 7 7 = 70 ∧
    unloop3Toff 3 21 7 7 = 13028 ∧ paperUnloop3Toff 3 21 7 7 = 10053 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ★★★ …and in the paper's unit the two agree to ~2%: `toffInCif = 79 · 70 = 5530`, so
`(2·13028 − 5530)/2 = 10263` against `10053` (`:1836`). -/
theorem unloop3_in_paper_unit : (2 * unloop3Toff 3 21 7 7 - 5530) / 2 = 10263 := by decide

/-- ★★★★ THE RESIDUAL IS ENTIRELY IN THE ADDS.  Per step, doubled: `293` emitted against the row's
`287`, and the `+6` is the keystone at `ell+1` (`84` vs `80`) plus the comparison at `ell+1` (`22` vs
`20`).  The LOOKUP and PHASEUP columns match exactly — `3·57 = 171` both sides, `2·8 = 16` both sides. -/
theorem unloop3_residual_is_all_adds :
    3 * lookupToff 6 = 171 ∧ 2 * paperPhaseup 6 = 16 ∧ 2 * ventToff 6 = 16 ∧
    unloop3Toff 3 21 7 7 - paperUnloop3Toff 3 21 7 7 = 2975 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ★★★★★ **ALL FOUR STAGE TOTALS, TOGETHER** — the four counts this tier has validated against the
program's own AST walk (`Gidney2025Direct.lean:1833`).  `loop1` is the file's own `pL1 == oL1` exact
match; the other three are established here and in §5-§6. -/
theorem four_validated_stage_totals :
    loop2Toff rsaLoop2 = 572 ∧
    unloop2Toff rsaLoop2 = 572 ∧
    loop3Toff rsaLoop3 = 3522 ∧
    loop4Toff 5 5 33 = 785 ∧
    unloop3Toff 3 21 7 7 = 13028 := by
  refine ⟨loop2Toff_rsa.1, loop2Toff_rsa.2, loop3Toff_rsa.1, loop4Toff_rsa.2.1,
    unloop3Toff_rsa.2.2.1⟩

end FormalRV.Shor.ProgramAdapters.Gidney2025.Cost

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.two_add_le_two_pow
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop_toff_of_body
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop_toff_paper
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loopToff_pos
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.lookupToff_one
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.cfg1_loopToff
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.lookupToff_grows
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.stepToff_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.stepToff_at_zero
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.stepToff_pos
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.step1_toff
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.stepToffAt_eq
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.sum_asc
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.sum_desc
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.unloop2Toff_closed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop2Toff_closed
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop2Toff_eq_unloop2Toff
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.rsaLoop2_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop2Toff_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.rsaLoop2_schedule
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.paperLoop2Toff_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.paper_row_overcharges
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.paper_gap_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.paper_row_strictly_overcharges
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.realLoop_toff
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.realLoop_paper_gap
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop3_residual_is_two_per_step
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop3_costs_at_least_the_paper_row
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop3_strictly_exceeds_paper_row
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.rsaLoop3_valid
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.rsaLoop3_steps
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop3Toff_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop3_rsa_residual_via_general
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.rsaLoop3_startup_cost
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.rsaLoop3_toff_pos
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.phaseup_agreement_does_not_generalise
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop4Toff_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop4_residual_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.loop4_in_paper_unit
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.unloop3Toff_rsa
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.unloop3_in_paper_unit
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.unloop3_residual_is_all_adds
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.Cost.four_validated_stage_totals
