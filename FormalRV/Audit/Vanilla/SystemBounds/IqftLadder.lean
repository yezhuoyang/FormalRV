/-
  FormalRV.Audit.Vanilla.SystemBounds.IqftLadder
  ──────────────────────────────────────────────
  **★★★★★ §2 — THE IQFT LADDER IN CLOSED FORM: the one sub-expression of the parsed cost that
  `evalCeil`'s `Cost.scale` collapse CANNOT reach.**

  ## WHY THIS FILE EXISTS
  `SystemBounds/CostBounds.lean` brackets `CostExpr.eval` by `evalFloor ≤ eval ≤ evalCeil`, and the
  reason the ceiling is reachable at the papers' parameters at all is that it replaces an
  index-FREE loop body by `Cost.scale (hi − lo) body` instead of folding it `hi − lo` times.
  Exactly one loop in the parsed Vanilla-Shor cost expression defeats that collapse: the inverse
  QFT ladder of `gadget qftInv` (`50_Shor.prog:431-437`),

  ```
  for 0 ≤ i < n:          -- printed by the ceiling probe as  Σi∈[0,m)·(Σs∈[0,i)·crz(i-s) + lit)
    for 0 ≤ s < i:
      ctrl base+s: Rz(base+i, i-s)
    H(base+i)
  for 0 ≤ i < n // 2:
    swapW(base+i, base+n-1-i) @ id()
  ```

  whose inner bound AND whose rotation index both read the outer binder `i`.  Folding it is
  quadratic in `m`, and `m = 4096` at RSA-2048: the measured kernel cost of a monolithic `decide`
  on the ceiling is ≈ 9 h (1.32 s at m = 4, 55.6 s at m = 256 —
  `scratchpad/design/probes/judge-feas-evalceil-kernel{,-256}.out`, design §H R8).  This file
  replaces that fold by a closed form proved `∀ m` **by induction**, so a papers'-point pin costs a
  handful of multiplications instead of 4096²/2 leaf evaluations.

  ## WHAT IS PROVED
  * `iqft_ladder (m) : iqftFold m = iqftForm m` — the headline, ∀ m, kernel-checked.
    `iqftFold m` is the double fold `Σ i<m Σ s<i crzCost (i−s)` **written exactly as
    `CostExpr.eval` writes it** (inner fold seeded at `{}`, `Cost.add` accumulated on the left);
    `iqftForm m = { t := 2(m−1), rot := (m−1)(m−2), cliff := m(m−1) }`.
  * `iqftLadderExpr_eval` / `iqftLadderExpr_closed` — THE BRIDGE.  `iqftLadderExpr nE` is the
    `CostExpr` node the parse builds for that double loop, and its `CostExpr.eval` at ANY
    environment is `iqftFold` (hence `iqftForm`) of the loop bound.  This is the lemma a
    papers'-point pin (W3-T13) splices through `CostExpr.eval_congr`; without it `iqftFold` would
    be a hand-written twin rather than the parse's own sub-term.
  * `iqftGadgetExpr_eval` — the WHOLE `qftInv` cost node (ladder + the `n` Hadamards + the `n // 2`
    `swapW`s) equals the `.prog`'s OWN resource line
    `{ t := iqftT(n), rot := iqftRot(n), clifford := iqftCliff(n) }` (`50_Shor.prog:89-92`
    and `:444-451`), with `iqftTDef/iqftRotDef/iqftCliffDef/iqftCellsDef` transcribed from those
    four `define` lines.  That is the statement that ties the closed form to the artifact's text.

  ## ⚠ WHICH NODE OF `shCE` THIS MIRRORS (read this before consuming the file — W3-T13)
  `shCE = (Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC)).getD (.lit {})`.  The `qftInv`
  call is inlined by `pevalAt` at `n := m`, so the node is `iqftGadgetExpr (.var "m")`, i.e.

  ```
  .add (.sum "i" (.lit 0) (.var "m")
          (.add (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))
                (.lit { cliff := 1 })))                                  -- the H of each row
       (.sum "i" (.lit 0) (.div (.var "m") (.lit 2)) (.lit { cliff := 3 }))  -- the swapW tail
  ```

  up to the wire expressions `base+i` / `base+s`, which the cost walk discards (`Circ.costSymN`
  never reads a wire) — and up to ONE further inlining artefact, stated exactly in §4c: the swap
  tail's body is written above as the single literal `{ cliff := 3 }`, which is its VALUE, while
  `pevalAt` actually leaves the `add`-TREE of three `{ cliff := 1 }` literals that `gadget swapW`'s
  three `CX`s produce (`costSymN` refuses a `.call`, so the node exists only after inlining).
  §4c names that shape `swapCallExpr`, ships the whole node under it as `iqftGadgetExprInlined`,
  and proves it carries the SAME closed form — so a syntactic match in T13 may use either shape.
  This file does NOT import `SystemBounds/Parse.lean`: that module imports
  `CostBounds` (task W2-T11) and is being written in parallel, so the SYNTACTIC identification of
  this node inside `shCE` is stated here as a docstring and is discharged by T13, which owns both
  sides.  Everything below is proved `∀ nE : GExpr, ∀ env, ∀ aenv`, so no re-proof is needed once
  the node is located.

  ## ⚠ THE LEAF PRICES ARE `crzCost`'s, INCLUDING ITS FILED DEFECT
  `crzCost` (`QParam/GateLang.lean:1826`) charges TWO rotations for a term the lowering emits with
  THREE (`crzCost-undercounts-by-one-rotation`, filed 2026-08-20, deliberately NOT repaired).
  `50_Shor.prog:76-83` prices `iqftRot`/`iqftT` against `Circ.cost?`, not against the emission, for
  exactly that reason.  The closed form here inherits the same convention, and
  `iqftGadgetExpr_eval` is what makes that inheritance a theorem rather than a hope: if `crzCost`
  is ever repaired, THIS FILE GOES RED, and so must the three `.prog`s that moved together.

  ## WHAT IT READS
  * `FormalRV/Audit/Vanilla/SystemBounds/CostBounds.lean` — the ambient §0 idiom (per-field
    reasoning, never `Cost.add` in a `simp` set with `crzCost`).
  * `FormalRV/Shor/Program/CostSym.lean` — `CostExpr`, `CostExpr.eval` (:87), `Cost.scale` (:339).
  * `FormalRV/QParam/GateLang.lean` — `Cost` (:1691), `rzCost` (:1817), `crzCost` (:1826), `GExpr`.
  * `FormalRV/Audit/Vanilla/50_Shor.prog:89-92, 431-451` — the gadget and its four `define`s.

  ## HOW TO VERIFY IT
  ```
  LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.IqftLadder
  ```
  Every headline is followed by `#verify_clean` (only `propext`, `Classical.choice`, `Quot.sound`).
  No `sorry`, no `axiom`, no `native_decide`; no `#eval`/`#guard` is load-bearing.

  ⚠ `ring` is NOT available at this import depth (measured: `unknown tactic`), nor is
  `Nat.even_mul_succ_self`.  The quadratic algebra is done by `simp [Nat.add_mul, Nat.mul_add]`
  followed by `omega` (products of variables survive as atoms), and the parity of `n(n−1)` needed
  by `define iqftCells`'s `//` is proved here by induction (`two_dvd_mul_succ`).

  ## ⚠ ANTI-VACUITY — A MIS-STATED LADDER WOULD STILL BE A THEOREM
  `iqft_ladder` is an equation between two definitions written in this file; it would be equally
  provable of a WRONG closed form paired with a matching wrong fold.  What pins it to reality is
  that the fold is the parse's own (`iqftLadderExpr_eval`) and that the form reproduces the numbers
  an independent `#eval` probe printed.  §5 carries, KERNEL-CHECKED (not `#eval`):
  * `iqft_ladder_at_four` — `iqftFold 4 = { t := 6, cliff := 12, rot := 6 }`, the exact vector the
    bridge probe printed (`scratchpad/design/probes/artifact-first_bridge.out:20`);
  * `iqft_ladder_is_not_constant` — the ladder GROWS, so the form is not the trivial `{}`;
  * `iqft_ladder_grows_superlinearly` — and it grows QUADRATICALLY on `rot`, so a linear
    mis-statement would be red;
  * `crzCost_refuses_uniform_price` — the three `crzCost` arms are pairwise different, so the case
    split the induction performs is a real trichotomy and not one price widened over all indices;
  * `iqftLadderExpr_at_four` — the BRIDGE is inhabited at that same point.
  The two `#guard`s the task register names are under §6 and are COMPUTED, not verified.
-/
import FormalRV.Audit.Vanilla.SystemBounds.CostBounds

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.Shor.Program.GateLang

/-! ## §0. Cost record plumbing

Nothing here ever puts `Cost.add` and `crzCost` in one `simp` set (a measured non-terminating loop,
`scratchpad/design/probes/artifact-first_leaf_factor.out:75,78`, and a reproduced
`Possibly looping simp theorem: Cost.add.eq_1` on the first draft of this file): the field
projections plus `omega` do the arithmetic, exactly as `CostBounds.lean` §0 does. -/

/-- Two cost vectors agreeing field by field are equal. -/
private theorem costEq_of_fields {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

@[local simp] private theorem costAdd_t (a b : Cost) : (a + b).t = a.t + b.t := rfl
@[local simp] private theorem costAdd_toff (a b : Cost) : (a + b).toff = a.toff + b.toff := rfl
@[local simp] private theorem costAdd_cliff (a b : Cost) : (a + b).cliff = a.cliff + b.cliff := rfl
@[local simp] private theorem costAdd_rot (a b : Cost) : (a + b).rot = a.rot + b.rot := rfl
@[local simp] private theorem costAdd_meas (a b : Cost) : (a + b).meas = a.meas + b.meas := rfl

@[local simp] private theorem costScale_t (n : Nat) (c : Cost) :
    (Cost.scale n c).t = n * c.t := rfl
@[local simp] private theorem costScale_toff (n : Nat) (c : Cost) :
    (Cost.scale n c).toff = n * c.toff := rfl
@[local simp] private theorem costScale_cliff (n : Nat) (c : Cost) :
    (Cost.scale n c).cliff = n * c.cliff := rfl
@[local simp] private theorem costScale_rot (n : Nat) (c : Cost) :
    (Cost.scale n c).rot = n * c.rot := rfl
@[local simp] private theorem costScale_meas (n : Nat) (c : Cost) :
    (Cost.scale n c).meas = n * c.meas := rfl

/-- `CostExpr.eval` on `.add` — a `rfl` lemma, needed as a REWRITE because `simp [CostExpr.eval]`
    unfolds the `sum` arms too and destroys the shape the row lemmas match on. -/
private theorem costExpr_eval_add (a b : CostExpr) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.add a b).eval env aenv = a.eval env aenv + b.eval env aenv := rfl

/-- `CostExpr.eval` on `.lit`, same reason. -/
private theorem costExpr_eval_lit (c : Cost) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.lit c).eval env aenv = c := rfl

/-- `Cost.scale` peels one repetition.  Stated because a row of the ladder whose indices are all
    `≥ 2` is a constant-body fold, and `Cost.scale` is how `evalCeil` prices such a fold. -/
private theorem cost_scale_succ (n : Nat) (c : Cost) :
    Cost.scale (n + 1) c = Cost.scale n c + c := by
  refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;> simp [Nat.add_mul] <;> omega

/-- A left fold of `Cost.add` over `List.range n` whose body is CONSTANT on the range is
    `Cost.scale n` of that constant.  This is the row lemma: in `Σ s<i crzCost (i−s)` every term
    with `s < i − 1` has index `≥ 2`, and `crzCost` is constant there. -/
private theorem foldl_add_const_on_range (n : Nat) (f : Nat → Cost) (c : Cost)
    (hf : ∀ s, s < n → f s = c) :
    (List.range n).foldl (fun acc s => acc + f s) ({} : Cost) = Cost.scale n c := by
  induction n with
  | zero => refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;> simp
  | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      rw [ih (fun s hs => hf s (Nat.lt_succ_of_lt hs))]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hf k (Nat.lt_succ_self k), cost_scale_succ]

/-- Two pointwise-equal fold bodies fold to the same cost.  Used to move between the shape
    `CostExpr.eval` produces (the binder is `lo + k`) and the shape `iqftFold` is written in. -/
private theorem foldl_add_congr_pointwise (l : List Nat) (f g : Nat → Cost) (init : Cost)
    (h : ∀ k, f k = g k) :
    l.foldl (fun acc k => acc + f k) init = l.foldl (fun acc k => acc + g k) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, h a, ih]

/-- A fold whose body is `f k + c` splits into the fold of `f` plus `n` copies of `c`.  This is
    what separates the `qftInv` ladder from the one Hadamard per row. -/
private theorem foldl_add_split (n : Nat) (f : Nat → Cost) (c : Cost) :
    (List.range n).foldl (fun acc k => acc + (f k + c)) ({} : Cost)
      = (List.range n).foldl (fun acc k => acc + f k) ({} : Cost) + Cost.scale n c := by
  induction n with
  | zero => refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;> simp
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih, cost_scale_succ]
      refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

/-! ## §1. The leaf: `crzCost` by rotation index

`crzCost k = if k = 0 then {cliff := 3} else rzCost (k+1) + rzCost (k+1) + {cliff := 2}`
(`QParam/GateLang.lean:1826`), and `rzCost` classifies by index: `0 ↦ Z`, `1 ↦ S`, `2 ↦ T`,
`≥ 3 ↦ synthesis`.  So a singly-controlled rotation takes exactly THREE shapes, and the ladder's
index `i − s` with `s < i` is never `0` — the `{cliff := 3}` arm is unreachable inside the
ladder. -/

/-- `CZ` — the only all-Clifford arm.  (Unreachable from the ladder: `s < i ⇒ i − s ≥ 1`.) -/
theorem crzCost_zero : crzCost 0 = { cliff := 3 } := rfl

/-- `CS`: two `T`s (`rzCost 2` twice) and two Cliffords — the `t` diagonal of the ladder. -/
theorem crzCost_one : crzCost 1 = { t := 2, cliff := 2 } := rfl

/-- Every index `≥ 2`: two synthesised rotations and two Cliffords — the `rot` bulk. -/
theorem crzCost_two_add (k : Nat) : crzCost (k + 2) = { cliff := 2, rot := 2 } := rfl

/-! ## §2. The ladder, written as `CostExpr.eval` writes it -/

/-- One ROW of the ladder, at outer index `i`, folded over the first `n` inner indices:
    `Σ s<n crzCost (i − s)`.  Kept separate from `iqftLadderCell` because the induction that
    prices a row must vary `n` with `i` FIXED. -/
def iqftRowFold (i n : Nat) : Cost :=
  (List.range n).foldl (fun acc s => acc + crzCost (i - s)) {}

/-- The full row at outer index `i`: `Σ s<i crzCost (i − s)`.  This is exactly what
    `CostExpr.eval` returns for the INNER `sum` node of the `qftInv` ladder (`iqftInner_eval`). -/
def iqftLadderCell (i : Nat) : Cost := iqftRowFold i i

/-- **THE LADDER FOLD.**  `Σ i<m Σ s<i crzCost (i − s)`, with the inner fold seeded at `{}` and the
    outer accumulating on the left — the shape `CostExpr.eval` produces for
    `.sum "i" 0 m (.sum "s" 0 i (.crzAt (i − s)))` (`CostSym.lean:87-92`). -/
def iqftFold (m : Nat) : Cost :=
  (List.range m).foldl (fun acc i => acc + iqftLadderCell i) {}

/-- **THE CLOSED FORM.**  `t = 2(m−1)` is the `k = 1` diagonal (one `CS` per row `i ≥ 1`),
    `rot = (m−1)(m−2)` is the `k ≥ 2` bulk (two rotations per cell, `m(m−1)/2 − (m−1)` such cells),
    `cliff = m(m−1)` is two Cliffords per cell over all `m(m−1)/2` cells.  `toff` and `meas` are
    `0`: a controlled rotation is neither a Toffoli nor a measurement.

    `t` and `rot` are literally the `.prog`'s `iqftT(m)` and `iqftRot(m)` (`50_Shor.prog:91-92`),
    and `cliff` is the `2 * iqftCells(m)` summand of its `iqftCliff` (`:90`) — see §4b. -/
def iqftForm (m : Nat) : Cost :=
  { t := 2 * (m - 1), rot := (m - 1) * (m - 2), cliff := m * (m - 1) }

/-! ## §3. The induction -/

/-- The row at outer index `i = j + 1`, truncated BEFORE its last term, is a constant-body fold:
    every index `(j+1) − s` with `s < j` is `≥ 2`. -/
private theorem iqftRowFold_truncated (j : Nat) :
    iqftRowFold (j + 1) j = Cost.scale j { cliff := 2, rot := 2 } := by
  refine foldl_add_const_on_range j _ _ (fun s hs => ?_)
  obtain ⟨q, hq⟩ : ∃ q, j - s = q + 1 := ⟨j - s - 1, by omega⟩
  have hidx : j + 1 - s = q + 2 := by omega
  rw [hidx, crzCost_two_add]

/-- **THE ROW PRICE.**  Row `j + 1` costs one `CS` (the `k = 1` term, at `s = j`) plus `j` copies
    of the `k ≥ 2` price.  Row `0` is the empty fold. -/
private theorem iqftLadderCell_succ (j : Nat) :
    iqftLadderCell (j + 1) = { t := 2, cliff := 2 * (j + 1), rot := 2 * j } := by
  have hsplit : iqftRowFold (j + 1) (j + 1)
      = iqftRowFold (j + 1) j + crzCost (j + 1 - j) := by
    unfold iqftRowFold
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
  have hone : j + 1 - j = 1 := by omega
  unfold iqftLadderCell
  rw [hsplit, hone, crzCost_one, iqftRowFold_truncated]
  refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

/-- The ladder fold peels its last row. -/
private theorem iqftFold_succ (m : Nat) :
    iqftFold (m + 1) = iqftFold m + iqftLadderCell m := by
  unfold iqftFold
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The closed form on the SHIFTED index — stated at `j + 2` so that no `Nat` truncated
    subtraction appears anywhere in the induction.  `m − 1` and `m − 2` are exactly the two places
    where a careless induction silently proves the wrong statement at `m ∈ {0, 1}`. -/
private theorem iqftFold_shifted (j : Nat) :
    iqftFold (j + 2) = { t := 2 * (j + 1), cliff := (j + 2) * (j + 1), rot := (j + 1) * j } := by
  induction j with
  | zero => rfl
  | succ k ih =>
      have hstep : iqftFold (k + 1 + 2) = iqftFold (k + 2) + iqftLadderCell (k + 2) :=
        iqftFold_succ (k + 2)
      rw [hstep, ih, iqftLadderCell_succ (k + 1)]
      refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;>
        simp [Nat.add_mul, Nat.mul_add] <;> omega

/-- **★ THE HEADLINE — the IQFT ladder in closed form, for EVERY `m`.**

    `iqftFold` is the double fold the parsed cost expression performs (quadratic in `m`);
    `iqftForm` is three products.  This equation is what lets a papers'-point pin at `m = 4096` be
    a handful of multiplications rather than the ≈ 9 h kernel `decide` measured in design §H R8. -/
theorem iqft_ladder : ∀ m : Nat, iqftFold m = iqftForm m := by
  intro m
  match m with
  | 0 => rfl
  | 1 => rfl
  | (j + 2) =>
      have hone : j + 2 - 1 = j + 1 := by omega
      have htwo : j + 2 - 2 = j := by omega
      rw [iqftFold_shifted j]
      unfold iqftForm
      rw [hone, htwo]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder

/-! ## §4. THE BRIDGE — the fold is the PARSE's sub-expression, not a hand-written twin

`iqftLadderExpr nE` is the `CostExpr` node `Circ.costSym` builds for
`for 0 ≤ i < n: for 0 ≤ s < i: ctrl base+s: Rz(base+i, i-s)` (`50_Shor.prog:432-435`); the wire
expressions `base+s` / `base+i` are discarded by the cost walk, so the node depends on nothing but
the loop bound.  `iqftGadgetExpr` adds the two remaining pieces of `gadget qftInv`: the per-row `H`
(`{cliff := 1}`, `hCtrlCost 0`) and the `n // 2` `swapW` calls of the bit-reversal tail (three
`CX`s each, so `{cliff := 3}`). -/

/-- The parse's node for the bare ladder, at loop bound `nE`. -/
def iqftLadderExpr (nE : GExpr) : CostExpr :=
  .sum "i" (.lit 0) nE (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))

/-- The parse's node for the WHOLE `gadget qftInv` body: ladder + one `H` per row + the `n // 2`
    `swapW`s of the bit-reversal tail. -/
def iqftGadgetExpr (nE : GExpr) : CostExpr :=
  .add (.sum "i" (.lit 0) nE
          (.add (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))
                (.lit { cliff := 1 })))
       (.sum "i" (.lit 0) (.div nE (.lit 2)) (.lit { cliff := 3 }))

/-- The INNER `sum` node, evaluated one row at a time, IS `iqftLadderCell`.  (The environment
    lookups `"i"` and `"s"` resolve through the two `cons`es the two `sum`s push.) -/
private theorem iqftInner_eval (k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s")))).eval
        (("i", k) :: env) aenv
      = iqftLadderCell k := by
  unfold iqftLadderCell iqftRowFold
  show (List.range _).foldl _ ({} : Cost) = _
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, Nat.sub_zero, Nat.zero_add]
  refine foldl_add_congr_pointwise _ _ _ _ (fun s => ?_)
  rfl

/-- **★ THE BRIDGE.**  The parse's ladder node evaluates, at ANY environment, to `iqftFold` of the
    loop bound. -/
theorem iqftLadderExpr_eval (nE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (iqftLadderExpr nE).eval env aenv = iqftFold (nE.eval env aenv) := by
  unfold iqftLadderExpr iqftFold
  show (List.range (nE.eval env aenv - 0)).foldl _ ({} : Cost) = _
  simp only [Nat.sub_zero]
  refine foldl_add_congr_pointwise _ _ _ _ (fun k => ?_)
  have hbase : GExpr.eval env aenv (GExpr.lit 0) + k = k := Nat.zero_add k
  rw [hbase]
  exact iqftInner_eval k env aenv

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftLadderExpr_eval

/-- **★ THE SPLICE.**  The parse's ladder node in CLOSED FORM — `iqftLadderExpr_eval` composed
    with `iqft_ladder`.  This is the equation W3-T13 rewrites with, at `nE = .var "m"`. -/
theorem iqftLadderExpr_closed (nE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (iqftLadderExpr nE).eval env aenv = iqftForm (nE.eval env aenv) := by
  rw [iqftLadderExpr_eval, iqft_ladder]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftLadderExpr_closed

/-! ## §4b. The `.prog`'s own `define` lines, transcribed

`50_Shor.prog:89-92`:
```
define iqftCells(n) = (n * (n - 1)) // 2
define iqftCliff(n) = n + (2 * iqftCells(n)) + (3 * (n // 2))
define iqftRot(n)   = (n - 1) * (n - 2)
define iqftT(n)     = 2 * (n - 1)
```
These four ARE the artifact's own `resource` line for `spec qftInv` (`:444-451`).  Proving the
parse's cost node equal to them is what makes the closed form an obligation about the artifact
rather than about a Lean model of it. -/

/-- `.prog:89` — `iqftCells(n) = (n * (n - 1)) // 2`. -/
def iqftCellsDef (n : Nat) : Nat := (n * (n - 1)) / 2

/-- `.prog:90` — `iqftCliff(n) = n + 2·iqftCells(n) + 3·(n // 2)`. -/
def iqftCliffDef (n : Nat) : Nat := n + 2 * iqftCellsDef n + 3 * (n / 2)

/-- `.prog:91` — `iqftRot(n) = (n - 1) * (n - 2)`. -/
def iqftRotDef (n : Nat) : Nat := (n - 1) * (n - 2)

/-- `.prog:92` — `iqftT(n) = 2 * (n - 1)`. -/
def iqftTDef (n : Nat) : Nat := 2 * (n - 1)

/-- `k(k+1)` is even.  Proved here by induction: `Nat.even_mul_succ_self` is NOT in scope at this
    import depth (measured: `unknown constant`). -/
private theorem two_dvd_mul_succ (k : Nat) : 2 ∣ k * (k + 1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ p ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + (p + 1), ?_⟩
      have hexpand : (p + 1) * (p + 1 + 1) = p * (p + 1) + 2 * (p + 1) := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      rw [hexpand, hc]
      omega

/-- The `.prog`'s halved cell count doubles back EXACTLY: `n(n−1)` is even, so `define iqftCells`'s
    integer `//` loses nothing.  Without this the transcription would only give an inequality. -/
private theorem two_mul_iqftCellsDef (n : Nat) : 2 * iqftCellsDef n = n * (n - 1) := by
  unfold iqftCellsDef
  match n with
  | 0 => rfl
  | (k + 1) =>
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
      obtain ⟨c, hc⟩ : 2 ∣ (k + 1) * k := by rw [hcomm]; exact two_dvd_mul_succ k
      rw [hc]
      omega

/-- The whole `qftInv` fold — ladder rows each followed by one `H`, then the `n // 2` swaps —
    in the `.prog`'s own `define`s. -/
private theorem iqftGadgetFold (nv : Nat) :
    ((List.range nv).foldl (fun acc k => acc + (iqftLadderCell k + ({ cliff := 1 } : Cost)))
        ({} : Cost)) + Cost.scale (nv / 2) { cliff := 3 }
      = { t := iqftTDef nv, cliff := iqftCliffDef nv, rot := iqftRotDef nv } := by
  rw [foldl_add_split]
  have hfold : (List.range nv).foldl (fun acc k => acc + iqftLadderCell k) ({} : Cost)
      = iqftForm nv := iqft_ladder nv
  rw [hfold]
  have hcells : 2 * iqftCellsDef nv = nv * (nv - 1) := two_mul_iqftCellsDef nv
  refine costEq_of_fields ?_ ?_ ?_ ?_ ?_ <;>
    simp [iqftForm, iqftTDef, iqftRotDef, iqftCliffDef] <;> omega

/-- **★ THE ARTIFACT'S OWN NUMBERS.**  The whole `qftInv` cost node equals the `.prog`'s resource
    line, `define` for `define`, at EVERY loop bound and EVERY environment.  (`toff = 0` and
    `meas = 0` by omission — the `.prog` writes `toffoli: 0`, `meas: 0` on the same line.) -/
theorem iqftGadgetExpr_eval (nE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (iqftGadgetExpr nE).eval env aenv =
      { t := iqftTDef (nE.eval env aenv)
      , cliff := iqftCliffDef (nE.eval env aenv)
      , rot := iqftRotDef (nE.eval env aenv) } := by
  have hrows :
      (CostExpr.sum "i" (.lit 0) nE
        (.add (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))
              (.lit { cliff := 1 }))).eval env aenv
        = (List.range (nE.eval env aenv)).foldl
            (fun acc k => acc + (iqftLadderCell k + ({ cliff := 1 } : Cost))) ({} : Cost) := by
    show (List.range (nE.eval env aenv - 0)).foldl _ ({} : Cost) = _
    simp only [Nat.sub_zero]
    refine foldl_add_congr_pointwise _ _ _ _ (fun k => ?_)
    have hbase : GExpr.eval env aenv (GExpr.lit 0) + k = k := Nat.zero_add k
    rw [hbase, costExpr_eval_add, costExpr_eval_lit, iqftInner_eval k env aenv]
  have hswaps :
      (CostExpr.sum "i" (.lit 0) (.div nE (.lit 2)) (.lit { cliff := 3 })).eval env aenv
        = Cost.scale (nE.eval env aenv / 2) { cliff := 3 } := by
    show (List.range _).foldl _ ({} : Cost) = _
    simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]
    exact foldl_add_const_on_range _ _ _ (fun _ _ => rfl)
  show (CostExpr.eval env aenv _) + (CostExpr.eval env aenv _) = _
  rw [hrows, hswaps]
  exact iqftGadgetFold (nE.eval env aenv)

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftGadgetExpr_eval

/-! ## §4c. ⚠ WHAT `pevalAt` ACTUALLY LEAVES WHERE THE `swapW` CALL WAS

`iqftGadgetExpr` writes the bit-reversal tail's body as the single literal `{ cliff := 3 }`.  That
is the tail's VALUE, not its SYNTAX: `Circ.costSymN` refuses a `.call` outright
(`CostSym.lean:129`), so the node can only exist after `Circ.pevalAt` has inlined
`swapW(base+i, base+n-1-i) @ id()` into `gadget swapW`'s own body — three `CX`s composed by
right-nested `.seq` (`50_Shor.prog:453-456`), which `costSymN`'s `.seq` arm turns into an `add`-TREE
of three `{ cliff := 1 }` literals (`.embed` is transparent, so the `@ id()` placement leaves no
node at all).  A W3-T13 pass that matches the node SYNTACTICALLY must expect `swapCallExpr` below;
one that matches it under `CostExpr.eval` may use either, because they are equal there. -/

/-- The inlined `swapW` body: `CX ⨾ (CX ⨾ CX)`, right-nested exactly as the `.prog` writes it. -/
def swapCallExpr : CostExpr :=
  .add (.lit { cliff := 1 }) (.add (.lit { cliff := 1 }) (.lit { cliff := 1 }))

/-- The `qftInv` node as the INLINER leaves it — `iqftGadgetExpr` with the swap tail's body
    replaced by the three-literal tree. -/
def iqftGadgetExprInlined (nE : GExpr) : CostExpr :=
  .add (.sum "i" (.lit 0) nE
          (.add (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))
                (.lit { cliff := 1 })))
       (.sum "i" (.lit 0) (.div nE (.lit 2)) swapCallExpr)

/-- The three-literal tree and the single literal agree under `CostExpr.eval` — `1 + (1 + 1) = 3`
    in the `cliff` field and `0` everywhere else. -/
theorem swapCallExpr_eval (env : VarEnv) (aenv : ArrEnv) :
    swapCallExpr.eval env aenv = ({ cliff := 3 } : Cost) := rfl

/-- **★ THE INLINED NODE IS PRICED BY THE SAME CLOSED FORM.**  So the identification of the `qftInv`
    node inside `shCE` may be made against either shape. -/
theorem iqftGadgetExprInlined_eval (nE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (iqftGadgetExprInlined nE).eval env aenv =
      { t := iqftTDef (nE.eval env aenv)
      , cliff := iqftCliffDef (nE.eval env aenv)
      , rot := iqftRotDef (nE.eval env aenv) } := by
  have hbodies : (iqftGadgetExprInlined nE).eval env aenv = (iqftGadgetExpr nE).eval env aenv := by
    show (CostExpr.eval env aenv _) + (CostExpr.eval env aenv _)
        = (CostExpr.eval env aenv _) + (CostExpr.eval env aenv _)
    refine congrArg (fun c => _ + c) ?_
    show (List.range _).foldl _ ({} : Cost) = (List.range _).foldl _ ({} : Cost)
    exact foldl_add_congr_pointwise _ _ _ _ (fun _ => rfl)
  rw [hbodies, iqftGadgetExpr_eval]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftGadgetExprInlined_eval

/-! ## §5. ANTI-VACUITY CONTROLS — kernel-checked theorems, not `#eval` -/

/-- [CTRL] The ladder reproduces the vector an INDEPENDENT `#eval` probe printed at `m = 4`
    (`scratchpad/design/probes/artifact-first_bridge.out:20`:
    `{ t := 6, toff := 0, cliff := 12, rot := 6, meas := 0 }`).  If the closed form were
    mis-stated, this would be red. -/
theorem iqft_ladder_at_four : iqftFold 4 = { t := 6, cliff := 12, rot := 6 } := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder_at_four

/-- [CTRL] The ladder is NOT constant — a closed form equal to `{}` for every `m`, paired with a
    `{}`-valued fold, would satisfy `iqft_ladder` and mean nothing. -/
theorem iqft_ladder_is_not_constant : iqftFold 4 ≠ iqftFold 5 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder_is_not_constant

/-- [CTRL] The three `crzCost` arms are PAIRWISE DIFFERENT, so the case split the induction
    performs is a real trichotomy and not one price widened over all indices. -/
theorem crzCost_refuses_uniform_price :
    crzCost 0 ≠ crzCost 1 ∧ crzCost 1 ≠ crzCost 2 ∧ crzCost 0 ≠ crzCost 2 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.crzCost_refuses_uniform_price

/-- [CTRL] The closed form is STRICTLY quadratic on `rot`: doubling `m` more than doubles the
    ladder.  A linear (or constant) mis-statement would fail here. -/
theorem iqft_ladder_grows_superlinearly :
    2 * (iqftForm 8).rot < (iqftForm 16).rot := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder_grows_superlinearly

/-- [CTRL] The BRIDGE is inhabited: the parse-shaped node at bound `.var "m"`, under an environment
    binding `m ↦ 4`, really does evaluate to the probe's vector.  A bridge lemma that held only of
    an uninhabited node would pass `#verify_clean` and mean nothing. -/
theorem iqftLadderExpr_at_four :
    (iqftLadderExpr (.var "m")).eval [("m", 4)] [] = { t := 6, cliff := 12, rot := 6 } := by
  rw [iqftLadderExpr_eval]
  exact iqft_ladder_at_four

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftLadderExpr_at_four

/-- [CTRL] …and so is the gadget bridge: the whole `qftInv` node at `m ↦ 4` is
    `{ t := 6, cliff := 4 + 12 + 6 = 22, rot := 6 }` — ladder Cliffords `12`, four `H`s, two
    `swapW`s at three `CX` each.  This is `iqftCliff(4)` computed from the `.prog`'s own line. -/
theorem iqftGadgetExpr_at_four :
    (iqftGadgetExpr (.var "m")).eval [("m", 4)] [] = { t := 6, cliff := 22, rot := 6 } := by
  rw [iqftGadgetExpr_eval]
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftGadgetExpr_at_four

/-- [CTRL] The BRIDGE PROBE'S OWN TEXT and `iqftFold` are the same cost, kernel-checked at the one
    point the probe printed.  The two differ in where the INNER fold is seeded: the probe
    (`scratchpad/design/probes/artifact-first_bridge.lean` §4) threads the outer accumulator into
    it, while `CostExpr.eval` seeds every `sum` at `{}` and adds the result — so `iqftFold` is
    written the SECOND way, which is the shape the parse produces (`CostSym.lean:87-92`), and this
    control is what says the choice did not move the number. -/
theorem iqftFold_agrees_with_probe_shape_at_four :
    (List.range 4).foldl
        (fun acc i => (List.range i).foldl (fun a s => Cost.add a (crzCost (i - s))) acc) {}
      = iqftFold 4 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftFold_agrees_with_probe_shape_at_four

/-! ### COMPUTED, NOT VERIFIED

The two `#guard`s the task register names, plus three cross-checks.  A `#guard` is a build-time
evaluation, NOT a kernel-checked theorem — the verified statements are `iqft_ladder` (§3),
`iqftLadderExpr_eval` / `iqftGadgetExpr_eval` (§4) and the §5 controls. -/

#guard (List.range 20).all (fun m => iqftFold m == iqftForm m)
#guard iqftForm 4 = { t := 6, cliff := 12, rot := 6 }
#guard iqftFold 4 == ({ t := 6, cliff := 12, rot := 6 } : Cost)
#guard iqftCliffDef 4 == 4 + 12 + 6
#guard (iqftForm 4096).rot == 4095 * 4094

-- The probe's own fold text, on the whole range the task register names.
#guard (List.range 20).all (fun m =>
  (List.range m).foldl
      (fun acc i => (List.range i).foldl (fun a s => Cost.add a (crzCost (i - s))) acc) {}
    == iqftFold m)

end FormalRV.Audit.Vanilla.SystemBounds
