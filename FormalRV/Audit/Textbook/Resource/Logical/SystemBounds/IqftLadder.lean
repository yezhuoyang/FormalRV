import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.CostBounds

/-!
# The IQFT ladder's cost in closed form

`CostBounds` makes the ceiling reachable at the papers' parameters by replacing an index-free loop
body by `Cost.scale (hi − lo) body`. Exactly one loop in the parsed Vanilla-Shor cost expression
defeats that collapse: the inverse QFT ladder of `gadget qftInv` in `Shor.prog`, whose inner bound
and rotation index both read the outer binder `i`, so folding it is quadratic in `m` (`m = 4096` at
RSA-2048). This module replaces that fold by a closed form proved for all `m` by induction.
`iqft_ladder : iqftFold m = iqftForm m` is the headline, with `iqftFold m` the double fold
`Σ i<m Σ s<i crzCost (i−s)` written exactly as `CostExpr.eval` writes it and
`iqftForm m = { t := 2(m−1), rot := (m−1)(m−2), cliff := m(m−1) }`. `iqftLadderExpr_eval` /
`iqftLadderExpr_closed` are the bridge: the `CostExpr` node the parse builds for the double loop
evaluates to `iqftFold` of the loop bound at any environment. `iqftGadgetExpr_eval` shows that the
whole `qftInv` cost node (ladder, `n` Hadamards and `n // 2` `swapW`s) equals the `.prog`'s own
resource line `{ t := iqftT(n), rot := iqftRot(n), clifford := iqftCliff(n) }`, with the four
`define` lines transcribed in §4b.

## The loop

```
for 0 ≤ i < n:
  for 0 ≤ s < i:
    ctrl base+s: Rz(base+i, i-s)
  H(base+i)
for 0 ≤ i < n // 2:
  swapW(base+i, base+n-1-i) @ id()
```

## Which node of `shCE` this mirrors

`shCE = (Circ.costSym (Circ.pevalAt shGadgets [] [] 24 shProgC)).getD (.lit {})`. The `qftInv` call
is inlined by `pevalAt` at `n := m`, so the node is `iqftGadgetExpr (.var "m")`, up to the wire
expressions `base+i` / `base+s`, which the cost walk discards (`Circ.costSymN` never reads a wire),
and up to one inlining artefact: `pevalAt` leaves the swap tail's body as the `add`-tree of three
`{ cliff := 1 }` literals that `gadget swapW`'s three `CX`s produce, not the single literal
`{ cliff := 3 }`. §4c names that shape `swapCallExpr`, gives the whole node as
`iqftGadgetExprInlined` and proves it carries the same closed form. This module does not import
`Parse`; the syntactic identification of the node inside `shCE` is stated here in prose, and
everything below is proved for all `nE : GExpr`, `env` and `aenv`.

## Leaf prices

The leaf prices are `crzCost`'s, including its documented undercount: `crzCost` charges two
rotations for a term the lowering emits with three, and `Shor.prog` prices `iqftRot`/`iqftT` against
`Circ.cost?` for that reason. `iqftGadgetExpr_eval` makes the inheritance a theorem: if `crzCost`
changes, this module fails to build.

## Proof technique

`ring` is not available at this import depth, so the quadratic algebra is done by
`simp [Nat.add_mul, Nat.mul_add]` followed by `omega`, and the parity of `n(n−1)` needed by
`define iqftCells`'s `//` is proved by induction (`two_dvd_mul_succ`).

## Anti-vacuity (§5)

`iqft_ladder` would be equally provable of a wrong closed form paired with a matching wrong fold;
what pins it is that the fold is the parse's own (`iqftLadderExpr_eval`). §5 carries kernel-checked
controls: `iqft_ladder_at_four` (`iqftFold 4 = { t := 6, cliff := 12, rot := 6 }`),
`iqft_ladder_is_not_constant`, `iqft_ladder_grows_superlinearly` (quadratic growth on `rot`),
`crzCost_refuses_uniform_price` (the three `crzCost` arms differ pairwise) and
`iqftLadderExpr_at_four`. The `#guard`s under §6 are computed, not verified.
-/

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

/-- `CostExpr.eval` on `.add` — a `rfl` lemma, needed as a rewrite because `simp [CostExpr.eval]`
    unfolds the `sum` arms too and destroys the shape the row lemmas match on. -/
private theorem costExpr_eval_add (a b : CostExpr) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.add a b).eval env aenv = a.eval env aenv + b.eval env aenv := rfl

/-- `CostExpr.eval` on `.lit`, same reason. -/
private theorem costExpr_eval_lit (c : Cost) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.lit c).eval env aenv = c := rfl

/-- A left fold of `Cost.add` over `List.range n` whose body is constant on the range is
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
`≥ 3 ↦ synthesis`.  So a singly-controlled rotation takes exactly three shapes, and the ladder's
index `i − s` with `s < i` is never `0` — the `{cliff := 3}` arm is unreachable inside the
ladder. -/

/-- `CZ` — the only all-Clifford arm.  (Unreachable from the ladder: `s < i ⇒ i − s ≥ 1`.) -/
theorem crzCost_zero : crzCost 0 = { cliff := 3 } := rfl

-- `CS` (`crzCost_one`, now in `QParam/GateLang.lean`): two `T`s and two Cliffords — the `t`
-- diagonal of the ladder.

/-- Every index `≥ 2`: two synthesised rotations and two Cliffords — the `rot` bulk. -/
theorem crzCost_two_add (k : Nat) : crzCost (k + 2) = { cliff := 2, rot := 2 } := rfl

/-! ## §2. The ladder, written as `CostExpr.eval` writes it -/

/-- One row of the ladder, at outer index `i`, folded over the first `n` inner indices:
    `Σ s<n crzCost (i − s)`.  Kept separate from `iqftLadderCell` because the induction that
    prices a row must vary `n` with `i` fixed. -/
def iqftRowFold (i n : Nat) : Cost :=
  (List.range n).foldl (fun acc s => acc + crzCost (i - s)) {}

/-- The full row at outer index `i`: `Σ s<i crzCost (i − s)`.  This is exactly what
    `CostExpr.eval` returns for the inner `sum` node of the `qftInv` ladder (`iqftInner_eval`). -/
def iqftLadderCell (i : Nat) : Cost := iqftRowFold i i

/-- **The ladder fold.**  `Σ i<m Σ s<i crzCost (i − s)`, with the inner fold seeded at `{}` and the
    outer accumulating on the left — the shape `CostExpr.eval` produces for
    `.sum "i" 0 m (.sum "s" 0 i (.crzAt (i − s)))` (`CostExpr.eval` in
    `FormalRV/Shor/Program/CostSym.lean`). -/
def iqftFold (m : Nat) : Cost :=
  (List.range m).foldl (fun acc i => acc + iqftLadderCell i) {}

/-- **The closed form.**  `t = 2(m−1)` is the `k = 1` diagonal (one `CS` per row `i ≥ 1`),
    `rot = (m−1)(m−2)` is the `k ≥ 2` bulk (two rotations per cell, `m(m−1)/2 − (m−1)` such cells),
    `cliff = m(m−1)` is two Cliffords per cell over all `m(m−1)/2` cells.  `toff` and `meas` are
    `0`: a controlled rotation is neither a Toffoli nor a measurement.

    `t` and `rot` are literally the `.prog`'s `iqftT(m)` and `iqftRot(m)` (`Shor.prog:91-92`),
    and `cliff` is the `2 * iqftCells(m)` summand of its `iqftCliff` (`:90`) — see §4b. -/
def iqftForm (m : Nat) : Cost :=
  { t := 2 * (m - 1), rot := (m - 1) * (m - 2), cliff := m * (m - 1) }

/-! ## §3. The induction -/

/-- The row at outer index `i = j + 1`, truncated before its last term, is a constant-body fold:
    every index `(j+1) − s` with `s < j` is `≥ 2`. -/
private theorem iqftRowFold_truncated (j : Nat) :
    iqftRowFold (j + 1) j = Cost.scale j { cliff := 2, rot := 2 } := by
  refine foldl_add_const_on_range j _ _ (fun s hs => ?_)
  obtain ⟨q, hq⟩ : ∃ q, j - s = q + 1 := ⟨j - s - 1, by omega⟩
  have hidx : j + 1 - s = q + 2 := by omega
  rw [hidx, crzCost_two_add]

/-- **The row price.**  Row `j + 1` costs one `CS` (the `k = 1` term, at `s = j`) plus `j` copies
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

/-- The closed form on the shifted index — stated at `j + 2` so that no `Nat` truncated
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

/-- **The headline — the IQFT ladder in closed form, for every `m`.**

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

/-! ## §4. The bridge — the fold is the PARSE's sub-expression, not a hand-written twin

`iqftLadderExpr nE` is the `CostExpr` node `Circ.costSym` builds for
`for 0 ≤ i < n: for 0 ≤ s < i: ctrl base+s: Rz(base+i, i-s)` (`Shor.prog:432-435`); the wire
expressions `base+s` / `base+i` are discarded by the cost walk, so the node depends on nothing but
the loop bound.  `iqftGadgetExpr` adds the two remaining pieces of `gadget qftInv`: the per-row `H`
(`{cliff := 1}`, `hCtrlCost 0`) and the `n // 2` `swapW` calls of the bit-reversal tail (three
`CX`s each, so `{cliff := 3}`). -/

/-- The parse's node for the bare ladder, at loop bound `nE`. -/
def iqftLadderExpr (nE : GExpr) : CostExpr :=
  .sum "i" (.lit 0) nE (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))

/-- The parse's node for the whole `gadget qftInv` body: ladder + one `H` per row + the `n // 2`
    `swapW`s of the bit-reversal tail. -/
def iqftGadgetExpr (nE : GExpr) : CostExpr :=
  .add (.sum "i" (.lit 0) nE
          (.add (.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s"))))
                (.lit { cliff := 1 })))
       (.sum "i" (.lit 0) (.div nE (.lit 2)) (.lit { cliff := 3 }))

/-- The inner `sum` node, evaluated one row at a time, is `iqftLadderCell`.  (The environment
    lookups `"i"` and `"s"` resolve through the two `cons`es the two `sum`s push.) -/
private theorem iqftInner_eval (k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.sum "s" (.lit 0) (.var "i") (.crzAt (.sub (.var "i") (.var "s")))).eval
        (("i", k) :: env) aenv
      = iqftLadderCell k := by
  unfold iqftLadderCell iqftRowFold
  show (List.range _).foldl _ ({} : Cost) = _
  simp only [nexpr_eval, List.find?, Nat.sub_zero, Nat.zero_add]
  refine foldl_add_congr_pointwise _ _ _ _ (fun s => ?_)
  rfl

/-- **The bridge.**  The parse's ladder node evaluates, at any environment, to `iqftFold` of the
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

/-- **The splice.**  The parse's ladder node in closed form — `iqftLadderExpr_eval` composed
    with `iqft_ladder`.  This is the equation W3-T13 rewrites with, at `nE = .var "m"`. -/
theorem iqftLadderExpr_closed (nE : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (iqftLadderExpr nE).eval env aenv = iqftForm (nE.eval env aenv) := by
  rw [iqftLadderExpr_eval, iqft_ladder]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftLadderExpr_closed

/-! ## §4b. The `.prog`'s own `define` lines, transcribed

`Shor.prog:89-92`:
```
define iqftCells(n) = (n * (n - 1)) // 2
define iqftCliff(n) = n + (2 * iqftCells(n)) + (3 * (n // 2))
define iqftRot(n)   = (n - 1) * (n - 2)
define iqftT(n)     = 2 * (n - 1)
```
These four are the artifact's own `resource` line for `spec qftInv` (`:444-451`).  Proving the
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

/-- `k(k+1)` is even.  Proved here by induction: `Nat.even_mul_succ_self` is not in scope at this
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

/-- The `.prog`'s halved cell count doubles back exactly: `n(n−1)` is even, so `define iqftCells`'s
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

/-- **The artifact's own numbers.**  The whole `qftInv` cost node equals the `.prog`'s resource
    line, `define` for `define`, at every loop bound and every environment.  (`toff = 0` and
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
    simp only [nexpr_eval, Nat.sub_zero]
    exact foldl_add_const_on_range _ _ _ (fun _ _ => rfl)
  show (CostExpr.eval env aenv _) + (CostExpr.eval env aenv _) = _
  rw [hrows, hswaps]
  exact iqftGadgetFold (nE.eval env aenv)

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftGadgetExpr_eval

/-! ## §4c. What `pevalAt` actually leaves where the `swapW` call was

`iqftGadgetExpr` writes the bit-reversal tail's body as the single literal `{ cliff := 3 }`.  That
is the tail's value, not its syntax: `Circ.costSymN` refuses a `.call` outright
(`Circ.costSymN` in `FormalRV/Shor/Program/CostSym.lean`), so the node can only exist after
`Circ.pevalAt` has inlined `swapW(base+i, base+n-1-i) @ id()` into `gadget swapW`'s own body — three
`CX`s composed by right-nested `.seq` (`Shor.prog:453-456`), which `costSymN`'s `.seq` arm turns
into an `add`-tree of three `{ cliff := 1 }` literals (`.embed` is transparent, so the `@ id()`
placement leaves no node at all).  A W3-T13 pass that matches the node syntactically must expect
`swapCallExpr` below; one that matches it under `CostExpr.eval` may use either, because they are
equal there. -/

/-- The inlined `swapW` body: `CX ⨾ (CX ⨾ CX)`, right-nested exactly as the `.prog` writes it. -/
def swapCallExpr : CostExpr :=
  .add (.lit { cliff := 1 }) (.add (.lit { cliff := 1 }) (.lit { cliff := 1 }))

/-- The `qftInv` node as the inliner leaves it — `iqftGadgetExpr` with the swap tail's body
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

/-- **The inlined node is priced by the same closed form.**  So the identification of the `qftInv`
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

/-! ## §5. Anti-vacuity controls — kernel-checked theorems, not `#eval` -/

/-- [CTRL] The ladder reproduces the vector an independent `#eval` probe printed at `m = 4`
    (`scratchpad/design/probes/artifact-first_bridge.out:20`:
    `{ t := 6, toff := 0, cliff := 12, rot := 6, meas := 0 }`).  If the closed form were
    mis-stated, this would be red. -/
theorem iqft_ladder_at_four : iqftFold 4 = { t := 6, cliff := 12, rot := 6 } := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder_at_four

/-- [CTRL] The ladder is not constant — a closed form equal to `{}` for every `m`, paired with a
    `{}`-valued fold, would satisfy `iqft_ladder` and mean nothing. -/
theorem iqft_ladder_is_not_constant : iqftFold 4 ≠ iqftFold 5 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder_is_not_constant

/-- [CTRL] The three `crzCost` arms are pairwise different, so the case split the induction
    performs is a real trichotomy and not one price widened over all indices. -/
theorem crzCost_refuses_uniform_price :
    crzCost 0 ≠ crzCost 1 ∧ crzCost 1 ≠ crzCost 2 ∧ crzCost 0 ≠ crzCost 2 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.crzCost_refuses_uniform_price

/-- [CTRL] The closed form is strictly quadratic on `rot`: doubling `m` more than doubles the
    ladder.  A linear (or constant) mis-statement would fail here. -/
theorem iqft_ladder_grows_superlinearly :
    2 * (iqftForm 8).rot < (iqftForm 16).rot := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqft_ladder_grows_superlinearly

/-- [CTRL] The bridge is inhabited: the parse-shaped node at bound `.var "m"`, under an environment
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

/-- [CTRL] The bridge probe's own text and `iqftFold` are the same cost, kernel-checked at the one
    point the probe printed.  The two differ in where the inner fold is seeded: the probe threads
    the outer accumulator into it, while `CostExpr.eval` seeds every `sum` at `{}` and adds the
    result — so `iqftFold` is written the second way, which is the shape the parse produces
    (`CostExpr.eval` in `FormalRV/Shor/Program/CostSym.lean`), and this control is what says the
    choice did not move the number. -/
theorem iqftFold_agrees_with_probe_shape_at_four :
    (List.range 4).foldl
        (fun acc i => (List.range i).foldl (fun a s => Cost.add a (crzCost (i - s))) acc) {}
      = iqftFold 4 := by decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.iqftFold_agrees_with_probe_shape_at_four

/-! ### Computed, not verified

The two `#guard`s the task register names, plus three cross-checks.  A `#guard` is a build-time
evaluation, not a kernel-checked theorem — the verified statements are `iqft_ladder` (§3),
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
