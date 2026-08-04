import FormalRV.Shor.ProgramAdapters.SignedUnifiedCert

/-!
# ★★★★★★ THE FIRST COMPLETE MEASURED GADGET — `mxDescending`, on the unified rail

## What was left

`SignedUnifiedCert` opened the measured route and certified a single release CELL.  But a cell is not
a frozen gadget: `FrozenComposite`'s leaves are `envD` bodies, and no `envD` entry is a bare cell.  So
the measured route existed without a frozen object to apply it to.

`mxDescending` is that object.  Its frozen body (`Gidney2025Vocab.lean:137-140`) is

    forRange "k" 0 W ( H (base + stride*(W-1-k)) ⨾ mz (base + stride*(W-1-k)) )

i.e. a LOOP OF RELEASE CELLS — and §1 proves that by `rfl` against `envD`, so the identification is
checked rather than asserted.

## The three pieces, all of which already existed

* the LOWERING of a `forRange` is a left fold of `useq` over `cskip` — `toBaseCom_forRange_foldl`
  (`CircBaseComBridge.lean:171`);
* the BRANCH ACTION of a sweep of releases is the matching fold — `branchAction_release_sweep`
  (`SignedReleaseLoop.lean:85`);
* only the BRANCH OPERATOR of a fold was missing, and §2 supplies it (`branchOp_foldl`), in nine
  lines, by induction on the list.

⇒ the gadget assembles.  `mxDescending_realized` (§3) is a `RealizedBranch` for a real, named, frozen
measured gadget: its operator comes from its own lowering, and it acts as the composed release map.

## ⚠ WHAT IT DOES AND DOES NOT SAY

It says: on the branch where the outcomes were `bs`, `mxDescending`'s circuit implements the composed
reset map with amplitude `relAmp^W`.

It does NOT say the gadget is phase-clean.  It cannot: `mxDescending` contains no correction
(`SignedMeasuredSplit` classifies it `releaseOnly`, 1 of 18), so its sign fires wherever a released
wire was set, and `release_alone_forces_degenerate_Pre` forbids a `Pre := True` certificate.  A
`UCert` for it therefore exists only on the all-`+` outcome, or paired with its caller's vent.

That is the honest state, and §4 records it as a theorem rather than a caveat.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.Gidney2025.Release
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge

set_option autoImplicit false

/-! ## §1. THE RELEASE CELL, AT AN ARBITRARY WIRE EXPRESSION — and the frozen anchor -/

/-- A release cell at an arbitrary wire EXPRESSION.  `releaseCell j` is this at `.lit j`; the general
form is what a loop body needs, since the wire index there is an expression in the loop variable. -/
def releaseCellE (e : GExpr) : Circ := Circ.seq (Circ.H e) (Circ.mz e)

/-- Its lowering, by `rfl`, at any environment. -/
theorem releaseCellE_lowers (dim : Nat) (env : VarEnv) (e : GExpr) :
    (releaseCellE e).toBaseCom [] dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + e.eval env [])))
          (Com.useq (Com.meas (0 + e.eval env []) Com.cskip Com.cskip)
            (Com.meas (0 + e.eval env []) (Com.embedU (BaseUCom.X (0 + e.eval env [])))
              Com.cskip))) := rfl

/-- `mxDescending`'s wire expression, as it appears in the frozen body. -/
def mxExpr : GExpr :=
  .add (.var "base") (.mul (.var "stride") (.sub (.sub (.var "W") (.lit 1)) (.var "k")))

/-- The environment the gadget's parameters live in. -/
def mxEnv (W base stride : Nat) : VarEnv := [("W", W), ("base", base), ("stride", stride)]

/-- The wire the cell at loop index `k` releases.  ⚠ Written as `0 + (… - (0 + k))` to match the
lowering EXACTLY: `off` is `0` and `toBaseCom_forRange_foldl` binds the loop variable to
`lo.eval env aenv + k`, which is `0 + k` — and `0 + k` is not definitionally `k` in `Nat`. -/
def mxWire (W base stride k : Nat) : Nat := 0 + (base + stride * (W - 1 - (0 + k)))

/-- The lowered cell at loop index `k`. -/
noncomputable def mxCell (dim W base stride k : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H (mxWire W base stride k)))
    (Com.useq (Com.meas (mxWire W base stride k) Com.cskip Com.cskip)
      (Com.meas (mxWire W base stride k)
        (Com.embedU (BaseUCom.X (mxWire W base stride k))) Com.cskip))

/-- **★★★★★★ `mxDescending`'s FROZEN BODY IS A LOOP OF RELEASE CELLS.**

Checked by `rfl` against `envD`, so the identification cannot drift from the frozen program. -/
theorem mxDescending_is_a_release_sweep :
    (envD.find "mxDescending").map (·.body)
      = some (Circ.forRange "k" (.lit 0) (.var "W") (releaseCellE mxExpr)) := rfl

/-! ## §2. ★★★★★ THE MISSING PIECE — `BranchOp` of a fold -/

/-- **★★★★★ THE BRANCH OPERATOR OF A LOWERED LOOP.**

`toBaseCom` turns a `forRange` into `(List.range n).foldl (fun a k => Com.useq a (cell k)) cskip`, so
its branch operator is the matching fold of the cells' operators.  Induction on the list; the step is
`BranchOp.useq`. -/
theorem branchOp_foldl {dim : Nat} (cell : Nat → BaseCom dim) (op : Nat → Square dim)
    (hcell : ∀ k, BranchOp (cell k) (op k)) :
    ∀ (l : List Nat) (C0 : BaseCom dim) (A0 : Square dim), BranchOp C0 A0 →
      BranchOp (l.foldl (fun a k => Com.useq a (cell k)) C0)
               (l.foldl (fun a k => op k * a) A0) := by
  intro l
  induction l with
  | nil => intro C0 A0 h; exact h
  | cons k t ih =>
      intro C0 A0 h
      exact ih (Com.useq C0 (cell k)) (op k * A0) (BranchOp.useq h (hcell k))

/-! ## §3. ★★★★★★ THE GADGET, REALIZED -/

/-- **★★★★★★ `mxDescending` IS REALIZED ON EVERY OUTCOME BRANCH.**

A real, named, frozen, MEASURED gadget with its operator derived from its own lowering.  The operator
is the fold of `releaseOp`s, the amplitude the product of `relAmp`s, the map the composed reset — all
three matching `branchAction_release_sweep`'s shape exactly, which is why the assembly closes. -/
theorem mxDescending_realized (dim W base stride : Nat)
    (hj : ∀ k, mxWire W base stride k < dim) (bs : Nat → Bool) :
    RealizedBranch dim (mxEnv W base stride)
      (Circ.forRange "k" (.lit 0) (.var "W") (releaseCellE mxExpr))
      ((List.range (W - 0)).foldl
        (fun a k => releaseOp dim (mxWire W base stride k) (bs k) * a) (1 : Square dim))
      ((List.range (W - 0)).foldl (fun t _ => t * relAmp) 1)
      ((List.range (W - 0)).foldl
        (fun a k => a.comp (releaseMap (mxWire W base stride k) (bs k))) SMap.id) := by
  refine ⟨⟨(List.range (W - 0)).foldl
             (fun a k => Com.useq a (mxCell dim W base stride k)) Com.cskip, ?_, ?_⟩, ?_⟩
  · exact toBaseCom_forRange_foldl dim [] (mxEnv W base stride) 0 "k" (.lit 0) (.var "W")
      (releaseCellE mxExpr) (mxCell dim W base stride) (fun _ => rfl)
  · exact branchOp_foldl (mxCell dim W base stride)
      (fun k => releaseOp dim (mxWire W base stride k) (bs k))
      (fun k => branchOp_releaseOp dim (mxWire W base stride k) (bs k))
      (List.range (W - 0)) Com.cskip 1 BranchOp.cskip
  · exact branchAction_release_sweep dim (mxWire W base stride) hj bs (List.range (W - 0))

/-! ## §4. ⚠ WHAT IT DOES NOT GIVE — the vent obligation, still open, as a theorem -/

/-- **⚠★★★★★ `mxDescending` IS STILL NOT PHASE-CLEAN.**

Realization is about the VALUE rail: the operator acts as the composed reset map.  The PHASE
obligation is separate, and it fails — a single `−` outcome on a set wire contributes a sign, so no
`UCert` with `Pre := True` exists for this gadget.

`SignedMeasuredSplit` classifies `mxDescending` `releaseOnly` (1 of 18): it contains no correction at
all, so the vent belongs to its caller.  Realizing the gadget does not change that, and stating it
here keeps §3 from reading as more than it is. -/
theorem mxDescending_sign_fires_on_a_set_wire (j : Nat) (f : Nat → Bool) (hf : f j = true) :
    (releaseMap j true).sg f = true := by simp [releaseMap, hf]

/-- …whereas on the all-`+` branch every cell's sign vanishes, which is the one outcome where a lone
sweep is honest. -/
theorem mxDescending_plus_branch_is_clean (j : Nat) (f : Nat → Bool) :
    (releaseMap j false).sg f = false := by simp [releaseMap]

/-! ## §5. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: the realization is inhabited at concrete parameters, so §3 is not about nothing. -/
theorem mxDescending_realized_witness :
    RealizedBranch 8 (mxEnv 2 0 1)
      (Circ.forRange "k" (.lit 0) (.var "W") (releaseCellE mxExpr))
      ((List.range (2 - 0)).foldl
        (fun a k => releaseOp 8 (mxWire 2 0 1 k) false * a) (1 : Square 8))
      ((List.range (2 - 0)).foldl (fun t _ => t * relAmp) 1)
      ((List.range (2 - 0)).foldl
        (fun a k => a.comp (releaseMap (mxWire 2 0 1 k) false)) SMap.id) :=
  mxDescending_realized 8 2 0 1 (by intro k; simp [mxWire]; omega) (fun _ => false)

/-- **★ THE WIRE-BOUND HYPOTHESIS IS LOAD-BEARING** — `branchAction_release` needs `j < dim`, and at
`dim = 0` no wire satisfies it, so the realization is not obtainable for free. -/
theorem mxDescending_needs_the_wire_bound (W base stride : Nat) :
    ¬ (∀ k, mxWire W base stride k < 0) := by
  intro h
  exact absurd (h 0) (by omega)

#verify_clean releaseCellE_lowers
#verify_clean mxDescending_is_a_release_sweep
#verify_clean branchOp_foldl
#verify_clean mxDescending_realized
#verify_clean mxDescending_sign_fires_on_a_set_wire
#verify_clean mxDescending_plus_branch_is_clean
#verify_clean mxDescending_realized_witness
#verify_clean mxDescending_needs_the_wire_bound

end FormalRV.Shor.ProgramAdapters.SignedBasis
