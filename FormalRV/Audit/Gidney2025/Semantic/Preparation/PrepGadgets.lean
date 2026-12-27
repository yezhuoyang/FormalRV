import FormalRV.Arithmetic.Corpus.CorpusArithModularAdder
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Arithmetic.GateShift

/-!
# Lowering of the constant-preparation gadgets `prepConst` and `prepMaskedP`

This module lowers the two constant-preparation gadgets of `Gidney2025.prog` over `gGadgets`.
`g_prepConst_lower` shows that `prepConst` lowers to the `Gate` `prepareConstRead` and `g_prepMaskedP_lower`
that `prepMaskedP` lowers to `prepareMaskedConstRead`, at a symbolic width; `g_prepConst_lowerAt` and
`g_prepMaskedP_lowerAt` give the same at a base offset through `shiftGate`, and `g_prepConst_is_not_trivial`
and `g_prepMaskedP_is_not_trivial` are anti-vacuity checks. The explicit source rows of both gadgets are
proved in `HoarePrepContracts`; composition into the higher arithmetic callers is separate.

## Why the gadgets are lowered here

The two gadgets are the pieces between the adder lowerings of `MeasAdderShared` and `gLoop2Step`:

    addConstNoCarry(W, d, cb)      = prepConst(W, d)    ; gidneyAddNoCarry(W, cb) ; prepConst(W, d)
    conditionalAddPNC(W, f, p, cb) = prepMaskedP(W,p,f) ; gidneyAddNoCarry(W, cb) ; prepMaskedP(W,p,f)

They are the same circuits that `FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog` ships, modulo the
names:

    Gidney2025.prog     prepMaskedP(W, p, flag):   for 0 ≤ j < W: if (p >> j) % 2 = 1: CX(flag, 3*j)
    gidney_modadd.prog  maPrepMasked(bits,N,flag): for 0 ≤ k < bits: if (N >> k) % 2 = 1: CX(flag, 3*k)

so the `Gate`-level content (`prepareConstRead`, `prepareMaskedConstRead` and their `ascGate` identities) is
reused, not re-derived. The local part is the elaboration plumbing: the two artifacts differ in the loop
binder (`j` against `k`), which sits in the `VarEnv` the cell is elaborated under, so the cell lemmas of
`CorpusArithModularAdder` do not apply as stated.

Also `gGadgets` is not `maGadgets`: `elabAt` recurses with the whole gadget list and `List.find?` returns
the first match, so no lowering transfers for free between two parses. Every statement here is about
`gGadgets`, settled against `Gidney2025.prog`'s own parse.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

namespace FormalRV.Audit.Gidney2025.PrepGadgets

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Framework
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Arithmetic (shiftGate)
open FormalRV.QParamSpec.BasisRail (gateCom toBaseCom_unrollAsc_gate ascGate)
open FormalRV.QParamSpec.CorpusArithModularAdder
  (maPrepConstCellG maPrepMaskedCellG prepareConstRead_eq_ascGate
   prepareMaskedConstRead_eq_ascGate)
open FormalRV.Arithmetic (prepareConstRead prepareMaskedConstRead read_idx)

/-! ## §1 The cells

The binder is `"j"` here and `"k"` in `gidney_modadd.prog`; that name is what the cell is
elaborated under, so these are not `CorpusArithModularAdder`'s cell lemmas re-exported.  The
`Gate` each cell denotes is that file's (`maPrepConstCellG` / `maPrepMaskedCellG`) — the content
is shared, only the plumbing is not. -/

/-- `prepConst`'s loop body, as `Gidney2025.prog` parses it. -/
abbrev gpcBody (D : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit D) (GExpr.var "j"))
    (Circ.X (GExpr.mul (GExpr.lit 3) (GExpr.var "j"))) Circ.skip

/-- `prepMaskedP`'s loop body. -/
abbrev gpmBody (P flag : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit P) (GExpr.var "j"))
    (Circ.CX (GExpr.lit flag) (GExpr.mul (GExpr.lit 3) (GExpr.var "j"))) Circ.skip

theorem gpcCell_lower (dim D k F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 6) (("j", 0 + k) :: env) (gpcBody D)).toBaseCom [] dim venv 0
      = some (gateCom dim (maPrepConstCellG D k)) := by
  rw [Nat.zero_add]
  unfold maPrepConstCellG
  by_cases hbit : Nat.testBit D k
  · have hp : (GPred.testBit (GExpr.lit D) (GExpr.var "j")).eval (("j", k) :: env) [] = true :=
      hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit D) (GExpr.var "j")).eval (("j", k) :: env) [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem gpmCell_lower (dim P flag k F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 6) (("j", 0 + k) :: env) (gpmBody P flag)).toBaseCom [] dim venv 0
      = some (gateCom dim (maPrepMaskedCellG P flag k)) := by
  rw [Nat.zero_add]
  unfold maPrepMaskedCellG
  by_cases hbit : Nat.testBit P k
  · have hp : (GPred.testBit (GExpr.lit P) (GExpr.var "j")).eval (("j", k) :: env) [] = true :=
      hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    exact congrArg some (by simp only [Nat.zero_add]; rfl)
  · have hp : (GPred.testBit (GExpr.lit P) (GExpr.var "j")).eval (("j", k) :: env) [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-! ## §2 The two gadgets -/

/-- **`Gidney2025.prog`'s `prepConst` is `prepareConstRead`** — the same `Gate`
    `FormalRV/Arithmetic/ModularAdder/` proves about, at a symbolic width. -/
theorem g_prepConst_lower (dim W D F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 8) env
        (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (prepareConstRead W D)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt gGadgets [] (F + 6) (("j", 0 + k) :: env) (gpcBody D)) W).toBaseCom
        [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (maPrepConstCellG D)
        (fun k => gpcCell_lower dim D k F env venv) W,
      prepareConstRead_eq_ascGate D W]

/-- **And `prepMaskedP` is `prepareMaskedConstRead`.**  The flag-gated twin: at `flag = 0`
    the read band stays clean and the adder it conjugates adds zero. -/
theorem g_prepMaskedP_lower (dim W P flag F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 8) env
        (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (prepareMaskedConstRead W P flag)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt gGadgets [] (F + 6) (("j", 0 + k) :: env) (gpmBody P flag)) W).toBaseCom
        [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (maPrepMaskedCellG P flag)
        (fun k => gpmCell_lower dim P flag k F env venv) W,
      prepareMaskedConstRead_eq_ascGate P flag W]

/-! ## §3 The two preps, at a base

`gLoop2Step` writes both statements under `@ shift(dlogBase)`, so the preps are needed at an
offset.  `toBaseCom` emits `off + q`; `Arithmetic/GateShift`'s `shiftGate` writes `q + off`.  Same
number, different term — so the cell is stated in `toBaseCom`'s spelling and reconciled once, and
`ascGate_shiftGate` lifts that to the whole loop. -/

def prepCellAt (off D k : Nat) : Gate :=
  if D.testBit k then Gate.X (off + 3 * k) else Gate.I

def prepMaskedCellAt (off P flag k : Nat) : Gate :=
  if P.testBit k then Gate.CX (off + flag) (off + 3 * k) else Gate.I

theorem prepCellAt_eq_shift (off D k : Nat) :
    prepCellAt off D k = shiftGate off (maPrepConstCellG D k) := by
  unfold prepCellAt maPrepConstCellG
  by_cases h : D.testBit k
  · rw [ite_eq_left h, ite_eq_left h]
    show Gate.X (off + 3 * k) = Gate.X (read_idx k + off)
    rw [show read_idx k + off = off + 3 * k from by unfold read_idx; omega]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem prepMaskedCellAt_eq_shift (off P flag k : Nat) :
    prepMaskedCellAt off P flag k = shiftGate off (maPrepMaskedCellG P flag k) := by
  unfold prepMaskedCellAt maPrepMaskedCellG
  by_cases h : P.testBit k
  · rw [ite_eq_left h, ite_eq_left h]
    show Gate.CX (off + flag) (off + 3 * k) = Gate.CX (flag + off) (read_idx k + off)
    rw [show flag + off = off + flag from by omega,
        show read_idx k + off = off + 3 * k from by unfold read_idx; omega]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem ascGate_shiftGate (off : Nat) (gt : Nat → Gate) :
    ∀ n, ascGate (fun k => shiftGate off (gt k)) n = shiftGate off (ascGate gt n) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih => show Gate.seq _ _ = Gate.seq _ _; rw [ih]

theorem gpcCell_lowerAt (dim off D k F : Nat) (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 6) (("j", 0 + k) :: env) (gpcBody D)).toBaseCom aenv dim venv off
      = some (gateCom dim (prepCellAt off D k)) := by
  rw [Nat.zero_add]
  unfold prepCellAt
  by_cases hbit : Nat.testBit D k
  · have hp : (GPred.testBit (GExpr.lit D) (GExpr.var "j")).eval (("j", k) :: env) aenv = true :=
      hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.lit D) (GExpr.var "j")).eval (("j", k) :: env) aenv = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem gpmCell_lowerAt (dim off P flag k F : Nat) (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 6) (("j", 0 + k) :: env) (gpmBody P flag)).toBaseCom aenv dim venv off
      = some (gateCom dim (prepMaskedCellAt off P flag k)) := by
  rw [Nat.zero_add]
  unfold prepMaskedCellAt
  by_cases hbit : Nat.testBit P k
  · have hp : (GPred.testBit (GExpr.lit P) (GExpr.var "j")).eval (("j", k) :: env) aenv = true :=
      hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.lit P) (GExpr.var "j")).eval (("j", k) :: env) aenv = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- `prepConst` at an offset is the shifted `prepareConstRead`. -/
theorem g_prepConst_lowerAt (dim off W D F : Nat) (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 8) env
        (Circ.call "prepConst" [GExpr.lit W, GExpr.lit D] MapExpr.idM)).toBaseCom aenv dim venv off
      = some (gateCom dim (shiftGate off (prepareConstRead W D))) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt gGadgets aenv (F + 6) (("j", 0 + k) :: env) (gpcBody D)) W).toBaseCom
        aenv dim venv off = _
  rw [toBaseCom_unrollAsc_gate aenv venv off _ (prepCellAt off D)
        (fun k => gpcCell_lowerAt dim off D k F env venv aenv) W]
  congr 1
  rw [show prepCellAt off D = (fun k => shiftGate off (maPrepConstCellG D k)) from
        funext (fun k => prepCellAt_eq_shift off D k),
      ascGate_shiftGate off (maPrepConstCellG D) W, prepareConstRead_eq_ascGate D W]

/-- …and `prepMaskedP` at an offset is the shifted `prepareMaskedConstRead`. -/
theorem g_prepMaskedP_lowerAt (dim off W P flag F : Nat) (env venv : List (String × Nat))
    (aenv : ArrEnv := []) :
    (elabAt gGadgets aenv (F + 8) env
        (Circ.call "prepMaskedP" [GExpr.lit W, GExpr.lit P, GExpr.lit flag]
          MapExpr.idM)).toBaseCom aenv dim venv off
      = some (gateCom dim (shiftGate off (prepareMaskedConstRead W P flag))) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt gGadgets aenv (F + 6) (("j", 0 + k) :: env) (gpmBody P flag)) W).toBaseCom
        aenv dim venv off = _
  rw [toBaseCom_unrollAsc_gate aenv venv off _ (prepMaskedCellAt off P flag)
        (fun k => gpmCell_lowerAt dim off P flag k F env venv aenv) W]
  congr 1
  rw [show prepMaskedCellAt off P flag = (fun k => shiftGate off (maPrepMaskedCellG P flag k)) from
        funext (fun k => prepMaskedCellAt_eq_shift off P flag k),
      ascGate_shiftGate off (maPrepMaskedCellG P flag) W,
      prepareMaskedConstRead_eq_ascGate P flag W]

/-! ## §V Anti-vacuity

Both gadgets lower to `Circ.skip` when the constant is `0` — every bit clear, every cell an
`else`.  So a pin that happened to be taken at `d = 0` would be a true statement about the
identity.  These fix a constant with bits set. -/

theorem g_prepConst_is_not_trivial :
    elabAt gGadgets [] 10 [] (Circ.call "prepConst" [GExpr.lit 3, GExpr.lit 5] MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

theorem g_prepMaskedP_is_not_trivial :
    elabAt gGadgets [] 10 []
        (Circ.call "prepMaskedP" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 20] MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

end FormalRV.Audit.Gidney2025.PrepGadgets
