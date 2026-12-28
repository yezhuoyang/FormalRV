import FormalRV.Arithmetic.Corpus.CorpusArithGidney.CarryAndCost

/-!
# Gidney ripple-carry adder gadgets of `gidney.prog` bound to Lean

This module binds `FormalRV/Arithmetic/RippleCarryAdder/gidney.prog`, 15 gadgets on the stride-3
`read_idx`/`target_idx`/`carry_idx` layout (pinned by `gidGadgets_count`), through `gidGadgets`,
`gidDefs` and `qparmspec_def` constants such as `gidFinalCxReq` and `gidAdderReq`. The rows
`gidFinalCxCascade` and `gidAdder` are proved through `BasisRail`'s `specTriple_of_gate_transplant`,
quoting `gidney_final_cx_cascade_applyNat` and `gidney_adder_correct_full` rather than re-deriving
them, and `gidFinalCx_meets_its_spec` and `gidAdder_meets_its_spec` apply them to the parsed
circuit. It bridges the `.prog` define `gCarry` to the library `Adder.carry` (`gCarry_value_gen`,
`carryAtN_eq_adder_carry`) and lowers the forward and patched reverse cascades to
`ascGate`/`downGate` terms (`gidForwardFull_lower_G`, `gidForwardFullRevPatched_lower_G`); the
library cascades with a special case at width 1 differ from that uniform fold by one `Gate.I`, so
they are bridged at the `applyNat` level. It also discharges the resource column of
`gidFinalCxCascade` and of seven leaf gadgets (`gidFinalCx_specCostOK`, `gfirst_specCostOK`, ...),
with `gidLastRevPatched` stated at `i = m+1` because its `if i ≠ 0` guard drops a CX at `i = 0`.

The companion `CorpusArithCuccaro` binds the stride-2 Cuccaro family through the same rule.

## Cascade shapes

`gidney_final_cx_cascade` has the uniform recursion `| 0 => I | n+1 => seq (cascade n) (cell n)`,
which is exactly the fold `toBaseCom_unrollAsc` produces, so its shape bridge is an induction whose
step is `rfl`. The cascades of `RippleCarryAdderDef.lean` are not uniform:
`gidney_adder_forward_with_propagation` is `| 0 => I | 1 => first | n+2 => seq (prop _) (interior _)`,
and the special case at `1` costs one `Gate.I` against the fold. Since
`gateCom dim Gate.I = Com.cskip` and `Com.useq Com.cskip x` is not `x` as a term, those cascades
cannot be pinned by a `gateCom` equality and are bridged at the `applyNat` level, where the `I`
vanishes.

## Rebuilding

`gidney.prog` is not a Lean dependency: editing it does not invalidate this module's olean, and
`touch` does not help because lake hashes content. After editing the `.prog`, change this file, or
the constants keep the old parse.

`CorpusArithGidney.CarryAndCost` holds the first part of this development.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithGidney

open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParamSpec.BasisRail
open FormalRV.Arithmetic.Corpus
open FormalRV.Arithmetic

/-! ## §6 The per-bit cells, as `Gate`s that match the parse

Each cell below is the right-nested gate the `.prog` body parses to.  The library
`gidney_adder_bit_step_faithful_*` are the same gates left-nested (§2b), so the two are
interchangeable under `applyNat` and not under `gateCom` — which is exactly why the parse-side
gate is defined here rather than the library one being quoted directly.

`gidIntG i` uses `3*i - 1` where the library uses `carry_idx (i-1)`.  At `i ≥ 1` these are the
same wire.  At `i = 0` they are not: ℕ-monus sends the library to `carry_idx 0 = 2` and the parse to
`0`.  The cell family is therefore only claimed at `i ≥ 1`, which is where `gidForwardProp` calls
it — and it is the same `i = 0` truncation that made `gidLast` emit `CX(q,q)` before its guard. -/

def gidFirstG : Gate :=
  Gate.seq (Gate.CCX 0 1 2) (Gate.seq (Gate.CX 2 3) (Gate.CX 2 4))

def gidIntG (i : Nat) : Gate :=
  Gate.seq (Gate.CCX (3*i) (3*i+1) (3*i+2))
    (Gate.seq (Gate.CX (3*i-1) (3*i+2))
      (Gate.seq (Gate.CX (3*i+2) (3*i+3)) (Gate.CX (3*i+2) (3*i+4))))

/-- the parse-side first cell has the library's action — `rfl`, by §2b. -/
theorem gidFirstG_applyNat (f : BasisFn) :
    Gate.applyNat gidFirstG f = Gate.applyNat gidney_adder_bit_step_faithful_first f := rfl

/-- …and so does the interior cell, at every `i ≥ 1`. -/
theorem gidIntG_applyNat (J : Nat) (f : BasisFn) :
    Gate.applyNat (gidIntG (J+1)) f
      = Gate.applyNat (gidney_adder_bit_step_faithful_interior (J+1)) f := by
  show Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+4))
        (Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+3))
          (Gate.applyNat (Gate.CX (3*(J+1)-1) (3*(J+1)+2))
            (Gate.applyNat (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2)) f))) = _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  rw [h]
  rfl

/-! ### the cell of `gidForwardProp`, by cases on the trip

`if i ≠ 0` cannot be resolved at a symbolic `i`, but inside `unrollAsc` the index is a bound `k`,
so a single `cases k` makes both branches `rfl`, as in `gidneyForwardProp_lower` of
`Examples/MeasAdder/Proof/ForwardRows.lean`. -/

def gidPropCellG : Nat → Gate
  | 0     => gidFirstG
  | J + 1 => gidIntG (J+1)

abbrev fpBody : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "i"))
    (Circ.call "gidInterior" [GExpr.var "i"] MapExpr.idM)
    (Circ.call "gidFirst" [] MapExpr.idM)

theorem gidPropCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
        fpBody).toBaseCom [] dim venv 0
      = some (gateCom dim (gidPropCellG k)) := by
  rw [Nat.zero_add]
  cases k with
  | zero => rfl
  | succ J =>
      -- the elaborator emits every wire as `0 + e`, and `Nat.add 0 e` does not reduce at a
      --   symbolic `e`.  At `k = 0` the wires are literals so `rfl` closes it; at `J+1` they are
      --   not, and `Nat.zero_add` is the only non-`rfl` step — the same one `fcCell_lower` pays.
      show _ = some (gateCom dim (gidIntG (J+1)))
      simp only [gidIntG]
      -- `rfl` on the whole `Option` equality does not close it: the LHS is `toBaseCom (elabAt …)`,
      --   which the elaborator will not unfold against a goal whose RHS still carries `0 + e`.
      --   Pushing under `some` with `congrArg` lets `Nat.zero_add` fire on the payload first, and
      --   then the two `BaseCom`s are definitionally equal.
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- **The parse of `gidForwardProp` is `ascGate gidPropCellG`.** -/
theorem gidForwardProp_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidForwardProp" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate gidPropCellG N)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fpBody) N).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _ gidPropCellG
    (fun k => gidPropCell_lower dim k F env venv) N

/-- **The ascending tree has the action of the library cascade.**
`gidney_adder_forward_with_propagation` is `I` at `n = 0`, `first` at `n = 1` and `seq (prop …) …`
at `n + 2`, so at `n = 1` it is `first` where `ascGate` is `seq I first`. The two terms differ, so a
`gateCom` equality would be false, but `applyNat` gives the same function. -/
theorem ascGate_prop_applyNat : ∀ (n : Nat) (f : BasisFn),
    Gate.applyNat (ascGate gidPropCellG n) f
      = Gate.applyNat (gidney_adder_forward_with_propagation n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      cases m with
      | zero =>
          show Gate.applyNat (gidPropCellG 0) (Gate.applyNat (ascGate gidPropCellG 0) f) = _
          exact gidFirstG_applyNat f
      | succ J =>
          show Gate.applyNat (gidPropCellG (J+1)) (Gate.applyNat (ascGate gidPropCellG (J+1)) f) = _
          rw [ih f]
          exact gidIntG_applyNat J _

/-! ## §7 The last cell and the full forward cascade

The guard `if i ≠ 0` of `gidLast` prevents a `CX(q,q)` at `i = 0`, and it is why `gidLastG` is
defined by cases: at trip `0` the body is the bare `CCX`, and only at `J+1` does the chain `CX`
appear.  The library `gidney_adder_bit_step_faithful_last` has no guard and is therefore claimed
here only at `i ≥ 1`. -/

def gidLastG : Nat → Gate
  -- The `Gate.I` is needed. At `i = 0` the else branch of the guard is `skip`, which lowers to
  -- `Com.cskip`, so the parse is `useq (CCX …) cskip` and not the bare `CCX`;
  -- `gateCom dim Gate.I = Com.cskip` matches it.
  | 0     => Gate.seq (Gate.CCX 0 1 2) Gate.I
  | J + 1 => Gate.seq (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2))
               (Gate.CX (3*(J+1)-1) (3*(J+1)+2))

/-- the guarded parse-side last cell is the library one, at every `i ≥ 1`. -/
theorem gidLastG_eq (J : Nat) :
    gidLastG (J+1) = gidney_adder_bit_step_faithful_last (J+1) := by
  show Gate.seq _ _ = Gate.seq _ _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  rw [h]
  rfl

abbrev lastBody : Circ :=
  Circ.seq (Circ.CCX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
              (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))
              (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2)))
    (Circ.ite (GPred.nonzero (GExpr.var "i"))
      (Circ.CX (GExpr.sub (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))
               (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2)))
      Circ.skip)

theorem gidLast_lower_G (dim i F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidLast" [GExpr.lit i] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidLastG i)) := by
  cases i with
  | zero => rfl
  | succ J =>
      show _ = some (gateCom dim (gidLastG (J+1)))
      simp only [gidLastG]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-! ### the full forward cascade -/

def gidFullG (n : Nat) : Gate := Gate.seq (ascGate gidPropCellG (n-1)) (gidLastG (n-1))

/-- **The parse of `gidForwardFull` is `gidFullG`.**  Two statements, so one
    `toBaseCom_seq` (§13) over the two halves already pinned. -/
theorem gidForwardFull_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+10) env
        (Circ.call "gidForwardFull" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidFullG N)) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
            (Circ.call "gidForwardProp" [GExpr.lit (N-1)] MapExpr.idM))
          (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
            (Circ.call "gidLast" [GExpr.lit (N-1)] MapExpr.idM))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (gidForwardProp_lower_G dim (N-1) F env venv) (gidLast_lower_G dim (N-1) F env venv)

/-- **The full cascade has the library's action**, at every width `≥ 2`.
    Stated at `m+2` because `gidney_adder_forward_faithful_full` is `Gate.I` at `n ≤ 1` — the
    same non-uniform base case `ascGate_prop_applyNat` pays for one level down. -/
theorem gidFullG_applyNat (m : Nat) (f : BasisFn) :
    Gate.applyNat (gidFullG (m+2)) f
      = Gate.applyNat (gidney_adder_forward_faithful_full (m+2)) f := by
  show Gate.applyNat (gidLastG (m+1)) (Gate.applyNat (ascGate gidPropCellG (m+1)) f) = _
  rw [gidLastG_eq m, ascGate_prop_applyNat (m+1) f]
  rfl

/-! ## §8 The patched reverse cascade — a descending loop, so `downGate`

`gidPropRevPatched` writes `for n > j ≥ 0`, which parses to `unrollDown`/`downFrom` and lowers by
§12b's `toBaseCom_downFrom_gate` to a `downGate` — the third loop shape, and the one that changes
the seed rather than the tail.

The library `..._reverse_patched` cascade prepends (`| n+2 => seq (int (n+1)) (prop (n+1))`) while
`downGate` accumulates left with a seed.  Those are different terms applying the same cells in the
same time order, so the bridge is again at `applyNat`, not at `gateCom`. -/

/-! ### the reverse cells, parse-side -/

def gidFirstRevG : Gate :=
  Gate.seq (Gate.CX 2 4) (Gate.seq (Gate.CX 2 3) (Gate.CCX 0 1 2))

def gidIntRevG (i : Nat) : Gate :=
  Gate.seq (Gate.CX (3*i+2) (3*i+4))
    (Gate.seq (Gate.CX (3*i+2) (3*i+3))
      (Gate.seq (Gate.CX (3*i-1) (3*i+2)) (Gate.CCX (3*i) (3*i+1) (3*i+2))))

def gidFirstRevPG : Gate := Gate.seq gidFirstRevG (Gate.CX 0 2)

def gidIntRevPG (i : Nat) : Gate := Gate.seq (gidIntRevG i) (Gate.CX (3*i) (3*i+2))

/-- the cell of `gidPropRevPatched`, by cases on the trip — `first` at 0, `interior` above. -/
def gidPropRevCellG : Nat → Gate
  | 0     => gidFirstRevPG
  | J + 1 => gidIntRevPG (J+1)

theorem gidFirstRevPG_applyNat (f : BasisFn) :
    Gate.applyNat gidFirstRevPG f
      = Gate.applyNat gidney_adder_bit_step_faithful_first_reverse_patched f := rfl

theorem gidIntRevPG_applyNat (J : Nat) (f : BasisFn) :
    Gate.applyNat (gidIntRevPG (J+1)) f
      = Gate.applyNat (gidney_adder_bit_step_faithful_interior_reverse_patched (J+1)) f := by
  show Gate.applyNat (Gate.CX (3*(J+1)) (3*(J+1)+2))
        (Gate.applyNat (gidIntRevG (J+1)) f) = _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  show Gate.applyNat (Gate.CX (3*(J+1)) (3*(J+1)+2))
        (Gate.applyNat (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2))
          (Gate.applyNat (Gate.CX (3*(J+1)-1) (3*(J+1)+2))
            (Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+3))
              (Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+4)) f)))) = _
  rw [h]
  rfl

/-- **The descending tree has the library reverse cascade's action.** -/
theorem downGate_propRev_applyNat : ∀ (n : Nat) (f : BasisFn),
    Gate.applyNat (downGate gidPropRevCellG Gate.I n) f
      = Gate.applyNat (gidney_adder_forward_with_propagation_reverse_patched n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      cases m with
      | zero =>
          show Gate.applyNat (downGate gidPropRevCellG (Gate.seq Gate.I (gidPropRevCellG 0)) 0) f =
            _
          exact gidFirstRevPG_applyNat f
      | succ J =>
          show Gate.applyNat
                (downGate gidPropRevCellG (Gate.seq Gate.I (gidPropRevCellG (J+1))) (J+1)) f = _
          rw [applyNat_downGate_seed gidPropRevCellG (J+1) (Gate.seq Gate.I (gidPropRevCellG (J+1)))
            f, ih (Gate.applyNat (Gate.seq Gate.I (gidPropRevCellG (J+1))) f)]
          show _ = Gate.applyNat (gidney_adder_forward_with_propagation_reverse_patched (J+1))
                    (Gate.applyNat
                      (gidney_adder_bit_step_faithful_interior_reverse_patched (J+1)) f)
          rw [← gidIntRevPG_applyNat J f]
          rfl

/-! ## §9 The reverse lowerings, and `gidAdder` — the parse, end to end -/

abbrev fprBody : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "j"))
    (Circ.call "gidInteriorRevPatched" [GExpr.var "j"] MapExpr.idM)
    (Circ.call "gidFirstRevPatched" [] MapExpr.idM)

theorem gidPropRevCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) (("j", k) :: env)
        fprBody).toBaseCom [] dim venv 0
      = some (gateCom dim (gidPropRevCellG k)) := by
  cases k with
  | zero => rfl
  | succ J =>
      show _ = some (gateCom dim (gidIntRevPG (J+1)))
      simp only [gidIntRevPG, gidIntRevG]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- **The parse of `gidPropRevPatched` is `downGate gidPropRevCellG Gate.I`.**
    A descending loop is `downFrom … Circ.skip`, and its seed lowers to `Com.cskip = gateCom I`. -/
theorem gidPropRevPatched_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+10) env
        (Circ.call "gidPropRevPatched" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate gidPropRevCellG Gate.I N)) := by
  show (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+8) (("j", k) :: env) fprBody)
          Circ.skip N).toBaseCom [] dim venv 0 = _
  exact toBaseCom_downFrom_gate [] venv 0 _ gidPropRevCellG
    (fun k => gidPropRevCell_lower dim k F env venv) N Circ.skip Gate.I rfl

def gidLastRevPG : Nat → Gate
  -- the guard comes first in `gidLastRev`, so at trip 0 the parse is `seq skip (CCX)` —
  --   the `Gate.I` is on the left.  It is on the right in `gidLastG`, where the guard is last.
  | 0     => Gate.seq (Gate.seq Gate.I (Gate.CCX 0 1 2)) (Gate.CX 0 2)
  | J + 1 => Gate.seq (Gate.seq (Gate.CX (3*(J+1)-1) (3*(J+1)+2))
                        (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2)))
               (Gate.CX (3*(J+1)) (3*(J+1)+2))

theorem gidLastRevPG_applyNat (J : Nat) (f : BasisFn) :
    Gate.applyNat (gidLastRevPG (J+1)) f
      = Gate.applyNat (gidney_adder_bit_step_faithful_last_reverse_patched (J+1)) f := by
  show Gate.applyNat (Gate.CX (3*(J+1)) (3*(J+1)+2))
        (Gate.applyNat (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2))
          (Gate.applyNat (Gate.CX (3*(J+1)-1) (3*(J+1)+2)) f)) = _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  rw [h]
  rfl

theorem gidLastRevP_lower_G (dim i F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+12) env
        (Circ.call "gidLastRevPatched" [GExpr.lit i] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidLastRevPG i)) := by
  cases i with
  | zero => rfl
  | succ J =>
      show _ = some (gateCom dim (gidLastRevPG (J+1)))
      simp only [gidLastRevPG]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

def gidFullRevPG (n : Nat) : Gate :=
  Gate.seq (gidLastRevPG (n-1)) (downGate gidPropRevCellG Gate.I (n-1))

theorem gidForwardFullRevPatched_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+14) env
        (Circ.call "gidForwardFullRevPatched" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidFullRevPG N)) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gidGadgets [] (F+12) env
            (Circ.call "gidLastRevPatched" [GExpr.lit (N-1)] MapExpr.idM))
          (FormalRV.QParam.elabAt gidGadgets [] (F+12) env
            (Circ.call "gidPropRevPatched" [GExpr.lit (N-1)] MapExpr.idM))).toBaseCom
              [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (gidLastRevP_lower_G dim (N-1) F env venv)
    (gidPropRevPatched_lower_G dim (N-1) (F+2) env venv)

theorem gidFullRevPG_applyNat (m : Nat) (f : BasisFn) :
    Gate.applyNat (gidFullRevPG (m+2)) f
      = Gate.applyNat (gidney_adder_forward_faithful_full_reverse_patched (m+2)) f := by
  show Gate.applyNat (downGate gidPropRevCellG Gate.I (m+1))
        (Gate.applyNat (gidLastRevPG (m+1)) f) = _
  rw [gidLastRevPG_applyNat m f, downGate_propRev_applyNat (m+1) _]
  rfl

/-! ### `gidAdder` — three statements, two `toBaseCom_seq`s -/

def gidAdderG (n : Nat) : Gate :=
  Gate.seq (gidFullG n) (Gate.seq (gateOfCascade n) (gidFullRevPG n))
where gateOfCascade (n : Nat) : Gate := gidney_final_cx_cascade n

theorem gidAdder_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+17) env
        (Circ.call "gidAdder" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidAdderG N)) := by
  -- A `.seq` decrements fuel and a three-statement body parses right-nested as
  --   `s₁ ⨾ (s₂ ⨾ s₃)`, so from an outer `F+17` the call costs 1, the outer seq 1 and the inner
  --   seq 1: the three statements sit at `F+15`, `F+14`, `F+14`.  One fixed fuel cannot serve all
  --   three positions, and the deepest callee here needs `F+14`.
  show (Circ.seq
          (FormalRV.QParam.elabAt gidGadgets [] (F+15) env
            (Circ.call "gidForwardFull" [GExpr.lit N] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt gidGadgets [] (F+14) env
              (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM))
            (FormalRV.QParam.elabAt gidGadgets [] (F+14) env
              (Circ.call "gidForwardFullRevPatched" [GExpr.lit N] MapExpr.idM)))).toBaseCom
                [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (gidForwardFull_lower_G dim N (F+5) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (gidFinalCx_lower_G dim N (F+6) env venv)
      (gidForwardFullRevPatched_lower_G dim N F env venv))

/-- **The parse of `gidAdder` has the library adder's action.**

The library top level is left-nested — `seq (seq forward finalCx) reverse` — and the `.prog`'s
three statements parse right-nested.  §2b is what lets the two meet. -/
theorem gidAdderG_applyNat (m : Nat) (f : BasisFn) :
    Gate.applyNat (gidAdderG (m+2)) f
      = Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched (m+2)) f := by
  show Gate.applyNat (gidFullRevPG (m+2))
        (Gate.applyNat (gidney_final_cx_cascade (m+2))
          (Gate.applyNat (gidFullG (m+2)) f)) = _
  rw [gidFullG_applyNat m f, gidFullRevPG_applyNat m _]
  rfl

/-! ## §10 The carry band, and `gidAdder`'s `Gate.WellTyped`

The carry band completes the stride-3 triple; `wires_gid_read`/`_target` are §2's other two.
`WellTyped` comes from the three loop lemmas of `BasisRail` §12b″ and one `omega` per cell. -/

theorem wires_gid_carry (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 2)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2)) (SExpr.lit 3))
      = strideWires 2 3 N := by
  rw [wires_strided_q de F c _ _ _ 2 (3*N+2) 3 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (3*N) 2 (evalF_mul_nat _ _ _ _ _ 3 N (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

/-! ### `WellTyped`, cell by cell -/

theorem gidPropCellG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (k : Nat) (hk : k < N - 1) :
    Gate.WellTyped dim (gidPropCellG k) := by
  cases k with
  | zero => exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
                   ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  | succ J =>
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩

theorem gidLastG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidLastG (N-1)) := by
  cases h : N - 1 with
  | zero => exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  | succ J =>
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩⟩

theorem gidFullG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidFullG N) :=
  ⟨ascGate_wellTyped gidPropCellG (by omega) (N-1)
      (fun k hk => gidPropCellG_wt dim N hdim k hk),
   gidLastG_wt dim N hdim hN⟩

theorem gidFinalCx_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) :
    Gate.WellTyped dim (gidney_final_cx_cascade N) :=
  Gate.WellTyped.mono (gidney_final_cx_cascade_wellTyped N N (le_refl N))
    (by unfold adder_n_qubits; omega)

theorem gidPropRevCellG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (k : Nat) (hk : k < N - 1) :
    Gate.WellTyped dim (gidPropRevCellG k) := by
  cases k with
  | zero =>
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
  | succ J =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩

theorem gidLastRevPG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidLastRevPG (N-1)) := by
  cases h : N - 1 with
  | zero =>
      exact ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩,
             ⟨by omega, by omega, by omega⟩⟩
  | succ J =>
      exact ⟨⟨⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩,
             ⟨by omega, by omega, by omega⟩⟩

theorem gidFullRevPG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidFullRevPG N) :=
  ⟨gidLastRevPG_wt dim N hdim hN,
   -- the seed's obligation is `Gate.WellTyped dim Gate.I`, which is definitionally `0 < dim`
   --   but not syntactically: `omega` cannot see through the definition and reports a spurious
   --   counterexample.  The `show` is what hands it a goal it can read.
   downGate_wellTyped gidPropRevCellG (N-1) Gate.I (by show (0:Nat) < dim; omega)
     (fun k hk => gidPropRevCellG_wt dim N hdim k hk)⟩

/-- `gidAdder`'s parse is well typed — three components, each from §12b″ plus `omega`. -/
theorem gidAdderG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidAdderG N) :=
  ⟨gidFullG_wt dim N hdim hN, gidFinalCx_wt dim N hdim, gidFullRevPG_wt dim N hdim hN⟩

/-! ## §11 The encoding bridge — `TRANSPLANT.md`'s obligation (A), the only new work

The corpus writes three bands; the prior design writes one function `adder_input_F`.  This says
they are the same assignment — a function equality, not an agreement on the cells we care about.

Off the bands both sides must also agree, and there they do for a structural reason rather than a
numeric one: past `3*N` the corpus has written nothing (so `fun _ => false`) and `adder_input_F`'s
`decide (k / 3 < n)` guard is false.  The stride-3 layout tiles `[0, 3N)` exactly — read, target
and carry take `k % 3 = 0, 1, 2` — so the `funext` has no uncovered case.  A layout that did not
tile would leave a hole here, which is what makes this the obligation worth writing out. -/

abbrev gidReadBand : Band :=
  Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)
abbrev gidTargetBand : Band :=
  Band.strided Space.q (.lit 1) (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)
abbrev gidCarryBand : Band :=
  Band.strided Space.q (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 2)) (.lit 3)

theorem gidAdder_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (N ja jb : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ))
    (ha : SExpr.evalF de F c (SExpr.var "a") = (ja : ℂ))
    (hb : SExpr.evalF de F c (SExpr.var "b") = (jb : ℂ)) :
    basisOf de F c
        (Writer.tensor
          (Writer.tensor (Writer.ketE (.var "a") gidReadBand)
                         (Writer.ketE (.var "b") gidTargetBand))
          (Writer.ketConst false gidCarryBand)) (fun _ => false)
      = adder_input_F N ja jb := by
  simp only [basisOf, wires_gid_read de F c N hn, wires_gid_target de F c N hn,
             wires_gid_carry de F c N hn, valN_toN ha, valN_toN hb]
  funext w
  -- the carry band first: it is the outermost write.
  by_cases hc : w ∈ strideWires 2 3 N
  · rw [foldl_setAtBit_mem false _ _ w hc]
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires 2 3 N w).mp hc
    show false = adder_input_F N ja jb (2 + 3 * j)
    have hm : (2 + 3 * j) % 3 = 2 := by omega
    show false = (match (2 + 3*j) % 3 with | 0 => _ | 1 => _ | _ => false)
    rw [hm]
    rfl
  · rw [foldl_setAtC_notMem false _ _ w
        (fun q hq hqw => hc (hqw ▸ hq))]
    -- then the target band, then the read band.
    by_cases ht : w ∈ strideWires 1 3 N
    · obtain ⟨j, hj, rfl⟩ := (mem_strideWires 1 3 N w).mp ht
      rw [writeBits_stride_at 1 3 jb (by omega) N _ j hj]
      show Nat.testBit jb j = adder_input_F N ja jb (1 + 3 * j)
      have hm : (1 + 3 * j) % 3 = 1 := by omega
      have hd : (1 + 3 * j) / 3 = j := by omega
      show _ = (match (1 + 3*j) % 3 with
                | 0 => decide ((1+3*j)/3 < N) && ja.testBit ((1+3*j)/3)
                | 1 => decide ((1+3*j)/3 < N) && jb.testBit ((1+3*j)/3)
                | _ => false)
      rw [hm, hd, decide_eq_true hj]
      rfl
    · rw [writeBits_stride_off 1 3 jb N _ w
          (fun i hi hiw => ht ((mem_strideWires 1 3 N w).mpr ⟨i, hi, hiw⟩))]
      by_cases hr : w ∈ strideWires 0 3 N
      · obtain ⟨j, hj, rfl⟩ := (mem_strideWires 0 3 N w).mp hr
        rw [writeBits_stride_at 0 3 ja (by omega) N _ j hj]
        show Nat.testBit ja j = adder_input_F N ja jb (0 + 3 * j)
        have hm : (0 + 3 * j) % 3 = 0 := by omega
        have hd : (0 + 3 * j) / 3 = j := by omega
        show _ = (match (0 + 3*j) % 3 with
                  | 0 => decide ((0+3*j)/3 < N) && ja.testBit ((0+3*j)/3)
                  | 1 => decide ((0+3*j)/3 < N) && jb.testBit ((0+3*j)/3)
                  | _ => false)
        rw [hm, hd, decide_eq_true hj]
        rfl
      · rw [writeBits_stride_off 0 3 ja N _ w
            (fun i hi hiw => hr ((mem_strideWires 0 3 N w).mpr ⟨i, hi, hiw⟩))]
        -- Off every band.  The three bands tile `[0, 3N)`, so `w` is at or above it.
        show false = adder_input_F N ja jb w
        have hw : ¬ (w / 3 < N) := by
          intro hlt
          have h3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
          rcases h3 with h | h | h
          · exact hr ((mem_strideWires 0 3 N w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact ht ((mem_strideWires 1 3 N w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact hc ((mem_strideWires 2 3 N w).mpr ⟨w / 3, hlt, by omega⟩)
        show _ = (match w % 3 with
                  | 0 => decide (w/3 < N) && ja.testBit (w/3)
                  | 1 => decide (w/3 < N) && jb.testBit (w/3)
                  | _ => false)
        rw [decide_eq_false hw]
        rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h | h | h <;> rw [h] <;> rfl

/-! ## §12 The `gidAdder` row — every §12c input assembled

The three `ensures` cell families come straight off `gidney_adder_correct_full`:
    read band   its third conjunct, per index, directly;
    target band `gidney_target_val_testBit` composed with its second conjunct;
    carry band  its fourth conjunct.
No arithmetic is proved here — the row is an assembly. -/

theorem gidAdder_binders : gidAdderReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))), ("b", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem gidAdder_assumes : gidAdderReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketE (.var "a") gidReadBand)
                       (Writer.ketE (.var "b") gidTargetBand))
        (Writer.ketConst false gidCarryBand)) } := rfl

theorem gidAdder_ensures : gidAdderReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketE (.var "a") gidReadBand)
          (Writer.ketE (SExpr.mod (SExpr.add (.var "a") (.var "b"))
                                  (SExpr.pow (.lit 2) (.var "n"))) gidTargetBand))
        (Writer.ketConst false gidCarryBand)) } := rfl

theorem gidAdder_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hN : 2 ≤ N) (hdim : 3*N + 2 ≤ dim) :
    specTriple gidAdderReq gidDefs F c dim (gateCom dim (gidAdderG N)) := by
  refine specTriple_of_gate_transplant gidAdderReq gidDefs F c dim (gidAdderG N) _ _
    (fun c' => adder_input_F N (toN (SExpr.evalF gidDefs F c' (.var "a")))
                              (toN (SExpr.evalF gidDefs F c' (.var "b"))))
    gidAdder_assumes gidAdder_ensures rfl rfl (gidAdderG_wt dim N hdim hN) ?_
  rw [gidAdder_binders]
  intro ja hja jb hjb
  set cc := (c.withVar "a" ((ja : Nat) : ℂ)).withVar "b" ((jb : Nat) : ℂ) with hcc
  have hn : SExpr.evalF gidDefs F cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : SExpr.evalF gidDefs F cc (SExpr.var "a") = ((ja : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hb : SExpr.evalF gidDefs F cc (SExpr.var "b") = ((jb : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF gidDefs F d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF gidDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^N := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hd)
  have hjaN : ja < 2^N := by rw [hpow c (valN_var _ _ _ _ _ hnc)] at hja; exact hja
  have hjbN : jb < 2^N := by
    rw [hpow (c.withVar "a" ((ja : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjb
    exact hjb
  have henc : adder_input_F N (toN (SExpr.evalF gidDefs F cc (.var "a")))
                              (toN (SExpr.evalF gidDefs F cc (.var "b")))
      = adder_input_F N ja jb := by rw [valN_toN ha, valN_toN hb]
  have hfull := gidney_adder_correct_full N ja jb hN hjaN hjbN
  refine ⟨?_, ?_⟩
  · -- (A) the encoding bridge, §11
    simp only [henc]
    exact gidAdder_basisOf gidDefs F cc N ja jb hn ha hb
  · -- (B) the old theorem, per cell
    intro p hp
    simp only [henc]
    have hV : toN (SExpr.evalF gidDefs F cc
        (SExpr.mod (SExpr.add (.var "a") (.var "b")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ja + jb) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ja+jb) (2^N)
        (evalF_add_nat _ _ _ _ _ ja jb ha hb)
        (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn) (Nat.two_pow_pos N))
    simp only [writerCells, wires_gid_read gidDefs F cc N hn,
               wires_gid_target gidDefs F cc N hn, wires_gid_carry gidDefs F cc N hn,
               hV, valN_toN ha, List.mem_append, List.mem_map] at hp
    -- the action is the library adder's (§9)
    have hact : ∀ w, Gate.applyNat (gidAdderG N) (adder_input_F N ja jb) w
        = Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched N)
            (adder_input_F N ja jb) w := by
      intro w
      cases h : N with
      | zero => omega
      | succ M => cases M with
        | zero => omega
        | succ K =>
            subst h
            rw [gidAdderG_applyNat K (adder_input_F (K+2) ja jb)]
    rcases hp with (hp | hp) | hp
    · -- the read band — preserved
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hact]
      rw [show (0:Nat) + 3 * q.2 = read_idx q.2 by unfold read_idx; omega]
      exact hfull.2.2.1 q.2 hlt
    · -- the target band — `gidney_target_val_testBit` composed with the value conjunct
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hact]
      -- the `h` of `gidney_target_val_testBit` must be given explicitly: in the ← direction it
      --   is the head of the pattern, and a `_` there is a metavariable `rw` refuses.
      rw [show (1:Nat) + 3 * q.2 = target_idx q.2 by unfold target_idx; omega,
          ← gidney_target_val_testBit N
              (Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched N)
                (adder_input_F N ja jb)) q.2 hlt,
          hfull.2.1]
    · -- the carry band — cleared, which is what "patched" buys
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 2 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hact]
      rw [show (2:Nat) + 3 * q.2 = carry_idx q.2 by unfold carry_idx; omega]
      exact hfull.2.2.2 q.2 hlt

/-- the lowering at the `var` spelling the row's `hC` is written in.  `elabAt` literalises
    arguments immediately, so this is defeq to the `lit` form and costs nothing (TRANSPLANT.md). -/
theorem gidAdder_lower (dim N : Nat) :
    (FormalRV.QParam.elabAt gidGadgets [] 17 [("n", N)]
        (Circ.call "gidAdder" [GExpr.var "n"] MapExpr.idM)).toBaseCom [] dim [("n", N)] 0
      = some (gateCom dim (gidAdderG N)) :=
  gidAdder_lower_G dim N 0 _ _

/-- **The two halves meet** for the Gidney adder. -/
theorem gidAdder_meets_its_spec (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hN : 2 ≤ N) (hdim : 3*N + 2 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt gidGadgets [] 17 [("n", N)]
            (Circ.call "gidAdder" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", N)] 0 = some C) :
    specTriple gidAdderReq gidDefs F c dim C := by
  rw [gidAdder_lower] at hC
  cases hC
  exact gidAdder_correct F c dim N hnc hN hdim

/-- Anti-vacuity at the smallest legal setting (`n = 2`, `dim = 8`), with `hC` supplied by the
    corpus's own lowering rather than assumed. -/
theorem gidAdder_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple gidAdderReq gidDefs F c 8 (gateCom 8 (gidAdderG 2)) :=
  gidAdder_meets_its_spec F c 8 2 hnc (by omega) (by omega) _ (gidAdder_lower 8 2)

end FormalRV.QParamSpec.CorpusArithGidney
