import FormalRV.Audit.IonQ.Semantic.Bindings.Source
import FormalRV.Audit.IonQ.Semantic.Success.ExactReading
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Lower
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic

/-!
# The windows of `ionq`: layout and named contracts

The program reads `w0 + nWin·wWin` exponent bits in `nWin + 1` windows.  Window `0` is the first
lookup `iqQrom2(w0, …)`, window `m + 1` the point addition `iqAffineAdd(m, …)`; each is followed
by the semiclassical readout of its bits.  This module names the layout the program text writes
as expressions (`iqXw`, `iqCtl`, `iqQ`, `iqR0`, …) and states what the proof of the program takes
from its two callees, as named premises:

* `WinOK`: the lowered window is well formed, never touches the readout's records and reads the
  exponent wires as controls.  These hold on every input, the failing ones included.
* `IqWin`: besides, the window is exact on its admitted inputs
  (`Blocks/Exact.ExactWindow`) for an integer model `IqModel` of the arithmetic under the run's
  masks: the data of a word, the rest of the word, the clean words before each window, the
  admission `G k a y` (window `k` computes exactly on the exponent value `a` and the data `y`) and
  the step `nx k a y`.
* `IqContracts`: both callees lower, at every fuel above `f0` and in every environment carrying
  the point's values, to windows with these properties; the word after the flag's flip is clean;
  a word is determined by its data and its rest.

None of these premises is discharged here.  `Lower` lowers the program given the callees'
lowerings; `Top` derives the success bound.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.IonQ.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.Hoare (ComAvoids)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Symbolic (ScalarEnv)

/-! ## The layout -/

/-- The first exponent window wire; the window wires are `[iqXw, iqXw + w0)` (the top row
requires `wWin ≤ w0`). -/
abbrev iqXw (v : String → Nat) : Nat := 3 * v "nb" + 9 + 2 * v "gM"

/-- The first ancilla of the lookups' unary iteration. -/
abbrev iqAnc (v : String → Nat) : Nat := iqXw v + v "w0"

/-- The flag every lookup is controlled on. -/
abbrev iqCtl (v : String → Nat) : Nat := iqXw v + 2 * v "w0"

/-- The quantum width; record `c[i]` is wire `iqQ v + i`. -/
abbrev iqQ (v : String → Nat) : Nat := 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0"

/-- The readout's first record, among the records. -/
abbrev iqRb (v : String → Nat) : Nat := 2 ^ v "w0" - 1 + v "nWin" * v "bAff"

/-- The readout's first record, as a wire. -/
abbrev iqR0 (v : String → Nat) : Nat := iqQ v + iqRb v

/-- The exponent bits read. -/
abbrev iqNE (v : String → Nat) : Nat := v "w0" + v "nWin" * v "wWin"

/-- The bits of the first scalar: the rotations of the readout restart after them. -/
abbrev iqNA (v : String → Nat) : Nat := v "nb" + 1

/-- The width of window `k`. -/
def iqWid (v : String → Nat) (k : Nat) : Nat := if k = 0 then v "w0" else v "wWin"

theorem iqWid_zero (v : String → Nat) : iqWid v 0 = v "w0" := rfl

theorem iqWid_succ (v : String → Nat) (m : Nat) : iqWid v (m + 1) = v "wWin" := rfl

/-- Window `m + 1` reads from position `w0 + m·wWin`. -/
theorem iqPos_succ (v : String → Nat) : ∀ m, blkPos (iqWid v) (m + 1) = v "w0" + m * v "wWin"
  | 0 => by simp [blkPos, iqWid]
  | m + 1 => by
      rw [show blkPos (iqWid v) (m + 1 + 1) = blkPos (iqWid v) (m + 1) + iqWid v (m + 1) from rfl,
        iqPos_succ v m, iqWid_succ]
      ring

theorem iqPos_last (v : String → Nat) : blkPos (iqWid v) (v "nWin" + 1) = iqNE v :=
  iqPos_succ v (v "nWin")

theorem iqWid_le (v : String → Nat) (hww : v "wWin" ≤ v "w0") (k : Nat) :
    iqWid v k ≤ v "w0" := by
  unfold iqWid
  split_ifs <;> omega

/-! ## The callees' calls, at their arguments' values -/

/-- The parsed call of the first lookup. -/
def firstCall (v : String → Nat) : Circ :=
  .call "iqQrom2" ([v "w0", v "nb", iqXw v, iqAnc v, v "nb" + 1, 0, iqCtl v, 0, 0, iqQ v].map
    GExpr.lit) MapExpr.idM

/-- The parsed call of the point addition of window `m + 1`. -/
def addCall (v : String → Nat) (m : Nat) : Circ :=
  .call "iqAffineAdd" ([m, 2 ^ v "w0" + m * 2 ^ v "wWin",
    iqQ v + (2 ^ v "w0" - 1 + m * v "bAff")].map GExpr.lit) MapExpr.idM

/-- An environment carrying the point's values, but for the loop binders. -/
def IqEnv (env : VarEnv) (v : String → Nat) : Prop :=
  ∀ name, name ≠ "dim" → name ≠ "m" → name ≠ "i" → name ≠ "d" → ScalarEnv.get env name = v name

/-- A loop binder in front keeps the point's values. -/
theorem IqEnv.cons {env : VarEnv} {v : String → Nat} (he : IqEnv env v) (x : String) (n : Nat)
    (hx : x = "m" ∨ x = "i" ∨ x = "d") : IqEnv ((x, n) :: env) v := by
  intro s h1 h2 h3 h4
  rw [FormalRV.Symbolic.ScalarEnv.get_cons, if_neg]
  · exact he s h1 h2 h3 h4
  · rcases hx with rfl | rfl | rfl
    · exact Ne.symm h2
    · exact Ne.symm h3
    · exact Ne.symm h4

/-! ## The contracts -/

/-- **What the readout argument uses of a lowered window**, on every input: it is well formed,
avoids the readout's records and reads the exponent wires as controls. -/
structure WinOK {dim : Nat} (v : String → Nat) (M : BaseCom dim) : Prop where
  ok : ComOK M
  recs : ∀ q, iqR0 v ≤ q → q < iqR0 v + iqNE v → ComAvoids q M
  ctrl : ∀ q, iqXw v ≤ q → q < iqXw v + v "w0" → ReadsAsControl q M

/-- **An integer model of the windows under one choice of the masks**: the data of a word, the
rest of the word, the clean words before each window, the inputs on which a window is exact and
the data it leaves on them. -/
structure IqModel (δ : Type) where
  dat : Nat → δ
  rest : Nat → Nat
  Cl : Nat → Nat → Prop
  G : Nat → Nat → δ → Prop
  nx : Nat → Nat → δ → δ

/-- **Window `k`'s contract**: `WinOK`, and exact on its admitted inputs. -/
def IqWin {δ : Type} {dim : Nat} (v : String → Nat) (mdl : IqModel δ) (k : Nat)
    (M : BaseCom dim) : Prop :=
  WinOK v M ∧ ∃ (rs : Square dim → Nat → Nat) (cf : Square dim → ℂ),
    ExactWindow dim (iqXw v) (v "w0") (iqR0 v) (iqNE v) M (iqWid v k) mdl.dat mdl.rest (mdl.Cl k)
      (mdl.Cl (k + 1)) (mdl.G k) (mdl.nx k) rs cf

/-- The two callees lower, at every fuel above `f0` and in every environment carrying the
point's values, to windows with the property `P`. -/
structure IqWindows (dim : Nat) (aenv : ArrEnv) (v : String → Nat) (f0 : Nat)
    (P : Nat → BaseCom dim → Prop) : Prop where
  first : ∀ (f : Nat) (env venv : VarEnv), IqEnv env v → ∃ M : BaseCom dim,
    (elabAt iqGadgets aenv (f + f0) env (firstCall v)).toBaseCom aenv dim venv 0 = some M ∧ P 0 M
  add : ∀ (f : Nat) (env venv : VarEnv), IqEnv env v → ∀ m < v "nWin", ∃ M : BaseCom dim,
    (elabAt iqGadgets aenv (f + f0) env (addCall v m)).toBaseCom aenv dim venv 0 = some M ∧
      P (m + 1) M

/-- A weaker property of the windows. -/
theorem IqWindows.mono {dim : Nat} {aenv : ArrEnv} {v : String → Nat} {f0 : Nat}
    {P Q : Nat → BaseCom dim → Prop} (h : ∀ k M, P k M → Q k M)
    (hc : IqWindows dim aenv v f0 P) : IqWindows dim aenv v f0 Q where
  first f env venv he := by
    obtain ⟨M, h1, h2⟩ := hc.first f env venv he
    exact ⟨M, h1, h _ _ h2⟩
  add f env venv he m hm := by
    obtain ⟨M, h1, h2⟩ := hc.add f env venv he m hm
    exact ⟨M, h1, h _ _ h2⟩

/-- **The named contracts of the program's callees** under one choice of the masks (the arrays
`aenv`), for the model `mdl`: both callees lower to windows meeting `IqWin`; the word after the
flag's flip is clean; a word with clear exponent wires and records is determined by its data and
its rest. -/
structure IqContracts {δ : Type} (dim : Nat) (aenv : ArrEnv) (v : String → Nat) (f0 : Nat)
    (mdl : IqModel δ) : Prop extends IqWindows dim aenv v f0 (IqWin v mdl) where
  init : mdl.Cl 0 (2 ^ iqCtl v)
  inj : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' →
    mdl.dat z = mdl.dat z' → mdl.rest z = mdl.rest z' → z = z'

end FormalRV.Audit.IonQ.Driver
