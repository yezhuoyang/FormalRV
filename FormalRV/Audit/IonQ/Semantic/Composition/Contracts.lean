import FormalRV.Audit.IonQ.Semantic.Bindings.Source
import FormalRV.Audit.IonQ.Semantic.Success.ExactReading
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Lower
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.ControlChannel
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic
import FormalRV.Descent.Passes.Ground.GroundSource

/-!
# The windows of `ionq`: layout and named contracts

The program reads `w0 + nWin·wWin` exponent bits in `nWin + 1` windows.  Window `0` is the first
lookup `iqQrom2(w0, …)`, window `m + 1` the point addition `iqAffineAdd(m, …)`; each is followed
by the semiclassical readout of its bits.  This module names the layout the program text writes
as expressions (`iqXw`, `iqCtl`, `iqQ`, `iqR0`, …) and states what the proof of the program takes
from its two callees, as named premises:

* `WinWF`: the lowered window preserves trace and never touches the readout's records;
  `WinCtl`: it reads the exponent wires as controls; `WinOK`: both.  These hold on every input,
  the failing ones included.  `WinCtl` is a property of the window's channel
  (`winCtl_iff_chan`, from `Blocks/ControlChannel`): the channel commutes with the basis
  projectors of each exponent wire.
* `IqWin`: the window is exact on its admitted inputs
  (`Blocks/Exact.ExactWindow`) for an integer model `IqModel` of the arithmetic under the run's
  masks: the data of a word, the rest of the word, the clean words before each window, the
  admission `G k a y` (window `k` computes exactly on the exponent value `a` and the data `y`) and
  the step `nx k a y`.
* `IqWindows`: both callees eventually lower (`GroundSource.GAt`), in the program's environment,
  to windows with a given property.
* `IqExact`: what the program's proof uses of the arithmetic: the windows meet `IqWin`; the word
  after the flag's flip is clean; a word is determined by its data and its rest.
* `IqContracts`, the named premise: the same with the first window's exactness replaced by what
  the model reads of the first lookup's words (`IqFirst`, `firstBits`), a statement about words
  and the model with no command in it.

`WinOK` is a theorem (`Compilation/Callees.iq_windows_ok`, from the admission and the control
contracts of the gadgets).  The first lookup computes `firstBits` on words
(`Compilation/Exact/Lookup.qrom2_computes`), so `IqContracts` gives `IqExact`
(`Compilation/Exact/FirstWindow.iqContracts_exact`).  The point addition's exactness, the rest
of `IqContracts`, is not discharged.
`Lower` lowers the program given the callees' lowerings; `Top` derives the success bound.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.IonQ.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Descent.Passes (GAt)
open FormalRV.QParamSpec.Hoare (ComAvoids ChanPar)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Symbolic (ScalarEnv tableOf)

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

/-- A lowered window preserves trace and avoids the readout's records, on every input. -/
structure WinWF {dim : Nat} (v : String → Nat) (M : BaseCom dim) : Prop where
  tr : ∀ ρ, Matrix.trace (c_eval M ρ) = Matrix.trace ρ
  recs : ∀ q, iqR0 v ≤ q → q < iqR0 v + iqNE v → ComAvoids q M

/-- A lowered window reads the exponent wires as controls. -/
def WinCtl {dim : Nat} (v : String → Nat) (M : BaseCom dim) : Prop :=
  ∀ q, iqXw v ≤ q → q < iqXw v + v "w0" → ReadsAsControl q M

/-- **Reading the exponent wires as controls is a property of the window's channel**: the
channel commutes with the basis projectors of each exponent wire, on either side. -/
theorem winCtl_iff_chan {dim : Nat} (v : String → Nat) (M : BaseCom dim) :
    WinCtl v M ↔ ∀ q, iqXw v ≤ q → q < iqXw v + v "w0" → ChanPar q false M :=
  ⟨fun h q h1 h2 ↦ chan_of_readsAsControl (h q h1 h2),
    fun h q h1 h2 ↦ readsAsControl_of_chan (h q h1 h2)⟩

/-- **What the readout argument uses of a lowered window**, on every input: it preserves trace,
avoids the readout's records and reads the exponent wires as controls. -/
structure WinOK {dim : Nat} (v : String → Nat) (M : BaseCom dim) : Prop extends WinWF v M where
  ctrl : WinCtl v M

/-- **An integer model of the windows under one choice of the masks**: the data of a word, the
rest of the word, the clean words before each window, the inputs on which a window is exact and
the data it leaves on them. -/
structure IqModel (δ : Type) where
  dat : Nat → δ
  rest : Nat → Nat
  Cl : Nat → Nat → Prop
  G : Nat → Nat → δ → Prop
  nx : Nat → Nat → δ → δ

/-- **Window `k`'s contract**: it is exact on its admitted inputs. -/
def IqWin {δ : Type} {dim : Nat} (v : String → Nat) (mdl : IqModel δ) (k : Nat)
    (M : BaseCom dim) : Prop :=
  ∃ (rs : Square dim → Nat → Nat) (cf : Square dim → ℂ),
    ExactWindow dim (iqXw v) (v "w0") (iqR0 v) (iqNE v) M (iqWid v k) mdl.dat mdl.rest (mdl.Cl k)
      (mdl.Cl (k + 1)) (mdl.G k) (mdl.nx k) rs cf

/-- The two callees eventually lower, in the program's environment `env0` (the point addition
under the loop's binder `m`), to windows with the property `P`. -/
structure IqWindows (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (P : Nat → BaseCom dim → Prop) : Prop where
  first : ∃ M : BaseCom dim, GAt iqGadgets aenv dim env0 0 (firstCall v) M ∧ P 0 M
  add : ∀ m < v "nWin", ∃ M : BaseCom dim,
    GAt iqGadgets aenv dim (("m", m) :: env0) 0 (addCall v m) M ∧ P (m + 1) M

/-- A weaker property of the windows. -/
theorem IqWindows.mono {dim : Nat} {aenv : ArrEnv} {env0 : VarEnv} {v : String → Nat}
    {P Q : Nat → BaseCom dim → Prop} (h : ∀ k M, P k M → Q k M)
    (hc : IqWindows dim aenv env0 v P) : IqWindows dim aenv env0 v Q where
  first := by
    obtain ⟨M, h1, h2⟩ := hc.first
    exact ⟨M, h1, h _ _ h2⟩
  add m hm := by
    obtain ⟨M, h1, h2⟩ := hc.add m hm
    exact ⟨M, h1, h _ _ h2⟩

/-- Two properties of the same windows: a call lowers to one command. -/
theorem IqWindows.and {dim : Nat} {aenv : ArrEnv} {env0 : VarEnv} {v : String → Nat}
    {P Q : Nat → BaseCom dim → Prop} (hp : IqWindows dim aenv env0 v P)
    (hq : IqWindows dim aenv env0 v Q) : IqWindows dim aenv env0 v (fun k M ↦ P k M ∧ Q k M) where
  first := by
    obtain ⟨M, h1, h2⟩ := hp.first
    obtain ⟨M', h1', h2'⟩ := hq.first
    obtain rfl := GAt.unique h1 h1'
    exact ⟨M, h1, h2, h2'⟩
  add m hm := by
    obtain ⟨M, h1, h2⟩ := hp.add m hm
    obtain ⟨M', h1', h2'⟩ := hq.add m hm
    obtain rfl := GAt.unique h1 h1'
    exact ⟨M, h1, h2, h2'⟩

/-- **What the program's proof uses of its callees' arithmetic** under one choice of the masks
(the arrays `aenv`), for the model `mdl`: both callees lower to windows meeting `IqWin`; the word
after the flag's flip is clean; a word with clear exponent wires and records is determined by its
data and its rest. -/
structure IqExact {δ : Type} (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (mdl : IqModel δ) : Prop extends IqWindows dim aenv env0 v (IqWin v mdl) where
  init : mdl.Cl 0 (2 ^ iqCtl v)
  inj : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' →
    mdl.dat z = mdl.dat z' → mdl.rest z = mdl.rest z' → z = z'

/-- **The first lookup on words**: wire `w` of the word the first lookup leaves from the word
`z` at the address `a`, its records holding the outcomes `o`.  The register `[nb + 1, 2·nb + 1)`
is XORed by `Tx[a]` and the register `[0, nb)` by `Ty[a]` when the flag is set; the lookup's
records `[iqQ, iqQ + 2^w0 − 1)` are `o`. -/
def firstBits (aenv : ArrEnv) (v : String → Nat) (o : Nat → Bool) (a z w : Nat) : Bool :=
  if iqQ v ≤ w ∧ w < iqQ v + (2 ^ v "w0" - 1) then o (w - iqQ v)
  else if v "nb" + 1 ≤ w ∧ w < v "nb" + 1 + v "nb" then
    xor (z.testBit w) (z.testBit (iqCtl v) && (tableOf aenv "Tx" a).testBit (w - (v "nb" + 1)))
  else if w < v "nb" then
    xor (z.testBit w) (z.testBit (iqCtl v) && (tableOf aenv "Ty" a).testBit w)
  else z.testBit w

/-- **The model reads the first lookup.**  A clean word before the first window has the lookup's
ancillas and records clear; and, whatever the outcomes `o` of the lookup's measurements, the word
the lookup leaves from an admitted word at the address `a` is clean, its data is the model's step
and its rest a function of the outcomes and of the rest before.  A statement about words and the
model: the lookup's command is not in it. -/
structure IqFirst {δ : Type} (dim : Nat) (aenv : ArrEnv) (v : String → Nat) (mdl : IqModel δ) :
    Prop where
  clean : ∀ z, mdl.Cl 0 z → (∀ i < v "w0", z.testBit (iqAnc v + i) = false) ∧
    ∀ j < 2 ^ v "w0" - 1, z.testBit (iqQ v + j) = false
  reads : ∃ ρ : (Nat → Bool) → Nat → Nat, ∀ (o : Nat → Bool) (a z z' : Nat),
    a < 2 ^ v "w0" → z < 2 ^ dim → blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z →
    mdl.Cl 0 z → mdl.G 0 a (mdl.dat z) → z' < 2 ^ dim →
    (∀ w < dim, z'.testBit w = firstBits aenv v o a z w) →
    mdl.Cl 1 z' ∧ mdl.dat z' = mdl.nx 0 a (mdl.dat z) ∧ mdl.rest z' = ρ o (mdl.rest z)

/-- **The named contracts of the program's callees** under one choice of the masks (the arrays
`aenv`), for the model `mdl`: the model reads the first lookup (`IqFirst`); the window each point
addition lowers to meets `IqWin`; the word after the flag's flip is clean; a word with clear
exponent wires and records is determined by its data and its rest. -/
structure IqContracts {δ : Type} (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (mdl : IqModel δ) : Prop where
  first : IqFirst dim aenv v mdl
  add : ∀ m < v "nWin", ∀ M : BaseCom dim,
    GAt iqGadgets aenv dim (("m", m) :: env0) 0 (addCall v m) M → IqWin v mdl (m + 1) M
  init : mdl.Cl 0 (2 ^ iqCtl v)
  inj : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' →
    mdl.dat z = mdl.dat z' → mdl.rest z = mdl.rest z' → z = z'

end FormalRV.Audit.IonQ.Driver
