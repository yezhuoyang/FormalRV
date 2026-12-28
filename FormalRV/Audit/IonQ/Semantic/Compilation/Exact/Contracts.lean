import FormalRV.Audit.IonQ.Semantic.Composition.Contracts
import FormalRV.Descent.Passes.Ground.GroundExec

/-!
# The named contracts of `ionq`'s callees, on words

What the proof of the program takes from its two callees' arithmetic, as statements about basis
words.  No lowered command and no matrix is in them.

* `IqFirst`: what the model reads of the first lookup's words (`firstBits`).
* `IqAdd`: what the model reads of the point additions' runs.  `addRun` is the run of the point
  addition of window `m + 1` by the reference interpreter of the source
  (`Descent/Passes/Ground/GroundExec.exec`), in the authored library `iqGadgets`, the parse of
  `IonQ.prog`, a placed call run through its map, on a word with the exponent value `a` on the
  window wires, from position `0` of a tape of measurement outcomes and record tags.  For every tape
  the run is zero on every admitted word (the tape's tags contradict its outcomes), or on every
  admitted word it ends in a clean word with the data the model's step gives, the exponent value
  kept, a rest that is a function of the tape and the rest before, and a coefficient that is a
  function of the tape alone: no phase is left that depends on the data. Some tape is of the second
  kind.
* `IqContracts`: the two, the clean word after the flag's flip, and that a word is determined by
  its data and its rest.

`Exact/FirstWindow.first_exact` and `Exact/Addition.add_exact` derive the windows' exactness
(`Composition/Contracts.IqExact`) from them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec (WState WRun exec)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqXw iqAnc iqCtl addCall IqModel)
open FormalRV.Audit.Shared.Semiclassical (blkWord)
open FormalRV.Symbolic (tableOf)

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

/-- **The run of the point addition of window `m + 1` on a word**: the reference interpreter of
the authored source, its placed calls run through their maps, to call depth `d`, on the word `z`
with the exponent value `a` on the window wires, from position `0` of the tape. -/
noncomputable def addRun (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (m d : Nat) (tape : Nat → Bool) (a z : Nat) : WRun :=
  exec iqGadgets aenv dim true tape d (addCall v m) (("m", m) :: env0) (fun w ↦ w)
    ⟨1, Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z), none, 0⟩

/-- **The model reads the point additions' runs.**  For each window there are a call depth, the
tapes `L` whose tags agree with their outcomes, a coefficient `κ` and a rest `ρ`, functions of
the tape, such that on every clean admitted word `z` at the exponent value `a`: on a tape outside
`L` the run is zero; on a tape of `L` it ends, no Hadamard waiting, with the coefficient `κ` in a
clean word with the model's data, the exponent value kept and the rest `ρ` of the rest before.
Some tape is in `L`.  A statement about the interpreter's run on words: no lowered command is in
it. -/
structure IqAdd {δ : Type} (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (mdl : IqModel δ) : Prop where
  runs : ∀ m < v "nWin", ∃ (d : Nat) (L : (Nat → Bool) → Prop) (κ : (Nat → Bool) → ℂ)
      (ρ : (Nat → Bool) → Nat → Nat), (∃ t, L t) ∧
    ∀ (tape : Nat → Bool) (a z : Nat), a < 2 ^ v "wWin" → z < 2 ^ dim →
      blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z → mdl.Cl (m + 1) z →
      mdl.G (m + 1) a (mdl.dat z) →
      (¬ L tape → addRun dim aenv env0 v m d tape a z = .zero) ∧
      (L tape → ∃ (r : WState) (z' : Nat), addRun dim aenv env0 v m d tape a z = .st r ∧
        r.pend = none ∧ r.coef = κ tape ∧ z' < 2 ^ dim ∧
        blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' ∧ mdl.Cl (m + 1 + 1) z' ∧
        mdl.dat z' = mdl.nx (m + 1) a (mdl.dat z) ∧ mdl.rest z' = ρ tape (mdl.rest z) ∧
        ∀ w < dim, r.word w =
          (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z').testBit w)

/-- **The named contracts of the program's callees** under one choice of the masks (the arrays
`aenv`), for the model `mdl`: the model reads the first lookup's words (`IqFirst`) and the point
additions' runs (`IqAdd`); the word after the flag's flip is clean; a word with clear exponent
wires and records is determined by its data and its rest. -/
structure IqContracts {δ : Type} (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (mdl : IqModel δ) : Prop where
  first : IqFirst dim aenv v mdl
  add : IqAdd dim aenv env0 v mdl
  init : mdl.Cl 0 (2 ^ iqCtl v)
  inj : ∀ z z', z < 2 ^ dim → z' < 2 ^ dim →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z = z →
    blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) 0 0 z' = z' →
    mdl.dat z = mdl.dat z' → mdl.rest z = mdl.rest z' → z = z'

end FormalRV.Audit.IonQ.Compilation.Exact
