import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Contracts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Live

/-!
# The model the runs define

The named premise `Contracts.IqContracts` is stated for an integer model `IqModel` of the
arithmetic.  This module defines one from the runs themselves, so that the premise becomes a
statement about the runs alone; what the model computes is then the business of `hcurve` and
`hp`, the premises about the arithmetic.

* the data of a word is its quantum wires, `z % 2^iqQ`; the rest is its records, `z / 2^iqQ`;
* `iqCl`: a word is clean before window `k` when every quantum wire off the registers `y`, `x`
  and the flag (`iqKeep`) is clear, and every wire from window `k`'s records (`iqRec`) up;
* window `0` (the first lookup) admits every input; its step `firstNx` XORs the two registers by
  the tables' entries at the address when the flag is set;
* window `m + 1` (the point addition) admits the data on which its chain of steps
  (`Run/AffineAdd.affDesc` at the window's arguments, `iqS`) meets its parts' conditions, holds
  the entries where it clears (`AffHold`), keeps the window wires, leaves the lookups' ancillas
  and every wire off the registers clear, on every word with that data whatever its records
  (`AddOk`), and computes exactly: the data is a point in reduced coordinates and the step its
  reduced affine sum with the table's entry (`AddExact`, `ptData`, `affSum`, modulo `iqP`); its
  step `addNx` is the chain's data.

`iqMdl`: the model.  `iq_first`, `iq_init`, `iq_inj`: three of the four parts of
`IqContracts` for it.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqRb iqXw iqAnc iqCtl IqModel)
open FormalRV.Audit.Shared.Semiclassical (blkWord blkWord_bit)
open FormalRV.Audit.Shared.MeasAdder (regVal regVal_testBit regVal_lt)
open FormalRV.Symbolic (tableOf)

/-! ## The layout of the model -/

/-- The wires a window keeps: the registers `y` on `[0, nb + 1)`, `x` on `[nb + 1, nb + 1 + gM)`,
and the flag. -/
def iqKeep (v : String → Nat) (w : Nat) : Prop := w < v "nb" + 1 + v "gM" ∨ w = iqCtl v

/-- The first record of window `k`, among the records. -/
def iqRec (v : String → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => 2 ^ v "w0" - 1 + m * v "bAff"

/-- **A clean word before window `k`**: every quantum wire off the kept ones is clear, and every
wire from window `k`'s records up. -/
def iqCl (v : String → Nat) (k z : Nat) : Prop :=
  (∀ w < iqQ v, ¬ iqKeep v w → z.testBit w = false) ∧
    ∀ w, iqQ v + iqRec v k ≤ w → z.testBit w = false

/-! ## The first window -/

/-- **The first lookup's step**: the registers XORed by the tables' entries at the address
when the flag is set. -/
noncomputable def firstNx (aenv : ArrEnv) (v : String → Nat) (a d : Nat) : Nat :=
  regVal 0 (iqQ v) (fun w ↦ firstBits aenv v (fun _ ↦ false) a d w)

/-! ## The point additions -/

/-- The signed digits of the square-subtract's constant. -/
def iqSg (v : String → Nat) : Nat → Nat
  | 0 => v "tcE0"
  | 1 => v "tcE1"
  | 2 => v "tcE2"
  | 3 => v "tcE3"
  | _ => v "tcE4"

/-- The shifts of the square-subtract's constant. -/
def iqTc (v : String → Nat) : Nat → Nat
  | 0 => v "tcD0"
  | 1 => v "tcD1"
  | 2 => v "tcD2"
  | 3 => v "tcD3"
  | _ => v "tcD4"

/-- The width of the square-subtract's scratch `Z`: room for each of its three uses. -/
def iqZw (v : String → Nat) : Nat := max (max (v "kappa") (v "rho")) (v "gwid")

/-- **The steps of the point addition of window `m + 1`**, at the arguments of its call. -/
noncomputable abbrev iqS (aenv : ArrEnv) (tape : Nat → Bool) (v : String → Nat) (m : Nat) :
    List AStep :=
  affDesc aenv tape (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa") (v "delta") (v "tauz")
    (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid") (v "hwid") (v "bRec")
    (v "bRpl") (v "bSq") (v "nb" + 2) (iqZw v) m (2 ^ v "w0" + m * 2 ^ v "wWin") (iqSg v) (iqTc v)

/-- The window wires. -/
abbrev iqWin (v : String → Nat) (w : Nat) : Prop := iqXw v ≤ w ∧ w < iqXw v + v "w0"

/-- **The word a point addition starts from**, its quantum wires the data `d`, the exponent value
`a` on the window wires, its records clear. -/
def iqW (v : String → Nat) (d a : Nat) : Word := fun w ↦
  if iqXw v ≤ w ∧ w < iqXw v + v "w0" then a.testBit (w - iqXw v)
  else if w < iqQ v then d.testBit w else false

/-- **Window `m + 1` admits its data**: on every word of `dim` wires whose quantum wires and
window are those it starts from, whatever its records, the chain of steps (read at the all-false
tape: its data does not depend on the tape) meets its parts' conditions, leaves the lookups'
ancillas clear, holds the entries where it clears, keeps the window wires, and leaves every wire
off the registers clear. -/
def AddOk (aenv : ArrEnv) (v : String → Nat) (dim m a d : Nat) : Prop :=
  ∀ T : Word, (∀ w, w < iqQ v ∨ dim ≤ w → T w = iqW v d a w) →
  let S := iqS aenv falseTape v m
  stepsP S T ∧ (∀ i < v "wWin" - 1, stepsT S T (iqAnc v + i) = false) ∧
    AffHold aenv falseTape (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa") (v "delta") (v "tauz")
      (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid") (v "hwid")
      (v "bRec") (v "bRpl") (v "bSq") (v "nb" + 2) (iqZw v) m (2 ^ v "w0" + m * 2 ^ v "wWin")
      (iqQ v + iqRec v (m + 1)) (iqSg v) (iqTc v) T ∧
    (∀ i < v "w0", stepsT S T (iqXw v + i) = T (iqXw v + i)) ∧
    ∀ w < iqQ v, ¬ iqKeep v w → ¬ iqWin v w → ¬ (iqAnc v ≤ w ∧ w < iqAnc v + (v "wWin" - 1)) →
      stepsT S T w = false

/-- **The point addition's step**: the chain's data, the window wires and the cleared ancillas
clear. -/
noncomputable def addNx (aenv : ArrEnv) (v : String → Nat) (m a d : Nat) : Nat :=
  regVal 0 (iqQ v) (fun w ↦
    if iqWin v w ∨ (iqAnc v ≤ w ∧ w < iqAnc v + (v "wWin" - 1)) then false
    else stepsT (iqS aenv falseTape v m) (iqW v d a) w)

/-! ## What a point addition is to compute -/

/-- The modulus `2^nb − cc`. -/
def iqP (v : String → Nat) : Nat := 2 ^ v "nb" - v "cc"

/-- The data of a clean word whose registers hold the point `(x, y)`, the flag set. -/
def ptData (v : String → Nat) (x y : Nat) : Nat := 2 ^ iqCtl v + 2 ^ (v "nb" + 1) * x + y

/-- **The affine sum** of the points `(x, y)` and `(tx, ty)` modulo `p`, reduced: the slope
`(y − ty)/(x − tx)`, `x₃ = ℓ² − x − tx`, `y₃ = ℓ·(x − x₃) − y`. -/
noncomputable def affSum (p x y tx ty : Nat) : Nat × Nat :=
  let l : ZMod p := ((y : ZMod p) - ty) * ((x : ZMod p) - tx)⁻¹
  let x₃ : ZMod p := l ^ 2 - x - tx
  (x₃.val, (l * ((x : ZMod p) - x₃) - y).val)

/-- **Window `m + 1` computes exactly**: its data is a point `(x, y)` in reduced coordinates whose
`x` is not the table entry's, and its step is the reduced affine sum with the entry
`(Tx[tOff + a], Ty[tOff + a])`. -/
def AddExact (aenv : ArrEnv) (v : String → Nat) (m a d : Nat) : Prop :=
  ∃ x y, x < iqP v ∧ y < iqP v ∧ d = ptData v x y ∧
    (x : ZMod (iqP v)) ≠ (tableOf aenv "Tx" (2 ^ v "w0" + m * 2 ^ v "wWin" + a) : ZMod (iqP v)) ∧
    addNx aenv v m a d = ptData v
      (affSum (iqP v) x y (tableOf aenv "Tx" (2 ^ v "w0" + m * 2 ^ v "wWin" + a))
        (tableOf aenv "Ty" (2 ^ v "w0" + m * 2 ^ v "wWin" + a))).1
      (affSum (iqP v) x y (tableOf aenv "Tx" (2 ^ v "w0" + m * 2 ^ v "wWin" + a))
        (tableOf aenv "Ty" (2 ^ v "w0" + m * 2 ^ v "wWin" + a))).2

/-! ## The model -/

/-- **The model the runs define.** -/
noncomputable def iqMdl (aenv : ArrEnv) (v : String → Nat) (dim : Nat) : IqModel Nat where
  dat z := z % 2 ^ iqQ v
  rest z := z / 2 ^ iqQ v
  Cl := iqCl v
  G k a d := match k with
    | 0 => True
    | m + 1 => AddOk aenv v dim m a d ∧ AddExact aenv v m a d
  nx k a d := match k with
    | 0 => firstNx aenv v a d
    | m + 1 => addNx aenv v m a d

/-! ## The clean start and the words' parts -/

/-- **The word after the flag's flip is clean.** -/
theorem iq_init (aenv : ArrEnv) (v : String → Nat) (dim : Nat) :
    (iqMdl aenv v dim).Cl 0 (2 ^ iqCtl v) := by
  refine ⟨fun w _ hk ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Nat.testBit_two_pow]
    exact decide_eq_false fun h ↦ hk (Or.inr h.symm)
  · rw [Nat.testBit_two_pow]
    exact decide_eq_false fun h ↦ by simp only [iqRec] at hw; unfold iqCtl iqQ iqXw at *; omega

/-- **A word is its data and its rest.** -/
theorem iq_inj (aenv : ArrEnv) (v : String → Nat) (dim z z' : Nat)
    (hd : (iqMdl aenv v dim).dat z = (iqMdl aenv v dim).dat z')
    (hr : (iqMdl aenv v dim).rest z = (iqMdl aenv v dim).rest z') : z = z' := by
  change z % 2 ^ iqQ v = z' % 2 ^ iqQ v at hd
  change z / 2 ^ iqQ v = z' / 2 ^ iqQ v at hr
  rw [← Nat.mod_add_div z (2 ^ iqQ v), ← Nat.mod_add_div z' (2 ^ iqQ v), hd, hr]

/-! ## The first window -/

/-- **The model reads the first lookup.**  On a word of `dim` wires above the readout's records,
the clean word's ancillas and records are clear, and the word the lookup leaves is clean before
the next window, its data the step `firstNx`, its rest the outcomes over the rest before. -/
theorem iq_first (aenv : ArrEnv) (v : String → Nat) (dim : Nat) (hnb : v "nb" ≤ v "gM")
    (hdim : iqR0 v + iqNE v ≤ dim) : IqFirst dim aenv v (iqMdl aenv v dim) := by
  have hrb : 2 ^ v "w0" - 1 ≤ iqRb v := by unfold iqRb; omega
  refine ⟨fun z hz ↦ ⟨fun i hi ↦ hz.1 _ (by unfold iqAnc iqQ iqXw; omega) ?_, fun j _ ↦
    hz.2 _ (by simp only [iqRec]; omega)⟩, ?_⟩
  · rintro (h | h)
    · unfold iqAnc iqXw at h; omega
    · unfold iqAnc iqCtl at h; omega
  refine ⟨fun o r ↦ regVal 0 (dim - iqQ v) (fun j ↦ if j < 2 ^ v "w0" - 1 then o j
    else r.testBit j), fun o a z z' _ hz _ hcl _ hz' hbits ↦ ?_⟩
  -- every bit of the word the lookup leaves
  have hall : ∀ w, z'.testBit w = firstBits aenv v o a z w := fun w ↦ by
    by_cases hw : w < dim
    · exact hbits w hw
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by omega)
        (by omega))), firstBits, ite_eq_right (by unfold iqR0 at hdim; omega),
        ite_eq_right (by unfold iqR0 iqQ at hdim; omega), ite_eq_right (by unfold iqR0 iqQ at hdim; omega),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega)
          (by omega)))]
  refine ⟨⟨fun w hw hk ↦ ?_, fun w hw ↦ ?_⟩, ?_, ?_⟩
  · rw [hall, firstBits, ite_eq_right (by omega), ite_eq_right (fun h ↦ hk (Or.inl (by omega))),
      ite_eq_right (fun h ↦ hk (Or.inl (by omega)))]
    exact hcl.1 w hw hk
  · simp only [iqRec, Nat.zero_mul, Nat.add_zero] at hw
    rw [hall, firstBits, ite_eq_right (by omega), ite_eq_right (by unfold iqQ at hw; omega),
      ite_eq_right (by unfold iqQ at hw; omega)]
    exact hcl.2 w (by simp only [iqRec]; omega)
  · show z' % 2 ^ iqQ v = firstNx aenv v a (z % 2 ^ iqQ v)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < iqQ v
    · rw [decide_eq_true hi, Bool.true_and, firstNx, regVal_testBit 0 _ hi, Nat.zero_add, hall]
      have hc : iqCtl v < iqQ v := by unfold iqCtl iqQ iqXw; omega
      simp only [firstBits, ite_eq_right (show ¬ (iqQ v ≤ i ∧ i < iqQ v + (2 ^ v "w0" - 1)) by omega),
        Nat.testBit_mod_two_pow, decide_eq_true hi, decide_eq_true hc, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, firstNx, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (regVal_lt _ _ _) (Nat.pow_le_pow_right (by omega) (by omega)))]
  · show z' / 2 ^ iqQ v = _
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow]
    show z'.testBit (j + iqQ v) = (regVal 0 (dim - iqQ v) (fun j ↦ if j < 2 ^ v "w0" - 1 then o j
      else (z / 2 ^ iqQ v).testBit j)).testBit j
    by_cases hj : j < dim - iqQ v
    · rw [regVal_testBit 0 _ hj, Nat.zero_add, hall, firstBits, Nat.testBit_div_two_pow]
      by_cases hj2 : j < 2 ^ v "w0" - 1
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hj2, show j + iqQ v - iqQ v = j by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hj2, ite_eq_right (by unfold iqQ; omega),
          ite_eq_right (by unfold iqQ; omega)]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by omega)
        (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (regVal_lt _ _ _)
        (Nat.pow_le_pow_right (by omega) (by omega)))]

#verify_clean iq_init
#verify_clean iq_inj
#verify_clean iq_first

end FormalRV.Audit.IonQ.Compilation.Exact
