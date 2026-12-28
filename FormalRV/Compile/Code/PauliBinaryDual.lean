import FormalRV.Compile.Code.DeclaredLogicalMatrices
import FormalRV.Compile.Code.CodeRankCertificate

/-!
# Binary linear duals as Pauli commutation duals

This module interprets a binary linear dual as a Pauli commutation dual by exchanging its X/Z
halves: `word` turns a binary vector into a Pauli string, and `commutes_iff` shows that it commutes
with a dense code operator exactly when the binary dot product with the operator's support vector
vanishes (via `dot_overlap`).
-/

namespace FormalRV.Compile.PauliBinaryDual

open FormalRV.QParamQEC.Syntax FormalRV.Framework.PauliSem FormalRV.PPM.Prog
open CodeInterpretation CodeRankCertificate
open scoped BigOperators

def low (i : Fin n) : Fin (2 * n) := ⟨i.val, by omega⟩
def high (i : Fin n) : Fin (2 * n) := ⟨n + i.val, by omega⟩

def letter (x z : ZMod 2) : Pauli :=
  if x = 0 then (if z = 0 then .I else .Z) else (if z = 0 then .X else .Y)

def word (d : BinaryVector n) : PauliString :=
  ⟨.plus, List.ofFn (fun i : Fin n ↦ letter (d (high i)) (d (low i)))⟩

theorem word_width (d : BinaryVector n) : (word d).ops.length = n := by simp [word]

private theorem dot_split (d v : BinaryVector n) :
    dot d v = ∑ i : Fin n, (d (low i) * v (low i) + d (high i) * v (high i)) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by omega))
  have he := e.sum_comp (fun j ↦ d j * v j)
  change (∑ j, d j * v j) = _
  rw [← he, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private def xbit : Option PKind → ZMod 2
  | none => 0
  | some k => if k != .z then 1 else 0

private def zbit : Option PKind → ZMod 2
  | none => 0
  | some k => if k != .x then 1 else 0

private def physicalLetter : Option PKind → Pauli
  | none => .I
  | some k => kindPauli k

private theorem local_overlap (x z : ZMod 2) (p : Option PKind) :
    z * xbit p + x * zbit p =
      if !(letter x z).commutes (physicalLetter p) then (1 : ZMod 2) else 0 := by
  fin_cases x <;> fin_cases z <;> cases p with
  | none => decide
  | some p => cases p <;> decide

private theorem count_sum {A : Type*} (xs : List A) (p : A → Bool) :
    (xs.countP p : ZMod 2) = (xs.map (fun a ↦ if p a then (1 : ZMod 2) else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases hp : p a <;> simp [hp, ih, add_comm]

theorem dot_overlap (d : BinaryVector n) (op : CodeOper) :
    dot d (supportVector n op) =
      (((word d).ops.zip (denseOper n op).ops).countP
        (fun ab ↦ !ab.1.commutes ab.2) : ZMod 2) := by
  have hz : (word d).ops.zip (denseOper n op).ops =
      List.ofFn (fun i : Fin n ↦ (letter (d (high i)) (d (low i)),
        physicalLetter (op.letter i.val))) := by
    apply List.ext_getElem
    · simp [word, denseOper]
    · intro i hi hj
      simp [word, denseOper, physicalLetter]
      cases op.letter i <;> rfl
  rw [hz, count_sum, List.map_ofFn, List.sum_ofFn, dot_split]
  apply Finset.sum_congr rfl
  intro i _
  have hl : supportVector n op (low i) = xbit (op.letter i.val) := by
    simp [supportVector, low, Nat.mod_eq_of_lt i.isLt, xbit]
    cases op.letter i.val <;> rfl
  have hh : supportVector n op (high i) = zbit (op.letter i.val) := by
    have hni : ¬n + i.val < n := by omega
    simp [supportVector, high, hni, Nat.mod_eq_of_lt i.isLt, zbit]
    cases op.letter i.val <;> rfl
  rw [hl, hh]
  exact local_overlap _ _ _

theorem commutes_iff (d : BinaryVector n) (op : CodeOper) :
    (word d).commutes (denseOper n op) = true ↔ dot d (supportVector n op) = 0 := by
  rw [dot_overlap, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
  simp [PauliString.commutes]

#verify_clean word_width
#verify_clean dot_overlap
#verify_clean commutes_iff

end FormalRV.Compile.PauliBinaryDual
