import FormalRV.QParamSpec.QParam.QParamAst
import FormalRV.Verifier.ProofGate

/-!
# Decidable equality of specification expressions

This module gives decidable equality for checking parsed specification transformations: `exprBeq` and
`listBeq` compare expressions, and the `BEq`, `LawfulBEq` and `DecidableEq` instances for `SExpr` follow.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecSyntaxEquality

open FormalRV.QParamSpec.QParamSpec

mutual
def exprBeq (a b : SExpr) : Bool :=
  match a, b with
  | .var s, .var s' => (s == s')
  | .lit n, .lit n' => (n == n')
  | .neg a, .neg a' => (exprBeq a a')
  | .sqrt a, .sqrt a' => (exprBeq a a')
  | .log2 a, .log2 a' => (exprBeq a a')
  | .exp a, .exp a' => (exprBeq a a')
  | .sin a, .sin a' => (exprBeq a a')
  | .cos a, .cos a' => (exprBeq a a')
  | .isqrt a, .isqrt a' => (exprBeq a a')
  | .ilog2 a, .ilog2 a' => (exprBeq a a')
  | .floorE a, .floorE a' => (exprBeq a a')
  | .add a b, .add a' b' => (exprBeq a a') && (exprBeq b b')
  | .sub a b, .sub a' b' => (exprBeq a a') && (exprBeq b b')
  | .mul a b, .mul a' b' => (exprBeq a a') && (exprBeq b b')
  | .div a b, .div a' b' => (exprBeq a a') && (exprBeq b b')
  | .fdiv a b, .fdiv a' b' => (exprBeq a a') && (exprBeq b b')
  | .mod a b, .mod a' b' => (exprBeq a a') && (exprBeq b b')
  | .pow a b, .pow a' b' => (exprBeq a a') && (exprBeq b b')
  | .shr a b, .shr a' b' => (exprBeq a a') && (exprBeq b b')
  | .max a b, .max a' b' => (exprBeq a a') && (exprBeq b b')
  | .min a b, .min a' b' => (exprBeq a a') && (exprBeq b b')
  | .xor a b, .xor a' b' => (exprBeq a a') && (exprBeq b b')
  | .omega a b, .omega a' b' => (exprBeq a a') && (exprBeq b b')
  | .sum v bound body, .sum v' bound' body' => (v == v') && (exprBeq bound bound') && (exprBeq body body')
  | .prod v bound body, .prod v' bound' body' => (v == v') && (exprBeq bound bound') && (exprBeq body body')
  | .pi, .pi => true
  | .iota, .iota => true
  | .idx name i, .idx name' i' => (name == name') && (exprBeq i i')
  | .amp name i, .amp name' i' => (name == name') && (exprBeq i i')
  | .app f args, .app f' args' => (f == f') && (listBeq args args')
  | .appFun f args x, .appFun f' args' x' => (f == f') && (listBeq args args') && (exprBeq x x')
  | .bandRead sp lo hi stride, .bandRead sp' lo' hi' stride' => (sp == sp') && (exprBeq lo lo') && (exprBeq hi hi') && (exprBeq stride stride')
  | .iteCmp op l r a b, .iteCmp op' l' r' a' b' => (op == op') && (exprBeq l l') && (exprBeq r r') && (exprBeq a a') && (exprBeq b b')
  | _, _ => false
termination_by structural a

def listBeq (a b : List SExpr) : Bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => exprBeq x y && listBeq xs ys
  | _, _ => false
termination_by structural a
end

set_option maxHeartbeats 2000000 in
private theorem beq_iff_eq (a : SExpr) : ∀ b, exprBeq a b = true ↔ a = b := by
  induction a using SExpr.rec
    (motive_2 := fun xs => ∀ ys, listBeq xs ys = true ↔ xs = ys) with
  | nil ys => cases ys <;> rw [listBeq.eq_def] <;> simp
  | cons head tail ih it ys => cases ys <;> rw [listBeq.eq_def] <;> simp_all [and_assoc]
  | _ => intro b; cases b <;> rw [exprBeq.eq_def] <;> simp_all [and_assoc]

instance : BEq SExpr := ⟨exprBeq⟩

instance : LawfulBEq SExpr where
  eq_of_beq := fun h => (beq_iff_eq _ _).mp h
  rfl := (beq_iff_eq _ _).mpr rfl

instance : DecidableEq SExpr := fun a b =>
  decidable_of_iff (exprBeq a b = true) (beq_iff_eq a b)

deriving instance DecidableEq for SProp'
deriving instance DecidableEq for Band
deriving instance DecidableEq for Writer
deriving instance DecidableEq for Ket
deriving instance DecidableEq for Assertion
deriving instance DecidableEq for Outcomes
deriving instance DecidableEq for SpecBlock

#verify_clean beq_iff_eq

end FormalRV.QParamSpecPPM.SpecSyntaxEquality
