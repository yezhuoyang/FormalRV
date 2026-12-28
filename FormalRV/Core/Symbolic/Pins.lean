import FormalRV.Core.Symbolic.Poly
import FormalRV.Verifier.ProofGate

/-!
# Proof gate and shape pins of the `NExpr` normal form

This module runs the proof gate (`#verify_clean`) on the normal-form soundness theorems `norm_eval`,
`eq_of_norm_eq`, `canon_eval` and `le_of_norm_le`, and pins what `norm` does on the shapes of
`docs/design/SYMBOLIC_ARITHMETIC_PLAN.md`, so that a rule change shows up as a failing pin. The pins
check that the Grover guard indicator `1 - (1 - (rec + n + 1))` folds to the literal `1`, that like
terms collect in any spelling, that `2^(w+1)` is `2·2^w` (decision D1), that literal arithmetic
folds, that what must not fold does not (`a - b + b` is not `a` in ℕ, a symbolic `ifLt` stays), that
the conservative order `Poly.le?` decides the expected comparisons, and that `norm` is idempotent
after `Poly.toExpr`. The pins run in the interpreter with `#guard`; the indicator and like-term
folds are also checked in the kernel with `decide`.
-/

namespace FormalRV.Core.Symbolic

#verify_clean norm_eval
#verify_clean eq_of_norm_eq
#verify_clean canon_eval
#verify_clean le_of_norm_le

open FormalRV.Core.Symbolic.NExpr

private def v (s : String) : NExpr := .var s
private def n (k : Nat) : NExpr := .lit k

/-- The Grover guard indicator, `@(1 - (1 - (rec + n + 1)))*26000 + …`. -/
private def indicator : NExpr := .sub (n 1) (.sub (n 1) (.add (.add (v "rec") (v "n")) (n 1)))

#guard norm indicator = [([], 1)]

-- The whole guarded term folds to its weight.
#guard norm (.mul indicator (n 26000)) = [([], 26000)]

-- A guard whose argument may be zero does not fold: `1 - (1 - (rec + n - 1))` stays an atom.
#guard (norm (.sub (n 1) (.sub (n 1) (.sub (.add (v "rec") (v "n")) (n 1))))).length = 1
#guard norm (.sub (n 1) (.sub (n 1) (.sub (.add (v "rec") (v "n")) (n 1)))) ≠ [([], 1)]

-- Like terms collect, in any spelling.
#guard norm (.add (.mul (v "a") (v "p")) (.mul (v "a") (v "q")))
     = norm (.mul (v "a") (.add (v "p") (v "q")))
#guard norm (.add (.add (.mul (v "m") (n 144)) (.mul (v "m") (n 9))) (.mul (n 144) (v "m")))
     = norm (.mul (n 297) (v "m"))

-- The Gidney record width, two spellings of the same prefix sum.
#guard norm (.add (.add (v "cb") (.mul (v "W1") (.sub (.sub (.add (.pow (n 2) (v "w1")) (.mul (n 2) (v "D"))) (v "w1")) (n 2))))
                  (.mul (.sub (v "D") (v "cl")) (.sub (.add (v "D") (v "cl")) (n 2))))
     = norm (.add (.add (.mul (.sub (.add (v "D") (v "cl")) (n 2)) (.sub (v "D") (v "cl")))
                        (.mul (.sub (.sub (.add (.mul (n 2) (v "D")) (.pow (n 2) (v "w1"))) (v "w1")) (n 2)) (v "W1")))
                  (v "cb"))

-- Decision D1: the constant part of an exponent splits off.
#guard norm (.pow (n 2) (.add (v "w") (n 1))) = norm (.mul (n 2) (.pow (n 2) (v "w")))
#guard norm (.pow (n 2) (.mul (n 2) (v "w3"))) = [([(.pow (n 2) (.mul (n 2) (v "w3")), 1)], 1)]

-- Literal arithmetic folds.
#guard norm (.div (.mul (n 2) (v "w")) (n 2)) = norm (v "w")
#guard norm (.mod (.mul (n 6) (v "w")) (n 3)) = []
#guard norm (.div (.add (v "a") (n 1)) (n 0)) = []
#guard norm (.mod (v "a") (n 0)) = norm (v "a")
#guard norm (.pow (.add (v "a") (n 1)) (n 2)) = norm (.add (.add (.mul (v "a") (v "a")) (.mul (n 2) (v "a"))) (n 1))

-- What must not fold.
#guard norm (.add (.sub (v "a") (v "b")) (v "b")) ≠ norm (v "a")
#guard norm (.sub (.add (v "a") (v "b")) (v "b")) = norm (v "a")
#guard norm (.sub (.sub (v "a") (v "b")) (v "c")) = norm (.sub (v "a") (.add (v "b") (v "c")))
#guard (norm (.ifLt (v "i") (v "n") (v "i") (.add (v "anc") (.sub (v "i") (v "n"))))).length = 1
#guard norm (.ifLt (v "i") (.add (v "i") (n 1)) (v "a") (v "b")) = norm (v "a")
#guard norm (.ifLt (.add (v "i") (n 1)) (v "i") (v "a") (v "b")) = norm (v "b")

-- The conservative order.
#guard Poly.le? (norm (.add (v "cb") (v "w"))) (norm (.add (.add (v "cb") (v "w")) (v "x"))) = true
#guard Poly.le? (norm (v "cb")) (norm (.add (.mul (n 3) (v "cb")) (n 1))) = true
#guard Poly.le? (norm (.add (v "cb") (n 1))) (norm (v "cb")) = false

-- Idempotence on the shapes above.
#guard norm (Poly.toExpr (norm indicator)) = norm indicator
#guard let e := NExpr.add (.add (v "cb") (.mul (v "W1") (.sub (.sub (.add (.pow (n 2) (v "w1")) (.mul (n 2) (v "D"))) (v "w1")) (n 2))))
                  (.mul (.sub (v "D") (v "cl")) (.sub (.add (v "D") (v "cl")) (n 2)))
       norm (Poly.toExpr (norm e)) = norm e

-- The kernel path: the same fold, checked by `decide`, not by the interpreter.
example : norm indicator = [([], 1)] := by decide

example : norm (.add (.mul (v "a") (v "p")) (.mul (v "a") (v "q")))
        = norm (.mul (v "a") (.add (v "p") (v "q"))) := by decide

end FormalRV.Core.Symbolic
