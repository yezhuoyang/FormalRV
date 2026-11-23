import FormalRV.Audit.AliceBob.Semantic.Clean.Lookup

/-!
# Clean targets in `AliceBob.prog`: the layout of the register

The program's Toffolis write the carries of its three adder registers and the power-product band;
`Lay.Z` is that set of lanes, at the layout `Lay` the row's `requires` places them by (`Lay.Ok`).
The gadgets above the library meet coarse contracts (`Know.coarse` of `AndClean`): from a state
with their lanes and record window at `0` (`Lay.W`), every qubit and every record they write is
forgotten (`Lay.R`: the window, and the records from `recBase` on), and the lanes are known at `0`
again.  `Lay.Env` says the program's environment reads the layout's parameters under their names;
the gadgets that read them (`Clean/Tail`, `Clean/OnePrime`, `Clean/Modexp`, `Clean/Program`) take
it as a hypothesis, and `Compilation/CatEndToEnd` gives it from the row's parameter values.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

/-- The layout of the register of `AliceBob.prog`: the parameters its lanes are placed by. -/
structure Lay where
  D : Nat
  cl : Nat
  f : Nat
  ell : Nat
  W1 : Nat
  w1 : Nat
  w3 : Nat
  W3b : Nat
  w4 : Nat
  W4 : Nat
  W3a : Nat
  dlogBase : Nat
  accBase : Nat
  resBase : Nat
  helpBase : Nat
  addrBase : Nat
  ppBase : Nat
  top : Nat
  recBase : Nat

/-- The layout facts of the row's `requires` that the lanes need. -/
structure Lay.Ok (L : Lay) : Prop where
  hcl : 2 ≤ L.cl
  hclD : L.cl ≤ L.D
  hf : 1 ≤ L.f
  hell : 2 ≤ L.ell
  hdlog : L.dlogBase + 3 * (L.D + 2) ≤ L.accBase
  hacc : L.accBase + 3 * (L.f + 2) ≤ L.resBase
  hres : L.resBase + 3 * (L.ell + 2) ≤ L.helpBase
  hhelp : L.helpBase + 3 * (L.ell + 2) ≤ L.addrBase
  haddr : L.addrBase ≤ L.ppBase
  hpp : L.ppBase ≤ L.top
  hrec : L.top ≤ L.recBase
  hw1 : 2 ≤ L.w1
  hw3 : 2 ≤ L.w3
  hw4 : 2 ≤ L.w4
  ha1 : L.addrBase + L.w1 ≤ L.ppBase
  ha3 : L.addrBase + 2 * L.w3 ≤ L.ppBase
  ha4 : L.addrBase + L.w4 ≤ L.ppBase
  hp1 : L.ppBase + 2 ^ L.w1 ≤ L.top
  hp3 : L.ppBase + 2 ^ (2 * L.w3) ≤ L.top
  hp4 : L.ppBase + 2 ^ L.w4 ≤ L.top
  hres3 : L.resBase + 3 * (L.W3b * L.w3) ≤ L.helpBase
  hres4 : L.resBase + 3 * (L.W4 * L.w4) ≤ L.addrBase
  hW3a : 2 ≤ L.W3a

/-- **The lanes some Toffoli of the program writes**: the carries of the dlog register
(`x < D - 1`), of the accumulator (`x ≤ f`), of the helper register (`x ≤ ell`), and the band of
the power products `[ppBase, top)`. -/
def Lay.Z (L : Lay) (w : Nat) : Bool :=
  decide ((L.dlogBase ≤ w ∧ w < L.dlogBase + 3 * (L.D - 1) ∧ (w - L.dlogBase) % 3 = 2) ∨
    (L.accBase ≤ w ∧ w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨
    (L.helpBase ≤ w ∧ w < L.helpBase + 3 * (L.ell + 1) ∧ (w - L.helpBase) % 3 = 2) ∨
    (L.ppBase ≤ w ∧ w < L.top))

/-- The records a gadget writes: its window `[cb, e)` and every record from `recBase` on. -/
def Lay.R (L : Lay) (cb e : Nat) (w : Nat) : Bool := decide ((cb ≤ w ∧ w < e) ∨ L.recBase ≤ w)

/-- The window of a gadget: its lanes and its records `[cb, e)`. -/
def Lay.W (L : Lay) (cb e : Nat) (w : Nat) : Bool := L.Z w || decide (cb ≤ w ∧ w < e)

/-- The arithmetic of a layout goal. -/
macro "lay_tac" : tactic => `(tactic| (
  intro w hw
  simp only [Lay.Z, Lay.R, Lay.W, Bool.or_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le,
    Bool.false_eq_true, or_false, false_or] at hw ⊢
  first
    | omega
    | ((try casesm* _ ∨ _) <;> (try constructorm* _ ∧ _) <;> omega)))

/-- Unfold a state built from a start `K` into arithmetic on wire indices. -/
syntax "deep_simp" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| deep_simp $[$loc]?) => `(tactic| simp only [Know.coarse, Know.forget_bits,
      Know.zeroOn_bits, Know.setBit_bits, Know.forget_pars, Know.zeroOn_pars, Know.setBit_pars,
      ppSt_bits, ppSt_pars, Lay.Z, Lay.R, Lay.W, Bool.or_eq_true, Bool.or_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Nat.zero_add] $[$loc]?)

/-- A known-`0` goal at one wire, from `h : ZeroOn K (L.W cb e)`. -/
syntax "lbit_close" term : tactic
macro_rules
  | `(tactic| lbit_close $h) => `(tactic| first
      | omega
      | rfl
      | trivial
      | (apply $h; simp only [Lay.W, Lay.Z, Bool.or_eq_true, decide_eq_true_eq]; omega)
      | (refine ⟨?_, ?_⟩ <;> lbit_close $h)
      | (left; lbit_close $h)
      | (right; lbit_close $h))

/-- The program's environment reads the layout's parameters under their names. -/
structure Lay.Env (L : Lay) (env : VarEnv) (ae : ArrEnv) : Prop where
  D : (GExpr.var "D").eval env ae = L.D
  cl : (GExpr.var "cl").eval env ae = L.cl
  f : (GExpr.var "f").eval env ae = L.f
  ell : (GExpr.var "ell").eval env ae = L.ell
  W1 : (GExpr.var "W1").eval env ae = L.W1
  w1 : (GExpr.var "w1").eval env ae = L.w1
  w3 : (GExpr.var "w3").eval env ae = L.w3
  W3b : (GExpr.var "W3b").eval env ae = L.W3b
  w4 : (GExpr.var "w4").eval env ae = L.w4
  W4 : (GExpr.var "W4").eval env ae = L.W4
  W3a : (GExpr.var "W3a").eval env ae = L.W3a
  dlogBase : (GExpr.var "dlogBase").eval env ae = L.dlogBase
  accBase : (GExpr.var "accBase").eval env ae = L.accBase
  resBase : (GExpr.var "resBase").eval env ae = L.resBase
  helpBase : (GExpr.var "helpBase").eval env ae = L.helpBase
  addrBase : (GExpr.var "addrBase").eval env ae = L.addrBase
  ppBase : (GExpr.var "ppBase").eval env ae = L.ppBase
  top : (GExpr.var "top").eval env ae = L.top
  recBase : (GExpr.var "recBase").eval env ae = L.recBase

end FormalRV.Audit.AliceBob.Semantic.Clean
