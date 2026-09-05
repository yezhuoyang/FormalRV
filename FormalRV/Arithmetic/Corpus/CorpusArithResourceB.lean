/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceB — ★★★★★
  **THE RESOURCE COLUMN FOR THE `gidney.prog` CASCADES — the PARAMETRIC rows.**

  ★ `CorpusArithResource` closed the ALL-LITERAL rows: a body that is a fixed list of primitives,
  a cost that is `rfl`.  Every row here has a `clifford` that MOVES WITH `n` (`3*n - 1`,
  `3*n - 3`, `4*n - 1`, `4*n - 3`, `8*n - 6`), so none of them is `rfl` and each needs a loop
  rule or a `cost_seq`.

  ★ WHY A SEPARATE FILE, AGAIN.  `Corpus/CorpusArithGidney.lean` is owned by another lane and is
  being edited concurrently; declaring this file's own `prog_env` / `qparmspec_def` is a re-read of
  the same text, not a second source.  Same reason `CorpusArithResource` exists.

  ⚠⚠ **NO NEW LOOP INDUCTION IS WRITTEN HERE.**  Three shapes appear and all three are handled by
  rules that already exist:
    * ASCENDING, head cell differs  → `FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest`
      (itself `Core.Ledger.unrollAsc_head_rest` at the `Cost` carrier);
    * ASCENDING, constant cell      → `Grover.cost_unrollAsc_const`;
    * DESCENDING                    → `ExE.unrollDown_eq_unrollAsc_rev` (the reflection),
      `unrollAsc_succ` (peel the LAST cell, which after reflection is the `j = 0` cell) and
      `unrollAsc_congr` (below the trip count the reflected index is `(m-1-k)+1`, i.e. NEVER
      zero, so the reflected prefix has a CONSTANT cell and the constant rule applies).
      ★ The reflection is what makes this possible without a fourth rule: a descending loop has
      no seed-independent peel, so its special cell cannot be reached from the `downFrom` side.

  ⚠ **THE `n` OF EVERY PARAMETRIC ROW IS WRITTEN `m+1` OR `m+2`, AND THAT IS THE ROW'S OWN
  `requires`.**  `gidForwardProp` / `gidPropRevPatched` say `requires 0 < n`; `gidForwardFull` /
  `gidForwardFullRevPatched` / `gidAdder` say `requires 2 ≤ n`.  Writing the width in that shape is
  what lets `elabAt` decide the loop's head cell — and it also DISSOLVES the `SExpr.sub`: the
  declared `3*n - 1` is TRUE subtraction over ℂ while `Cost.cliff` is ℕ, and at `n = m+1` the ℕ
  side is already `3*m+2`, so the two meet by `ring` with no `Nat.cast_sub` side condition.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops` and `qubits`
  dispatch to `True`.  The `trivial`s below are one per line so that stays visible: those keys are
  DECORATION, not claims.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Examples.MeasAdder.Resource
import FormalRV.QParam.ExE_Loops
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceB

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

set_option maxHeartbeats 2000000

/-! ## §1 THE FILE, AS A PARSE -/

prog_env gbG from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
qparmspec_defs gbGD from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"

qparmspec_def rLast     from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidLast"
qparmspec_def rLastRev  from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidLastRev"
qparmspec_def rFwdProp  from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardProp"
qparmspec_def rFwdFull  from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardFull"
qparmspec_def rPropRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidPropRevPatched"
qparmspec_def rFullRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardFullRevPatched"
qparmspec_def rAdder    from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidAdder"

/-! ## §2 TWO `SExpr` VALUE ARMS — the only arithmetic the five parametric columns need

★ Every `resource` entry in this lane is `a * n` or `a * n - b`.  Naming the two shapes once means
each column below is five one-liners and the `Nat`-to-`ℂ` step is stated in ONE place instead of
nine.  ⚠ `SExpr.sub` is TRUE subtraction over ℂ; the hypothesis `a * N = r + b` is what says the
declared expression does not go negative at this `N`, and it is discharged by `omega` at each site
from the row's own `requires`. -/

theorem evalF_lin (de : DefEnv) (F : Nat) (c : Ctx) (a N r : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (h : a * N = r) :
    SExpr.evalF de F c (SExpr.mul (SExpr.lit a) (SExpr.var "n")) = ((r : ℕ) : ℂ) := by
  rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]
  exact_mod_cast h

theorem evalF_lin_sub (de : DefEnv) (F : Nat) (c : Ctx) (a b N r : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (h : a * N = r + b) :
    SExpr.evalF de F c (SExpr.sub (SExpr.mul (SExpr.lit a) (SExpr.var "n")) (SExpr.lit b))
      = ((r : ℕ) : ℂ) := by
  rw [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, evalF_lit_any, hn]
  have hc : ((a : ℕ) : ℂ) * ((N : ℕ) : ℂ) = ((r : ℕ) : ℂ) + ((b : ℕ) : ℂ) := by
    exact_mod_cast h
  rw [hc]; ring

theorem evalF_n (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    SExpr.evalF de F c (SExpr.var "n") = ((N : ℕ) : ℂ) := by
  rw [evalF_var_any]; exact hn


/-! ## §3 ★★★★★ `gidLast` AND `gidLastRev` — the two rows `CorpusArithResource` DEFERRED

⚠⚠ **THE DEFERRAL WAS BEATABLE, AND THE REASON IS THE ARGUMENT SHAPE, NOT A TACTIC.**  Both bodies
are guarded by `if i ≠ 0`, and `f8626f62` recorded them as needing `elab_ite_true` applied by hand.
They do not: at the argument `GExpr.lit (m+1)` the elaborator's own `GPred.eval` sees
`Nat.beq (Nat.succ m) 0`, which reduces to `false` STRUCTURALLY, so the branch is taken during
elaboration and the whole cost is `rfl` — at a SYMBOLIC fuel `F+6` as well as a literal one.
★ What is NOT provable is the same statement at a symbolic `i`: the guard genuinely drops a `CX`
at `i = 0`, so the row is claimed exactly where its `requires 1 ≤ i` puts it. -/

theorem glast_resource_is_the_parse :
    rLast.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 2),
         (ResKey.qubits, SExpr.lit 4)] := rfl

theorem glast_resource_is_not_empty : rLast.resource ≠ [] := by
  rw [glast_resource_is_the_parse]; simp

theorem glast_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+6) env
        (Circ.call "gidLast" [GExpr.lit (m+1)] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := rfl

/-- ⚠⚠ **THE GUARD IS LOAD-BEARING, MEASURED.**  At `i = 0` the SAME gadget prices at `clifford 0`,
    which is NOT the declared `1`.  So `glast_cost` is not merely stated at `m+1` for convenience:
    a symbolic-`i` version would be FALSE, and the row's `requires 1 ≤ i` is what makes it true. -/
theorem glast_cost_at_zero_is_one_less (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] 6 env
        (Circ.call "gidLast" [GExpr.lit 0] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } := rfl

theorem glast_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rLast gbGD F c { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [glast_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`, at an ARBITRARY `Cost`. -/
theorem glast_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK rLast gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ rLast.resource := by
    rw [glast_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gbGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — the `i = 0` price really is refused by the `i ≥ 1` row. -/
theorem glast_refutes_the_zero_trip_price (F : Nat) (c : Ctx) :
    ¬ specCostOK rLast gbGD F c { t := 7, toff := 1, cliff := 0, rot := 0, meas := 0 } :=
  glast_refutes_a_wrong_clifford F c _ (by decide)

theorem glastrev_resource_is_the_parse :
    rLastRev.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 2),
         (ResKey.qubits, SExpr.lit 4)] := rfl

theorem glastrev_resource_is_not_empty : rLastRev.resource ≠ [] := by
  rw [glastrev_resource_is_the_parse]; simp

theorem glastrev_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+6) env
        (Circ.call "gidLastRev" [GExpr.lit (m+1)] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := rfl

theorem glastrev_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rLastRev gbGD F c { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [glastrev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem glastrev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK rLastRev gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ rLastRev.resource := by
    rw [glastrev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gbGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)


/-! ## §4 THE CELLS OF THE TWO CASCADE LOOPS, PRICED

★ Each is the `.prog`'s own `if i ≠ 0` body, and each is `rfl` because `elabAt` decides the guard
at ELABORATION time — cell `0` is the `First` variant, cell `k+1` the `Interior` one. -/

abbrev gbPropCell : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "i"))
    (Circ.call "gidInterior" [GExpr.var "i"] MapExpr.idM)
    (Circ.call "gidFirst" [] MapExpr.idM)

abbrev gbRevPCell : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "j"))
    (Circ.call "gidInteriorRevPatched" [GExpr.var "j"] MapExpr.idM)
    (Circ.call "gidFirstRevPatched" [] MapExpr.idM)

abbrev gbFcCell : Circ :=
  Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))

theorem gbPropCell_head (F : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt gbG [] (F+6) (("i", 0+0) :: env) gbPropCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gbPropCell_rest (F k : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt gbG [] (F+6) (("i", 0+(k+1)) :: env) gbPropCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gbRevPCell_zero (F : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt gbG [] (F+8) (("j", 0) :: env) gbRevPCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gbRevPCell_succ (F k : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt gbG [] (F+8) (("j", k+1) :: env) gbRevPCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 4, rot := 0, meas := 0 } := rfl


/-! ## §5 ★★★★★★ `gidForwardProp` — the ASCENDING cascade whose HEAD CELL DIFFERS

★ ONE rule: `FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest`, which is `Core.Ledger.unrollAsc_head_rest` at the
`Cost` carrier.  Nothing is inducted here. -/

theorem gfp_resource_is_the_parse :
    rFwdProp.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))] := rfl

theorem gfp_resource_is_not_empty : rFwdProp.resource ≠ [] := by
  rw [gfp_resource_is_the_parse]; simp

/-- ★★★★★ **THE PRICED PARSE**, at `n = m+1` — the row's own `requires 0 < n`. -/
theorem gfp_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+8) env
        (Circ.call "gidForwardProp" [GExpr.lit (m+1)] MapExpr.idM))
      = some { t := 7*(m+1), toff := m+1, cliff := 3*m+2, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gbG [] (F+6) (("i", 0+k) :: env) gbPropCell)
          (m+1)).costN? 0 env [] = _
  refine Eq.trans (FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest env [] 0
    { t := 7, toff := 1, cliff := 2 } { t := 7, toff := 1, cliff := 3 } ?_ ?_ m) ?_
  · exact gbPropCell_head F env
  · intro k; exact gbPropCell_rest F k env
  · simp only [Option.some_inj, Cost.mk.injEq]
    omega

theorem gfp_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+1) : ℕ) : ℂ)) :
    specCostOK rFwdProp gbGD F c
      { t := 7*(m+1), toff := m+1, cliff := 3*m+2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := m+1) (evalF_n gbGD F c (m+1) hn)
  · exact toI_of_natCast_eq (m := 7*(m+1)) (evalF_lin gbGD F c 7 (m+1) (7*(m+1)) hn rfl)
  · exact toI_of_natCast_eq (m := 3*m+2)
      (evalF_lin_sub gbGD F c 3 1 (m+1) (3*m+2) hn (by omega))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ **NEGATIVE CONTROL** — at an ARBITRARY `Cost` whose `clifford` is not `3*m+2`. -/
theorem gfp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+1) : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3*m+2) :
    ¬ specCostOK rFwdProp gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 1)) ∈ rFwdProp.resource := by
    rw [gfp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF gbGD F c
          (SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 1))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3*m+2)
        (evalF_lin_sub gbGD F c 3 1 (m+1) (3*m+2) hn (by omega))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND INHABITED: at `n = 3` the cost `{cliff := 7}` really is refused (the truth is `8`). -/
theorem gfp_refutes_seven_at_three (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK rFwdProp gbGD F c { cliff := 7 } :=
  gfp_refutes_a_wrong_clifford F c 2 hn { cliff := 7 } (by decide)


/-! ## §6 ★★★★★★ `gidForwardFull` — `cost_seq` over §5 and §3

★ Two statements, so ONE `cost_seq`.  ⚠ `n = m+2` is the row's `requires 2 ≤ n`, and it is
load-bearing twice over: the inner `gidForwardProp(n-1)` needs `n-1 ≥ 1` for its head cell, and
`gidLast(n-1)` needs `n-1 ≥ 1` for its guard. -/

theorem gff_resource_is_the_parse :
    rFwdFull.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))] := rfl

theorem gff_resource_is_not_empty : rFwdFull.resource ≠ [] := by
  rw [gff_resource_is_the_parse]; simp

theorem gff_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+10) env
        (Circ.call "gidForwardFull" [GExpr.lit (m+2)] MapExpr.idM))
      = some { t := 7*(m+2), toff := m+2, cliff := 3*m+3, rot := 0, meas := 0 } := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gbG [] (F+8) env
            (Circ.call "gidForwardProp" [GExpr.lit (m+1)] MapExpr.idM))
          (FormalRV.QParam.elabAt gbG [] (F+8) env
            (Circ.call "gidLast" [GExpr.lit (m+1)] MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gfp_cost m F env) (glast_cost m (F+2) env)) ?_
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq,
    and_true]
  omega

theorem gff_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+2) : ℕ) : ℂ)) :
    specCostOK rFwdFull gbGD F c
      { t := 7*(m+2), toff := m+2, cliff := 3*m+3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gff_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := m+2) (evalF_n gbGD F c (m+2) hn)
  · exact toI_of_natCast_eq (m := 7*(m+2)) (evalF_lin gbGD F c 7 (m+2) (7*(m+2)) hn rfl)
  · exact toI_of_natCast_eq (m := 3*m+3)
      (evalF_lin_sub gbGD F c 3 3 (m+2) (3*m+3) hn (by omega))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem gff_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+2) : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3*m+3) :
    ¬ specCostOK rFwdFull gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 3)) ∈ rFwdFull.resource := by
    rw [gff_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF gbGD F c
          (SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 3))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3*m+3)
        (evalF_lin_sub gbGD F c 3 3 (m+2) (3*m+3) hn (by omega))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: at `n = 2` the truth is `3`, and `{cliff := 4}` is refused. -/
theorem gff_refutes_four_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rFwdFull gbGD F c { cliff := 4 } :=
  gff_refutes_a_wrong_clifford F c 0 hn { cliff := 4 } (by decide)


/-! ## §7 ★★★★★★ `gidPropRevPatched` — THE DESCENDING CASCADE

⚠⚠ **A DESCENDING LOOP HAS NO SEED-INDEPENDENT PEEL**, so its special cell (`j = 0`, the
`FirstRevPatched` variant) cannot be reached from the `downFrom` side at all: `downFrom` peels the
TOP index into the seed and `j = 0` is the LAST cell it lays down.

★ THE REFLECTION IS THE WHOLE TRICK.  `ExE.unrollDown_eq_unrollAsc_rev` turns the descending
unrolling into an ASCENDING one over `fun k => g (n-1-k)`, after which `unrollAsc_succ` peels
exactly the `j = 0` cell off the tail, and the remaining prefix has index `(m-1-k)+1` — NEVER
zero — so `Grover.cost_unrollAsc_const`'s `∀ k` hypothesis is genuinely satisfiable and the
CONSTANT rule applies unchanged.  `unrollAsc_congr` is what re-indexes the prefix; it is a
congruence, not an induction over cost.

⚠ Without the re-indexing the constant rule is UNUSABLE here, not merely inconvenient: at `k = m`
the reflected cell is `g 0`, which costs `clifford 3` and not `4`, so `∀ k, … = some c` is FALSE. -/

theorem gprp_resource_is_the_parse :
    rPropRevP.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 5) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))] := rfl

theorem gprp_resource_is_not_empty : rPropRevP.resource ≠ [] := by
  rw [gprp_resource_is_the_parse]; simp

theorem gprp_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+10) env
        (Circ.call "gidPropRevPatched" [GExpr.lit (m+1)] MapExpr.idM))
      = some { t := 7*(m+1), toff := m+1, cliff := 4*m+3, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollDown
          (fun k => FormalRV.QParam.elabAt gbG [] (F+8) (("j", k) :: env) gbRevPCell)
          (m+1)).costN? 0 env [] = _
  -- ★ REFLECT, then PEEL THE TAIL: after the reflection the `j = 0` cell is the LAST one, which
  --   `unrollAsc_succ` reaches.  `simp only [Nat.add_sub_cancel, Nat.sub_self]` only normalises
  --   the reflected INDEX (`m+1-1-k ⇝ m-k`, `m-m ⇝ 0`); it touches no cost.
  rw [FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev, FormalRV.QParam.unrollAsc_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self]
  -- ★ and RE-INDEX the prefix: below the trip count `m - k` IS `(m-1-k)+1`, never zero, so the
  --   CONSTANT rule's `∀ k` hypothesis becomes satisfiable.  A congruence, not an induction.
  have hcongr : FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt gbG [] (F+8) (("j", m - k) :: env) gbRevPCell) m
      = FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt gbG [] (F+8)
          (("j", (m - 1 - k) + 1) :: env) gbRevPCell) m :=
    FormalRV.QParam.unrollAsc_congr m (fun k hk =>
      congrArg (fun z => FormalRV.QParam.elabAt gbG [] (F+8) (("j", z) :: env) gbRevPCell)
        (by omega : m - k = (m - 1 - k) + 1))
  rw [hcongr]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0
      { t := 7, toff := 1, cliff := 4 }
      (fun k => gbRevPCell_succ F (m - 1 - k) env) m)
    (gbRevPCell_zero F env)) ?_
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
  omega

theorem gprp_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+1) : ℕ) : ℂ)) :
    specCostOK rPropRevP gbGD F c
      { t := 7*(m+1), toff := m+1, cliff := 4*m+3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gprp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := m+1) (evalF_n gbGD F c (m+1) hn)
  · exact toI_of_natCast_eq (m := 7*(m+1)) (evalF_lin gbGD F c 7 (m+1) (7*(m+1)) hn rfl)
  · exact toI_of_natCast_eq (m := 4*m+3)
      (evalF_lin_sub gbGD F c 4 1 (m+1) (4*m+3) hn (by omega))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem gprp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+1) : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 4*m+3) :
    ¬ specCostOK rPropRevP gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 1)) ∈ rPropRevP.resource := by
    rw [gprp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF gbGD F c
          (SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 1))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4*m+3)
        (evalF_lin_sub gbGD F c 4 1 (m+1) (4*m+3) hn (by omega))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: at `n = 2` the truth is `7`, and `{cliff := 8}` is refused. -/
theorem gprp_refutes_eight_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rPropRevP gbGD F c { cliff := 8 } :=
  gprp_refutes_a_wrong_clifford F c 1 hn { cliff := 8 } (by decide)


/-! ## §8 ★★★★★★ `gidForwardFullRevPatched` — `cost_seq` over `gidLastRevPatched` and §7 -/

/-- the `LastRevPatched` leaf, at a symbolic fuel — `CorpusArithGidney` §5c has the same fact at
    the literal fuel `12` and over ITS `prog_env`; this is the same parse re-read, and the symbolic
    fuel is what lets §8 quote it at the position the outer call puts it in. -/
theorem glastrevp_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+8) env
        (Circ.call "gidLastRevPatched" [GExpr.lit (m+1)] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gffrp_resource_is_the_parse :
    rFullRevP.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 5) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))] := rfl

theorem gffrp_resource_is_not_empty : rFullRevP.resource ≠ [] := by
  rw [gffrp_resource_is_the_parse]; simp

theorem gffrp_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+14) env
        (Circ.call "gidForwardFullRevPatched" [GExpr.lit (m+2)] MapExpr.idM))
      = some { t := 7*(m+2), toff := m+2, cliff := 4*m+5, rot := 0, meas := 0 } := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gbG [] (F+12) env
            (Circ.call "gidLastRevPatched" [GExpr.lit (m+1)] MapExpr.idM))
          (FormalRV.QParam.elabAt gbG [] (F+12) env
            (Circ.call "gidPropRevPatched" [GExpr.lit (m+1)] MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (glastrevp_cost m (F+4) env) (gprp_cost m (F+2) env)) ?_
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq,
    and_true]
  omega

theorem gffrp_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+2) : ℕ) : ℂ)) :
    specCostOK rFullRevP gbGD F c
      { t := 7*(m+2), toff := m+2, cliff := 4*m+5, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gffrp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := m+2) (evalF_n gbGD F c (m+2) hn)
  · exact toI_of_natCast_eq (m := 7*(m+2)) (evalF_lin gbGD F c 7 (m+2) (7*(m+2)) hn rfl)
  · exact toI_of_natCast_eq (m := 4*m+5)
      (evalF_lin_sub gbGD F c 4 3 (m+2) (4*m+5) hn (by omega))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem gffrp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+2) : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 4*m+5) :
    ¬ specCostOK rFullRevP gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)) ∈ rFullRevP.resource := by
    rw [gffrp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF gbGD F c
          (SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4*m+5)
        (evalF_lin_sub gbGD F c 4 3 (m+2) (4*m+5) hn (by omega))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: at `n = 2` the truth is `5`, and `{cliff := 6}` is refused. -/
theorem gffrp_refutes_six_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rFullRevP gbGD F c { cliff := 6 } :=
  gffrp_refutes_a_wrong_clifford F c 0 hn { cliff := 6 } (by decide)


/-! ## §9 ★★★★★★ `gidAdder` — THE WHOLE ADDER'S COST COLUMN

★ Three statements, so TWO `cost_seq`s over §6, §8 and the final CX cascade.  ⚠ The `.prog`'s own
comment claims `full + cascade + fullRevPatched` sums to `toffoli 2n`, `clifford 8n-6`, checked by
hand at `2 ≤ n ≤ 8`.  This section is that claim, machine-checked at ALL `n ≥ 2`. -/

/-- the CX cascade's cost, at a symbolic fuel — `CorpusArithGidney` §5b.3 proves the same fact over
    ITS `prog_env`; re-read here because `gidAdder`'s middle statement needs it at fuel `F+14`. -/
theorem gfc_cost (N F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+8) env
        (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gbG [] (F+6) (("i", 0+k) :: env) gbFcCell)
          N).costN? 0 env [] = _
  rw [FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0 { cliff := 1 } (fun _ => rfl) N]
  simp

theorem gadder_resource_is_the_parse :
    rAdder.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 6)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 10) (SExpr.var "n")) (SExpr.lit 6)),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2))] := rfl

theorem gadder_resource_is_not_empty : rAdder.resource ≠ [] := by
  rw [gadder_resource_is_the_parse]; simp

set_option maxHeartbeats 4000000 in
theorem gadder_cost (m F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gbG [] (F+17) env
        (Circ.call "gidAdder" [GExpr.lit (m+2)] MapExpr.idM))
      = some { t := 14*(m+2), toff := 2*(m+2), cliff := 8*m+10, rot := 0, meas := 0 } := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gbG [] (F+15) env
            (Circ.call "gidForwardFull" [GExpr.lit (m+2)] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt gbG [] (F+14) env
              (Circ.call "gidFinalCxCascade" [GExpr.lit (m+2)] MapExpr.idM))
            (FormalRV.QParam.elabAt gbG [] (F+14) env
              (Circ.call "gidForwardFullRevPatched" [GExpr.lit (m+2)]
                MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gff_cost m (F+5) env)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gfc_cost (m+2) (F+6) env) (gffrp_cost m F env))) ?_
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq,
    and_true]
  omega

theorem gadder_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+2) : ℕ) : ℂ)) :
    specCostOK rAdder gbGD F c
      { t := 14*(m+2), toff := 2*(m+2), cliff := 8*m+10, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gadder_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(m+2)) (evalF_lin gbGD F c 2 (m+2) (2*(m+2)) hn rfl)
  · exact toI_of_natCast_eq (m := 14*(m+2)) (evalF_lin gbGD F c 14 (m+2) (14*(m+2)) hn rfl)
  · exact toI_of_natCast_eq (m := 8*m+10)
      (evalF_lin_sub gbGD F c 8 6 (m+2) (8*m+10) hn (by omega))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem gadder_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m+2) : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 8*m+10) :
    ¬ specCostOK rAdder gbGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 6)) ∈ rAdder.resource := by
    rw [gadder_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF gbGD F c
          (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 6))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 8*m+10)
        (evalF_lin_sub gbGD F c 8 6 (m+2) (8*m+10) hn (by omega))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED: at `n = 2` the truth is `10`, and `{cliff := 12}` is refused. -/
theorem gadder_refutes_twelve_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rAdder gbGD F c { cliff := 12 } :=
  gadder_refutes_a_wrong_clifford F c 0 hn { cliff := 12 } (by decide)


/-! ## §10 ⚠⚠ THE MEASUREMENTS, AT HELD-OUT WIDTHS

★ Every closed form above was FITTED from the parametric proof, not from a table — but a fit that
is never checked against the machine is a guess.  These are the priced parse at four concrete `n`,
each by `rfl` on the elaborate, and they agree with the closed forms at `m = 0, 1, 2, 4`. -/

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 8 []
    (Circ.call "gidForwardProp" [GExpr.lit 1] MapExpr.idM))
  = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 8 []
    (Circ.call "gidForwardProp" [GExpr.lit 3] MapExpr.idM))
  = some { t := 21, toff := 3, cliff := 8, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 10 []
    (Circ.call "gidForwardFull" [GExpr.lit 2] MapExpr.idM))
  = some { t := 14, toff := 2, cliff := 3, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 10 []
    (Circ.call "gidForwardFull" [GExpr.lit 4] MapExpr.idM))
  = some { t := 28, toff := 4, cliff := 9, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 10 []
    (Circ.call "gidPropRevPatched" [GExpr.lit 1] MapExpr.idM))
  = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 10 []
    (Circ.call "gidPropRevPatched" [GExpr.lit 3] MapExpr.idM))
  = some { t := 21, toff := 3, cliff := 11, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 14 []
    (Circ.call "gidForwardFullRevPatched" [GExpr.lit 2] MapExpr.idM))
  = some { t := 14, toff := 2, cliff := 5, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 14 []
    (Circ.call "gidForwardFullRevPatched" [GExpr.lit 4] MapExpr.idM))
  = some { t := 28, toff := 4, cliff := 13, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 17 []
    (Circ.call "gidAdder" [GExpr.lit 2] MapExpr.idM))
  = some { t := 28, toff := 4, cliff := 10, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 17 []
    (Circ.call "gidAdder" [GExpr.lit 3] MapExpr.idM))
  = some { t := 42, toff := 6, cliff := 18, rot := 0, meas := 0 } := rfl

example : Circ.cost? [] [] (FormalRV.QParam.elabAt gbG [] 17 []
    (Circ.call "gidAdder" [GExpr.lit 4] MapExpr.idM))
  = some { t := 56, toff := 8, cliff := 26, rot := 0, meas := 0 } := rfl


/-! ## §11 ⚠⚠ WHAT THIS FILE DOES **NOT** CLOSE — read before quoting a row

★ **NOTHING IN THIS CLUSTER IS REFUTED.**  All seven declared `toffoli` / `t` / `clifford` numbers
agree with `Circ.cost?` at every width the row's own `requires` admits.  The `.prog`'s own comment
— *"the four `resource` lines sum exactly to `gidAdder`'s shipped line, checked at every
`2 ≤ n ≤ 8`"* — is now a THEOREM at all `n ≥ 2` (`gadder_cost`) rather than a spot check.  The
three gaps below are about COVERAGE, not about a wrong number, and none of them is a defect in
`gidney.prog`.

⚠ **FIVE KEYS OF SEVEN — `ops` AND `qubits` ARE STILL UNPROVED CLAIMS.**  `specCostOK` matches
`toffoli`/`t`/`clifford`/`rot`/`meas`; every row here also declares `ops` (`(4*n)-1`, `(4*n)-3`,
`(5*n)-1`, `(5*n)-3`, `(10*n)-6`, `2`) and `qubits` (`(3*n)+2`, `4`), and both dispatch to `True`.
DEFERRED, not refuted: `Circ.cost?` carries neither an op counter nor a width, so closing them
needs a SECOND WALK over the elaborate, not a second proof over this one.

⚠ **THE COLUMN IS NOT WELDED TO `specSat`.**  `specCostOK` takes a BARE `Cost`, so a green column
is "there EXISTS a cost the block accepts, and here is one the parse really prices".  Each pair
`<g>_cost` / `<g>_specCostOK` above is stated at the SAME `Cost` term precisely so that the weld is
a plumbing step — but the `∃`-witness form `specSat` wants is not built here.

⚠ **THE WIDTH IS WRITTEN `m+1` / `m+2`, NOT `n` UNDER A HYPOTHESIS.**  `∀ m, P (m+1)` and
`∀ n, 1 ≤ n → P n` are the same claim, so no generality is lost — but a caller holding
`hn : 1 ≤ n` must `obtain ⟨m, rfl⟩` first.  The shape is FORCED, not chosen: `elabAt` decides both
the loop's head cell and `gidLast`'s `if i ≠ 0` guard STRUCTURALLY, and at a symbolic `n` there is
no closed term to price at all.  ★ `glast_cost_at_zero_is_one_less` is the measurement that shows
the restriction is real and not tidiness.

⚠ **`gidFinalCxCascade` IS NOT CLAIMED AS A ROW HERE.**  `gfc_cost` exists only because
`gidAdder`'s middle statement needs it; the six pieces for that gadget are `CorpusArithGidney`
§5b, over that file's own `prog_env`. -/

/-! ## §12 THE AXIOM CHECK — every column, `propext / Classical.choice / Quot.sound` only -/

#print axioms glast_specCostOK
#print axioms glastrev_specCostOK
#print axioms gfp_specCostOK
#print axioms gff_specCostOK
#print axioms gprp_specCostOK
#print axioms gffrp_specCostOK
#print axioms gadder_specCostOK
#print axioms gfp_cost
#print axioms gprp_cost
#print axioms gadder_cost

end FormalRV.QParamSpec.CorpusArithResourceB
