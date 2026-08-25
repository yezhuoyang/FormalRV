/-
  FormalRV.QParamSpec.Corpus.CorpusResPauliSmall — ★★★★★
  **THE RESOURCE COLUMN FOR THE `Small/9x_Pauli*` LADDER — AND RUNG 4 WAS REFUTED.**

  The five `90..94` files are the corpus's deliberately-minimal ladder: one gate, then sequencing,
  then a parametric loop, then a loop with a COMPILE-TIME conditional, then a gadget call.  Three
  columns are discharged here (`90_Pauli`, `92_PauliLoop`, `93_PauliCond`).

  ⚠⚠⚠ **`93_PauliCond` DECLARED `clifford: n` FOR A BITMASK LOOP.**  Its `if` is decided at
  ELABORATION — the file's own margin says so — so cell `i` is an `X` when bit `i` of `cst` is set
  and `skip` otherwise, and the gate count is `popc(n, cst)`, never the register width.  Measured:

      n=3 cst=5  → clifford 2   (declared 3)
      n=5 cst=21 → clifford 3   (declared 5)
      n=4 cst=0  → clifford 0   (declared 4)
      n=4 cst=15 → clifford 4   (declared 4)   ⚠ AGREES — and ONLY here

  ★★ **THE COINCIDENCE IS THE FINDING.**  `n` is right exactly at `cst = 2^n - 1`, the all-bits-set
  point — which is the first point anyone asking *"does the loop run n times?"* would pick.  The
  file already anticipates that trap for the STATE column (*"proving only the `then` branch would be
  sound exactly when `cst` has every bit set"*) and the RESOURCE column fell into it anyway.
  `r93_old_n_is_right_at_all_bits_set` states the agreement explicitly so the defect cannot be
  re-derived from it, and `r93_refutes_the_old_n` re-runs the predicate against the rejected number.

  ⚠ `94_PauliCall` IS NOT CLOSED HERE.  Its whole point is that the two rails inline through
  different doors (`elabAt` vs `toCircFreshInlined`); its column is owed a statement that says which
  door it is about, and guessing that is how a row becomes decoration.

  ⚠ `depth` / `width` / `qubits` are NOT `specCostOK` keys and are left exactly as declared — they
  are a different, still-unproved claim, and repairing them by eye would be this same defect in a
  new place.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CostEnvCongr
import FormalRV.QParamSpec.Grover
import FormalRV.QParamSpec.Corpus.Rail

namespace FormalRV.QParamSpec.CorpusResPauliSmall

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.Grover (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)

/-! ## §1 THE FILES, AS PARSES -/

prog_def p90 from "FormalRV/QParamSpec/Corpus/Small/90_Pauli.prog"
prog_def p92 from "FormalRV/QParamSpec/Corpus/Small/92_PauliLoop.prog"
prog_def p93 from "FormalRV/QParamSpec/Corpus/Small/93_PauliCond.prog"
qparmspec_def r90 from "FormalRV/QParamSpec/Corpus/Small/90_Pauli.prog" for "program"
qparmspec_def r92 from "FormalRV/QParamSpec/Corpus/Small/92_PauliLoop.prog" for "program"
qparmspec_def r93 from "FormalRV/QParamSpec/Corpus/Small/93_PauliCond.prog" for "program"
qparmspec_defs d93 from "FormalRV/QParamSpec/Corpus/Small/93_PauliCond.prog"

/-! ### 90 -/
theorem p90_cost (env : List (String × Nat)) :
    Circ.cost? env [] p90
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

theorem r90_parse :
    r90.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.lit 1), (ResKey.ops, SExpr.lit 1),
      (ResKey.qubits, SExpr.lit 1)] := rfl

/-! ### 92 -/
theorem r92_parse :
    r92.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.var "n"), (ResKey.ops, SExpr.var "n"),
      (ResKey.qubits, SExpr.var "n")] := rfl

theorem p92_cost (N F : Nat) (env : List (String × Nat)) :
    Circ.cost? (("n", N) :: env) [] (FormalRV.QParam.elabAt [] [] (F+2) (("n", N) :: env) p92)
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt [] [] (F+1) (("i", 0+k) :: ("n", N) :: env)
            (Circ.X (GExpr.var "i"))) (N - 0)).costN? 0 (("n", N) :: env) [] = _
  rw [cost_unrollAsc_const (("n", N) :: env) [] 0 ({ cliff := 1 } : Cost) (fun _ => rfl) (N - 0)]
  simp

/-! ### 93 — the CORRECTED row -/
theorem r93_parse :
    r93.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"]),
      (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.var "n"),
      (ResKey.ops, SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"]),
      (ResKey.qubits, SExpr.var "n")] := rfl

theorem p93_cost (N C F : Nat) (env : List (String × Nat)) :
    Circ.cost? (("n", N) :: ("cst", C) :: env) []
        (FormalRV.QParam.elabAt [] [] (F+3) (("n", N) :: ("cst", C) :: env) p93)
      = some { t := 0, toff := 0, cliff := popcN C N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt [] [] (F+2)
            (("i", 0+k) :: ("n", N) :: ("cst", C) :: env)
            (Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "i"))
              (Circ.X (GExpr.var "i")) Circ.skip)) (N - 0)).costN? 0
        (("n", N) :: ("cst", C) :: env) [] = _
  rw [cost_unrollAsc_sum (("n", N) :: ("cst", C) :: env) [] 0
        (fun k => ({ cliff := if Nat.testBit C k then 1 else 0 } : Cost))
        (fun k => by
          rw [FormalRV.QParam.elab_ite]
          cases hb : Nat.testBit C k <;> simp [GPred.eval, GExpr.eval, hb] <;> rfl) (N - 0)]
  simp only [Nat.sub_zero, Finset.sum_const_zero]
  rw [sum_bitmask C 1 N]
  simp



/-! ### §3 THE `popc` BRIDGE OVER THIS FILE'S OWN DEFINE TABLE

⚠ `CorpusArithResourceModAdd.popc_app_eval` is pinned to `maGD`, `gidney_modadd.prog`'s table.
This is the same six-line composition at `d93`; it is an INSTANCE, not a second rail, and the
right consolidation is a `DefEnv`-generic form — recorded here rather than done, because the
generic statement needs the `Defn` record spelled out in the hypothesis. -/

theorem popcN_eq_list_sum93 (C : Nat) : ∀ n : Nat,
    popcN C n = ((List.range n).map (fun j => if C.testBit j then 1 else 0)).sum := by
  intro n; induction n with
  | zero => simp [popcN]
  | succ t ih => rw [popcN_succ, ih, List.range_succ]; simp

theorem toN_natCast93 (m : Nat) : toN ((m : ℕ) : ℂ) = m := by simp [toN]

theorem popc93 (F : Nat) (c : Ctx) (A B : SExpr) (nv xv : Nat)
    (hA : SExpr.evalF d93 (F + 1) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF d93 (F + 1) c B = ((xv : ℕ) : ℂ)) :
    SExpr.evalF d93 (F + 2) c (SExpr.app "popc" [A, B]) = ((popcN xv nv : ℕ) : ℂ) := by
  rw [evalF_app_any d93 (F + 1) c "popc" "popc" [A, B] _ rfl]
  rw [evalF_sum_nat d93 (F + 1) _ "b" (SExpr.var "n")
        (SExpr.app "bit" [SExpr.var "x", SExpr.var "b"]) nv
        (fun j => if xv.testBit j then 1 else 0)
        (by rw [evalF_var_any]
            show toN (SExpr.evalF d93 (F + 1) c A) = nv
            rw [hA]; exact toN_natCast93 nv)
        (by intro j _
            rw [evalF_app_any d93 F _ "bit" "bit" [SExpr.var "x", SExpr.var "b"] _ rfl]
            simp only [List.map_cons, List.map_nil, evalF_var_any]
            refine evalF_bit_any d93 F _ "e" "k" xv j ?_ ?_
            · show SExpr.evalF d93 (F + 1) c B = ((xv : ℕ) : ℂ)
              exact hB
            · rfl)]
  rw [popcN_eq_list_sum93]

/-! ### §4 THE THREE COLUMNS -/

theorem r90_specCostOK (F : Nat) (c : Ctx) :
    specCostOK r90 d93 F c { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r90_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

theorem r92_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK r92 d93 F c { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r92_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial

/-- ★★ THE CORRECTED RUNG-4 COLUMN.  `clifford` is `popc(n, cst)`, and it is proved — the number
    was `n` until 2026-08-25 and agreed with the circuit at exactly one kind of point. -/
theorem r93_specCostOK (F : Nat) (c : Ctx) (N C : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ)) :
    specCostOK r93 d93 (F + 2) c
      { t := 0, toff := 0, cliff := popcN C N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r93_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN C N)
      (popc93 F c (SExpr.var "n") (SExpr.var "cst") N C
        (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact hc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial

/-! ### §5 THE NEGATIVE CONTROLS -/

theorem r92_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK r92 d93 F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ r92.resource := by rw [r92_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF d93 F c (SExpr.var "n")) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)] at h2
  exact hk (by exact_mod_cast h2)

theorem r92_refutes_three_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK r92 d93 F c { cliff := 3 } :=
  r92_refutes_a_wrong_clifford F c 4 hn { cliff := 3 } (by decide)

theorem r93_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N C : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN C N) :
    ¬ specCostOK r93 d93 (F + 2) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"])
      ∈ r93.resource := by rw [r93_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF d93 (F+2) c
          (SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN C N)
        (popc93 F c (SExpr.var "n") (SExpr.var "cst") N C
          (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact hc))] at h2
  exact hk (by exact_mod_cast h2)

/-- ★★★★★ **THE REGRESSION GUARD.**  The block declared `clifford: n` until 2026-08-25.  At
    `n = 5, cst = 21` the circuit costs `popc(5,21) = 3`, and the corrected block REFUSES `5`. -/
theorem r93_refutes_the_old_n (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((21 : ℕ) : ℂ)) :
    ¬ specCostOK r93 d93 (F + 2) c { cliff := 5 } :=
  r93_refutes_a_wrong_clifford F c 5 21 hn hc { cliff := 5 } (by decide)

/-- ⚠⚠ **AND THE GUARD IS NOT VACUOUS AT THE COINCIDENCE POINT.**  At `cst = 2^n - 1` the OLD
    number is RIGHT — `popc(4, 15) = 4` — so a control fitted only there would have accepted the
    defect.  This states that agreement explicitly, so nobody re-derives `n` from it. -/
theorem r93_old_n_is_right_at_all_bits_set :
    popcN 15 4 = 4 := by decide

/-! ## §6 THE AXIOM GATE -/

#print axioms p90_cost
#print axioms p92_cost
#print axioms p93_cost
#print axioms popc93
#print axioms r90_specCostOK
#print axioms r92_specCostOK
#print axioms r93_specCostOK
#print axioms r92_refutes_a_wrong_clifford
#print axioms r93_refutes_a_wrong_clifford
#print axioms r93_refutes_the_old_n


end FormalRV.QParamSpec.CorpusResPauliSmall
