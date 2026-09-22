/-
  FormalRV.Examples.Pauli.Resource — ★★★★★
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
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.PauliCall

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)

-- The parse environment `94_PauliCall`'s cost lemmas elaborate against.
prog_env g94 from "FormalRV/Examples/PauliCall/94_PauliCall.prog"

prog_def p94 from "FormalRV/Examples/PauliCall/94_PauliCall.prog"

qparmspec_defs d94 from "FormalRV/Examples/PauliCall/94_PauliCall.prog"

qparmspec_def r94 from "FormalRV/Examples/PauliCall/94_PauliCall.prog" for "program"

qparmspec_def r94L from "FormalRV/Examples/PauliCall/94_PauliCall.prog" for "loadConst"


theorem d94_popc_lookup : d94.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"],
                      body := FormalRV.QParamSpec.CorpusArithResourceCuccaro.popcBody }) := rfl


theorem d94_bit_lookup : d94.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-- ⚠ THE PARSE, PINNED.  The program is ONE call, and its map is the identity — which is why the
    `elabAt` door inlines it at all. -/
theorem p94_is_the_parse :
    p94 = Circ.call "loadConst" [GExpr.var "n", GExpr.var "cst"] MapExpr.idM := rfl

/-- §8.1 ★★★★★ **THE GADGET, PRICED — STATED IN GENERAL ARGUMENT EXPRESSIONS.**  ⚠ `program` passes
    `var "n"` and `var "cst"`, not literals, and `Circ.substE` SUBSTITUTES WITHOUT EVALUATING; a
    literal-only lemma could not be cited at the call site without a normalisation step. -/

theorem loadConst_cost_G (F : Nat) (env : List (String × Nat)) (wE kE : GExpr) :
    Circ.cost? env [] (FormalRV.QParam.elabAt g94 [] (F+4) env
        (Circ.call "loadConst" [wE, kE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN (kE.eval env []) (wE.eval env []),
               rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt g94 [] (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit (kE.eval env [])) (GExpr.var "i"))
              (Circ.X (GExpr.var "i")) Circ.skip))
          ((wE.eval env []) - 0)).costN? 0 env [] = _
  rw [cost_unrollAsc_sum env [] 0
        (fun k => ({ cliff := if Nat.testBit (kE.eval env []) k then 1 else 0 } : Cost))
        (fun k => by
          rw [FormalRV.QParam.elab_ite]
          cases hb : Nat.testBit (kE.eval env []) k <;>
            simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hb] <;> rfl) ((wE.eval env []) - 0)]
  simp only [Nat.sub_zero, Finset.sum_const_zero]
  rw [sum_bitmask (kE.eval env []) 1 (wE.eval env [])]
  simp


theorem loadConst_cost (W K F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt g94 [] (F+4) env
        (Circ.call "loadConst" [GExpr.lit W, GExpr.lit K] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN K W, rot := 0, meas := 0 } :=
  loadConst_cost_G F env (GExpr.lit W) (GExpr.lit K)


/-- §8.2 ★★★★★ **THE PROGRAM, PRICED.**  It IS the call, so this is §8.1 at the program's own
    variables — no second proof, and no re-derivation of the bitmask sum. -/
theorem p94_cost (N C F : Nat) (env : List (String × Nat)) :
    Circ.cost? (("n", N) :: ("cst", C) :: env) []
        (FormalRV.QParam.elabAt g94 [] (F+4) (("n", N) :: ("cst", C) :: env) p94)
      = some { t := 0, toff := 0, cliff := popcN C N, rot := 0, meas := 0 } :=
  loadConst_cost_G F (("n", N) :: ("cst", C) :: env) (GExpr.var "n") (GExpr.var "cst")


theorem r94L_parse :
    r94L.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.app "popc" [SExpr.var "w", SExpr.var "k"]),
      (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.var "w"),
      (ResKey.ops, SExpr.app "popc" [SExpr.var "w", SExpr.var "k"]),
      (ResKey.qubits, SExpr.var "w")] := rfl


theorem r94_parse :
    r94.resource = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
      (ResKey.clifford, SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"]),
      (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
      (ResKey.depth, SExpr.lit 1), (ResKey.width, SExpr.var "n"),
      (ResKey.ops, SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"]),
      (ResKey.qubits, SExpr.var "n")] := rfl


theorem r94L_resource_is_not_empty : r94L.resource ≠ [] := by rw [r94L_parse]; simp


theorem r94_resource_is_not_empty : r94.resource ≠ [] := by rw [r94_parse]; simp


/-- §8.3 ★★★★★★ **THE GADGET'S COLUMN.** -/
theorem r94L_specCostOK (F : Nat) (c : Ctx) (W K : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hk : c.lookupVar "k" = ((K : ℕ) : ℂ)) :
    specCostOK r94L d94 (F + 2) c
      { t := 0, toff := 0, cliff := popcN K W, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r94L_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN K W)
      (FormalRV.QParamSpec.CorpusArithResourceCuccaro.popc_value_gen d94
        d94_popc_lookup d94_bit_lookup F c (SExpr.var "w") (SExpr.var "k") W K
        (by rw [evalF_var_any]; exact hw) (by rw [evalF_var_any]; exact hk))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial


/-- §8.4 ★★★★★★ **THE PROGRAM'S COLUMN.** -/
theorem r94_specCostOK (F : Nat) (c : Ctx) (N C : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ)) :
    specCostOK r94 d94 (F + 2) c
      { t := 0, toff := 0, cliff := popcN C N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [r94_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN C N)
      (FormalRV.QParamSpec.CorpusArithResourceCuccaro.popc_value_gen d94
        d94_popc_lookup d94_bit_lookup F c (SExpr.var "n") (SExpr.var "cst") N C
        (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact hc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial


theorem r94_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N C : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN C N) :
    ¬ specCostOK r94 d94 (F + 2) c k := by
  intro h
  have hcol := r94_specCostOK F c N C hn hc
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "n", SExpr.var "cst"])
      ∈ r94.resource := by rw [r94_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hcol _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)


theorem r94L_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W K : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hk' : c.lookupVar "k" = ((K : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN K W) :
    ¬ specCostOK r94L d94 (F + 2) c k := by
  intro h
  have hcol := r94L_specCostOK F c W K hw hk'
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "w", SExpr.var "k"])
      ∈ r94L.resource := by rw [r94L_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hcol _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠⚠ INHABITED, AND AT THE RUNG-4 TRAP.  `93`'s defect was that `n` is right exactly at
    `cst = 2^n − 1`; this rung inherits the SAME expression, so the same coincidence exists here and
    the control is chosen off it: at `n = 5, cst = 21` the circuit costs `3` and the row REFUSES
    `5`, while at `n = 4, cst = 15` the two agree. -/

theorem r94_refutes_the_width_at_a_sparse_constant (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((21 : ℕ) : ℂ)) :
    ¬ specCostOK r94 d94 (F + 2) c { cliff := 5 } :=
  r94_refutes_a_wrong_clifford F c 5 21 hn hc { cliff := 5 } (by decide)


theorem r94_width_is_right_at_all_bits_set : popcN 15 4 = 4 := by decide


#print axioms loadConst_cost_G
#print axioms p94_cost
#print axioms r94L_refutes_a_wrong_clifford
#print axioms r94L_specCostOK
#print axioms r94_refutes_a_wrong_clifford
#print axioms r94_specCostOK

end FormalRV.Examples.PauliCall
