import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro

/-!
# Resource column of `PauliCall.prog`

This module reads the gadgets, program, defines and both spec rows of
`FormalRV/Examples/PauliCall/PauliCall.prog` as parses (`g94`, `p94`, `d94`, `r94`, `r94L`) and
computes costs through `elabAt`: `loadConst_cost` gives the gadget's Clifford count as the popcount
of the constant, and `p94_cost` the program's. It proves that both declared resource lines hold
(`r94L_specCostOK`, `r94_specCostOK`), that a wrong Clifford count is rejected
(`r94_refutes_a_wrong_clifford`, `r94L_refutes_a_wrong_clifford`), and that the register width is
the wrong count at a sparse constant (`r94_refutes_the_width_at_a_sparse_constant`) and agrees only
when all bits are set (`r94_width_is_right_at_all_bits_set`).

The `if` in `loadConst` is decided at elaboration, so cell `i` is an `X` when bit `i` of the
constant is set and `skip` otherwise: the Clifford count is `popc(n, cst)`, which equals the width
`n` only at `cst = 2^n - 1`, the point a check of "the loop runs `n` times" would pick. The costs
are those of the `elabAt` rail; the `toCircFreshInlined` rail inlines the call by another route and
is not covered. Only the five `Cost` keys are checked by `specCostOK`; the declared `depth`,
`width`, `ops` and `qubits` are not proved here.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.Examples.PauliCall

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra
  (popcN popcN_succ sum_bitmask cost_unrollAsc_const cost_unrollAsc_sum)

-- The parse environment `PauliCall`'s cost lemmas elaborate against.
prog_env g94 from "FormalRV/Examples/PauliCall/PauliCall.prog"

prog_def p94 from "FormalRV/Examples/PauliCall/PauliCall.prog"

qparmspec_defs d94 from "FormalRV/Examples/PauliCall/PauliCall.prog"

qparmspec_def r94 from "FormalRV/Examples/PauliCall/PauliCall.prog" for "program"

qparmspec_def r94L from "FormalRV/Examples/PauliCall/PauliCall.prog" for "loadConst"


theorem d94_popc_lookup : d94.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"],
                      body := FormalRV.QParamSpec.CorpusArithResourceCuccaro.popcBody }) := rfl


theorem d94_bit_lookup : d94.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-- The parse, pinned.  The program is one call, and its map is the identity — which is why the
    `elabAt` door inlines it at all. -/
theorem p94_is_the_parse :
    p94 = Circ.call "loadConst" [GExpr.var "n", GExpr.var "cst"] MapExpr.idM := rfl

/-- §8.1 **the gadget, priced — stated in general argument expressions.**  `program` passes
    `var "n"` and `var "cst"`, not literals, and `Circ.substE` substitutes without evaluating; a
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
            simp [GPred.eval, nexpr_eval, hb] <;> rfl) ((wE.eval env []) - 0)]
  simp only [Nat.sub_zero, Finset.sum_const_zero]
  rw [sum_bitmask (kE.eval env []) 1 (wE.eval env [])]
  simp


theorem loadConst_cost (W K F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt g94 [] (F+4) env
        (Circ.call "loadConst" [GExpr.lit W, GExpr.lit K] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN K W, rot := 0, meas := 0 } :=
  loadConst_cost_G F env (GExpr.lit W) (GExpr.lit K)


/-- §8.2 **the program, priced.**  It is the call, so this is §8.1 at the program's own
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


/-- §8.3 **the gadget's column.** -/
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


/-- §8.4 **the program's column.** -/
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

/-- Inhabited, and at the rung-4 trap.  `93`'s defect was that `n` is right exactly at
    `cst = 2^n − 1`; this rung inherits the same expression, so the same coincidence exists here and
    the control is chosen off it: at `n = 5, cst = 21` the circuit costs `3` and the row refuses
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
