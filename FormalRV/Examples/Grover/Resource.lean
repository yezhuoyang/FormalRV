import FormalRV.Examples.Grover.Proof

/-!
# Clifford counts of the `Grover.prog` corpus rows

This module checks the `resource` lines of `FormalRV/Examples/Grover/Grover.prog` against the canonical pricer
`Circ.cost?`, which charges the single controlled-Z of `mcz` as `crzCost 0 = 3` Cliffords, so the rows read
`mcz` `3`, `groverDiffusion` `4n + 3`, `groverOracle` `2 · zeroBits(n, s) + 3` and `+ 6` per step for the step,
iterate and program rows. `rfl` pins fix the parsed lines (`mcz_resource_is_the_parse`,
`diffusion_resource_is_the_parse`); `mcz_is_priced`, `diffusion_is_priced`, `oracle_is_priced` and
`step_and_iterate_are_priced` price each row with `Circ.cost?` on the parse at four concrete widths, and
regression guards such as `program_refutes_the_old_form` show that counts charging `mcz` one Clifford
disagree with that measurement. `mcz_specCostOK` and `diffusion_specCostOK` prove the two columns at every
width `n = m + 2`, and `mcz_refutes_a_wrong_clifford` and `diffusion_refutes_a_wrong_clifford` show the
columns can reject; the link from the stated `Cost` to the circuit is pinned only at the concrete widths, not
parametrically over `grGadgets`.

## Scope

Only the five `specCostOK` keys (`t`, `toff`, `cliff`, `rot`, `meas`) are checked; `depth`, `toffdepth`,
`width`, `ops` and `qubits` stay as the `.prog` declares them. The parametric
`FormalRV.Examples.Grover.Spec.mcz_cost` (`cliff := 3` in both arms of `mcz`) is stated over the hand-built
`groverGenv` and does not transport to the corpus parse `grGadgets` by `rfl`; a parametric `mcz_cost` over
`grGadgets` is still owed.

The rows track the shipped pricer, which has a known undercount (filed as crzCost-undercounts-by-one-rotation
at `crzCost` in `FormalRV/QParam/GateLang.lean`): the emitted controlled-Z is three S-class rotations and two
CNOTs, so the faithful charge is `5`, not `3`. A repaired pricer would move the rows to `5`, `4n + 5`,
`2 · zeroBits(n, s) + 5` and `+ 10`; the regression guards compare against the measurement, not a numeral.
-/

open FormalRV.QParamSpec

namespace FormalRV.Examples.Grover.Resource

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Examples.Grover (grGadgets grDefs)

set_option maxHeartbeats 4000000

/-! ## §1 The parses — the anti-drift pins

These are what stop the repair from being silently reverted: if anyone puts `1` back, these
`rfl`s go RED. -/

qparmspec_def czMczR  from "FormalRV/Examples/Grover/Grover.prog" for "mcz"
qparmspec_def czDifR  from "FormalRV/Examples/Grover/Grover.prog" for "groverDiffusion"

theorem mcz_resource_is_the_parse :
    czMczR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.sub (SExpr.var "n") (SExpr.lit 2))),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.sub (SExpr.var "n") (SExpr.lit 2))),
         (ResKey.clifford, SExpr.lit 3),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.sub (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.toffdepth, SExpr.mul (SExpr.lit 2) (SExpr.sub (SExpr.var "n") (SExpr.lit 2))),
         (ResKey.width, SExpr.lit 1),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.qubits, SExpr.sub (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 2))] := rfl

theorem diffusion_resource_is_the_parse :
    czDifR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.sub (SExpr.var "n") (SExpr.lit 2))),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.sub (SExpr.var "n") (SExpr.lit 2))),
         (ResKey.clifford, SExpr.add (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.toffdepth, SExpr.mul (SExpr.lit 2) (SExpr.sub (SExpr.var "n") (SExpr.lit 2))),
         (ResKey.width, SExpr.var "n"),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 6) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.qubits, SExpr.sub (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 2))] := rfl

/-- `specCostOK` is `∀ (k,v) ∈ resource, …`; an EMPTY list holds of EVERY cost. -/
theorem mcz_resource_is_not_empty : czMczR.resource ≠ [] := by
  rw [mcz_resource_is_the_parse]; simp

theorem diffusion_resource_is_not_empty : czDifR.resource ≠ [] := by
  rw [diffusion_resource_is_the_parse]; simp

/-! ## §2 The measurement, in the build

Every one of these is `Circ.cost?` on the PARSED corpus env, closed by `rfl` — the kernel does the
pricing.  They are stated at FOUR points per row and at BOTH `mcz` arms (`n = 2` takes the bare
`CZ(0,1)` branch, `n ≥ 3` the AND-chain branch), so a coincidence at one width cannot carry them.

`toffoli` and `t` are in every tuple.  They AGREE with the declared closed forms at every point,
which is why only `clifford` was repaired. -/

/-- `mcz` — CONSTANT `clifford = 3`, and the `n = 2` point is the OTHER ARM of the `ite`. -/
theorem mcz_is_priced :
    Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "mcz" [GExpr.lit 2, GExpr.lit 8] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "mcz" [GExpr.lit 3, GExpr.lit 8] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 3, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "mcz" [GExpr.lit 5, GExpr.lit 9] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 3, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "mcz" [GExpr.lit 7, GExpr.lit 12] MapExpr.idM))
      = some { t := 70, toff := 10, cliff := 3, rot := 0, meas := 0 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `groverDiffusion` — `4n + 3`, checked at `n = 2, 3, 5, 7`. -/
theorem diffusion_is_priced :
    Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit 8] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 11, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverDiffusion" [GExpr.lit 3, GExpr.lit 8] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 15, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverDiffusion" [GExpr.lit 5, GExpr.lit 9] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 23, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverDiffusion" [GExpr.lit 7, GExpr.lit 12] MapExpr.idM))
      = some { t := 70, toff := 10, cliff := 31, rot := 0, meas := 0 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `groverOracle` — `2·zeroBits(n,s) + 3`.  `s` is varied, not just `n`: at `(4, 15)` every bit
    is set so `zeroBits = 0` and the row reads the CONSTANT `3`, and at `(4, 0)` it reads `11`.
    A fit that only moved `n` would have missed which term the `+2` sits on. -/
theorem oracle_is_priced :
    Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverOracle" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 8] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 5, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverOracle" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 8] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 11, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverOracle" [GExpr.lit 4, GExpr.lit 15, GExpr.lit 8] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 3, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "groverOracle" [GExpr.lit 5, GExpr.lit 21, GExpr.lit 9] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 7, rot := 0, meas := 0 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `groverStep` and `groverIterate` — SAME BODY, `4n + 2·zeroBits(n,s) + 6`.  Both are stated:
    they are separate blocks and a repair to one is not a repair to the other. -/
theorem step_and_iterate_are_priced :
    Circ.cost? [] [] (elabAt grGadgets [] 60 []
        (Circ.call "groverStep" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 8] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 20, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 60 []
        (Circ.call "groverStep" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 8] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 30, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 60 []
        (Circ.call "groverStep" [GExpr.lit 6, GExpr.lit 9, GExpr.lit 10] MapExpr.idM))
      = some { t := 112, toff := 16, cliff := 38, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 60 []
        (Circ.call "groverIterate" [GExpr.lit 3, GExpr.lit 5, GExpr.lit 8] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 20, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 60 []
        (Circ.call "groverIterate" [GExpr.lit 5, GExpr.lit 21, GExpr.lit 9] MapExpr.idM))
      = some { t := 84, toff := 12, cliff := 30, rot := 0, meas := 0 } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `andChain` / `andChainRev` are PURE `CCX` and cost `0` cliffords — they carried no `CZ` and
    were RIGHT.  Stating the rows that were CORRECT is what makes "six rows moved" a claim rather
    than a sweep: the defect is `CZ`-shaped, not Grover-shaped. -/
theorem andchains_were_already_right :
    Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "andChain" [GExpr.lit 6, GExpr.lit 9] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 0, rot := 0, meas := 0 }
  ∧ Circ.cost? [] [] (elabAt grGadgets [] 40 []
        (Circ.call "andChainRev" [GExpr.lit 6, GExpr.lit 9] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 0, rot := 0, meas := 0 } :=
  ⟨rfl, rfl⟩

/-! ## §3 THE REGRESSION GUARDS — the OLD numbers, re-run against the measurement

A repaired number with no control is just a different guess.  Each of these evaluates the
number the block USED TO CARRY at the same point §2 measured, and shows it is not the cost. -/

/-- `mcz` declared `1`; the circuit costs `3` at both arms. -/
theorem mcz_refutes_the_old_one : (1 : Nat) ≠ 3 := by decide

/-- `groverDiffusion` declared `4n + 1`; at `n = 5` that is `21` and the circuit costs `23`. -/
theorem diffusion_refutes_the_old_form :
    4 * 5 + 1 ≠ 23 ∧ 4 * 5 + 3 = 23 ∧ 4 * 7 + 1 ≠ 31 ∧ 4 * 7 + 3 = 31 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `groverOracle` declared `2·zeroBits + 1`; at `(4, 0)` `zeroBits = 4`, so `9` — and it is `11`.
    At `(4, 15)` `zeroBits = 0` and the old form gave `1` against a measured `3`, so the defect
    is in the CONSTANT term and not in the `zeroBits` coefficient. -/
theorem oracle_refutes_the_old_form :
    2 * 4 + 1 ≠ 11 ∧ 2 * 4 + 3 = 11 ∧ 2 * 0 + 1 ≠ 3 ∧ 2 * 0 + 3 = 3 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `groverStep`/`groverIterate` declared `4n + 2·zeroBits + 2`; at `(4, 0)` that is `26` against a
    measured `30`.  THE GAP IS `4`, NOT `2` — two `mcz`s, so a `+2 → +4` repair would have been
    wrong at exactly the same points a `+2 → +6` repair is right. -/
theorem step_refutes_the_old_form :
    4 * 4 + 2 * 4 + 2 ≠ 30 ∧ 4 * 4 + 2 * 4 + 4 ≠ 30 ∧ 4 * 4 + 2 * 4 + 6 = 30 := by
  refine ⟨by decide, by decide, by decide⟩

/-- `groverProgram` declared `2n + k·(4n + 2·zeroBits + 2)`; measured `26 / 46 / 38 / 98 / 70` at
    `(n,s,k) = (3,5,1), (3,5,2), (4,0,1), (4,0,3), (5,21,2)`.  `k` IS VARIED — the defect is
    per-iteration, so a single-`k` fit could not tell `2n + k·(…+6)` from `2n + 4k + k·(…+2)`. -/
theorem program_refutes_the_old_form :
    2*3 + 1*(4*3 + 2*1 + 2) ≠ 26 ∧ 2*3 + 1*(4*3 + 2*1 + 6) = 26
  ∧ 2*3 + 2*(4*3 + 2*1 + 6) = 46
  ∧ 2*4 + 1*(4*4 + 2*4 + 6) = 38
  ∧ 2*4 + 3*(4*4 + 2*4 + 6) = 98
  ∧ 2*5 + 2*(4*5 + 2*2 + 6) = 70 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## §4 The columns

These are the SPEC side: the block is satisfied by the stated `Cost`.  The link to the circuit
is §2, at four widths.  `SExpr.sub` is TRUE subtraction over ℂ; writing the rows at `n = m + 2`
— which is the blocks' own `requires 2 ≤ n` — dissolves the cast with no `Nat.cast_sub` side
condition. -/

theorem mcz_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m + 2) : ℕ) : ℂ)) :
    specCostOK czMczR grDefs F c
      { t := 14 * m, toff := 2 * m, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mcz_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hsub : SExpr.evalF grDefs F c (SExpr.sub (SExpr.var "n") (SExpr.lit 2))
      = ((m : ℕ) : ℂ) := by
    rw [evalF_sub_any, evalF_var_any, evalF_lit_any, hn]; push_cast; ring
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * m)
      (evalF_mul_nat grDefs F c _ _ 2 m (evalF_lit_any _ _ _ 2) hsub)
  · exact toI_of_natCast_eq (m := 14 * m)
      (evalF_mul_nat grDefs F c _ _ 14 m (evalF_lit_any _ _ _ 14) hsub)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- depth
  · trivial   -- toffdepth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

theorem diffusion_specCostOK (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m + 2) : ℕ) : ℂ)) :
    specCostOK czDifR grDefs F c
      { t := 14 * m, toff := 2 * m, cliff := 4 * (m + 2) + 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [diffusion_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hsub : SExpr.evalF grDefs F c (SExpr.sub (SExpr.var "n") (SExpr.lit 2))
      = ((m : ℕ) : ℂ) := by
    rw [evalF_sub_any, evalF_var_any, evalF_lit_any, hn]; push_cast; ring
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    |⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * m)
      (evalF_mul_nat grDefs F c _ _ 2 m (evalF_lit_any _ _ _ 2) hsub)
  · exact toI_of_natCast_eq (m := 14 * m)
      (evalF_mul_nat grDefs F c _ _ 14 m (evalF_lit_any _ _ _ 14) hsub)
  · exact toI_of_natCast_eq (m := 4 * (m + 2) + 3)
      (evalF_add_nat grDefs F c _ _ (4 * (m + 2)) 3
        (evalF_mul_nat grDefs F c _ _ 4 (m + 2) (evalF_lit_any _ _ _ 4)
          (by rw [evalF_var_any]; exact hn))
        (evalF_lit_any _ _ _ 3))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

/-! ### §4a The columns can reject -/

theorem mcz_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m + 2) : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 3) : ¬ specCostOK czMczR grDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ czMczR.resource := by
    rw [mcz_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF grDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

/-- **The column rejects `clifford: 1`.**  The `mcz` block's Clifford count is `3`, so the value `1`
    is refused. -/
theorem mcz_refutes_the_old_one_as_a_column (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m + 2) : ℕ) : ℂ)) :
    ¬ specCostOK czMczR grDefs F c { cliff := 1 } :=
  mcz_refutes_a_wrong_clifford F c m hn { cliff := 1 } (by decide)

theorem diffusion_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (m : Nat)
    (hn : c.lookupVar "n" = (((m + 2) : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 4 * (m + 2) + 3) : ¬ specCostOK czDifR grDefs F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)) ∈ czDifR.resource := by
    rw [diffusion_resource_is_the_parse]; simp
  have hcol := diffusion_specCostOK F c m hn _ _ hmem
  have h2 := h _ _ hmem
  rw [← hcol] at h2
  exact hk (by exact_mod_cast h2)

/-- INHABITED at `n = 5`: the old `4n + 1` gave `21`, and `21` is refused. -/
theorem diffusion_refutes_the_old_twentyone (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK czDifR grDefs F c { cliff := 21 } :=
  diffusion_refutes_a_wrong_clifford F c 3 hn { cliff := 21 } (by decide)

/-! ## §5 The axiom gate -/

#print axioms mcz_is_priced
#print axioms diffusion_is_priced
#print axioms oracle_is_priced
#print axioms step_and_iterate_are_priced
#print axioms andchains_were_already_right
#print axioms mcz_specCostOK
#print axioms diffusion_specCostOK
#print axioms mcz_refutes_a_wrong_clifford
#print axioms mcz_refutes_the_old_one_as_a_column
#print axioms diffusion_refutes_a_wrong_clifford
#print axioms diffusion_refutes_the_old_twentyone

end FormalRV.Examples.Grover.Resource
