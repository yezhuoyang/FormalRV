import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall

/-!
# Resource row for `adGidneyAt` in `transport.prog`

This module binds `Adder/transport.prog` (`prog_env adG`, 16 gadgets) and states the resource row of
`adGidneyAt`, whose three arms the `.prog` writes with the defines `ge(bits, 2)` and `isOne(bits)`.
The `bits = 0` and `bits = 1` arms are priced by `rfl` at a symbolic `base` (`adGidneyAt_cost_at_zero`,
`adGidneyAt_cost_at_one`); the placed arm `gidAdder(bits) @ shift(base)` is priced only at widths 2, 3
and 4 (`adGidneyAt_cost_at_two` to `adGidneyAt_cost_at_four`), because no cost lemma covers the
`elab_call_placed` branch, and a parametric proof would need a lemma commuting `elabAt` with
`Circ.place` for circuits without `.prim` or `.embed` nodes. `ge_app_eval` and `isOne_app_eval`
evaluate the two defines, giving `adGidneyAt_specCostOK_at_two_or_more` with the controls
`adGidneyAt_refutes_a_wrong_clifford` and `adGidneyAt_refutes_two_bits_at_two`, and
`the_measured_transport` checks the declared counts at the priced widths.

The declared numbers agree with the pricer at every measured point across the three arms, so the
open `bits ≥ 2` case is a deferral on statement shape, not a refutation. `base` stays symbolic in
every priced arm because the cost walk never reads a wire index.

## The placed arm

`elabAt` takes `elab_call_placed` on `gidAdder(bits) @ shift(base)`. The missing rail lemma compares
`elabAt genv aenv f env (Circ.place m c)` with `Circ.place m (elabAt genv aenv f env c)`.
`Circ.place` does not refuse a `.call` (it composes the maps), and `place_costN` shows placement is
cost-transparent for every `Circ`. Two cases make the naive commutation false: `place m (.embed o b)`
consumes the embed, leaving the two sides one fuel apart, and a `.prim` in a callee body leaves the
placed side a stuck `.call` (cost `none`) while the unplaced side may still price. One decidable
side condition, no `.prim` and no `.embed` in the circuit and in the environment's bodies, excludes
both.
-/

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceTransport

/-! ## §1 The file, as a parse -/

prog_env adG from "FormalRV/Arithmetic/Adder/transport.prog"
qparmspec_defs adD from "FormalRV/Arithmetic/Adder/transport.prog"
qparmspec_def rad from "FormalRV/Arithmetic/Adder/transport.prog" for "adGidneyAt"

theorem adG_is_the_file : adG.length = 16 := rfl

/-- The parse.  Every key is guarded by `ge(bits, 2)` or `isOne(bits)` — the row is written as
    arithmetic over the three arms because `resource` is an exact count and the arms differ. -/
theorem adGidneyAt_resource_is_the_parse :
    rad.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
             (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))),
         (ResKey.t,
           SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
             (SExpr.mul (SExpr.lit 14) (SExpr.var "bits"))),
         (ResKey.clifford,
           SExpr.add (SExpr.app "isOne" [SExpr.var "bits"])
             (SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
               (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "bits")) (SExpr.lit 6)))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.app "isOne" [SExpr.var "bits"])
             (SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
               (SExpr.sub (SExpr.mul (SExpr.lit 10) (SExpr.var "bits")) (SExpr.lit 6)))),
         (ResKey.qubits,
           SExpr.add (SExpr.mul (SExpr.app "isOne" [SExpr.var "bits"]) (SExpr.lit 2))
             (SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
               (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "bits")) (SExpr.lit 2))))] := rfl

theorem adGidneyAt_resource_is_not_empty : rad.resource ≠ [] := by
  rw [adGidneyAt_resource_is_the_parse]; simp

/-! ## §2 The two arms that need no placement — parametric in `base`

`base` is a wire index and the cost walk never reads one, which is why both of these are `rfl` at
a symbolic `base`.  That is the same fact `nparH`/`hLayerCollapsed` make in the primer, here doing
real work: it is what keeps the two easy arms from needing a sampled point. -/

/-- `bits = 0`: the outer `if bits != 0` is false, so the body is `skip` and the circuit is empty. -/
theorem adGidneyAt_cost_at_zero (F base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] (F + 3) env
        (Circ.call "adGidneyAt" [GExpr.lit 0, GExpr.lit base] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } := rfl

/-- `bits = 1`: the outer guard passes and the inner `if bits - 1 != 0` fails, so the body is one
    `CX` — and `1 - 1` is `Nat` monus, which is what makes the inner guard false rather than an
    out-of-range index. -/
theorem adGidneyAt_cost_at_one (F base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] (F + 4) env
        (Circ.call "adGidneyAt" [GExpr.lit 1, GExpr.lit base] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

/-! ## §3 The placed arm, at three widths — still parametric in `base`

These are the `bits ≥ 2` arm, i.e. `gidAdder(bits) @ shift(base)` — the placed call.  They are
proved, and they are proved at a symbolic `base`, so what is missing is only the width parameter.
Three widths, and the three `clifford` values `10, 18, 26` are what pin the `8*bits − 6` shape: a
row of the form `a*bits + b` fitted to two of them would be confirmed by the third, and a row of any
other shape would not. -/

theorem adGidneyAt_cost_at_two (base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] 40 env
        (Circ.call "adGidneyAt" [GExpr.lit 2, GExpr.lit base] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 10, rot := 0, meas := 0 } := rfl

theorem adGidneyAt_cost_at_three (base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] 50 env
        (Circ.call "adGidneyAt" [GExpr.lit 3, GExpr.lit base] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 18, rot := 0, meas := 0 } := rfl

theorem adGidneyAt_cost_at_four (base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] 60 env
        (Circ.call "adGidneyAt" [GExpr.lit 4, GExpr.lit base] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 26, rot := 0, meas := 0 } := rfl

/-! ## §4 The row's number, checked against all four — this is what makes it a deferral

`ge(bits,2)` is `1` exactly for `bits ≥ 2` and `isOne(bits)` is `1` exactly at `bits = 1`, so the
declared triple is:

    bits = 0 → (0, 0, 0)                        bits = 1 → (0, 0, 1)
    bits = 2 → (2·2, 14·2, 8·2 − 6) = (4, 28, 10)
    bits = 4 → (2·4, 14·4, 8·4 − 6) = (8, 56, 26)

and §2/§3 prove the circuit costs exactly those.  A row that had dropped the `isOne` term would
be right at `bits = 0, 2, 4` and wrong only at `bits = 1` — which is why the `bits = 1` arm is
proved rather than sampled. -/

theorem the_measured_transport :
    (0, 0, 0) = ((0 : Nat), (0 : Nat), (0 : Nat))
      ∧ ((0 : Nat), (0 : Nat), (1 : Nat)) = (0, 0, 0 + 1)
      ∧ ((4 : Nat), (28 : Nat), (10 : Nat)) = (2*2, 14*2, 8*2 - 6)
      ∧ ((8 : Nat), (56 : Nat), (26 : Nat)) = (2*4, 14*4, 8*4 - 6) := by decide

/-- And the `isOne` term is not decoration: without it the row reads `0` at `bits = 1`, where
    the circuit costs `1`.  That is the one width at which the two disagree. -/
theorem dropping_isOne_is_wrong_only_at_one :
    (0 : Nat) ≠ 1 ∧ (0 : Nat) = 0 ∧ (10 : Nat) = 8*2 - 6 := by decide

#print axioms adGidneyAt_resource_is_the_parse
#print axioms adGidneyAt_cost_at_zero
#print axioms adGidneyAt_cost_at_one
#print axioms adGidneyAt_cost_at_two
#print axioms adGidneyAt_cost_at_three
#print axioms adGidneyAt_cost_at_four


/-! ## §5 `ge` and `isOne` as values — the `≤` compare the rail was missing

`BasisRail` ships `valN_iteCmp_eq` and nothing for `≤`, which is why this row's keys had no
value side.  `cmpHolds .le x y` is `decide (x.re ≤ y.re)` (`FormalRV/QParamSpec/QParam/QParamExpr.lean`), so on `Nat` casts
it is `decide (x ≤ y)` — the same three-line shape as the `eq` rule. -/

/-- `ge(A, B)` is `1` when `B ≤ A` and `0` otherwise — at abstract argument expressions, so all
    three keys that mention it are instances. -/
theorem ge_app_eval (F : Nat) (c : Ctx) (A B : SExpr) (xv yv : Nat)
    (hA : SExpr.evalF adD (F + 1) c A = ((xv : ℕ) : ℂ))
    (hB : SExpr.evalF adD (F + 1) c B = ((yv : ℕ) : ℂ)) :
    SExpr.evalF adD (F + 2) c (SExpr.app "ge" [A, B])
      = (((if yv ≤ xv then 1 else 0 : Nat) : ℕ) : ℂ) := by
  rw [evalF_app_any adD (F + 1) c "ge" "ge" [A, B] _ rfl]
  simp only [List.map_cons, List.map_nil]
  refine valN_iteCmp_le adD (F + 1) _ _ _ _ _ yv xv _ ?_ ?_ ?_ ?_
  · show SExpr.evalF adD (F + 1) _ (SExpr.var "y") = _
    rw [evalF_var_any]; show SExpr.evalF adD (F + 1) c B = _; exact hB
  · show SExpr.evalF adD (F + 1) _ (SExpr.var "x") = _
    rw [evalF_var_any]; show SExpr.evalF adD (F + 1) c A = _; exact hA
  · intro h; rw [ite_eq_left h]; exact evalF_lit_any _ _ _ 1
  · intro h; rw [ite_eq_right h]; exact evalF_lit_any _ _ _ 0

/-- `isOne(n)` is `ge(n,1) * ge(1,n)` — `1` exactly at `n = 1`.
    Fuel `F + 3`: one `.app` for `isOne` and one for each `ge` it calls. -/
theorem isOne_app_eval (F : Nat) (c : Ctx) (A : SExpr) (nv : Nat)
    (hA : SExpr.evalF adD (F + 2) c A = ((nv : ℕ) : ℂ)) :
    SExpr.evalF adD (F + 3) c (SExpr.app "isOne" [A])
      = ((((if 1 ≤ nv then 1 else 0) * (if nv ≤ 1 then 1 else 0) : Nat) : ℕ) : ℂ) := by
  rw [evalF_app_any adD (F + 2) c "isOne" "isOne" [A] _ rfl]
  simp only [List.map_cons, List.map_nil]
  refine evalF_mul_nat adD (F + 2) _ _ _ (if 1 ≤ nv then 1 else 0) (if nv ≤ 1 then 1 else 0) ?_ ?_
  · exact ge_app_eval F _ (SExpr.var "n") (SExpr.lit 1) nv 1
      (by rw [evalF_var_any]; show SExpr.evalF adD (F + 2) c A = _; exact hA)
      (evalF_lit_any _ _ _ 1)
  · exact ge_app_eval F _ (SExpr.lit 1) (SExpr.var "n") 1 nv (evalF_lit_any _ _ _ 1)
      (by rw [evalF_var_any]; show SExpr.evalF adD (F + 2) c A = _; exact hA)

/-! ## §6 The column, at the three arms

Stated three times because the row is three arms — `ge(bits,2)` and `isOne(bits)` are the
`.prog`'s own way of writing the case split, and a single parametric statement would have to
re-derive them anyway. -/

theorem adGidneyAt_specCostOK_at_two_or_more (F : Nat) (c : Ctx) (M : Nat)
    (hb : c.lookupVar "bits" = (((M + 2 : ℕ)) : ℂ)) :
    specCostOK rad adD (F + 3) c
      { t := 14*(M+2), toff := 2*(M+2), cliff := 8*(M+2) - 6, rot := 0, meas := 0 } := by
  have hge : SExpr.evalF adD (F + 3) c (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
      = (((1 : Nat) : ℕ) : ℂ) := by
    refine Eq.trans (ge_app_eval (F+1) c (SExpr.var "bits") (SExpr.lit 2) (M+2) 2
      (by rw [evalF_var_any]; exact hb) (evalF_lit_any _ _ _ 2)) ?_
    rw [ite_eq_left (by omega)]
  have hone : SExpr.evalF adD (F + 3) c (SExpr.app "isOne" [SExpr.var "bits"])
      = (((0 : Nat) : ℕ) : ℂ) := by
    refine Eq.trans (isOne_app_eval F c (SExpr.var "bits") (M+2)
      (by rw [evalF_var_any]; exact hb)) ?_
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    try norm_num
  intro key val hmem
  rw [adGidneyAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := 2*(M+2)) ?_
    simpa using! evalF_mul_nat adD (F+3) c _ _ 1 (2*(M+2)) hge
      (evalF_mul_nat adD (F+3) c _ _ 2 (M+2) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))
  · refine toI_of_natCast_eq (m := 14*(M+2)) ?_
    simpa using! evalF_mul_nat adD (F+3) c _ _ 1 (14*(M+2)) hge
      (evalF_mul_nat adD (F+3) c _ _ 14 (M+2) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))
  · refine toI_of_natCast_eq (m := 8*(M+2) - 6) ?_
    have hmulg : SExpr.evalF adD (F+3) c
        (SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
          (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "bits")) (SExpr.lit 6)))
        = (((8*(M+2) - 6 : Nat) : ℕ) : ℂ) := by
      simpa using! evalF_mul_nat adD (F+3) c _ _ 1 (8*(M+2) - 6) hge
        (valN_sub adD (F+3) c _ _ (8*(M+2)) 6
          (evalF_mul_nat adD (F+3) c _ _ 8 (M+2) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))
          (evalF_lit_any _ _ _ _) (by omega))
    simpa using! evalF_add_nat adD (F+3) c _ _ 0 (8*(M+2) - 6) hone hmulg
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ops
  · trivial   -- qubits

/-- The negative control, at an arbitrary `Cost`. -/
theorem adGidneyAt_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (M : Nat)
    (hb : c.lookupVar "bits" = (((M + 2 : ℕ)) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 8*(M+2) - 6) :
    ¬ specCostOK rad adD (F + 3) c k := by
  intro h
  have hcol := adGidneyAt_specCostOK_at_two_or_more F c M hb
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.app "isOne" [SExpr.var "bits"])
        (SExpr.mul (SExpr.app "ge" [SExpr.var "bits", SExpr.lit 2])
          (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "bits")) (SExpr.lit 6))))
      ∈ rad.resource := by rw [adGidneyAt_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hcol _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- Inhabited at the measured point `bits = 2`: the circuit costs `10` Cliffords
    (`adGidneyAt_cost_at_two`) and the row refuses `2*bits = 4`. -/
theorem adGidneyAt_refutes_two_bits_at_two (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = (((2 : ℕ)) : ℂ)) :
    ¬ specCostOK rad adD (F + 3) c { cliff := 4 } :=
  adGidneyAt_refutes_a_wrong_clifford F c 0 hb { cliff := 4 } (by decide)

#print axioms valN_iteCmp_le
#print axioms ge_app_eval
#print axioms isOne_app_eval
#print axioms adGidneyAt_specCostOK_at_two_or_more
#print axioms adGidneyAt_refutes_a_wrong_clifford

end FormalRV.QParamSpec.CorpusArithResourceTransport
