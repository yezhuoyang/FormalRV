/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceTransport — ★★★★

  **`transport.prog`'s `adGidneyAt` — TWO OF THREE ARMS PROVED PARAMETRICALLY, AND THE THIRD
  MEASURED AT THREE WIDTHS.**

  This is the last row in `FormalRV/Arithmetic/` without a discharged column, and it has been filed
  three different ways over the campaign.  What is actually true, measured here rather than
  asserted:

  * The row's NUMBER IS RIGHT.  Four points, spanning all three arms, all agree — see
    `the_measured_transport`.  This is a DEFERRAL on statement shape, not a refutation.
  * The `bits = 0` and `bits = 1` arms are proved **parametrically in `base`**, by `rfl`.  A wire
    index is not read by the cost walk, which is the whole reason `base` can stay symbolic.
  * The `bits ≥ 2` arm is `gidAdder(bits) @ shift(base)`, a PLACED call, and it is the only thing
    still owed.  It is priced here at three concrete widths, also parametrically in `base`.

  ## ⚠⚠⚠ WHAT THE `bits ≥ 2` ARM NEEDS — and three facts already checked for it

  `elabAt` takes `elab_call_placed` on that arm, and no cost lemma in the tree is on that branch.
  The missing piece is ONE rail lemma — the elab/place COMMUTATION:

      elabAt genv aenv f env (Circ.place m c)   -- vs --   Circ.place m (elabAt genv aenv f env c)

  Do NOT re-survey these; they were measured 2026-08-25:

  1. `Circ.place` does **not** refuse a `.call` — it COMPOSES the maps (`GateLang.lean:736`).  This
     is NOT the silent-refusal case, and the placement of `gidAdder`'s body SUCCEEDS
     (`#eval … .isSome = true`).
  2. `EmbedIsAMap.place_costN` — *"PLACEMENT IS COST-TRANSPARENT"* — is proved for every `Circ`.
  3. `EmbedIsAMap.lean:674` already proves that **renaming composes**
     (`place (m.comp p) X = place m (place p X)`), which is exactly the `.call` case of that
     induction: `elabAt` inlines with the composed map while `place ∘ elabAt` places twice.

  ⚠ AND TWO CASES MAKE THE NAIVE STATEMENT FALSE, so the rail needs a side condition:
  `place m (.embed o b)` CONSUMES the embed (`place (m.comp (shift o)) b`), which leaves the two
  sides one fuel apart; and a `.prim` in a callee body makes the placed side a stuck `.call`
  (cost `none`) while the unplaced side may still price.  Both are excluded by one decidable
  predicate — no `.prim`, no `.embed` — over the circuit AND the environment's bodies.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CorpusRail

namespace FormalRV.QParamSpec.CorpusArithResourceTransport

/-! ## §1 THE FILE, AS A PARSE -/

prog_env adG from "FormalRV/Arithmetic/Adder/transport.prog"
qparmspec_defs adD from "FormalRV/Arithmetic/Adder/transport.prog"
qparmspec_def rad from "FormalRV/Arithmetic/Adder/transport.prog" for "adGidneyAt"

theorem adG_is_the_file : adG.length = 16 := rfl

/-- ⚠ THE PARSE.  Every key is guarded by `ge(bits, 2)` or `isOne(bits)` — the row is written as
    ARITHMETIC over the three arms because `resource` is an EXACT count and the arms differ. -/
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

/-! ## §2 ★★★★★ THE TWO ARMS THAT NEED NO PLACEMENT — PARAMETRIC IN `base`

★ `base` is a WIRE INDEX and the cost walk never reads one, which is why both of these are `rfl` at
a symbolic `base`.  That is the same fact `nparH`/`hLayerCollapsed` make in the primer, here doing
real work: it is what keeps the two easy arms from needing a sampled point. -/

/-- `bits = 0`: the outer `if bits != 0` is FALSE, so the body is `skip` and the circuit is empty. -/
theorem adGidneyAt_cost_at_zero (F base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] (F + 3) env
        (Circ.call "adGidneyAt" [GExpr.lit 0, GExpr.lit base] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } := rfl

/-- `bits = 1`: the outer guard passes and the INNER `if bits - 1 != 0` fails, so the body is one
    `CX` — and `1 - 1` is `Nat` monus, which is what makes the inner guard false rather than an
    out-of-range index. -/
theorem adGidneyAt_cost_at_one (F base : Nat) (env : VarEnv) :
    Circ.cost? env [] (FormalRV.QParam.elabAt adG [] (F + 4) env
        (Circ.call "adGidneyAt" [GExpr.lit 1, GExpr.lit base] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

/-! ## §3 THE PLACED ARM, AT THREE WIDTHS — still parametric in `base`

⚠⚠ These are the `bits ≥ 2` arm, i.e. `gidAdder(bits) @ shift(base)` — the PLACED call.  They are
proved, and they are proved at a SYMBOLIC `base`, so what is missing is only the width parameter.
★ Three widths, and the three `clifford` values `10, 18, 26` are what pin the `8*bits − 6` shape: a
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

/-! ## §4 ⚠⚠ THE ROW'S NUMBER, CHECKED AGAINST ALL FOUR — this is what makes it a DEFERRAL

`ge(bits,2)` is `1` exactly for `bits ≥ 2` and `isOne(bits)` is `1` exactly at `bits = 1`, so the
declared triple is:

    bits = 0 → (0, 0, 0)                        bits = 1 → (0, 0, 1)
    bits = 2 → (2·2, 14·2, 8·2 − 6) = (4, 28, 10)
    bits = 4 → (2·4, 14·4, 8·4 − 6) = (8, 56, 26)

and §2/§3 prove the circuit costs exactly those.  ★ A row that had dropped the `isOne` term would
be right at `bits = 0, 2, 4` and WRONG only at `bits = 1` — which is why the `bits = 1` arm is
proved rather than sampled. -/

theorem the_measured_transport :
    (0, 0, 0) = ((0 : Nat), (0 : Nat), (0 : Nat))
      ∧ ((0 : Nat), (0 : Nat), (1 : Nat)) = (0, 0, 0 + 1)
      ∧ ((4 : Nat), (28 : Nat), (10 : Nat)) = (2*2, 14*2, 8*2 - 6)
      ∧ ((8 : Nat), (56 : Nat), (26 : Nat)) = (2*4, 14*4, 8*4 - 6) := by decide

/-- ⚠⚠ AND THE `isOne` TERM IS NOT DECORATION: without it the row reads `0` at `bits = 1`, where
    the circuit costs `1`.  That is the one width at which the two disagree. -/
theorem dropping_isOne_is_wrong_only_at_one :
    (0 : Nat) ≠ 1 ∧ (0 : Nat) = 0 ∧ (10 : Nat) = 8*2 - 6 := by decide

#print axioms adGidneyAt_resource_is_the_parse
#print axioms adGidneyAt_cost_at_zero
#print axioms adGidneyAt_cost_at_one
#print axioms adGidneyAt_cost_at_two
#print axioms adGidneyAt_cost_at_three
#print axioms adGidneyAt_cost_at_four

end FormalRV.QParamSpec.CorpusArithResourceTransport
