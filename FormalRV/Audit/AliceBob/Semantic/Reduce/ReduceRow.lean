import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2Row
import FormalRV.Verifier.ProofGate

/-!
# `abReduce`: the parsed row and the lowering of the loop

`abReduce` is `for 0 ≤ u < D - cl: gLoop2Step(cl, cl, modulus, dlogBase + 3*(D-1-u-cl), cb +
u*(2*cl-1))`: each trip runs Gidney2025's long-division step at `n =
cl`, placed on the window of `cl +
2` cells of the register that starts `D-1-u-cl` cells up, and writes `2*cl -
1` record bits. The gadget declares `gLoop2`'s record band, `(D-cl)*(D+cl-2)` bits at `cb`; the
trips write its first `(D-cl)*(2*cl-1)` bits (`cbAt_le_band`). This module pins the parsed row of
`abReduce` (`reduceRow`), names each trip's record base (`cbAt`) and placement (`dbAt`), and lowers
the loop in the program's own gadget table `abGadgets`: one trip is Gidney2025's step command at the
window (`trip_lower`), and the call of `abReduce` is the ascending chain of those commands
(`abReduce_lower`).

It follows Gidney2025's `Loop2Row`, which does the same for `gLoop2`. There the step runs at
`n = D-1-u` on the whole register and trip `u` writes `2*(D-1-u) - 1` record bits; here the step's
width is fixed and the record bases are evenly spaced. The step is Gidney2025's own gadget, taken
by `use`: its call elaborates in `abGadgets` as in Gidney2025's table (`ab_g25_elab`), so the
trip's command is `HoareLoop2StepCoherent.command`, the lowering Gidney2025 proves for
`gLoop2Step`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Reduce

open FormalRV.QParamSpec
open FormalRV.Core
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExE (comAsc elab_forRange_at toBaseCom_unrollAsc_lt)
open FormalRV.QParamSpec.GenvCongr (callNames)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets elab_call_lit_args)
open FormalRV.Audit.Gidney2025.ConstAdders (gLoop2Step_lower)
open FormalRV.Audit.Gidney2025.Loop2Row (andLeaves)

/-! ## The parse -/

qparmspec_def reduceRow from "FormalRV/Audit/AliceBob/AliceBob.prog" for "abReduce"

theorem reduceRow_names_its_unit : reduceRow.unit = "abReduce" := rfl

/-- the row's `requires` has the six conjuncts of `gLoop2`'s: `2 ≤ cl`, `cl ≤ D`, `0 < modulus`,
`modulus < 2^cl`, the record band below `dim`, and the register below the record band -/
theorem reduceRow_requires_has_six_conjuncts : andLeaves reduceRow.requires = 6 := rfl

/-! ## The trips' placements -/

/-- trip `k`'s record base: every trip writes `2*cl - 1` record bits -/
def cbAt (cb cl k : Nat) : Nat := cb + k * (2 * cl - 1)

/-- trip `k`'s register base: the step's `cl + 2` cells start `D-1-k-cl` cells up -/
def dbAt (dlogBase D cl k : Nat) : Nat := dlogBase + 3 * (D - 1 - k - cl)

theorem cbAt_succ (cb cl k : Nat) : cbAt cb cl (k + 1) = cbAt cb cl k + (2 * cl - 1) := by
  unfold cbAt
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem cbAt_ge (cb cl k : Nat) : cb ≤ cbAt cb cl k := Nat.le_add_right _ _

/-- The records of the first `k ≤ D - cl` trips lie in the declared band: a trip exists only when
`cl + 1 ≤ D`, and then its `2*cl - 1` records are at most the `D + cl - 2` of the band's factor. -/
theorem cbAt_le_band (D cl cb k : Nat) (hk : k ≤ D - cl) :
    cbAt cb cl k ≤ cb + (D - cl) * (D + cl - 2) := by
  unfold cbAt
  rcases Nat.eq_zero_or_pos (D - cl) with h0 | hpos
  · have hk0 : k = 0 := by omega
    subst hk0
    simp
  · exact Nat.add_le_add_left (Nat.mul_le_mul hk (by omega)) _

/-! ## The loop, lowered -/

/-- the cell of the loop at trip `u`: Gidney2025's step command at `n = cl` on the window -/
noncomputable def rdCell (dim D cl modulus dlogBase cb : Nat) (u : Nat) : BaseCom dim :=
  HoareLoop2StepCoherent.command dim cl cl modulus (dbAt dlogBase D cl u) (cbAt cb cl u)

/-- One trip's body lowers, in the program's gadget table, to Gidney2025's step command at the
values of its argument expressions. -/
theorem trip_lower (dim n cl modulus dlogBase cb F : Nat)
    (env venv : List (String × Nat))
    (nE clE mdE dbE cbE : GExpr)
    (hnE : nE.eval env [] = n) (hclE : clE.eval env [] = cl)
    (hmdE : mdE.eval env [] = modulus) (hdbE : dbE.eval env [] = dlogBase)
    (hcbE : cbE.eval env [] = cb) :
    (elabAt abGadgets [] (F + 26) env
        (Circ.call "gLoop2Step" [nE, clE, mdE, dbE, cbE] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (HoareLoop2StepCoherent.command dim n cl modulus dlogBase cb) := by
  rw [ab_g25_elab [] (F + 26) env _ (by
    intro x hx
    simp [callNames, FormalRV.QParamSpec.GenvCongr.resolved, isRev, dropRev] at hx
    subst hx
    decide)]
  rw [elab_call_lit_args
        (n := "gLoop2Step") (aenv := []) (f := F + 25) (env := env) rfl
        [nE, clE, mdE, dbE, cbE] rfl]
  simp only [List.map_cons, List.map_nil, hnE, hclE, hmdE, hdbE, hcbE]
  exact gLoop2Step_lower dim n cl modulus dlogBase cb F env venv

/-- The call of `abReduce` lowers to the ascending chain of its `D - cl` trips. -/
theorem abReduce_lower (dim D cl modulus dlogBase cb F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt abGadgets [] (F + 28) env
        (Circ.call "abReduce"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (comAsc (rdCell dim D cl modulus dlogBase cb) (D - cl)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := abGadgets) (aenv := []) (f := F + 27) (env := env)
        (n := "abReduce") (m := MapExpr.idM) (h := rfl)
        [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
        (hm := rfl)]
  show (elabAt abGadgets [] (F + 26 + 1) env
      (Circ.forRange "u" (GExpr.lit 0) ((GExpr.lit D).sub (GExpr.lit cl))
        (Circ.call "gLoop2Step"
          [GExpr.lit cl, GExpr.lit cl, GExpr.lit modulus,
           (GExpr.lit dlogBase).add ((GExpr.lit 3).mul
             ((((GExpr.lit D).sub (GExpr.lit 1)).sub (GExpr.var "u")).sub (GExpr.lit cl))),
           (GExpr.lit cb).add ((GExpr.var "u").mul
             (((GExpr.lit 2).mul (GExpr.lit cl)).sub (GExpr.lit 1)))]
          MapExpr.idM))).toBaseCom [] dim venv 0 = _
  rw [elab_forRange_at abGadgets [] (F + 26) env "u" (GExpr.lit 0)
        ((GExpr.lit D).sub (GExpr.lit cl)) _ (D - cl) rfl]
  refine toBaseCom_unrollAsc_lt [] venv 0 _ (rdCell dim D cl modulus dlogBase cb) (D - cl)
    (fun k _ => ?_)
  exact trip_lower dim cl cl modulus (dbAt dlogBase D cl k) (cbAt cb cl k) F
    (("u", (GExpr.lit 0).eval env [] + k) :: env) venv _ _ _ _ _
    rfl rfl rfl (by simp [nexpr_eval, dbAt]) (by simp [nexpr_eval, cbAt])

#verify_clean cbAt_le_band
#verify_clean trip_lower
#verify_clean abReduce_lower

end FormalRV.Audit.AliceBob.Semantic.Reduce
