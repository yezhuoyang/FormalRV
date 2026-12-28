import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2StepCoherent
import FormalRV.Verifier.ProofGate

/-!
# `abUnreduce`, lowered: the loop over the inverse reduction step on a window

`abUnreduce` of `AliceBob.prog` is a loop of `D - cl` trips. Trip `u` calls Gidney2025's inverse
long-division step `gUnloop2Step` at `n = cl`, placed `3*u` wires up the discrete-logarithm register
(`u` register positions), with its record base at `cb + u*(2*cl-1)`: every trip writes `2*cl - 1`
records. The gadget declares `gUnloop2`'s record band, `(D-cl)*(D+cl-2)` records from `cb`; the
trips write its first `(D-cl)*(2*cl-1)` (`cbAt_in_band`: a trip exists only when `cl + 1 ≤ D`, and
then `2*cl - 1 ≤ D + cl - 2`). This module fixes that layout (`cbAt`), names the command of one trip
(`cell`, Gidney2025's `HoareUnloop2StepCoherent.command` at the window's placement) and of the loop
(`command`), and lowers the parsed call to the ascending chain of the trips (`abUnreduce_lower`).

It follows Gidney2025's `Unloop2Row`, which lowers `gUnloop2`. There trip `u` runs the step at
`n = cl+u` on the fixed base `dlogBase` and writes `2*(cl+u)-1` records, which fill the band; here
the step's width is fixed and its placement moves. The step is called in the gadget table
`abGadgets`; it is one of the gadgets taken from `Gidney2025.prog`, so its elaboration is
Gidney2025's (`ab_g25_elab`) and the lowering of one trip is `Unloop2Row.u2Trip_lower`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Unreduce

open FormalRV.Core
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExE (comAsc toBaseCom_unrollAsc_lt elab_forRange_at)
open FormalRV.QParamSpec.GenvCongr (callNames)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)
open FormalRV.Audit.Gidney2025.Unloop2Row (u2Trip_lower)

/-! ## The loop's layout -/

/-- trip `k`'s record base: each of the trips before it wrote `2*cl - 1` records -/
def cbAt (cl cb k : Nat) : Nat := cb + k * (2 * cl - 1)

theorem cbAt_succ (cl cb k : Nat) : cbAt cl cb (k + 1) = cbAt cl cb k + (2 * cl - 1) := by
  unfold cbAt
  rw [Nat.succ_mul, Nat.add_assoc]

/-- the records of the trips lie in the gadget's declared record band, which is `gUnloop2`'s: the
first `k` trips write `k*(2*cl-1)` records, at most `(D-cl)*(D+cl-2)` -/
theorem cbAt_in_band (D cl cb k : Nat) (hk : k ≤ D - cl) :
    cbAt cl cb k ≤ cb + (D - cl) * (D + cl - 2) := by
  unfold cbAt
  apply Nat.add_le_add_left
  rcases Nat.eq_zero_or_pos (D - cl) with h0 | hpos
  · have hk0 : k = 0 := by omega
    rw [hk0, Nat.zero_mul]
    exact Nat.zero_le _
  · exact Nat.mul_le_mul hk (by omega)

/-! ## The loop, lowered -/

/-- trip `k`'s command: Gidney2025's inverse step at `n = cl`, placed `3*k` wires up, on trip `k`'s
record base -/
noncomputable def cell (dim cl modulus dlogBase cb : Nat) (k : Nat) : BaseCom dim :=
  HoareUnloop2StepCoherent.command dim cl cl modulus (dlogBase + 3 * k) (cbAt cl cb k)

/-- the loop's command: the trips in ascending order -/
noncomputable def command (dim D cl modulus dlogBase cb : Nat) : BaseCom dim :=
  comAsc (cell dim cl modulus dlogBase cb) (D - cl)

/-- the loop of `abUnreduce` at literal arguments -/
def loopBody (D cl modulus dlogBase cb : Nat) : Circ :=
  Circ.forRange "u" (GExpr.lit 0) ((GExpr.lit D).sub (GExpr.lit cl))
    (Circ.call "gUnloop2Step"
      [GExpr.lit cl, GExpr.lit cl, GExpr.lit modulus,
       (GExpr.lit dlogBase).add ((GExpr.lit 3).mul (GExpr.var "u")),
       (GExpr.lit cb).add ((GExpr.var "u").mul
         (((GExpr.lit 2).mul (GExpr.lit cl)).sub (GExpr.lit 1)))]
      MapExpr.idM)

/-- the loop calls only Gidney2025's step -/
theorem loopBody_calls (D cl modulus dlogBase cb : Nat) :
    ∀ x ∈ callNames (loopBody D cl modulus dlogBase cb), x ∈ g25Names := by
  intro x hx
  simp [loopBody, callNames, FormalRV.QParamSpec.GenvCongr.resolved, isRev, dropRev] at hx
  subst hx
  decide

/-- the parsed call `abUnreduce(D, cl, modulus, dlogBase, cb)` lowers to the chain of its trips -/
theorem abUnreduce_lower (dim D cl modulus dlogBase cb F : Nat) (hcl : 2 ≤ cl)
    (env venv : List (String × Nat)) :
    (elabAt abGadgets [] (F + 28) env
        (Circ.call "abUnreduce"
          [GExpr.lit D, GExpr.lit cl, GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (command dim D cl modulus dlogBase cb) := by
  obtain ⟨m, rfl⟩ : ∃ m, cl = m + 2 := ⟨cl - 2, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := abGadgets) (aenv := []) (f := F + 27) (env := env)
        (n := "abUnreduce") (m := MapExpr.idM) (h := rfl)
        [GExpr.lit D, GExpr.lit (m + 2), GExpr.lit modulus, GExpr.lit dlogBase, GExpr.lit cb]
        (hm := rfl)]
  show (elabAt abGadgets [] (F + 27) env (loopBody D (m + 2) modulus dlogBase cb)).toBaseCom []
    dim venv 0 = _
  rw [ab_g25_elab [] (F + 27) env _ (loopBody_calls D (m + 2) modulus dlogBase cb), loopBody,
    elab_forRange_at gGadgets [] (F + 26) env "u" (GExpr.lit 0)
      ((GExpr.lit D).sub (GExpr.lit (m + 2))) _ (D - (m + 2)) rfl]
  refine toBaseCom_unrollAsc_lt [] venv 0 _ (cell dim (m + 2) modulus dlogBase cb) (D - (m + 2))
    (fun k _ ↦ ?_)
  exact u2Trip_lower dim m (m + 2) modulus (dlogBase + 3 * k) (cbAt (m + 2) cb k) F
    (("u", (GExpr.lit 0).eval env [] + k) :: env) venv _ _ _ _ _
    rfl rfl rfl (by simp [nexpr_eval]) (by simp [nexpr_eval, cbAt])

#verify_clean abUnreduce_lower

end FormalRV.Audit.AliceBob.Semantic.Unreduce
