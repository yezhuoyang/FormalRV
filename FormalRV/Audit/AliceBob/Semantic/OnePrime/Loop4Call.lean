import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunB
import FormalRV.Audit.AliceBob.Semantic.Bindings.Source

/-!
# The call of `gLoop4` in `abOnePrime`, read at `ell - 1`

`abOnePrime` calls `gLoop4` with the arguments of Gidney2025's `gOnePrime`, under `ell ≤ W4*w4`; the
row of `gLoop4` requires `ell + 1 ≤ W4*w4` and lets the residue range below `2^(ell+1)`. The body of
`gLoop4` does not mention `ell`, so the row is read at the callee valuation `w4v' v`: Gidney2025's
`w4v v` with `ell` one smaller. There the row's bound is `ell ≤ W4*w4` and its residue ranges below
`2^ell`.

This module states what the two valuations share. The lowered command is the same
(`command_w4v'`), the loop's accumulator is the same function of the residue and the accumulator
word (`accumulator_w4v'`, and `A4_w4v'` for Gidney2025's `A4`), and the loop's formals have the same
values (`params_w4v'`); so the call, elaborated in this program's gadget table, lowers to the
command of Gidney2025's fourth call (`gLoop4_lower`). `w4v'_ctx` turns a context that carries
`w4v v` into one that carries `w4v' v` by binding `ell`.

It follows the definition of `w4v` in Gidney2025's `Body/OnePrimeRel2` and the lowering of the call
in `Loops/Loop4/Composition/LoopRow/HoareLoop4LoopLowering`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open CxGenvCongr (callNames)
open ResourceProof (gGadgets)
open HoareLoop4Admission (stepSize)
open HoareLoop4LoopLabels (accumulator)

/-- the fourth loop's call values with `ell` one smaller -/
def w4v' (v : String → Nat) : String → Nat
  | "ell" => v "ell" - 1
  | s => w4v v s

theorem w4v'_ell (v : String → Nat) : w4v' v "ell" = v "ell" - 1 := rfl

/-- every name but `ell` has Gidney2025's call value -/
theorem w4v'_of_ne (v : String → Nat) (s : String) (hs : s ≠ "ell") : w4v' v s = w4v v s := by
  unfold w4v'
  split
  · exact absurd rfl hs
  · rfl

/-- a context that carries Gidney2025's call values carries these once `ell` is bound to
`ell - 1` -/
theorem w4v'_ctx (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (w4v v s : ℂ))
    (s : String) :
    (c.withVar "ell" ((v "ell" - 1 : Nat) : ℂ)).lookupVar s = (w4v' v s : ℂ) := by
  by_cases hs : s = "ell"
  · subst hs; rw [lookupVar_withVar_shadows]; rfl
  · rw [lookupVar_withVar_ne' _ _ _ _ (Ne.symm hs), hv, w4v'_of_ne v s hs]

/-- the loop's record width does not read `ell` -/
theorem stepSize_w4v' (v : String → Nat) : stepSize (w4v' v) = stepSize (w4v v) := rfl

/-- The lowered loop does not read `ell`: at `ell - 1` it is the command of Gidney2025's fourth
call. -/
theorem command_w4v' (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    HoareLoop4LoopLowering.command (w4v' v) aenv tb =
      HoareLoop4LoopLowering.command (w4v v) aenv tb := rfl

/-- the loop's accumulator does not read `ell` -/
theorem accumulator_w4v' (TB : Tables) (v : String → Nat) (p : HoareLoop4Family.Index) :
    ∀ j, accumulator TB (w4v' v) p j = accumulator TB (w4v v) p j
  | 0 => rfl
  | j + 1 => by
    show (accumulator TB (w4v' v) p j + _) % _ = (accumulator TB (w4v v) p j + _) % _
    rw [accumulator_w4v' TB v p j]
    rfl

/-- the accumulator word after the loop at `ell - 1` is Gidney2025's `A4` -/
theorem A4_w4v' (TB : Tables) (v : String → Nat) (r a : Nat) :
    accumulator TB (w4v' v) (0, r, a) (v "W4") = A4 TB v r a :=
  accumulator_w4v' TB v (0, r, a) (v "W4")

/-- `ell` is not a formal of `gLoop4` -/
theorem params_w4v' (v : String → Nat) :
    HoareLoop4LoopLowering.params.map (w4v' v) = HoareLoop4LoopLowering.params.map (w4v v) := rfl

/-- The call of `gLoop4`, elaborated in this program's gadget table at arguments that evaluate to
its formals' values, lowers to the command of Gidney2025's fourth call. -/
theorem gLoop4_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) (hf : 1 ≤ v "f")
    (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) = HoareLoop4LoopLowering.params.map (w4v' v)) :
    (elabAt abGadgets aenv (G + 36) env (.call "gLoop4" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (HoareLoop4LoopLowering.command (w4v v) aenv tb) := by
  rw [ab_g25_elab aenv (G + 36) env _ (by
    intro x hx
    simp [callNames, CxGenvCongr.resolved, isRev, dropRev] at hx
    subst hx
    decide)]
  exact HoareLoop4LoopLowering.call_lower G (w4v v) aenv env tb hT hf args he

#verify_clean w4v'_ctx
#verify_clean command_w4v'
#verify_clean A4_w4v'
#verify_clean gLoop4_lower

end FormalRV.Audit.AliceBob.Semantic.OnePrime
