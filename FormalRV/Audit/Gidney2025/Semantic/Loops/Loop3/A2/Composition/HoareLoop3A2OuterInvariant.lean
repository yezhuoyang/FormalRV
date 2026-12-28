import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerInvariant
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3RoundHandoff

/-!
# Outer third-loop range: lowering and residue

This module lowers the actual outer third-loop range `statement` (`source_shape`: a `forRange "j"` from
`2` to `W3a` over `iteration`), the range that computes modular exponentiation round by round: the round
(`round_elab`, `round_lower`), each iteration (`iteration_lower`, `iteration_ground`) and the whole range
(`lower`, the command `command`). It defines the residue after `u` outer rounds `residue`, with the
generator the tables' `T.gr i`, and its recursion `residue_succ`. The composition of each iteration's
inner multiplication, swap and readout contracts is not proved here.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2OuterInvariant

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3InnerState (inner window)
open HoareLoop3A2InnerInvariant (outerEnv factor)
open HoareLoop3StepUse (parentEnv)
open HoareLoop3TableAgreement (fuel)
open ResourceProof (gDefs)
open HoareLoop3A2Calls (candidate)
open HoareDlogTables (Tables)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def statement : Circ := match GadgetEnv.find candidate "gLoop3" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq s _))) => s
    | _ => .skip
  | none => .skip

def iteration : Circ := match statement with | .forRange _ _ _ s => s | _ => .skip

theorem source_shape : statement = .forRange "j" (.lit 2) (.var "W3a") iteration ∧
    iteration = .seq HoareLoop3A2InnerInvariant.statement HoareLoop3RoundCalls.statement :=
  ⟨rfl, rfl⟩

noncomputable def iterationCommand (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    BaseCom (v "dim") :=
  .useq (HoareLoop3A2InnerInvariant.command v j aenv) (HoareLoop3RoundCalls.command v j)

theorem round_elab (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    elabAt candidate aenv (G + 7) (outerEnv v j) HoareLoop3RoundCalls.statement =
      elabAt ResourceProof.gGadgets aenv (G + 7) (outerEnv v j)
        HoareLoop3RoundCalls.statement := by rfl

theorem round_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 7) (outerEnv v j)
      HoareLoop3RoundCalls.statement).toBaseCom aenv (v "dim") (outerEnv v j) 0 =
        some (HoareLoop3RoundCalls.command v j) := by
  rw [round_elab]
  exact HoareLoop3RoundCalls.lower G v j aenv

theorem iteration_lower (G : Nat) (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 47) (outerEnv v j) iteration).toBaseCom
      aenv (v "dim") (outerEnv v j) 0 = some (iterationCommand v j aenv) := by
  rw [source_shape.2, elab_seq]
  exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq _ _ _ _ _ _ _ _
    (HoareLoop3A2InnerInvariant.lower G v j aenv)
    (round_lower (G + 39) v j aenv)

theorem iteration_ground : groundAfter candidate 47 iteration = true := by decide

noncomputable def command (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  (List.range (v "W3a" - 2)).foldl
    (fun C u ↦ .useq C (iterationCommand v (u + 2) aenv)) .cskip

theorem lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 48) (parentEnv v) statement).toBaseCom
      aenv (v "dim") (parentEnv v) 0 = some (command v aenv) := by
  have hs (u : Nat) :
      (elabAt candidate aenv (G + 47) (outerEnv v (u + 2)) iteration).toBaseCom
        aenv (v "dim") (parentEnv v) 0 = some (iterationCommand v (u + 2) aenv) := by
    have hg : isGround (elabAt candidate aenv (G + 47) (outerEnv v (u + 2))
        iteration) = true := by
      rw [elab_ge_of_groundAfter candidate aenv 47 (outerEnv v (u + 2))
        iteration iteration_ground (by omega)]
      exact isGround_of_groundAfter candidate aenv 47 _ iteration_ground _
    rw [toBaseCom_env_congr _ hg (v "dim") aenv (parentEnv v) (outerEnv v (u + 2)) 0]
    exact iteration_lower G v (u + 2) aenv
  rw [source_shape.1, elab_forRange]
  simp only [parentEnv, nexpr_eval]
  change (unrollAsc (fun u ↦ elabAt candidate aenv (G + 47) (outerEnv v (2 + u))
    iteration) (v "W3a" - 2)).toBaseCom aenv (v "dim") (parentEnv v) 0 = _
  exact (ExE.toBaseCom_unrollAsc_lt aenv (parentEnv v) 0 _ _ _
    (fun u _ ↦ by simpa only [Nat.add_comm 2 u] using! hs u)).trans
      (congrArg some (FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl _ _))


/-- The residue after `u` outer rounds; the generator is the tables' `T.gr i`. -/
def residue (T : Tables) (v : String → Nat) (u x : Nat) :=
  T.gr (v "i") ^ (x % 2 ^ ((u + 2) * v "w3")) % v "modulus"

theorem residue_succ (T : Tables) (v : String → Nat) (u x : Nat) :
    (residue T v u x * factor T v (u + 2) x) % v "modulus" = residue T v (u + 1) x := by
  unfold residue factor window
  rw [Nat.mod_mul_mod, ← pow_add, ← HoareLoop3Values.window_succ]


#verify_clean source_shape
#verify_clean round_elab
#verify_clean round_lower
#verify_clean iteration_lower
#verify_clean iteration_ground
#verify_clean lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2OuterInvariant
