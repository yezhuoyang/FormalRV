import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.ZeroTable.ZeroTableWitness
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CosetPrep
import FormalRV.QParamSpec.Basis.Coset.CosetPrepBasis
import FormalRV.QParamSpec.GateLocality
import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.Examples.Lookup.SegCohGeneric

/-!
The shared zero-table witness needs only support on untouched preparation cells.
This proof preserves arbitrary work states and uses the existing coset command.
The exact source lowering of the full prefix is a separate obligation.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.ZeroTablePreparation

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetPrep
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.ZeroTableWitness (dim)
open FormalRV.Audit.GidneyEkera2021.ZeroTableWitness (params arrays)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geProgC geGadgets)

/-- Work addends/carries, QROM ancillas, zero exponent and all fresh records. -/
def protectedWire (q : Nat) : Prop :=
  (4 ≤ q ∧ q < 9) ∨ (13 ≤ q ∧ q < 18) ∨ q = 20 ∨ q = 21 ∨ q = 28 ∨ q = 29 ∨
    q = 36 ∨ q = 37 ∨ q = 44 ∨ q = 45 ∨ (59 ≤ q ∧ q < 65) ∨ 72 ≤ q

instance (q : Nat) : Decidable (protectedWire q) := by
  unfold protectedWire
  infer_instance

def cells : List (Nat × Bool) :=
  ((List.range dim).filter (fun q ↦ decide (protectedWire q))).map (fun q ↦ (q, false))

/-- The first four statements are extracted from the checked program AST. -/
def source : Circ :=
  match geProgC with
  | .seq a (.seq b (.seq c (.seq d _))) => .seq a (.seq b (.seq c d))
  | _ => .skip

noncomputable def command : BaseCom dim :=
  Com.useq (cosetCom dim 4 4 15 15 1 0 50 54)
    (Com.useq (cosetCom dim 4 4 15 15 0 9 50 54)
      (Com.useq (FormalRV.QParam.Ex1.hBandCom dim 59 6) (Com.embedU (BaseUCom.X 71))))


end FormalRV.Audit.GidneyEkera2021.ZeroTablePreparation
