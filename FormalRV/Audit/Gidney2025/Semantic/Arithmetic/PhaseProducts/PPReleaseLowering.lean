import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering

/-!
# `powerProductRelease`'s body, lowered from the parse

This module shows that the parsed body of `powerProductRelease`, read from
`GadgetEnv.find gGadgets "powerProductRelease"` through the resource proof's `prog_env`, lowers to
the command whose semantics `SharedGadgets/Semantic/Arithmetic/PhaseProducts/PPReleaseCell` proves.
It pins the parse (`pprel_is_the_parse`, `pprel_params`), shows that the `.prog`'s `CZ` is
`controlled_Rz` (`czCom_is_controlled_Rz`), and proves the gadget end to end
(`pprel_release_from_the_parse`) from the shared lowering `rel_body_lower`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.PPRelease

open FormalRV.Audit.SharedGadgets.PPRelease
open FormalRV.Core
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_CX toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom toBaseCom_cz)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)
open FormalRV.Examples.MeasAdder (MxLC)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §2.  The parse, pinned.

The body `ppRelBody` is written in `SharedGadgets/…/PhaseProducts/PPReleaseLowering`, and
`pprel_is_the_parse` checks it against the parser's output for `Gidney2025.prog` by `rfl`. If the
program is edited, that theorem fails. -/

/-- **The transcription is the file.** -/
theorem pprel_is_the_parse :
    (GadgetEnv.find gGadgets "powerProductRelease").map (·.body) =
    some (ppRelBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb")) := rfl

theorem pprel_params :
    (GadgetEnv.find gGadgets "powerProductRelease").map (·.params)
      = some ["k", "addrBase", "ppBase", "cb"] := rfl

/-! ## §3.  The phase gate -/

/-- The lowered `CZ` is the phase gate of `PPReleaseCell`. -/
theorem czCom_is_controlled_Rz (dim a b : Nat) :
    czCom dim a b = (Com.embedU (BaseUCom.controlled_Rz a b lamCZ) : BaseCom dim) := rfl

/-! ## §4.  The gadget, end to end. -/

/-- **`powerProductRelease`, as `Gidney2025.prog` declares it, returns the whole
power-product register to `|0⟩` and owns exactly the `2^k - k - 1` record bits its own `c:` band
declares.**

Read from the file (`pprel_is_the_parse`), elaborated by the real elaborator, lowered by the real
`toBaseCom`, and the resulting channel carries `PPReleaseCell`'s ledger.  No hand-written circuit
appears anywhere in the chain.

The three wire hypotheses are the block's own `requires` (`addrBase + a <= ppBase`,
`ppBase + 2^a <= dim`, `cb + 2^a - a - 1 <= dim`); the fourth (`ppBase + 2^k <= cb`) is the
record/data separation `lookupPP`'s caller supplies. -/
theorem pprel_release_from_the_parse (dim k addrBase ppBase cb gf : Nat) (kE abE pbE cbE : GExpr)
    (aenv : ArrEnv) (env venv : VarEnv)
    (hpp : ppBase + 2 ^ k ≤ dim) (haddr : addrBase + k ≤ ppBase)
    (hcb : ppBase + 2 ^ k ≤ cb) (hcbd : cb + (2 ^ k - k - 1) ≤ dim)
    (hk0 : kE.eval env aenv = k)
    (hpb0 : pbE.eval env aenv = ppBase)
    (habi : ∀ x : Nat, abE.eval (("i", x) :: env) aenv = addrBase)
    (hpbi : ∀ x : Nat, pbE.eval (("i", x) :: env) aenv = ppBase)
    (hki : ∀ x : Nat, kE.eval (("i", x) :: env) aenv = k)
    (hk : ∀ x y : Nat, kE.eval (("S", y) :: ("i", x) :: env) aenv = k)
    (hab : ∀ x y : Nat, abE.eval (("S", y) :: ("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x y : Nat, pbE.eval (("S", y) :: ("i", x) :: env) aenv = ppBase)
    (hcbv : ∀ x y : Nat, cbE.eval (("S", y) :: ("i", x) :: env) aenv = cb) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets aenv (gf + 9) env (ppRelBody kE abE pbE cbE)).toBaseCom aenv dim venv 0 =
      some C ∧ MxLC dim cb (2 ^ k - k - 1) C
            (fun f => relUndoAll k addrBase ppBase (Shared.PPRelease.actFold (relInnerAct ppBase k)
              k f)) := by
  refine ⟨ppReleaseCom dim k addrBase ppBase cb lamCZ,
    rel_body_lower gGadgets dim k addrBase ppBase cb gf kE abE pbE cbE aenv env venv hk0 hpb0 habi hpbi hki
    hk hab hpb hcbv, ?_⟩
  have h := MxLC_ppRelease dim k addrBase ppBase cb lamCZ hpp haddr hcb hcbd
  rwa [relBandWidth k] at h

#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_is_the_parse
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_params
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.czCom_is_controlled_Rz
#verify_clean FormalRV.Audit.Gidney2025.PPRelease.pprel_release_from_the_parse

end FormalRV.Audit.Gidney2025.PPRelease
