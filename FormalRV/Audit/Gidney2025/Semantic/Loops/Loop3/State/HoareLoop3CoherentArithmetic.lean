import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3ParentPhase

/-!
# Coherent successor and saved sign from the parent table guard

The actual parent table guard determines the coherent successor and its saved sign. `address`, `result` and
`borrow` define the step's address, result and borrow; `result_value` and `phase_value` evaluate them, and the
main result `next_inner` carries the guard to the next inner iteration.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CoherentArithmetic

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3Layout (values)
open HoareLoop3InnerState (inner window)
open HoareLoop3CoherentHandoff (sourceValues)
open HoareLoop3TableAgreement (fuel contribution)
open HoareLoop3RecordGuard (loopRow)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

noncomputable def address (v : String → Nat) (j k x r : Nat) :=
  HoareLoop3Address.copied v (window (v "w3") j x) (window (v "w3") k r) 0

noncomputable def result (T : Tables) (v : String → Nat) (j k x r b : Nat) :=
  (b + contribution T (v "w3") (v "i") j k (address v j k x r)) % v "modulus"

noncomputable def borrow (T : Tables) (v : String → Nat) (j k x r b : Nat) :=
  if b < (v "modulus" - contribution T (v "w3") (v "i") j k
    (address v j k x r)) % v "modulus" then 1 else 0

theorem result_value (F Q : Nat) (c cs : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k x r b m : Nat) (f : Nat → Bool)
    (hu : u < v "W3a" - 2) (hk : k < v "W3b") (hb : b < v "modulus")
    (hcs : ∀ s, cs.lookupVar s = (sourceValues v (u + 2) k f x r b m s : ℂ))
    (hts : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) :
    SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k)) cs
      HoareLoop3StepValue.resultExpr = (result T v (u + 2) k x r b : ℂ) := by
  have he := HoareLoop3StepValue.result_value Q cs
    (sourceValues v (u + 2) k f x r b m) hcs aenv hts
  change SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k)) cs
    HoareLoop3StepValue.resultExpr = (HoareLoop3Middle.result (values v (u + 2) k) aenv
      (address v (u + 2) k x r) b : ℂ) at he
  rw [HoareLoop3TableAgreement.intended_result F c v hv hr aenv ht T hT u k
    (address v (u + 2) k x r) b hu hk (xorNN_lt _ _ _) hb] at he
  exact he

theorem phase_value (F Q : Nat) (c cs : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k x r b m : Nat) (f : Nat → Bool)
    (hu : u < v "W3a" - 2) (hk : k < v "W3b") (hb : b < v "modulus")
    (hcs : ∀ s, cs.lookupVar s = (sourceValues v (u + 2) k f x r b m s : ℂ))
    (hts : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) :
    SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k)) cs
      HoareLoop3A2PostFamily.phase = (-1 : ℂ) ^ (m * borrow T v (u + 2) k x r b) := by
  have he := HoareLoop3A2ValueBridge.phase_value Q cs
    (sourceValues v (u + 2) k f x r b m) hcs aenv hts
  change SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k)) cs
    HoareLoop3A2PostFamily.phase = (-1 : ℂ) ^ (m * HoareModAddBackChain.wrap (v "ell")
      (HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values (values v (u + 2) k))
        0 aenv (address v (u + 2) k x r) b)) at he
  rw [HoareLoop3ParentPhase.source_wrap F c v hv hr aenv ht T hT u k
    (address v (u + 2) k x r) b hu hk (xorNN_lt _ _ _) hb] at he
  exact he

theorem next_inner (F Q : Nat) (c cs : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k x r b m : Nat) (f : Nat → Bool)
    (hu : u < v "W3a" - 2) (hk : k < v "W3b") (hb : b < v "modulus")
    (hrword : r < 2 ^ (v "ell" + 1))
    (hcs : ∀ s, cs.lookupVar s = (sourceValues v (u + 2) k f x r b m s : ℂ))
    (hts : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hf : ∀ p ∈ inner v (u + 2) k x r b, f p.1 = p.2) :
    ∀ p ∈ inner v (u + 2) (k + 1) x r (result T v (u + 2) k x r b),
      basisOf gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k)) cs
        HoareLoop3A2PostFamily.output (fun _ ↦ false) p.1 = p.2 := by
  have h := HoareLoop3Layout.layout_of_requires _ c v hv hr
  have hj : u + 2 < v "W3a" := by omega
  let ctx := HoareLoop3StepUse.context c v (u + 2) k
  have hctx := HoareLoop3StepUse.context_values c v (u + 2) k hv
  have hs := HoareLoop3LookupContract.step_layout F ctx (values v (u + 2) k) hctx
    (HoareLoop3Layout.step_requires F ctx v h (u + 2) k (by omega) hj hk hctx)
  exact HoareLoop3CoherentHandoff.next_inner _ cs v h (u + 2) k x r b _ m f
    (by omega) hj hk hrword hs hcs
    (result_value F Q c cs v hv hr aenv ht T hT u k x r b m f hu hk hb hcs hts) hf

#verify_clean result_value
#verify_clean phase_value
#verify_clean next_inner

end FormalRV.Audit.Gidney2025.HoareLoop3CoherentArithmetic
