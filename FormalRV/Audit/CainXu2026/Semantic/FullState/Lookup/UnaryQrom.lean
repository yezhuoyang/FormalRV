import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.Unlookup

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `unaryQROMSegCoh`: CainXu's parsed call and its row

CainXu's gadget is GE2021's with the control parameter named `ctrlIdx`. Its spec is GE2021's
text with that one name changed, so GE2021's row, which is stated for any block reading the
control through its own name (`UQBlock`), applies at `"ctrlIdx"`. The lowering runs the depth
induction on CainXu's own parsed gadget. -/

namespace CxUQ

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.CainXu2026.HoareLookupLowering (call_body zero_elab succ_elab)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (segLeaf segLeafCell arrAt segElabStep_toBaseCom)
open GEWordContract
open GEFullStatePilot (UQBlock UQName uqBindsN uqCom uqLeaf_lower uq_blockB UQGeom uqPreN uqQN
  uq_rowActionB uq_reqN)
open CxFixup (pfDefs pf_agree pf_closed)
open CxGenvCongr (GenvAgree callNames instantiate_genv_congr block_defEnv_congr)

qparmspec_def sUQx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "unaryQROMSegCoh"

/-- CainXu's spec is GE2021's row at the control name `ctrlIdx` -/
theorem uqx_block : UQBlock sUQx "ctrlIdx" :=
  ⟨rfl, rfl, rfl, rfl, by unfold UQName; decide⟩

/-- the table leaf calls no gadget, so both tables elaborate it alike -/
theorem leaf_same (f W pb ps sl ss ctl base tOff : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt cxGadgets aenv f env (segLeaf W pb ps sl ss ctl base tOff) =
      elabAt geGadgets aenv f env (segLeaf W pb ps sl ss ctl base tOff) := by
  rw [FormalRV.QParam.elabAt_eq_instantiate, FormalRV.QParam.elabAt_eq_instantiate]
  exact instantiate_genv_congr (S := [])
    ⟨fun _ h ↦ absurd h (List.not_mem_nil), fun _ h ↦ absurd h (List.not_mem_nil),
      fun _ h ↦ absurd h (List.not_mem_nil)⟩ aenv f env _
    (fun x hx ↦ by simp [segLeaf, segLeafCell, callNames] at hx)

/-- ★ CainXu's parsed call lowers to `uqCom` at every depth -/
theorem uqx_lower (d : Nat) : ∀ (f dim W ab anc pb ps sl ss ctl base tOff cb : Nat)
    (T : Nat → Nat) (aenv : ArrEnv), (∀ n, arrAt aenv "T" n = T n) →
    ∀ (eenv venv : List (String × Nat)),
      (elabAt cxGadgets aenv (f + 6 * d + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit anc, GExpr.lit pb, GExpr.lit ps,
            GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some (uqCom dim W pb ps sl ss tOff T d ab anc ctl base cb) := by
  induction d with
  | zero =>
    intro f dim W ab anc pb ps sl ss ctl base tOff cb T aenv hT eenv venv
    show (elabAt cxGadgets aenv (f + 7 + 1) eenv _).toBaseCom aenv dim venv 0 = _
    rw [call_body (f + 7), show f + 7 = f + 3 + 4 from rfl, zero_elab (f + 3), leaf_same]
    exact uqLeaf_lower dim W pb ps sl ss ctl base tOff (f + 3) eenv venv aenv _ (hT _)
  | succ d ih =>
    intro f dim W ab anc pb ps sl ss ctl base tOff cb T aenv hT eenv venv
    have l1 := ih (f + 2) dim W ab anc pb ps sl ss (anc + d) (base + 2 ^ d) tOff cb T aenv hT eenv
      venv
    have l2 := ih f dim W ab anc pb ps sl ss (anc + d) base tOff (cb + 2 ^ d - 1) T aenv hT eenv
      venv
    rw [show f + 2 + 6 * d + 8 = f + 6 * d + 9 + 1 by omega, call_body] at l1
    rw [show f + 6 * d + 8 = f + 6 * d + 7 + 1 by omega, call_body] at l2
    rw [show f + 6 * (d + 1) + 8 = f + 6 * d + 13 + 1 by omega, call_body, succ_elab]
    exact segElabStep_toBaseCom aenv dim venv d ab anc ctl cb _ _ _ _ l1 l2

/-- ★★ **`unaryQROMSegCoh`, CainXu's parsed call and its row, at every depth.** -/
theorem uqx_parsedCall (d : Nat) : ∀ (F f dim W ab anc pb ps sl ss ctl base tOff cb : Nat)
    (T : Nat → Nat) (c : Ctx),
    Binds c (uqBindsN "ctrlIdx" dim d W ab anc pb ps sl ss ctl base tOff cb) →
    ∀ (aenv : ArrEnv), (∀ n, arrAt aenv "T" n = T n) →
    (∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) → ∀ (eenv venv : List (String × Nat)),
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (f + 6 * d + 8) eenv
        (Circ.call "unaryQROMSegCoh"
          [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit anc, GExpr.lit pb, GExpr.lit ps,
            GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sUQx CxFullLeaves.cxNewDefs (F + 2 * W + 2) c dim C :=
  fun F f dim W ab anc pb ps sl ss ctl base tOff cb T c hc aenv hT harrT eenv venv ↦
    ⟨_, uqx_lower d f dim W ab anc pb ps sl ss ctl base tOff cb T aenv hT eenv venv,
      (block_defEnv_congr GEFullStatePilot.newDefs CxFullLeaves.cxNewDefs pfDefs pf_agree
        pf_closed (F + 2 * W + 2) sUQx
        (by delta sUQx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
          Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
        (by delta sUQx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim _ c).mp
        (uq_blockB uqx_block d F dim W ab anc pb ps sl ss ctl base tOff cb T c hc harrT)⟩

/-- the row's marginal action, read from CainXu's row alone -/
theorem uqx_rowAction (F dim d W ab anc pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (uqBindsN "ctrlIdx" dim d W ab anc pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : UQGeom dim W pb ps sl ss d ab anc ctl cb)
    (C : BaseCom dim) (hrow : Block sUQx CxFullLeaves.cxNewDefs (F + 2 * W + 2) c dim C) :
    MargAction C (uqPreN anc cb d) (restWires dim (gapWires dim cb (cb + 2 ^ d - 1)))
      (fun z ↦ setRegN (uqQN W pb ps sl ss ab anc ctl base tOff d T z) cb
        (cb + 2 ^ d - 1 - cb) 0) :=
  uq_rowActionB uqx_block F dim d W ab anc pb ps sl ss ctl base tOff cb T c hc harrT G
    (fun g ↦ uqx_block.hR ▸ uq_reqN (F + 2 * W + 1) _ (hc.amp g) uqx_block.hN G) C
    ((block_defEnv_congr GEFullStatePilot.newDefs CxFullLeaves.cxNewDefs pfDefs pf_agree
      pf_closed (F + 2 * W + 2) sUQx
      (by delta sUQx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
        Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
      (by delta sUQx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim C c).mpr hrow)

#verify_clean uqx_block
#verify_clean leaf_same
#verify_clean uqx_lower
#verify_clean uqx_parsedCall
#verify_clean uqx_rowAction

end CxUQ
