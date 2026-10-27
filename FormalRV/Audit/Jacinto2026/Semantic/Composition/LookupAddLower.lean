import FormalRV.Audit.Jacinto2026.Semantic.Composition.UnlookupLower
import FormalRV.Audit.Jacinto2026.Semantic.Composition.AdderLower
import FormalRV.Audit.Semantic.Shared.Lookup.LookupAdd

/-!
# The lookup addition, lowered

`jcLookupAdd(D + 1, Du + 1, sB, yB, tOff, cb)` is the lookup of the entry `T[tOff + a]` at the
address `a` (the exponent window and the source register's `Du + 1` bits at `sB`) into
`[tBase, tBase + bits)`, the measured adder of that register into `[yB, yB + jL)` with carries at
`cBase`, and the measured unlookup; its globals are read from the environment.  `la_lower`: the
call lowers to the three lowered gadgets; `jcLa_eval`: its channel is the shared lookup addition
`LookupAdd.laCom`'s, whose action is `LookupAdd.la_mix`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open FormalRV.Audit.Shared.UnaryQROM (splitCom wordLeaf cbRec levelRec unlookupCom)
open FormalRV.Audit.Shared.MeasAdder (adderCom)
open FormalRV.Audit.Shared.LookupAdd (laCom)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)

section Lower

variable (aenv : ArrEnv) (env venv : VarEnv) (dim : Nat)

/-- the lowered `jcLookupAdd(D + 1, Du + 1, sB, yB, tOff, cb)` -/
noncomputable def jcLaCom (W tB L eB cB jL D Du sB yB tOff cb : Nat) : BaseCom dim :=
  Com.useq (splitCom (jcAw eB L sB) cB (wordLeaf (jcEntry aenv tOff) W tB) cbRec D (sB + Du) cb)
    (Com.useq (adderCom dim tB yB cB W jL (cb + 2 ^ (D + 1) - 2))
      (jcUnlCom aenv dim W tB L eB cB Du sB tOff (cb + 2 ^ (D + 1) - 2 + jL - 1)))

/-- ★★ **`jcLookupAdd` lowers to the lookup, the adder and the unlookup** -/
theorem la_lower (W tB L eB cB jL D Du sB yB tOff cb F : Nat) (h2 : 2 ≤ W) (hWj : W < jL)
    (hW : (GExpr.var "bits").eval env aenv = W) (htB : (GExpr.var "tBase").eval env aenv = tB)
    (hL : (GExpr.var "wExp").eval env aenv = L) (heB : (GExpr.var "expWire").eval env aenv = eB)
    (hcB : (GExpr.var "cBase").eval env aenv = cB) (hjL : (GExpr.var "jL").eval env aenv = jL) :
    (elabAt jcGadgets aenv (F + 12 * D + 50) env
        (.call "jcLookupAdd" ([D + 1, Du + 1, sB, yB, tOff, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
      aenv dim venv 0 = some (jcLaCom aenv dim W tB L eB cB jL D Du sB yB tOff cb) := by
  have hW0 := hW; have htB0 := htB; have hL0 := hL; have heB0 := heB; have hcB0 := hcB
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at hW htB hL heB
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at hcB hjL
  rw [show F + 12 * D + 50 = (F + 12 * D + 49) + 1 by ring,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 12 * D + 49 = (F + 12 * D + 48) + 1 by ring, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 12 * D + 48 = (F + 12 * D + 47) + 1 by ring, call_lits aenv env rfl _
      [D + 1, Du + 1, W, eB, L, sB, cB, tB, tOff, cb] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hW, htB, hL, heB, hcB])
      _ rfl, show F + 12 * D + 47 + 1 = (F + 16) + 12 * D + 32 by ring,
      lookup_lower aenv env venv dim D (Du + 1) W eB L sB cB tB tOff cb (F + 16)]
    rfl
  rw [show F + 12 * D + 48 = (F + 12 * D + 47) + 1 by ring, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 12 * D + 47 = (F + 12 * D + 46) + 1 by ring, call_lits aenv env rfl _
      [W, jL, tB, yB, cB, cb + 2 ^ (D + 1) - 2] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hW, htB, hcB, hjL]) _ rfl,
      show F + 12 * D + 46 + 1 = (F + 12 * D + 27) + 20 by ring]
    exact adder_lower aenv env venv dim W jL tB yB cB _ (F + 12 * D + 27) h2 hWj
  · rw [show F + 12 * D + 47 = (F + 12 * D + 46) + 1 by ring, call_lits aenv env rfl _
      [Du + 1, sB, tOff, cb + 2 ^ (D + 1) - 2 + jL - 1] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hjL]) _ rfl,
      show F + 12 * D + 46 + 1 = (F + 12 * D + 7) + 40 by ring]
    exact unl_lower aenv env venv dim W tB L eB cB Du sB tOff _ (F + 12 * D + 7) hW0 htB0 hL0 heB0
      hcB0

/-- ★ the lowered command is the shared lookup addition -/
theorem jcLa_eval (W tB L eB cB jL D Du sB yB tOff cb : Nat) (ρ : DensityMat dim) :
    c_eval (jcLaCom aenv dim W tB L eB cB jL D Du sB yB tOff cb) ρ =
      c_eval (laCom (dim := dim) (jcEntry aenv tOff) W tB yB cB jL (cb + 2 ^ (D + 1) - 2)
        (jcAw eB L sB) cB (sB + Du) D cbRec cb (cb + 2 ^ (D + 1) - 2 + jL - 1) eB L cB (sB + ·)
        (cB + 2 ^ L) (sB + Du) Du (levelRec (cb + 2 ^ (D + 1) - 2 + jL - 1 + W) Du)
        (cb + 2 ^ (D + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2)) ρ := by
  simp only [jcLaCom, laCom, c_eval_useq, jcUnl_eval]

end Lower

#verify_clean la_lower
#verify_clean jcLa_eval

end FormalRV.Audit.Jacinto2026.Driver
