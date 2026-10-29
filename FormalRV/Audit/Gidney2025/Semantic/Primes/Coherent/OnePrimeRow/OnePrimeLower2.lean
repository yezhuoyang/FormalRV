import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeLower1
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowFinal
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CallContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.LoopRow.HoareLoop4LoopLowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3TopLowering
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.OnePrime

/-!
# The parsed `gOnePrime` call lowers to the unit's body

This module shows that the parsed call `gOnePrime(i, cb)` lowers to the unit's body `bodyR`, call by call
(`op_call_lower`), and that the framed row holds at that lowered command (`op_row_R`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open ResourceProof (gGadgets gDefs)

/-- the unit's body in the order the parsed sequence lowers it -/
noncomputable def bodyR (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) : BaseCom (v "dim") :=
  .useq (HoareLoop1Lowering.command (w1v v) aenv)
    (.useq (HoareLoop2Coherent.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
      (v "dlogBase") (cb2 v))
    (.useq (HoareLoop3A2ParentContract.command (w3v TB v) aenv)
    (.useq (HoareLoop4LoopLowering.command (w4v v) aenv tb)
    (.useq (HoareUnloop3TopLowering.command (w5v TB v) aenv tb)
      (HoareUnloop2Coherent.command (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
        (v "dlogBase") (cb6 v))))))

theorem bodyR_eval (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) (ρ : DensityMat (v "dim")) :
    c_eval (bodyR TB v aenv tb) ρ = c_eval (body TB v aenv tb) ρ := by
  simp only [bodyR, body, c_eval_useq]

/-- the framed `gOnePrime` row at the parsed body's lowering -/
theorem op_row_R (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTT : TB.At c) :
    SourceRow oprow gDefs (unitFuel F v) c (v "dim") (bodyR TB v aenv tb) := by
  have h := op_row F c TB v aenv tb hv ht hb hTT
  rw [sourceRow_none _ _ _ _ _ _ oprow_given] at h ⊢
  unfold Block at h ⊢
  rw [oprow_binders] at h ⊢
  intro α hr ρ hρ
  rw [bodyR_eval]
  exact h α hr ρ hρ

section lower
variable (G : Nat) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "i" → s ≠ "cb" → (GExpr.var s).eval env aenv = v s)
  (hPm1 : (GExpr.idx "Pm1" (.lit (v "i"))).eval env aenv = TB.pr (v "i") - 1)
  (hPmod : (GExpr.idx "Pmod" (.lit (v "i"))).eval env aenv = TB.pr (v "i"))
  (N : OPNum v)
include hT hv hPm1 hPmod N

/-- the parsed call `gOnePrime(i, cb)` lowers to the unit's body -/
theorem op_call_lower (iE cbE : GExpr) (hi : iE.eval env aenv = v "i")
    (hcb : cbE.eval env aenv = v "cb") :
    (elabAt gGadgets aenv (G + 62) env (.call "gOnePrime" [iE, cbE] .idM)).toBaseCom
      aenv (v "dim") env 0 = some (bodyR TB v aenv tb) := by
  have g := N.geo
  have hve (s : String) (h1 : s ≠ "i") (h2 : s ≠ "cb") :
      Symbolic.NExpr.eval env aenv (.var s) = v s := hv s h1 h2
  obtain ⟨d, hd, hp, hbd⟩ := ResourceProof.gOnePrime_defines
  rw [elab_call_idM gGadgets aenv (G + 61) env hd [iE, cbE] rfl, hp, hbd]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hi, hcb,
    ResourceProof.onePrimeBody_substE]
  unfold ResourceProof.onePrimeBody
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 60 = (G + 32) + 28 by omega]
    refine HoareLoop1CallContract.call_lower (G + 32) (w1v v) aenv env N.D2 _ ?_
    simp only [List.map_cons, List.map_nil, HoareTailRow.loopParams]
    simp [nexpr_eval, hve, w1v, HoareLoop4LawNumeric.bindValues]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 59 = (G + 31) + 28 by omega]
    refine loop2_lower (G + 31) aenv env _ _ _ _ _ _ g.cl2 g.clD _ ?_
    simp only [List.map_cons, List.map_nil]
    simp [nexpr_eval, hve, hPm1, cb2, HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 58 = (G + 5) + 53 by omega]
    refine loop3_lower (G + 5) (w3v TB v) aenv env _ ?_
    simp only [List.map_cons, List.map_nil, HoareLoop3CallerLayout.parameters]
    simp [nexpr_eval, hve, hPmod, w3v, rb, rs, cb3, cb2, l2W,
      HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 57 = (G + 21) + 36 by omega]
    refine HoareLoop4LoopLowering.call_lower (G + 21) (w4v v) aenv env tb hT N.f1 _ ?_
    simp only [List.map_cons, List.map_nil, HoareLoop4LoopLowering.params,
      HoareLoop4Admission.loopParameters]
    simp [nexpr_eval, hve, w4v, cb4, cb3, cb2, l2W, HoareLoop3Coherent.spanN, HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 56 = (G + 10) + 46 by omega]
    refine HoareUnloop3TopLowering.call_lower (G + 10) (w5v TB v) aenv env tb hT
      (by have := N.ell2; show 1 ≤ v "ell"; omega)
      ⟨hve "W4" (by decide) (by decide), hve "w4" (by decide) (by decide),
        hve "f" (by decide) (by decide)⟩ (by omega) _ ?_
    simp only [List.map_cons, List.map_nil, HoareUnloop3TopLowering.params]
    simp [nexpr_eval, hve, hPmod, w5v, rb, rs, cb5, cb4, cb3, cb2, l2W, HoareLoop3Coherent.spanN, HoareUnloop3RecordSource.fourthWidth,
      HoareLoop1LookupContract.recordStride]
  · rw [show G + 56 = (G + 28) + 28 by omega]
    refine unloop2_lower (G + 28) aenv env _ _ _ _ _ _ g.cl2 g.clD _ ?_
    simp only [List.map_cons, List.map_nil]
    simp [nexpr_eval, hve, hPm1, cb6, cb5, cb4, cb3, cb2, l2W, HoareLoop3Coherent.spanN, HoareUnloop3RecordSource.fourthWidth, u3W,
      HoareLoop1LookupContract.recordStride]

end lower

end FormalRV.Audit.Gidney2025.OnePrimeFramed
