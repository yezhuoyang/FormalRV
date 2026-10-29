import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxRow
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimesRow
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneEnv
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxLower2

/-!
# The lowering of `gApproxModexpL`'s call

The parsed call `gApproxModexpL(cb)` lowers to the mask, the lane prime loop and the tail
(`approx_call_lowerL`): the mask and the tail are Gidney2025's gadgets, lowered as there through
`lane_g25_elab`; the lane prime loop is `primes_call_lower`. At that command the lane approximate
row holds (`approx_call_rowL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (SourceRow)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed (aFuel tv tv_ne tv_cb)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open OnePrimeFramed (pW)

/-- `gApproxModexpL`'s body: Gidney2025's, with the lane prime loop -/
def approxBodyL (cb : GExpr) : Circ :=
  .seq (.call "scatterBand" [] .idM)
    (.seq (.call "gPrimesL" [cb] .idM)
      (.call "tailAfterPrimes" [.add cb (.mul (.var "P") HoarePrimeLoopLowering.recordWidthExpr)]
        .idM))

def approxDef : GadgetDef := (GadgetEnv.find lGadgets "gApproxModexpL").getD ⟨"", [], .skip, ""⟩

theorem approx_find : GadgetEnv.find lGadgets "gApproxModexpL" = some approxDef := rfl
theorem approx_params : approxDef.params = ["cb"] := rfl
theorem approx_body : approxDef.body = approxBodyL (.var "cb") := rfl

section lower
variable (G : Nat) (TB : Tables) (u : String → Nat) (hu : Concrete.LaneFacts u) (aenv : ArrEnv)
  (env : VarEnv) (tb : Nat → Nat) (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s)
  (hPm1 : ∀ i < u "P", arrAt aenv "Pm1" i = TB.pr i - 1)
  (hPmod : ∀ i < u "P", arrAt aenv "Pmod" i = TB.pr i)
include hu hT hv hPm1 hPmod

/-- the parsed call `gApproxModexpL(cb)` lowers to the mask, the lane prime loop, the tail -/
theorem approx_call_lowerL (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt lGadgets aenv (G + 71) env (.call "gApproxModexpL" [cbE] .idM)).toBaseCom aenv
      (u "dim") env 0 = some (aCmdL TB u aenv tb) := by
  have hD := hu.D2; have hcl := hu.clD; have ha := hu.W3a2
  rw [elab_call_idM lGadgets aenv (G + 70) env approx_find [cbE] rfl]
  simp only [approx_params, approx_body, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right, hcb]
  rw [show (approxBodyL (.var "cb")).substE [("cb", GExpr.lit (u "cb"))] =
    approxBodyL (.lit (u "cb")) from rfl]
  unfold approxBodyL
  rw [show G + 70 = (G + 69) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · rw [lane_g25_elab aenv _ env _ (by decide), show G + 69 = (G + 66) + 3 from rfl]
    exact ApproxFramed.scatter_lower (G + 66) aenv env (u "dim") (u "accBase") (u "maskBits")
      (hv _ (by decide)) (hv _ (by decide))
  rw [show G + 69 = (G + 68) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact primes_call_lower u hu TB aenv env tb hT hv hPm1 hPmod G (.lit (u "cb")) rfl
  · rw [lane_g25_elab aenv _ env _ (by show ∀ name ∈ ["tailAfterPrimes"], name ∈ g25Names; decide),
      show G + 68 = (G + 38) + 30 from rfl]
    exact ApproxFramed.tail_lower' (G + 38) (tv u) aenv env tb hT
      (fun s h ↦ by rw [tv_ne u s h]; exact hv s h) (by rw [tv_ne u "D" (by decide)]; exact hD) _
      (by rw [tv_cb]; exact ApproxFramed.tail_arg env aenv u hv hD hcl ha (u "cb"))

end lower

/-- the parsed call `gApproxModexpL(cb)` lowers to a command at which the lane approximate
row holds -/
theorem approx_call_rowL (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hr : SProp'.holds gDefs (aFuel F u) c arowL.requires)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (G : Nat) (cbE : GExpr)
    (hcb : cbE.eval env aenv = u "cb") :
    (elabAt lGadgets aenv (G + 71) env (.call "gApproxModexpL" [cbE] .idM)).toBaseCom aenv
      (u "dim") env 0 = some (aCmdL TB u aenv tb) ∧
    SourceRow arowL gDefs (aFuel F u) c (u "dim") (aCmdL TB u aenv tb) := by
  have hp := hrpL F c u hu hr
  refine ⟨approx_call_lowerL G TB u (a_lfL F c u hu hr) aenv env tb hT hv
    (fun i hi ↦ (Concrete.tables_atL _ c TB u hu hTT hp aenv hPmA hPm1A i hi).2)
    (fun i hi ↦ (Concrete.tables_atL _ c TB u hu hTT hp aenv hPmA hPm1A i hi).1) cbE hcb,
    a_rowL F c TB u aenv tb hu ht hb hTT⟩

#verify_clean approx_call_lowerL
#verify_clean approx_call_rowL

end FormalRV.Audit.Gidney2025Fixed.Lanes
