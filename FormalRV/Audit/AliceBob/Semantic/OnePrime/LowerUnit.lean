import FormalRV.Audit.AliceBob.Semantic.OnePrime.LowerBody
import FormalRV.Audit.AliceBob.Semantic.OnePrime.LowerCalls
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Loop4Call
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqNum

/-!
# The parsed `abOnePrime` call lowers to the unit's body

This module shows that the parsed call `abOnePrime(i, cb)`, elaborated in the program's gadget table
`abGadgets`, lowers to the unit's body `abBodyR`, call by call: the first loop (`gLoop1_lower`),
`abReduce` (`reduce_call_lower`), the swap (`swap_call_lower`), the third loop (`gLoop3_lower`), the
fourth loop (`gLoop4_lower`), the reverse third loop (`gUnloop3_lower`), the swap again and `abUnreduce`
(`unreduce_call_lower`). Each call's arguments evaluate to its callee's values at the unit's values `v`:
the callee valuations `w1v`, `w3v`, `w4v`, `w5v` and the record bases `cb2`, ..., `cb6` of Gidney2025's
unit, which this unit shares.

- `ab_op_call_lower_of_bounds` states the lowering under the four scalar bounds the callees' lowerings
  use: `2 ≤ D`, `2 ≤ cl`, `1 ≤ f` and `1 ≤ ell`.
- `ab_op_call_lower` states it under the unit's scalar facts `ABNum v`, which give the four bounds.

The call is elaborated at fuel `G + 58`. The body is elaborated at `G + 57` and its eight calls at
`G + 56`, `G + 55`, `G + 54`, `G + 53`, `G + 52`, `G + 51`, `G + 50` and `G + 50`; the third loop's
lowering, at `G + 53`, is the one that fixes the constant.

It follows Gidney2025's `OnePrimeRow/OnePrimeLower2` (`op_call_lower`). That lowering takes Gidney2025's
scalar facts `OPNum v`, two of which, `W3a*w3 ≤ cl` and `ell + 1 ≤ W4*w4`, do not hold at this program's
point; neither is used by the lowering of a call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some)

section lower
variable (G : Nat) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "i" → s ≠ "cb" → (GExpr.var s).eval env aenv = v s)
  (hPm1 : (GExpr.idx "Pm1" (.lit (v "i"))).eval env aenv = TB.pr (v "i") - 1)
  (hPmod : (GExpr.idx "Pmod" (.lit (v "i"))).eval env aenv = TB.pr (v "i"))
include hT hv hPm1 hPmod

/-- The parsed call `abOnePrime(i, cb)` lowers, in the program's gadget table, to the unit's body,
under the four scalar bounds the lowerings of its calls use. -/
theorem ab_op_call_lower_of_bounds (hD : 2 ≤ v "D") (hcl : 2 ≤ v "cl") (hf : 1 ≤ v "f")
    (hell : 1 ≤ v "ell") (iE cbE : GExpr) (hi : iE.eval env aenv = v "i")
    (hcb : cbE.eval env aenv = v "cb") :
    (elabAt abGadgets aenv (G + 58) env (.call "abOnePrime" [iE, cbE] .idM)).toBaseCom
      aenv (v "dim") env 0 = some (abBodyR TB v aenv tb) := by
  have hve (s : String) (h1 : s ≠ "i") (h2 : s ≠ "cb") :
      Symbolic.NExpr.eval env aenv (.var s) = v s := hv s h1 h2
  obtain ⟨d, hd, hp, hbd⟩ := abOnePrime_defines
  rw [elab_call_idM abGadgets aenv (G + 57) env hd [iE, cbE] rfl, hp, hbd]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hi, hcb,
    abOnePrimeBody_substE]
  unfold abOnePrimeBody ResourceProof.onePrimeBody
  dsimp only
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 56 = (G + 28) + 28 by omega]
    refine gLoop1_lower (G + 28) (w1v v) aenv env hD _ ?_
    simp only [List.map_cons, List.map_nil, HoareTailRow.loopParams]
    simp [nexpr_eval, hve, w1v, Symbolic.Env.update]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 55 = (G + 27) + 28 by omega]
    refine reduce_call_lower (G + 27) aenv env _ _ _ _ _ _ _ ?_
    simp only [List.map_cons, List.map_nil]
    simp [nexpr_eval, hve, hPm1, cb2, HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 54 = (G + 48) + 6 by omega]
    refine swap_call_lower (G + 48) aenv env _ _ _ _ ?_
    simp only [List.map_cons, List.map_nil]
    simp [nexpr_eval, hve]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · refine gLoop3_lower G (w3v TB v) aenv env _ ?_
    simp only [List.map_cons, List.map_nil, HoareLoop3CallerLayout.parameters]
    simp [nexpr_eval, hve, hPmod, w3v, rb, rs, cb3, cb2, l2W,
      HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 52 = (G + 16) + 36 by omega]
    refine gLoop4_lower (G + 16) v aenv env tb hT hf _ ?_
    rw [params_w4v']
    simp only [List.map_cons, List.map_nil, HoareLoop4LoopLowering.params,
      HoareLoop4Admission.loopParameters]
    simp [nexpr_eval, hve, w4v, cb4, cb3, cb2, l2W, HoareLoop3Coherent.spanN,
      HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 51 = (G + 5) + 46 by omega]
    refine gUnloop3_lower (G + 5) (w5v TB v) aenv env tb hT hell
      ⟨hve "W4" (by decide) (by decide), hve "w4" (by decide) (by decide),
        hve "f" (by decide) (by decide)⟩ (by omega) _ ?_
    simp only [List.map_cons, List.map_nil, HoareUnloop3TopLowering.params]
    simp [nexpr_eval, hve, hPmod, w5v, rb, rs, cb5, cb4, cb3, cb2, l2W, HoareLoop3Coherent.spanN,
      HoareUnloop3RecordSource.fourthWidth, HoareLoop1LookupContract.recordStride]
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 50 = (G + 44) + 6 by omega]
    refine swap_call_lower (G + 44) aenv env _ _ _ _ ?_
    simp only [List.map_cons, List.map_nil]
    simp [nexpr_eval, hve]
  · rw [show G + 50 = (G + 22) + 28 by omega]
    refine unreduce_call_lower (G + 22) aenv env _ _ _ _ _ _ hcl _ ?_
    simp only [List.map_cons, List.map_nil]
    simp [nexpr_eval, hve, hPm1, cb6, cb5, cb4, cb3, cb2, l2W, HoareLoop3Coherent.spanN,
      HoareUnloop3RecordSource.fourthWidth, u3W, HoareLoop1LookupContract.recordStride]

/-- The parsed call `abOnePrime(i, cb)` lowers, in the program's gadget table, to the unit's body,
under the unit's scalar facts. -/
theorem ab_op_call_lower (N : ABNum v) (iE cbE : GExpr) (hi : iE.eval env aenv = v "i")
    (hcb : cbE.eval env aenv = v "cb") :
    (elabAt abGadgets aenv (G + 58) env (.call "abOnePrime" [iE, cbE] .idM)).toBaseCom
      aenv (v "dim") env 0 = some (abBodyR TB v aenv tb) :=
  ab_op_call_lower_of_bounds G TB v aenv env tb hT hv hPm1 hPmod N.D2 N.geo.cl2 N.f1
    (Nat.le_of_succ_le N.ell2) iE cbE hi hcb

end lower

#verify_clean ab_op_call_lower_of_bounds
#verify_clean ab_op_call_lower

end FormalRV.Audit.AliceBob.Semantic.OnePrime
