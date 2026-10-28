import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphValues
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSyntax
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphFamily
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent

/-!
# Numeric family of the parsed graph assertions

This module shows that the parsed graph assertions of the `mxDescending` readout row denote the numeric
family of the readout channel: `full_vector` evaluates a full-band ket, and `input_vector` and
`output_vector` write the parsed `assumes` and `ensures` kets as sums over the spectator word `z` of the
numeric graph labels (`input`, `output`) with coefficient `coefficient` and, on output, the readout sign
over `√2^W`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphAssertions

open scoped BigOperators Classical
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ReadoutGraphValues (defs word)
open ReadoutGraphSourceCheck (fullBand inputKet outputKet)
open ReadoutGraphFamily (input output sign)

def names : List String := ["W", "base", "stride", "cb", "dim", "top", "mr"]

def Values (c : Ctx) (v : String → Nat) : Prop :=
  ∀ s ∈ names, c.lookupVar s = (v s : ℂ)

theorem Values.bind_z {c : Ctx} {v : String → Nat} (hc : Values c v) (z : Nat) :
    Values (c.withVar "z" (z : ℂ)) v := by
  intro s hs
  have hn : s ≠ "z" := by intro he; subst s; simp [names] at hs
  simpa [Ctx.withVar, Ctx.lookupVar, hn, Ne.symm hn] using hc s hs

theorem var_value (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v)
    (s : String) (hs : s ∈ names) : SExpr.evalF defs F c (.var s) = (v s : ℂ) :=
  valN_var _ _ _ _ _ (hc s hs)

theorem amp_z (F : Nat) (c : Ctx) (a : String) (z : Nat) :
    SExpr.evalF defs F (c.withVar "z" (z : ℂ)) (.amp a (.var "z")) = c.lookupAmp a z := by
  rw [evalF_amp, evalF_var_any]
  simp [Ctx.withVar, Ctx.lookupVar, Ctx.lookupAmp, toN_cast]

theorem clean_z (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) (z : Nat) :
    SExpr.evalF defs (F + 2) (c.withVar "z" (z : ℂ)) ReadoutGraphSourceCheck.clean =
      ReadoutGraphMask.mask (v "W") (v "base") (v "stride") (v "cb") (Nat.testBit z) := by
  apply ReadoutGraphValues.clean_value F
  all_goals first
    | exact var_value _ _ v (hc.bind_z z) _ (by simp [names])
    | exact valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])

noncomputable def graphWord (c : Ctx) (v : String → Nat) (z : Nat) : Nat :=
  word (v "W") (c.lookupAmp "β" z)

noncomputable def coefficient (c : Ctx) (v : String → Nat) (z : Nat) : ℂ :=
  c.lookupAmp "α" z *
    ReadoutGraphMask.mask (v "W") (v "base") (v "stride") (v "cb") (Nat.testBit z)

theorem data_z (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) (z : Nat) :
    SExpr.evalF defs (F + 2) (c.withVar "z" (z : ℂ)) ReadoutGraphSourceCheck.data =
      (ReadoutGraphInsertion.packed (fun k ↦ v "base" + v "stride" * k)
        (v "W") (graphWord c v z) : ℂ) := by
  apply ReadoutGraphValues.put_value F
  all_goals first
    | exact var_value _ _ v (hc.bind_z z) _ (by simp [names])
    | exact amp_z _ c "β" z

theorem record_z (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) (z : Nat) :
    SExpr.evalF defs (F + 2) (c.withVar "z" (z : ℂ)) ReadoutGraphSourceCheck.record =
      (ReadoutGraphInsertion.packed (fun k ↦ v "cb" + k) (v "W") (v "mr") : ℂ) := by
  rw [ReadoutGraphSourceCheck.record,
    ReadoutGraphValues.put_value F _ _ _ _ _ (v "W") (v "cb") 1 (v "mr" : ℂ)
    (var_value _ _ v (hc.bind_z z) _ (by simp [names]))
    (var_value _ _ v (hc.bind_z z) _ (by simp [names]))
    (valN_lit _ _ _ _) (var_value _ _ v (hc.bind_z z) _ (by simp [names]))]
  congr 1
  unfold ReadoutGraphInsertion.packed
  apply Finset.sum_congr rfl
  intro k hk
  rw [ReadoutGraphValues.word_nat _ _ _ (Finset.mem_range.mp hk)]
  simp only [Nat.one_mul]

theorem sign_z (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) (z : Nat) :
    SExpr.evalF defs (F + 2) (c.withVar "z" (z : ℂ)) ReadoutGraphSourceCheck.sign =
      sign (v "W") (v "mr") (graphWord c v z) := by
  exact ReadoutGraphValues.sign_value F _ _ _ _ _ _ _
    (var_value _ _ v (hc.bind_z z) _ (by simp [names]))
    (var_value _ _ v (hc.bind_z z) _ (by simp [names])) (amp_z _ c "β" z)

theorem full_vector (F : Nat) (c : Ctx) (dim x : Nat) (e : SExpr)
    (hd : SExpr.evalF defs F c (.var "dim") = (dim : ℂ))
    (he : SExpr.evalF defs F c e = (x : ℂ)) :
    Ket.toVec defs F c dim (.w (.ketE e fullBand)) = f_to_vec dim (Nat.testBit x) := by
  rw [toVec_of_isBasis _ _ _ _ _ rfl]
  apply FormalRV.QParamSpec.Hoare.f_to_vec_congr
  intro q hq
  rw [fullBand, basisOf_range_eval _ _ _ _ _ _ _ _ hd he, if_pos hq]

theorem input_vector (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    Ket.toVec defs (F + 2) c (v "dim") inputKet =
      ∑ z ∈ Finset.range (2 ^ v "dim"), coefficient c v z •
        f_to_vec (v "dim") (input (v "base") (v "stride") (v "W") (graphWord c v z) z) := by
  rw [inputKet, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (var_value _ _ v hc _ (by simp [names])))]
  apply Finset.sum_congr rfl
  intro z _
  rw [toVec_smul, evalF_mul_any, amp_z, clean_z F c v hc z]
  change coefficient c v z • Ket.toVec _ _ _ _ _ = _
  congr 1
  apply full_vector
  · exact var_value _ _ v (hc.bind_z z) _ (by simp [names])
  · exact valN_add _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) (data_z F c v hc z)

theorem output_vector (F : Nat) (c : Ctx) (v : String → Nat) (hc : Values c v) :
    Ket.toVec defs (F + 2) c (v "dim") outputKet =
      ∑ z ∈ Finset.range (2 ^ v "dim"),
        (coefficient c v z * sign (v "W") (v "mr") (graphWord c v z) /
          (Real.sqrt (2 ^ v "W") : ℂ)) •
          f_to_vec (v "dim") (output (v "cb") (v "W") (v "mr") z) := by
  rw [outputKet, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (var_value _ _ v hc _ (by simp [names])))]
  apply Finset.sum_congr rfl
  intro z _
  rw [toVec_smul, FormalRV.Audit.Gidney2025.HoareReadoutContracts.evalF_div_any,
    evalF_mul_any, evalF_mul_any, amp_z, clean_z F c v hc z, sign_z F c v hc z]
  have hb : SExpr.evalF defs (F + 2) (c.withVar "z" (z : ℂ))
      ReadoutGraphSourceCheck.bound = ((2 ^ v "W" : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ _ _ (valN_lit _ _ _ _)
      (var_value _ _ v (hc.bind_z z) _ (by simp [names]))
  have hs : SExpr.evalF defs (F + 2) (c.withVar "z" (z : ℂ))
      (.sqrt ReadoutGraphSourceCheck.bound) = (Real.sqrt (2 ^ v "W") : ℂ) := by
    rw [SExpr.evalF, hb]
    simp only [Complex.natCast_re, Nat.cast_pow, Nat.cast_ofNat]
    norm_cast
  rw [hs]
  change (coefficient c v z * sign _ _ _ / _) • Ket.toVec _ _ _ _ _ = _
  congr 1
  apply full_vector
  · exact var_value _ _ v (hc.bind_z z) _ (by simp [names])
  · exact valN_add _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) (record_z F c v hc z)

#verify_clean clean_z
#verify_clean data_z
#verify_clean record_z
#verify_clean sign_z
#verify_clean full_vector
#verify_clean input_vector
#verify_clean output_vector

end ReadoutGraphAssertions

end FormalRV.Audit.Gidney2025
