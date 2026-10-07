import FormalRV.QParamPPM.CczTeleport.HConj

/-!
# A quarter gadget whose axis reads the target in X

`hrel_quarter_x2`, `hrel_quarter_x1`: a quarter gadget on `Z_u X_t` (or on `X_t`) is the gadget on
`Z_u Z_t` (on `Z_t`) conjugated by `H` on `t`, when its frames are related the same way.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliBasisPin FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.PPM.Prog (PauliProduct PFactor PKind)

variable {dim : Nat}

theorem fresh_pre (t q : Nat) (k : PKind) (h : t ≠ q) : ComFresh t (preCom dim q k) := by
  cases k <;> simp [preCom, ComFresh, BaseUCom.is_fresh, BaseUCom.H, BaseUCom.Rz, h]

theorem fresh_post (t q : Nat) (k : PKind) (h : t ≠ q) : ComFresh t (postCom dim q k) := by
  cases k <;> simp [postCom, ComFresh, BaseUCom.is_fresh, BaseUCom.H, BaseUCom.Rz, h]

/-- A one-factor recorded measurement does not touch another wire. -/
theorem fresh_meas1 (t M r q : Nat) (k : PKind) (hq : t ≠ q) (hM : t ≠ M) (hr : t ≠ r) :
    ComFresh t (measurementCom dim M r [⟨q, k⟩]) := by
  have h1 := fresh_pre (dim := dim) t q k hq
  have h2 := fresh_post (dim := dim) t q k hq
  simp only [measurementCom, basisPreCom, basisPostCom, recordedParityCom, ladderCom, List.foldl,
    List.map, List.reverse_cons, List.reverse_nil, List.nil_append, ComFresh] at h1 h2 ⊢
  simp [BaseUCom.is_fresh, BaseUCom.CNOT, BaseUCom.X, hq, hM, hr, h1, h2]

theorem fresh_mzInto (t A rr : Nat) (hA : t ≠ A) (hr : t ≠ rr) :
    ComFresh t (mzIntoComC dim A rr) := mzInto_fresh hA hr

/-- ★ A quarter gadget on `Z_u X_t` is the one on `Z_u Z_t` conjugated by `H` on `t`. -/
theorem hrel_quarter_x2 {t : Nat} (ht : t < dim) (A M rr r0 r1 u : Nat)
    (hA : A ≠ t) (hM : M ≠ t) (hrr : rr ≠ t) (h0 : r0 ≠ t) (h1 : r1 ≠ t)
    {F' F : BaseCom dim} (hF : HRel t F' F) :
    HRel t (quarterCommand dim A M rr r0 r1 [⟨u, .z⟩, ⟨t, .x⟩] F')
      (quarterCommand dim A M rr r0 r1 [⟨u, .z⟩, ⟨t, .z⟩] F) := by
  unfold quarterCommand
  refine HRel.useq ht (HRel.fresh ht _ ⟨fresh_mzInto t A rr (Ne.symm hA) (Ne.symm hrr),
    prepY_fresh (Ne.symm hA)⟩) (HRel.useq ht ?_ (HRel.useq ht ?_ (HRel.useq ht ?_ ?_)))
  · simpa using hrel_meas_x2 ht M r0 u A
  · exact HRel.fresh ht _ (fresh_meas1 t M r1 A .x (Ne.symm hA) (Ne.symm hM) (Ne.symm h1))
  · exact HRel.meas ht h0 hF
  · exact HRel.meas ht h1 hF

/-- ★ A quarter gadget on `X_t` is the one on `Z_t` conjugated by `H` on `t`. -/
theorem hrel_quarter_x1 {t : Nat} (ht : t < dim) (A M rr r0 r1 : Nat)
    (hA : A ≠ t) (hM : M ≠ t) (hrr : rr ≠ t) (h0 : r0 ≠ t) (h1 : r1 ≠ t)
    {F' F : BaseCom dim} (hF : HRel t F' F) :
    HRel t (quarterCommand dim A M rr r0 r1 [⟨t, .x⟩] F')
      (quarterCommand dim A M rr r0 r1 [⟨t, .z⟩] F) := by
  unfold quarterCommand
  refine HRel.useq ht (HRel.fresh ht _ ⟨fresh_mzInto t A rr (Ne.symm hA) (Ne.symm hrr),
    prepY_fresh (Ne.symm hA)⟩) (HRel.useq ht ?_ (HRel.useq ht ?_ (HRel.useq ht ?_ ?_)))
  · simpa using hrel_meas_x3 ht M r0 A
  · exact HRel.fresh ht _ (fresh_meas1 t M r1 A .x (Ne.symm hA) (Ne.symm hM) (Ne.symm h1))
  · exact HRel.meas ht h0 hF
  · exact HRel.meas ht h1 hF

end FormalRV.QParamPPM.CczTeleport
