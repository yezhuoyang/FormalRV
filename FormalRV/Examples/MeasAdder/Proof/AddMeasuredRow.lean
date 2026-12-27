import FormalRV.Examples.MeasAdder.Proof.ReverseRow

/-!
# MeasAdder rows: the gidneyAddMeasured row

This part proves row (b), the composite `gidneyAddMeasured`. It gives the last define `vAll` its
value chain (`vAllNat`, `ma_vAll_value`), with the single-fuel restatement `ma_vCas_value1`, pins the
composite lowering `maAdd_lower` from the forward, cascade and reverse pieces (`maFwd_lower22`,
`maCas_lower21`, `maRev_lower21`), composes the prefix channel `maPrefix_chan`, and proves
`gidneyAddMeasured_correct` and `gidneyAddMeasured_meets_its_spec`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt

/-! ## P9 `vAll` as a value — the last `define` with no `*Nat` companion -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

/-- **`ma_vCas_value` IS UNUSABLE INSIDE `vAll`** — its `Xe` hypothesis is `∀ f`, and
    `SExpr.evalF`'s zero-fuel arm sends every `.app` to `0`, so `∀ f` FORCES `x = 0` the moment
    `Xe` is an application.  `vAll` puts `vLast[j+1, vFwd[j,x]]` in exactly that slot.  This is the
    SINGLE-FUEL restatement, at the one fuel the proof actually consumes. -/
theorem ma_vCas_value1 (x : Nat) :
    ∀ (m F : Nat) (c : Ctx) (Me Xe : SExpr),
      (∀ f, SExpr.evalF maDefs f c Me = (m : ℂ)) →
      SExpr.evalF maDefs (F + 2*m + 4) c Xe = (x : ℂ) →
      SExpr.evalF maDefs (F + (2*m+5)) c (SExpr.app "vCas" [Me, Xe])
        = ((vCasNat m x : Nat) : ℂ) := by
  intro m
  induction m with
  | zero =>
      intro F c Me Xe hM hX
      have hf : F + (2*0+5) = (F+4) + 1 := by omega
      have hX2 : SExpr.evalF maDefs (F+4) c Xe = (x : ℂ) := by
        have e : F + 2*0 + 4 = F + 4 := by omega
        rwa [e] at hX
      rw [hf, ma_vCas_unfold (F+4) c Me Xe, hM (F+4), hX2]
      set c2 : Ctx := { c with vars := [("m", ((0:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars } with hc2
      refine valN_iteCmp_eq maDefs (F+4) c2 _ _ _ _ 0 0 (vCasNat 0 x)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ M ih =>
      intro F c Me Xe hM hX
      have hf : F + (2*(M+1)+5) = (F + (2*M+6)) + 1 := by omega
      have hX2 : SExpr.evalF maDefs (F + (2*M+6)) c Xe = (x : ℂ) := by
        have e : F + 2*(M+1) + 4 = F + (2*M+6) := by omega
        rwa [e] at hX
      rw [hf, ma_vCas_unfold (F + (2*M+6)) c Me Xe, hM (F + (2*M+6)), hX2]
      set c2 : Ctx := { c with vars := [("m", ((M+1:Nat):ℂ)), ("x", ((x:Nat):ℂ))] ++ c.vars }
        with hc2
      have hvm : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "m") = ((M+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF maDefs f c2 (SExpr.sub (.var "m") (.lit 1)) = ((M:Nat):ℂ) := by
        intro f
        have h := valN_sub maDefs f c2 (.var "m") (.lit 1) (M+1) 1 (hvm f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using! h
      have hu : ∀ f, SExpr.evalF maDefs f c2
          (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) = ((3*M:Nat):ℂ) :=
        fun f => evalF_mul_nat _ _ _ _ _ 3 M (evalF_lit_any _ _ _ _) (hpred f)
      have hw : ∀ f, SExpr.evalF maDefs f c2
          (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1))
          = ((3*M+1:Nat):ℂ) :=
        fun f => evalF_add_nat _ _ _ _ _ (3*M) 1 (hu f) (evalF_lit_any _ _ _ _)
      have hrec : SExpr.evalF maDefs ((F + (2*M+2)) + 3) c2
          (SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"])
          = ((vCasNat M x : Nat) : ℂ) := by
        have e : (F + (2*M+2)) + 3 = F + (2*M+5) := by omega
        rw [e]
        exact ih F c2 _ _ hpred (hvx _)
      have hstep : SExpr.evalF maDefs (F + (2*M+6)) c2
          (SExpr.app "cxV"
            [SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1)),
             SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "m") (.lit 1))) (.lit 1),
             SExpr.app "vCas" [SExpr.sub (.var "m") (.lit 1), .var "x"]])
          = ((cxNat (3*M) (3*M+1) (vCasNat M x) : Nat) : ℂ) := by
        have e : F + (2*M+6) = (F + (2*M+2)) + 4 := by omega
        rw [e]
        exact ma_cxV_value (F + (2*M+2)) c2 _ _ _ (3*M) (3*M+1) (vCasNat M x)
          (hu _) (hw _) hrec
      refine valN_iteCmp_eq maDefs (F + (2*M+6)) c2 _ _ _ _ (M+1) 0 (vCasNat (M+1) x)
        (hvm _) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _; exact hstep

/-- the Nat reading of the file's `vAll`. -/
def vAllNat (J x : Nat) : Nat :=
  vMFirstNat (vRevSegNat J J (vMLastNat (J+1) (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x)))))

abbrev vAllBody : SExpr :=
  SExpr.app "vMFirst"
    [SExpr.app "vRevSeg"
      [.var "j", .var "j",
       SExpr.app "vMLast"
         [SExpr.add (.var "j") (.lit 1),
          SExpr.app "vCas"
            [SExpr.add (.var "j") (.lit 2),
             SExpr.app "vLast"
               [SExpr.add (.var "j") (.lit 1),
                SExpr.app "vFwd" [.var "j", .var "x"]]]]]]

theorem vAll_lookup : maDefs.find? (fun p => p.1 == "vAll")
    = some ("vAll", { params := ["j","x"], body := vAllBody }) := rfl

theorem ma_vAll_unfold (F : Nat) (c : Ctx) (Je Xe : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vAll" [Je, Xe])
      = SExpr.evalF maDefs F
          { c with vars := [("j", SExpr.evalF maDefs F c Je),
                            ("x", SExpr.evalF maDefs F c Xe)] ++ c.vars }
          vAllBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vAll_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem ma_vAll_value (F : Nat) (c : Ctx) (Je Xe : SExpr) (J x : Nat)
    (hJ : SExpr.evalF maDefs (F + 2*J + 13) c Je = (J : ℂ))
    (hx : SExpr.evalF maDefs (F + 2*J + 13) c Xe = (x : ℂ)) :
    SExpr.evalF maDefs (F + 2*J + 14) c (SExpr.app "vAll" [Je, Xe])
      = ((vAllNat J x : Nat) : ℂ) := by
  have e : F + 2*J + 14 = (F + 2*J + 13) + 1 := by omega
  rw [e, ma_vAll_unfold (F + 2*J + 13) c Je Xe, hJ, hx]
  set c2 : Ctx := { c with vars := [("j", (J:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc2
  have hvj : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "j") = (J : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c2 (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hj1 : ∀ f, SExpr.evalF maDefs f c2 (SExpr.add (.var "j") (.lit 1)) = ((J+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ J 1 (hvj f) (evalF_lit_any _ _ _ _)
  have hj2 : ∀ f, SExpr.evalF maDefs f c2 (SExpr.add (.var "j") (.lit 2)) = ((J+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ J 2 (hvj f) (evalF_lit_any _ _ _ _)
  have hfwd : SExpr.evalF maDefs (F + 2*J + 8) c2 (SExpr.app "vFwd" [.var "j", .var "x"])
      = ((vFwdNat J x : Nat) : ℂ) := by
    have e1 : F + 2*J + 8 = F + (2*J+8) := by omega
    rw [e1]
    exact ma_vFwd_value x J F c2 _ _ hvj hvx
  have hlast : SExpr.evalF maDefs (F + 2*J + 9) c2
      (SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
        SExpr.app "vFwd" [.var "j", .var "x"]])
      = ((vLastNat (J+1) (vFwdNat J x) : Nat) : ℂ) := by
    have e1 : F + 2*J + 9 = (F + 2*J + 3) + 6 := by omega
    rw [e1]
    refine ma_vLast_value (F + 2*J + 3) c2 _ _ (J+1) (vFwdNat J x) ?_ ?_ (by omega)
    · have e2 : F + 2*J + 3 + 5 = F + 2*J + 8 := by omega
      rw [e2]; exact hj1 _
    · have e2 : F + 2*J + 3 + 5 = F + 2*J + 8 := by omega
      rw [e2]; exact hfwd
  have hcas : SExpr.evalF maDefs (F + 2*J + 10) c2
      (SExpr.app "vCas" [SExpr.add (.var "j") (.lit 2),
        SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
          SExpr.app "vFwd" [.var "j", .var "x"]]])
      = ((vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x)) : Nat) : ℂ) := by
    have e1 : F + 2*J + 10 = (F+1) + (2*(J+2)+5) := by omega
    rw [e1]
    refine ma_vCas_value1 (vLastNat (J+1) (vFwdNat J x)) (J+2) (F+1) c2 _ _ hj2 ?_
    have e2 : F + 1 + 2*(J+2) + 4 = F + 2*J + 9 := by omega
    rw [e2]; exact hlast
  have hmlast : SExpr.evalF maDefs (F + 2*J + 11) c2
      (SExpr.app "vMLast" [SExpr.add (.var "j") (.lit 1),
        SExpr.app "vCas" [SExpr.add (.var "j") (.lit 2),
          SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
            SExpr.app "vFwd" [.var "j", .var "x"]]]])
      = ((vMLastNat (J+1) (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x))) : Nat) : ℂ) := by
    have e1 : F + 2*J + 11 = (F + 2*J + 5) + 6 := by omega
    rw [e1]
    refine ma_vMLast_value (F + 2*J + 5) c2 _ _ (J+1)
      (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x))) ?_ ?_ (by omega)
    · have e2 : F + 2*J + 5 + 5 = F + 2*J + 10 := by omega
      rw [e2]; exact hj1 _
    · have e2 : F + 2*J + 5 + 5 = F + 2*J + 10 := by omega
      rw [e2]; exact hcas
  have hseg : SExpr.evalF maDefs (F + 2*J + 12) c2
      (SExpr.app "vRevSeg" [.var "j", .var "j",
        SExpr.app "vMLast" [SExpr.add (.var "j") (.lit 1),
          SExpr.app "vCas" [SExpr.add (.var "j") (.lit 2),
            SExpr.app "vLast" [SExpr.add (.var "j") (.lit 1),
              SExpr.app "vFwd" [.var "j", .var "x"]]]]])
      = ((vRevSegNat J J (vMLastNat (J+1)
            (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J x)))) : Nat) : ℂ) := by
    have e1 : F + 2*J + 12 = (F+3) + 2*J + 9 := by omega
    rw [e1]
    refine ma_vRevSeg_value J _ J (F+3) c2 _ _ _ (le_refl J) hvj hvj ?_
    have e2 : F + 3 + 2*J + 8 = F + 2*J + 11 := by omega
    rw [e2]; exact hmlast
  have e1 : F + 2*J + 13 = (F + 2*J + 6) + 7 := by omega
  rw [e1]
  refine ma_vMFirst_value (F + 2*J + 6) c2 _ _ ?_
  have e2 : F + 2*J + 6 + 6 = F + 2*J + 12 := by omega
  rw [e2]; exact hseg

end FormalRV.Examples.MeasAdder

/-! ## P10 the composite lowering of `gidneyAddMeasured` -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

noncomputable def maFwdCom (dim off J : Nat) : BaseCom dim :=
  Com.useq ((List.range (J+1)).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip)
    (glCell dim off (J+1))

noncomputable def maCasCom (dim off N : Nat) : BaseCom dim :=
  (List.range N).foldl
    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (off+3*k) (off+(3*k+1))))) Com.cskip

noncomputable def maRevComAt (dim off J CB : Nat) : BaseCom dim :=
  Com.useq (maLastRevComAt dim off (J+1) CB)
    (Com.useq ((List.range J).foldl
        (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip)
      (maFirstRevComAt dim off (CB+J+1)))

/-- the reverse sweep again, at the fuel and argument spelling the COMPOSITE supplies. -/
theorem maRev_lower21 (dim off J CB : Nat) (eenv : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 21 eenv
        (Circ.call "gidneyMeasReverse" [GExpr.lit (J+2), GExpr.lit CB] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (maRevComAt dim off J CB) := by
  have hA : (FormalRV.QParam.elabAt maGadgets [] 19 eenv
      (Circ.call "gidneyMeasLastRev"
        [GExpr.lit (J+1), GExpr.lit CB] MapExpr.idM)).toBaseCom
        [] dim eenv off
      = some (maLastRevComAt dim off (J+1) CB) := rfl
  have hC : (FormalRV.QParam.elabAt maGadgets [] 18 eenv
      (Circ.call "gidneyMeasFirstRev" [GExpr.lit (CB+J+1)] MapExpr.idM)).toBaseCom
        [] dim eenv off
      = some (maFirstRevComAt dim off (CB+J+1)) := rfl
  have hB : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 17 (("k", 0+k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [((GExpr.lit (J+2)).sub (GExpr.lit 2)).sub (GExpr.var "k"),
             ((GExpr.lit CB).add (GExpr.lit 1)).add (GExpr.var "k")]
            MapExpr.idM)) J).toBaseCom [] dim eenv off
      = some ((List.range J).foldl
          (fun acc k => Com.useq acc (maIntRevComAt dim off (J-k) (CB+1+k))) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim eenv off _ _ ?_ J
    intro k
    rw [Nat.zero_add]
    rfl
  show (match (FormalRV.QParam.elabAt maGadgets [] 19 eenv
                 (Circ.call "gidneyMeasLastRev"
                   [GExpr.lit (J+1), GExpr.lit CB]
                   MapExpr.idM)).toBaseCom [] dim eenv off,
              (match (FormalRV.QParam.unrollAsc
                        (fun k => FormalRV.QParam.elabAt maGadgets [] 17
                          (("k", 0+k) :: eenv)
                          (Circ.call "gidneyMeasInteriorRev"
                            [((GExpr.lit (J+2)).sub (GExpr.lit 2)).sub (GExpr.var "k"),
                             ((GExpr.lit CB).add (GExpr.lit 1)).add (GExpr.var "k")]
                            MapExpr.idM)) J).toBaseCom
                        [] dim eenv off,
                     (FormalRV.QParam.elabAt maGadgets [] 18 eenv
                       (Circ.call "gidneyMeasFirstRev"
                         [GExpr.lit (CB+J+1)]
                         MapExpr.idM)).toBaseCom
                         [] dim eenv off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB, hC]
  rfl

theorem maFwd_lower22 (dim off J CB : Nat) (eenv : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 22 eenv
        (Circ.call "gidneyForward" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (maFwdCom dim off J) := by
  have hA : (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt maGadgets [] 18
          (("i", 0+k) :: eenv)
          (Circ.ite (GPred.nonzero (GExpr.var "i"))
            (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
            (Circ.call "gidneyFirst" [] MapExpr.idM))) (J+1)).toBaseCom
          [] dim eenv off
      = some ((List.range (J+1)).foldl
                (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) := by
    refine toBaseCom_unrollAsc [] dim eenv off _ _ ?_ (J+1)
    intro k
    rw [Nat.zero_add]
    cases k with
    | zero => rfl
    | succ K => rfl
  have hB : (FormalRV.QParam.elabAt maGadgets [] 20 eenv
        (Circ.call "gidneyLast" [GExpr.lit (J+1)] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (glCell dim off (J+1)) := rfl
  show (match (FormalRV.QParam.unrollAsc
                (fun k => FormalRV.QParam.elabAt maGadgets [] 18
                  (("i", 0+k) :: eenv)
                  (Circ.ite (GPred.nonzero (GExpr.var "i"))
                    (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
                    (Circ.call "gidneyFirst" [] MapExpr.idM))) (J+1)).toBaseCom
                  [] dim eenv off,
              (FormalRV.QParam.elabAt maGadgets [] 20 eenv
                (Circ.call "gidneyLast" [GExpr.lit (J+1)] MapExpr.idM)).toBaseCom
                  [] dim eenv off with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [hA, hB]
  rfl

theorem maCas_lower21 (dim off J CB : Nat) (eenv : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 21 eenv
        (Circ.call "finalCxCascade" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
          [] dim eenv off
      = some (maCasCom dim off (J+2)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CX (GExpr.lit (3*(0+k))) (GExpr.lit (3*(0+k)+1))) (J+2)).toBaseCom
        [] dim eenv off = _
  refine toBaseCom_unrollAsc [] dim eenv off _ _ ?_ (J+2)
  intro k
  show some (Com.embedU (BaseUCom.CNOT (off+3*(0+k)) (off+(3*(0+k)+1)))) = _
  rw [Nat.zero_add]

theorem maAdd_lower (dim off J CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2), ("cb", CB)]
        (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J+2), ("cb", CB)] off
      = some (Com.useq (maFwdCom dim off J)
          (Com.useq (maCasCom dim off (J+2)) (maRevComAt dim off J CB))) := by
  show (match (FormalRV.QParam.elabAt maGadgets [] 22 [("n", J+2), ("cb", CB)]
                 (Circ.call "gidneyForward" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                   [] dim [("n", J+2), ("cb", CB)] off,
              (match (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2), ("cb", CB)]
                       (Circ.call "finalCxCascade" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2), ("cb", CB)] off,
                     (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2), ("cb", CB)]
                       (Circ.call "gidneyMeasReverse"
                         [GExpr.lit (J+2), GExpr.lit CB] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2), ("cb", CB)] off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [maFwd_lower22 dim off J CB [("n", J+2), ("cb", CB)],
    maCas_lower21 dim off J CB [("n", J+2), ("cb", CB)],
    maRev_lower21 dim off J CB [("n", J+2), ("cb", CB)]]

end FormalRV.Examples.MeasAdder

/-! ## P11 row (b) — `gidneyAddMeasured` -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open Matrix

noncomputable def maCasCom0 (dim N : Nat) : BaseCom dim :=
  (List.range N).foldl
    (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))) Com.cskip

theorem maCasCom_zero (dim N : Nat) : maCasCom dim 0 N = maCasCom0 dim N := by
  simp only [maCasCom, maCasCom0, Nat.zero_add]

theorem maRevComAt_zero (dim J CB : Nat) : maRevComAt dim 0 J CB = maRevCom dim J CB := rfl

/-- the final `CX` cascade on a contiguous band IS `vCasNat` on the value, at ANY band width the
    cells fit in.  the lane's `vCas_fold_eq` is pinned to `3*n-1`; this row needs `3*n`. -/
theorem vCas_fold_W (W jx : Nat) : ∀ m, 3*m ≤ W →
    (List.range m).foldl (fun g k => cxAct (3*k) (3*k+1) g)
        (writeBits (List.range W) jx (fun _ => false))
      = writeBits (List.range W) (vCasNat m jx) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        cxAct_band W (3*M) (3*M+1) (vCasNat M jx) (by omega) (by omega)]
      rfl

theorem vRev_band (W J v : Nat) (h : 3*J+6 ≤ W) :
    vRev J (writeBits (List.range W) v (fun _ => false))
      = writeBits (List.range W)
          (vMFirstNat (vRevSegNat J J (vMLastNat (J+1) v))) (fun _ => false) := by
  show vMFirst (vRevSeg J J (vMLast (J+1) _)) = _
  rw [vMLast_band W (J+1) v (by omega), vRevSeg_band W J (by omega) J _,
    vMFirst_band W _ (by omega)]

/-- the measurement-free prefix, ON THE BAND: `gidneyForward ⨾ finalCxCascade` carries the band
    write of `x` to the band write of `vCas(n, vLast(n-1, vFwd(n-2, x)))`. -/
theorem maPrefix_chan (dim J jx : Nat) (hdim : 3*J+6 ≤ dim) :
    c_eval (Com.useq (maFwdCom dim 0 J) (maCasCom0 dim (J+2)))
        (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false)))
      = pureOf dim (writeBits (List.range (3*(J+2)))
          (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J jx))) (fun _ => false)) := by
  have hfwd : c_eval (maFwdCom dim 0 J)
      (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false)))
      = pureOf dim (writeBits (List.range (3*(J+2)))
          (vLastNat (J+1) (vFwdNat J jx)) (fun _ => false)) := by
    have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range (J+1))
      (fun k hk f => by
        have hkM := List.mem_range.mp hk
        cases k with
        | zero => exact fpCell_zero_basis dim (by omega) f
        | succ K => exact fpCell_succ_basis dim K (by omega) f)
      (writeBits (List.range (3*(J+2))) jx (fun _ => false))
    show c_eval (glCell dim 0 (J+1)) (c_eval _ (pureOf dim _)) = _
    rw [hloop, vFwd_fold_eq (3*(J+2)) jx J (by omega),
      glCell_basis dim (J+1) (by omega) (by omega) _]
    exact congrArg (pureOf dim) (vLastAct_band (3*(J+2)) (J+1) (vFwdNat J jx) (by omega) (by omega))
  show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim _)) = _
  rw [hfwd]
  have hloop := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))
    (fun k g => cxAct (3*k) (3*k+1) g) (List.range (J+2))
    (fun k hk f => by
      have hkM := List.mem_range.mp hk
      exact ma_cx_chan dim (3*k) (3*k+1) (by omega) (by omega) (by omega) f)
    (writeBits (List.range (3*(J+2))) (vLastNat (J+1) (vFwdNat J jx)) (fun _ => false))
  show c_eval (maCasCom0 dim (J+2)) (pureOf dim _) = _
  simp only [maCasCom0]
  rw [hloop, vCas_fold_W (3*(J+2)) (vLastNat (J+1) (vFwdNat J jx)) (J+2) (by omega)]

/-! ### the spec halves of `gidneyAddMeasured` -/

theorem gidneyAddMeasured_binders : maGidneyAddMeasuredReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.mul (.lit 3) (.var "n"))))] := rfl

theorem gidneyAddMeasured_assumes : maGidneyAddMeasuredReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

theorem gidneyAddMeasured_ensures : maGidneyAddMeasuredReq.ensures
    = some { ket := .w (.ketE
        (.app "vAll" [SExpr.sub (.var "n") (.lit 2), .var "x"])
        (.range .q (.lit 0) (SExpr.mul (.lit 3) (.var "n")))) } := rfl

set_option maxHeartbeats 2000000 in
theorem gidneyAddMeasured_correct (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim) :
    specTriple maGidneyAddMeasuredReq maDefs (F + 2*J + 14) c dim
      (Com.useq (maFwdCom dim 0 J) (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J CB))) := by
  refine specTriple_of_basis_mixture maGidneyAddMeasuredReq maDefs (F + 2*J + 14) c dim _ _ _
    gidneyAddMeasured_assumes gidneyAddMeasured_ensures rfl ?_
  rw [gidneyAddMeasured_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hNc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 (J+2) (evalF_lit_any _ _ _ _) (hvn f)
  have hn2 : ∀ f, SExpr.evalF maDefs f cc (SExpr.sub (.var "n") (.lit 2))
      = ((J : Nat) : ℂ) := by
    intro f
    have h := valN_sub maDefs f cc _ _ (J+2) 2 (hvn f) (evalF_lit_any _ _ _ _) (by omega)
    simpa using! h
  have hvalue : SExpr.evalF maDefs (F + 2*J + 14) cc
      (SExpr.app "vAll" [SExpr.sub (.var "n") (.lit 2), .var "x"])
      = ((vAllNat J jx : Nat) : ℂ) :=
    ma_vAll_value F cc _ _ J jx (hn2 _) (hvx _)
  have hbasis : basisOf maDefs (F + 2*J + 14) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.mul (.lit 3) (.var "n"))))
      (fun _ => false) = writeBits (List.range (3*(J+2))) jx (fun _ => false) := by
    simp only [basisOf, wires_range_zero maDefs (F + 2*J + 14) cc _ (3*(J+2)) (hW _),
      valN_toN (hvx _)]
  -- the CHANNEL: the pure prefix, then the measured sweep
  have hchan : c_eval
      (Com.useq (maFwdCom dim 0 J) (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J CB)))
      (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false)))
      = bandMix dim CB (J+2) (writeBits (List.range (3*(J+2))) (vAllNat J jx) (fun _ => false)) := by
    rw [maCasCom_zero, maRevComAt_zero]
    show c_eval (maRevCom dim J CB)
      (c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim _))) = _
    rw [show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J)
          (pureOf dim (writeBits (List.range (3*(J+2))) jx (fun _ => false))))
        = pureOf dim (writeBits (List.range (3*(J+2)))
            (vCasNat (J+2) (vLastNat (J+1) (vFwdNat J jx))) (fun _ => false)) from
      maPrefix_chan dim J jx hdim]
    rw [MxLC_maRev dim J CB (by omega) (by omega) (by omega) _
      (fun i hi => by rw [writeBits_range, ite_eq_right (by omega)]),
      vRev_band (3*(J+2)) J _ (by omega)]
    rfl
  refine ⟨bandMix dim CB (J+2) (writeBits (List.range (3*(J+2))) (vAllNat J jx) (fun _ => false)),
    bandMix_conjT dim CB (J+2) _, ?_, ?_⟩
  · refine bandMix_support dim CB _ (J+2) _ ?_
    intro h hh
    refine writer_proj_support maDefs (F + 2*J + 14) cc dim _ rfl h ?_
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F + 2*J + 14) cc _ _ (3*(J+2))
      (vAllNat J jx) (hW _) hvalue p hp
    refine ⟨by omega, ?_⟩
    rw [hh p.1 (by omega), writeBits_range, ite_eq_left hlt]
    exact hval.symm
  · rw [hbasis]
    exact hchan

/-- **THE TWO HALVES MEET** — the circuit is the CORPUS's own lowering. -/
theorem gidneyAddMeasured_meets_its_spec (F : Nat) (c : Ctx) (dim J CB : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ))
    (hdim : 3*J+6 ≤ dim) (hcbn : 3*J+6 ≤ CB) (hcbd : CB + (J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2), ("cb", CB)]
            (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("n", J+2), ("cb", CB)] 0 = some C) :
    specTriple maGidneyAddMeasuredReq maDefs (F + 2*J + 14) c dim C := by
  rw [maAdd_lower] at hC
  cases hC
  exact gidneyAddMeasured_correct F c dim J CB hNc hdim hcbn hcbd

/-- **ANTI-VACUITY** at the smallest point the block's `requires` admits: `n = 2`, `cb = 6`,
    `dim = 8`, with the circuit SUPPLIED by the corpus's own lowering. -/
theorem gidneyAddMeasured_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt maGadgets [] 24 [("n", 0+2), ("cb", 6)]
          (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 8 [("n", 0+2), ("cb", 6)] 0 = some C
      ∧ specTriple maGidneyAddMeasuredReq maDefs (F + 2*0 + 14)
          { vars := [("n", ((2 : Nat) : ℂ))] } 8 C :=
  ⟨_, maAdd_lower 8 0 0 6,
    gidneyAddMeasured_meets_its_spec F { vars := [("n", ((2 : Nat) : ℂ))] } 8 0 6
      rfl (by omega) (by omega) (by omega) _ (maAdd_lower 8 0 0 6)⟩

theorem gidneyAddMeasured_requires_is_satisfiable (F : Nat) :
    maGidneyAddMeasuredReq.pre maDefs (F + 2*0 + 14)
      { vars := [("dim", ((8:Nat) : ℂ)), ("n", ((2:Nat) : ℂ)), ("cb", ((6:Nat) : ℂ))] } := by
  intro j _hj
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI] <;>
    norm_num

#print axioms gidneyAddMeasured_correct
#print axioms gidneyAddMeasured_meets_its_spec
#print axioms gidneyAddMeasured_row_is_satisfiable

end FormalRV.Examples.MeasAdder
