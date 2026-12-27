import FormalRV.Audit.Gidney2025.Semantic.Composition.BitAndValue
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.QParam.QParamCtxCongr

/-!
# Coherent vent source contract

This module proves the actual vent source contract, `∀ mr ∀α`: the full-register family
`Σ z α(z) (|z⟩_q[0,dim) ⊗ |mr⟩ on the records)` becomes the same family with every amplitude multiplied
by `ventSignM(width, mr, tgtBase, tgtStride, z)`. The records are a definite word, so the measured
`when c[..]: Z(..)` chain keeps every cross term (`kappa_product`); the channel proof consumes the
maintained off-diagonal vent theorem `pair`. `geometry_of_requires` takes all layout facts from the parsed
requires column, `sign_parsed` evaluates the parsed sign, `blockAt` and `block` prove the row, and
`parsed_bound_call_correct` applies it to the parsed gadget. Only the gadget's own gates are read.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareVent

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open SemanticProof

/-- The maintained command is the same fold used by the existing pair theorem. -/
theorem command_eq_fold (dim mb st tb ts w : Nat) :
    vcChain dim mb st tb ts w = ventChainCom dim (ventCells mb st tb ts w) .cskip := by
  rw [vcChain, FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  simp only [ventChainCom, ventCells, List.foldl_map]
  congr 1
  funext acc k
  simp [vcCell, ventCellCom, vcAngle]

/-- A definite record word makes the measured coefficient the product of the two vector signs. -/
theorem kappa_product (mb st tb ts : Nat) (f g : BasisFn) (N : Nat)
    (hrec : ∀ k < N, f (mb + st * k) = g (mb + st * k)) :
    ∀ w ≤ N, ((List.range w).map
      (fun k ↦ ventCellKappa (mb + st * k) (tb + ts * k) f g)).prod =
      vcSign mb st tb ts f w * star (vcSign mb st tb ts g w) := by
  intro w
  induction w with
  | zero => intro _; simp [vcSign]
  | succ w ih =>
    intro hw
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      vcSign, star_mul']
    have hr := hrec w (by omega)
    simp only [ventCellKappa, hr, ite_true]
    cases g (mb + st * w) <;> cases f (tb + ts * w) <;>
      cases g (tb + ts * w) <;> simp

/-- Coherent off-diagonal action, reusing the existing measured vent rather than basis linearity. -/
theorem pair (dim mb st tb ts w : Nat)
    (hfit : ∀ k < w, mb + st * k < dim ∧ tb + ts * k < dim)
    (f g : BasisFn) (hrec : ∀ k < w, f (mb + st * k) = g (mb + st * k)) :
    c_eval (vcChain dim mb st tb ts w) (outerOf dim f g) =
      (vcSign mb st tb ts f w * star (vcSign mb st tb ts g w)) • outerOf dim f g := by
  rw [command_eq_fold, ventCorrectAt_pair dim mb st tb ts w hfit,
    kappa_product mb st tb ts f g w hrec w le_rfl]

def names : List String := ["mBase", "stride", "width", "tgtBase", "tgtStride", "dim", "mr"]
def Values (c : Ctx) (v : String → Nat) : Prop :=
  ∀ name ∈ names, c.lookupVar name = (v name : ℂ)

structure Geometry (v : String → Nat) : Prop where
  record_stride : 0 < v "stride"
  target_stride : 0 < v "tgtStride"
  fits : ∀ k < v "width", v "mBase" + v "stride" * k < v "dim" ∧
    v "tgtBase" + v "tgtStride" * k < v "dim"
  separated : ∀ i j, i < v "width" → j < v "width" →
    v "tgtBase" + v "tgtStride" * i ≠ v "mBase" + v "stride" * j

noncomputable def command (v : String → Nat) : BaseCom (v "dim") :=
  vcChain (v "dim") (v "mBase") (v "stride") (v "tgtBase") (v "tgtStride") (v "width")

/-- All layout facts come from the unchanged parsed requires column. -/
theorem geometry_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hr : SProp'.holds gDefs F c gVentReq.requires) : Geometry v := by
  unfold gVentReq at hr
  simp only [SProp'.holds] at hr
  have vs := hv "stride" (by simp [names])
  have vt := hv "tgtStride" (by simp [names])
  have vw := hv "width" (by simp [names])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [CmpOp.rel, SExpr.evalF, vs, toI] using! hr.1
  · simpa [CmpOp.rel, SExpr.evalF, vt, toI] using! hr.2.1
  · intro k hk
    have hh := hr.2.2.1 k (by simpa [SExpr.evalF, vw, toN_natCast] using! hk)
    simp only [CmpOp.rel, SExpr.evalF, CtxCongr.lookupVar_withVar, String.reduceEq,
      ↓reduceIte] at hh
    have hm := hv "mBase" (by simp [names])
    have hs := hv "stride" (by simp [names])
    have ht := hv "tgtBase" (by simp [names])
    have hts := hv "tgtStride" (by simp [names])
    have hd := hv "dim" (by simp [names])
    rw [hm, hs, ht, hts, hd] at hh
    simp only [← Nat.cast_mul, ← Nat.cast_add, toI_natCast] at hh
    exact_mod_cast hh
  · intro i j hi hj
    have hi' : i < toN (SExpr.evalF gDefs F c (.var "width")) := by
      simpa [SExpr.evalF, vw, toN_natCast] using! hi
    have hj' : j < toN (SExpr.evalF gDefs F (c.withVar "i" (i : ℂ)) (.var "width")) := by
      simpa [SExpr.evalF, CtxCongr.lookupVar_withVar, vw, toN_natCast] using! hj
    have hh := hr.2.2.2 i hi' j hj'
    simp only [CmpOp.rel, SExpr.evalF, CtxCongr.lookupVar_withVar, String.reduceEq,
      ↓reduceIte] at hh
    have hm := hv "mBase" (by simp [names])
    have hs := hv "stride" (by simp [names])
    have ht := hv "tgtBase" (by simp [names])
    have hts := hv "tgtStride" (by simp [names])
    rw [hm, hs, ht, hts] at hh
    simp only [← Nat.cast_mul, ← Nat.cast_add, toI_natCast] at hh
    exact_mod_cast hh

theorem Values.with_z {c : Ctx} {v : String → Nat} (h : Values c v) (z : Nat) :
    Values (c.withVar "z" (z : ℂ)) v := by
  intro name hn
  have he : name ≠ "z" := by intro he; subst name; simp [names] at hn
  simpa [Ctx.withVar, Ctx.lookupVar, he, Ne.symm he] using! h name hn

/-! ### Labels and their vent sign -/

/-- The member `z` with the record band set to the word `mr`. -/
noncomputable def lab (v : String → Nat) (z : Nat) : BasisFn :=
  writeBits (strideWires (v "mBase") (v "stride") (v "width")) (v "mr")
    (writeBits (strideWires 0 1 (v "dim")) z (fun _ ↦ false))

theorem lab_record (v : String → Nat) (h : Geometry v) (z k : Nat) (hk : k < v "width") :
    lab v z (v "mBase" + v "stride" * k) = (v "mr").testBit k :=
  writeBits_stride_at _ _ _ h.record_stride _ _ k hk

theorem lab_target (v : String → Nat) (h : Geometry v) (z k : Nat) (hk : k < v "width") :
    lab v z (v "tgtBase" + v "tgtStride" * k) =
      z.testBit (v "tgtBase" + v "tgtStride" * k) := by
  rw [lab, writeBits_stride_off _ _ _ _ _ _ (fun i hi he ↦ h.separated k i hk hi he)]
  have ht := (h.fits k hk).2
  have := writeBits_stride_at 0 1 z (by decide) (v "dim") (fun _ ↦ false)
    (v "tgtBase" + v "tgtStride" * k) ht
  simpa using! this

/-- The number of cells whose record bit and target bit are both set. -/
def cnt (v : String → Nat) (z W : Nat) : Nat :=
  ((List.range W).filter (fun k ↦
    (v "mr").testBit k && z.testBit (v "tgtBase" + v "tgtStride" * k))).length

theorem cnt_succ (v : String → Nat) (z W : Nat) :
    cnt v z (W + 1) = cnt v z W +
      (if (v "mr").testBit W && z.testBit (v "tgtBase" + v "tgtStride" * W) then 1 else 0) := by
  rw [cnt, cnt, List.range_succ, List.filter_append, List.length_append]
  by_cases hb : (v "mr").testBit W && z.testBit (v "tgtBase" + v "tgtStride" * W) <;>
    simp [hb]

theorem sign_value (v : String → Nat) (h : Geometry v) (z : Nat) :
    ∀ W, W ≤ v "width" →
      vcSign (v "mBase") (v "stride") (v "tgtBase") (v "tgtStride") (lab v z) W =
        (-1 : ℂ) ^ cnt v z W
  | 0, _ => by simp [vcSign, cnt]
  | W + 1, hW => by
      rw [vcSign, sign_value v h z W (by omega), cnt_succ, lab_record v h z W (by omega),
        lab_target v h z W (by omega), pow_add]
      by_cases hb : (v "mr").testBit W && z.testBit (v "tgtBase" + v "tgtStride" * W) <;>
        simp [hb, mul_comm]

/-! ### The parsed sign -/

def signBody : SExpr :=
  (SExpr.lit 1).neg.pow
    (.sum "b" (.var "W")
      ((SExpr.app "bit" [.var "mr", .var "b"]).mul
        (SExpr.app "bit" [.var "z", (SExpr.var "tB").add ((SExpr.var "ts").mul (.var "b"))])))

theorem signM_lookup : gDefs.find? (fun p ↦ p.1 == "ventSignM") =
    some ("ventSignM", { params := ["W", "mr", "tB", "ts", "z"], body := signBody }) := rfl

theorem bit_lookup : gDefs.find? (fun p ↦ p.1 == "bit") =
    some ("bit", { params := ["e", "k"], body := .mod (.shr (.var "e") (.var "k")) (.lit 2) }) :=
  rfl

theorem fold_count (a z tb ts : Nat) : ∀ n,
    (List.range n).foldl (fun acc k ↦ acc + bitN a k * bitN z (tb + ts * k)) 0 =
      ((List.range n).filter (fun k ↦ a.testBit k && z.testBit (tb + ts * k))).length
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.foldl_append, fold_count a z tb ts n, List.filter_append,
        List.length_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases h1 : a.testBit n <;> by_cases h2 : z.testBit (tb + ts * n) <;>
        simp [bitN, h1, h2]

theorem sign_parsed (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (z : Nat) :
    SExpr.evalF gDefs (F + 2) (c.withVar "z" (z : ℂ)) vcSignE =
      (-1 : ℂ) ^ cnt v z (v "width") := by
  have hz := hv.with_z z
  have va (s : String) (hs : s ∈ names) :
      SExpr.evalF gDefs (F + 1) (c.withVar "z" (z : ℂ)) (.var s) = (v s : ℂ) :=
    valN_var _ _ _ _ _ (hz s hs)
  have vz : SExpr.evalF gDefs (F + 1) (c.withVar "z" (z : ℂ)) (.var "z") = (z : ℂ) :=
    valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  rw [vcSignE, evalF_app_any gDefs (F + 1) _ "ventSignM" "ventSignM" _ _ signM_lookup]
  simp only [List.map_cons, List.map_nil, va "width" (by simp [names]),
    va "mr" (by simp [names]), va "tgtBase" (by simp [names]),
    va "tgtStride" (by simp [names]), vz]
  set cc : Ctx := { c.withVar "z" (z : ℂ) with vars :=
    (["W", "mr", "tB", "ts", "z"].zip [(v "width" : ℂ), (v "mr" : ℂ), (v "tgtBase" : ℂ),
      (v "tgtStride" : ℂ), (z : ℂ)]) ++ (c.withVar "z" (z : ℂ)).vars } with hcc
  have hsum : SExpr.evalF gDefs (F + 1) cc (.sum "b" (.var "W")
      ((SExpr.app "bit" [.var "mr", .var "b"]).mul
        (SExpr.app "bit" [.var "z", (SExpr.var "tB").add ((SExpr.var "ts").mul (.var "b"))]))) =
      ((cnt v z (v "width") : Nat) : ℂ) := by
    rw [valN_sum gDefs (F + 1) cc "b" _ _ (v "width")
      (fun k ↦ bitN (v "mr") k * bitN z (v "tgtBase" + v "tgtStride" * k))
      (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar]))]
    · rw [fold_count]; rfl
    · intro k hk
      have ck (s : String) (n : Nat) (hne : s ≠ "b") (hs : cc.lookupVar s = (n : ℂ)) :
          SExpr.evalF gDefs F (cc.withVar "b" (k : ℂ)) (.var s) = (n : ℂ) :=
        valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar, hne, Ne.symm hne] using! hs)
      have kb : SExpr.evalF gDefs F (cc.withVar "b" (k : ℂ)) (.var "b") = (k : ℂ) :=
        valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
      exact evalF_mul_nat _ _ _ _ _ _ _
        (bit_value_gen gDefs bit_lookup F _ _ _ (v "mr") k
          (ck "mr" _ (by decide) (by simp [cc, Ctx.lookupVar])) kb)
        (bit_value_gen gDefs bit_lookup F _ _ _ z (v "tgtBase" + v "tgtStride" * k)
          (ck "z" _ (by decide) (by simp [cc, Ctx.lookupVar]))
          (evalF_add_nat _ _ _ _ _ _ _ (ck "tB" _ (by decide) (by simp [cc, Ctx.lookupVar]))
            (evalF_mul_nat _ _ _ _ _ _ _ (ck "ts" _ (by decide) (by simp [cc, Ctx.lookupVar])) kb)))
  rw [signBody, evalF_pow_any, evalF_neg_any, evalF_lit_any, hsum, toI_natCast, zpow_natCast]
  norm_num

/-! ### The two families and the channel -/

theorem writer_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (z : Nat) :
    basisOf gDefs F (c.withVar "z" (z : ℂ)) vcWriter (fun _ ↦ false) = lab v z := by
  have hz := hv.with_z z
  have va (s : String) (hs : s ∈ names) :
      SExpr.evalF gDefs F (c.withVar "z" (z : ℂ)) (.var s) = (v s : ℂ) :=
    valN_var _ _ _ _ _ (hz s hs)
  have vz : SExpr.evalF gDefs F (c.withVar "z" (z : ℂ)) (.var "z") = (z : ℂ) :=
    valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])
  have hs := wires_range_q gDefs F (c.withVar "z" (z : ℂ)) (.lit 0) (.var "dim") 0 (v "dim")
    (evalF_lit_any _ _ _ _) (va "dim" (by simp [names]))
  have hr := wires_strided_q gDefs F (c.withVar "z" (z : ℂ)) (.var "mBase")
    ((SExpr.var "mBase").add ((SExpr.var "stride").mul (.var "width"))) (.var "stride")
    (v "mBase") (v "mBase" + v "stride" * v "width") (v "stride")
    (va "mBase" (by simp [names]))
    (evalF_add_nat _ _ _ _ _ _ _ (va "mBase" (by simp [names]))
      (evalF_mul_nat _ _ _ _ _ _ _ (va "stride" (by simp [names])) (va "width" (by simp [names]))))
    (va "stride" (by simp [names])) h.record_stride
  rw [Nat.add_sub_cancel_left, stride_cells _ _ h.record_stride] at hr
  simp only [vcWriter, vcSpectBand, vcRecordQBand, basisOf, hs, hr, vz,
    va "mr" (by simp [names]), toN_natCast, Nat.sub_zero, lab]

noncomputable def coef (c : Ctx) (v : String → Nat) (phased : Bool) (z : Nat) : ℂ :=
  c.lookupAmp "α" z * if phased then (-1 : ℂ) ^ cnt v z (v "width") else 1

theorem bound_value (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    SExpr.evalF gDefs F c vcDimBound = ((2 ^ v "dim" : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hv _ (by simp [names])))

theorem amp_value (F : Nat) (c : Ctx) (z : Nat) :
    SExpr.evalF gDefs F (c.withVar "z" (z : ℂ)) (.amp "α" (.var "z")) = c.lookupAmp "α" z := by
  rw [SExpr.evalF, evalF_var_any]
  simp [Ctx.withVar, Ctx.lookupVar, Ctx.lookupAmp, toN_natCast]

/-- The source's complete finite family, including its physical record word. -/
theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (phased : Bool) :
    Ket.toVec gDefs (F + 2) c (v "dim") (vcFamily phased) =
      ∑ z ∈ Finset.range (2 ^ v "dim"), coef c v phased z • f_to_vec (v "dim") (lab v z) := by
  rw [vcFamily, FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _ (bound_value _ c v hv)]
  apply Finset.sum_congr rfl
  intro z _
  cases phased
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ (show isBasisWriter vcWriter = true from rfl),
      writer_value _ c v hv h z, amp_value]
    simp [coef]
  · simp only [↓reduceIte]
    rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ (show isBasisWriter vcWriter = true from rfl),
      writer_value _ c v hv h z, evalF_mul_any, amp_value, sign_parsed F c v hv z]
    simp [coef]

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) (phased : Bool) :
    PreparedState gDefs (F + 2) c (v "dim") { ket := vcFamily phased } =
      superOf (v "dim") (Finset.range (2 ^ v "dim")) (coef c v phased) (lab v) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v hv h phased]
  exact (superOf_eq_ket _ _ _ _).symm

/-- The exact parsed channel retains all cross terms and applies the source sign to each
amplitude. -/
theorem source_channel (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (h : Geometry v) :
    c_eval (command v) (PreparedState gDefs (F + 2) c (v "dim") { ket := vcFamily false }) =
      PreparedState gDefs (F + 2) c (v "dim") { ket := vcFamily true } := by
  rw [family_density F c v hv h false, family_density F c v hv h true, superOf, superOf,
    c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [c_eval_smul, command, pair _ _ _ _ _ _ h.fits _ _
    (fun k hk ↦ (lab_record v h x k hk).trans (lab_record v h y k hk).symm),
    sign_value v h x _ le_rfl, sign_value v h y _ le_rfl, smul_smul]
  congr 1
  simp only [coef, Bool.false_eq_true, ite_false, ite_true, mul_one, star_mul']
  have hs : star ((-1 : ℂ) ^ cnt v y (v "width")) = (-1 : ℂ) ^ cnt v y (v "width") := by
    simp
  rw [hs]
  ring

/-- The family names every wire of the register. -/
theorem wires_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (phased : Bool) :
    restWires (v "dim") (Ket.wires gDefs F c (vcFamily phased)) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  simp only [vcFamily, Ket.wires, List.mem_flatMap]
  refine ⟨0, ?_, ?_⟩
  · simp only [bound_value F c v hv, toN_natCast, List.bind_eq_flatMap, List.pure_def,
      List.mem_flatMap, List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · have hz := hv.with_z 0
    have hd := wires_range_q gDefs F (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 0) (.var "dim")
      0 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hz "dim" (by simp [names])))
    simp only [Nat.cast_zero] at hd
    simp only [Writer.wires, vcWriter, vcSpectBand, List.mem_append]
    left
    rw [hd]
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨q, by omega, by omega⟩


theorem command_comOK (v : String → Nat) (h : Geometry v) : ComOK (command v) := by
  suffices ∀ w ≤ v "width", ComOK
      (vcChain (v "dim") (v "mBase") (v "stride") (v "tgtBase") (v "tgtStride") w) from
    this _ le_rfl
  intro w
  induction w with
  | zero => intro _; exact .cskip
  | succ w ih =>
    intro hw
    have hs := h.fits w (by omega)
    exact .useq (ih (by omega)) (.meas hs.1 (.embedU (.app1 hs.2)) .cskip)

/-- The coherent source contract is universal over caller states. -/
theorem blockAt (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) (h : Geometry v) :
    BlockAt gVentReq gDefs (F + 2) c (v "dim") (command v) := by
  apply PreparedAt.block_of_avoids gVentReq gDefs (F + 2) c (command v)
    { ket := vcFamily false } { ket := vcFamily true } vc_assumes vc_ensures rfl rfl
  · exact fun q hq ↦ hq
  · intro q hq
    rw [wires_rest _ c v hv] at hq
    simp at hq
  · apply (preparedAt_iff_runPost gVentReq gDefs _ c _ _ rfl).mpr
    change satisfiesKetStab gDefs (F + 2) c (v "dim") (vcFamily true)
      (c_eval (command v) (PreparedState gDefs (F + 2) c (v "dim") { ket := vcFamily false }))
    rw [source_channel F c v hv h]
    rfl

/-- The same source row preserves physical validity; it has no classical or outcome side column. -/
theorem semantic_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (hr : SProp'.holds gDefs (F + 2) c gVentReq.requires) :
    SemanticAt gVentReq gDefs (F + 2) c (v "dim") (command v) := by
  have h := geometry_of_requires _ c v hv hr
  apply semanticAt_of_comOK (command_comOK v h) ⟨_, vc_assumes, rfl⟩ ⟨_, vc_ensures, rfl⟩
  intro ρ hρ
  refine ⟨⟨blockAt F c v hv h ρ hρ.2.1, ?_⟩, ?_⟩
  · intro entry he
    change entry ∈ ([] : List (Band × SExpr)) at he
    simp at he
  · trivial

theorem Values.with_record {c : Ctx} {v : String → Nat} (h : Values c v) (mr : Nat) :
    Values (c.withVar "mr" (mr : ℂ)) (Function.update v "mr" mr) := by
  intro name hn
  simp only [CtxCongr.lookupVar_withVar, Function.update_apply]
  by_cases he : name = "mr"
  · simp [he]
  · simp [he, Ne.symm he, h name hn]

theorem block (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    Block gVentReq gDefs (F + 2) c (v "dim") (command v) := by
  unfold Block
  rw [vc_binders]
  intro mr _ α hr
  let cc : Ctx := { c.withVar "mr" (mr : ℂ) with amps := ("α", α) :: c.amps }
  let vv := Function.update v "mr" mr
  have hvv : Values cc vv := hv.with_record mr
  have hh := blockAt F cc vv hvv (geometry_of_requires _ cc vv hvv hr)
  simpa only [vv, command, Function.update_apply, String.reduceEq, ↓reduceIte] using! hh

theorem semantic_row (F : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v) :
    underBinders gDefs (F + 2) gVentReq.binders c (fun cc ↦
      SProp'.holds gDefs (F + 2) cc gVentReq.requires →
        SemanticAt gVentReq gDefs (F + 2) cc (v "dim") (command v)) := by
  rw [vc_binders]
  intro mr _ α hr
  let cc : Ctx := { c.withVar "mr" (mr : ℂ) with amps := ("α", α) :: c.amps }
  let vv := Function.update v "mr" mr
  have hvv : Values cc vv := hv.with_record mr
  have hh := semantic_of_requires F cc vv hvv hr
  simpa only [vv, command, Function.update_apply, String.reduceEq, ↓reduceIte] using! hh


/-- The discharged row and its physical-state contract belong to the actual parsed gadget call. -/
theorem parsed_bound_call_correct (F G : Nat) (c : Ctx) (v : String → Nat) (hv : Values c v)
    (env venv : VarEnv) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 5) env (.call "ventCorrectAt"
        [.lit (v "mBase"), .lit (v "stride"), .lit (v "width"),
          .lit (v "tgtBase"), .lit (v "tgtStride")] .idM)).toBaseCom aenv (v "dim") venv 0 = some C ∧
      gVentReq.unit = "ventCorrectAt" ∧
      Block gVentReq gDefs (F + 2) c (v "dim") C ∧
      underBinders gDefs (F + 2) gVentReq.binders c (fun cc ↦
        SProp'.holds gDefs (F + 2) cc gVentReq.requires →
          SemanticAt gVentReq gDefs (F + 2) cc (v "dim") C) :=
  ⟨command v, ventCorrectAt_lower _ _ _ _ _ _ _ _ _ aenv, rfl,
    block F c v hv, semantic_row F c v hv⟩

/-- A caller can use its actual expressions and arrays with the existing vent lowering. -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) =
      [v "mBase", v "stride", v "width", v "tgtBase", v "tgtStride"]) :
    (elabAt gGadgets aenv (G + 5) env (.call "ventCorrectAt" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit (v "mBase"), .lit (v "stride"), .lit (v "width"),
        .lit (v "tgtBase"), .lit (v "tgtStride")] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using! congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "ventCorrectAt" = some d := ⟨_, rfl⟩
  have h := ventCorrectAt_lower (v "dim") (v "mBase") (v "stride") (v "width")
    (v "tgtBase") (v "tgtStride") G env env aenv
  rw [elab_call_idM gGadgets aenv (G + 4) env hd args rfl, hlit]
  rw [elab_call_idM gGadgets aenv (G + 4) env hd _ rfl] at h
  exact h

#verify_clean pair
#verify_clean sign_parsed
#verify_clean source_channel
#verify_clean blockAt
#verify_clean block
#verify_clean semantic_row
#verify_clean parsed_bound_call_correct
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareVent
