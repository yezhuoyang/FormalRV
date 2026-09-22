/-
# Gidney2025 deferred-phase vent

The actual parsed call is a loop of classically controlled Z gates. Its prepared quantum row
is proved through the common Hoare range rule. The current source names only the target in
`assumes`; its `requires` record read is evaluated from `Ctx.regs`, independently of the
physical state. The prepared row therefore does not establish context/record agreement.

A unit global scalar cancels in the density matrix. The separate vector theorem
`ventCorrectAt_phase` retains an explicit record assignment and proves the phase of that
assignment. It is not a universal coherent-state or feed-forward specification theorem.
-/
import FormalRV.Audit.Gidney2025.SemanticProof
import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamSpec.Basis.StridedBand
import FormalRV.QParamSpec.Basis.MxLCFold
import FormalRV.QParamSpec.Hoare.Parsed
open FormalRV.QParamSpec.BasisTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix

qparmspec_def gVentReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "ventCorrectAt"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gVentReq_is_a_full_triple :
    (gVentReq.assumes.isSome && gVentReq.ensures.isSome) = true := rfl

/-! ## §1 THE BANDS AND THE COEFFICIENT, AS PARSED -/

def vcTBand : Band :=
  .strided .q (.var "tgtBase")
    ((SExpr.var "tgtBase").add ((SExpr.var "tgtStride").mul (.var "width"))) (.var "tgtStride")
def vcPhExp : SExpr :=
  SExpr.app "popCountBelow"
    [.var "width", SExpr.app "bitAnd" [.var "width", .var "mr", .var "y"]]
def vcPhase : SExpr := ((SExpr.lit 1).neg).pow vcPhExp
def vcBound : SExpr := (SExpr.lit 2).pow (.var "width")

theorem vc_binders : gVentReq.binders = [("mr", some vcBound), ("y", some vcBound)] := rfl

theorem vc_assumes : gVentReq.assumes
    = some { ket := .w (.ketE (.var "y") vcTBand) } := rfl

theorem vc_ensures : gVentReq.ensures
    = some { ket := .smul vcPhase (.w (.ketE (.var "y") vcTBand)) } := rfl

/-! ## §2 THE LOWERING

`when c[e]: Z(t)` is `Circ.cif e (Circ.Rz t (.lit 0))`, and `Circ.toBaseCom` sends it to
`Com.meas e (Com.embedU (Rz (-π/2^0) t)) Com.cskip` — the record index UNSHIFTED, the qubit index
shifted by `off` (here `0`). -/

/-- the angle a `Z` carries on the canonical rail: `Rz q 0` is `-π/2^0`. -/
noncomputable def vcAngle : ℝ := -(Real.pi / (2 : ℝ) ^ (0 : Nat))

noncomputable def vcCell (dim mB st tB tS k : Nat) : BaseCom dim :=
  Com.meas (mB + st * k) (Com.embedU (BaseUCom.Rz vcAngle (tB + tS * k))) Com.cskip

/-- The vent reuses the existing ascending command loop. -/
noncomputable abbrev vcChain (dim mB st tB tS : Nat) : Nat → BaseCom dim :=
  FormalRV.QParam.ExE.comAsc (vcCell dim mB st tB tS)

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **`ventCorrectAt` LOWERS TO `vcChain`** — off the `.prog`, not off a transcription. -/
theorem ventCorrectAt_lower (dim mB st width tB tS F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 5) env
        (Circ.call "ventCorrectAt" [GExpr.lit mB, GExpr.lit st, GExpr.lit width,
          GExpr.lit tB, GExpr.lit tS] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (vcChain dim mB st tB tS width) := by
  have h : elabAt gGadgets [] (F + 5) env
      (Circ.call "ventCorrectAt" [GExpr.lit mB, GExpr.lit st, GExpr.lit width,
        GExpr.lit tB, GExpr.lit tS] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets [] (F + 3) (("b", 0 + k) :: env)
          (Circ.cif (GExpr.add (GExpr.lit mB) (GExpr.mul (GExpr.lit st) (GExpr.var "b")))
            (Circ.Rz (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit tS) (GExpr.var "b")))
              (GExpr.lit 0))))
        (width - 0) := rfl
  rw [h, Nat.sub_zero]
  rw [vcChain, FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine toBaseCom_unrollAsc [] dim venv 0 _ (vcCell dim mB st tB tS) (fun k => ?_) width
  show Circ.toBaseCom [] dim
      (Circ.cif (GExpr.lit (mB + st * (0 + k)))
        (Circ.Rz (GExpr.lit (tB + tS * (0 + k))) (GExpr.lit 0))) venv 0 = _
  simp only [Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.zero_add, vcCell, vcAngle]

/-! ## §3 THE CHANNEL — a classically-controlled DIAGONAL gate fixes a basis state

Both branches of the `Com.meas` land on the same state: the `1` branch applies an `Rz`, which is
diagonal (`BasisForget.c_eval_rz_pure`), and the `0` branch is `cskip`. -/

theorem vcCell_pure (dim mB st tB tS k : Nat) (hm : mB + st * k < dim) (ht : tB + tS * k < dim)
    (f : BasisFn) :
    c_eval (vcCell dim mB st tB tS k) (pureOf dim f) = pureOf dim f := by
  show c_eval (Com.meas (mB + st * k) _ Com.cskip) (pureOf dim f) = _
  rw [FormalRV.QParamSpec.BasisMeasBasis.c_eval_meas_pure dim (mB + st * k) hm _ _ f]
  by_cases hf : f (mB + st * k)
  · rw [if_pos hf]
    exact c_eval_rz_pure dim (tB + tS * k) ht vcAngle f
  · rw [if_neg hf]
    rfl

/-- ★★★★★★ **THE VENT IS THE IDENTITY ON A BASIS STATE.**  Every wire, every trip count. -/
theorem vcChain_pure (dim mB st tB tS N : Nat)
    (hm : ∀ k, k < N → mB + st * k < dim) (ht : ∀ k, k < N → tB + tS * k < dim) :
    ∀ W, W ≤ N → ∀ f : BasisFn,
      c_eval (vcChain dim mB st tB tS W) (pureOf dim f) = pureOf dim f := by
  intro W hW f
  have h := FormalRV.QParamSpec.Hoare.Triple.range (vcCell dim mB st tB tS)
    (fun _ ρ ↦ ρ = pureOf dim f) W (fun k hk ↦
      FormalRV.QParamSpec.Hoare.Triple.exactState
        (vcCell_pure dim mB st tB tS k (hm k (by omega)) (ht k (by omega)) f))
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl] at h
  exact h _ rfl

/-! ## Basis assignments used by the prepared row and separate phase calculation -/

/-- An explicit record/target assignment for the vector-phase theorem. -/
noncomputable def vcIn (mB st tB tS width mr y : Nat) : BasisFn :=
  writeBits (strideWires tB tS width) y
    (writeBits (strideWires mB st width) mr (fun _ => false))

noncomputable def vcOut (tB tS width y : Nat) : BasisFn :=
  writeBits (strideWires tB tS width) y (fun _ => false)

/-! ## §5 ★★★★★★★ THE ROW -/

/-- `(-1)^z` is its own conjugate and squares to `1`, at every INTEGER exponent.  ⚠ `SExpr.pow`
evaluates to a `zpow` (`QParamExpr.lean` takes `toI` of the exponent), so the natural-power form
would not apply. -/
theorem neg_one_zpow_unit (z : ℤ) : ((-1 : ℂ)) ^ z * star (((-1 : ℂ)) ^ z) = 1 := by
  rw [star_zpow₀, star_neg, star_one, ← mul_zpow]
  norm_num

/-- the parsed scalar is a UNIT, so it cancels in `v * vᴴ`.  ⚠ this is exactly the sense in which
the row does NOT verify the phase; §6 does. -/
theorem vcPhase_unit (de : DefEnv) (F : Nat) (c : Ctx) :
    (SExpr.evalF de F c vcPhase) * star (SExpr.evalF de F c vcPhase) = 1 := by
  have hev : SExpr.evalF de F c vcPhase
      = (SExpr.evalF de F c ((SExpr.lit 1).neg)) ^ (toI (SExpr.evalF de F c vcPhExp)) := by
    simp only [vcPhase, SExpr.evalF]
  have hneg : SExpr.evalF de F c ((SExpr.lit 1).neg) = (-1 : ℂ) := by
    simp only [SExpr.evalF]
    norm_num
  rw [hev, hneg]
  exact neg_one_zpow_unit _

/-- The current parsed vent row, on its explicitly prepared target input.
The source stores the record read in `requires`; the quantum input does not prepare records.
This density contract cannot observe its global scalar. `ventCorrectAt_phase` below retains
an explicit record assignment for the separate vector-phase calculation. -/
theorem ventCorrectAt_prepared (F : Nat) (c : Ctx) (dim mB st width tB tS : Nat)
    (hTLo : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
      (SExpr.var "tgtBase") = (tB : ℂ))
    (hTHi : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
      ((SExpr.var "tgtBase").add ((SExpr.var "tgtStride").mul (.var "width")))
        = ((tB + tS * width : Nat) : ℂ))
    (hTSt : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
      (SExpr.var "tgtStride") = (tS : ℂ))
    (hYV : ∀ a b : Nat, toN (SExpr.evalF gDefs F
      ((c.withVar "mr" ((a : Nat) : ℂ)).withVar "y" ((b : Nat) : ℂ))
      (SExpr.var "y")) = b)
    (htS : 0 < tS)
    (hm : ∀ k, k < width → mB + st * k < dim)
    (ht : ∀ k, k < width → tB + tS * k < dim) :
    underBinders gDefs F gVentReq.binders c (fun cc ↦
      FormalRV.QParamSpec.Hoare.PreparedAt gVentReq gDefs F cc dim
        (vcChain dim mB st tB tS width)) := by
  rw [vc_binders]
  intro mr _ y _
  set cc : Ctx := (c.withVar "mr" ((mr : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ)
  apply (FormalRV.QParamSpec.Hoare.preparedAt_iff_runPost gVentReq gDefs F cc dim _ rfl).mpr
  have hTw : Band.wires gDefs F cc vcTBand = strideWires tB tS width := by
    rw [vcTBand, wires_strided_q gDefs F cc _ _ _ tB (tB + tS * width) tS
      (hTLo _ _) (hTHi _ _) (hTSt _ _) htS,
      show tB + tS * width - tB + tS - 1 = tS * width + tS - 1 from by omega,
      stride_cells width tS htS]
  have hYVc : toN (SExpr.evalF gDefs F cc (SExpr.var "y")) = y := hYV mr y
  have hb : basisOf gDefs F cc (.ketE (.var "y") vcTBand) (fun _ ↦ false)
      = vcOut tB tS width y := by simp only [basisOf, hTw, hYVc, vcOut]
  show satisfiesKetStab gDefs F cc dim (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand)))
    (c_eval (vcChain dim mB st tB tS width)
      (Ket.toVec gDefs F cc dim (.w (.ketE (.var "y") vcTBand)) *
        (Ket.toVec gDefs F cc dim (.w (.ketE (.var "y") vcTBand)))ᴴ))
  apply satisfiesKetStab_of_eq
  rw [toVec_of_isBasis gDefs F cc dim _ rfl, hb,
    toVec_smul, toVec_of_isBasis gDefs F cc dim _ rfl, hb,
    unit_smul_pure _ (vcPhase_unit gDefs F cc) _]
  exact vcChain_pure dim mB st tB tS width hm ht width (le_refl width) _

/-- Actual source lowering and the current parsed prepared-input row share one command. -/
theorem ventCorrectAt_prepared_parsedCall (F : Nat) (c : Ctx) (dim mB st width tB tS : Nat)
    (hTLo : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
      (SExpr.var "tgtBase") = (tB : ℂ))
    (hTHi : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
      ((SExpr.var "tgtBase").add ((SExpr.var "tgtStride").mul (.var "width")))
        = ((tB + tS * width : Nat) : ℂ))
    (hTSt : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
      (SExpr.var "tgtStride") = (tS : ℂ))
    (hYV : ∀ a b : Nat, toN (SExpr.evalF gDefs F
      ((c.withVar "mr" ((a : Nat) : ℂ)).withVar "y" ((b : Nat) : ℂ))
      (SExpr.var "y")) = b)
    (htS : 0 < tS)
    (hm : ∀ k, k < width → mB + st * k < dim)
    (ht : ∀ k, k < width → tB + tS * k < dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 5) env
        (Circ.call "ventCorrectAt" [.lit mB, .lit st, .lit width, .lit tB, .lit tS]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some C ∧
      underBinders gDefs F gVentReq.binders c (fun cc ↦
        FormalRV.QParamSpec.Hoare.PreparedAt gVentReq gDefs F cc dim C) :=
  ⟨_, ventCorrectAt_lower dim mB st width tB tS G env venv,
    ventCorrectAt_prepared F c dim mB st width tB tS hTLo hTHi hTSt hYV htS hm ht⟩

/-! ## §6 ★★★★★★ THE PHASE ITSELF — the half `specTriple` cannot see

⚠ STATED ON THE VECTOR, because that is where a phase lives.  `vcU` is the vent's action once the
record bits are DEFINITE: cell `b` contributes its `Rz` exactly when `c[mBase + stride*b]` reads
`1`, which on a basis state is a `Bool`, not a branch.  §6c is the paper's claim
`(-1)^popcount(mr ∧ y)`. -/

/-- the vent's operator on a basis state — the `Com.meas` branch RESOLVED by `f`. -/
noncomputable def vcU (dim mB st tB tS : Nat) (f : BasisFn) :
    Nat → Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ
  | 0     => 1
  | n + 1 =>
      (if f (mB + st * n) then uc_eval (BaseUCom.Rz vcAngle (tB + tS * n) : BaseUCom dim) else 1)
        * vcU dim mB st tB tS f n

/-- …and the SIGN it multiplies by. -/
noncomputable def vcSign (mB st tB tS : Nat) (f : BasisFn) : Nat → ℂ
  | 0     => 1
  | n + 1 =>
      (if f (mB + st * n) && f (tB + tS * n) then (-1 : ℂ) else 1) * vcSign mB st tB tS f n

/-- ★★★★★ **THE ANGLE A `Z` CARRIES IS A SIGN.**  `Rz q 0` is `-π/2^0 = -π`, and
`exp(-π i) = -1`.  ⚠ `Circ.Z` really is `Rz _ (.lit 0)` (`GateLang.lean:482`), so this — not a
`Gate.Z` — is what the vent emits. -/
theorem vcAngle_exp : Complex.exp ((vcAngle : ℂ) * Complex.I) = -1 := by
  have h : (vcAngle : ℂ) = -(Real.pi : ℂ) := by
    simp [vcAngle]
  rw [h, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-! ### §6a ONE CELL -/

theorem vcCell_vec (dim tB tS k : Nat) (ht : tB + tS * k < dim) (f : BasisFn) :
    uc_eval (BaseUCom.Rz vcAngle (tB + tS * k) : BaseUCom dim) * f_to_vec dim f
      = (if f (tB + tS * k) then (-1 : ℂ) else 1) • f_to_vec dim f := by
  rw [f_to_vec_Rz_uc_eval dim (tB + tS * k) ht vcAngle f, vcAngle_exp]

/-! ### §6b THE CHAIN -/

theorem vcU_vec (dim mB st tB tS N : Nat) (ht : ∀ k, k < N → tB + tS * k < dim) (f : BasisFn) :
    ∀ W, W ≤ N → vcU dim mB st tB tS f W * f_to_vec dim f
      = vcSign mB st tB tS f W • f_to_vec dim f
  | 0,     _  => by rw [vcU, vcSign, Matrix.one_mul, one_smul]
  | W + 1, hW => by
      rw [vcU, vcSign, Matrix.mul_assoc, vcU_vec dim mB st tB tS N ht f W (by omega),
        Matrix.mul_smul]
      by_cases hm : f (mB + st * W) = true
      · rw [if_pos hm, vcCell_vec dim tB tS W (ht W (by omega)) f, smul_smul, hm,
          Bool.true_and, mul_comm]
      · rw [if_neg hm, Matrix.one_mul]
        simp only [Bool.not_eq_true] at hm
        rw [hm]
        simp

/-- the sign is `±1`, hence a UNIT, at every trip count. -/
theorem vcSign_unit (mB st tB tS : Nat) (f : BasisFn) :
    ∀ W, vcSign mB st tB tS f W * star (vcSign mB st tB tS f W) = 1
  | 0     => by simp [vcSign]
  | W + 1 => by
      rw [vcSign, star_mul', mul_mul_mul_comm, vcSign_unit mB st tB tS f W, mul_one]
      by_cases hb : f (mB + st * W) && f (tB + tS * W) <;> simp [hb]

/-- `A ρ Aᴴ` on a rank-one `ρ` is rank-one again — the same step `c_eval_embedU_pure` takes for a
`Com.embedU`, at an arbitrary matrix. -/
theorem conj_outer (dim : Nat) (A : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    A * (v * vᴴ) * Aᴴ = (A * v) * (A * v)ᴴ := by
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- ★★★★★ **AND THE VENT'S `Com` IS THAT CONJUGATION.**  Not a transcription: the `Com.meas`
chain and `vcU` agree as channels on every basis state, which is what makes §6c a statement about
the CIRCUIT and not about a hand-written operator. -/
theorem vcChain_is_vcU (dim mB st tB tS N : Nat)
    (hm : ∀ k, k < N → mB + st * k < dim) (ht : ∀ k, k < N → tB + tS * k < dim) (f : BasisFn) :
    ∀ W, W ≤ N → c_eval (vcChain dim mB st tB tS W) (pureOf dim f)
      = vcU dim mB st tB tS f W * pureOf dim f * (vcU dim mB st tB tS f W)ᴴ := by
  intro W hW
  rw [vcChain_pure dim mB st tB tS N hm ht W hW f]
  show pureOf dim f
      = vcU dim mB st tB tS f W * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
        * (vcU dim mB st tB tS f W)ᴴ
  rw [conj_outer, vcU_vec dim mB st tB tS N ht f W hW,
    unit_smul_pure _ (vcSign_unit mB st tB tS f W) _]
  rfl

/-! ### §6c THE VALUE — `(-1)^popcount(mr ∧ y)` -/

/-- the count the vent's sign exponentiates. -/
def vcCount (width mr y : Nat) : Nat :=
  ((List.range width).filter (fun b => Nat.testBit mr b && Nat.testBit y b)).length

theorem vcCount_succ (width mr y : Nat) :
    vcCount (width + 1) mr y
      = vcCount width mr y + (if Nat.testBit mr width && Nat.testBit y width then 1 else 0) := by
  rw [vcCount, vcCount, List.range_succ, List.filter_append, List.length_append]
  by_cases hb : Nat.testBit mr width && Nat.testBit y width <;> simp [hb]

/-- ★★★★★ **IT IS THE REPO'S OWN `popCount` OF `mr &&& y`** — the value
`popCountBelow(width, ·)` produces (`Resource/Adders.gPopCountBelow_app_value`). -/
theorem vcCount_eq_popCount (width mr y : Nat) :
    vcCount width mr y = FormalRV.QParamSpec.QParamSpec.popCount (mr &&& y) width := by
  rw [vcCount, FormalRV.QParamSpec.QParamSpec.popCount]
  congr 1
  refine List.filter_congr (fun b _ => ?_)
  simp [Nat.testBit_and]

/-- ★★★★★★ **THE SIGN THE VENT APPLIES IS `(-1)^#{b < width : mr_b ∧ y_b}`.**

⚠⚠ AND THIS IS WHERE THE `requires`'s CROSS-INDEX SEPARATION IS SPENT.  The state column
(§5) never needed it; here it is what lets the record band still read `mr` after the target
band's write, and without it the sign is a different function. -/
theorem vcSign_value (mB st tB tS width mr y : Nat) (hst : 0 < st) (htS : 0 < tS)
    (hdisj : ∀ i j, i < width → j < width → tB + tS * i ≠ mB + st * j) :
    ∀ W, W ≤ width →
      vcSign mB st tB tS (vcIn mB st tB tS width mr y) W = (-1 : ℂ) ^ (vcCount W mr y)
  | 0,     _  => by rw [vcSign, vcCount]; simp
  | W + 1, hW => by
      have hmb : vcIn mB st tB tS width mr y (mB + st * W) = Nat.testBit mr W := by
        rw [vcIn, writeBits_stride_off tB tS _ width _ _
            (fun i hi he => hdisj i W hi (by omega) he.symm),
          writeBits_stride_at mB st _ hst width _ W (by omega)]
      have htb : vcIn mB st tB tS width mr y (tB + tS * W) = Nat.testBit y W := by
        rw [vcIn, writeBits_stride_at tB tS _ htS width _ W (by omega)]
      rw [vcSign, vcSign_value mB st tB tS width mr y hst htS hdisj W (by omega),
        vcCount_succ, hmb, htb, pow_add]
      by_cases hb : Nat.testBit mr W && Nat.testBit y W <;> simp [hb]

/-- ★★★★★★★ **`ventCorrectAt`'s PHASE, PROVED.**  The vent multiplies its input basis state by
`(-1)^popCount(mr &&& y)` — the coefficient the `ensures` names.

⚠ WHAT IS STILL OPEN, said plainly: the `ensures` writes that coefficient as the parsed
`(-1)^popCountBelow(width, bitAnd(width, mr, y))`, and the bridge from `bitAnd(width, mr, y)` to
`(mr &&& y) % 2^width` is a RECURSIVE `define` with no evaluation lemma in the tree (`bitXor` has
none either).  `popCountBelow` DOES (`gPopCountBelow_app_value`).  So this theorem states the
phase in the repo's own `popCount`, and closing the last step is one `define`-evaluation induction
whose fuel grows with `width`. -/
theorem ventCorrectAt_phase (dim mB st tB tS width mr y : Nat) (hst : 0 < st) (htS : 0 < tS)
    (ht : ∀ k, k < width → tB + tS * k < dim)
    (hdisj : ∀ i j, i < width → j < width → tB + tS * i ≠ mB + st * j) :
    vcU dim mB st tB tS (vcIn mB st tB tS width mr y) width
        * f_to_vec dim (vcIn mB st tB tS width mr y)
      = ((-1 : ℂ) ^ (FormalRV.QParamSpec.QParamSpec.popCount (mr &&& y) width))
          • f_to_vec dim (vcIn mB st tB tS width mr y) := by
  rw [vcU_vec dim mB st tB tS width ht _ width (le_refl width),
    vcSign_value mB st tB tS width mr y hst htS hdisj width (le_refl width),
    vcCount_eq_popCount]

/-! ## §V ANTI-VACUITY -/

section AntiVacuity

/-- CONTROL.  The block is a FULL triple and its `ensures` really does carry the scalar — a row
that read the `ensures` as a bare writer would be proving a different, weaker statement. -/
theorem vc_ensures_is_not_a_bare_writer :
    (gVentReq.ensures.map (fun a => (Assertion.asWriter a).isSome)) = some false := rfl

/-- The source's quantum input names the target only; records are numeric requirements. -/
theorem vc_assumes_names_only_target :
    gVentReq.assumes.map (fun a ↦ a.ket) = some (.w (.ketE (.var "y") vcTBand)) := rfl

end AntiVacuity

end FormalRV.Audit.Gidney2025.SemanticProof
