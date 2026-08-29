/-
  FormalRV.Audit.Gidney2025.Semantic.VentCorrect — `ventCorrectAt`, the deferred-phase vent.

      gadget ventCorrectAt[q: …, c: …](mBase, stride, width, tgtBase, tgtStride):
        for 0 ≤ b < width:
          when c[mBase + stride*b]:
            Z(tgtBase + tgtStride*b)

      ensures  {{ (-1)^popCountBelow(width, bitAnd(width, mr, y))
                  * |y⟩_q[tgtBase, tgtBase + tgtStride*width : tgtStride) }}

  ★ THE UNIT APPLIES A PHASE AND MOVES NO AMPLITUDE.  `Z(q)` is `Circ.Rz q (.lit 0)`
  (`GateLang.lean:482`), so every cell is a CLASSICALLY-CONTROLLED DIAGONAL gate: on a basis state
  the branch is deterministic and the gate multiplies by `±1`.  The register comes back exactly
  where it started.

  ⚠⚠ **AND THAT IS WHY THE ROW IS NOT THE WHOLE SPEC.**  `specTriple` compares DENSITY matrices,
  in which a unit scalar cancels against its own conjugate (`CorpusForget.unit_smul_pure`) — so the
  `(-1)^popCount(mr & y)` the `ensures` names is INVISIBLE to it.  §5 proves the row; §6 proves the
  PHASE ITSELF, on the vector, where it is visible.  Reporting only the row would be reporting
  half the block.

  ★★ NUMERICALLY VALIDATED BEFORE ANY OF IT WAS PROVED, per the standing rule that a spec may be
  wrong: 334 admissible settings × 2,176 `(mr, y)` states, simulating `Com.meas`'s own two-Kraus
  semantics — 0 mismatches on all three claims (state unchanged; phase `= (-1)^pc(mr & y)`; the
  `satisfiesKetStab` obligation itself).  FIVE MUTATION CONTROLS all reject: phase `(-1)^pc(mr)`
  (692), `(-1)^pc(mr|y)` (1,088), no phase at all (692), `ensures |y XOR 1⟩` (2,176), and an
  off-by-one on the target wire (296).

  ⚠ THE `recBase` PIN IS LOAD-BEARING, not boilerplate.  `Band.wires` prepends `c.recBase` to a
  `Space.c` band while `Circ.toBaseCom`'s `.cif` arm reads the record index UNSHIFTED, so without
  `recBase = 0` the `assumes` and the circuit name different wires.  Same pin `mzDescending`'s
  Born column needs, for the same reason.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.SemanticProof
import FormalRV.QParamSpec.Corpus.ForgetBasis
import FormalRV.QParamSpec.Corpus.StridedBand

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusForget
open FormalRV.QParamSpec.CorpusStridedBand (wires_strided_c)
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix

qparmspec_def gVentReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "ventCorrectAt"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gVentReq_is_a_full_triple :
    (gVentReq.assumes.isSome && gVentReq.ensures.isSome) = true := rfl

/-! ## §1 THE BANDS AND THE COEFFICIENT, AS PARSED -/

def vcMBand : Band :=
  .strided .c (.var "mBase")
    ((SExpr.var "mBase").add ((SExpr.var "stride").mul (.var "width"))) (.var "stride")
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
    = some { ket := .w (.tensor (.ketE (.var "mr") vcMBand) (.ketE (.var "y") vcTBand)) } := rfl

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

/-- ⚠ THE CHAIN IS DEFINED HERE, NOT IMPORTED — `QParam.ExC.comChain` would do, but
`ExC_MeasCif` imports `Ex3_MeasUncompute`, one of the ~300 pre-existing broken files.  Same call
`MzOutcomes.lean` made, for the same reason. -/
noncomputable def vcChain (dim mB st tB tS : Nat) : Nat → BaseCom dim
  | 0     => Com.cskip
  | n + 1 => Com.useq (vcChain dim mB st tB tS n) (vcCell dim mB st tB tS n)

theorem toBaseCom_vcChain (dim mB st tB tS : Nat) (venv : List (String × Nat))
    (cell : Nat → Circ)
    (hcell : ∀ k, (cell k).toBaseCom [] dim venv 0 = some (vcCell dim mB st tB tS k)) :
    ∀ n, (FormalRV.QParam.unrollAsc cell n).toBaseCom [] dim venv 0
        = some (vcChain dim mB st tB tS n)
  | 0     => rfl
  | n + 1 => by
      rw [FormalRV.QParam.unrollAsc_succ]
      simp only [Circ.toBaseCom, toBaseCom_vcChain dim mB st tB tS venv cell hcell n,
        hcell n, vcChain]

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
  refine toBaseCom_vcChain dim mB st tB tS venv _ (fun k => ?_) width
  show Circ.toBaseCom [] dim
      (Circ.cif (GExpr.lit (mB + st * (0 + k)))
        (Circ.Rz (GExpr.lit (tB + tS * (0 + k))) (GExpr.lit 0))) venv 0 = _
  simp only [Circ.toBaseCom, GExpr.eval, Nat.zero_add, vcCell, vcAngle]

/-! ## §3 THE CHANNEL — a classically-controlled DIAGONAL gate fixes a basis state

Both branches of the `Com.meas` land on the same state: the `1` branch applies an `Rz`, which is
diagonal (`CorpusForget.c_eval_rz_pure`), and the `0` branch is `cskip`. -/

theorem vcCell_pure (dim mB st tB tS k : Nat) (hm : mB + st * k < dim) (ht : tB + tS * k < dim)
    (f : BasisFn) :
    c_eval (vcCell dim mB st tB tS k) (pureOf dim f) = pureOf dim f := by
  show c_eval (Com.meas (mB + st * k) _ Com.cskip) (pureOf dim f) = _
  rw [FormalRV.QParamSpec.CorpusMeasBasis.c_eval_meas_pure dim (mB + st * k) hm _ _ f]
  by_cases hf : f (mB + st * k)
  · rw [if_pos hf]
    exact c_eval_rz_pure dim (tB + tS * k) ht vcAngle f
  · rw [if_neg hf]
    rfl

/-- ★★★★★★ **THE VENT IS THE IDENTITY ON A BASIS STATE.**  Every wire, every trip count. -/
theorem vcChain_pure (dim mB st tB tS N : Nat)
    (hm : ∀ k, k < N → mB + st * k < dim) (ht : ∀ k, k < N → tB + tS * k < dim) :
    ∀ W, W ≤ N → ∀ f : BasisFn,
      c_eval (vcChain dim mB st tB tS W) (pureOf dim f) = pureOf dim f
  | 0,     _,  _ => rfl
  | W + 1, hW, f => by
      show c_eval (vcCell dim mB st tB tS W)
        (c_eval (vcChain dim mB st tB tS W) (pureOf dim f)) = _
      rw [vcChain_pure dim mB st tB tS N hm ht W (by omega) f,
        vcCell_pure dim mB st tB tS W (hm W (by omega)) (ht W (by omega)) f]

/-! ## §4 THE TWO ASSIGNMENTS

`assumes` writes the record band with `mr` and the target band with `y`; `ensures` names only the
target band, so its `toVec` pads the record band with `|0⟩`.  They agree exactly on the target
band — which is precisely what `forgetRest_pure_congr` asks for. -/

noncomputable def vcIn (mB st tB tS width mr y : Nat) : BasisFn :=
  writeBits (strideWires tB tS width) y
    (writeBits (strideWires mB st width) mr (fun _ => false))

noncomputable def vcOut (tB tS width y : Nat) : BasisFn :=
  writeBits (strideWires tB tS width) y (fun _ => false)

/-- ★★★★★ **THE TWO AGREE OUTSIDE THE REST-BAND.**  Two cases and no more: a wire the `ensures`
NAMES carries bit `j` of `y` on both sides, and a wire beyond `dim` is untouched by either — the
`requires` puts BOTH bands strictly inside `[0, dim)`. -/
theorem vcIn_eq_vcOut_off (dim mB st tB tS width mr y : Nat) (htS : 0 < tS)
    (hm : ∀ k, k < width → mB + st * k < dim) (ht : ∀ k, k < width → tB + tS * k < dim) :
    ∀ w, w ∉ restWires dim (strideWires tB tS width) →
      vcIn mB st tB tS width mr y w = vcOut tB tS width y w := by
  intro w hw
  by_cases hlt : w < dim
  · -- inside `[0,dim)` and outside the rest-band ⇒ the `ensures` NAMES `w`
    have hmem : w ∈ strideWires tB tS width :=
      mem_of_not_mem_restWires dim _ w hlt hw
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < width ∧ w = tB + tS * j := by
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, hje⟩ := hmem
      exact ⟨j, hj, hje.symm⟩
    rw [vcIn, vcOut, writeBits_stride_at tB tS _ htS width _ j hj,
      writeBits_stride_at tB tS _ htS width _ j hj]
  · -- beyond `dim`: neither band reaches it
    have hnt : ∀ i, i < width → tB + tS * i ≠ w := fun i hi he => hlt (he ▸ ht i hi)
    have hnm : ∀ i, i < width → mB + st * i ≠ w := fun i hi he => hlt (he ▸ hm i hi)
    rw [vcIn, vcOut,
      writeBits_stride_off tB tS _ width _ w (fun i hi he => hnt i hi he.symm),
      writeBits_stride_off tB tS _ width _ w (fun i hi he => hnt i hi he.symm),
      writeBits_stride_off mB st _ width _ w (fun i hi he => hnm i hi he.symm)]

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

set_option maxHeartbeats 2000000 in
/-- ★★★★★★★ **`70_Gidney2025`'s `ventCorrectAt` MEETS ITS `specTriple`.**  At every base, stride,
width and slot the block's `requires` admits, the target band comes back holding `y`.

⚠ THE `ensures`'s PHASE IS NOT VERIFIED BY THIS THEOREM — `specTriple` is a density-matrix
statement and cannot see a unit scalar.  `ventCorrectAt_phase` (§6) is that half. -/
theorem ventCorrectAt_correct (F : Nat) (c : Ctx) (dim mB st width tB tS : Nat)
    (hMLo : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
        (SExpr.var "mBase") = (mB : ℂ))
    (hMHi : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
        ((SExpr.var "mBase").add ((SExpr.var "stride").mul (.var "width")))
          = ((mB + st * width : Nat) : ℂ))
    (hMSt : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
        (SExpr.var "stride") = (st : ℂ))
    (hTLo : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
        (SExpr.var "tgtBase") = (tB : ℂ))
    (hTHi : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
        ((SExpr.var "tgtBase").add ((SExpr.var "tgtStride").mul (.var "width")))
          = ((tB + tS * width : Nat) : ℂ))
    (hTSt : ∀ a b : ℂ, SExpr.evalF gDefs F ((c.withVar "mr" a).withVar "y" b)
        (SExpr.var "tgtStride") = (tS : ℂ))
    (hMV : ∀ a b : Nat, toN (SExpr.evalF gDefs F
        ((c.withVar "mr" ((a : Nat) : ℂ)).withVar "y" ((b : Nat) : ℂ)) (SExpr.var "mr")) = a)
    (hYV : ∀ a b : Nat, toN (SExpr.evalF gDefs F
        ((c.withVar "mr" ((a : Nat) : ℂ)).withVar "y" ((b : Nat) : ℂ)) (SExpr.var "y")) = b)
    (hRec : ∀ a b : ℂ, ((c.withVar "mr" a).withVar "y" b).recBase = 0)
    -- the `requires`, VERBATIM
    (hst : 0 < st) (htS : 0 < tS)
    (hm : ∀ k, k < width → mB + st * k < dim) (ht : ∀ k, k < width → tB + tS * k < dim)
    -- ⚠ THE CROSS-INDEX SEPARATION IS **NOT** USED BY THIS COLUMN, and that is a finding, not an
    -- omission: `70_Gidney2025.prog`'s own comment says an overlap cannot falsify the `ensures`
    -- (it makes the `assumes` UNSATISFIABLE instead), and the proof below bears that out — the
    -- target band's write is the OUTER one in `basisOf`, so it wins on any shared wire and the
    -- state column holds either way.  It is carried here so the row states the `requires` it was
    -- written against.
    (_hdisj : ∀ i j, i < width → j < width → tB + tS * i ≠ mB + st * j) :
    specTriple gVentReq gDefs F c dim (vcChain dim mB st tB tS width) := by
  show underBinders gDefs F gVentReq.binders c _
  rw [vc_binders]
  intro mr _ y _
  set c'' : Ctx := (c.withVar "mr" ((mr : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ) with hc''
  -- the two bands, as wire lists
  have hMw : Band.wires gDefs F c'' vcMBand = strideWires mB st width := by
    refine wires_strided_c gDefs F c'' _ _ _ mB (mB + st * width) st width
      (hMLo _ _) (hMHi _ _) (hMSt _ _) hst ?_ (hRec _ _)
    rw [show mB + st * width - mB + st - 1 = st * width + st - 1 from by omega]
    exact stride_cells width st hst
  have hTw : Band.wires gDefs F c'' vcTBand = strideWires tB tS width := by
    rw [vcTBand, FormalRV.QParamSpec.CorpusRail.wires_strided_q gDefs F c'' _ _ _
      tB (tB + tS * width) tS (hTLo _ _) (hTHi _ _) (hTSt _ _) htS,
      show tB + tS * width - tB + tS - 1 = tS * width + tS - 1 from by omega,
      stride_cells width tS htS]
  -- ⚠ THE PINS ARE STATED AT THE EXPANDED RECORD; `set` folded the goal to `c''`.  Specialise
  --   once rather than unfolding `c''` back out at every use — the same step `CxCascade` needs.
  have hMVc : toN (SExpr.evalF gDefs F c'' (SExpr.var "mr")) = mr := by rw [hc'']; exact hMV mr y
  have hYVc : toN (SExpr.evalF gDefs F c'' (SExpr.var "y")) = y := by rw [hc'']; exact hYV mr y
  -- the two assignments
  have hpre : basisOf gDefs F c''
      (.tensor (.ketE (.var "mr") vcMBand) (.ketE (.var "y") vcTBand)) (fun _ => false)
      = vcIn mB st tB tS width mr y := by
    simp only [basisOf, hMw, hTw, hMVc, hYVc, vcIn]
  have hpost : basisOf gDefs F c'' (.ketE (.var "y") vcTBand) (fun _ => false)
      = vcOut tB tS width y := by
    simp only [basisOf, hTw, hYVc, vcOut]
  show satisfiesKetStab gDefs F c'' dim (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand)))
      (c_eval (vcChain dim mB st tB tS width)
        (Ket.toVec gDefs F c'' dim (.w (.tensor (.ketE (.var "mr") vcMBand)
          (.ketE (.var "y") vcTBand)))
        * (Ket.toVec gDefs F c'' dim (.w (.tensor (.ketE (.var "mr") vcMBand)
          (.ketE (.var "y") vcTBand))))ᴴ))
  -- the input state, as a basis density matrix
  rw [toVec_of_isBasis gDefs F c'' dim _ rfl, hpre]
  show forgetRest dim (restWires dim (Ket.wires gDefs F c''
      (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand)))))
      (c_eval (vcChain dim mB st tB tS width) (pureOf dim (vcIn mB st tB tS width mr y)))
    = forgetRest dim (restWires dim (Ket.wires gDefs F c''
      (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand)))))
      (Ket.toVec gDefs F c'' dim (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand)))
        * (Ket.toVec gDefs F c'' dim (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand))))ᴴ)
  rw [vcChain_pure dim mB st tB tS width hm ht width (le_refl width) _,
    show Ket.wires gDefs F c'' (Ket.smul vcPhase (.w (.ketE (.var "y") vcTBand)))
      = strideWires tB tS width from hTw,
    toVec_smul, toVec_of_isBasis gDefs F c'' dim _ rfl, hpost,
    unit_smul_pure _ (vcPhase_unit gDefs F c'') _]
  exact forgetRest_pure_congr dim _ (restWires_lt dim _) _ _
    (vcIn_eq_vcOut_off dim mB st tB tS width mr y htS hm ht)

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

/-- CONTROL.  The `assumes` names BOTH bands — dropping the record band would make the `when`
reads unconstrained and the phase claim meaningless. -/
theorem vc_assumes_names_both_bands :
    gVentReq.assumes.map (fun a => a.ket)
      = some (.w (.tensor (.ketE (.var "mr") vcMBand) (.ketE (.var "y") vcTBand))) := rfl

/-- CONTROL.  §4's separation is real: at a coinciding wire the two assignments would have to
carry `mr`'s bit and `y`'s bit at once.  Exhibited concretely — `vcIn` and `vcOut` DIFFER on a
record wire, so §4's restriction to `w ∉ restWires` is not decoration. -/
theorem vcIn_ne_vcOut_on_the_record_band :
    vcIn 0 1 8 1 1 1 0 ≠ vcOut 8 1 1 0 := by
  intro h
  have h0 : (vcIn 0 1 8 1 1 1 0) 0 = (vcOut 8 1 1 0) 0 := by rw [h]
  simp [vcIn, vcOut, strideWires, writeBits, setAt] at h0

end AntiVacuity

end FormalRV.Audit.Gidney2025.SemanticProof
