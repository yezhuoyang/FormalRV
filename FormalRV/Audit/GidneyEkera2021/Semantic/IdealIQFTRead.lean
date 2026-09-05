import FormalRV.Audit.Vanilla.Proof
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings
import FormalRV.Audit.GidneyEkera2021.Resource.Loops
import FormalRV.QParamSpec.QParamCompose
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `FormalRV.Audit.GidneyEkera2021.Semantic.IdealIQFTRead` — `gIdealIQFTRead`'s row

★★★★★★ **ONE OUTER TRIP OF THE SEMI-CLASSICAL INVERSE QFT, AS THE ARTIFACT WRITES IT.**  The unit
is `60_GE2021.prog`'s

    gadget gIdealIQFTRead[q: expWire + (m + 1)*wExp](wExp, expWire, m, nA):
      for 0 ≤ i < wExp:
        for (m*wExp//nA)*nA ≤ u < m*wExp + i:
          ctrl expWire + u:
            Rz(expWire + m*wExp + i, m*wExp + i - u)
        H(expWire + m*wExp + i)

and the block proved here is that file's own `spec gIdealIQFTRead:` — read off disk by
`qparmspec_def geIQRReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"`, NEVER a hand-built
`SpecBlock`.  Its three binders split the exponent register into a settled prefix `p`, the
already-transformed middle `x` of width `ladderLen(wExp, nA, m, 0)`, and this trip's fresh window
`z` of width `wExp`; the `ensures` is the `Σ y < 2^wExp` with coefficient
`(1/sqrt(2^wExp)) * ω(-rev(z, wExp)*(x + 2^ladderLen*y), 2^(ladderLen + wExp))`.

## How it is proved

★ **The circuit is a SUFFIX of the ladder the vanilla lane already proved.**  Nothing new is
proved about rotations here.  `iqrCom`/`iqrMat` are `ascCom`/`ascMat` over
`stageCom dim (expWire + L) (D + ·)` — the SAME `QftInv` stages `50_Shor.prog`'s inverse QFT is
built from — with

* `L = iqrFloor wExp mv nA = (m*wExp // nA)*nA`, the block's own floor, and
* `D = iqrDepth wExp mv nA = m*wExp - L`, which is exactly `ladderLen(wExp, nA, m, 0)` (§5).

so this unit runs stages `D … D + wExp - 1` of one ladder based at `expWire + L`.

§1  the LOWERING: `elabAt` of the parsed `.call` is that `ascCom`, rung by rung
    (`iqr_rung_lower`), stage by stage (`iqr_stage_lower`), loop by loop (`iqr_lower`).
§2  the three-band `assumes`/two-band `ensures` writers are ONE `bandOverW` over the `p`
    background (`iqr_writeBits_splice`, `iqr_writeBits_eq_bandOverW`).
§3  the ladder ACTS: an induction on the number of stages, each step `stage_step_over`.
§4  the matrix side, assembled: `c_eval_iqrCom` turns the `Com` into `iqrMat`, and `iqr_acts`
    reads the whole window off `iqr_ladder_acts`.
§5  the two `define` value chains the block spends — `rev` and `ladderLen` — pinned against
    `geDefs.find?` and evaluated to `revN`/`iqrDepth`.
§6–§9  the parse: binders, `assumes`, `ensures`, `qWidth`, the four band `wires`, the coefficient.
§10 **THE ROW**: `gIdealIQFTRead_correct : specTriple geIQRReq geDefs (F+2) c dim (iqrCom …)`.
§11 the two halves meet (`gIdealIQFTRead_spec_is_about_the_parsed_call`), plus anti-vacuity.
§12 the `resource` column, welded to the elaborated call's `Circ.cost?`.

⚠ `qubits` IS NOT A KEY OF THIS BLOCK.  The `resource` line carries exactly
`toffoli, t, clifford, rot, meas`; `geIQRReq_resource_is_the_parse` pins that list, so a `qubits`
key reappearing in the artifact turns this file RED rather than being read as `True`.

⚠ THE ROW IS NOT VACUOUS.  `gIdealIQFTRead_is_satisfiable` exhibits `wExp = 1, expWire = 0, m = 1,
nA = 2, dim = 2`, where the floor is `0` and the single stage really runs one controlled rotation
and one `H`; `iqrCom_witness_is_not_skip` says that circuit is not `cskip`, and
`geIQRReq_requires_is_inhabited` discharges the block's own `requires` at that point.

No `sorry`, no `axiom`, no `native_decide`, no hand-built `SpecBlock`.
-/

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open Matrix


/-- the window's floor `L = (m*wExp // nA)*nA`. -/
def iqrFloor (wExp mv nA : Nat) : Nat := mv * wExp / nA * nA

theorem iqrFloor_le (wExp mv nA : Nat) : iqrFloor wExp mv nA ≤ mv * wExp :=
  Nat.div_mul_le_self _ _

/-- `D = ladderLen(wExp, nA, m, 0)`, in ℕ. -/
def iqrDepth (wExp mv nA : Nat) : Nat := mv * wExp - iqrFloor wExp mv nA

/-- ★ the circuit `gIdealIQFTRead` lowers to: stages `D … D+wExp-1` of the SAME swap-free
    inverse-QFT ladder the vanilla lane already proved, over the band starting at `expWire + L`. -/
noncomputable def iqrCom (dim base' D w : Nat) : BaseCom dim :=
  ascCom (fun j => stageCom dim base' (D + j)) w

/-! ## §1a THE SUBSTITUTED BODY -/

theorem iqr_body_subst (wExp expWire mv nA : Nat) (eenv : VarEnv)
    (wExpE expWireE mE nAE : GExpr)
    (hw : wExpE.eval eenv [] = wExp) (he : expWireE.eval eenv [] = expWire)
    (hmv : mE.eval eenv [] = mv) (hn : nAE.eval eenv [] = nA) :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFTRead" = some d
      ∧ d.body.substE (d.params.zip
          ([wExpE, expWireE, mE, nAE].map
            (fun e => GExpr.lit (e.eval eenv []))))
        = Circ.forRange "i" (.lit 0) (.lit wExp)
            (Circ.seq
              (Circ.forRange "u"
                (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
                (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                (Circ.ctrl (GExpr.add (.lit expWire) (.var "u"))
                  (Circ.Rz
                    (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
                      (.var "i"))
                    (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                      (.var "u")))))
              (Circ.H (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
                        (.var "i")))) :=
  ⟨_, rfl, by rw [← hw, ← he, ← hmv, ← hn]; rfl⟩


/-! ## §1b THE PER-STAGE LOWERING -/

/-- the body of one outer trip, with `i` still a variable. -/
def iqrCell (wExp expWire mv nA : Nat) : Circ :=
  Circ.seq
    (Circ.forRange "u"
      (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
      (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
      (Circ.ctrl (GExpr.add (.lit expWire) (.var "u"))
        (Circ.Rz
          (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
          (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i")) (.var "u")))))
    (Circ.H (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp))) (.var "i")))

theorem iqr_rung_lower (dim wExp expWire mv nA k f : Nat) (venv eenv : VarEnv) :
    Circ.toBaseCom [] dim
      (unrollAsc (fun j =>
        elabAt geGadgets [] (f + 2)
          (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv)
          (Circ.ctrl (GExpr.add (.lit expWire) (.var "u"))
            (Circ.Rz
              (GExpr.add (GExpr.add (.lit expWire) (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
              (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i")) (.var "u")))))
        (iqrDepth wExp mv nA + k))
      venv 0
    = some (ascCom (rungCell dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + k))
              (iqrDepth wExp mv nA + k)) := by
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc [] dim venv 0 _
    (rungCell dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + k)) (fun j => ?_) _
  have hfl : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have hc : (GExpr.add (GExpr.lit expWire) (GExpr.var "u")).eval
        (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv) [] = expWire + (iqrFloor wExp mv nA + j) := rfl
  have ht : (GExpr.add (GExpr.add (GExpr.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
        (GExpr.var "i")).eval (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv) []
      = expWire + mv * wExp + k := rfl
  have hd : (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (GExpr.var "i"))
        (GExpr.var "u")).eval (("u", iqrFloor wExp mv nA + j) :: ("i", k) :: eenv) []
      = mv * wExp + k - (iqrFloor wExp mv nA + j) := rfl
  rw [show f + 2 = (f + 1) + 1 from rfl, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz,
      hc, ht, hd]
  show (some (Com.embedU (BaseUCom.controlled_Rz (0 + (expWire + (iqrFloor wExp mv nA + j)))
        (0 + (expWire + mv * wExp + k))
        (-(Real.pi / (2 : ℝ) ^ (mv * wExp + k - (iqrFloor wExp mv nA + j)))))) : Option (BaseCom dim))
      = _
  rw [Nat.zero_add, Nat.zero_add, rungCell]
  have e1 : expWire + (iqrFloor wExp mv nA + j) = expWire + iqrFloor wExp mv nA + j := by omega
  have e2 : expWire + mv * wExp + k = expWire + iqrFloor wExp mv nA + (iqrDepth wExp mv nA + k) := by
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  have e3 : mv * wExp + k - (iqrFloor wExp mv nA + j) = iqrDepth wExp mv nA + k - j := by
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  rw [e1, e2, e3]

theorem iqr_stage_lower (dim wExp expWire mv nA k f : Nat) (venv eenv : VarEnv) :
    Circ.toBaseCom [] dim
      (elabAt geGadgets [] (f + 4) (("i", k) :: eenv) (iqrCell wExp expWire mv nA))
      venv 0
    = some (stageCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + k)) := by
  have hfl : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have htrip : (GExpr.add (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.var "i")).eval
        (("i", k) :: eenv) []
      - (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
          (GExpr.lit nA)).eval (("i", k) :: eenv) []
      = iqrDepth wExp mv nA + k := by
    show mv * wExp + k - mv * wExp / nA * nA = iqrDepth wExp mv nA + k
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  have hlo : (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
          (GExpr.lit nA)).eval (("i", k) :: eenv) [] = iqrFloor wExp mv nA := rfl
  have hH : (GExpr.add (GExpr.add (GExpr.lit expWire) (GExpr.mul (.lit mv) (.lit wExp)))
              (GExpr.var "i")).eval (("i", k) :: eenv) []
      = (expWire + iqrFloor wExp mv nA) + (iqrDepth wExp mv nA + k) := by
    show expWire + mv * wExp + k = _
    simp only [iqrDepth, iqrFloor] at hfl ⊢; omega
  rw [show f + 4 = (f + 3) + 1 from rfl, iqrCell, FormalRV.QParam.elab_seq,
      show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_forRange,
      FormalRV.QParam.elab_H, htrip, hlo, hH]
  show (match Circ.toBaseCom [] dim _ venv 0, Circ.toBaseCom [] dim _ venv 0 with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [iqr_rung_lower dim wExp expWire mv nA k f venv eenv]
  show (match (some (Com.embedU (BaseUCom.H
          (0 + ((expWire + iqrFloor wExp mv nA) + (iqrDepth wExp mv nA + k))))) : Option (BaseCom dim)) with
        | some y => some (Com.useq (ascCom (rungCell dim (expWire + iqrFloor wExp mv nA)
            (iqrDepth wExp mv nA + k)) (iqrDepth wExp mv nA + k)) y) | _ => none) = _
  rw [Nat.zero_add]
  rfl

theorem iqr_lower (dim wExp expWire mv nA f : Nat) (venv eenv : VarEnv)
    (wExpE expWireE mE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hw : wExpE.eval eenv [] = wExp) (he : expWireE.eval eenv [] = expWire)
    (hmv : mE.eval eenv [] = mv) (hn : nAE.eval eenv [] = nA) :
    Circ.toBaseCom [] dim
      (elabAt geGadgets [] (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp))
      venv 0
    = some (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) := by
  obtain ⟨d, hfind, hsub⟩ := iqr_body_subst wExp expWire mv nA eenv wExpE expWireE mE nAE
    hw he hmv hn
  rw [show f + 6 = (f + 5) + 1 from rfl,
      FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := []) (f := f + 5)
        (env := eenv) (h := hfind) (args := [wExpE, expWireE, mE, nAE]) (hm := hmp), hsub,
      show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  show Circ.toBaseCom [] dim
      (unrollAsc (fun k => elabAt geGadgets [] (f + 4) (("i", 0 + k) :: eenv)
        (iqrCell wExp expWire mv nA)) (wExp - 0)) venv 0 = _
  simp only [Nat.sub_zero, Nat.zero_add]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc [] dim venv 0 _
    (fun j => stageCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + j)) (fun k => ?_) _
  exact iqr_stage_lower dim wExp expWire mv nA k f venv eenv


/-! ## §2 THE BAND WRITE IS `bandOverW` -/

theorem iqr_writeBits_eq_bandOverW (b n V : Nat) (g : BasisFn) :
    writeBits (strideWires b 1 n) V g = bandOverW g (fun i => b + i) n V := by
  funext w
  by_cases h : ∃ i, i < n ∧ w = b + i
  · obtain ⟨i, hi, rfl⟩ := h
    have h1 : writeBits (strideWires b 1 n) V g (b + i) = Nat.testBit V i := by
      have := writeBits_stride_at b 1 V (by omega) n g i hi
      rw [show b + 1 * i = b + i from by omega] at this
      exact this
    have h2 : bandOverW g (fun i => b + i) n V (b + i) = Nat.testBit V i :=
      FormalRV.QParam.Ex1W.bandOverW_at g (fun i => b + i) V n i hi
        (fun a c _ _ hh => Nat.add_left_cancel hh)
    rw [h1, h2]
  · push_neg at h
    have h1 : writeBits (strideWires b 1 n) V g w = g w :=
      writeBits_stride_off b 1 V n g w (fun i hi => by have := h i hi; omega)
    have h2 : bandOverW g (fun i => b + i) n V w = g w :=
      FormalRV.QParam.Ex1W.bandOverW_off g (fun i => b + i) V n w (fun i hi => h i hi)
    rw [h1, h2]

/-- ★ the THREE-band `assumes` writer, as ONE `bandOverW` over the `p` background. -/
theorem iqr_writeBits_splice (b D wd x z : Nat) (g : BasisFn) (hx : x < 2 ^ D) :
    writeBits (strideWires (b + D) 1 wd) z (writeBits (strideWires b 1 D) x g)
      = bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) := by
  funext w
  by_cases h1 : ∃ i, i < D ∧ w = b + i
  · obtain ⟨i, hi, rfl⟩ := h1
    have hA : writeBits (strideWires (b + D) 1 wd) z
          (writeBits (strideWires b 1 D) x g) (b + i)
        = writeBits (strideWires b 1 D) x g (b + i) :=
      writeBits_stride_off (b + D) 1 z wd _ (b + i) (fun j hj => by omega)
    have hB : writeBits (strideWires b 1 D) x g (b + i) = Nat.testBit x i := by
      have := writeBits_stride_at b 1 x (by omega) D g i hi
      rw [show b + 1 * i = b + i from by omega] at this
      exact this
    have hC : bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) (b + i)
        = Nat.testBit (x + 2 ^ D * z) i :=
      FormalRV.QParam.Ex1W.bandOverW_at g (fun i => b + i) _ (D + wd) i (by omega)
        (fun a c _ _ hh => Nat.add_left_cancel hh)
    rw [hA, hB, hC, tb_lo x z D i hi]
  · by_cases h2 : ∃ j, j < wd ∧ w = b + D + j
    · obtain ⟨j, hj, rfl⟩ := h2
      rw [show b + D + j = b + (D + j) from Nat.add_assoc b D j]
      have hA : writeBits (strideWires (b + D) 1 wd) z
            (writeBits (strideWires b 1 D) x g) (b + (D + j)) = Nat.testBit z j := by
        have := writeBits_stride_at (b + D) 1 z (by omega) wd
          (writeBits (strideWires b 1 D) x g) j hj
        rw [show b + D + 1 * j = b + (D + j) from by omega] at this
        exact this
      have hC : bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) (b + (D + j))
          = Nat.testBit (x + 2 ^ D * z) (D + j) :=
        FormalRV.QParam.Ex1W.bandOverW_at g (fun i => b + i) _ (D + wd) (D + j) (by omega)
          (fun a c _ _ hh => Nat.add_left_cancel hh)
      rw [hA, hC, tb_hi x z D j hx]
    · push_neg at h1 h2
      have hA : writeBits (strideWires (b + D) 1 wd) z
            (writeBits (strideWires b 1 D) x g) w = writeBits (strideWires b 1 D) x g w :=
        writeBits_stride_off (b + D) 1 z wd _ w
          (fun j hj => by have := h2 j hj; omega)
      have hB : writeBits (strideWires b 1 D) x g w = g w :=
        writeBits_stride_off b 1 x D g w (fun i hi => by have := h1 i hi; omega)
      have hC : bandOverW g (fun i => b + i) (D + wd) (x + 2 ^ D * z) w = g w := by
        refine FormalRV.QParam.Ex1W.bandOverW_off g (fun i => b + i) _ (D + wd) w ?_
        intro i hi
        show w ≠ b + i
        by_cases hiD : i < D
        · exact h1 i hiD
        · have h3 := h2 (i - D) (by omega)
          omega
      rw [hA, hB, hC]


/-! ## §3 THE PARTIAL LADDER — stages `D … D+j-1`, over the already-transformed low band -/

noncomputable def iqrPsi (bg : Nat → Bool) (dim base' n' D j x z : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ y ∈ Finset.range (2 ^ j),
    ((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
      • bketOver bg dim base' n' (x + 2 ^ D * y + 2 ^ (D + j) * (z / 2 ^ j))

theorem iqr_revN_zero (z : Nat) : revN 0 z = 0 := rfl

theorem iqr_ladder_acts (dim base' n' D wd x z : Nat) (bg : Nat → Bool)
    (hbn : base' + n' ≤ dim) (hx : x < 2 ^ D) (hfit : D + wd ≤ n') :
    ∀ j, j ≤ wd →
      ascMat (fun t => stageMat dim base' (D + t)) j
          * bketOver bg dim base' n' (x + 2 ^ D * z)
        = iqrPsi bg dim base' n' D j x z := by
  intro j
  induction j with
  | zero =>
      intro _
      rw [ascMat_zero, Matrix.one_mul, iqrPsi]
      simp [iqr_revN_zero, ph_zero]
  | succ j ih =>
      intro hj1
      have hjw : j < wd := by omega
      have hin : D + j < n' := by omega
      have hpp : (2 : Nat) ^ D * 2 ^ j = 2 ^ (D + j) := (pow_add 2 D j).symm
      have hW : z / 2 ^ (j + 1) = (z / 2 ^ j) / 2 := by
        rw [Nat.div_div_eq_div_mul, show (2 : Nat) ^ j * 2 = 2 ^ (j + 1) from by ring]
      have hbit : Nat.testBit (z / 2 ^ j) 0 = Nat.testBit z j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        simp
      rw [ascMat_succ, Matrix.mul_assoc, ih (by omega), iqrPsi, Matrix.mul_sum]
      have hterm : ∀ y ∈ Finset.range (2 ^ j),
          stageMat dim base' (D + j)
              * (((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
                  • bketOver bg dim base' n' (x + 2 ^ D * y + 2 ^ (D + j) * (z / 2 ^ j)))
            = (((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
                  * ((Real.sqrt 2 / 2 : ℂ)
                      * ph (bnat (Nat.testBit z j) * (x + 2 ^ D * y)) (D + j + 1)))
                • bketOver bg dim base' n'
                    (x + 2 ^ D * y + 2 ^ (D + j + 1) * (z / 2 ^ (j + 1)))
              + (((Real.sqrt 2 / 2 : ℂ) ^ j * ph ((x + 2 ^ D * y) * revN j z) (D + j))
                  * ((Real.sqrt 2 / 2 : ℂ)
                      * ph (bnat (Nat.testBit z j) * (x + 2 ^ D * y)) (D + j + 1)
                      * ph (bnat (Nat.testBit z j) * 2 ^ (D + j)) (D + j + 1)))
                • bketOver bg dim base' n'
                    ((2 ^ (D + j) + (x + 2 ^ D * y)) + 2 ^ (D + j + 1) * (z / 2 ^ (j + 1))) := by
        intro y hy
        rw [Finset.mem_range] at hy
        have hA : x + 2 ^ D * y < 2 ^ (D + j) := by
          have h1 : y + 1 ≤ 2 ^ j := by omega
          have h2 : 2 ^ D * (y + 1) ≤ 2 ^ D * 2 ^ j := Nat.mul_le_mul_left _ h1
          have h3 : 2 ^ D * (y + 1) = 2 ^ D * y + 2 ^ D := by ring
          omega
        rw [Matrix.mul_smul,
            stage_step_over dim base' n' (D + j) bg hbn hin (x + 2 ^ D * y) (z / 2 ^ j) hA,
            hbit, hW, smul_add, smul_smul, smul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, iqrPsi,
          show (2 : Nat) ^ (j + 1) = 2 ^ j + 2 ^ j from by ring, Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun y hy => ?_))
        (Finset.sum_congr rfl (fun y hy => ?_))
      · rw [Finset.mem_range] at hy
        congr 1
        rw [← Nat.add_assoc D j 1, revN_succ j z, pow_succ]
        rw [show (x + 2 ^ D * y) * (2 * revN j z + bnat (Nat.testBit z j))
              = 2 * ((x + 2 ^ D * y) * revN j z)
                + bnat (Nat.testBit z j) * (x + 2 ^ D * y) from by ring,
            ph_add, ph_double]
        ring
      · rw [Finset.mem_range] at hy
        have hvec : 2 ^ (D + j) + (x + 2 ^ D * y) = x + 2 ^ D * (2 ^ j + y) := by
          rw [Nat.mul_add, hpp]; omega
        rw [hvec]
        congr 1
        rw [← Nat.add_assoc D j 1, revN_succ j z, pow_succ]
        rw [show (x + 2 ^ D * (2 ^ j + y)) * (2 * revN j z + bnat (Nat.testBit z j))
              = (2 * ((x + 2 ^ D * y) * revN j z)
                  + (bnat (Nat.testBit z j) * (x + 2 ^ D * y)
                     + bnat (Nat.testBit z j) * 2 ^ (D + j)))
                + 2 ^ (D + j + 1) * revN j z from by
              rw [← hpp]; ring,
            ph_shift, ph_add, ph_add, ph_double]
        ring


/-! ## §4 THE MATRIX SIDE, ASSEMBLED -/

noncomputable def iqrMat (dim base' D w : Nat) : Square dim :=
  ascMat (fun t => stageMat dim base' (D + t)) w

theorem c_eval_iqrCom (dim base' D w : Nat) (ρ : DensityMat dim) :
    c_eval (iqrCom dim base' D w) ρ
      = iqrMat dim base' D w * ρ * (iqrMat dim base' D w)ᴴ :=
  c_eval_ascCom (fun t => stageCom dim base' (D + t)) (fun t => stageMat dim base' (D + t))
    (fun k σ => c_eval_stageCom dim base' (D + k) σ) w ρ

theorem iqr_acts (dim base' n' D w x z : Nat) (bg : Nat → Bool)
    (hbn : base' + n' ≤ dim) (hx : x < 2 ^ D) (hz : z < 2 ^ w) (hfit : D + w ≤ n') :
    iqrMat dim base' D w * bketOver bg dim base' n' (x + 2 ^ D * z)
      = ∑ y ∈ Finset.range (2 ^ w),
          ((Real.sqrt 2 / 2 : ℂ) ^ w * ph ((x + 2 ^ D * y) * revN w z) (D + w))
            • bketOver bg dim base' n' (x + 2 ^ D * y) := by
  rw [iqrMat, iqr_ladder_acts dim base' n' D w x z bg hbn hx hfit w (le_refl w), iqrPsi]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Nat.div_eq_of_lt hz]
  simp

/-! ## §5 THE TWO `define` VALUE CHAINS THE BLOCK SPENDS -/


def geRevBody : SExpr :=
  SExpr.sum "i" (.var "n")
    ((SExpr.app "bit" [.var "x", .var "i"]).mul
      ((SExpr.lit 2).pow (((SExpr.var "n").sub (.lit 1)).sub (.var "i"))))

theorem ge_rev_lookup : geDefs.find? (fun p => p.1 == "rev")
    = some ("rev", { params := ["x","n"], body := geRevBody }) := rfl

def geLadderBody : SExpr :=
  (((SExpr.var "m").mul (.var "wExp")).add (.var "i")).sub
    ((((SExpr.var "m").mul (.var "wExp")).fdiv (.var "nA")).mul (.var "nA"))

theorem ge_ladderLen_lookup : geDefs.find? (fun p => p.1 == "ladderLen")
    = some ("ladderLen", { params := ["wExp","nA","m","i"], body := geLadderBody }) := rfl

theorem ge_revBitsN_foldl (w x : Nat) : ∀ k,
    revBitsN k w x = (List.range k).foldl (fun acc j => acc + bitN x j * 2 ^ (w - 1 - j)) 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show revBitsN k w x + bitN x k * 2 ^ (w - 1 - k) = _
      rw [ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ge_rev_value (F : Nat) (c : Ctx) (Z W : SExpr) (z w : Nat)
    (hZ : SExpr.evalF geDefs (F+1) c Z = (z : ℂ))
    (hW : SExpr.evalF geDefs (F+1) c W = (w : ℂ)) :
    SExpr.evalF geDefs (F+2) c (SExpr.app "rev" [Z, W]) = ((revN w z : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F+2) c (SExpr.app "rev" [Z, W])
      = SExpr.evalF geDefs (F+1)
          { c with vars := [("x", SExpr.evalF geDefs (F+1) c Z),
                            ("n", SExpr.evalF geDefs (F+1) c W)] ++ c.vars }
          geRevBody := by
    show SExpr.evalF geDefs ((F+1)+1) c (SExpr.app "rev" [Z, W]) = _
    conv_lhs => rw [SExpr.evalF]
    rw [ge_rev_lookup]
    rfl
  rw [hunf, hZ, hW, geRevBody]
  set c' : Ctx := { c with vars := [("x", ((z : Nat) : ℂ)), ("n", ((w : Nat) : ℂ))] ++ c.vars }
    with hc'
  have hn' : c'.lookupVar "n" = ((w : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hx' : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "x" = ((z : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hn2 : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "n" = ((w : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hi2 : ∀ (k : Nat), (c'.withVar "i" ((k : Nat) : ℂ)).lookupVar "i" = ((k : Nat) : ℂ) := by
    intro k; simp [Ctx.withVar, Ctx.lookupVar]
  rw [valN_sum geDefs (F+1) c' "i" (.var "n") _ w (fun k => bitN z k * 2 ^ (w - 1 - k))
        (valN_var _ _ _ _ _ hn')
        (fun k hk => by
          refine valN_mul _ _ _ _ _ (bitN z k) (2 ^ (w - 1 - k)) ?_ ?_
          · exact bit_value_gen geDefs ge_bit_lookup F (c'.withVar "i" ((k : Nat) : ℂ))
              (.var "x") (.var "i") z k (valN_var _ _ _ _ _ (hx' _))
              (valN_var _ _ _ _ _ (hi2 k))
          · refine valN_pow _ _ _ _ _ 2 (w - 1 - k) (valN_lit _ _ _ _) ?_
            refine valN_sub _ _ _ _ _ (w - 1) k ?_ (valN_var _ _ _ _ _ (hi2 k)) (by omega)
            exact valN_sub _ _ _ _ _ w 1 (valN_var _ _ _ _ _ (hn2 _))
              (valN_lit _ _ _ _) (by omega))]
  rw [revN, ge_revBitsN_foldl]

theorem ge_ladderLen_value (F : Nat) (c : Ctx) (WE NA M : SExpr) (wExp nA mv : Nat)
    (hw : SExpr.evalF geDefs (F+1) c WE = ((wExp : Nat) : ℂ))
    (hn : SExpr.evalF geDefs (F+1) c NA = ((nA : Nat) : ℂ))
    (hm : SExpr.evalF geDefs (F+1) c M = ((mv : Nat) : ℂ))
    (hnA : 0 < nA) :
    SExpr.evalF geDefs (F+2) c (SExpr.app "ladderLen" [WE, NA, M, SExpr.lit 0])
      = ((iqrDepth wExp mv nA : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F+2) c (SExpr.app "ladderLen" [WE, NA, M, SExpr.lit 0])
      = SExpr.evalF geDefs (F+1)
          { c with vars := [("wExp", SExpr.evalF geDefs (F+1) c WE),
                            ("nA", SExpr.evalF geDefs (F+1) c NA),
                            ("m", SExpr.evalF geDefs (F+1) c M),
                            ("i", SExpr.evalF geDefs (F+1) c (SExpr.lit 0))] ++ c.vars }
          geLadderBody := by
    show SExpr.evalF geDefs ((F+1)+1) c (SExpr.app "ladderLen" [WE, NA, M, SExpr.lit 0]) = _
    conv_lhs => rw [SExpr.evalF]
    rw [ge_ladderLen_lookup]
    rfl
  rw [hunf, hw, hn, hm, valN_lit, geLadderBody]
  set c' : Ctx := { c with vars := [("wExp", ((wExp : Nat) : ℂ)), ("nA", ((nA : Nat) : ℂ)),
                                    ("m", ((mv : Nat) : ℂ)), ("i", ((0 : Nat) : ℂ))] ++ c.vars }
    with hc'
  have hvw : c'.lookupVar "wExp" = ((wExp : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hvn : c'.lookupVar "nA" = ((nA : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hvm : c'.lookupVar "m" = ((mv : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hvi : c'.lookupVar "i" = ((0 : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hle : iqrFloor wExp mv nA ≤ mv * wExp + 0 := by have := iqrFloor_le wExp mv nA; omega
  rw [valN_sub geDefs (F+1) c' _ _ (mv * wExp + 0) (iqrFloor wExp mv nA)
        (valN_add _ _ _ _ _ (mv * wExp) 0
          (valN_mul _ _ _ _ _ mv wExp (valN_var _ _ _ _ _ hvm) (valN_var _ _ _ _ _ hvw))
          (valN_var _ _ _ _ _ hvi))
        (valN_mul _ _ _ _ _ (mv * wExp / nA) nA
          (valN_fdiv _ _ _ _ _ (mv * wExp) nA
            (valN_mul _ _ _ _ _ mv wExp (valN_var _ _ _ _ _ hvm) (valN_var _ _ _ _ _ hvw))
            (valN_var _ _ _ _ _ hvn) hnA)
          (valN_var _ _ _ _ _ hvn))
        hle]
  simp only [iqrDepth, iqrFloor, Nat.add_zero]


/-! ## §6 THE PARSE -/

qparmspec_def geIQRReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "gIdealIQFTRead"

def iqrLE : SExpr := (((SExpr.var "m").mul (.var "wExp")).fdiv (.var "nA")).mul (.var "nA")
def iqrLOA : SExpr := SExpr.var "expWire"
def iqrHIA : SExpr := (SExpr.var "expWire").add iqrLE
def iqrHIB : SExpr := (SExpr.var "expWire").add ((SExpr.var "m").mul (.var "wExp"))
def iqrHIC : SExpr := (SExpr.var "expWire").add (((SExpr.var "m").add (.lit 1)).mul (.var "wExp"))
def iqrLAD : SExpr := SExpr.app "ladderLen" [.var "wExp", .var "nA", .var "m", .lit 0]
def iqrVAL : SExpr := (SExpr.var "x").add (((SExpr.lit 2).pow iqrLAD).mul (.var "y"))
def iqrCOEF : SExpr :=
  ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt).mul
    (SExpr.omega (((SExpr.app "rev" [.var "z", .var "wExp"]).mul iqrVAL).neg)
      ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))

def iqrBandA : Band := .range .q iqrLOA iqrHIA
def iqrBandB : Band := .range .q iqrHIA iqrHIB
def iqrBandC : Band := .range .q iqrHIB iqrHIC
def iqrBandBC : Band := .range .q iqrHIA iqrHIC

def iqrPreKet : Ket :=
  .w (((Writer.ketE (.var "p") iqrBandA).tensor (Writer.ketE (.var "x") iqrBandB)).tensor
        (Writer.ketE (.var "z") iqrBandC))

def iqrPostKet : Ket :=
  Ket.sum "y" ((SExpr.lit 2).pow (.var "wExp"))
    (Ket.smul iqrCOEF (.w ((Writer.ketE (.var "p") iqrBandA).tensor (Writer.ketE iqrVAL iqrBandBC))))

theorem iqr_unit : geIQRReq.unit = "gIdealIQFTRead" := rfl

theorem iqr_binders : geIQRReq.binders
    = [("p", some ((SExpr.lit 2).pow iqrLE)), ("x", some ((SExpr.lit 2).pow iqrLAD)),
       ("z", some ((SExpr.lit 2).pow (.var "wExp")))] := rfl

theorem iqr_assumes : geIQRReq.assumes = some { ket := iqrPreKet } := rfl

theorem iqr_ensures : geIQRReq.ensures = some { ket := iqrPostKet } := rfl

theorem iqr_post_not_writer : Assertion.asWriter { ket := iqrPostKet } = none := rfl

theorem iqr_qWidth : geIQRReq.qWidth = some iqrHIC := rfl

/-! ## §7 THE FOUR PARAMETER LOOKUPS, AND WHAT THEY DETERMINE -/

structure IQRParamsAt (cc : Ctx) (wExp expWire mv nA : Nat) : Prop where
  lw : cc.lookupVar "wExp" = ((wExp : Nat) : ℂ)
  le : cc.lookupVar "expWire" = ((expWire : Nat) : ℂ)
  lm : cc.lookupVar "m" = ((mv : Nat) : ℂ)
  ln : cc.lookupVar "nA" = ((nA : Nat) : ℂ)

theorem iqr_lookupVar_withVar_ne (cc : Ctx) (v u : String) (zz : ℂ) (h : (v == u) = false) :
    (cc.withVar v zz).lookupVar u = cc.lookupVar u := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, h]

theorem IQRParamsAt.withVar (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (v : String) (zz : ℂ)
    (h1 : (v == "wExp") = false) (h2 : (v == "expWire") = false)
    (h3 : (v == "m") = false) (h4 : (v == "nA") = false) :
    IQRParamsAt (cc.withVar v zz) wExp expWire mv nA :=
  ⟨by rw [iqr_lookupVar_withVar_ne _ _ _ _ h1]; exact h.lw,
   by rw [iqr_lookupVar_withVar_ne _ _ _ _ h2]; exact h.le,
   by rw [iqr_lookupVar_withVar_ne _ _ _ _ h3]; exact h.lm,
   by rw [iqr_lookupVar_withVar_ne _ _ _ _ h4]; exact h.ln⟩


theorem iqr_eval_LE (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA) :
    SExpr.evalF geDefs Fu cc iqrLE = ((iqrFloor wExp mv nA : Nat) : ℂ) := by
  rw [iqrLE, iqrFloor]
  exact valN_mul _ _ _ _ _ (mv * wExp / nA) nA
    (valN_fdiv _ _ _ _ _ (mv * wExp) nA
      (valN_mul _ _ _ _ _ mv wExp (valN_var _ _ _ _ _ h.lm) (valN_var _ _ _ _ _ h.lw))
      (valN_var _ _ _ _ _ h.ln) hnA)
    (valN_var _ _ _ _ _ h.ln)

theorem iqr_eval_HIA (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA) :
    SExpr.evalF geDefs Fu cc iqrHIA = ((expWire + iqrFloor wExp mv nA : Nat) : ℂ) :=
  valN_add _ _ _ _ _ expWire (iqrFloor wExp mv nA) (valN_var _ _ _ _ _ h.le)
    (iqr_eval_LE Fu cc wExp expWire mv nA h hnA)

theorem iqr_eval_HIB (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) :
    SExpr.evalF geDefs Fu cc iqrHIB = ((expWire + mv * wExp : Nat) : ℂ) :=
  valN_add _ _ _ _ _ expWire (mv * wExp) (valN_var _ _ _ _ _ h.le)
    (valN_mul _ _ _ _ _ mv wExp (valN_var _ _ _ _ _ h.lm) (valN_var _ _ _ _ _ h.lw))

theorem iqr_eval_HIC (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) :
    SExpr.evalF geDefs Fu cc iqrHIC = ((expWire + (mv + 1) * wExp : Nat) : ℂ) :=
  valN_add _ _ _ _ _ expWire ((mv + 1) * wExp) (valN_var _ _ _ _ _ h.le)
    (valN_mul _ _ _ _ _ (mv + 1) wExp
      (valN_add _ _ _ _ _ mv 1 (valN_var _ _ _ _ _ h.lm) (valN_lit _ _ _ _))
      (valN_var _ _ _ _ _ h.lw))

theorem iqr_eval_LAD (F : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA) :
    SExpr.evalF geDefs (F + 2) cc iqrLAD = ((iqrDepth wExp mv nA : Nat) : ℂ) :=
  ge_ladderLen_value F cc _ _ _ wExp nA mv
    (valN_var _ _ _ _ _ h.lw) (valN_var _ _ _ _ _ h.ln) (valN_var _ _ _ _ _ h.lm) hnA


/-! ## §8 THE FOUR BANDS' WIRES -/

theorem iqr_wires_bandA (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA) :
    Band.wires geDefs Fu cc iqrBandA = strideWires expWire 1 (iqrFloor wExp mv nA) := by
  rw [iqrBandA, wires_range_q geDefs Fu cc iqrLOA iqrHIA expWire (expWire + iqrFloor wExp mv nA)
        (valN_var _ _ _ _ _ h.le) (iqr_eval_HIA Fu cc wExp expWire mv nA h hnA)]
  congr 1
  omega

theorem iqr_wires_bandB (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA) :
    Band.wires geDefs Fu cc iqrBandB
      = strideWires (expWire + iqrFloor wExp mv nA) 1 (iqrDepth wExp mv nA) := by
  have hle : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have hdd : iqrDepth wExp mv nA = mv * wExp - iqrFloor wExp mv nA := rfl
  rw [iqrBandB, wires_range_q geDefs Fu cc iqrHIA iqrHIB (expWire + iqrFloor wExp mv nA)
        (expWire + mv * wExp) (iqr_eval_HIA Fu cc wExp expWire mv nA h hnA)
        (iqr_eval_HIB Fu cc wExp expWire mv nA h)]
  congr 1
  omega

theorem iqr_wires_bandC (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) :
    Band.wires geDefs Fu cc iqrBandC
      = strideWires (expWire + iqrFloor wExp mv nA + iqrDepth wExp mv nA) 1 wExp := by
  have hle : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have hdd : iqrDepth wExp mv nA = mv * wExp - iqrFloor wExp mv nA := rfl
  have hmw : (mv + 1) * wExp = mv * wExp + wExp := by ring
  rw [iqrBandC, wires_range_q geDefs Fu cc iqrHIB iqrHIC (expWire + mv * wExp)
        (expWire + (mv + 1) * wExp) (iqr_eval_HIB Fu cc wExp expWire mv nA h)
        (iqr_eval_HIC Fu cc wExp expWire mv nA h)]
  congr 1
  · omega
  · omega

theorem iqr_wires_bandBC (Fu : Nat) (cc : Ctx) (wExp expWire mv nA : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA) :
    Band.wires geDefs Fu cc iqrBandBC
      = strideWires (expWire + iqrFloor wExp mv nA) 1 (iqrDepth wExp mv nA + wExp) := by
  have hle : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have hdd : iqrDepth wExp mv nA = mv * wExp - iqrFloor wExp mv nA := rfl
  have hmw : (mv + 1) * wExp = mv * wExp + wExp := by ring
  rw [iqrBandBC, wires_range_q geDefs Fu cc iqrHIA iqrHIC (expWire + iqrFloor wExp mv nA)
        (expWire + (mv + 1) * wExp) (iqr_eval_HIA Fu cc wExp expWire mv nA h hnA)
        (iqr_eval_HIC Fu cc wExp expWire mv nA h)]
  congr 1
  omega


/-! ## §9 THE `ensures` COEFFICIENT -/

theorem iqr_eval_COEF (F : Nat) (cc : Ctx) (wExp expWire mv nA xv zv y : Nat)
    (h : IQRParamsAt cc wExp expWire mv nA) (hnA : 0 < nA)
    (hx : cc.lookupVar "x" = ((xv : Nat) : ℂ))
    (hz : cc.lookupVar "z" = ((zv : Nat) : ℂ))
    (hy : cc.lookupVar "y" = ((y : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 2) cc iqrCOEF
      = (Real.sqrt 2 / 2 : ℂ) ^ wExp
        * ph ((xv + 2 ^ iqrDepth wExp mv nA * y) * revN wExp zv) (iqrDepth wExp mv nA + wExp) := by
  have hLAD := iqr_eval_LAD F cc wExp expWire mv nA h hnA
  have hVAL : SExpr.evalF geDefs (F + 2) cc iqrVAL
      = ((xv + 2 ^ iqrDepth wExp mv nA * y : Nat) : ℂ) :=
    valN_add _ _ _ _ _ xv (2 ^ iqrDepth wExp mv nA * y) (valN_var _ _ _ _ _ hx)
      (valN_mul _ _ _ _ _ (2 ^ iqrDepth wExp mv nA) y
        (valN_pow _ _ _ _ _ 2 (iqrDepth wExp mv nA) (valN_lit _ _ _ _) hLAD)
        (valN_var _ _ _ _ _ hy))
  have hREV : SExpr.evalF geDefs (F + 2) cc (SExpr.app "rev" [.var "z", .var "wExp"])
      = ((revN wExp zv : Nat) : ℂ) :=
    ge_rev_value F cc _ _ zv wExp (valN_var _ _ _ _ _ hz) (valN_var _ _ _ _ _ h.lw)
  have hPW : SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (.var "wExp"))
      = ((2 ^ wExp : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 wExp (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.lw)
  have hN2 : SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp")))
      = ((2 ^ (iqrDepth wExp mv nA + wExp) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 (iqrDepth wExp mv nA + wExp) (valN_lit _ _ _ _)
      (valN_add _ _ _ _ _ (iqrDepth wExp mv nA) wExp hLAD (valN_var _ _ _ _ _ h.lw))
  have hA : SExpr.evalF geDefs (F + 2) cc
        ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt)
      = (Real.sqrt 2 / 2 : ℂ) ^ wExp := by
    have hre : (((2 ^ wExp : Nat) : ℂ)).re = (2 : ℝ) ^ wExp := by
      rw [Complex.natCast_re]; push_cast; ring
    have hsq : SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (.var "wExp")).sqrt
        = ((Real.sqrt ((2 : ℝ) ^ wExp) : ℝ) : ℂ) := by
      conv_lhs => rw [SExpr.evalF]
      rw [hPW, hre]
    rw [show SExpr.evalF geDefs (F + 2) cc
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt)
          = SExpr.evalF geDefs (F + 2) cc (SExpr.lit 1)
            / SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (.var "wExp")).sqrt from by
        conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow]
    norm_num
  have hK : SExpr.evalF geDefs (F + 2) cc
        (((SExpr.app "rev" [.var "z", .var "wExp"]).mul iqrVAL).neg)
      = -(((revN wExp zv * (xv + 2 ^ iqrDepth wExp mv nA * y) : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    exact valN_mul _ _ _ _ _ (revN wExp zv) (xv + 2 ^ iqrDepth wExp mv nA * y) hREV hVAL
  have hne : ((2 ^ (iqrDepth wExp mv nA + wExp) : Nat) : ℂ) ≠ 0 := by
    have hpos : (0 : Nat) < 2 ^ (iqrDepth wExp mv nA + wExp) := Nat.two_pow_pos _
    exact Nat.cast_ne_zero.mpr (by omega)
  have hB : SExpr.evalF geDefs (F + 2) cc
        (SExpr.omega (((SExpr.app "rev" [.var "z", .var "wExp"]).mul iqrVAL).neg)
          ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))
      = ph ((xv + 2 ^ iqrDepth wExp mv nA * y) * revN wExp zv) (iqrDepth wExp mv nA + wExp) := by
    rw [show SExpr.evalF geDefs (F + 2) cc
            (SExpr.omega (((SExpr.app "rev" [.var "z", .var "wExp"]).mul iqrVAL).neg)
              ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))
          = (if SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))) = 0
             then 1
             else Complex.exp (2 * (Real.pi : ℂ) * Complex.I
                * SExpr.evalF geDefs (F + 2) cc
                    (((SExpr.app "rev" [.var "z", .var "wExp"]).mul iqrVAL).neg)
                / SExpr.evalF geDefs (F + 2) cc
                    ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))) from by
        conv_lhs => rw [SExpr.evalF]]
    rw [hN2, hK, if_neg hne, ph]
    congr 1
    push_cast
    ring
  rw [show SExpr.evalF geDefs (F + 2) cc iqrCOEF
        = SExpr.evalF geDefs (F + 2) cc
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt)
          * SExpr.evalF geDefs (F + 2) cc
            (SExpr.omega (((SExpr.app "rev" [.var "z", .var "wExp"]).mul iqrVAL).neg)
              ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp")))) from by
      conv_lhs => rw [iqrCOEF, SExpr.evalF]]
  rw [hA, hB]


/-! ## §10 THE ROW -/

theorem iqr_lookupVar_withVar_self (cc : Ctx) (v : String) (zz : ℂ) :
    (cc.withVar v zz).lookupVar v = zz := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-- The parsed input and output vectors are related by the circuit's linear action.
This retains the phase information needed when composing calls on superpositions. -/
theorem gIdealIQFTRead_vector_action (F dim wExp expWire mv nA : Nat) (c : Ctx)
    (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA)
    (hdim : expWire + (mv + 1) * wExp ≤ dim) :
    underBinders geDefs (F + 2) geIQRReq.binders c (fun cc =>
      iqrMat dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp
          * Ket.toVec geDefs (F + 2) cc dim iqrPreKet
        = Ket.toVec geDefs (F + 2) cc dim iqrPostKet) := by
  have hle : iqrFloor wExp mv nA ≤ mv * wExp := iqrFloor_le wExp mv nA
  have hdd : iqrDepth wExp mv nA = mv * wExp - iqrFloor wExp mv nA := rfl
  have hmw : (mv + 1) * wExp = mv * wExp + wExp := by ring
  have hbn : (expWire + iqrFloor wExp mv nA) + (iqrDepth wExp mv nA + wExp) ≤ dim := by omega
  rw [iqr_binders]
  intro pv hpv xv hxv zv hzv
  have hP1 : IQRParamsAt (c.withVar "p" ((pv : Nat) : ℂ)) wExp expWire mv nA :=
    IQRParamsAt.withVar c wExp expWire mv nA h "p" _ (by decide) (by decide) (by decide) (by decide)
  have hP2 : IQRParamsAt ((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ))
      wExp expWire mv nA :=
    IQRParamsAt.withVar _ wExp expWire mv nA hP1 "x" _
      (by decide) (by decide) (by decide) (by decide)
  have hP3 : IQRParamsAt (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
      ((zv : Nat) : ℂ)) wExp expWire mv nA :=
    IQRParamsAt.withVar _ wExp expWire mv nA hP2 "z" _
      (by decide) (by decide) (by decide) (by decide)
  have hP4 : ∀ y : Nat, IQRParamsAt ((((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x"
      ((xv : Nat) : ℂ)).withVar "z" ((zv : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ))
      wExp expWire mv nA := fun y =>
    IQRParamsAt.withVar _ wExp expWire mv nA hP3 "y" _
      (by decide) (by decide) (by decide) (by decide)
  have hpB : pv < 2 ^ iqrFloor wExp mv nA := by
    rwa [valN_toN (valN_pow geDefs (F + 2) c _ _ 2 (iqrFloor wExp mv nA) (valN_lit _ _ _ _)
      (iqr_eval_LE (F + 2) c wExp expWire mv nA h hnA))] at hpv
  have hxB : xv < 2 ^ iqrDepth wExp mv nA := by
    rwa [valN_toN (valN_pow geDefs (F + 2) _ _ _ 2 (iqrDepth wExp mv nA) (valN_lit _ _ _ _)
      (iqr_eval_LAD F _ wExp expWire mv nA hP1 hnA))] at hxv
  have hzB : zv < 2 ^ wExp := by
    rwa [valN_toN (valN_pow geDefs (F + 2) _ _ _ 2 wExp (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hP2.lw))] at hzv
  have hzc3 : (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
      ((zv : Nat) : ℂ)).lookupVar "z" = ((zv : Nat) : ℂ) := iqr_lookupVar_withVar_self _ _ _
  have hxc3 : (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
      ((zv : Nat) : ℂ)).lookupVar "x" = ((xv : Nat) : ℂ) := by
    rw [iqr_lookupVar_withVar_ne _ "z" "x" _ (by decide)]; exact iqr_lookupVar_withVar_self _ _ _
  have hpc3 : (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
      ((zv : Nat) : ℂ)).lookupVar "p" = ((pv : Nat) : ℂ) := by
    rw [iqr_lookupVar_withVar_ne _ "z" "p" _ (by decide),
        iqr_lookupVar_withVar_ne _ "x" "p" _ (by decide)]
    exact iqr_lookupVar_withVar_self _ _ _
  have hpre : Ket.toVec geDefs (F + 2)
        (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
          ((zv : Nat) : ℂ)) dim iqrPreKet
      = bketOver (writeBits (strideWires expWire 1 (iqrFloor wExp mv nA)) pv (fun _ => false))
          dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + wExp)
          (xv + 2 ^ iqrDepth wExp mv nA * zv) := by
    rw [iqrPreKet, toVec_of_isBasis geDefs (F + 2) _ dim _ rfl, bketOver]
    congr 1
    show writeBits (Band.wires geDefs (F + 2) _ iqrBandC)
          (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "z")))
          (writeBits (Band.wires geDefs (F + 2) _ iqrBandB)
            (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "x")))
            (writeBits (Band.wires geDefs (F + 2) _ iqrBandA)
              (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "p"))) (fun _ => false))) = _
    rw [iqr_wires_bandA _ _ wExp expWire mv nA hP3 hnA, iqr_wires_bandB _ _ wExp expWire mv nA hP3 hnA,
        iqr_wires_bandC _ _ wExp expWire mv nA hP3,
        valN_toN (valN_var _ _ _ _ _ hpc3), valN_toN (valN_var _ _ _ _ _ hxc3),
        valN_toN (valN_var _ _ _ _ _ hzc3)]
    exact iqr_writeBits_splice (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp xv zv _ hxB
  have hbr : ∀ y : Nat, Ket.toVec geDefs (F + 2)
        ((((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
          ((zv : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ)) dim
        (Ket.smul iqrCOEF (.w ((Writer.ketE (.var "p") iqrBandA).tensor (Writer.ketE iqrVAL iqrBandBC))))
      = ((Real.sqrt 2 / 2 : ℂ) ^ wExp
          * ph ((xv + 2 ^ iqrDepth wExp mv nA * y) * revN wExp zv) (iqrDepth wExp mv nA + wExp))
        • bketOver (writeBits (strideWires expWire 1 (iqrFloor wExp mv nA)) pv (fun _ => false))
            dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + wExp)
            (xv + 2 ^ iqrDepth wExp mv nA * y) := by
    intro y
    have hx4 : ((((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
        ((zv : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ)).lookupVar "x" = ((xv : Nat) : ℂ) := by
      rw [iqr_lookupVar_withVar_ne _ "y" "x" _ (by decide)]; exact hxc3
    have hz4 : ((((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
        ((zv : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ)).lookupVar "z" = ((zv : Nat) : ℂ) := by
      rw [iqr_lookupVar_withVar_ne _ "y" "z" _ (by decide)]; exact hzc3
    have hp4 : ((((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
        ((zv : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ)).lookupVar "p" = ((pv : Nat) : ℂ) := by
      rw [iqr_lookupVar_withVar_ne _ "y" "p" _ (by decide)]; exact hpc3
    have hy4 : ((((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
        ((zv : Nat) : ℂ)).withVar "y" ((y : Nat) : ℂ)).lookupVar "y" = ((y : Nat) : ℂ) :=
      iqr_lookupVar_withVar_self _ _ _
    have hval4 : toN (SExpr.evalF geDefs (F + 2) _ iqrVAL) = xv + 2 ^ iqrDepth wExp mv nA * y :=
      valN_toN (valN_add _ _ _ _ _ xv (2 ^ iqrDepth wExp mv nA * y) (valN_var _ _ _ _ _ hx4)
        (valN_mul _ _ _ _ _ (2 ^ iqrDepth wExp mv nA) y
          (valN_pow _ _ _ _ _ 2 (iqrDepth wExp mv nA) (valN_lit _ _ _ _)
            (iqr_eval_LAD F _ wExp expWire mv nA (hP4 y) hnA))
          (valN_var _ _ _ _ _ hy4)))
    rw [toVec_smul,
        iqr_eval_COEF F _ wExp expWire mv nA xv zv y (hP4 y) hnA hx4 hz4 hy4,
        toVec_of_isBasis geDefs (F + 2) _ dim _ rfl, bketOver]
    congr 2
    show writeBits (Band.wires geDefs (F + 2) _ iqrBandBC)
          (toN (SExpr.evalF geDefs (F + 2) _ iqrVAL))
          (writeBits (Band.wires geDefs (F + 2) _ iqrBandA)
            (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "p"))) (fun _ => false)) = _
    rw [iqr_wires_bandA _ _ wExp expWire mv nA (hP4 y) hnA,
        iqr_wires_bandBC _ _ wExp expWire mv nA (hP4 y) hnA,
        valN_toN (valN_var _ _ _ _ _ hp4), hval4]
    exact iqr_writeBits_eq_bandOverW (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + wExp)
      (xv + 2 ^ iqrDepth wExp mv nA * y) _
  have hbnd : toN (SExpr.evalF geDefs (F + 2)
        (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
          ((zv : Nat) : ℂ)) ((SExpr.lit 2).pow (SExpr.var "wExp"))) = 2 ^ wExp :=
    valN_toN (valN_pow _ _ _ _ _ 2 wExp (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hP3.lw))
  have hpost : Ket.toVec geDefs (F + 2)
        (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x" ((xv : Nat) : ℂ)).withVar "z"
          ((zv : Nat) : ℂ)) dim iqrPostKet
      = ∑ y ∈ Finset.range (2 ^ wExp),
          ((Real.sqrt 2 / 2 : ℂ) ^ wExp
            * ph ((xv + 2 ^ iqrDepth wExp mv nA * y) * revN wExp zv) (iqrDepth wExp mv nA + wExp))
          • bketOver (writeBits (strideWires expWire 1 (iqrFloor wExp mv nA)) pv (fun _ => false))
              dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + wExp)
              (xv + 2 ^ iqrDepth wExp mv nA * y) := by
    rw [iqrPostKet, toVec_sum, hbnd]
    simp [hbr, finset_range_sum_eq_list, map_flatMap_singleton]
  show iqrMat dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp
        * Ket.toVec geDefs (F + 2) (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x"
            ((xv : Nat) : ℂ)).withVar "z" ((zv : Nat) : ℂ)) dim iqrPreKet
      = Ket.toVec geDefs (F + 2) (((c.withVar "p" ((pv : Nat) : ℂ)).withVar "x"
            ((xv : Nat) : ℂ)).withVar "z" ((zv : Nat) : ℂ)) dim iqrPostKet
  rw [hpre, hpost]
  exact iqr_acts dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA + wExp) (iqrDepth wExp mv nA) wExp
    xv zv _ hbn hxB hzB (le_refl _)

theorem gIdealIQFTRead_correct (F dim wExp expWire mv nA : Nat) (c : Ctx)
    (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA)
    (hdim : expWire + (mv + 1) * wExp ≤ dim) :
    specTriple geIQRReq geDefs (F + 2) c dim
      (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) := by
  exact specTriple_of_conjugation geIQRReq geDefs (F + 2) c dim _
    (iqrMat dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp)
    (c_eval_iqrCom dim _ _ _) iqrPreKet iqrPostKet iqr_assumes iqr_ensures iqr_post_not_writer
    (gIdealIQFTRead_vector_action F dim wExp expWire mv nA c h hnA hdim)

/-! ## §11 THE TWO HALVES MEET, AND THE ANTI-VACUITY WITNESSES -/

/-- ★★★★★★ the `Com` the row is about IS what the parsed call lowers to. -/
theorem gIdealIQFTRead_spec_is_about_the_parsed_call
    (F dim wExp expWire mv nA f : Nat) (c : Ctx) (eenv venv : VarEnv)
    (h : IQRParamsAt c wExp expWire mv nA) (hnA : 0 < nA)
    (hdim : expWire + (mv + 1) * wExp ≤ dim) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom [] dim
          (elabAt geGadgets [] (f + 6) eenv
            (Circ.call "gIdealIQFTRead" [.lit wExp, .lit expWire, .lit mv, .lit nA] MapExpr.idM))
          venv 0 = some C
      ∧ specTriple geIQRReq geDefs (F + 2) c dim C :=
  ⟨_, iqr_lower dim wExp expWire mv nA f venv eenv _ _ _ _ MapExpr.idM rfl rfl rfl rfl rfl,
   gIdealIQFTRead_correct F dim wExp expWire mv nA c h hnA hdim⟩

/-- ★★ …at the LIBRARY context — `ctxOf` of the block's own parse, so the four lookups are not
    a hand-built `Ctx` chosen to make the row go through. -/
theorem gIdealIQFTRead_meets_its_spec (F dim wExp expWire mv nA : Nat)
    (hnA : 0 < nA) (hdim : expWire + (mv + 1) * wExp ≤ dim) :
    specTriple geIQRReq geDefs (F + 2)
      (ctxOf geIQRReq dim [("wExp", wExp), ("expWire", expWire), ("m", mv), ("nA", nA)]) dim
      (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) :=
  gIdealIQFTRead_correct F dim wExp expWire mv nA _
    ⟨by simp [ctxOf, natEnv, Ctx.lookupVar], by simp [ctxOf, natEnv, Ctx.lookupVar],
     by simp [ctxOf, natEnv, Ctx.lookupVar], by simp [ctxOf, natEnv, Ctx.lookupVar]⟩ hnA hdim

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `wExp = 1`, `expWire = 0`, `m = 1`, `nA = 2`, `dim = 2`:
    the floor is `1*1 // 2 * 2 = 0`, so `D = 1` and the stage really runs ONE controlled rotation
    and ONE Hadamard — not a zero-trip loop. -/
theorem gIdealIQFTRead_is_satisfiable :
    ∃ C : BaseCom 2,
      Circ.toBaseCom [] 2
          (elabAt geGadgets [] 6 []
            (Circ.call "gIdealIQFTRead"
              [.lit 1, .lit 0, .lit 1, .lit 2] MapExpr.idM)) [] 0 = some C
      ∧ specTriple geIQRReq geDefs 2
          (ctxOf geIQRReq 2 [("wExp", 1), ("expWire", 0), ("m", 1), ("nA", 2)]) 2 C := by
  refine ⟨_, iqr_lower 2 1 0 1 2 0 [] [] (.lit 1) (.lit 0) (.lit 1) (.lit 2)
    MapExpr.idM rfl rfl rfl rfl rfl, ?_⟩
  exact gIdealIQFTRead_meets_its_spec 0 2 1 0 1 2 (by norm_num) (by norm_num)

/-- ⚠ …and the circuit at that point is NOT the identity: the row is about a real gadget. -/
theorem iqrCom_witness_is_not_skip : iqrCom 2 0 1 1 ≠ Com.cskip := by
  intro hcon
  exact absurd hcon (by simp [iqrCom, ascCom, stageCom])

/-- ⚠⚠ **THE `requires` COLUMN IS INHABITED** — the band bound is a guarded conjunct and the
    guard is dischargeable, at the same point the row is witnessed at. -/
theorem geIQRReq_requires_is_inhabited :
    geIQRReq.pre geDefs 8 (ctxOf geIQRReq 2 [("wExp", 1), ("expWire", 0), ("m", 1), ("nA", 2)]) := by
  intro p _ x _ z _
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [ctxOf, natEnv, SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar,
          toI, toN]


/-! ## §12 THE `resource` COLUMN

⚠ The three cost `define`s (`tIdealRead`, `cliffIdealRead`, `rotIdealRead`) and the elaborated
call's `Circ.cost?` are `Resource/Loops.lean`'s work; all that happens here is that the SAME parsed
block whose `ensures` §10 proved is the one whose `resource` line is checked. -/

open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (idealReadCost gIdealIQFTRead_elab_cost tIdealRead_value cliffIdealRead_value rotIdealRead_value)

/-- ★ the block's `resource` line, PINNED against the parse.

⚠⚠ FIVE keys, and `qubits` is NOT among them.  An unbacked `qubits:` key would make
`resourceIsFullyMeant` — hence `specSat` — FALSE for this unit, so its absence is load-bearing and
this `rfl` is what keeps it absent. -/
theorem geIQRReq_resource_is_the_parse :
    geIQRReq.resource =
      [ (ResKey.toffoli, SExpr.lit 0)
      , (ResKey.t, SExpr.app "tIdealRead" [.var "wExp", .var "nA", .var "m"])
      , (ResKey.clifford, SExpr.app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"])
      , (ResKey.rot, SExpr.app "rotIdealRead" [.var "wExp", .var "nA", .var "m"])
      , (ResKey.meas, SExpr.lit 0) ] := rfl

/-- the library context — `ctxOf` of the block's OWN parse, not a hand-built `Ctx`. -/
noncomputable def geIQRCtx (dim wExp expWire mv nA : Nat) : Ctx :=
  ctxOf geIQRReq dim [("wExp", wExp), ("expWire", expWire), ("m", mv), ("nA", nA)]

theorem geIQRCtx_vars (dim wExp expWire mv nA : Nat) :
    (geIQRCtx dim wExp expWire mv nA).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((wExp : ℕ) : ℂ)), ("expWire", ((expWire : ℕ) : ℂ)),
       ("m", ((mv : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ))] := rfl

/-- ★★★★★★ **`gIdealIQFTRead`'s `resource` COLUMN HOLDS** — the three `define`s are exactly the
three components of `idealReadCost`, which is what the elaborated call prices to. -/
theorem gIdealIQFTRead_R_count_parsed (dim wExp expWire mv nA : Nat) :
    specCostOK geIQRReq geDefs 64 (geIQRCtx dim wExp expWire mv nA)
      (idealReadCost wExp nA mv) := by
  have lw : ∀ f, SExpr.evalF geDefs f (geIQRCtx dim wExp expWire mv nA) (.var "wExp")
      = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geIQRCtx_vars]
  have ln : ∀ f, SExpr.evalF geDefs f (geIQRCtx dim wExp expWire mv nA) (.var "nA")
      = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geIQRCtx_vars]
  have lm : ∀ f, SExpr.evalF geDefs f (geIQRCtx dim wExp expWire mv nA) (.var "m")
      = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geIQRCtx_vars]
  intro key val hmem
  rw [geIQRReq_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := (idealReadCost wExp nA mv).t)
      (tIdealRead_value 61 _ _ _ _ wExp nA mv lw ln lm)
  · exact toI_of_natCast_eq (m := (idealReadCost wExp nA mv).cliff)
      (cliffIdealRead_value 61 _ _ _ _ wExp nA mv lw ln lm)
  · exact toI_of_natCast_eq (m := (idealReadCost wExp nA mv).rot)
      (rotIdealRead_value 61 _ _ _ _ wExp nA mv lw ln lm)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

/-- ★★★★★★ **THE COLUMN, WELDED TO THE ELABORATED CALL.**  ⚠ The `∃` inside `SpecCost` is what
makes this say something: `Circ.cost?` is `none` on any surviving `.call`, so the `some` says NO
`.call` survived the elaboration. -/
theorem gIdealIQFTRead_R_count_parsed_holds (dim wExp expWire mv nA : Nat)
    (env : VarEnv) (off : Nat) (wExpE expWireE mE nAE : GExpr) (mp : MapExpr)
    (hmp : mp.isId = true)
    (hw : wExpE.eval env [] = wExp) (hmv : mE.eval env [] = mv)
    (hn : nAE.eval env [] = nA) :
    SpecCost env []
      (elabAt geGadgets [] (off + 6) env
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp))
      geIQRReq geDefs 64 (geIQRCtx dim wExp expWire mv nA) :=
  Meaning.SpecCost.intro
    (gIdealIQFTRead_elab_cost env env off wExpE expWireE mE nAE mp hmp wExp nA mv hw hmv hn)
    (gIdealIQFTRead_R_count_parsed dim wExp expWire mv nA)

/-- ⚠⚠ ANTI-VACUITY — the column at a point where every one of the three keys is NON-ZERO.
`wExp = 4, nA = 4, m = 1`: `L(i) = 4 + i − 4 = i`, so `t = 2·3 = 6`, `rot = 2·(0+0+1+2) = 6`,
`cliff = 4 + 2·(0+1+2+3) = 16`. -/
theorem gIdealIQFTRead_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 6) []
        (Circ.call "gIdealIQFTRead" [.lit 4, .lit 0, .lit 1, .lit 4] MapExpr.idM))
      geIQRReq geDefs 64 (geIQRCtx 64 4 0 1 4) :=
  gIdealIQFTRead_R_count_parsed_holds 64 4 0 1 4 [] 0
    (.lit 4) (.lit 0) (.lit 1) (.lit 4) MapExpr.idM rfl rfl rfl rfl

/-- ⚠ …and the numbers really are non-zero. -/
theorem gIdealIQFTRead_circuit_costs :
    Circ.cost? [] []
      (elabAt geGadgets [] 12 []
        (Circ.call "gIdealIQFTRead" [.lit 4, .lit 0, .lit 1, .lit 4] MapExpr.idM))
      = some { t := 6, cliff := 16, rot := 6 } := rfl

end FormalRV.Audit.GidneyEkera2021.SemanticProof

/-! ## THE GATE — every theorem in this file, axiom-checked. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrFloor_le
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_body_subst
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_rung_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_stage_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_writeBits_eq_bandOverW
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_writeBits_splice
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_revN_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_ladder_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.c_eval_iqrCom
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_rev_lookup
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_ladderLen_lookup
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_revBitsN_foldl
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_rev_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_ladderLen_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_unit
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_binders
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_assumes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_ensures
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_post_not_writer
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_qWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_lookupVar_withVar_ne
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.IQRParamsAt.withVar
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_eval_LE
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_eval_HIA
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_eval_HIB
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_eval_HIC
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_eval_LAD
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_wires_bandA
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_wires_bandB
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_wires_bandC
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_wires_bandBC
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_eval_COEF
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_lookupVar_withVar_self
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_correct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_vector_action
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_spec_is_about_the_parsed_call
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_meets_its_spec
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_is_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrCom_witness_is_not_skip
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQRReq_requires_is_inhabited
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQRReq_resource_is_the_parse
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQRCtx_vars
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_R_count_parsed
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_R_count_parsed_holds
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_column_is_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_circuit_costs
