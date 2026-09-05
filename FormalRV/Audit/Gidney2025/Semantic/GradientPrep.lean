/-
  FormalRV.Audit.Gidney2025.Semantic.GradientPrep — `gGradientPrep`, the phase-gradient state.

      gadget gGradientPrep[q: gradBase + 3*g](g, gradBase):
        for 0 ≤ i < g:  H(gradBase + 3*i + 1)
        for 0 ≤ i < g:  Rz(gradBase + 3*i + 1, g - i - 1)

      ensures  {{ Σ k < 2^g . (1/sqrt(2^g)) * ω(-k, 2^g) * |k⟩_q[gradBase+1, … : 3) }}

  ★ Hadamards make the uniform superposition; the `Rz` layer stamps each `|k⟩` with `ω(-k, 2^g)`.

  ⚠⚠ **THIS IS A DIFFERENT PHASE ARM FROM `specTriple_of_phase_eigen`.**  That one is for a GLOBAL
  phase — every basis state picks up the same factor, so the state is an eigenvector.  Here the
  factor DEPENDS ON `k`, so there is no eigenvalue to name and the row must go term by term.
  `Corpus.PhaseBandBasis` is that arm; this file is its first instantiation.

  ⚠ THE ANGLE'S EXPONENT COUNTS DOWN (`g - i - 1`), which is what gives wire `i` weight `2^i`:
  `2^(g-i-1) · 2^(i+1) = 2^g`.  That identity needs `i < g` — at `i ≥ g` the `Nat` subtraction
  saturates and the weight would be wrong, which is why `gradAngle_eq` carries the bound.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.SemanticProof
import FormalRV.Audit.Gidney2025.HoarePrepLoops
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Basis.PhaseBandBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPhaseBand
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def gGradReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gGradientPrep"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gGradReq_is_a_full_triple :
    (gGradReq.assumes.isSome && gGradReq.ensures.isSome) = true := rfl

/-! ## §1 THE BAND AND THE COEFFICIENT, AS PARSED -/

def gpLo : SExpr := (SExpr.var "gradBase").add (.lit 1)
def gpHi : SExpr := ((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))).add (.lit 1)
def gpBand : Band := .strided .q gpLo gpHi (.lit 3)
def gpNorm : SExpr := (SExpr.lit 1).div (((SExpr.lit 2).pow (.var "g")).sqrt)
def gpOmega : SExpr := SExpr.omega ((SExpr.var "k").neg) ((SExpr.lit 2).pow (.var "g"))

theorem gp_binders : gGradReq.binders = [] := rfl

theorem gp_assumes : gGradReq.assumes = some { ket := .w (.ketConst false gpBand) } := rfl

theorem gp_ensures : gGradReq.ensures
    = some { ket := (Ket.sum "k" ((SExpr.lit 2).pow (.var "g"))
        (.smul gpNorm (.smul gpOmega (.w (.ketE (.var "k") gpBand))))) } := rfl

/-! ## §2 THE LOWERING -/

/-- the wire family: `gradBase + 1 + 3*i`, which is the `.prog`'s `gradBase + 3*i + 1`. -/
def gpWire (gradBase : Nat) (i : Nat) : Nat := gradBase + 1 + 3 * i

noncomputable def gpCom (dim gradBase g : Nat) : BaseCom dim :=
  Com.useq (FormalRV.QParam.Ex1W.hBandComW dim (gpWire gradBase) g)
    (rzCom dim (gpWire gradBase) (gradAngle g) g)

set_option maxHeartbeats 2000000 in
theorem gGradientPrep_lower (dim gradBase g F : Nat) (env : List (String × Nat)) :
    (elabAt gGadgets [] (F + 4) (("g", g) :: ("gradBase", gradBase) :: env)
        (Circ.call "gGradientPrep" [.lit g, .lit gradBase] MapExpr.idM)).toBaseCom [] dim
        (("g", g) :: ("gradBase", gradBase) :: env) 0
      = some (gpCom dim gradBase g) := by
  set env' : List (String × Nat) := ("g", g) :: ("gradBase", gradBase) :: env with henv
  have h : elabAt gGadgets [] (F + 4) env'
      (Circ.call "gGradientPrep" [.lit g, .lit gradBase] MapExpr.idM)
    = Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun i => elabAt gGadgets [] (F + 1) (("i", 0 + i) :: env')
            (Circ.H (GExpr.add
              (GExpr.add (GExpr.var "gradBase") (GExpr.mul (GExpr.lit 3) (GExpr.var "i")))
              (GExpr.lit 1))))
          (g - 0))
        (FormalRV.QParam.unrollAsc
          (fun i => elabAt gGadgets [] (F + 1) (("i", 0 + i) :: env')
            (Circ.Rz
              (GExpr.add
                (GExpr.add (GExpr.var "gradBase") (GExpr.mul (GExpr.lit 3) (GExpr.var "i")))
                (GExpr.lit 1))
              (GExpr.sub (GExpr.sub (GExpr.var "g") (GExpr.var "i")) (GExpr.lit 1))))
          (g - 0)) := rfl
  rw [h, Nat.sub_zero, gpCom]
  refine toBaseCom_seq [] env' 0 _ _ _ _ ?_ ?_
  · refine toBaseCom_unrollAsc_HW env' (gpWire gradBase) _ (fun k => ?_) g
    show some (Com.embedU (BaseUCom.H (0 + (gradBase + 3 * (0 + k) + 1))))
       = some (Com.embedU (BaseUCom.H (gpWire gradBase k)))
    rw [gpWire, show 0 + (gradBase + 3 * (0 + k) + 1) = gradBase + 1 + 3 * k from by omega]
  · refine toBaseCom_unrollAsc_Rz env' (gpWire gradBase) (gradAngle g) _ (fun k => ?_) g
    show some (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (g - (0 + k) - 1)))
        (0 + (gradBase + 3 * (0 + k) + 1))))
       = some (Com.embedU (BaseUCom.Rz (gradAngle g k) (gpWire gradBase k)))
    rw [gradAngle, gpWire,
      show 0 + (gradBase + 3 * (0 + k) + 1) = gradBase + 1 + 3 * k from by omega,
      show g - (0 + k) - 1 = g - k - 1 from by omega]

/-! ## §3 THE ROW -/

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`70_Gidney2025`'s `gGradientPrep` MEETS ITS SPEC** — the gradient register ends in
`Σ_k 2^(-g/2) · ω(-k, 2^g) |k⟩`.

⚠ `hfit` IS PER-WIRE, and that is the block's own `requires` (`∀ k < g . gradBase + 3*k + 1 < dim`).
The band is at STRIDE THREE, so its top wire is `gradBase + 1 + 3*(g-1)`, not `gradBase + 1 + 3*g`;
reading the bound as an interval would assume more than the artifact gives. -/
theorem gGradientPrep_correct (F : Nat) (c : Ctx) (dim gradBase g : Nat)
    (hLo : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) gpLo = ((gradBase + 1 : Nat) : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) gpHi
        = ((gradBase + 1 + 3 * g : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) (SExpr.lit 3) = ((3 : Nat) : ℂ))
    (hNv : toN (SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "g"))) = 2 ^ g)
    (hS : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) gpNorm
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ g) : ℂ)))
    (hOm : ∀ j : Nat, SExpr.evalF gDefs F (c.withVar "k" ((j : Nat) : ℂ)) gpOmega
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(j : ℂ)) / ((2 : ℂ) ^ g)))
    (hKv : ∀ j : Nat, toN (SExpr.evalF gDefs F (c.withVar "k" ((j : Nat) : ℂ))
        (SExpr.var "k")) = j)
    (hfit : ∀ i, i < g → gradBase + 3 * i + 1 < dim) :
    specTriple gGradReq gDefs F c dim (gpCom dim gradBase g) := by
  have hfitW : ∀ i, i < g → gpWire gradBase i < dim := by
    intro i hi; rw [gpWire]; have := hfit i hi; omega
  have hinj : ∀ a b, a < g → b < g → gpWire gradBase a = gpWire gradBase b → a = b := by
    intro a b _ _ h
    rw [gpWire, gpWire] at h
    omega
  have hwires : ∀ z : ℂ, Band.wires gDefs F (c.withVar "k" z) gpBand
      = strideWires (gradBase + 1) 3 g := by
    intro z
    rw [gpBand, wires_strided_q gDefs F _ _ _ _ (gradBase + 1) (gradBase + 1 + 3 * g) 3
      (hLo z) (hHi z) (hSt z) (by omega),
      show gradBase + 1 + 3 * g - (gradBase + 1) + 3 - 1 = 3 * g + 3 - 1 from by omega,
      stride_cells g 3 (by omega)]
  have hband : ∀ j : Nat, writeBits (strideWires (gradBase + 1) 3 g) j (fun _ => false)
      = FormalRV.QParam.Ex1W.bandAssignW (gpWire gradBase) g j := by
    intro j
    rw [writeBits_stride_base (gradBase + 1) 3 g j (by omega)]
    rfl
  refine specTriple_of_conjugation gGradReq gDefs F c dim _
    (rzMat dim (gpWire gradBase) (gradAngle g) g
      * FormalRV.QParam.Ex1W.bandMatW dim (gpWire gradBase) g) ?_ _ _ gp_assumes gp_ensures
    rfl ?_
  · intro ρ
    exact HoarePrepLoops.hband_rotations dim (gpWire gradBase) (gradAngle g) g ρ _ rfl
  · rw [gp_binders]
    have hpre : Ket.toVec gDefs F c dim (.w (.ketConst false gpBand))
        = f_to_vec dim (fun _ => false) := by
      rw [toVec_of_isBasis _ _ _ _ _ rfl]
      congr 1
      simp only [basisOf]
      exact foldl_setAt_false_eq _ _ (fun _ => rfl)
    -- ★ each term of the superposition picks up its own phase
    have hterm : ∀ x ∈ Finset.range (2 ^ g),
        rzMat dim (gpWire gradBase) (gradAngle g) g
            * f_to_vec dim (FormalRV.QParam.Ex1W.bandAssignW (gpWire gradBase) g x)
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(x : ℂ)) / ((2 : ℂ) ^ g))
              • f_to_vec dim (FormalRV.QParam.Ex1W.bandAssignW (gpWire gradBase) g x) := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [rzMat_on_basis dim (gpWire gradBase) (gradAngle g) g hfitW _,
        rzPhase_bandAssignW (gpWire gradBase) (gradAngle g) g x hinj, gradPhase_eq g x hx]
    -- ★ the `ensures`, as the same scaled sum
    have hrhs : Ket.toVec gDefs F c dim
        (.sum "k" ((SExpr.lit 2).pow (.var "g"))
          (.smul gpNorm (.smul gpOmega (.w (.ketE (.var "k") gpBand)))))
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ g) : ℂ)) • ∑ x ∈ Finset.range (2 ^ g),
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(x : ℂ)) / ((2 : ℂ) ^ g))
              • f_to_vec dim (FormalRV.QParam.Ex1W.bandAssignW (gpWire gradBase) g x)) := by
      rw [toVec_sum, hNv]
      have hbr : ∀ j : Nat,
          Ket.toVec gDefs F (c.withVar "k" ((j : Nat) : ℂ)) dim
              (.smul gpNorm (.smul gpOmega (.w (.ketE (.var "k") gpBand))))
            = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ g) : ℂ))
              • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(j : ℂ)) / ((2 : ℂ) ^ g))
                • f_to_vec dim (FormalRV.QParam.Ex1W.bandAssignW (gpWire gradBase) g j)) := by
        intro j
        rw [toVec_smul, hS, toVec_smul, hOm j, toVec_of_isBasis _ _ _ _ _ rfl]
        congr 3
        simp only [basisOf, hwires, hKv j]
        exact hband j
      simp [hbr, List.smul_sum, finset_range_sum_eq_list, map_flatMap_singleton,
        Function.comp_def]
    show rzMat dim (gpWire gradBase) (gradAngle g) g
        * FormalRV.QParam.Ex1W.bandMatW dim (gpWire gradBase) g * Ket.toVec gDefs F c dim _
      = Ket.toVec gDefs F c dim _
    rw [hpre, hrhs, Matrix.mul_assoc,
      FormalRV.QParam.Ex1W.bandMatW_on_zeros_norm dim (gpWire gradBase) g hfitW hinj,
      FormalRV.QParam.Ex1W.uniformBandW, Matrix.mul_smul, Matrix.mul_sum,
      Finset.sum_congr rfl hterm]


/-- Actual source lowering, the two Hoare loops, and the parsed prepared-input row meet here. -/
theorem gGradientPrep_prepared_parsedCall (F : Nat) (c : Ctx) (dim gradBase g : Nat)
    (hLo : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) gpLo = ((gradBase + 1 : Nat) : ℂ))
    (hHi : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) gpHi
        = ((gradBase + 1 + 3 * g : Nat) : ℂ))
    (hSt : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) (SExpr.lit 3) = ((3 : Nat) : ℂ))
    (hNv : toN (SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "g"))) = 2 ^ g)
    (hS : ∀ z : ℂ, SExpr.evalF gDefs F (c.withVar "k" z) gpNorm
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ g) : ℂ)))
    (hOm : ∀ j : Nat, SExpr.evalF gDefs F (c.withVar "k" ((j : Nat) : ℂ)) gpOmega
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(j : ℂ)) / ((2 : ℂ) ^ g)))
    (hKv : ∀ j : Nat, toN (SExpr.evalF gDefs F (c.withVar "k" ((j : Nat) : ℂ))
        (SExpr.var "k")) = j)
    (hfit : ∀ i, i < g → gradBase + 3 * i + 1 < dim)
    (G : Nat) (env : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 4) (("g", g) :: ("gradBase", gradBase) :: env)
        (Circ.call "gGradientPrep" [.lit g, .lit gradBase] MapExpr.idM)).toBaseCom [] dim
        (("g", g) :: ("gradBase", gradBase) :: env) 0 = some C ∧
      FormalRV.QParamSpec.Hoare.PreparedAt gGradReq gDefs F c dim C :=
  ⟨_, gGradientPrep_lower dim gradBase g G env,
    (FormalRV.QParamSpec.Hoare.preparedAt_iff_runPost gGradReq gDefs F c dim _ rfl).mpr
      (gGradientPrep_correct F c dim gradBase g hLo hHi hSt hNv hS hOm hKv hfit)⟩

end FormalRV.Audit.Gidney2025.SemanticProof
