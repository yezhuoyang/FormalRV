import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
import FormalRV.Verifier.ProofGate

/-!
# The `hpres` hypothesis of `SpecTriple.seqWriter` is not vacuous

`QParamCompose` proves `seqWriter_hpres_is_satisfiable` (the empty circuit preserves every band); this
module proves the other half, `seqWriter_hpres_has_teeth`: a circuit that flips the band's own wire (`X 0`
on `dim = 1`, writer `zeroWriter` = `|0⟩_q[0,1)`, state `|0⟩⟨0|`) fails the hypothesis. Together the two
bracket `hpres` from both sides. The proof needs no matrix evaluation: `bandProj_mul_f_to_vec` (a band
projector keeps a basis state or annihilates it) does the work at the operator level. The module also
proves `satisfiesWriter_tensor` and `satisfiesWriter_tensor_of_both`: two satisfied writers give a
satisfied tensor writer, for any two writers and without a commutation hypothesis.

## Why it matters

`SpecTriple.seqWriter` is the composition rule the composite cleanliness rows use, since `seqBlind`
cannot carry a writer `ensures`. If every circuit satisfied `hpres`, every row proved through this rule
would be worth nothing. The cleanliness composites whose `ensures` is a `⊗` of all-`|0⟩` bands
(`gidney2025`, `ge2021Ideal`, `cainxu2026`, `gApproxModexp`, `gOnePrime`, `gModExpIdealLoaded`,
`gMultiplyAddRwLoaded`) each need the tensor split of §2.
-/

namespace FormalRV.Audit.CompositionTeeth

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisBandProj (bandProj_mul_f_to_vec)
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-- the one-wire band `q[0,1)`. -/
def oneBand : Band := Band.range Space.q (SExpr.lit 0) (SExpr.lit 1)

/-- the writer `|0⟩_q[0,1)`. -/
def zeroWriter : Writer := Writer.ketConst false oneBand

theorem oneBand_wires (c : Ctx) : oneBand.wires [] 0 c = [0] := by
  simp [oneBand, Band.wires, SExpr.evalF, toN, toI]

theorem zeroWriter_proj (c : Ctx) :
    Writer.proj [] 0 c 1 zeroWriter = bandProj 1 [0] (fun _ => false) := by
  simp [zeroWriter, Writer.proj, oneBand_wires]

/-- **`hpres` HAS TEETH.**  A circuit that flips the band's own wire does NOT preserve
the band: the `|0⟩`-stabilised state `|0⟩⟨0|` leaves the stabiliser.  With
`seqWriter_hpres_is_satisfiable` upstream, the hypothesis is bracketed from BOTH sides — it is
neither vacuous nor unusable, which is what makes `SpecTriple.seqWriter` a real rule. -/
theorem seqWriter_hpres_has_teeth :
    ∃ (de : DefEnv) (fuel : Nat) (c : Ctx) (w : Writer) (C2 : BaseCom 1) (σ : DensityMat 1),
      satisfiesWriter de fuel c 1 w σ
      ∧ ¬ satisfiesWriter de fuel c 1 w (c_eval C2 σ) := by
  classical
  refine ⟨[], 0, default, zeroWriter, Com.embedU (BaseUCom.X 0),
    pureOf 1 (fun _ => false), ?_, ?_⟩
  · -- |0><0| IS stabilised by the |0> band
    refine satisfiesWriter_of_support [] 0 default 1 zeroWriter _ (outer_conjTranspose _) ?_
    refine writer_proj_support [] 0 default 1 zeroWriter rfl (fun _ => false) ?_
    intro p hp
    simp only [zeroWriter, writerCells, oneBand_wires, List.zipIdx, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by omega, rfl⟩
  · -- … and X on that wire takes it OUT of the stabiliser
    rw [c_eval_x_pure 1 0 (by omega) (fun _ => false)]
    set f1 := update (fun _ => false) 0 (!(false)) with hf1
    have hf1zero : f1 0 = true := by simp [hf1]
    have hkill : Writer.proj [] 0 default 1 zeroWriter * pureOf 1 f1
        * (Writer.proj [] 0 default 1 zeroWriter)ᴴ = 0 := by
      have hmul : bandProj 1 [0] (fun _ => false) * f_to_vec 1 f1 = 0 := by
        rw [bandProj_mul_f_to_vec 1 [0] (fun _ => false) f1
          (by intro w hw; simp at hw; omega)]
        refine ite_eq_right ?_
        intro hall
        have h0 := hall (0, 0) (by simp [List.zipIdx])
        simp [hf1zero] at h0
      rw [zeroWriter_proj, show pureOf 1 f1 = f_to_vec 1 f1 * (f_to_vec 1 f1)ᴴ from rfl,
        ← Matrix.mul_assoc, hmul, Matrix.zero_mul, Matrix.zero_mul]
    have hne : pureOf 1 f1 ≠ 0 := by
      intro hz
      -- `pureOf` is declared TWICE (`Corpus/Rail` and `CircTwoRailBridge`); they are the SAME
      --   term (`f_to_vec * (f_to_vec)ᴴ`), so the shipped trace lemma transports by defeq.
      have h1 : Matrix.trace (pureOf 1 f1) = 1 :=
        FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf 1 f1
      rw [hz] at h1
      simp at h1
    intro hsat
    exact hne (hsat.symm.trans hkill)

#verify_clean FormalRV.Audit.CompositionTeeth.seqWriter_hpres_has_teeth
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.seqWriter_hpres_is_satisfiable

/-! ## §2.  The split every composite-cleanliness row needs.

Seven of the remaining open rows are CLEANLINESS composites whose `ensures` is a `⊗` of all-`|0⟩`
bands (`gidney2025`, `ge2021Ideal`, `cainxu2026`, `gApproxModexp`, `gOnePrime`,
`gModExpIdealLoaded`, `gMultiplyAddRwLoaded`).  Every one of them has to turn "each band is
stabilised" into "the tensor writer is satisfied".  The tree had this only for the special
`ketConst b ⊗ ketConst !b` shape (`satisfiesWriter_wire_collision_forces_zero` in `FormalRV/QParamSpec/Basis/Rail/BasisRule.lean`); here it is for ANY two writers.

No commutation hypothesis is needed, and that is the point — `(P₁P₂) ρ (P₁P₂)ᴴ` peels from the
inside out, so `P₂` is used first and `P₁` second, each on a state it already stabilises. -/

theorem satisfiesWriter_tensor (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w1 w2 : Writer) (ρ : DensityMat dim)
    (h1 : satisfiesWriter de fuel c dim w1 ρ)
    (h2 : satisfiesWriter de fuel c dim w2 ρ) :
    satisfiesWriter de fuel c dim (Writer.tensor w1 w2) ρ := by
  show (Writer.proj de fuel c dim w1 * Writer.proj de fuel c dim w2) * ρ
      * (Writer.proj de fuel c dim w1 * Writer.proj de fuel c dim w2)ᴴ = ρ
  rw [Matrix.conjTranspose_mul]
  calc (Writer.proj de fuel c dim w1 * Writer.proj de fuel c dim w2) * ρ
          * ((Writer.proj de fuel c dim w2)ᴴ * (Writer.proj de fuel c dim w1)ᴴ)
      = Writer.proj de fuel c dim w1
          * (Writer.proj de fuel c dim w2 * ρ * (Writer.proj de fuel c dim w2)ᴴ)
          * (Writer.proj de fuel c dim w1)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Writer.proj de fuel c dim w1 * ρ * (Writer.proj de fuel c dim w1)ᴴ := by rw [h2]
    _ = ρ := h1

/-- …and it is an IFF in the direction lanes also use: a tensor writer's stabiliser is contained
in each factor's, provided the factors' projectors commute — which they do whenever the bands are
disjoint.  Stated as the forward split only, because that is the half the composite rows need and
the converse would carry a commutation hypothesis this file has no use for. -/
theorem satisfiesWriter_tensor_of_both (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w1 w2 : Writer) (ρ : DensityMat dim) :
    satisfiesWriter de fuel c dim w1 ρ → satisfiesWriter de fuel c dim w2 ρ →
    satisfiesWriter de fuel c dim (Writer.tensor w1 w2) ρ :=
  satisfiesWriter_tensor de fuel c dim w1 w2 ρ

#verify_clean FormalRV.Audit.CompositionTeeth.satisfiesWriter_tensor


end FormalRV.Audit.CompositionTeeth
