import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
import FormalRV.Verifier.ProofGate

/-!
# The `hpres` hypothesis of `SpecTriple.seqWriter` is not vacuous

`QParamCompose` proves `seqWriter_hpres_is_satisfiable` (the empty circuit preserves every band);
this module proves the other half, `seqWriter_hpres_has_teeth`: a circuit that flips the band's own
wire (`X 0`
on `dim = 1`, writer `zeroWriter` = `|0⟩_q[0,1)`, state `|0⟩⟨0|`) fails the hypothesis. Together the two
bracket `hpres` from both sides. The proof needs no matrix evaluation: `bandProj_mul_f_to_vec` (a
band projector keeps a basis state or annihilates it) does the work at the operator level. The
module also proves `satisfiesWriter_tensor` and `satisfiesWriter_tensor_of_both`: two satisfied
writers give a satisfied tensor writer, for any two writers and without a commutation hypothesis.

## Use

`SpecTriple.seqWriter` is the composition rule for rows whose `ensures` is a writer, since
`seqBlind` cannot carry one. The top blocks `gidney2025`, `ge2021Ideal` and `cainxu2026` have an
`ensures` that is a `⊗` of `|0⟩` bands, and §2 reduces such a writer to its bands.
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

/-- **`hpres` can fail.** A circuit that flips the band's own wire does not preserve the band: the
state `|0⟩⟨0|` leaves the stabiliser of `|0⟩`. `seqWriter_hpres_is_satisfiable` gives a circuit that
satisfies the hypothesis. -/
theorem seqWriter_hpres_has_teeth :
    ∃ (de : DefEnv) (fuel : Nat) (c : Ctx) (w : Writer) (C2 : BaseCom 1) (σ : DensityMat 1),
      satisfiesWriter de fuel c 1 w σ
      ∧ ¬ satisfiesWriter de fuel c 1 w (c_eval C2 σ) := by
  classical
  refine ⟨[], 0, default, zeroWriter, Com.embedU (BaseUCom.X 0),
    pureOf 1 (fun _ => false), ?_, ?_⟩
  · -- |0><0| is stabilised by the |0> band
    refine satisfiesWriter_of_support [] 0 default 1 zeroWriter _ (outer_conjTranspose _) ?_
    refine writer_proj_support [] 0 default 1 zeroWriter rfl (fun _ => false) ?_
    intro p hp
    simp only [zeroWriter, writerCells, oneBand_wires, List.zipIdx, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by omega, rfl⟩
  · -- … and X on that wire takes it out of the stabiliser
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
      -- `pureOf` is declared twice (`Corpus/Rail` and `CircTwoRailBridge`); they are the same
      --   term (`f_to_vec * (f_to_vec)ᴴ`), so the trace lemma applies by defeq.
      have h1 : Matrix.trace (pureOf 1 f1) = 1 :=
        FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf 1 f1
      rw [hz] at h1
      simp at h1
    intro hsat
    exact hne (hsat.symm.trans hkill)

#verify_clean FormalRV.Audit.CompositionTeeth.seqWriter_hpres_has_teeth
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.seqWriter_hpres_is_satisfiable

/-! ## §2. Two satisfied writers give a satisfied tensor writer.

The top blocks `gidney2025`, `ge2021Ideal` and `cainxu2026` have an `ensures` that is a `⊗` of `|0⟩`
bands, and this lemma goes from "each band is stabilised" to "the tensor writer is satisfied", for
any two writers.

No commutation hypothesis is needed: `(P₁P₂) ρ (P₁P₂)ᴴ` peels from the inside out, so `P₂` is used
first and `P₁` second, each on a state it already stabilises. -/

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

/-- `satisfiesWriter_tensor` with its two premises as implications. The converse, that a satisfied
tensor writer satisfies each factor, needs commuting projectors and is not proved here. -/
theorem satisfiesWriter_tensor_of_both (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (w1 w2 : Writer) (ρ : DensityMat dim) :
    satisfiesWriter de fuel c dim w1 ρ → satisfiesWriter de fuel c dim w2 ρ →
    satisfiesWriter de fuel c dim (Writer.tensor w1 w2) ρ :=
  satisfiesWriter_tensor de fuel c dim w1 w2 ρ

#verify_clean FormalRV.Audit.CompositionTeeth.satisfiesWriter_tensor

end FormalRV.Audit.CompositionTeeth
