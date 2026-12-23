import FormalRV.Compile.Passes.Link.Program
import FormalRV.Examples.DJ.GroundEndpoint

/-!
# DJ at a parameter point: the instrument's branches mean the source

`GroundEndpoint` proves that `DJ.qppm` on disk, read as a channel, means `DJ.prog` at
`n = 2, a = 1`.  The second compiler reads the same file as an instrument, a list of branches with
the records beside them.  `dj_branches_mean_source` joins the two: on every input whose wires
outside the three data qubits are `|0⟩`, the instrument runs without error, and the sum of its
branches agrees with the source on every observable on the data and the program's records.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.DJ.LinkedMeanings

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.Descent.Passes FormalRV.Compile FormalRV.Compile.Passes.Link
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.Junk (CleanOn)
open GroundEndpoint
open scoped ComplexOrder

/-- Three data qubits, two records, 18 resource sites from wire 5, 54 measurement records from wire
23, the parity workspace at 77; the instrument has the three data wires and 21 more, the size of the
`LogicalAncilla` family that `DJ.qec` declares. -/
abbrev layout : Layout := ⟨78, 24, 3, 5, 5, 23, 77⟩

theorem layout_ok : layout.OK := by constructor <;> decide

theorem gadgets_shift : djArtifact.gadgets.all (fun g ↦ shiftClean g.body) = true := by
  decide +kernel

theorem body_shift : shiftClean djArtifact.prog = true := by decide +kernel

/-- The walk accepts the unrolled artifact. -/
theorem walked :
    ((inst djArtifact.gadgets ae 50 env djArtifact.prog).bind
      fun G ↦ link layout {} 0 (QParamPPMAST.seqAll G)).isSome = true := by
  decide +kernel

/-- **The branches of `DJ.qppm` mean `DJ.prog` at `n = 2, a = 1`, exactly on the data.** -/
theorem dj_branches_mean_source :
    ∃ Cs : BaseCom 78, GAt djGadgets ae 78 env 0 djSource Cs ∧
      ∀ ρ : DensityMat 78, ρ.PosSemidef → CleanStart layout ρ → ∀ fuel, 50 ≤ fuel →
        ∃ S, eval (CanonicalPreparation.sourceLeaf 3 24) djArtifact.gadgets fuel
            { env := env, aenv := ae } djArtifact.prog (input layout ρ) = .ok S ∧
          ∀ O : Square 78, DObs 5 O →
            Matrix.trace (O * c_eval Cs ρ) = Matrix.trace (O * (placed layout S : DensityMat 78)) := by
  obtain ⟨actual, Cs, hC, hsrc, hcap⟩ := dj_artifact_means_source
  obtain ⟨st', h⟩ := Option.isSome_iff_exists.mp walked
  obtain ⟨G, hG, hlink⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨Cs, hsrc, fun ρ hρ hclean fuel hf ↦ ?_⟩
  obtain ⟨S, hS, hO⟩ := groundDenote_branches (L := layout) layout_ok
    (fun g hg ↦ List.all_eq_true.mp gadgets_shift g hg) body_shift hG hlink hC hclean hf
  refine ⟨S, hS, fun O hD ↦ ?_⟩
  have hpool : CleanOn 78 (FormalRV.QParamSpecPPM.RegionComposition.pool 77 23 (23 + 54)) ρ := by
    intro w hw
    rcases (FormalRV.QParamSpecPPM.RegionComposition.mem_pool _ _ _ _).mp hw with rfl | ⟨h1, h2⟩
    · exact hclean _ (by decide) (by decide)
    · exact hclean _ (by change 3 ≤ w; omega) (by change w < 78; omega)
  have hle := hcap.lowering ρ hpool hρ O hD
  rw [zero_mul] at hle
  have heq := norm_le_zero_iff.mp hle
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at heq
  exact heq.symm.trans (hO O hD)

#verify_clean dj_branches_mean_source

end FormalRV.Examples.DJ.LinkedMeanings
