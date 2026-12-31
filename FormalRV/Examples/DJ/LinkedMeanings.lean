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

namespace FormalRV.Examples.DJ.LinkedMeanings

open FormalRV.Core FormalRV.Core.BaseCom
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

theorem shift_clean :
    (shiftClean djArtifact.prog && djArtifact.gadgets.all fun g ↦ shiftClean g.body) = true := by
  decide +kernel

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
            Matrix.trace (O * c_eval Cs ρ) =
            Matrix.trace (O * (placed layout S : DensityMat 78)) :=
  ChannelMeans.branches (lw := 24) (dc := 3) (D := 5) (b := 18) (r := 54) dj_artifact_means_source
    layout_ok shift_clean walked

#verify_clean dj_branches_mean_source

end FormalRV.Examples.DJ.LinkedMeanings
