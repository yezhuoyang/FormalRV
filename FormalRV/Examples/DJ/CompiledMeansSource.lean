import FormalRV.Compile.Passes.Certify.CertifyDistinctOne
import FormalRV.Compile.Passes.Link.Contract
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.SurfaceCodeReceipt
import FormalRV.Examples.DJ.LinkedMeanings
import FormalRV.Examples.DJ.Proof
import FormalRV.QParamPPM.Quarter.QuarterRotPin

/-!
# DJ at a parameter point: the `.qec` file on disk means the `.prog` file on disk

Three files, two compilers, one statement, at `n = 2, a = 1`:

* `DJ.prog → DJ.qppm`: `GroundEndpoint.dj_artifact_means_source`, by the first compiler's rules;
* the two readings of `DJ.qppm`: `LinkedMeanings.dj_branches_mean_source`;
* `DJ.qppm → DJ.qec`: `compile_sound_certified`, with `validateProgram` accepting the pair of files
  (`valid`) and the certificate of the [[9,1,3]] surface code that `DJ.qec` declares.

The three files enter in the same way: Lean's readers parse them when the module is elaborated
(`prog_def`, `qppm_file_def`, `artifact_qec_def`), and the theorems are about the resulting trees.

`dj_qec_means_source`: run on the encoding of an input whose wires outside the three data qubits are
`|0⟩`, the printed `.qec` program ends without error in branches that simulate logical branches, and
the sum of these agrees with the source on every observable on the data and the program's records.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.DJ.CompiledMeansSource

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Descent.Passes FormalRV.QParamSpecPPM
open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.CompilerArtifactTests.SurfaceCodeReceipt (code receipt)
open GroundEndpoint LinkedMeanings
open scoped ComplexOrder

artifact_string_def qecText from "FormalRV/Examples/DJ/DJ.qec"
artifact_qec_def target := ArtifactRead.target qecText

/-- `DJ.qec` declares the certified surface code. -/
theorem djQec_code : target.codes = [CompilerArtifactTests.SurfaceCodeReceipt.code] := by
  decide +kernel

/-- Three rounds of syndrome extraction per surgery. -/
def π : Protocol :=
  ⟨code.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩

/-- The printed `.qec` file is the layout rules' output for the printed `.qppm` file. -/
theorem valid : validateProgram "LogicData" π code.stabs.length code.k djArtifact.gadgets
    djArtifact.prog target.gadgets target.body = true := by
  decide +kernel

theorem fuel_enough : programFuel "LogicData" π code.stabs.length code.k djArtifact.gadgets
    djArtifact.prog env ae ≤ 50 := by
  decide +kernel

theorem operands : operandsB (code.k * 3) (code.k * (3 + 21)) code.k "LogicData" djArtifact.gadgets
    djArtifact.prog env ae 50 π.eligible = true := by
  decide +kernel

/-- Every operator and delivery of the printed program lies on the 24 blocks, by the syntactic test. -/
theorem obligations : qokB (codeLogicalB code (code.n * (3 + 21)) (famPlacement code.n 3))
    (encDeliverB (code.k * (3 + 21)) (code.k * 3) code.k) target.gadgets 50
    (qenv { env := env, aenv := ae, base := 0 }) target.body = true :=
  qokB_of_distinct (fam := "LogicData") (by decide) receipt.checked (by decide +kernel)

/-- `DJ.qec` run against its declared code, on 24 blocks: three data, 21 logical ancilla. -/
noncomputable abbrev M : Model (Fin (2 ^ (code.n * (3 + 21)))) :=
  codeModel code (code.n * (3 + 21)) (famPlacement code.n 3)
    (encDeliver (BlockRegister.certificate receipt.block (3 + 21)).matrix (code.k * 3) code.k)

noncomputable def E : Encoding M "LogicData" (code.k * 3) (code.k * (3 + 21)) code.k :=
  multiBlock receipt 3 21 "LogicData"

/-- **`DJ.qec` means `DJ.prog` at `n = 2, a = 1`, exactly on the data and the records.** -/
theorem dj_qec_means_source :
    ∃ Cs : BaseCom 78, GAt djGadgets ae 78 env 0 djSource Cs ∧
      ∀ ρ : DensityMat 78, ρ.PosSemidef → Link.CleanStart layout ρ → ∀ r y : Nat → Bool,
        ∃ Γ' S T,
          run M target.gadgets 50 (qenv { env := env, aenv := ae, base := 0 }) target.body
              ⟨encoded E (Link.input layout ρ).quantum, r, y, .idle, fun _ _ ↦ false⟩ = .ok T ∧
          Sim E (qenv { env := env, aenv := ae, base := 0 }) Γ' S T ∧
          ∀ O : Square 78, DObs 5 O →
            Matrix.trace (O * c_eval Cs ρ) = Matrix.trace (O * (Link.placed layout S : DensityMat 78)) := by
  obtain ⟨Cs, hsrc, h⟩ := dj_branches_mean_source
  refine ⟨Cs, hsrc, fun ρ hρ hclean r y ↦ ?_⟩
  obtain ⟨S, hS, hO⟩ := h ρ hρ hclean 50 le_rfl
  obtain ⟨Γ', S', T, hS', hT, hsim⟩ := compile_sound_certified receipt (by decide) 3 21 (by decide)
    (π := π) (by decide) valid 50 env ae fuel_enough operands obligations
    (Link.input layout ρ).quantum (fun _ _ ↦ false) r y
  rw [show (dataWiring (code.k * 3) (code.k * (3 + 21))).view (Link.input layout ρ).quantum =
    (Link.input layout ρ).quantum from Link.dataWiring_input (L := layout) ρ] at hS'
  have : S' = S := Except.ok.inj (hS'.symm.trans hS)
  subst this
  exact ⟨Γ', S', T, hT, hsim, hO⟩

#verify_clean dj_qec_means_source

/-! ## The contract line `Pr[ c[0,n) = a ] = 1` at the compiled program -/

open Matrix
open FormalRV.QParamSpec.Basis (minusAt)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb bandProj bandReadsProb_of_support)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)

/-- The records after the run: `c[0,2)`, on wires 3 and 4, holds `a = 1`. -/
def answered : Nat → Bool :=
  Spec.recBandAssign (Spec.bandAssign 1 (fun _ ↦ false) 2) 3 2

theorem same_source : djSource = djProgC ∧ GroundEndpoint.djGadgets = DJ.djGadgets := by
  constructor <;> rfl

theorem ground64 : FormalRV.QParam.isGround
    (FormalRV.QParam.elabAt GroundEndpoint.djGadgets ae 64 env djSource) = true := by
  qppm_kernel_rfl

/-- On `|0…0⟩` the source ends with `|−⟩` on the target and `a` in the records. -/
theorem source_answers {Cs : BaseCom 78}
    (h : GAt GroundEndpoint.djGadgets ae 78 env 0 djSource Cs) :
    c_eval Cs (pureOf 78 fun _ ↦ false) = minusAt 78 2 answered * (minusAt 78 2 answered)ᴴ := by
  obtain ⟨f, hf⟩ := h
  have h1 := hf (f + 64) (by omega) env
  rw [FormalRV.QParam.elab_ge_of_ground GroundEndpoint.djGadgets ae 64 djSource env ground64
    (f + 64) (by omega)] at h1
  exact djC_channel 78 env (by decide) (by decide) (by decide) Cs h1

theorem pure_clean : Link.CleanStart layout (pureOf 78 fun _ ↦ false) := fun w _ hw ↦
  FormalRV.QParamPPM.QuarterRotPin.suppAt_f_to_vec_outer 78 w hw fun _ ↦ false

/-- **`DJ.qec` records the mask with probability 1**: run on the encoding of `|0…0⟩` at `n = 2`,
`a = 1`, its branches simulate branches in which `c[0,2)` reads `a` with probability 1. -/
theorem dj_qec_records_mask (r y : Nat → Bool) :
    ∃ Γ' S T,
      run M target.gadgets 50 (qenv { env := env, aenv := ae, base := 0 }) target.body
          ⟨encoded E (Link.input layout (pureOf 78 fun _ ↦ false)).quantum, r, y, .idle,
            fun _ _ ↦ false⟩ = .ok T ∧
      Sim E (qenv { env := env, aenv := ae, base := 0 }) Γ' S T ∧
      bandReadsProb 78 [3, 4] 1 (Link.placed layout S : DensityMat 78) = 1 := by
  obtain ⟨Cs, hsrc, h⟩ := dj_qec_means_source
  obtain ⟨Γ', S, T, hT, hsim, hO⟩ := h (pureOf 78 fun _ ↦ false)
    (Matrix.posSemidef_self_mul_conjTranspose _) pure_clean r y
  refine ⟨Γ', S, T, hT, hsim, ?_⟩
  have hD : DObs 5 (bandProj 78 [3, 4] fun j ↦ Nat.testBit 1 j) :=
    dObs_bandProj _ _ (by simp) (by decide)
  have key := hO _ hD
  rw [source_answers hsrc] at key
  have hsupp : bandProj 78 [3, 4] (fun j ↦ Nat.testBit 1 j) * minusAt 78 2 answered =
      minusAt 78 2 answered := by
    have e3 := Spec.proj_minusAt_eq 78 3 2 (by decide) (by decide) answered
    have e4 := Spec.proj_minusAt_eq 78 4 2 (by decide) (by decide) answered
    rw [show answered 3 = true by decide] at e3
    rw [show answered 4 = false by decide] at e4
    simp only [bandProj, List.zipIdx, List.foldl, Matrix.one_mul, Matrix.mul_assoc]
    rw [show Nat.testBit 1 (0 + 1) = false by decide, show Nat.testBit 1 0 = true by decide, e4, e3]
  have hr := bandReadsProb_of_support 78 [3, 4] 1 (minusAt 78 2 answered * (minusAt 78 2 answered)ᴴ)
    (by rw [← Matrix.mul_assoc, hsupp])
  rw [Spec.trace_minusAt 78 2 (by decide)] at hr
  exact key.symm.trans hr

#verify_clean dj_qec_records_mask

end FormalRV.Examples.DJ.CompiledMeansSource
