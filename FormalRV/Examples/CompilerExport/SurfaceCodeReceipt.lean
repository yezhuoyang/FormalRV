import FormalRV.Compile.CodeBlock.FastCertifiedCodeBlock
import FormalRV.Compile.Code.CodeSelection
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Passes.Encoding.EncodingInstance

/-!
# A certified receipt for the Surface [[9,1,3]] code of the example artifacts

Every example artifact declares the rotated distance-3 surface code in its `codes:` block
(`FormalRV/Examples/DJ/DJ.qec`, lines 3–14). `code` is that block exactly as the
kernel-checked reader reads it from the artifact `FormalRV/Examples/Pauli/Pauli.qec`
(`artifact_declares`); it is also the registry's `surface 3` (`registry_surface`).

`receipt` certifies it from the common producer's data: the rank witness `rank`, the
normalization `4096 = 2 ^ 12` and the seeds `|0⟩` and `X̄|0⟩ = |x₀x₃x₆⟩` (index `73`). The images of
the seeds under `∏ (I + S)` are the encoder columns (`generated_from_declaration`), and the
producer accepts the same data (`producer_accepts`). The matrix laws over the `512`-dimensional
space are decided on sparse columns (`FastCertifiedCodeBlock`), each implying the dense law the
certificate states; completeness is checked in 32 chunks of 16 projector columns
(`complete_0` … `complete_31`), so that no single kernel check holds every column.
`multiBlock` then gives the encoding interface for any number of data and logical-ancilla blocks
of this code (`encoding`).
-/

namespace FormalRV.CompilerArtifactTests.SurfaceCodeReceipt

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open CodeInterpretation CodeRankCertificate FastCertifiedCodeBlock
open FastEncodingCompleteness (Sparse)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The declared block: four X checks, four Z checks, `X̄ = X₀X₃X₆`, `Z̄ = Z₀Z₁Z₂`. -/
def code : CodeBlock :=
  { name := "Surface", n := 9, k := 1, d := 3
    stabs := [.uniform .x [1, 2], .uniform .x [0, 1, 3, 4], .uniform .x [4, 5, 7, 8],
      .uniform .x [6, 7], .uniform .z [0, 3], .uniform .z [1, 2, 4, 5],
      .uniform .z [3, 4, 6, 7], .uniform .z [5, 8]]
    logX := [.uniform .x [0, 3, 6]], logZ := [.uniform .z [0, 1, 2]] }

artifact_text_def pauliQec from "FormalRV/Examples/Pauli/Pauli.qec"

/-- The kernel-checked reader reads exactly `code` from the artifact's `codes:` block. -/
theorem artifact_declares : (ArtifactRead.target pauliQec).map File.codes = some [code] := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars pauliQec
  simp only [String.toList_ofList]
  decide +kernel

theorem registry_surface : CodeSelection.surface 3 = code := by decide +kernel

theorem checked : checkCode code = true := by decide +kernel

def unitVector (n index : Nat) : BinaryVector n := fun j ↦ if j.val = index then 1 else 0

/-- Symplectic pivots: X on qubits 2, 0, 5, 6 lies only in X rows 0–3; Z on qubits 0, 1, 6, 8
(coordinates 9, 10, 15, 17) only in Z rows 4–7. -/
def rank : Witness code where
  rank := 8
  basisIndex := id
  dual i := unitVector 9 (![2, 0, 5, 6, 9, 10, 15, 17] i)
  coefficients i j := if i.val = j.val then 1 else 0

theorem rank_valid : rank.Valid := by decide +kernel

/-- `|0⟩` and `X̄|0⟩`; bit `q` of an index is qubit `q`. -/
def seeds : Fin 2 → Fin 512 := ![0, 73]

/-- `16 ·` the X-check orbit of each seed: the Z checks fix both seeds, and the four independent
X checks generate sixteen strings. -/
def table : Fin 2 → Sparse (Fin 512) := ![
  [(438, 16), (374, 16), (6, 16), (198, 16), (429, 16), (365, 16), (29, 16), (221, 16),
   (432, 16), (368, 16), (0, 16), (192, 16), (427, 16), (363, 16), (27, 16), (219, 16)],
  [(511, 16), (319, 16), (79, 16), (143, 16), (484, 16), (292, 16), (84, 16), (148, 16),
   (505, 16), (313, 16), (73, 16), (137, 16), (482, 16), (290, 16), (82, 16), (146, 16)]]

/-- The displayed columns are computed from the declared checks. -/
theorem generated_from_declaration : seedColumns code seeds = table := by
  -- `id` states the column at `Sparse (Fin 512)`, the type whose equality is decided
  have h : ∀ j : Fin 2, @id (Sparse (Fin 512)) (seedColumns code seeds j) = table j := by
    decide +kernel
  exact funext h

theorem gram_checked : gramCheck 4096 (seedColumns code seeds) = true := by
  rw [generated_from_declaration]
  decide +kernel

theorem stabilizers_checked : stabilizerCheck code (seedColumns code seeds) = true := by
  rw [generated_from_declaration]
  decide +kernel

theorem logical_checked : logicalCheck code (seedColumns code seeds) = true := by
  rw [generated_from_declaration]
  decide +kernel

theorem complete_0 : completeChunk code 4096 table 16 0 = true := by decide +kernel
theorem complete_1 : completeChunk code 4096 table 16 1 = true := by decide +kernel
theorem complete_2 : completeChunk code 4096 table 16 2 = true := by decide +kernel
theorem complete_3 : completeChunk code 4096 table 16 3 = true := by decide +kernel
theorem complete_4 : completeChunk code 4096 table 16 4 = true := by decide +kernel
theorem complete_5 : completeChunk code 4096 table 16 5 = true := by decide +kernel
theorem complete_6 : completeChunk code 4096 table 16 6 = true := by decide +kernel
theorem complete_7 : completeChunk code 4096 table 16 7 = true := by decide +kernel
theorem complete_8 : completeChunk code 4096 table 16 8 = true := by decide +kernel
theorem complete_9 : completeChunk code 4096 table 16 9 = true := by decide +kernel
theorem complete_10 : completeChunk code 4096 table 16 10 = true := by decide +kernel
theorem complete_11 : completeChunk code 4096 table 16 11 = true := by decide +kernel
theorem complete_12 : completeChunk code 4096 table 16 12 = true := by decide +kernel
theorem complete_13 : completeChunk code 4096 table 16 13 = true := by decide +kernel
theorem complete_14 : completeChunk code 4096 table 16 14 = true := by decide +kernel
theorem complete_15 : completeChunk code 4096 table 16 15 = true := by decide +kernel
theorem complete_16 : completeChunk code 4096 table 16 16 = true := by decide +kernel
theorem complete_17 : completeChunk code 4096 table 16 17 = true := by decide +kernel
theorem complete_18 : completeChunk code 4096 table 16 18 = true := by decide +kernel
theorem complete_19 : completeChunk code 4096 table 16 19 = true := by decide +kernel
theorem complete_20 : completeChunk code 4096 table 16 20 = true := by decide +kernel
theorem complete_21 : completeChunk code 4096 table 16 21 = true := by decide +kernel
theorem complete_22 : completeChunk code 4096 table 16 22 = true := by decide +kernel
theorem complete_23 : completeChunk code 4096 table 16 23 = true := by decide +kernel
theorem complete_24 : completeChunk code 4096 table 16 24 = true := by decide +kernel
theorem complete_25 : completeChunk code 4096 table 16 25 = true := by decide +kernel
theorem complete_26 : completeChunk code 4096 table 16 26 = true := by decide +kernel
theorem complete_27 : completeChunk code 4096 table 16 27 = true := by decide +kernel
theorem complete_28 : completeChunk code 4096 table 16 28 = true := by decide +kernel
theorem complete_29 : completeChunk code 4096 table 16 29 = true := by decide +kernel
theorem complete_30 : completeChunk code 4096 table 16 30 = true := by decide +kernel
theorem complete_31 : completeChunk code 4096 table 16 31 = true := by decide +kernel

theorem complete_checked : completeCheck code 4096 (seedColumns code seeds) = true := by
  rw [generated_from_declaration]
  exact completeCheck_of_chunks 16 32 (by decide) fun index h ↦ match index, h with
    | 0, _ => complete_0
    | 1, _ => complete_1
    | 2, _ => complete_2
    | 3, _ => complete_3
    | 4, _ => complete_4
    | 5, _ => complete_5
    | 6, _ => complete_6
    | 7, _ => complete_7
    | 8, _ => complete_8
    | 9, _ => complete_9
    | 10, _ => complete_10
    | 11, _ => complete_11
    | 12, _ => complete_12
    | 13, _ => complete_13
    | 14, _ => complete_14
    | 15, _ => complete_15
    | 16, _ => complete_16
    | 17, _ => complete_17
    | 18, _ => complete_18
    | 19, _ => complete_19
    | 20, _ => complete_20
    | 21, _ => complete_21
    | 22, _ => complete_22
    | 23, _ => complete_23
    | 24, _ => complete_24
    | 25, _ => complete_25
    | 26, _ => complete_26
    | 27, _ => complete_27
    | 28, _ => complete_28
    | 29, _ => complete_29
    | 30, _ => complete_30
    | 31, _ => complete_31
    | _ + 32, h => absurd h (by omega)

def receipt : CertifiedCodeBlock.Certificate code :=
  ofChecks code rank 4096 seeds checked rank_valid rfl gram_checked stabilizers_checked
    complete_checked logical_checked

/-- The executable producer accepts the same witness, normalization and seeds. -/
theorem producer_accepts : (CertifiedCodeBlock.fromSeeds code rank 4096 seeds).isOk = true :=
  ofChecks_accepted code rank 4096 seeds checked rank_valid rfl gram_checked stabilizers_checked
    complete_checked logical_checked

noncomputable abbrev block : BlockEncoding.Certificate (Fin 512) (Fin 2) := receipt.block

theorem sound :
    block.matrix.conjTranspose * block.matrix = 1 ∧
    Module.finrank (ZMod 2) (stabilizerSpan code) + code.k = code.n ∧
    SignedConsistent code :=
  receipt.sound

/-- The encoding interface for `cd` data and `ca` logical-ancilla blocks of the declared code. -/
noncomputable abbrev encoding (cd ca : Nat) := Passes.Layout.multiBlock receipt cd ca "LogicData"

#verify_clean artifact_declares
#verify_clean registry_surface
#verify_clean checked
#verify_clean rank_valid
#verify_clean generated_from_declaration
#verify_clean gram_checked
#verify_clean stabilizers_checked
#verify_clean logical_checked
#verify_clean complete_0
#verify_clean complete_1
#verify_clean complete_2
#verify_clean complete_3
#verify_clean complete_4
#verify_clean complete_5
#verify_clean complete_6
#verify_clean complete_7
#verify_clean complete_8
#verify_clean complete_9
#verify_clean complete_10
#verify_clean complete_11
#verify_clean complete_12
#verify_clean complete_13
#verify_clean complete_14
#verify_clean complete_15
#verify_clean complete_16
#verify_clean complete_17
#verify_clean complete_18
#verify_clean complete_19
#verify_clean complete_20
#verify_clean complete_21
#verify_clean complete_22
#verify_clean complete_23
#verify_clean complete_24
#verify_clean complete_25
#verify_clean complete_26
#verify_clean complete_27
#verify_clean complete_28
#verify_clean complete_29
#verify_clean complete_30
#verify_clean complete_31
#verify_clean complete_checked
#verify_clean receipt
#verify_clean producer_accepts
#verify_clean sound
#verify_clean encoding

end FormalRV.CompilerArtifactTests.SurfaceCodeReceipt
