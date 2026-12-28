import FormalRV.Compile.Register.Partial.PartialLogicalInput
import FormalRV.Compile.Register.CanonicalPreparationChart
import FormalRV.Compile.Register.Cursor.CursorRegister

/-!
# Input isometry from the declared data interval

The declared data interval determines the input isometry. This module builds the input `chart`, the
`encoder` and the `sourceEncoder` for the declared data bits, with `isometry`, `recovers` and
`globalSpace`. Every other modeled source bit, including data padding and unbound scratch, is
explicitly initialized to zero (`canonical_zero`, `bound`).
-/

namespace FormalRV.Compile.CursorDeclaredInput

open AddressedPauliMatrix TranslationValidation EncodingIsometry
open FormalRV.QParamQEC.Syntax (CodeBlock)

theorem canonical_zero (width offset count : Nat) (bounds : offset + count ≤ width) :
    (CanonicalPreparationChart.fromBound width offset count bounds).index (0, 0) = 0 := by
  apply Fin.ext
  simp [CanonicalPreparationChart.fromBound, CanonicalPreparation.partition,
    CanonicalPreparation.middleLast, finProdFinEquiv_apply_val]

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {place : Placement} {ports : PreparationExecution.Ports}
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
  (offset count : Nat) (inputBounds : offset + count ≤ dataCapacity)
  (capacity : dataCapacity ≤ sourceWidth)

def chart :=
  CanonicalPreparationChart.fromBound sourceWidth offset count (inputBounds.trans capacity)

theorem bound : ∀ i, ((CursorRegister.mapping (width := width) cursor)
    (CanonicalPreparationChart.boundedPorts sourceWidth offset count
      (inputBounds.trans capacity) i)).isSome = true := by
  intro i
  let port := CanonicalPreparationChart.boundedPorts sourceWidth offset count
    (inputBounds.trans capacity) i
  have hp : port.val < dataCapacity :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt offset) inputBounds
  cases hm : cursor.mapping port with
  | none =>
    have he := (cursor.unbound port).mp hm
    rw [PreparationOutput.resolve_data code dataCapacity ports port.val hp] at he
    contradiction
  | some value =>
    dsimp only [port] at hm
    simp only [CursorRegister.mapping, hm, Option.map_some, Option.isSome_some]

variable (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code)

noncomputable def encoder := PartialLogicalInput.encoder
  (chart offset count inputBounds capacity) 0
  (CursorRegister.layout (width := width) cursor) (CursorRegister.full layout block)

noncomputable def sourceEncoder := slice (chart offset count inputBounds capacity).index 0

theorem isometry :
    (encoder cursor offset count inputBounds capacity layout block).conjTranspose *
      encoder cursor offset count inputBounds capacity layout block = 1 :=
  PartialLogicalInput.encoder_isometry (chart offset count inputBounds capacity) 0
    (canonical_zero sourceWidth offset count (inputBounds.trans capacity))
    (bound (width := width) cursor offset count inputBounds capacity)
    (CursorRegister.layout (width := width) cursor) (CursorRegister.full layout block)

theorem recovers (ρ : Density count) :
    (CursorRegister.observation cursor layout block).run
        (encodeDensity (encoder cursor offset count inputBounds capacity layout block) ρ) =
      encodeDensity (sourceEncoder offset count inputBounds capacity) ρ :=
  PartialLogicalInput.recovers (chart offset count inputBounds capacity) 0
    (canonical_zero sourceWidth offset count (inputBounds.trans capacity))
    (bound (width := width) cursor offset count inputBounds capacity)
    (CursorRegister.layout (width := width) cursor) (CursorRegister.full layout block) ρ

theorem globalSpace (ρ : Density count) :
    AddressedExecution.GlobalSpace code width place inventory
      (encodeDensity (encoder cursor offset count inputBounds capacity layout block) ρ) := by
  have he : encodeDensity (encoder cursor offset count inputBounds capacity layout block) ρ =
      encodeDensity (CursorRegister.initial cursor layout block)
        (encodeDensity (PartialLogicalInput.activeMatrix
          (ports := CursorRegister.mapping (width := width) cursor)
          (chart offset count inputBounds capacity) 0) ρ) := by
    simp only [encoder, PartialLogicalInput.encoder, encodeDensity,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rfl
  rw [he]
  exact CursorRegister.initial_globalSpace cursor layout block _

#verify_clean canonical_zero
#verify_clean bound
#verify_clean isometry
#verify_clean recovers
#verify_clean globalSpace

end FormalRV.Compile.CursorDeclaredInput
