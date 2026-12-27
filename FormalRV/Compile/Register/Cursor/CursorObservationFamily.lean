import FormalRV.Compile.Register.Cursor.CursorRegister

/-!
# Branch observation generated from active addressing

The branch observation is generated solely from its active addressing (`generate`). Reservation counters,
service family and record bookkeeping cannot affect the decoded quantum state (`mapping_eq`,
`observation_eq`). A failed layout has a zero fallback; the exactness theorem `exact` requires, and uses, an
actual accepted cursor receipt, and `trace` and `initial_recovers` give the trace and initial recovery laws.
-/

namespace FormalRV.Compile.CursorObservationFamily

open AddressedPauliMatrix TranslationValidation CursorRegister
open FormalRV.QParamQEC.Syntax (CodeBlock)

variable {code : CodeBlock}

theorem generate_complete
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports) :
    (CursorLogicalLayout.generate code dataCapacity sourceWidth inventory ports).isOk =
      true := by
  have hr : ∀ i : Fin sourceWidth,
      (CursorLogicalLayout.resolve code dataCapacity inventory ports i.val).toOption.isSome =
        true :=
    fun i ↦ by simp [c.resolved i, Except.toOption]
  unfold CursorLogicalLayout.generate
  rw [dite_eq_left hr]
  have hm : (fun i : Fin sourceWidth ↦
      (CursorLogicalLayout.resolve code dataCapacity inventory ports i.val).toOption.get (hr i)) =
      c.mapping := by
    funext i
    simp [c.resolved i, Except.toOption]
  have hg := (PartialLogicalLayout.generate_complete c.mapping).mpr c.layout.injective
  dsimp only
  split
  · rename_i he
    rw [hm] at he
    simp [he] at hg
  · rfl

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {ports other : PreparationExecution.Ports} {place : Placement}

theorem mapping_eq
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (d : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory other)
    (same : ports.addressing = other.addressing) : c.mapping = d.mapping := by
  funext i
  apply Except.ok.inj
  rw [← c.resolved i, ← d.resolved i]
  simp only [CursorLogicalLayout.resolve, PreparationOutput.resolve, same]

theorem observation_eq
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (d : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory other)
    (same : ports.addressing = other.addressing)
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :
    observation c h block = observation d h block := by
  have he := mapping_eq c d same
  cases c
  cases d
  dsimp only at he
  cases he
  rfl

noncomputable def generate (code : CodeBlock) (dataCapacity sourceWidth width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (addressing : ExecutionMatch.Addressing) :
    ObservedPreparationExecution.Kraus (Fin (2 ^ width)) (Fin (2 ^ sourceWidth)) :=
  match CursorLogicalLayout.generate code dataCapacity sourceWidth inventory
      { addressing := addressing } with
  | .error _ => ⟨0, Fin.elim0⟩
  | .ok c => observation c h block

theorem exact
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :
    generate code dataCapacity sourceWidth width place inventory h block ports.addressing =
      observation c h block := by
  let d : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory
      { addressing := ports.addressing } :=
    ⟨c.mapping, c.resolved, c.layout⟩
  have hg := generate_complete d
  cases he : CursorLogicalLayout.generate code dataCapacity sourceWidth inventory
      { addressing := ports.addressing } with
  | error message =>
    simp [he, Except.isOk, Except.toBool] at hg
  | ok next =>
    rw [generate, he]
    exact observation_eq next c rfl h block

theorem trace
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width)
    (hs : AddressedExecution.GlobalSpace code width place inventory ρ) :
    Matrix.trace
        ((generate code dataCapacity sourceWidth width place inventory h block ports.addressing).run
          ρ) = Matrix.trace ρ := by
  rw [exact c h block]
  exact CursorRegister.trace c h block ρ hs

theorem initial_recovers
    (c : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Density (PartialLogicalLayout.support (mapping (width := width) c)).length) :
    (generate code dataCapacity sourceWidth width place inventory h block ports.addressing).run
        (EncodingIsometry.encodeDensity (initial c h block) ρ) =
      EncodingIsometry.encodeDensity
        (PartialLogicalObservation.inclusion (mapping (width := width) c)) ρ := by
  rw [exact c h block]
  exact CursorRegister.initial_recovers c h block ρ

#verify_clean generate_complete
#verify_clean mapping_eq
#verify_clean observation_eq
#verify_clean exact
#verify_clean trace
#verify_clean initial_recovers

end FormalRV.Compile.CursorObservationFamily
