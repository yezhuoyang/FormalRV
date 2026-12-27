import FormalRV.Compile.Preparation.PreparationOutput
import FormalRV.Compile.Register.Logical.LogicalSubsystem
import FormalRV.Compile.Register.Block.BlockRegister
import FormalRV.Compile.CodeBlock.CertifiedCodeBlock

/-!
# Logical layout resolved from the block inventory

This module resolves logical subsystem coordinates from the actual physical block inventory and the
current source bindings. `coordinate` locates one port (`coordinate_available`, `coordinate_exact`,
`coordinate_injective`), `resolve` and `generate` build a `Certificate` (complete by
`generate_complete`), and missing blocks, out-of-range logical slots and aliases are failures. The
certificate's `observation` and `initial` state use exactly these coordinates; `initial_isometry`,
`initial_recovers` and `trace` give their quantum laws.
-/

namespace FormalRV.Compile.InventoryLogicalLayout

open AddressedPauliMatrix TranslationValidation PreparationOutput
open FormalRV.QParamQEC.Syntax (CodeBlock)

def coordinate (k : Nat) (inventory : List GroundFactor) (port : Port) :
    Option (Fin (k * (addresses inventory).length)) :=
  if hb : (port.1, port.2.1) ∈ addresses inventory then
    if hl : port.2.2 < k then
      some ⟨k * (addresses inventory).idxOf (port.1, port.2.1) + port.2.2, by
        have hi := List.idxOf_lt_length_of_mem hb
        nlinarith⟩
    else none
  else none

theorem coordinate_available (k : Nat) (inventory : List GroundFactor) (port : Port) :
    (coordinate k inventory port).isSome = true ↔
      (port.1, port.2.1) ∈ addresses inventory ∧ port.2.2 < k := by
  unfold coordinate
  split <;> simp_all

theorem coordinate_exact (k : Nat) (inventory : List GroundFactor) (port : Port)
    (wire : Fin (k * (addresses inventory).length))
    (h : coordinate k inventory port = some wire) :
    (port.1, port.2.1) ∈ addresses inventory ∧ port.2.2 < k ∧
      wire.val = k * (addresses inventory).idxOf (port.1, port.2.1) + port.2.2 := by
  unfold coordinate at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases Option.some.inj h
  exact ⟨‹_›, ‹_›, rfl⟩

theorem coordinate_injective (k : Nat) (inventory : List GroundFactor) (p q : Port)
    (wire : Fin (k * (addresses inventory).length))
    (hp : coordinate k inventory p = some wire) (hq : coordinate k inventory q = some wire) :
    p = q := by
  obtain ⟨hpm, hpl, hpv⟩ := coordinate_exact k inventory p wire hp
  obtain ⟨hqm, hql, hqv⟩ := coordinate_exact k inventory q wire hq
  have hk : 0 < k := by omega
  have hi : (addresses inventory).idxOf (p.1, p.2.1) =
      (addresses inventory).idxOf (q.1, q.2.1) := by
    have hd := congrArg (· / k) (hpv.symm.trans hqv)
    simpa [Nat.mul_add_div hk, Nat.div_eq_of_lt hpl, Nat.div_eq_of_lt hql] using! hd
  have ha := (List.idxOf_inj hpm).mp hi
  have hl : p.2.2 = q.2.2 := by rw [hi] at hpv; omega
  exact Prod.ext (congrArg (fun a : String × Nat ↦ a.1) ha)
    (Prod.ext (congrArg (fun a : String × Nat ↦ a.2) ha) hl)

def resolve (code : CodeBlock) (dataCapacity : Nat) (inventory : List GroundFactor)
    (ports : PreparationExecution.Ports) (wire : Nat) :=
  (PreparationOutput.resolve code dataCapacity ports wire).bind (coordinate code.k inventory)

structure Certificate (code : CodeBlock) (dataCapacity active : Nat)
    (inventory : List GroundFactor) (ports : PreparationExecution.Ports) where
  capacity : active ≤ code.k * (addresses inventory).length
  selection : Fin active → Fin (code.k * (addresses inventory).length)
  resolved : ∀ i, resolve code dataCapacity inventory ports i.val = some (selection i)
  injective : Function.Injective selection

def generate (code : CodeBlock) (dataCapacity active : Nat) (inventory : List GroundFactor)
    (ports : PreparationExecution.Ports) :
    Option (Certificate code dataCapacity active inventory ports) :=
  if hc : active ≤ code.k * (addresses inventory).length then
    if hr : ∀ i : Fin active, (resolve code dataCapacity inventory ports i.val).isSome = true then
      let selection := fun i : Fin active ↦
        (resolve code dataCapacity inventory ports i.val).get (hr i)
      if hi : Function.Injective selection then
        some ⟨hc, selection, fun i ↦ Option.some_get (hr i) |>.symm, hi⟩
      else none
    else none
  else none

theorem generate_complete (code : CodeBlock) (dataCapacity active : Nat)
    (inventory : List GroundFactor) (ports : PreparationExecution.Ports) :
    (generate code dataCapacity active inventory ports).isSome = true ↔
      Nonempty (Certificate code dataCapacity active inventory ports) := by
  constructor
  · intro h
    obtain ⟨c, _⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c⟩
  · rintro ⟨c⟩
    have hr : ∀ i : Fin active,
        (resolve code dataCapacity inventory ports i.val).isSome = true := by
      intro i
      simp [c.resolved i]
    have he : (fun i : Fin active ↦
        (resolve code dataCapacity inventory ports i.val).get (hr i)) = c.selection := by
      funext i
      exact Option.some.inj ((Option.some_get (hr i)).trans (c.resolved i))
    simp only [generate, dite_eq_left c.capacity, dite_eq_left hr]
    simp only [he, dite_eq_left c.injective, Option.isSome_some]

variable {code : CodeBlock} {dataCapacity active : Nat} {inventory : List GroundFactor}
  {ports : PreparationExecution.Ports}

def Certificate.selected (c : Certificate code dataCapacity active inventory ports) :
    Fin active → Fin (active + (code.k * (addresses inventory).length - active)) :=
  (finCongr (Nat.add_sub_of_le c.capacity).symm) ∘ c.selection

def Certificate.subsystem (c : Certificate code dataCapacity active inventory ports) :
    LogicalSubsystem.Certificate c.selected :=
  (LogicalSubsystem.generate c.selected).get
    ((LogicalSubsystem.generate_complete c.selected).mpr
      ((finCongr _).injective.comp c.injective))

noncomputable def Certificate.full (c : Certificate code dataCapacity active inventory ports)
    (block : CertifiedCodeBlock.Certificate code) :=
  BlockEncoding.reindex (BlockRegister.certificate block.block (addresses inventory).length)
    (Equiv.refl _) (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le c.capacity)))

noncomputable def Certificate.observation (c : Certificate code dataCapacity active inventory ports)
    (block : CertifiedCodeBlock.Certificate code) := c.subsystem.observation (c.full block)

noncomputable def Certificate.initial (c : Certificate code dataCapacity active inventory ports)
    (block : CertifiedCodeBlock.Certificate code) := c.subsystem.initial (c.full block)

theorem Certificate.initial_isometry (c : Certificate code dataCapacity active inventory ports)
    (block : CertifiedCodeBlock.Certificate code) :
    (c.initial block).conjTranspose * c.initial block = 1 :=
  c.subsystem.initial_isometry (c.full block)

theorem Certificate.initial_recovers (c : Certificate code dataCapacity active inventory ports)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Matrix (Fin (2 ^ active)) (Fin (2 ^ active)) ℂ) :
    (c.observation block).run (EncodingIsometry.encodeDensity (c.initial block) ρ) = ρ :=
  c.subsystem.initial_recovers (c.full block) ρ

theorem Certificate.trace (c : Certificate code dataCapacity active inventory ports)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Matrix (Fin (2 ^ (code.n * (addresses inventory).length)))
      (Fin (2 ^ (code.n * (addresses inventory).length))) ℂ)
    (h : ∀ A ∈ (c.full block).checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace ((c.observation block).run ρ) = Matrix.trace ρ :=
  c.subsystem.trace (c.full block) ρ h

#verify_clean coordinate_available
#verify_clean coordinate_exact
#verify_clean coordinate_injective
#verify_clean generate
#verify_clean generate_complete
#verify_clean Certificate.subsystem
#verify_clean Certificate.initial_isometry
#verify_clean Certificate.initial_recovers
#verify_clean Certificate.trace

end FormalRV.Compile.InventoryLogicalLayout
