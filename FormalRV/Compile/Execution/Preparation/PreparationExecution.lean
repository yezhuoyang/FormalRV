import FormalRV.Compile.Execution.ExecutionLaws
import FormalRV.QParamPPM.Quarter.QuarterRotChannel

/-!
# Ideal preparation channels and dynamic source ancilla ports

This module defines concrete ideal preparation channels and dynamic source ancilla ports.
Preparation discards the old carrier, including its entanglement with spectators, and inserts the
named state. The target channel is a Kraus sum (`resetKraus`, `deliver`); the source channel is
replacement after partial trace (`replace`, `partialTrace`). Their equality is proved for every
density matrix (`deliver_eq_replace`, `Carrier.channel_correct`, `Carrier.target_eq_kraus`) rather
than supplied as a service axiom; `Ports` tracks the source ancilla ports, and `preparation_correct`
is the source-level statement.

An explicit subsystem equivalence and encoder matrix describe physical delivery (`DeliveryModel`).
Their isometry and code-range properties are separate from the channel identity proved here.
-/

namespace FormalRV.Compile.PreparationExecution

open FormalRV.QParamPPM
open FormalRV.Compile.ExecutionMatch
open FormalRV.Compile.ExecutionSimulation
open Matrix Complex
open scoped BigOperators Kronecker

def arity : MagicSpecies → Nat
  | .cczState => 3
  | _ => 1

/-- Resource states use the repository's existing T and Y vectors. CCZ has the unique
negative amplitude on 111, in the three-port computational basis. -/
noncomputable def ket : (species : MagicSpecies) → Fin (2 ^ arity species) → ℂ
  | .tState => fun i ↦ FormalRV.Framework.MagicStateTeleport.tKet i 0
  | .yState => fun i ↦ FormalRV.QParamPPM.QuarterRotChannel.yKet i 0
  | .cczState => fun i ↦ (if i.val = 7 then -1 else 1) / Real.sqrt 8

section Channel

variable {s p : Type*} [Fintype s] [Fintype p] [DecidableEq s] [DecidableEq p]

/-- The discarded port is summed on the diagonal; spectator coherence is retained. -/
noncomputable def partialTrace (ρ : Matrix (s × p) (s × p) ℂ) : Matrix s s ℂ :=
  fun i j ↦ ∑ a, ρ (i, a) (j, a)

noncomputable def pureDensity (ψ : p → ℂ) : Matrix p p ℂ :=
  fun i j ↦ ψ i * star (ψ j)

/-- Source preparation is reset, not postselection on a previously clean carrier. -/
noncomputable def replace (ψ : p → ℂ) (ρ : Matrix (s × p) (s × p) ℂ) :=
  partialTrace ρ ⊗ₖ pureDensity ψ

/-- Each Kraus operator forgets one old basis value and inserts the entire prepared ket. -/
noncomputable def resetKraus (ψ : p → ℂ) (old : p) : Matrix (s × p) (s × p) ℂ :=
  fun i j ↦ if i.1 = j.1 ∧ j.2 = old then ψ i.2 else 0

noncomputable def deliver (ψ : p → ℂ) (ρ : Matrix (s × p) (s × p) ℂ) :=
  ∑ old, resetKraus ψ old * ρ * (resetKraus ψ old).conjTranspose

theorem resetKraus_branch (ψ : p → ℂ) (old : p) (ρ : Matrix (s × p) (s × p) ℂ)
    (i j : s × p) :
    ((resetKraus ψ old * ρ * (resetKraus ψ old).conjTranspose) :
      Matrix (s × p) (s × p) ℂ) i j =
      ψ i.2 * ρ (i.1, old) (j.1, old) * star (ψ j.2) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, resetKraus,
    Matrix.conjTranspose_apply, ite_and, ite_mul, apply_ite]

/-- The complete reset channel agrees on arbitrary entangled inputs and branch weights. -/
theorem deliver_eq_replace (ψ : p → ℂ) (ρ : Matrix (s × p) (s × p) ℂ) :
    deliver ψ ρ = replace ψ ρ := by
  ext i j
  simp only [deliver, Matrix.sum_apply, resetKraus_branch, replace,
    Matrix.kroneckerMap_apply, partialTrace, pureDensity]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

omit [DecidableEq s] [DecidableEq p] in
theorem trace_partialTrace (ρ : Matrix (s × p) (s × p) ℂ) :
    Matrix.trace (partialTrace ρ) = Matrix.trace ρ := by
  simp [Matrix.trace, Matrix.diag, partialTrace, Fintype.sum_prod_type]

/-- Normalization of the delivered ket is the only premise needed for trace preservation. -/
theorem deliver_trace (ψ : p → ℂ) (hψ : ∑ a, ψ a * star (ψ a) = 1)
    (ρ : Matrix (s × p) (s × p) ℂ) : Matrix.trace (deliver ψ ρ) = Matrix.trace ρ := by
  rw [deliver_eq_replace, replace, Matrix.trace_kronecker, trace_partialTrace]
  have htrace : Matrix.trace (pureDensity ψ) = 1 := hψ
  rw [htrace, mul_one]

end Channel

/-- A virtual subsystem presentation for one particular delivery band. No geometry appears.
The encoder maps precisely the species' one or three logical ports into that physical carrier. -/
structure Carrier (d : Type*) (species : MagicSpecies) where
  spectators : Nat
  physical : Nat
  partition : d ≃ Fin spectators × Fin physical
  encoder : Matrix (Fin physical) (Fin (2 ^ arity species)) ℂ

noncomputable def Carrier.prepared (carrier : Carrier d species) : Fin carrier.physical → ℂ :=
  carrier.encoder.mulVec (ket species)

noncomputable def Carrier.sourceChannel (carrier : Carrier d species) (ρ : Matrix d d ℂ) :=
  (replace carrier.prepared (ρ.submatrix carrier.partition.symm carrier.partition.symm)).submatrix
    carrier.partition carrier.partition

noncomputable def Carrier.targetChannel (carrier : Carrier d species) (ρ : Matrix d d ℂ) :=
  (deliver carrier.prepared (ρ.submatrix carrier.partition.symm carrier.partition.symm)).submatrix
    carrier.partition carrier.partition

theorem Carrier.channel_correct (carrier : Carrier d species) (ρ : Matrix d d ℂ) :
    carrier.targetChannel ρ = carrier.sourceChannel ρ := by
  simp only [Carrier.targetChannel, deliver_eq_replace, Carrier.sourceChannel]

noncomputable def Carrier.kraus (carrier : Carrier d species) (old : Fin carrier.physical) :
    Matrix d d ℂ :=
  (resetKraus carrier.prepared old).submatrix carrier.partition carrier.partition

section Ambient

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- The physical delivery is the same Kraus sum after virtual address transport. -/
theorem Carrier.target_eq_kraus (carrier : Carrier d species) (ρ : Matrix d d ℂ) :
    carrier.targetChannel ρ =
      ∑ old, carrier.kraus old * ρ * (carrier.kraus old).conjTranspose := by
  let σ := ρ.submatrix carrier.partition.symm carrier.partition.symm
  have hρ : σ.submatrix carrier.partition carrier.partition = ρ := by
    ext i j
    simp [σ]
  have hbranch (old : Fin carrier.physical) :
      ((resetKraus carrier.prepared old * σ *
        (resetKraus carrier.prepared old).conjTranspose).submatrix
        carrier.partition carrier.partition) =
      carrier.kraus old * ρ * (carrier.kraus old).conjTranspose := by
    conv_rhs => rw [← hρ]
    simp only [Carrier.kraus, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Carrier.targetChannel, deliver, Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro old _
  exact congrFun (congrFun (hbranch old) i) j

/-- Each Kraus operator either restores a check's +1 space or commutes with it. These
are local operator obligations available from an encoder's range and spectator separation. -/
def Respects (S K : Matrix d d ℂ) : Prop :=
  (S * K = K ∧ K.conjTranspose * S = K.conjTranspose) ∨
    (S * K = K * S ∧ K.conjTranspose * S = S * K.conjTranspose)

omit [DecidableEq d] in
theorem respects_branch (S K ρ : Matrix d d ℂ) (h : Respects S K)
    (hρ : S * ρ = ρ ∧ ρ * S = ρ) :
    S * (K * ρ * K.conjTranspose) = K * ρ * K.conjTranspose ∧
      (K * ρ * K.conjTranspose) * S = K * ρ * K.conjTranspose := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · constructor
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl]
    · rw [Matrix.mul_assoc, hr]
  · constructor
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc K S ρ, hρ.1]
    · rw [Matrix.mul_assoc, hr, Matrix.mul_assoc K ρ, ← Matrix.mul_assoc ρ S,
        hρ.2, ← Matrix.mul_assoc]

omit [DecidableEq d] in
/-- Preparation preserves every admitted global check from explicit Kraus/encoder laws. -/
theorem Carrier.preserves (carrier : Carrier d species) (checks : List (Matrix d d ℂ))
    (hlaws : ∀ S ∈ checks, ∀ old, Respects S (carrier.kraus old))
    (ρ : Matrix d d ℂ) (hρ : ∀ S ∈ checks, S * ρ = ρ ∧ ρ * S = ρ) :
    ∀ S ∈ checks, S * carrier.targetChannel ρ = carrier.targetChannel ρ ∧
      carrier.targetChannel ρ * S = carrier.targetChannel ρ := by
  rw [carrier.target_eq_kraus]
  intro S hS
  constructor
  · rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro old _
    exact (respects_branch S _ ρ (hlaws S hS old) (hρ S hS)).1
  · rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro old _
    exact (respects_branch S _ ρ (hlaws S hS old) (hρ S hS)).2

end Ambient

/-- A typed ideal delivery interpretation chooses virtual carrier and encoder from the actual
species, family, and allocation band. It contains no source/target equality field. -/
abbrev DeliveryModel (d : Type*) :=
  (species : MagicSpecies) → String → TargetExecution.Pair → Carrier d species

noncomputable def delivery (model : DeliveryModel d) (species : MagicSpecies) (family : String)
    (band : TargetExecution.Pair) : TargetExecution.Step (Matrix d d ℂ) := fun state ↦
  [{ state with quantum := (model species family band).targetChannel state.quantum }]

/-- Compilation state evolves independently of target syntax: source preparation chooses the
next fresh virtual block and changes the most recent binding of each prepared source port. -/
structure Ports where
  addressing : Addressing := {}
  family : String := "LogicalAncilla"
  next : Nat := 0

def Ports.band (ports : Ports) (species : MagicSpecies) : TargetExecution.Pair :=
  (ports.next, ports.next + arity species)

def Ports.bind (ports : Ports) (species : MagicSpecies) (source : Nat) : Ports :=
  let count := arity species
  let updated := fun i ↦
    if source ≤ i ∧ i < source + count then
      some (ports.family, ports.next + (i - source), 0)
    else ports.addressing.ancilla i
  { ports with
    next := ports.next + count
    addressing := { ports.addressing with ancilla := updated } }

theorem Ports.bind_port (ports : Ports) (species : MagicSpecies) (source offset : Nat)
    (h : offset < arity species) :
    (ports.bind species source).addressing.ancilla (source + offset) =
      some (ports.family, ports.next + offset, 0) := by
  simp only [Ports.bind]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem Ports.bind_other (ports : Ports) (species : MagicSpecies) (source i : Nat)
    (h : ¬(source ≤ i ∧ i < source + arity species)) :
    (ports.bind species source).addressing.ancilla i = ports.addressing.ancilla i := by
  simp [Ports.bind, h]

/-- Source memory carries its dynamic allocation and port environment with each branch. -/
structure Memory (d : Type*) where
  density : Matrix d d ℂ
  ports : Ports

noncomputable def sourcePreparation (model : DeliveryModel d) (ctx : Instrument.Context)
    (species : MagicSpecies) (destination : FormalRV.Shor.Program.GateLang.GExpr) :
    Instrument.Step (Memory d) := fun state ↦
  let ports := state.quantum.ports
  .ok [{ state with quantum := {
    density := (model species ports.family (ports.band species)).sourceChannel state.quantum.density
    ports := ports.bind species (ctx.index destination) } }]

def observe (ports : Ports) (records : Records) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State (Matrix d d ℂ)) : Instrument.State (Memory d) :=
  { quantum := ⟨state.quantum, ports⟩
    records := (ExecutionSimulation.observe records initial state).records }

/-- Exact local compiler theorem for the actual source preparation and target delivery.
The output source ancilla map is updated even when the same source port is prepared again. -/
theorem preparation_correct (model : DeliveryModel d) (ctx : Instrument.Context)
    (species : MagicSpecies) (destination : FormalRV.Shor.Program.GateLang.GExpr)
    (ports : Ports) (records : Records) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State (Matrix d d ℂ)) :
    sourcePreparation model ctx species destination (observe ports records initial state) =
      .ok ((delivery model species ports.family (ports.band species) state).map
        (observe (ports.bind species (ctx.index destination)) records initial)) := by
  simp only [sourcePreparation, observe, delivery, List.map_cons, List.map_nil,
    Carrier.channel_correct]
  rfl

#verify_clean resetKraus_branch
#verify_clean deliver_eq_replace
#verify_clean deliver_trace
#verify_clean Carrier.channel_correct
#verify_clean Carrier.target_eq_kraus
#verify_clean respects_branch
#verify_clean Carrier.preserves
#verify_clean Ports.bind_port
#verify_clean Ports.bind_other
#verify_clean preparation_correct

end FormalRV.Compile.PreparationExecution
