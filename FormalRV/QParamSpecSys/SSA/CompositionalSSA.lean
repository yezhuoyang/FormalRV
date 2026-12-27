import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.QParamSpecSys.Composition.IdentityTransport
import FormalRV.QParamSpecSys.SSA.SSAFrames

/-!
# Compositional historical SSA

This module composes historical SSA from local gadget proofs and reserved identity intervals. Intervals
reserve names, not live qubits, and all retired allocations and factory workspaces stay in the histories.
The results are `of_histories`, `append_checked`, `transported_histories`, `transported_checked`,
`bounded_disjoint`, `flatMap_checked`, `loop_checked` and `loop_bounded`, with `Inside` and `Bounded`
describing intervals. Loop bodies may vary with the iteration and parameter environment; only their local
uniqueness and containment in disjoint frames are required. These are preservation rules, not a claim
that the OCaml allocator always meets their premises.
-/
namespace FormalRV.QParamSpecSys.WholeTraceSSA
open FormalRV.System.SysProg IdentityTransport
set_option autoImplicit false

theorem quantum_injective : Function.Injective quantum := by
  rintro ⟨r, i⟩ ⟨s, j⟩ h
  cases r <;> cases s <;> simp_all [quantum, Identity.mk.injEq]

theorem classical_injective : Function.Injective classical := by
  rintro ⟨r, i⟩ ⟨s, j⟩ h
  cases r <;> cases s <;> simp_all [classical, Identity.mk.injEq]

theorem namespaces_disjoint (q : Lifetimes.Key) (c : Protocol.RecordKey) :
    quantum q ≠ classical c := by
  rcases q with ⟨q, i⟩
  rcases c with ⟨reg, j⟩
  cases q <;> cases reg <;> simp [quantum, classical, Identity.mk.injEq]

/-- The two histories suffice; quantum and classical registers cannot alias. -/
theorem of_histories {env : String → Nat} {ops : List SysOp}
    (qubits : (allocations env ops).Nodup) (records : (ProtocolSSA.writes env ops).Nodup) :
    check env ops = true := by
  apply complete
  apply List.nodup_append.mpr
  refine ⟨qubits.map quantum_injective, records.map classical_injective, ?_⟩
  intro a ha b hb equal
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact namespaces_disjoint q c equal

theorem append_checked {env : String → Nat} {left right : List SysOp}
    (a : check env left = true) (b : check env right = true)
    (qubits : List.Disjoint (allocations env left) (allocations env right))
    (records : List.Disjoint (ProtocolSSA.writes env left) (ProtocolSSA.writes env right)) :
    check env (left ++ right) = true := by
  apply of_histories
  · exact compose_allocations (all_allocations_unique a) (all_allocations_unique b) qubits
  · rw [ProtocolSSA.writes, List.flatMap_append]
    exact List.nodup_append.mpr ⟨all_records_unique a, all_records_unique b,
      fun _ ha _ hb same ↦ records ha (same ▸ hb)⟩

theorem transported_histories {ρ : Renaming} {fromEnv toEnv : String → Nat}
    {source target : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) source target) :
    allocations toEnv target = (allocations fromEnv source).map ρ.qubit ∧
      ProtocolSSA.writes toEnv target = (ProtocolSSA.writes fromEnv source).map ρ.classical := by
  induction images with
  | nil => exact ⟨rfl, rfl⟩
  | cons image tail ih =>
    simp only [allocations, ProtocolSSA.writes, List.flatMap_cons, List.map_append] at *
    exact ⟨by rw [image.allocation, image.work, ih.1], by rw [image.writes, ih.2]⟩

/-- The existing operation-image relation transports SSA as well as execution proofs. -/
theorem transported_checked {ρ : Renaming} {fromEnv toEnv : String → Nat}
    {source target : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) source target)
    (accepted : check fromEnv source = true) : check toEnv target = true := by
  apply of_histories
  · rw [(transported_histories images).1]
    exact (all_allocations_unique accepted).map ρ.qubit_injective
  · rw [(transported_histories images).2]
    exact (all_records_unique accepted).map ρ.classical_injective

/-- Every namespace has its own half-open reserved interval. -/
def Inside (base width : Fin 6 → Nat) (key : Identity) : Prop :=
  base key.space ≤ key.index ∧ key.index < base key.space + width key.space

def Bounded (env : String → Nat) (ops : List SysOp) (base width : Fin 6 → Nat) : Prop :=
  ∀ key ∈ identities env ops, Inside base width key

theorem bounded_disjoint {env : String → Nat} {left right : List SysOp}
    {a b wa wb : Fin 6 → Nat} (ha : Bounded env left a wa) (hb : Bounded env right b wb)
    (apart : ∀ space, a space + wa space ≤ b space) :
    List.Disjoint (identities env left) (identities env right) := by
  intro key left right
  have lower := ha key left
  have upper := hb key right
  have separation := apart key.space
  unfold Inside at lower upper
  omega

theorem flatMap_checked {α : Type} {env : String → Nat} {clients : List α}
    {body : α → List SysOp} (localSSA : ∀ i ∈ clients, check env (body i) = true)
    (apart : clients.Pairwise (fun i j ↦
      List.Disjoint (identities env (body i)) (identities env (body j)))) :
    check env (clients.flatMap body) = true := by
  apply of_histories
  · change ((clients.flatMap body).flatMap _).Nodup
    rw [List.flatMap_assoc]
    apply List.nodup_flatMap.mpr
    refine ⟨fun i hi ↦ all_allocations_unique (localSSA i hi), apart.imp ?_⟩
    intro i j distinct key hi hj
    apply distinct (List.mem_append_left _ (List.mem_map.mpr ⟨key, hi, rfl⟩))
    exact List.mem_append_left _ (List.mem_map.mpr ⟨key, hj, rfl⟩)
  · change ((clients.flatMap body).flatMap _).Nodup
    rw [List.flatMap_assoc]
    apply List.nodup_flatMap.mpr
    refine ⟨fun i hi ↦ all_records_unique (localSSA i hi), apart.imp ?_⟩
    intro i j distinct key hi hj
    apply distinct (List.mem_append_right _ (List.mem_map.mpr ⟨key, hi, rfl⟩))
    exact List.mem_append_right _ (List.mem_map.mpr ⟨key, hj, rfl⟩)

/-- Arbitrary changing bodies fit a fixed per-namespace pitch. No trace-wide duplicate
search or loop unrolling is used in this proof. Zero trips and empty frames are included. -/
theorem loop_checked (env : String → Nat) (count : Nat) (body : Nat → List SysOp)
    (base pitch : Fin 6 → Nat)
    (localSSA : ∀ i < count, check env (body i) = true)
    (bounded : ∀ i < count,
      Bounded env (body i) (fun space ↦ base space + i * pitch space) pitch) :
    check env ((List.range count).flatMap body) = true := by
  apply flatMap_checked (fun i hi ↦ localSSA i (List.mem_range.mp hi))
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ordered
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range]
  apply bounded_disjoint (bounded i hi) (bounded j hj)
  intro space
  have advance := Nat.mul_le_mul_right (pitch space) ordered
  simpa [Nat.add_mul, Nat.add_assoc] using! Nat.add_le_add_left advance (base space)

theorem mem_flatMap {α : Type} (env : String → Nat) (clients : List α)
    (body : α → List SysOp) (key : Identity) :
    key ∈ identities env (clients.flatMap body) ↔
      ∃ i ∈ clients, key ∈ identities env (body i) := by
  have split (left right : List SysOp) :
      key ∈ identities env (left ++ right) ↔
        key ∈ identities env left ∨ key ∈ identities env right := by
    simp only [identities, allocations_append, ProtocolSSA.writes, List.flatMap_append,
      List.map_append, List.mem_append]
    tauto
  induction clients with
  | nil => simp [identities, allocations, ProtocolSSA.writes]
  | cons i rest ih =>
    change key ∈ identities env (body i ++ rest.flatMap body) ↔ _
    constructor
    · intro member
      rcases (split _ _).mp member with here | later
      · exact ⟨i, List.mem_cons_self, here⟩
      · obtain ⟨j, member, here⟩ := ih.mp later
        exact ⟨j, List.mem_cons_of_mem i member, here⟩
    · rintro ⟨j, member, here⟩
      apply (split _ _).mpr
      rcases List.mem_cons.mp member with rfl | later
      · exact Or.inl here
      · exact Or.inr (ih.mpr ⟨j, later, here⟩)

/-- A composed loop exports one interval per namespace to its caller. -/
theorem loop_bounded (env : String → Nat) (count : Nat) (body : Nat → List SysOp)
    (base pitch : Fin 6 → Nat)
    (bounded : ∀ i < count,
      Bounded env (body i) (fun space ↦ base space + i * pitch space) pitch) :
    Bounded env ((List.range count).flatMap body) base (fun space ↦ count * pitch space) := by
  intro key member
  obtain ⟨i, hi, localMember⟩ := (mem_flatMap env _ body key).mp member
  have inside := bounded i (List.mem_range.mp hi) key localMember
  have advance := Nat.mul_le_mul_right (pitch key.space)
    (show i + 1 ≤ count from List.mem_range.mp hi)
  unfold Inside at *
  dsimp only at inside ⊢
  simp only [Nat.add_mul, Nat.one_mul] at advance
  omega

#verify_clean of_histories
#verify_clean append_checked
#verify_clean transported_histories
#verify_clean transported_checked
#verify_clean bounded_disjoint
#verify_clean flatMap_checked
#verify_clean loop_checked
#verify_clean mem_flatMap
#verify_clean loop_bounded
end FormalRV.QParamSpecSys.WholeTraceSSA
