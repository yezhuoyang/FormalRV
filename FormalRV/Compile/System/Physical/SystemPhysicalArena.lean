import FormalRV.Compile.System.Physical.SystemEncoder
import FormalRV.Compile.Register.CanonicalPreparationChart
import FormalRV.Compile.Register.WireObservationOperators

/-! Declaration-derived physical addresses and contiguous gadget charts. Ancilla and data
registers remain distinct, zero-based namespaces. Numeric coordinates place ancillas first;
the chart is arithmetic and performs no exhaustive permutation search. Declaration totals bound
identity coordinates, not simultaneous physical allocation: inactive SSA identities are included.
Live storage and machine admission remain the responsibility of the lifetime/schedule
certificate. -/
namespace FormalRV.Compile.SystemPhysicalArena

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamSpecSys

structure Space where
  ancillas : Nat
  data : Nat
  deriving DecidableEq, Repr

def Space.width (space : Space) : Nat := space.ancillas + space.data

def ofTotals (env : String → Nat) (totals : Totals) : Space :=
  ⟨totals.ancilla.eval env, totals.data.eval env⟩

def Space.capacity (space : Space) : Reg → Nat
  | .anc => space.ancillas
  | .data => space.data
  | _ => 0

def Space.offset (space : Space) : Reg → Nat
  | .data => space.ancillas
  | _ => 0

def Space.address (space : Space) (key : Lifetimes.Key) : Option (Fin space.width) :=
  match key.1 with
  | .anc => if h : key.2 < space.ancillas then some ⟨key.2, by dsimp [Space.width]; omega⟩
      else none
  | .data => if h : key.2 < space.data then
      some ⟨space.ancillas + key.2, by dsimp [Space.width]; omega⟩ else none
  | _ => none

def Space.key (space : Space) (q : Fin space.width) : Lifetimes.Key :=
  if q.val < space.ancillas then (.anc, q.val) else (.data, q.val - space.ancillas)

theorem address_key (space : Space) (key : Lifetimes.Key) (q : Fin space.width)
    (read : space.address key = some q) : space.key q = key := by
  rcases key with ⟨reg, index⟩
  cases reg with
  | patch | syn => cases read
  | anc =>
    dsimp only [Space.address] at read
    split at read
    next inside =>
      cases Option.some.inj read
      simp [Space.key, inside]
    · cases read
  | data =>
    dsimp only [Space.address] at read
    split at read
    next inside =>
      cases Option.some.inj read
      simp [Space.key]
    · cases read

theorem address_injective (space : Space) (a b : Lifetimes.Key) (q : Fin space.width)
    (ha : space.address a = some q) (hb : space.address b = some q) : a = b :=
  (address_key space a q ha).symm.trans (address_key space b q hb)

structure Certificate {n : Nat} (space : Space) (arena : SystemEncoder.Block n) : Type where
  physical : arena.reg = .anc ∨ arena.reg = .data
  inside : arena.base + (n + 2) ≤ space.capacity arena.reg

def certify {n : Nat} (space : Space) (arena : SystemEncoder.Block n) :
    Option (Certificate space arena) :=
  if physical : arena.reg = .anc ∨ arena.reg = .data then
    if inside : arena.base + (n + 2) ≤ space.capacity arena.reg then some ⟨physical, inside⟩
    else none
  else none

theorem certify_complete {n : Nat} (space : Space) (arena : SystemEncoder.Block n) :
    (certify space arena).isSome = true ↔
      (arena.reg = .anc ∨ arena.reg = .data) ∧
        arena.base + (n + 2) ≤ space.capacity arena.reg := by
  simp only [certify]
  split <;> rename_i physical
  · split <;> simp_all
  · simp_all

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

def Certificate.start (_ : Certificate space arena) : Nat :=
  space.offset arena.reg + arena.base

theorem Certificate.bound (c : Certificate space arena) : c.start + (n + 2) ≤ space.width := by
  have inside := c.inside
  rcases c.physical with reg | reg <;>
    simp only [Certificate.start, Space.width, reg, Space.offset, Space.capacity] at * <;> omega

def Certificate.ports (c : Certificate space arena) : Fin (n + 2) → Fin space.width :=
  CanonicalPreparationChart.boundedPorts space.width c.start (n + 2) c.bound

def Certificate.chart (c : Certificate space arena) :=
  CanonicalPreparationChart.fromBound space.width c.start (n + 2) c.bound

theorem Certificate.ports_injective (c : Certificate space arena) :
    Function.Injective c.ports := by
  intro i j same
  apply Fin.ext
  have h := congrArg Fin.val same
  change c.start + i.val = c.start + j.val at h
  omega

/-- An operand accepted by the actual local reader has exactly this global physical address. -/
theorem Certificate.reader_address (c : Certificate space arena) (key : Lifetimes.Key)
    (q : Fin (n + 2)) (read : SystemEncoder.wire arena key = some q) :
    space.address key = some (c.ports q) := by
  rw [SystemEncoder.wire_sound arena key q read]
  have inside : arena.base + q.val < space.capacity arena.reg :=
    lt_of_lt_of_le (Nat.add_lt_add_left q.isLt arena.base) c.inside
  rcases c.physical with reg | reg
  all_goals
    simp only [Space.address, reg, Space.capacity] at inside ⊢
    rw [dif_pos inside]
    congr 1
    apply Fin.ext
    simp [Certificate.ports, CanonicalPreparationChart.boundedPorts, Certificate.start,
      Space.offset, reg, Nat.add_assoc]

theorem Certificate.reader_addresses (c : Certificate space arena)
    (keys : List Lifetimes.Key) (qs : List (Fin (n + 2)))
    (read : keys.mapM (SystemEncoder.wire arena) = some qs) :
    keys.mapM space.address = some (qs.map c.ports) := by
  induction keys generalizing qs with
  | nil =>
    simp only [List.mapM_nil, pure] at read
    cases Option.some.inj read
    rfl
  | cons key keys ih =>
    simp only [List.mapM_cons] at read
    obtain ⟨q, hq, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail, ht, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    simp only [List.mapM_cons, c.reader_address key q hq, ih tail ht]
    rfl

/-- The generated chart reads each local bit at the declared physical address. -/
theorem Certificate.port_bit (c : Certificate space arena)
    (h : Fin (2 ^ (space.width - c.start - (n + 2)) * 2 ^ c.start))
    (p : Fin (2 ^ (n + 2))) (q : Fin (n + 2)) :
    finFunctionFinEquiv.symm (c.chart.index (h, p)) (c.ports q) =
      finFunctionFinEquiv.symm p q := c.chart.selected h p q

theorem Certificate.axis (c : Certificate space arena) (q : Fin (n + 2))
    (kind : FormalRV.PPM.Prog.PKind) :
    (FormalRV.PauliRotation.axisMat space.width [⟨(c.ports q).val, kind⟩]).submatrix
      c.chart.index c.chart.index =
        Matrix.kronecker (1 : Matrix _ _ ℂ)
          (FormalRV.PauliRotation.axisMat (n + 2) [⟨q.val, kind⟩]) := by
  exact WireObservationOperators.axis c.chart (by have h := c.bound; omega) c.ports_injective q kind

#verify_clean address_key
#verify_clean address_injective
#verify_clean certify_complete
#verify_clean Certificate.bound
#verify_clean Certificate.ports_injective
#verify_clean Certificate.reader_address
#verify_clean Certificate.reader_addresses
#verify_clean Certificate.port_bit
#verify_clean Certificate.axis

end FormalRV.Compile.SystemPhysicalArena
