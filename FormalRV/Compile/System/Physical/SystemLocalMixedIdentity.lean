import FormalRV.Compile.System.Physical.SystemMixedOrdering
import FormalRV.Compile.System.Physical.SystemFrameWidening

/-! Local mixed identities retain only gadget-sized Pauli words. Their denotation is the
existing native mixed alphabet; caller-sized words occur in proofs, never in the reader. -/
namespace FormalRV.Compile.SystemLocalMixedIdentity

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Framework.PauliSem
open FormalRV.QParamPPM.Instrument
open SignedPauliMatrix AddressedPauliMatrix SystemPhysicalArena SystemInstrument
set_option autoImplicit false

inductive Action (n : Nat) where
  | physical (action : SystemPhysicalInstrument.Action n)
  | frame (word : PauliString) (bands : List RecordBand)

variable {n : Nat} {space : Space} {arena : SystemEncoder.Block n}

def read (arena : SystemEncoder.Block n) (env : Environment) (op : SysOp) :
    Option (Action n) :=
  if op.kind = .pauliFrameUpdate then
    if arena.reg = .data then
      (SystemFrameExecution.read (n + 2) arena.base env op).map (fun w ↦ .frame w op.reads)
    else none
  else (SystemPhysicalInstrument.read env arena op).map .physical

def wires : Action n → List (Fin (n + 2))
  | .physical (.gate a) => match a.gate with
    | .control _ => [a.control]
    | .target _ => [a.target]
    | .cnot => [a.control, a.target]
  | .physical (.prepare qs) | .physical (.retire qs) => qs
  | .physical (.measure q _ _) => [q]
  | .physical .service => []
  | .frame word _ => (List.finRange (n + 2)).filter (fun q ↦ decide (pauliAt word q.val ≠ .I))

def records (env : Environment) : Action n → List Protocol.RecordKey
  | .physical (.measure _ reg index) => [SystemNativeOrdering.recordOrigin (reg, index)]
  | .physical _ => []
  | .frame _ bands => Protocol.recordKeys env bands

def denote (c : Certificate space arena) : Action n → SystemMixedIdentity.Action space.width
  | .physical action => .physical (SystemNativeIdentity.identify c action)
  | .frame word bands => .frame (ambient space.width (n + 2) (c.start + ·) word) bands

theorem denote_valid (c : Certificate space arena) (action : Action n) :
    SystemMixedIdentity.Valid (denote c action) := by
  cases action with
  | frame => trivial
  | physical a =>
    cases a with
    | gate a =>
      rcases a with ⟨control, target, distinct, gate⟩
      cases gate with
      | control | target => trivial
      | cnot => exact fun same ↦ distinct (c.ports_injective same)
    | prepare | retire | measure | service => trivial

theorem denote_records (c : Certificate space arena) (env : Environment) (action : Action n) :
    SystemMixedIdentity.records env (denote c action) = records env action := by
  cases action with
  | frame => rfl
  | physical a =>
    cases a with
    | gate a => rcases a with ⟨_, _, _, gate⟩; cases gate <;> rfl
    | prepare | retire | measure | service => rfl

theorem port_key (c : Certificate space arena) (q : Fin (n + 2)) :
    space.key (c.ports q) = (arena.reg, arena.base + q.val) := by
  have inside := c.inside
  have localBound := q.isLt
  rcases c.physical with reg | reg
  · have bound : arena.base + q.val < space.ancillas := by
      simp only [reg, Space.capacity] at inside
      omega
    simp [Space.key, Certificate.ports, CanonicalPreparationChart.boundedPorts,
      Certificate.start, Space.offset, reg, bound]
  · simp [Space.key, Certificate.ports, CanonicalPreparationChart.boundedPorts,
      Certificate.start, Space.offset, reg, Nat.add_assoc]

/-- Native nonidentity support is contained in the image of the local support. -/
theorem denote_wires (c : Certificate space arena) (action : Action n) :
    SystemMixedIdentity.wires (denote c action) ⊆ (wires action).map c.ports := by
  cases action with
  | physical a =>
    cases a with
    | gate a =>
      rcases a with ⟨_, _, _, gate⟩
      cases gate <;> simp [denote, wires, SystemMixedIdentity.wires,
        SystemNativeIdentity.identify, SystemNativePairs.wires]
    | prepare | retire | measure | service =>
      simp [denote, wires, SystemMixedIdentity.wires,
        SystemNativeIdentity.identify, SystemNativePairs.wires]
  | frame word bands =>
    intro q member
    have nontrivial : pauliAt (ambient space.width (n + 2) (c.start + ·) word) q.val ≠ .I := by
      simpa [SystemMixedIdentity.wires, denote] using member
    have hit : ∃ i < n + 2, c.start + i = q.val := by
      by_contra absent
      apply nontrivial
      exact AmbientCommutation.outside word q.val q.isLt
        (fun i hi same ↦ absent ⟨i, hi, same⟩)
    obtain ⟨i, hi, same⟩ := hit
    have atPort := ambient_at space.width (n + 2) (c.start + ·) word i hi
      (by have bound := c.bound; dsimp; omega)
      (by intro k hk equal; dsimp only at equal; omega)
    have localNontrivial : pauliAt word i ≠ .I := by
      intro equal
      apply nontrivial
      rw [← same]
      exact atPort.trans equal
    apply List.mem_map.mpr
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · simp [wires, localNontrivial]
    · exact Fin.ext same

/-- A successful local read denotes exactly the operation accepted by the native backend. -/
theorem read_denote (c : Certificate space arena) (env : Environment) (op : SysOp)
    (action : Action n) (accepted : read arena env op = some action) :
    SystemMixedIdentity.read c env op = some (denote c action) := by
  unfold read at accepted
  unfold SystemMixedIdentity.read
  split at accepted <;> rename_i kind
  · rw [if_pos kind]
    split at accepted
    next reg =>
      obtain ⟨word, parsed, equal⟩ := Option.map_eq_some_iff.mp accepted
      cases equal
      have fits : arena.base + (n + 2) ≤ space.data := by
        simpa only [reg, Space.capacity] using c.inside
      rw [SystemFrameWidening.read space (n + 2) arena.base fits env op word parsed]
      simp [denote, Certificate.start, Space.offset, reg]
    · contradiction
  · rw [if_neg kind]
    obtain ⟨physical, parsed, equal⟩ := Option.map_eq_some_iff.mp accepted
    cases equal
    simp [SystemNativeIdentity.read, parsed, denote]

#verify_clean denote_valid
#verify_clean denote_records
#verify_clean port_key
#verify_clean denote_wires
#verify_clean read_denote

end FormalRV.Compile.SystemLocalMixedIdentity
