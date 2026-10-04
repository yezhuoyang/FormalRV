import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! Compose historical SSA by advancing six independent namespace cursors.
Each child exports its own width and local proof. Widths may differ between calls or loop
iterations. This constructs separation from cursor placement, without a caller-wide pairwise
search. Widths reserve identities, including retired allocations and factory workspace; they
are not simultaneous qubit usage. Scheduling/resource/protocol admission stays separate.
-/
namespace FormalRV.QParamSpecSys.CursorSSA
open FormalRV.System.SysProg WholeTraceSSA

abbrev Cursor := Fin 6 → Nat

structure Certificate (env : String → Nat) (base width : Cursor) (ops : List SysOp) : Prop where
  ssa : WholeTraceSSA.check env ops = true
  bounded : Bounded env ops base width

theorem empty (env : String → Nat) (base : Cursor) : Certificate env base 0 [] := by
  constructor
  · apply WholeTraceSSA.complete
    simp [identities, allocations, ProtocolSSA.writes]
  · intro key member
    simp [identities, allocations, ProtocolSSA.writes] at member

/-- The only separation premise is the compiler's cursor advance. -/
theorem append {env : String → Nat} {base leftWidth rightWidth : Cursor}
    {left right : List SysOp} (a : Certificate env base leftWidth left)
    (b : Certificate env (base + leftWidth) rightWidth right) :
    Certificate env base (leftWidth + rightWidth) (left ++ right) := by
  have apart := bounded_disjoint a.bounded b.bounded (fun _ ↦ Nat.le_refl _)
  constructor
  · apply WholeTraceSSA.append_checked a.ssa b.ssa
    · intro key hl hr
      exact apart (List.mem_append_left _ (List.mem_map.mpr ⟨key, hl, rfl⟩))
        (List.mem_append_left _ (List.mem_map.mpr ⟨key, hr, rfl⟩))
    · intro key hl hr
      exact apart (List.mem_append_right _ (List.mem_map.mpr ⟨key, hl, rfl⟩))
        (List.mem_append_right _ (List.mem_map.mpr ⟨key, hr, rfl⟩))
  · intro key member
    have grouped : key ∈ identities env ([left, right].flatMap id) := by simpa using member
    obtain ⟨ops, which, inside⟩ := (WholeTraceSSA.mem_flatMap env _ id key).mp grouped
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl
    · have bound := a.bounded key inside
      change base key.space ≤ key.index ∧
        key.index < base key.space + (leftWidth key.space + rightWidth key.space)
      unfold Inside at bound
      omega
    · have bound := b.bounded key inside
      change base key.space + leftWidth key.space ≤ key.index ∧
        key.index < base key.space + leftWidth key.space + rightWidth key.space at bound
      change base key.space ≤ key.index ∧
        key.index < base key.space + (leftWidth key.space + rightWidth key.space)
      omega

structure Block where
  width : Cursor
  ops : List SysOp

def total (blocks : List Block) : Cursor := (blocks.map Block.width).sum
def trace (blocks : List Block) : List SysOp := blocks.flatMap Block.ops

/-- Local proofs are supplied once, at the cursor constructed from preceding widths. -/
inductive Placed (env : String → Nat) : Cursor → List Block → Prop
  | nil (base) : Placed env base []
  | cons {base block rest} (head : Certificate env base block.width block.ops)
      (tail : Placed env (base + block.width) rest) : Placed env base (block :: rest)

theorem Placed.certified {env : String → Nat} {base : Cursor} {blocks : List Block}
    (placed : Placed env base blocks) : Certificate env base (total blocks) (trace blocks) := by
  induction placed with
  | nil base => exact empty env base
  | cons head tail ih => simpa [total, trace] using append head ih

theorem Placed.append {env : String → Nat} {base : Cursor} {left right : List Block}
    (a : Placed env base left) (b : Placed env (base + total left) right) :
    Placed env base (left ++ right) := by
  induction a with
  | nil base => simpa [total] using b
  | @cons base block rest head tail ih =>
      apply Placed.cons head
      apply ih
      simpa [total, add_assoc] using b

/-- A composed subtree has exactly the same local interface as one gadget. -/
theorem Placed.encapsulate {env : String → Nat} {base : Cursor} {blocks : List Block}
    (placed : Placed env base blocks) :
    Placed env base [⟨total blocks, trace blocks⟩] :=
  .cons placed.certified (.nil _)

def localCheck (env : String → Nat) (base : Cursor) (block : Block) : Bool :=
  WholeTraceSSA.check env block.ops &&
    (identities env block.ops).all (fun key ↦ decide
      (base key.space ≤ key.index ∧ key.index < base key.space + block.width key.space))

theorem localCheck_iff (env : String → Nat) (base : Cursor) (block : Block) :
    localCheck env base block = true ↔ Certificate env base block.width block.ops := by
  simp only [localCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.ssa, h.bounded⟩⟩

def check (env : String → Nat) (base : Cursor) : List Block → Bool
  | [] => true
  | block :: rest => localCheck env base block && check env (base + block.width) rest

theorem check_sound {env : String → Nat} {base : Cursor} {blocks : List Block}
    (accepted : check env base blocks = true) : Placed env base blocks := by
  induction blocks generalizing base with
  | nil => exact .nil base
  | cons block rest ih =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp accepted
      exact .cons ((localCheck_iff _ _ _).mp head) (ih tail)

theorem check_complete {env : String → Nat} {base : Cursor} {blocks : List Block}
    (placed : Placed env base blocks) : check env base blocks = true := by
  induction placed with
  | nil => rfl
  | cons head tail ih =>
      exact Bool.and_eq_true_iff.mpr ⟨(localCheck_iff _ _ _).mpr head, ih⟩

def assemble {α : Type} (width : α → Cursor) (body : Cursor → α → List SysOp)
    (base : Cursor) : List α → List Block
  | [] => []
  | client :: rest => ⟨width client, body base client⟩ ::
      assemble width body (base + width client) rest

theorem assemble_total {α : Type} (width : α → Cursor) (body : Cursor → α → List SysOp)
    (base : Cursor) (clients : List α) :
    total (assemble width body base clients) = (clients.map width).sum := by
  induction clients generalizing base with
  | nil => rfl
  | cons client rest ih => simpa [assemble, total] using congrArg (width client + ·) (ih _)

/-- This rule quantifies over arbitrary parameters, changing widths and arbitrary call counts.
A nested child's exported certificate discharges the same local premise. -/
theorem assemble_placed {α : Type} {env : String → Nat} {width : α → Cursor}
    {body : Cursor → α → List SysOp} {clients : List α} (base : Cursor)
    (locals : ∀ client ∈ clients, ∀ cursor,
      Certificate env cursor (width client) (body cursor client)) :
    Placed env base (assemble width body base clients) := by
  induction clients generalizing base with
  | nil => exact .nil base
  | cons client rest ih =>
      apply Placed.cons (locals client (by simp) base)
      exact ih _ (fun client member ↦ locals client (by simp [member]))

theorem assembled_certificate {α : Type} {env : String → Nat} {width : α → Cursor}
    {body : Cursor → α → List SysOp} {clients : List α} (base : Cursor)
    (locals : ∀ client ∈ clients, ∀ cursor,
      Certificate env cursor (width client) (body cursor client)) :
    Certificate env base (clients.map width).sum
      (trace (assemble width body base clients)) := by
  simpa only [assemble_total] using (assemble_placed base locals).certified

/-- Scheduling can reorder operations without reopening local uniqueness proofs. -/
theorem scheduled {env : String → Nat} {base : Cursor} {blocks : List Block}
    {ops : List SysOp} (placed : Placed env base blocks) (coverage : (trace blocks).Perm ops) :
    WholeTraceSSA.check env ops = true :=
  WholeTraceSSA.reordered_checked coverage placed.certified.ssa

/-- Attach the constructed local proof to the complete original system source expansion. -/
theorem source_linked {globals : Materialize.Bindings} {gadgets : List SysGadget}
    {source : SysProg} {fuel : Nat} {raw : List SysOp} {base : Cursor} {blocks : List Block}
    (expanded : Materialize.materialize fuel globals gadgets source = some raw)
    (placed : Placed (Materialize.envOf globals) base blocks)
    (coverage : (trace blocks).Perm raw) :
    Materialize.Expands gadgets globals [] [] 0 source raw ∧
      (WholeTraceSSA.allocations (Materialize.envOf globals) raw).Nodup ∧
      (ProtocolSSA.writes (Materialize.envOf globals) raw).Nodup :=
  WholeTraceSSA.source_linked expanded (scheduled placed coverage)

#verify_clean empty
#verify_clean append
#verify_clean Placed.certified
#verify_clean Placed.append
#verify_clean Placed.encapsulate
#verify_clean localCheck_iff
#verify_clean check_sound
#verify_clean check_complete
#verify_clean assemble_total
#verify_clean assemble_placed
#verify_clean assembled_certificate
#verify_clean scheduled
#verify_clean source_linked
end FormalRV.QParamSpecSys.CursorSSA
