import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Executable registration of checked calls. The key includes the exact scalar expressions,
time unit, caller bindings, active stack and offset. The machine, gadget table and resource
specifications are indices of the registry type; they cannot be replaced during lookup.
This stores proofs supplied by the prover, not unchecked compiler summaries. -/
namespace FormalRV.QParamSpecSys.CallProofRegistry
open FormalRV.System.SysProg FormalRV.QEC.Parametric
open SourceServices Materialize MachineContract
set_option autoImplicit false

structure Key where
  locals : Bindings
  active : List String
  offset : Nat
  name : String
  args : List IdxExpr
  startValue : IdxExpr
  startUnit : TimeUnit
  deriving DecidableEq

def Key.program (key : Key) : SysProg :=
  .call key.name key.args ⟨key.startValue, key.startUnit⟩

structure Entry (timing : SysParams) (gadgets : List SysGadget) (globals : Bindings)
    (fields : List (String × Nat)) (extra : Axis → SysOp → Nat) where
  key : Key
  block : Block timing gadgets globals fields extra
    key.locals key.active key.offset key.program

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : Axis → SysOp → Nat}

/-- Infer the complete lookup key from the type of an existing local call proof. -/
def Entry.ofBlock {locals : Bindings} {active : List String} {offset : Nat}
    {name : String} {args : List IdxExpr} {time : Time}
    (block : Block timing gadgets globals fields extra locals active offset (.call name args time)) :
    Entry timing gadgets globals fields extra :=
  ⟨⟨locals, active, offset, name, args, time.value, time.unit⟩, block⟩

/-- Only equality of the complete key authorizes transporting a saved proof. -/
def lookup (entries : List (Entry timing gadgets globals fields extra)) (key : Key) :
    Option (Block timing gadgets globals fields extra
      key.locals key.active key.offset key.program) :=
  match entries with
  | [] => none
  | entry :: rest =>
    if same : entry.key = key then
      some (same ▸ entry.block)
    else lookup rest key

/-- Adapt a finite collection of saved call proofs to the canonical caller assembler. -/
def regions (entries : List (Entry timing gadgets globals fields extra)) :
    ProvenRegions timing gadgets globals fields extra
  | locals, active, offset, .call name args time =>
    lookup entries ⟨locals, active, offset, name, args, time.value, time.unit⟩
  | _, _, _, _ => none

theorem lookup_head (entry : Entry timing gadgets globals fields extra)
    (rest : List (Entry timing gadgets globals fields extra)) :
    lookup (entry :: rest) entry.key = some entry.block := by
  simp [lookup]

/-- Any registered call is found, regardless of preceding entries or duplicate keys. -/
theorem lookup_present (entries : List (Entry timing gadgets globals fields extra))
    (entry : Entry timing gadgets globals fields extra) (present : entry ∈ entries) :
    (lookup entries entry.key).isSome = true := by
  induction entries with
  | nil => simp at present
  | cons first rest ih =>
    simp only [lookup]
    split
    · rfl
    · apply ih
      rcases List.mem_cons.mp present with same | inside
      · subst first
        contradiction
      · exact inside

/-- Registration is enough for successful caller construction at any positive fuel. -/
theorem assemble_present (entries : List (Entry timing gadgets globals fields extra))
    (entry : Entry timing gadgets globals fields extra) (present : entry ∈ entries) (fuel : Nat) :
    (compileUsing timing gadgets globals fields extra (regions entries) (fuel + 1)
      entry.key.locals entry.key.active entry.key.offset entry.key.program).isSome = true := by
  have found := lookup_present entries entry present
  cases hit : lookup entries entry.key with
  | none => simp [hit] at found
  | some block =>
    have reused := compileUsing_hit (proved := regions entries) (fuel := fuel)
      (show regions entries entry.key.locals entry.key.active entry.key.offset
        entry.key.program = some block from hit)
    rw [reused]
    rfl

#verify_clean lookup_head
#verify_clean lookup_present
#verify_clean assemble_present
end FormalRV.QParamSpecSys.CallProofRegistry
