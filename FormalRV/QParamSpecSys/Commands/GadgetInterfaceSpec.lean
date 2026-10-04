import FormalRV.QParamSpecSys.Certificate.ParametricResourceSpec
import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Human-authored call boundaries. Parsing does not certify an implementation. `MemoryEvidence`
binds the public declaration to the existing source-linked local proof, without running it again.
Record declarations are retained for a separate protocol proof; memory evidence cannot certify them.
-/
namespace FormalRV.QParamSpecSys.GadgetInterfaceSpec
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSys.Parser
set_option autoImplicit false

structure Declaration where
  borrows : List Site
  privateSites : List Site
  returns : List Site
  privateQubits : IdxExpr
  reads : List RecordBand
  controls : List RecordBand
  writes : List RecordBand
  pending : List RecordBand
  decodes : List RecordBand
  deriving Repr, Lean.ToExpr

/-- Resolve the authored interface in the callee's lexical scope once. The result has literal
identities and can be used with the canonical physical-operation environment. -/
def Declaration.instantiate (declaration : Declaration) (env : String → Nat) : Declaration :=
  let site := fun (q : Site) ↦
    { q with idx := .lit (q.idx.eval env), hi := q.hi.map (fun e ↦ .lit (e.eval env)) }
  let band := fun (b : RecordBand) ↦
    { b with base := .lit (b.base.eval env), hi := .lit (b.hi.eval env) }
  ⟨declaration.borrows.map site, declaration.privateSites.map site,
    declaration.returns.map site, .lit (declaration.privateQubits.eval env),
    declaration.reads.map band, declaration.controls.map band, declaration.writes.map band,
    declaration.pending.map band, declaration.decodes.map band⟩

def parse (names : List String) (text : String) : Except String Declaration := do
  let text := text.trimAscii.toString
  unless text.startsWith "resource_interface {" && text.endsWith "}" do
    throw "expected closed resource_interface clause"
  let body := ((text.drop 20).toString.dropEnd 1).toString
  let mut entries : List (String × String) := []
  for item in body.splitOn ";" do
    let parts := item.splitOn ":"
    let key := (parts.headD "").trimAscii.toString
    let value := (String.intercalate ":" (parts.drop 1)).trimAscii.toString
    unless ["borrows", "private", "returns", "private_qubits", "reads", "controls", "writes",
        "pending", "decodes", "routing"].contains
        key && !value.isEmpty && !entries.any (fun p ↦ p.1 == key) do
      throw "unknown, duplicate, or empty interface field"
    entries := entries ++ [(key, value)]
  unless entries.length == 10 do throw "incomplete resource_interface"
  let get := fun key ↦ ((entries.find? (fun p ↦ p.1 == key)).map Prod.snd).getD ""
  unless get "routing" == "local" do throw "gadgets must establish their own routes: routing: local"
  let qubits ← ["borrows", "private", "returns"].mapM fun key ↦ do
    let some sites := parseSites (if get key == "none" then "" else get key)
      | throw "invalid interface qubit range"
    unless sites.all (fun s ↦ (s.reg == .data || s.reg == .anc) && s.pauli.isNone) do
      throw "interface qubits must be data or ancilla identities"
    unless ParameterScope.expressions names (sites.flatMap fun s ↦ [s.idx] ++ s.hi.toList) do
      throw "unbound interface qubit parameter"
    pure sites
  let records ← ["reads", "controls", "writes", "pending", "decodes"].mapM fun key ↦ do
    let some bands := parseBands (if get key == "none" then "" else get key)
      | throw "invalid interface record range"
    unless ParameterScope.expressions names (bands.flatMap fun b ↦ [b.base, b.hi]) do
      throw "unbound interface record parameter"
    pure bands
  let count ← ParametricResourceSpec.quantity "qubits" (get "private_qubits")
  unless ParameterScope.expressions names [count] do throw "unbound private_qubits parameter"
  return ⟨qubits[0]!, qubits[1]!, qubits[2]!, count,
    records[0]!, records[1]!, records[2]!, records[3]!, records[4]!⟩

/-- Read interfaces using an already parsed source's gadget lexical scopes. -/
def readParsed (file : SysFile) (source : String) : Except String (List (String × Declaration)) := do
  let resources := String.intercalate "\n" ((source.splitOn "\n").filter fun raw ↦
    !raw.trimAscii.toString.startsWith "resource_interface")
  let _ ← ParametricResourceSpec.readParsed file resources
  let mut scope := ""
  let mut result := []
  for raw in source.splitOn "\n" do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    if line.startsWith "spec " && line.endsWith ":" then
      scope := ((line.drop 5).toString.dropEnd 1).toString.trimAscii.toString
    else if line.startsWith "resource_interface" then
      unless raw.startsWith " " && !result.any (fun p ↦ p.1 == scope) do
        throw "orphan or duplicate resource_interface"
      let some gadget := file.gadgets.find? (fun g ↦ g.name == scope)
        | throw "resource_interface requires a matching gadget spec"
      let declaration ← parse (file.params ++ gadget.formals) line
      result := result ++ [(scope, declaration)]
    else if !line.startsWith "resource " then scope := ""
  return result

/-- Read interfaces in gadget lexical scopes. Existing resource readers still check all budgets. -/
def read (source : String) : Except String (List (String × Declaration)) := do
  let file ← parseFile source
  readParsed file source

theorem read_of_parsed (source : String) (file : SysFile)
    (parsed : parseFile source = .ok file) : read source = readParsed file source := by
  unfold read
  rw [parsed]
  rfl

open Lean Elab Command in
syntax "sys_gadget_interfaces " ident " from " str : command

open Lean Elab Command in
elab_rules : command
  | `(sys_gadget_interfaces $name:ident from $path:str) => do
    let source ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
    let declarations ← match read source with
      | .ok value => pure value
      | .error error => throwError "{error}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ name.getId
        levelParams := []
        type := toTypeExpr (List (String × Declaration))
        value := toExpr declarations
        hints := .regular 0
        safety := .safe })

open Lean Elab Command in
syntax "sys_public_resource_expressions " ident " from " str : command

open Lean Elab Command in
elab_rules : command
  | `(sys_public_resource_expressions $name:ident from $path:str) => do
    let source ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
    match read source with
    | .error error => throwError "{error}"
    | .ok _ => pure ()
    let stripped := String.intercalate "\n" ((source.splitOn "\n").filter fun raw ↦
      !raw.trimAscii.toString.startsWith "resource_interface")
    let expressions ← match ParametricResourceSpec.read stripped with
      | .ok value => pure value
      | .error error => throwError "{error}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ name.getId
        levelParams := []
        type := toTypeExpr (List (String × IdxExpr))
        value := toExpr expressions
        hints := .regular 0
        safety := .safe })

/-- Pure interface comparison. It neither expands a call nor interprets its operations. -/
structure Matches (declaration : Declaration) (env : String → Nat)
    (summary : CallMemory.Summary) : Prop where
  borrows : (Lifetimes.keysOf env 1 declaration.borrows).Perm summary.borrowed
  privateSites : (Lifetimes.keysOf env 1 declaration.privateSites).Perm summary.privateKeys
  returns : (Lifetimes.keysOf env 1 declaration.returns).Perm (summary.outputs.map (·.key))
  privateQubits : declaration.privateQubits.eval env = summary.privateSlots

/-- The existing local proof remains mandatory. Public interface claims are additional obligations.
Time, budget, physical refinement, release and readiness proofs are reused from `localProof`.
This is a memory interface certificate, not a protocol or service admission certificate. -/
structure MemoryEvidence (declaration : Declaration) (timing : SysParams) (env : String → Nat)
    (fields : List (String × Nat)) (name : String) (start finish : Nat)
    (ops : List SysOp) (actions : List CallMemory.Action) where
  localProof : CallContractAssembly.LocalProof timing env fields name start finish ops actions
  publicInterface : Matches declaration env
    (SourceServices.memorySummary localProof.storage localProof.memory)

/-- Clients can consume the saved local theorem directly; no checker is rerun. -/
def MemoryEvidence.reuse {declaration : Declaration} {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {actions : List CallMemory.Action}
    (evidence : MemoryEvidence declaration timing env fields name start finish ops actions) :=
  evidence.localProof

theorem MemoryEvidence.private_bound {declaration : Declaration} {timing : SysParams}
    {env : String → Nat} {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {actions : List CallMemory.Action}
    (evidence : MemoryEvidence declaration timing env fields name start finish ops actions) :
    declaration.privateQubits.eval env ≤ evidence.localProof.storage.budget.qubits := by
  rw [evidence.publicInterface.privateQubits]
  exact (Nat.sub_le _ _).trans evidence.localProof.memoryBound

#verify_clean MemoryEvidence.reuse
#verify_clean MemoryEvidence.private_bound
#verify_clean read_of_parsed
end FormalRV.QParamSpecSys.GadgetInterfaceSpec
