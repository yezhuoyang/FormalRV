import FormalRV.Resource.Runtime.Spec

/-!
# Reading written runtime specifications

A layer's runtime is the longest path of its exact program under the durations it assumes for
its primitives (`LongestPath.longestPath`). The assumptions are a `.services` file: a tick and
one exact duration per service, nothing else. Finite limits (capacities, factories, batch
supplies) are not this layer's assumptions; they are the System layer's.

`runtime_services NAME from "<.services file>"` defines `NAME : Contract`;
`runtime_bound NAME from "<.runtime file>"` defines `NAME : ℚ`, the written bound in
nanoseconds. Parsing is an elaboration boundary, as for `sys_contract_fields`: the files are
read once by the parser below, and every theorem about the resulting terms is checked by the
kernel. The OCaml reader of the same files is
`compiler/analysis/system_sensitivity/hierarchical_runtime/runtime_spec.ml`; both refuse a
missing or repeated tick, negative or non-integral-tick durations, units other than ns,
repeated services and any limit field.

Service order follows the file, after the ideal service 0.
-/

set_option autoImplicit false

namespace FormalRV.Resource.Runtime

namespace WrittenSpec

/-- A nonnegative rational `num / den` in nanoseconds. -/
structure Exact where
  num : ℕ
  den : ℕ
  deriving Repr

def Exact.parse (w : String) : Except String Exact :=
  match w.splitOn "/" with
  | [n] => match n.toNat? with
    | some v => .ok ⟨v, 1⟩
    | none => .error s!"not an exact nonnegative number: {w}"
  | [n, d] => match n.toNat?, d.toNat? with
    | some v, some e => if e = 0 then .error s!"zero denominator: {w}" else .ok ⟨v, e⟩
    | _, _ => .error s!"not an exact nonnegative number: {w}"
  | _ => .error s!"not an exact nonnegative number: {w}"

/-- `x / tick` as a whole number of ticks, or an error. -/
def Exact.ticks (x tick : Exact) : Except String ℕ :=
  let n := x.num * tick.den
  let d := x.den * tick.num
  if d = 0 then .error "zero tick" else if n % d = 0 then .ok (n / d)
  else .error "a duration is not a whole number of ticks"

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

def lines (text : String) : List String :=
  ((text.replace "\r" "").splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (· ≠ "")

def ns : List String → Except String Exact
  | [v, "ns"] => Exact.parse v
  | [_, u] => .error s!"unit {u} is not ns"
  | _ => .error "expected `<value> ns`"

/-- The parsed services: the tick and the services in order. -/
structure Parsed where
  tick : Exact
  services : List (String × Exact)

def parse (text : String) : Except String Parsed := do
  let mut tick : Option Exact := none
  let mut services : List (String × Exact) := []
  for l in lines text do
    match words l with
    | ["services", _] => pure ()
    | "tick" :: rest =>
      if tick.isSome then throw "duplicate tick"
      let t ← ns rest
      if t.num = 0 then throw "tick must be positive"
      tick := some t
    | "service" :: name :: rest =>
      if services.any (·.1 = name) then throw s!"duplicate service {name}"
      let d ← ns rest
      services := services ++ [(name, d)]
    | "assumption" :: _ => pure ()
    | w :: _ => throw s!"unknown services line (limits are System assumptions): {w}"
    | [] => pure ()
  match tick with
  | none => throw "missing tick"
  | some t => return ⟨t, services⟩

/-- The bound line of a `.runtime` file. -/
def parseBound (text : String) : Except String Exact := do
  let bounds := (lines text).filterMap (fun l => match words l with
    | "bound" :: rest => some rest
    | _ => none)
  match bounds with
  | [b] => ns b
  | [] => throw "missing bound"
  | _ => throw "duplicate bound"

end WrittenSpec

open Lean Elab Command WrittenSpec in
/-- Define the contract of a services file: its tick and its services' durations in ticks,
with no limits. -/
elab "runtime_services " name:ident " from " path:str : command => do
  let text ← liftM (m := IO) (IO.FS.readFile path.getString)
  match parse text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok p =>
    let mut items : Array (TSyntax `term) := #[]
    for (n, d) in p.services do
      match d.ticks p.tick with
      | .error e => throwError "{path.getString}: service {n}: {e}"
      | .ok k => items := items.push (← `(({ ticks := $(quote k), cap := none, ccz := false } : Service)))
    let tn := quote p.tick.num
    let td := quote p.tick.den
    elabCommand (← `(def $name : Contract :=
      { tickNs := (($tn : ℚ) / ($td : ℚ)), services := Contract.ideal :: [$items,*], factory := none }))

open Lean Elab Command WrittenSpec in
/-- Define the written bound (nanoseconds) of a `.runtime` file. -/
elab "runtime_bound " name:ident " from " path:str : command => do
  let text ← liftM (m := IO) (IO.FS.readFile path.getString)
  match parseBound text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok b =>
    let bn := quote b.num
    let bd := quote b.den
    elabCommand (← `(def $name : ℚ := (($bn : ℚ) / ($bd : ℚ))))

end FormalRV.Resource.Runtime
