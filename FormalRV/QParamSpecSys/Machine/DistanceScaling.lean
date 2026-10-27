import Lean
import FormalRV.QParamSys.Parser

/-!
# Machine times that grow with the code distance

Owner rule (2026-10-26). A construction that runs a paper's program at a code distance `d` other
than the paper's own `d₀` (the Fixed studies) prices every machine time that grows with the
distance at `d`, from the paper's machine of record at `d₀`:

* **Decode.** A decode's compute latency is the paper's `t₀` times `(d/d₀)³`, rounded up to a
  nanosecond: the syndrome volume of a `d`-round window at a fixed decoder speed (Skoric et al.,
  arXiv:2209.08552; Higgott and Gidney, arXiv:2303.15933). A declared model
  `decoder_latency_model: c + 1000*n/b ns` has the same compute term, `c = decoder_latency_ns`.
* **Decoder input.** `decoder_bandwidth`, and the model's rate `b`, is one patch's syndrome per
  1 µs round: `d² − 1` bits per µs.
* **Distilled states.** A factory whose output leaves it in the data code takes a whole number of
  lattice-surgery periods of `d` rounds, so its latency, and `magic_state_latency_ns`, is `t₀·d/d₀`
  exactly.
* **Cultivated states.** A factory whose state ends in a code of its own distance (cultivation)
  keeps `t₀`.

The board, decoder count, factory count and bandwidths stay the construction's choice, and the VM
judges the listing against them. A decoder unit keeps the paper distance's speed, so a construction
gives each patch enough decoders to keep pace with the longer decode; the compiler and the VM refuse
the listing otherwise.

`machine_times NAME from "<.machine>"` reads a machine file at elaboration. As for
`runtime_services`, parsing is an elaboration boundary: the reader below runs once, and every
theorem about the resulting term is checked by the kernel. Each Fixed study proves
`DistanceLaw.Holds` of every machine it compiles on, by `decide`, in its
`Resource/Runtime/DistanceLaw.lean`. Lake does not track the files those modules read, so CI
elaborates them directly (`lake env lean`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecSys

open FormalRV.QParamSys.Parser

/-- The times of a machine file that depend on the code distance. -/
structure MachineTimes where
  decoderLatencyNs : ℕ
  decoderBandwidth : ℕ
  /-- `decoder_latency_model: c + 1000*n/b ns` as `(c, b)`; `none` without the field. -/
  latencyModel : Option (ℕ × ℕ)
  magicStateLatencyNs : ℕ
  /-- Each `spec factory…` contract's `latency` in ns, in file order. -/
  factoryLatencies : List (String × ℕ)
  deriving Repr, DecidableEq

/-- `⌈t₀·d³/d₀³⌉`. -/
def cubeScaled (t₀ d₀ d : ℕ) : ℕ := (t₀ * d ^ 3 + d₀ ^ 3 - 1) / d₀ ^ 3

/-- A construction's distance `d`, its paper's `d₀`, and the factory contracts that cultivate their
state. -/
structure DistanceLaw where
  d₀ : ℕ
  d : ℕ
  cultivated : List String := []

namespace DistanceLaw

/-- The rule above, field by field, for the paper's machine `paper` and the construction's `m`. -/
def check (law : DistanceLaw) (paper m : MachineTimes) : Bool :=
  m.decoderLatencyNs == cubeScaled paper.decoderLatencyNs law.d₀ law.d &&
  paper.decoderBandwidth == law.d₀ ^ 2 - 1 && m.decoderBandwidth == law.d ^ 2 - 1 &&
  (match paper.latencyModel, m.latencyModel with
    | none, none => true
    | some (c₀, b₀), some (c, b) =>
      c₀ == paper.decoderLatencyNs && b₀ == paper.decoderBandwidth &&
        c == m.decoderLatencyNs && b == m.decoderBandwidth
    | _, _ => false) &&
  m.magicStateLatencyNs * law.d₀ == paper.magicStateLatencyNs * law.d &&
  paper.factoryLatencies.map (·.1) == m.factoryLatencies.map (·.1) &&
  (paper.factoryLatencies.zip m.factoryLatencies).all fun (f₀, f) =>
    if law.cultivated.contains f₀.1 then f.2 == f₀.2 else f.2 * law.d₀ == f₀.2 * law.d

/-- `m` prices every distance-dependent time at `law.d` from the paper's machine `paper` at
`law.d₀`. -/
def Holds (law : DistanceLaw) (paper m : MachineTimes) : Prop := law.check paper m = true

instance (law : DistanceLaw) (paper m : MachineTimes) : Decidable (law.Holds paper m) :=
  inferInstanceAs (Decidable (_ = true))

end DistanceLaw

namespace MachineTimes

/-- The items of a `{ key: value unit, … }` clause, trimmed. -/
private def braceItems (line : String) : List String :=
  (((((tr line).splitOn "{").getD 1 "").splitOn "}").headD "").splitOn "," |>.map tr

private def latencyModelOf (src : String) : Except String (Option (ℕ × ℕ)) :=
  let items := match (splitLines src).find? (fun l => (tr l).startsWith "machine {") with
    | some line => braceItems line
    | none => []
  match items.find? (·.startsWith "decoder_latency_model:") with
  | none => .ok none
  | some item =>
    let shape := s!"decoder_latency_model: not of the form `c + 1000*n/b ns`: {item}"
    match (item.splitOn " ").filter (· ≠ "") with
    | [_, c, "+", rate, "ns"] =>
      let b := if rate.startsWith "1000*n/" then (rate.drop 7).toString.toNat? else none
      match c.toNat?, b with
      | some c, some b => .ok (some (c, b))
      | _, _ => .error shape
    | _ => .error shape

/-- Each `spec factory…:` contract's `latency: N ns`, in file order. -/
private def factoryLatenciesOf : List String → Except String (List (String × ℕ))
  | [] => .ok []
  | l :: rest =>
    let l := tr l
    if l.startsWith "spec factory" && l.endsWith ":" then
      let name := tr ((l.drop 5).toString.dropEnd 1).toString
      match rest with
      | [] => .error s!"spec {name}: missing its resource clause"
      | r :: rest' =>
        match (braceItems r).find? (·.startsWith "latency:") with
        | none => .error s!"spec {name}: no latency"
        | some item =>
          match (item.splitOn " ").filter (· ≠ "") with
          | [_, v, "ns"] =>
            match v.toNat?, factoryLatenciesOf rest' with
            | some t, .ok tail => .ok ((name, t) :: tail)
            | none, _ => .error s!"spec {name}: latency is not a whole number of ns"
            | _, .error e => .error e
          | _ => .error s!"spec {name}: latency is not written in ns"
    else factoryLatenciesOf rest

/-- A machine file's distance-dependent times, or the first field it lacks. -/
def parse (src : String) : Except String MachineTimes := do
  let field (name unit : String) : Except String ℕ :=
    match machineField src name unit with
    | some v => .ok v
    | none => .error s!"machine: no field `{name}` in {unit}"
  return {
    decoderLatencyNs := ← field "decoder_latency_ns" "ns"
    decoderBandwidth := ← field "decoder_bandwidth" "bits/us"
    latencyModel := ← latencyModelOf src
    magicStateLatencyNs := ← field "magic_state_latency_ns" "ns"
    factoryLatencies := ← factoryLatenciesOf ((splitLines src).filter (fun l => tr l ≠ "")) }

end MachineTimes

open Lean Elab Command in
/-- Define `NAME : MachineTimes`, the distance-dependent times of a machine file. -/
elab "machine_times " name:ident " from " path:str : command => do
  let text ← liftM (m := IO) (IO.FS.readFile path.getString)
  match MachineTimes.parse text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok t =>
    let model ← match t.latencyModel with
      | none => `(none)
      | some (c, b) => `(some ($(quote c), $(quote b)))
    let factories ← t.factoryLatencies.toArray.mapM fun (n, v) => `(($(quote n), $(quote v)))
    elabCommand (← `(def $name : MachineTimes :=
      { decoderLatencyNs := $(quote t.decoderLatencyNs)
        decoderBandwidth := $(quote t.decoderBandwidth)
        latencyModel := $model
        magicStateLatencyNs := $(quote t.magicStateLatencyNs)
        factoryLatencies := [$factories,*] }))

end FormalRV.QParamSpecSys
