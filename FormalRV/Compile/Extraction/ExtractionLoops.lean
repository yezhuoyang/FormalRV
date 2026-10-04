import FormalRV.Compile.Extraction.ExtractionSequence
import FormalRV.Compile.System.Protocol.SystemCheckAddressing

/-! Source control-flow projection for direct extraction, with lexical loop environments.
This is a restricted source semantics: skip, sequence, finite ranges, extraction and decode.
Calls, guards and every other statement are refused. The soundness theorem retains a derivation
from the original source tree, rather than asserting that its spine was already flat.
Quantum recognition, physical scheduling, resources and SSA reuse the existing validators.
The evaluator is the existing scalar `IdxExpr.eval`, with its explicit total environment.
-/
namespace FormalRV.Compile.ExtractionLoops
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

-- An empty array environment must never silently stand in for a source table input.
def scalar : IdxExpr → Bool
  | .lit _ | .var _ => true
  | .add a b | .sub a b | .mul a b | .pow a b | .div a b | .mod a b => scalar a && scalar b
  | .arr _ _ | .tableMax _ _ => false
  | .ifLt _ _ _ _ | .recBand _ _ _ => false

def siteIndices (value : ExtractSite) : List IdxExpr :=
  [value.eblk.blk, value.eblk.log, value.edst.lo, value.edst.hi] ++
    value.eanc.toList.flatMap (fun b ↦ [b.lo, b.hi]) ++
    value.eparents.toList.flatten.flatMap (fun f ↦ [f.patch, f.logical])

def bind (env : String → Nat) (name : String) (value : Nat) : String → Nat :=
  fun key ↦ if key = name then value else env key

def band (env : String → Nat) (value : Band) : Band :=
  ⟨.lit (value.lo.eval env), .lit (value.hi.eval env)⟩

-- Grounding closes every index, so the output factor belongs to the flat, depth-zero scope.
def factor (env : String → Nat) (value : LFactor) : LFactor :=
  { value with
    patch := .lit (value.patch.eval env)
    logical := .lit (value.logical.eval env)
    boundDepth := 0 }

theorem factor_meaning (env target : String → Nat) (value : LFactor) :
    ((factor env value).lfam, (factor env value).patch.eval target,
      (factor env value).logical.eval target, (factor env value).lkind) =
      (value.lfam, value.patch.eval env, value.logical.eval env, value.lkind) := rfl

def site (env : String → Nat) (value : ExtractSite) : ExtractSite :=
  { value with
    eblk := { value.eblk with
      blk := .lit (value.eblk.blk.eval env)
      log := .lit (value.eblk.log.eval env) }
    edst := band env value.edst
    eanc := value.eanc.map (band env)
    eparents := value.eparents.map (List.map (factor env)) }

def leaf (env : String → Nat) : Stmt → Option Stmt
  | .extract rounds (some value) =>
      if (rounds :: siteIndices value).all scalar then
        some (.extract (.lit (rounds.eval env)) (site env value)) else none
  | .decode rounds (some (.cSyn, value)) =>
      if [rounds, value.lo, value.hi].all scalar then
        some (.decode (.lit (rounds.eval env)) (some (.cSyn, band env value))) else none
  | _ => none

/-- Bounds belong to the enclosing scope, including when an inner binder shadows its name. -/
def iterations (env : String → Nat) (lo hi : IdxExpr) : List Nat :=
  (List.range (hi.eval env - lo.eval env)).map (fun offset ↦ lo.eval env + offset)

inductive Executes : (String → Nat) → Prog → List Prog → Prop
  | skip (env) : Executes env .skip []
  | stmt {env input output} (grounded : leaf env input = some output) :
      Executes env (.stmt input) [.stmt output]
  | seq {env left right xs ys} (first : Executes env left xs)
      (second : Executes env right ys) : Executes env (.seq left right) (xs ++ ys)
  | range {env name lo hi body} {chunks : List (List Prog)}
      (supported : (scalar lo && scalar hi) = true)
      (length : (iterations env lo hi).length = chunks.length)
      (each : ∀ i (hv : i < (iterations env lo hi).length) (hc : i < chunks.length),
        Executes (bind env name (iterations env lo hi)[i]) body chunks[i]) :
      Executes env (.forRange name lo hi body) chunks.flatten

def expand (env : String → Nat) : Prog → Option (List Prog)
  | .skip => some []
  | .stmt input => do return [.stmt (← leaf env input)]
  | .seq left right => do return (← expand env left) ++ (← expand env right)
  | .forRange name lo hi body => do
      if !(scalar lo && scalar hi) then none else
      return (← (iterations env lo hi).mapM
        (fun value ↦ expand (bind env name value) body)).flatten
  | .call _ _ | .guard _ _ => none

theorem expand_sound {env : String → Nat} {input : Prog} {output : List Prog}
    (accepted : expand env input = some output) : Executes env input output := by
  induction input generalizing env output with
  | skip => cases Option.some.inj accepted; exact .skip env
  | stmt instruction =>
      obtain ⟨out, grounded, equal⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj equal
      exact .stmt grounded
  | seq left right ihLeft ihRight =>
      obtain ⟨xs, hx, rest⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨ys, hy, equal⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj equal
      exact .seq (ihLeft hx) (ihRight hy)
  | forRange name lo hi body ih =>
      simp only [expand] at accepted
      split at accepted
      · contradiction
      rename_i supported
      have bounds : (scalar lo && scalar hi) = true := by simpa using supported
      obtain ⟨chunks, hc, equal⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj equal
      have paired := SystemCheckAddressing.mapM_exact _ _ _ hc
      exact .range bounds paired.length_eq (fun _ hv hc ↦ ih (paired.get hv hc))
  | call | guard => contradiction

def sequence (instructions : List Prog) : Prog := instructions.foldr .seq .skip

private theorem mapM_complete {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (paired : List.Forall₂ (fun x y ↦ f x = some y) xs ys) : xs.mapM f = some ys := by
  induction paired with
  | nil => rfl
  | cons head _ ih => simp only [List.mapM_cons, head, ih]; rfl

/-- The projection also accepts every derivation of the stated restricted source semantics. -/
theorem expand_complete {env : String → Nat} {input : Prog} {output : List Prog}
    (run : Executes env input output) : expand env input = some output := by
  induction run with
  | skip => rfl
  | stmt grounded => simp [expand, grounded]
  | seq _ _ ihLeft ihRight => simp [expand, ihLeft, ihRight]
  | @range env name lo hi body chunks supported length each ih =>
      have paired : List.Forall₂ (fun value chunk ↦
          expand (bind env name value) body = some chunk) (iterations env lo hi) chunks :=
        List.forall₂_of_length_eq_of_get length (fun i hv hc ↦ ih i hv hc)
      have mapped := mapM_complete paired
      simp only [expand, supported, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mapped]
      rfl

theorem executes_unique {env : String → Nat} {input : Prog} {xs ys : List Prog}
    (left : Executes env input xs) (right : Executes env input ys) : xs = ys :=
  Option.some.inj ((expand_complete left).symm.trans (expand_complete right))

/-- A proof for one arbitrary iteration composes without enumerating parameter values. -/
theorem range_of_local (env : String → Nat) (name : String) (lo hi : IdxExpr) (body : Prog)
    (traces : Nat → List Prog) (supported : (scalar lo && scalar hi) = true)
    (locals : ∀ value ∈ iterations env lo hi,
      expand (bind env name value) body = some (traces value)) :
    expand env (.forRange name lo hi body) =
      some ((iterations env lo hi).flatMap traces) := by
  apply expand_complete
  rw [List.flatMap_def]
  apply Executes.range supported (by simp)
  intro i hv hc
  simpa only [List.getElem_map] using
    expand_sound (locals (iterations env lo hi)[i] (List.getElem_mem hv))

theorem sequence_spine {env : String → Nat} {input : Prog} {output : List Prog}
    (run : Executes env input output) : (sequence output).spine = output := by
  have leaves : ∀ p ∈ output, ∃ statement, p = .stmt statement := by
    induction run with
    | skip => simp
    | stmt => simp
    | seq _ _ ihLeft ihRight =>
        intro p hp
        exact (List.mem_append.mp hp).elim (ihLeft p) (ihRight p)
    | range supported length each ih =>
        intro p hp
        obtain ⟨chunk, member, hp⟩ := List.mem_flatten.mp hp
        obtain ⟨i, hc, rfl⟩ := List.mem_iff_getElem.mp member
        exact ih i (by omega) hc p hp
  clear run
  induction output with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨statement, rfl⟩ := leaves head (by simp)
      simpa [sequence, Prog.spine] using ih (fun p hp ↦ leaves p (by simp [hp]))

def normalized (source : File) (instructions : List Prog) : File :=
  { source with body := sequence instructions }

/-- Successful expansion preserves the original source control flow and exact leaf coverage. -/
theorem source_link {source : File} {env : String → Nat} {instructions : List Prog}
    (accepted : expand env source.body = some instructions) :
    Executes env source.body instructions ∧ (normalized source instructions).body.spine =
      instructions := ⟨expand_sound accepted, sequence_spine (expand_sound accepted)⟩

/-- Complete coverage links the actual original loop tree to the recognized output regions. -/
theorem checked_source {source : File} {env : String → Nat} {instructions : List Prog}
    {code : CodeBlock} {timing : FormalRV.QParamSpecSys.SysParams}
    {parts : List ExtractionSequence.Region} {ops : List FormalRV.System.SysProg.SysOp}
    (expanded : expand env source.body = some instructions)
    (accepted : ExtractionSequence.check (normalized source instructions) code timing env
      parts ops = true) :
    Executes env source.body (parts.flatMap (fun part ↦ part.request.instructions)) := by
  obtain ⟨run, spine⟩ := source_link expanded
  have covered := (ExtractionSequence.checked_coverage accepted).2.1
  rw [spine] at covered
  exact covered ▸ run

#verify_clean expand_sound
#verify_clean factor_meaning
#verify_clean expand_complete
#verify_clean executes_unique
#verify_clean range_of_local
#verify_clean sequence_spine
#verify_clean source_link
#verify_clean checked_source
end FormalRV.Compile.ExtractionLoops
