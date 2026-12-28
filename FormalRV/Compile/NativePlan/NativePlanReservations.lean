import FormalRV.Compile.NativePlan.NativePlanCoverage
import FormalRV.Compile.Lowering.Resources.ProgramRelocation
import FormalRV.Compile.Lowering.Resources.SymbolicBoundWalk

/-!
# Native loop allocator against the emitted body

This module checks the native loop allocator against its actual emitted body and four cursor spaces.
The existing symbolic bound certificates justify pitches (`pitchCheck`, `pitch_bound`,
`reservation`, `pitches`), and the existing scoped relocation defines placement (`loopCheck`,
`loop_placement`). Preparation widths (`preparationCheck`, `preparation_width`) and control-region
cursor seams are checked too; `localCheck`, `check` and `checkFile` are the gate. Measurement and
call leaf demands and source operand resolution are separate obligations.
-/

namespace FormalRV.Compile.NativePlanReservations
open NativeLoweringPlan NativePlanCoverage FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

def equalIndex (a b : IdxExpr) : Bool :=
  IndexNormalization.normalize (ArtifactSurface.foldIndex a) ==
    IndexNormalization.normalize (ArtifactSurface.foldIndex b)

theorem equalIndex_eval (accepted : equalIndex a b = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    a.eval env arrays = b.eval env arrays := by
  have same : IndexNormalization.normalize (ArtifactSurface.foldIndex a) =
      IndexNormalization.normalize (ArtifactSurface.foldIndex b) := by
    simpa [equalIndex] using accepted
  simpa only [IndexNormalization.normalize_correct, ArtifactSurface.foldIndex_correct] using
    congrArg (fun e : IdxExpr ↦ e.eval env arrays) same

def sameResources (a b : Resources) : Bool :=
  equalIndex a.syndrome b.syndrome && equalIndex a.physical b.physical &&
    equalIndex a.logical b.logical && equalIndex a.records b.records

def zero : Resources := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

def advance (start pitch : Resources) (trips : IdxExpr) : Resources :=
  let add base width := ArtifactSurface.foldIndex (.add base (.mul trips width))
  ⟨add start.syndrome pitch.syndrome, add start.physical pitch.physical,
    add start.logical pitch.logical, add start.records pitch.records⟩

def offsets (r : Resources) : ProgramRelocation.Offsets :=
  ⟨r.physical, r.logical, r.syndrome, r.records⟩

def pitchCheck (v : String) (lo hi demand pitch : IdxExpr) : Bool :=
  (SymbolicBoundWalk.boundOver v lo hi demand).any (equalIndex pitch)

theorem pitch_bound (accepted : pitchCheck v lo hi demand pitch = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i : Nat)
    (lower : lo.eval env arrays ≤ i) (upper : i < hi.eval env arrays) :
    demand.eval (Core.Symbolic.Env.update env v i) arrays ≤ pitch.eval env arrays := by
  cases found : SymbolicBoundWalk.boundOver v lo hi demand with
  | none => simp [pitchCheck, found] at accepted
  | some ceiling =>
    have same : equalIndex pitch ceiling = true := by
      simpa [pitchCheck, found] using accepted
    rw [equalIndex_eval same env arrays]
    exact (SymbolicBoundWalk.sound v lo hi demand ceiling found).2 env arrays i lower upper

theorem reservation (accepted : pitchCheck v lo hi demand pitch = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (i base : Nat)
    (inside : i < hi.eval env arrays - lo.eval env arrays) :
    (ResourcePitch.band base (pitch.eval env arrays) i
      (0, demand.eval (Core.Symbolic.Env.update env v (lo.eval env arrays + i)) arrays)).2 ≤
        base + (hi.eval env arrays - lo.eval env arrays) * pitch.eval env arrays :=
  ResourcePitch.bounded inside (pitch_bound accepted env arrays _ (by omega) (by omega))

def pitches (v : String) (lo hi : IdxExpr) (demand pitch : Resources) : Bool :=
  pitchCheck v lo hi demand.syndrome pitch.syndrome &&
    pitchCheck v lo hi demand.physical pitch.physical &&
    pitchCheck v lo hi demand.logical pitch.logical &&
    pitchCheck v lo hi demand.records pitch.records

def loopCheck (s : Step) (child : Plan) (v : String) (lo hi trip trips : IdxExpr)
    (body : Prog) : Bool :=
  s.loopPitch.any fun pitch ↦
    sameResources child.step.before.resources zero &&
    child.step.before.depth == s.before.depth + 1 &&
    pitches v lo hi child.step.after.resources pitch &&
    sameResources s.after.resources (advance s.before.resources pitch trips) &&
    body == ProgramRelocation.program (offsets (advance s.before.resources pitch trip))
      s.before.depth child.step.target

theorem loop_placement (accepted : loopCheck s child v lo hi trip trips body = true) :
    ∃ pitch, s.loopPitch = some pitch ∧
      pitches v lo hi child.step.after.resources pitch = true ∧
      sameResources s.after.resources (advance s.before.resources pitch trips) = true ∧
      body = ProgramRelocation.program (offsets (advance s.before.resources pitch trip))
        s.before.depth child.step.target := by
  cases found : s.loopPitch with
  | none => simp [loopCheck, found] at accepted
  | some pitch =>
    simp only [loopCheck, found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at accepted
    exact ⟨pitch, rfl, accepted.1.1.2, accepted.1.2, accepted.2⟩

def preparationCheck (s : Step) (width : Nat) : Bool :=
  match s.target.spine with
  | .stmt (.alloc .logical band) :: _ =>
    let finish := .add s.before.resources.logical (.lit width)
    equalIndex band.lo s.before.resources.logical && equalIndex band.hi finish &&
      sameResources s.after.resources { s.before.resources with logical := finish }
  | _ => false

theorem preparation_width (accepted : preparationCheck s width = true)
    (actual : s.target.spine = .stmt (.alloc .logical band) :: rest)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    band.lo.eval env arrays = s.before.resources.logical.eval env arrays ∧
      band.hi.eval env arrays = s.before.resources.logical.eval env arrays + width ∧
      band.hi.eval env arrays - band.lo.eval env arrays = width := by
  simp only [preparationCheck, actual, Bool.and_eq_true] at accepted
  have lower := equalIndex_eval accepted.1.1 env arrays
  have upper := equalIndex_eval accepted.1.2 env arrays
  simp only [nexpr_eval] at upper
  exact ⟨lower, upper, by omega⟩

def localCheck (p : Plan) : Bool :=
  let s := p.step
  match s.source, p.children with
  | .forRange v _ _ _, [child] | .forRangeH v _ _ _, [child] =>
    match s.target with
    | .forRange _ lo hi body => loopCheck s child v lo hi (.sub (.var v) lo) (.sub hi lo) body
    | _ => false
  | .forRangeDown v _ _, [child] => match s.target with
    | .forRange counter (.lit 0) hi (.forRange _ _ _ body) =>
      loopCheck s child v (.lit 0) hi (.var counter) hi body
    | _ => false
  | .prepMagic .cczState _, [] => preparationCheck s 3
  | .prepAutoCcz _, [] => preparationCheck s 9
  | .prepMagic _ _, [] => preparationCheck s 1
  | .embed _ _, [child] | .cond _ _, [child] | .ite _ _ _, [child] =>
    sameResources s.before.resources child.step.before.resources &&
      sameResources s.after.resources child.step.after.resources
  | .ite _ _ _, [a, b] =>
    sameResources s.before.resources a.step.before.resources &&
      sameResources a.step.after.resources b.step.before.resources &&
      sameResources s.after.resources b.step.after.resources
  | _, _ => true

noncomputable def check (p : Plan) : Bool := (nodes p).all localCheck

noncomputable def checkFile (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) : Bool :=
  NativePlanCoverage.checkFile source target roots && roots.all (fun entry ↦ check entry.2)

theorem every_node (accepted : check root = true) (member : p ∈ nodes root) :
    localCheck p = true := List.all_eq_true.mp accepted p member

#verify_clean equalIndex_eval
#verify_clean pitch_bound
#verify_clean reservation
#verify_clean loop_placement
#verify_clean preparation_width
#verify_clean every_node
end FormalRV.Compile.NativePlanReservations
