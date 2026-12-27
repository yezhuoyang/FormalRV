import FormalRV.Compile.Source.SourceComposition
import FormalRV.Compile.Lowering.Walk.Loop.LoopEntry

/-!
# Source-directed write effects

This module computes source-directed write effects (`Flags`, `body`, `calls`, `summary`) for every structural
constructor, including recursive calls. An absent effect proves preservation on every exit branch: `Keeps`
states that unwritten bindings are unchanged between two cursors, `Branches` that every output cursor has an
input ancestor with them unchanged, and `sound` proves it uniformly over the source composition relation.
Reservation is deliberately excluded, since a skipped guard can still reserve fresh bands. The analysis does
not enumerate loop trips, and call effects are obtained from the source gadget body rather than supplied
summaries. This is the semantic obligation needed when retaining imported bindings at loop entry; agreement
with the OCaml export-based effect analysis is a separate lowering obligation.
-/

namespace FormalRV.Compile.SourceEffects

open FormalRV.QParamPPM
open GuardedPreparationCursor (Cursor)

structure Flags where
  ports : Bool := false
  c : Bool := false
  m : Bool := false
  deriving DecidableEq, Repr

def Flags.record (e : Flags) : CReg → Bool
  | .c => e.c
  | .m => e.m

def Flags.join (a b : Flags) : Flags :=
  ⟨a.ports || b.ports, a.c || b.c, a.m || b.m⟩

def Flags.top : Flags := ⟨true, true, true⟩

def Flags.write (reg : CReg) : Flags :=
  ⟨false, reg == .c, reg == .m⟩

def body (calls : String → Flags) : QParamPPMAST → Flags
  | .prepMagic _ _ => ⟨true, false, false⟩
  | .meas _ _ => Flags.write .c
  | .measP _ destination => Flags.write destination.reg
  -- a record parity writes its destination record (it reads, never writes, the sources)
  | .parityC _ _ _ _ destination => Flags.write destination.reg
  -- an |AutoCCZ> preparation binds ancilla ports exactly as `prepMagic` does
  | .prepAutoCcz _ => ⟨true, false, false⟩
  | .app first second | .ite _ first second => (body calls first).join (body calls second)
  | .forRange _ _ _ inside | .forRangeH _ _ _ inside | .forRangeDown _ _ inside
  | .embed _ inside | .cond _ inside | .condNot _ inside => body calls inside
  | .call name _ _ => calls name
  | .nop | .gate _ | .rot _ | .frameP _ | .frameC _ | .ppmRot _ _ _ _ _ _ _ _ => {}

def calls (gadgets : PPMGadgetEnv) : Nat → String → Flags
  | 0, _ => .top
  | fuel + 1, name =>
      match gadgets.find? (fun g ↦ g.name == name) with
      | none => .top
      | some gadget => body (calls gadgets fuel) gadget.body

def summary (gadgets : PPMGadgetEnv) (fuel : Nat) (program : QParamPPMAST) : Flags :=
  body (calls gadgets fuel) program

/-- Reservation is deliberately excluded: a skipped guard can still reserve fresh bands.
The complete record store is preserved only if neither namespace can be written. -/
structure Keeps (e : Flags) (before after : PreparationMatch.Cursor) : Prop where
  family : after.ports.family = before.ports.family
  dataFamily : after.ports.addressing.dataFamily = before.ports.addressing.dataFamily
  ports : e.ports = false → after.ports.addressing.ancilla = before.ports.addressing.ancilla
  records : ∀ reg, e.record reg = false → after.records.lookup reg = before.records.lookup reg
  store : e.c = false → e.m = false → after.records = before.records

theorem Keeps.refl (e : Flags) (cursor : PreparationMatch.Cursor) : Keeps e cursor cursor :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem Keeps.trans (first : Keeps e a b) (second : Keeps e b c) : Keeps e a c :=
  ⟨second.family.trans first.family, second.dataFamily.trans first.dataFamily,
    fun h ↦ (second.ports h).trans (first.ports h),
    fun reg h ↦ (second.records reg h).trans (first.records reg h),
    fun hc hm ↦ (second.store hc hm).trans (first.store hc hm)⟩

theorem Keeps.join_left (h : Keeps a before after) : Keeps (a.join b) before after := by
  refine ⟨h.family, h.dataFamily, ?_, ?_, ?_⟩
  · intro absent
    exact h.ports (Bool.or_eq_false_iff.mp absent).1
  · intro reg absent
    apply h.records reg
    cases reg <;> exact (Bool.or_eq_false_iff.mp absent).1
  · intro hc hm
    exact h.store (Bool.or_eq_false_iff.mp hc).1 (Bool.or_eq_false_iff.mp hm).1

theorem Keeps.join_right {a : Flags} (h : Keeps b before after) :
    Keeps (a.join b) before after := by
  refine ⟨h.family, h.dataFamily, ?_, ?_, ?_⟩
  · intro absent
    exact h.ports (Bool.or_eq_false_iff.mp absent).2
  · intro reg absent
    apply h.records reg
    cases reg <;> exact (Bool.or_eq_false_iff.mp absent).2
  · intro hc hm
    exact h.store (Bool.or_eq_false_iff.mp hc).2 (Bool.or_eq_false_iff.mp hm).2

def action (handlers : String → Flags) : SourceExecution.Action → Flags
  | .leaf _ program => body handlers program
  | .seq first second => (action handlers first).join (action handlers second)
  | .guard _ _ inside | .guardNot _ _ inside => action handlers inside
  | .skip | .error _ => {}

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem atom (handlers : String → Flags)
    (matched : PreparationMatch.Atom code decls before source target after) :
    Keeps (action handlers source) before after := by
  cases matched with
  | ordinary matched =>
      cases matched with
      | meas hp hf fresh =>
          refine ⟨rfl, rfl, fun _ ↦ rfl, ?_, ?_⟩
          · intro reg absent
            cases reg <;>
              simp_all [action, body, Flags.write, Flags.record, ExecutionSimulation.Records.bind]
          · simp [action, body, Flags.write]
      | measP hp hf fresh =>
          refine ⟨rfl, rfl, fun _ ↦ rfl, ?_, ?_⟩
          · intro reg absent
            funext index
            simp only [ExecutionSimulation.Records.bind]
            have different : reg ≠ (‹CSite›.reg) := by
              intro same
              subst reg
              cases hr : (‹CSite›.reg) <;>
                simp_all [action, body, Flags.write, Flags.record]
            simp [different]
          · intro hc hm
            cases hr : (‹CSite›.reg) <;> simp_all [action, body, Flags.write]
      | rotation hf hm => exact Keeps.refl _ _
      | frame hf => exact Keeps.refl _ _
      | conditional hs hf => exact Keeps.refl _ _
  | preparation hk =>
      exact ⟨rfl, rfl, by simp [action, body], fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every possible output cursor has an input ancestor with the claimed unchanged bindings. -/
def Branches (e : Flags) (before after : List Cursor) : Prop :=
  ∀ output ∈ after, ∃ input ∈ before, Keeps e input.matching output.matching

theorem Branches.refl (e : Flags) (before : List Cursor) : Branches e before before :=
  fun c hc ↦ ⟨c, hc, Keeps.refl _ _⟩

theorem Branches.trans (first : Branches e before middle) (second : Branches e middle after) :
    Branches e before after := by
  intro output ho
  obtain ⟨mid, hm, second⟩ := second output ho
  obtain ⟨input, hi, first⟩ := first mid hm
  exact ⟨input, hi, first.trans second⟩

theorem Branches.join_left (h : Branches a before after) : Branches (a.join b) before after := by
  intro output ho
  obtain ⟨input, hi, h⟩ := h output ho
  exact ⟨input, hi, h.join_left⟩

theorem Branches.join_right {a : Flags} (h : Branches b before after) :
    Branches (a.join b) before after := by
  intro output ho
  obtain ⟨input, hi, h⟩ := h output ho
  exact ⟨input, hi, h.join_right⟩

theorem Branches.iterations (cursors : Nat → List Cursor) (count : Nat)
    (steps : ∀ i < count, Branches e (cursors i) (cursors (i + 1))) :
    Branches e (cursors 0) (cursors count) := by
  induction count with
  | zero => exact Branches.refl _ _
  | succ count ih =>
      exact (ih (fun i hi ↦ steps i (by omega))).trans (steps count (by omega))

theorem Branches.guard (h : Branches e before taken) (count : Nat) :
    Branches e before (taken ++ before.map (fun c ↦ DynamicPreparationMatch.reserve c count)) := by
  intro output ho
  rcases List.mem_append.mp ho with ho | ho
  · exact h output ho
  · obtain ⟨input, hi, rfl⟩ := List.mem_map.mp ho
    exact ⟨input, hi, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem atoms (handlers : String → Flags)
    (matched : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target)
      before after) : Branches (action handlers source) before after := by
  induction matched with
  | nil => intro output ho; simp at ho
  | @cons before after rest tail matched others ih =>
      intro output ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨before, by simp, atom handlers matched⟩
      · obtain ⟨input, hi, h⟩ := ih output ho
        exact ⟨input, by simp [hi], h⟩

/-- Uniform effect soundness over the source composition relation. Calls are analyzed by
actual lookup, and loop induction quantifies over every count and incoming branch state. -/
theorem sound (d : SourceComposition.Derivation code decls gadgets fuel ctx program
    before target after) : Branches (summary gadgets fuel program) before after := by
  induction d with
  | nop => exact Branches.refl _ _
  | leaf leaf matched => exact atoms _ matched
  | conditionalFrame matched => exact atoms (fun _ ↦ .top) matched
  | seq a b ha hb => exact ha.join_left.trans hb.join_right
  | embed inside ih => exact ih
  | iteTrue selected inside ih => exact ih.join_left
  | iteFalse selected inside ih => exact ih.join_right
  | range cursors target steps ih => exact Branches.iterations cursors _ ih
  | rangeH inside ih => exact ih
  | descending cursors target steps ih => exact Branches.iterations cursors _ ih
  | call resolved arity inside ih => simpa only [summary, body, calls, resolved] using! ih
  | guard inside selector ih => exact ih.guard _

#verify_clean Keeps.refl
#verify_clean Keeps.trans
#verify_clean Keeps.join_left
#verify_clean Keeps.join_right
#verify_clean atom
#verify_clean Branches.refl
#verify_clean Branches.trans
#verify_clean Branches.join_left
#verify_clean Branches.join_right
#verify_clean Branches.iterations
#verify_clean Branches.guard
#verify_clean atoms
#verify_clean sound

end FormalRV.Compile.SourceEffects
