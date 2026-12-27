import FormalRV.Compile.Lowering.Walk.Source.SourceEffects
import FormalRV.Compile.FileCertificate.ConstructedTraversal

/-!
# Source gadget write-effect inference

This module computes and checks source gadget write effects before lowering. An effect `Table` maps each
gadget to its flags, `check` tests it and `infer` finds it by the finite Boolean fixed-point search `iterate`,
which handles recursive calls; `effects` is the inferred effect summary of a source body. A checked post-fixed point is sound at every call depth (`checked_sound`); if
the search budget is too small, the result conservatively allows all writes. No callee history, export list or
caller-supplied effect certificate is needed by `inferred_sound`.
-/

namespace FormalRV.Compile.EffectInference

open FormalRV.QParamPPM
open SourceEffects

def covers (large small : Flags) : Bool :=
  (!small.ports || large.ports) && (!small.c || large.c) && (!small.m || large.m)

theorem covers_fields (h : covers large small = true) :
    (large.ports = false → small.ports = false) ∧
    (large.c = false → small.c = false) ∧ (large.m = false → small.m = false) := by
  cases large with | mk lp lc lm =>
    cases small with | mk sp sc sm =>
      cases lp <;> cases lc <;> cases lm <;> cases sp <;> cases sc <;> cases sm <;>
        simp_all [covers]

theorem covers_top (e : Flags) : covers .top e = true := by simp [covers, Flags.top]

theorem keeps_weaken (h : Keeps small before after) (bound : covers large small = true) :
    Keeps large before after := by
  obtain ⟨hp, hc, hm⟩ := covers_fields bound
  refine ⟨h.family, h.dataFamily, fun absent ↦ h.ports (hp absent), ?_, ?_⟩
  · intro reg absent
    apply h.records reg
    cases reg with
    | c => exact hc absent
    | m => exact hm absent
  · exact fun ac am ↦ h.store (hc ac) (hm am)

theorem branches_weaken (h : Branches small before after) (bound : covers large small = true) :
    Branches large before after := by
  intro output ho
  obtain ⟨input, hi, valid⟩ := h output ho
  exact ⟨input, hi, keeps_weaken valid bound⟩

abbrev Table := List (String × Flags)

def lookup (table : Table) (name : String) : Flags :=
  ((table.find? (fun entry ↦ entry.1 == name)).map Prod.snd).getD .top

def check (gadgets : PPMGadgetEnv) (table : Table) : Bool :=
  gadgets.all (fun gadget ↦ covers (lookup table gadget.name) (body (lookup table) gadget.body))

def step (gadgets : PPMGadgetEnv) (table : Table) : Table :=
  gadgets.map (fun gadget ↦ (gadget.name, body (lookup table) gadget.body))

def iterate (gadgets : PPMGadgetEnv) : Nat → Table → Table
  | 0, table => table
  | fuel + 1, table => iterate gadgets fuel (step gadgets table)

def inferWith (gadgets : PPMGadgetEnv) (budget : Nat) : Table :=
  let initial := gadgets.map (fun gadget ↦ (gadget.name, ({} : Flags)))
  let candidate := iterate gadgets budget initial
  if check gadgets candidate then candidate else []

def infer (gadgets : PPMGadgetEnv) : Table := inferWith gadgets (3 * gadgets.length + 1)

/-- The write effects of the source body `source`, with every gadget's effects inferred. -/
def effects (gadgets : PPMGadgetEnv) (source : QParamPPMAST) : Flags :=
  body (lookup (infer gadgets)) source

theorem check_empty (gadgets : PPMGadgetEnv) : check gadgets [] = true := by
  simp [check, lookup, covers_top]

theorem inferWith_checked (gadgets : PPMGadgetEnv) (budget : Nat) :
    check gadgets (inferWith gadgets budget) = true := by
  unfold inferWith
  dsimp only
  split
  · assumption
  · exact check_empty gadgets

theorem infer_checked (gadgets : PPMGadgetEnv) : check gadgets (infer gadgets) = true :=
  inferWith_checked gadgets _

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

/-- The checked table is valid for all finite recursion depths, not just the depth used while
searching for it. Both branches of source conditionals contribute effects. -/
theorem checked_sound (table : Table) (checked : check gadgets table = true)
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after) :
    Branches (body (lookup table) program) before after := by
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
  | call resolved arity inside ih =>
      have member := List.mem_of_find?_eq_some resolved
      have name := List.find?_some resolved
      have bound := List.all_eq_true.mp checked _ member
      apply branches_weaken ih
      simpa only [body, beq_iff_eq.mp name] using! bound
  | guard inside selector ih => exact ih.guard _

/-- No effect certificate is a theorem input. The source analysis constructs and validates it. -/
theorem inferred_sound
    (d : SourceComposition.Derivation code decls gadgets fuel ctx program before target after) :
    Branches (body (lookup (infer gadgets)) program) before after :=
  checked_sound _ (infer_checked gadgets) d

theorem constructed_sound
    (result : ConstructedTraversal.Certificate source target environment fuel budget) :
    Branches (body (lookup (infer source.gadgets)) result.program)
      [DynamicFileStructure.initialCursor environment] result.sourceReceipt.after :=
  inferred_sound result.sourceReceipt.derivation

#verify_clean covers_fields
#verify_clean covers_top
#verify_clean keeps_weaken
#verify_clean branches_weaken
#verify_clean check_empty
#verify_clean inferWith_checked
#verify_clean infer_checked
#verify_clean checked_sound
#verify_clean inferred_sound
#verify_clean constructed_sound

end FormalRV.Compile.EffectInference
