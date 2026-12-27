import FormalRV.Compile.Execution.Parametric.ParametricReplay

/-!
# A uniform preparation, measurement and conditional-overwrite cycle

This module describes a uniform preparation/measurement/conditional-overwrite cycle (`prepared`, `measured`,
`body`, `targetBody`, `plan`). Incoming active ancilla ports may differ on every branch. The unconditional
preparation restores the port used by measurement (`prepared_port`); only reservation and record freshness
are carried between iterations (`Ready`, `outputs_ready`).
-/

namespace FormalRV.Compile.GuardedCycle

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Shor.Program.GateLang (GExpr)
open TranslationValidation ExecutionMatch
open GuardedPreparationCursor (Cursor)

def Ready (family : String) (slot record : Nat) (c : Cursor) : Prop :=
  c.family = family ∧ c.reserved = slot ∧ ∀ p ∈ c.records.used, p.2 ≤ record

def prepared (before : List Cursor) : List Cursor :=
  before.map (fun c ↦ c.prepare true .tState 0)

def measured (ctx : Instrument.Context) (site : CSite) (pair : TargetExecution.Pair)
    (before : List Cursor) : List Cursor :=
  (prepared before).map (fun c ↦ c.write true site.reg (ctx.index site.idx) pair)

def outputs (ctx : Instrument.Context) (site : CSite) (pair : TargetExecution.Pair)
    (before : List Cursor) : List Cursor :=
  (measured ctx site pair before).map (fun c ↦ c.prepare true .yState 0) ++
    (measured ctx site pair before).map (fun c ↦ DynamicPreparationMatch.reserve c 1)

def body (ctx : Instrument.Context) (site : CSite) : SourceExecution.Action :=
  .seq (.leaf ctx (.prepMagic .tState (.lit 0)))
    (.seq (.leaf ctx (.measP [⟨.lit 0, .z, .anc⟩] site))
      (.guard ctx site (.leaf ctx (.prepMagic .yState (.lit 0)))))

def targetBody (family : String) (slot : Nat) (env : Environment) (p : Protocol) :
    GuardedTargetExecution.Action :=
  .seq (.atom (.preparation .tState family (slot, slot + 1)))
    (.seq (.atom (.measurement env p))
      (.seq (.guard [finalPair env p]
        (.seq (.atom (.preparation .yState family (slot + 1, slot + 2))) .skip)) .skip))

theorem mapped (xs : List α) (f : α → β) (R : α → β → Prop)
    (h : ∀ x ∈ xs, R x (f x)) : List.Forall₂ R xs (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih (fun y hy ↦ h y (by simp [hy])))

theorem prepared_port (c : Cursor) (code : CodeBlock) (positive : 0 < code.k)
    (ctx : Instrument.Context) :
    groundSource code (c.prepare true .tState 0).addressing ctx [⟨.lit 0, .z, .anc⟩] =
      some [(c.family, c.reserved, 0, .z)] := by
  simp [groundSource, groundSourceFactor, Nat.ne_of_gt positive, positive,
    Instrument.Context.site, Instrument.Context.index, nexpr_eval,
    GuardedPreparationCursor.Cursor.prepare, GuardedPreparationCursor.Cursor.ports,
    PreparationExecution.Ports.bind, PreparationExecution.arity, Except.toOption, Option.bind]

def plan (code : CodeBlock) (decls : List (String × String × Nat))
    (positive : 0 < code.k) (family : String) (slot record : Nat)
    (ctx : Instrument.Context) (site : CSite) (env : Environment) (p : Protocol)
    (checked : p.check code decls env = true)
    (factors : groundTarget env p.target = [(family, slot, 0, .z)])
    (fresh : record < (finalPair env p).2) (before : List Cursor)
    (ready : ∀ c ∈ before, Ready family slot record c) :
    DynamicReplay.Plan code decls before (body ctx site)
      (DynamicPreparationMatch.spine (targetBody family slot env p))
      (outputs ctx site (finalPair env p) before) := by
  have first : DynamicReplay.Plan code decls before (.leaf ctx (.prepMagic .tState (.lit 0)))
      [.atom (.preparation .tState family (slot, slot + 1))] (prepared before) := by
    apply DynamicReplay.Plan.leaf
    apply mapped
    intro c hc
    have h := GuardedPreparationCursor.true_matches c code decls ctx .tState (.lit 0) positive
    simpa [GuardedPreparationCursor.Cursor.band, PreparationExecution.arity,
      (ready c hc).1, (ready c hc).2.1, Instrument.Context.index, nexpr_eval] using! h
  have second : DynamicReplay.Plan code decls (prepared before)
      (.leaf ctx (.measP [⟨.lit 0, .z, .anc⟩] site)) [.atom (.measurement env p)]
      (measured ctx site (finalPair env p) before) := by
    apply DynamicReplay.Plan.leaf
    apply mapped
    intro c hc
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hc
    apply PreparationMatch.Atom.ordinary
    apply ExecutionMatch.Atom.measP checked
    · simpa [factors, (ready old hold).1, (ready old hold).2.1] using!
        prepared_port old code positive ctx
    · intro member
      have bounded := (ready old hold).2.2 (finalPair env p) member
      omega
  have last : DynamicReplay.Plan code decls (measured ctx site (finalPair env p) before)
      (.leaf ctx (.prepMagic .yState (.lit 0)))
      [.atom (.preparation .yState family (slot + 1, slot + 2))]
      ((measured ctx site (finalPair env p) before).map (fun c ↦ c.prepare true .yState 0)) := by
    apply DynamicReplay.Plan.leaf
    apply mapped
    intro c hc
    obtain ⟨prior, hPrepared, rfl⟩ := List.mem_map.mp hc
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hPrepared
    have h := GuardedPreparationCursor.true_matches
      ((old.prepare true .tState 0).write true site.reg (ctx.index site.idx) (finalPair env p))
      code decls ctx .yState (.lit 0) positive
    simpa [GuardedPreparationCursor.Cursor.band, GuardedPreparationCursor.Cursor.write,
      GuardedPreparationCursor.Cursor.prepare, PreparationExecution.arity,
      (ready old hold).1, (ready old hold).2.1, Instrument.Context.index,
      nexpr_eval, Nat.add_assoc] using! h
  have guard := DynamicReplay.Plan.guard
    (ctx := ctx) (site := site) (pair := finalPair env p)
    (target := .seq (.atom (.preparation .yState family (slot + 1, slot + 2))) .skip)
    last (by
      intro c hc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc
      simp [GuardedPreparationCursor.Cursor.write, ExecutionSimulation.Records.bind])
  simpa [body, targetBody, DynamicPreparationMatch.spine, outputs,
    GuardedExecutionSimulation.reservations, PreparationExecution.arity] using!
    DynamicReplay.Plan.seq first (DynamicReplay.Plan.seq second guard)

theorem outputs_ready (family : String) (slot record : Nat) (ctx : Instrument.Context)
    (site : CSite) (pair : TargetExecution.Pair) (ordered : record ≤ pair.2)
    (before : List Cursor) (ready : ∀ c ∈ before, Ready family slot record c) :
    ∀ c ∈ outputs ctx site pair before, Ready family (slot + 2) pair.2 c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  all_goals
    obtain ⟨afterMeasurement, hMeasured, rfl⟩ := List.mem_map.mp hc
    obtain ⟨prior, hPrepared, rfl⟩ := List.mem_map.mp hMeasured
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hPrepared
    obtain ⟨hf, hs, hr⟩ := ready old hold
    refine ⟨?_, ?_, ?_⟩
    · simpa [GuardedPreparationCursor.Cursor.prepare, GuardedPreparationCursor.Cursor.write,
        DynamicPreparationMatch.reserve] using! hf
    · simp [GuardedPreparationCursor.Cursor.prepare, GuardedPreparationCursor.Cursor.write,
        DynamicPreparationMatch.reserve, PreparationExecution.arity, hs, Nat.add_assoc]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_refl _
      · exact (hr p hp).trans ordered

#verify_clean prepared_port
#verify_clean plan
#verify_clean outputs_ready

end FormalRV.Compile.GuardedCycle
