import FormalRV.Compile.NativePlan.NativePlanAllocation
import FormalRV.Compile.Lowering.Resources.ReservationProducer

/-!
# Allocation windows from native leaf admission

This module derives uniform allocation windows from actual native leaf admission: `call_derivation`
for a checked ordinary call composed with its callee induction hypothesis, `measurement_windows`,
`measurement_derivation`, `measurement_body` and `measurement_producer` for measurements, and
`preparation_windows` and `rotation_windows`. These results consume the existing symbolic checks,
not sampled environments or assumed resource windows, and gadget frames are arbitrary. The resulting
derivations are inputs to the existing composition and producer theorems; no alternative resource
semantics is introduced.
-/

namespace FormalRV.Compile.NativePlanWindows
open NativeLoweringPlan NativePlanReservations NativePlanMeasurements TranslationValidation
open FormalRV.QParamQEC.Syntax
open ValidationTraversal (CallFrame)
open ReservationTraversal (Bases Ordered Window Windows Derivation)

def bases (env : Environment) (frame : CallFrame) (r : Resources) : Bases :=
  ⟨frame.physical + env.eval r.physical, frame.record + env.eval r.records,
    frame.syndrome + env.eval r.syndrome, frame.logical + env.eval r.logical⟩

theorem same_bases (accepted : sameResources a b = true) (env : Environment)
    (frame : CallFrame) : bases env frame a = bases env frame b := by
  obtain ⟨hs, hp, hl, hr⟩ := resources_eval accepted env
  simp only [bases, hs, hp, hl, hr]

theorem monotone_bases (accepted : NativePlanAllocation.monotone a b = true)
    (env : Environment) (frame : CallFrame) : Ordered (bases env frame a) (bases env frame b) := by
  obtain ⟨hp, hl, hs, hr⟩ := NativePlanAllocation.monotone_sound accepted env
  exact ⟨Nat.add_le_add_left hp _, Nat.add_le_add_left hr _,
    Nat.add_le_add_left hs _, Nat.add_le_add_left hl _⟩

def callBases (dataBase : FormalRV.QEC.Parametric.IdxExpr) (start : Resources) :
    CallConvention.Bases :=
  ⟨dataBase, start.physical, start.logical, start.syndrome, start.records⟩

theorem call_start (ctx : TargetExecution.Context) (params args) (dataBase)
    (start : Resources) :
    let inside := CallConvention.enter ctx params args (callBases dataBase start)
    bases inside.environment inside.frame zero = bases ctx.environment ctx.frame start := by
  simp [bases, CallConvention.enter, callBases, zero, Environment.eval,
    nexpr_eval]

theorem call_finish_active (ctx : TargetExecution.Context) (params args) (dataBase)
    (start widths stop : Resources) (independent : NativePlanCalls.widthsCheck widths = true)
    (rank : Option String)
    (active : rank.any (fun name ↦ ctx.environment.eval (.var name) == 0) = false)
    (accepted : sameResources stop
      (NativePlanCalls.finish start widths (params.zip args) rank) = true) :
    let inside := CallConvention.enter ctx params args (callBases dataBase start)
    bases inside.environment inside.frame widths = bases ctx.environment ctx.frame stop := by
  have free (e) (member : e ∈ NativePlanCalls.coordinates widths) :=
    NativePlanCalls.widths_independent independent member
      ctx.environment params args (callBases dataBase start)
  have hs := free widths.syndrome (by simp [NativePlanCalls.coordinates])
  have hp := free widths.physical (by simp [NativePlanCalls.coordinates])
  have hl := free widths.logical (by simp [NativePlanCalls.coordinates])
  have hr := free widths.records (by simp [NativePlanCalls.coordinates])
  simp only [callBases] at hs hp hl hr
  obtain ⟨cs, cp, cl, cr⟩ := NativePlanCalls.cursor_values accepted ctx.environment
  simp only [NativePlanCalls.demand_eval, active, Bool.false_eq_true, ↓reduceIte,
    ← CallSubstitution.index_eval] at cs cp cl cr
  simp [bases, CallConvention.enter, callBases, hs, hp, hl, hr, cs, cp, cl, cr,
    Nat.add_assoc]

theorem call_finish (ctx : TargetExecution.Context) (params args) (dataBase)
    (start widths stop : Resources) (independent : NativePlanCalls.widthsCheck widths = true)
    (accepted : sameResources stop
      (NativePlanCalls.finish start widths (params.zip args) none) = true) :
    let inside := CallConvention.enter ctx params args (callBases dataBase start)
    bases inside.environment inside.frame widths = bases ctx.environment ctx.frame stop :=
  call_finish_active ctx params args dataBase start widths stop independent none rfl accepted

theorem call_derivation_active (ctx : TargetExecution.Context) (params args) (dataBase)
    (start widths stop : Resources) (independent : NativePlanCalls.widthsCheck widths = true)
    (rank : Option String)
    (active : rank.any (fun name ↦ ctx.environment.eval (.var name) == 0) = false)
    (accepted : sameResources stop
      (NativePlanCalls.finish start widths (params.zip args) rank) = true)
    (body : let inside := CallConvention.enter ctx params args (callBases dataBase start)
      Derivation (bases inside.environment inside.frame zero) tree
        (bases inside.environment inside.frame widths)) :
    Derivation (bases ctx.environment ctx.frame start) tree
      (bases ctx.environment ctx.frame stop) := by
  dsimp only at body
  rw [call_start,
    call_finish_active ctx params args dataBase start widths stop independent rank active accepted]
    at body
  exact body

/-- Compose a checked ordinary call with its callee induction hypothesis. The reservation
is evaluated in the caller; the body uses the actual rebound callee environment and frame. -/
theorem call_derivation (ctx : TargetExecution.Context) (params args) (dataBase)
    (start widths stop : Resources) (independent : NativePlanCalls.widthsCheck widths = true)
    (accepted : sameResources stop
      (NativePlanCalls.finish start widths (params.zip args) none) = true)
    (body : let inside := CallConvention.enter ctx params args (callBases dataBase start)
      Derivation (bases inside.environment inside.frame zero) tree
        (bases inside.environment inside.frame widths)) :
    Derivation (bases ctx.environment ctx.frame start) tree
      (bases ctx.environment ctx.frame stop) := by
  dsimp only at body
  rw [call_start, call_finish ctx params args dataBase start widths stop independent
    accepted] at body
  exact body

#verify_clean call_start
#verify_clean call_finish_active
#verify_clean call_derivation_active
#verify_clean call_finish
#verify_clean call_derivation

variable {code : CodeBlock}

theorem measurement_windows (c : Certificate code decls start stop p)
    (env : Environment) (frame : CallFrame) (family : String) :
    Windows (bases env frame start) (bases env frame stop)
      (DynamicFileScope.collect [.measurement env (frame.protocol family p)]) := by
  rw [(c.protocol.compatible frame family env code decls).allocations]
  obtain ⟨hs, hp, hl, hr⟩ := c.cursor_bounds env
  refine ⟨?_, ?_, ?_, ?_, Window.empty _ _⟩
  all_goals
    simp [Ordered, Window, bases, DynamicFileScope.collect, expected,
      SurgeryEmission.emit, SurgeryEmission.span, CallFrame.protocol,
      ValidationTraversal.offsetBand, Band.at, Environment.eval, nexpr_eval,
      disjoint, Nat.add_assoc] at *; omega

theorem measurement_derivation (c : Certificate code decls start stop p)
    (env : Environment) (frame : CallFrame) (family : String) :
    Derivation (bases env frame start) (.atom (.measurement env (frame.protocol family p)))
      (bases env frame stop) := .atom (measurement_windows c env frame family)

/-- The actual decoded protocol is connected to the emitted body by `read_sound`. -/
theorem measurement_body (accepted : bodyCheck code decls s body = true)
    (env : Environment) (frame : CallFrame) (family : String) :
    ∃ p, body.spine = p.instructions ∧
      Derivation (bases env frame s.before.resources)
        (.atom (.measurement env (frame.protocol family p)))
        (bases env frame s.after.resources) := by
  obtain ⟨p, parsed, ⟨certificate⟩⟩ := body_certificate accepted
  exact ⟨p, read_sound body p parsed, measurement_derivation certificate env frame family⟩

theorem measurement_producer (c : Certificate code decls start stop p)
    (env : Environment) (frame : CallFrame) (family : String) :
    ∃ result : ReservationProducer.Certificate (bases env frame start)
        (.atom (.measurement env (frame.protocol family p))),
      ReservationProducer.certify (bases env frame start)
        (.atom (.measurement env (frame.protocol family p))) = some result ∧
      Ordered result.after (bases env frame stop) :=
  ReservationProducer.complete (measurement_derivation c env frame family) (Ordered.refl _)

theorem preparation_windows (width : Nat) (accepted : preparationCheck s width = true)
    (actual : s.target.spine = .stmt (.alloc .logical band) :: rest)
    (env : Environment) (frame : CallFrame) (species : FormalRV.QParamPPM.MagicSpecies)
    (family : String) :
    Windows (bases env frame s.before.resources) (bases env frame s.after.resources)
      (DynamicFileScope.collect
        [.preparation species family
        ((ValidationTraversal.offsetBand frame.logical band).at env)]) := by
  have checked := accepted
  simp only [preparationCheck, actual, Bool.and_eq_true] at checked
  obtain ⟨lower, upper, _⟩ := preparation_width accepted actual
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
  obtain ⟨hs, hp, hl, hr⟩ := resources_eval checked.2 env
  refine ⟨?_, Window.empty _ _, Window.empty _ _, Window.empty _ _, ?_⟩
  all_goals
    simp [Ordered, Window, bases, DynamicFileScope.collect, ValidationTraversal.offsetBand,
      Band.at, Environment.eval, nexpr_eval] at *; omega

theorem rotation_windows (r : PpmRotSpec)
    (ordered : NativePlanAllocation.monotone start stop = true)
    (physical : NativePlanAllocation.interval start.physical stop.physical r.ranc = true)
    (records : NativePlanAllocation.interval start.records stop.records r.rbits = true)
    (env : Environment) (frame : CallFrame) (family : String) :
    Windows (bases env frame start) (bases env frame stop)
      (DynamicFileScope.collect [.rotation {
        negative := r.rneg, exponent := env.eval r.rexp, magic := env.eval r.rmagic,
        ancilla := (ValidationTraversal.offsetBand frame.physical r.ranc).at env,
        records := (ValidationTraversal.offsetBand frame.record r.rbits).at env,
        rounds := env.eval r.rrounds, commuting := r.rcommuting,
        factors := groundTarget env (frame.target family r.raxis) }]) := by
  have hp := NativePlanAllocation.interval_sound physical env
  have hr := NativePlanAllocation.interval_sound records env
  refine ⟨monotone_bases ordered env frame, ?_, ?_, Window.empty _ _, Window.empty _ _⟩
  all_goals
    simp [Window, bases, DynamicFileScope.collect, ValidationTraversal.offsetBand,
      Band.at, Environment.eval, nexpr_eval] at *; omega

#verify_clean same_bases
#verify_clean monotone_bases
#verify_clean measurement_windows
#verify_clean measurement_derivation
#verify_clean measurement_body
#verify_clean measurement_producer
#verify_clean preparation_windows
#verify_clean rotation_windows
end FormalRV.Compile.NativePlanWindows
