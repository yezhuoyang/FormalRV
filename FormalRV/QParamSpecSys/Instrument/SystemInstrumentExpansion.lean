import FormalRV.QParamSpecSys.Instrument.SystemInstrumentScheduled

/-! Execution of the existing accepted finite materializer. Primitive substitution is a local
interpreter law; successful expanded leaves prevent reassociation from changing error order.
Materializer depth and executable call fuel are related explicitly. Guards remain refused by
Materialize.expand and are not erased by this theorem. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentExpansion

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument SystemInstrument
open SystemInstrumentSequence Materialize

variable {α : Type*}

def Compatible (leaf : Leaf α) (later : Environment) : Prop :=
  ∀ bindings offset op, opClosed bindings op = true →
    leaf (envOf bindings) offset op = leaf later 0 (instantiateOp bindings offset op)

theorem env_cons (bindings : Bindings) (binder : String) (value : Nat) :
    envOf ((binder, value) :: bindings) = bind (envOf bindings) binder value := by
  funext name
  by_cases equal : name = binder
  · subst name
    simp only [envOf, SystemInstrument.bind, List.find?_cons, beq_self_eq_true,
      ↓reduceIte, Option.map_some, Option.getD_some]
  · have different : (binder == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm equal)
    simp only [envOf, SystemInstrument.bind, List.find?_cons, different,
      if_neg equal]

theorem indices_collect (leaf : Leaf α) (calls : Calls α) (later : Environment)
    (emit : Nat → Option (List SysOp)) (body : Nat → Step α) (indices : List Nat)
    (children : ∀ i ∈ indices, ∀ ops, emit i = some ops →
      (∀ op ∈ ops, Succeeds (leaf later 0 op)) →
      body i = run leaf calls later 0 (asProgram ops))
    (ops : List SysOp) (expanded : Materialize.collect emit indices = some ops)
    (success : ∀ op ∈ ops, Succeeds (leaf later 0 op)) :
    runIndices body indices = run leaf calls later 0 (asProgram ops) := by
  induction indices generalizing ops with
  | nil => cases Option.some.inj expanded; rfl
  | cons i indices ih =>
    obtain ⟨head, hh, rest⟩ := Option.bind_eq_some_iff.mp expanded
    obtain ⟨tail, ht, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    have hs : ∀ op ∈ head, Succeeds (leaf later 0 op) :=
      fun op member ↦ success op (List.mem_append_left _ member)
    have ts : ∀ op ∈ tail, Succeeds (leaf later 0 op) :=
      fun op member ↦ success op (List.mem_append_right _ member)
    have headEq := children i (by simp) head hh hs
    have tailEq := ih (fun j member ↦ children j (by simp [member])) tail ht ts
    funext state
    simp only [runIndices, headEq, tailEq]
    exact (program_append leaf calls later 0 head tail hs state).symm

theorem expanded (leaf : Leaf α) (calls : Calls α) (later : Environment)
    (compatible : Compatible leaf later) (gadgets : List SysGadget) (globals : Bindings)
    (depth : Nat) : ∀ (callFuel : Nat), depth ≤ callFuel →
    ∀ (locals : Bindings) (active : List String) (offset : Nat) (program : SysProg)
      (ops : List SysOp),
    expand gadgets globals depth locals active offset program = some ops →
    (∀ op ∈ ops, Succeeds (leaf later 0 op)) →
    execute leaf gadgets globals callFuel (envOf (locals ++ globals)) offset program =
      run leaf calls later 0 (asProgram ops) := by
  induction depth with
  | zero => intro fuel enough locals active offset program ops accepted; cases accepted
  | succ depth ih =>
    intro fuel enough locals active offset program ops accepted success
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases program with
      | skip => cases Option.some.inj accepted; rfl
      | op op =>
        simp only [expand] at accepted
        split at accepted
        next closed =>
          cases Option.some.inj accepted
          change leaf (envOf (locals ++ globals)) offset op = _
          rw [compatible _ _ _ closed]
          exact (funext (SystemInstrumentScheduled.singleton_run leaf calls later 0 _)).symm
        · contradiction
      | seq a b =>
        obtain ⟨left, hl, hrest⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨right, hr, equal⟩ := Option.bind_eq_some_iff.mp hrest
        cases Option.some.inj equal
        have ls : ∀ op ∈ left, Succeeds (leaf later 0 op) :=
          fun op member ↦ success op (List.mem_append_left _ member)
        have rs : ∀ op ∈ right, Succeeds (leaf later 0 op) :=
          fun op member ↦ success op (List.mem_append_right _ member)
        change (fun state ↦ follow
          (execute leaf gadgets globals (fuel + 1) (envOf (locals ++ globals)) offset a state)
          (execute leaf gadgets globals (fuel + 1) (envOf (locals ++ globals)) offset b)) = _
        rw [ih (fuel + 1) (by omega) locals active offset a left hl ls,
          ih (fuel + 1) (by omega) locals active offset b right hr rs]
        funext state
        exact (program_append leaf calls later 0 left right ls state).symm
      | guard bands body => cases accepted
      | forRange binder lo hi period body =>
        simp only [expand] at accepted
        split at accepted
        next closed =>
          change runIndices (fun j ↦ execute leaf gadgets globals (fuel + 1)
            (bind (envOf (locals ++ globals)) binder (lo.eval (envOf (locals ++ globals)) + j))
            (offset + j * period.toNs (envOf (locals ++ globals))) body)
            (List.range (hi.eval (envOf (locals ++ globals)) -
              lo.eval (envOf (locals ++ globals)))) = _
          apply indices_collect leaf calls later _ _ _ _ ops accepted success
          intro j member piece child good
          rw [← env_cons]
          exact ih (fuel + 1) (by omega) _ active _ body piece child good
        · contradiction
      | call name args startAt =>
        simp only [expand] at accepted
        split at accepted
        · contradiction
        next fresh =>
          obtain ⟨gadget, found, accepted⟩ := Option.bind_eq_some_iff.mp accepted
          split at accepted
          next closed =>
            have arity : args.length = gadget.formals.length := by
              simp only [Bool.and_eq_true, beq_iff_eq] at closed
              exact closed.1.1
            simp only [execute, run, found, List.length_map, if_pos arity]
            exact ih fuel (by omega) _ _ _ gadget.body ops accepted success
          · contradiction

theorem materialized {α : Type*} (leaf : Leaf α) (calls : Calls α) (later : Environment)
    (compatible : Compatible leaf later) (gadgets : List SysGadget) (globals : Bindings)
    (depth callFuel : Nat) (enough : depth ≤ callFuel) (program : SysProg) (ops : List SysOp)
    (accepted : Materialize.materialize depth globals gadgets program = some ops)
    (success : ∀ op ∈ ops, Succeeds (leaf later 0 op)) :
    execute leaf gadgets globals callFuel (envOf globals) 0 program =
      run leaf calls later 0 (asProgram ops) := by
  unfold Materialize.materialize at accepted
  split at accepted
  · exact expanded leaf calls later compatible gadgets globals depth callFuel enough
      [] [] 0 program ops accepted success
  · contradiction

#verify_clean env_cons
#verify_clean indices_collect
#verify_clean expanded
#verify_clean materialized

end FormalRV.QParamSpecSys.SystemInstrumentExpansion
