import FormalRV.Compile.Register.Cursor.CursorPreparationIsolation
import FormalRV.Compile.Execution.Dynamic.DynamicReplay

/-!
# Freshness of source ancilla bindings

Source ancilla bindings remain in previously reserved blocks, at logical slot zero, as `Valid` states. The
invariant holds initially (`initial`) and survives binding, reservation and skipped guards that reserve their
emitted bands (`bind`, `reserve`, `skipped`), and every matched preparation and replay plan keeps it
(`matching`, `matched`, `matched_all`, `plan`). Separate data and resource families and this syntactic
invariant discharge whole-block isolation for each next preparation (`resolved_older`, `isolated`).
-/

namespace FormalRV.Compile.CursorFreshness

open FormalRV.QParamPPM PreparationExecution

structure Valid (ports : Ports) : Prop where
  families : ports.addressing.dataFamily ≠ ports.family
  active : ∀ source port, ports.addressing.ancilla source = some port →
    port.1 = ports.family ∧ port.2.1 < ports.next ∧ port.2.2 = 0

theorem initial (dataFamily family : String) (different : dataFamily ≠ family) :
    Valid { addressing := { dataFamily := dataFamily }, family := family } := by
  exact ⟨different, fun _ _ h ↦ by cases h⟩

theorem bind (h : Valid ports) (species : MagicSpecies) (destination : Nat) :
    Valid (ports.bind species destination) := by
  refine ⟨h.families, ?_⟩
  intro source port bound
  unfold Ports.bind at bound
  dsimp only at bound
  split at bound
  · rename_i inside
    cases Option.some.inj bound
    exact ⟨rfl, by dsimp [Ports.bind]; omega, rfl⟩
  · obtain ⟨hf, hb, hl⟩ := h.active source port bound
    exact ⟨hf, by dsimp [Ports.bind]; omega, hl⟩

theorem reserve (h : Valid ports) (count : Nat) :
    Valid { ports with next := ports.next + count } := by
  refine ⟨h.families, ?_⟩
  intro source port bound
  obtain ⟨hf, hb, hl⟩ := h.active source port bound
  exact ⟨hf, by dsimp; omega, hl⟩

theorem resolved_older (h : Valid ports) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (dataCapacity wire : Nat) (port : PreparationOutput.Port)
    (bound : PreparationOutput.resolve code dataCapacity ports wire = some port) :
    port.1 ≠ ports.family ∨ port.2.1 < ports.next := by
  unfold PreparationOutput.resolve at bound
  split at bound
  · cases Option.some.inj bound
    exact Or.inl h.families
  · exact Or.inr (h.active _ port bound).2.1

theorem isolated (h : Valid ports) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (dataCapacity sourceWidth : Nat) (species : MagicSpecies) (destination : Nat) :
    CursorPreparationIsolation.check code dataCapacity sourceWidth ports species destination =
      true :=
  CursorPreparationIsolation.fresh_band_suffices code dataCapacity sourceWidth ports species
    destination (fun wire port bound ↦ resolved_older h code dataCapacity wire.val port bound)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem matching (hm : PreparationMatch.Atom code decls before source target after)
    (h : Valid before.ports) : Valid after.ports := by
  cases hm with
  | ordinary hm => cases hm <;> exact h
  | preparation logical => exact bind h _ _

theorem matched (hm : DynamicPreparationMatch.Matched code decls source target before after)
    (h : Valid before.ports) : Valid after.ports := matching hm h

theorem skipped (h : Valid before.ports) (count : Nat) :
    Valid (DynamicPreparationMatch.reserve before count).ports := reserve h count

theorem matched_all
    (hm : List.Forall₂ (DynamicPreparationMatch.Matched code decls source target) before after)
    (h : ∀ cursor ∈ before, Valid cursor.ports) : ∀ cursor ∈ after, Valid cursor.ports := by
  induction hm with
  | nil => simp
  | @cons b a bs as hm ht ih =>
    intro cursor hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact matched hm (h b List.mem_cons_self)
    · exact ih (fun cursor hc ↦ h cursor (List.mem_cons_of_mem b hc)) cursor hc

theorem plan (p : DynamicReplay.Plan code decls before source target after)
    (h : ∀ cursor ∈ before, Valid cursor.ports) : ∀ cursor ∈ after, Valid cursor.ports := by
  induction p with
  | skip _ => exact h
  | leaf hm => exact matched_all hm h
  | seq left right ihl ihr => exact ihr (ihl h)
  | guard inside selector ih =>
    intro cursor hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih h cursor hc
    · obtain ⟨previous, hp, rfl⟩ := List.mem_map.mp hc
      exact skipped (h previous hp) _

#verify_clean initial
#verify_clean bind
#verify_clean reserve
#verify_clean resolved_older
#verify_clean isolated
#verify_clean matching
#verify_clean matched
#verify_clean skipped
#verify_clean matched_all
#verify_clean plan

end FormalRV.Compile.CursorFreshness
