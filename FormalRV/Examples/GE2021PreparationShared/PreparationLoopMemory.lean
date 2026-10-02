import FormalRV.Examples.GE2021PreparationShared.PreparationLoop

/-! Arbitrarily many opaque maintenance calls reuse 629 private slots over the same 729
resident ancillas. The three-round batch clock includes decoder gaps. This is the call-frame
memory component; allocation of the resident block and decoder protocol execution remain
separate, explicit caller obligations. No physical instruction list is evaluated here. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes CallMemoryClosedFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def resident : List Key := (List.range 729).map (fun i ↦ (.anc, i))
def summaries (i : Nat) := PlacementMemory.summary 0 (i * 728 + 729)
  (PreparationLoop.epoch (i / 3) (i % 3))

theorem actual_action (globals : Bindings) (active : List String) (i : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (PreparationLoop.call globals active (i / 3) (i % 3) fresh).actions = [.call (summaries i)] := by
  rw [PreparationLoop.one_action]
  have index : i / 3 * 3 + i % 3 = i := by omega
  rw [index]
  rfl

theorem resident_count : resident.length = 729 := by simp [resident]
theorem resident_unique : unique resident = true := by
  apply decide_eq_true
  exact List.nodup_range.map (fun _ _ h ↦ congrArg Prod.snd h)

theorem scope (i : Nat) : Scope resident (summaries i) := by
  apply PlacementMemory.scope
  · omega
  · intro key member
    have present := (PlacementMemory.borrowed_range 0 (i * 728 + 729)).mem_iff.mp member
    simpa only [Nat.zero_add] using present
  · intro key member _
    obtain ⟨j, present, rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp present
    change j < i * 728 + 729
    omega

theorem positive (i : Nat) : (summaries i).start < (summaries i).finish := by
  change PreparationLoop.epoch (i / 3) (i % 3) < PreparationLoop.epoch (i / 3) (i % 3) + 353800
  omega

theorem separated (i j : Nat) (earlier : i < j) : (summaries i).finish ≤ (summaries j).start := by
  apply PreparationLoop.calls_separated _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  omega

theorem closed (n : Nat) : Closed resident (readyAt summaries n) 1358 (boundary resident summaries n) :=
  boundary_closed resident summaries 1358 (by rw [resident_count]; decide +kernel)
    scope separated (by intro i; change resident.length + 629 ≤ 1358; rw [resident_count]) n

def certificate (globals : Bindings) (n : Nat) :=
  CallMemoryClosedFamily.certificate Input.timing (envOf globals) resident summaries 1358 n
    resident_unique (by rw [resident_count]; decide +kernel) scope positive separated
    (by intro i; change resident.length + 629 ≤ 1358; rw [resident_count])

theorem peak (globals : Bindings) (n : Nat) : (certificate globals n).final.peak ≤ 1358 := (closed n).peak

theorem retained (globals : Bindings) (n : Nat) :
    (certificate globals n).final.outside.live.map Lease.key = resident := (closed n).keys

theorem peak_exact (globals : Bindings) (n : Nat) (nonzero : 0 < n) :
    (certificate globals n).final.peak = 1358 := by
  cases n with
  | zero => omega
  | succ n =>
    have prior := peak globals n
    have size := input_length (closed n)
    rw [resident_count] at size
    change max (boundary resident summaries n).peak
      ((boundary resident summaries n).outside.live.length + 629) = 1358
    rw [size]
    exact max_eq_right prior

theorem last_call_finishes : readyAt summaries 27 = 11384320 := rfl
theorem actual_loop_peak (globals : Bindings) : (certificate globals 27).final.peak = 1358 :=
  peak_exact globals 27 (by decide +kernel)

/-- Large repetition counts specialize a quantified theorem, without reducing a loop. -/
theorem large_loop_peak (globals : Bindings) : (certificate globals 100000).final.peak = 1358 :=
  peak_exact globals 100000 (by decide +kernel)

#verify_clean resident_count
#verify_clean actual_action
#verify_clean resident_unique
#verify_clean scope
#verify_clean positive
#verify_clean separated
#verify_clean closed
#verify_clean certificate
#verify_clean peak
#verify_clean retained
#verify_clean peak_exact
#verify_clean last_call_finishes
#verify_clean actual_loop_peak
#verify_clean large_loop_peak
end FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory
