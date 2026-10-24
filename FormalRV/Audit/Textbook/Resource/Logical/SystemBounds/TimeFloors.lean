import FormalRV.Audit.Textbook.Resource.Logical.SystemBounds.Papers
import FormalRV.Audit.Textbook.Resource.Logical.ErrorBudget.Shots
import FormalRV.Audit.Textbook.Semantic.Compilation.Admission.Library

/-!
# The limits that no schedule removes, as statements

Three floors on one run of textbook Shor at the RSA-2048 point that hold for every schedule
(`Resource/README.md`, "Three limits that no schedule removes", limits 2 and 3 and the error
budget they force).  Each is a model of one sentence and arithmetic on named inputs.

**The model.**  Tasks on one resource that cannot overlap: `sequential_tasks_le` (`k` tasks of
duration `d`, started one after the other and all ended by `T`, have `k·d ≤ T`).

* A factory delivers its magic states one after the other, one latency apart
  (`factories_deliver_le`): `F` factories that deliver `S` states by `T` have `S·L ≤ F·T`.
* A patch takes one lattice-surgery merge at a time: the merges on the control wire are such a
  sequence.

**The inputs.**

* The Toffoli counts are theorems on the parsed source (`Papers.shCEfree_ceil_rsa`,
  `shCEfree_floorR_rsa`): 1,582,217,736,192 charged by the listing, 1,375,857,930,240 when no
  constant bit is set.  One Toffoli consumes one AutoCCZ state.
* `factoryCount`, `magicStateLatencyNs`, `roundNs`: the machine input `register_tiles.machine`
  and the VM's verdict (`Resource/Reports/RegisterTiles_q30M.vm.json`: `factories`,
  `magic_state_latency_ns`, `location.round_ns`).  `mergeRounds` is the code distance.
* Four Toffolis of every controlled adder cell name the control wire: a kernel count on the
  control-eliminated library (`cells_name_the_control_four_times`).  That each of them is one
  merge on the control's patch is the code-level stage's template (`!ctl!MAJ.qec`), not a Lean
  statement.  A controlled modular addition has eight ripple chains of `bits` cells, and the
  program `m · 2·bits` controlled additions (the loop counts of the source).

**The statements.**

* `magic_state_floor`: more than 88 days for the Toffolis the listing charges, more than 76 days
  for those that remain when no constant bit is set.
* `control_wire_floor`: at least 31,944,497,961,369,600 ns, more than 369 days (369.7).
* `failures_above_magic_floor`, `failures_above_control_floor`: by the paper's error law at
  distance 27, more than 75 expected logical failures on the 12,299 touched qubits within the
  first floor and more than 365 within the second.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Vanilla.ErrorBudget (paperIdleRate paperIdleRate_eq)
open FormalRV.Audit.Vanilla.Compilation.Admission (vaLib)

/-! ## The model -/

/-- ★ **Tasks that cannot overlap.**  `k` tasks of duration `d` on one resource, each started
after the one before has ended and all ended by `T`: `k·d ≤ T`. -/
theorem sequential_tasks_le {k d T : ℕ} (s : ℕ → ℕ)
    (hsep : ∀ i, i + 1 < k → s i + d ≤ s (i + 1)) (hend : ∀ i, i < k → s i + d ≤ T) :
    k * d ≤ T := by
  have hs : ∀ i, i < k → i * d ≤ s i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      calc (i + 1) * d = i * d + d := Nat.succ_mul i d
        _ ≤ s i + d := Nat.add_le_add_right (ih (by omega)) d
        _ ≤ s (i + 1) := hsep i hi
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    calc (k' + 1) * d = k' * d + d := Nat.succ_mul k' d
      _ ≤ s k' + d := Nat.add_le_add_right (hs k' (by omega)) d
      _ ≤ T := hend k' (by omega)

/-- ★ **Factories.**  `F` factories, factory `f` delivering `k f` states one latency `L` apart,
all by `T` (`k f · L ≤ T`, `sequential_tasks_le`): together they deliver at most `F·T / L`. -/
theorem factories_deliver_le {F L T : ℕ} (k : Fin F → ℕ) (hk : ∀ f, k f * L ≤ T) :
    (∑ f, k f) * L ≤ F * T := by
  rw [Finset.sum_mul]
  calc ∑ f, k f * L ≤ ∑ _f : Fin F, T := Finset.sum_le_sum (fun f _ ↦ hk f)
    _ = F * T := by simp

/-! ## The inputs -/

/-- The factories of the machine input. -/
def factoryCount : ℕ := 28

/-- The latency of one magic state, in ns. -/
def magicStateLatencyNs : ℕ := 135000

/-- One surface-code round, in ns. -/
def roundNs : ℕ := 1075

/-- The rounds of one lattice-surgery merge: the code distance. -/
def mergeRounds : ℕ := 27

/-- One day, in ns. -/
def dayNs : ℕ := 86400 * 10 ^ 9

/-- The Toffolis of a gadget body that name the wire `x` as a control. -/
def controlUses (x : String) : Circ → ℕ
  | .CCX a b _ => if a = .var x ∨ b = .var x then 1 else 0
  | .seq p q => controlUses x p + controlUses x q
  | _ => 0

/-- The body of a gadget of the control-eliminated library. -/
def twinBody (g : String) : Circ := ((GadgetEnv.find vaLib g).map (·.body)).getD .skip

/-- ★ **Every controlled adder cell names the control wire in four Toffolis.** -/
theorem cells_name_the_control_four_times :
    controlUses "__cw" (twinBody "!ctl!MAJ") = 4 ∧ controlUses "__cw" (twinBody "!ctl!UMA") = 4 ∧
      controlUses "__cw" (twinBody "!ctl!MAJinv") = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The merges on the control wire in one controlled modular addition: eight ripple chains of
`bits` cells, four merges per cell. -/
def controlMergesPerAddition (bits : ℕ) : ℕ := 8 * bits * 4

/-- The controlled modular additions of the program: `2·bits` in each of `m` multiplications. -/
def controlledAdditions (m bits : ℕ) : ℕ := m * (2 * bits)

/-- The logical qubits the control-eliminated program touches. -/
def touchedQubits (m bits : ℕ) : ℕ := m + 4 * bits + 7

/-! ## Limit 2: magic states -/

/-- ★★★ **Limit 2.**  Whatever the schedule: if the 28 factories deliver, one state per 135 µs
each, the AutoCCZ states of the Toffolis the listing charges by time `T`, then `T` is more than
88 days. -/
theorem magic_state_floor (T : ℕ) (k : Fin factoryCount → ℕ)
    (hk : ∀ f, k f * magicStateLatencyNs ≤ T)
    (hS : (shCEfree.evalCeil rsaEnv []).toff ≤ ∑ f, k f) :
    7628549799497142 < T ∧ 88 * dayNs < T := by
  have hS' : 1582217736192 ≤ ∑ f, k f := by
    have h := hS
    rw [shCEfree_ceil_rsa] at h
    exact h
  have h1 := factories_deliver_le k hk
  have h2 := Nat.mul_le_mul_right magicStateLatencyNs hS'
  simp only [factoryCount, magicStateLatencyNs, dayNs] at *
  constructor <;> omega

/-- ★★★ **Limit 2, when no constant bit is set**: more than 76 days. -/
theorem magic_state_floor_no_constant_bit (T : ℕ) (k : Fin factoryCount → ℕ)
    (hk : ∀ f, k f * magicStateLatencyNs ≤ T)
    (hS : (shCEfree.evalFloorR rsaEnv []).toff ≤ ∑ f, k f) :
    6633600735085714 < T ∧ 76 * dayNs < T := by
  have hS' : 1375857930240 ≤ ∑ f, k f := by
    have h := hS
    rw [shCEfree_floorR_rsa] at h
    exact h
  have h1 := factories_deliver_le k hk
  have h2 := Nat.mul_le_mul_right magicStateLatencyNs hS'
  simp only [factoryCount, magicStateLatencyNs, dayNs] at *
  constructor <;> omega

/-! ## Limit 3: one control wire -/

/-- ★★★ **Limit 3.**  Whatever the schedule, and with unlimited factories, decoders and routing:
if the merges on the control wire of the program's controlled additions are done one after the
other, each of 27 rounds of 1,075 ns, and all by time `T`, then `T` is at least
31,944,497,961,369,600 ns, more than 369 days. -/
theorem control_wire_floor (T : ℕ) (s : ℕ → ℕ)
    (hsep : ∀ i, i + 1 < controlledAdditions 4096 2049 * controlMergesPerAddition 2049 →
      s i + mergeRounds * roundNs ≤ s (i + 1))
    (hend : ∀ i, i < controlledAdditions 4096 2049 * controlMergesPerAddition 2049 →
      s i + mergeRounds * roundNs ≤ T) :
    31944497961369600 ≤ T ∧ 369 * dayNs < T := by
  have h := sequential_tasks_le s hsep hend
  simp only [controlledAdditions, controlMergesPerAddition, mergeRounds, roundNs, dayNs] at *
  constructor <;> omega

/-! ## The error budget the limits force -/

/-- The expected logical failures of `q` idle logical qubits over `T` ns, by the paper's law at
distance 27 (`paperIdleRate`, one failure per `10¹⁵` qubit-rounds). -/
noncomputable def expectedFailures (q T : ℕ) : ℝ := paperIdleRate * ((q * (T / roundNs) : ℕ) : ℝ)

theorem expectedFailures_mono (q : ℕ) {T T' : ℕ} (h : T ≤ T') :
    expectedFailures q T ≤ expectedFailures q T' := by
  unfold expectedFailures
  rw [paperIdleRate_eq]
  have h1 : q * (T / roundNs) ≤ q * (T' / roundNs) :=
    Nat.mul_le_mul_left q (Nat.div_le_div_right h)
  have h2 : ((q * (T / roundNs) : ℕ) : ℝ) ≤ ((q * (T' / roundNs) : ℕ) : ℝ) := by exact_mod_cast h1
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- ★★ **Within the magic-state floor**: any run that lasts as long as limit 2 demands when no
constant bit is set expects more than 75 logical failures on the touched qubits. -/
theorem failures_above_magic_floor (T : ℕ) (hT : 6633600735085714 < T) :
    (75 : ℝ) < expectedFailures (touchedQubits 4096 2049) T := by
  refine lt_of_lt_of_le ?_ (expectedFailures_mono _ (le_of_lt hT))
  unfold expectedFailures
  rw [paperIdleRate_eq]
  norm_num [touchedQubits, roundNs]

/-- ★★ **Within the control-wire floor**: any run that lasts as long as limit 3 demands expects
more than 365 logical failures on the touched qubits. -/
theorem failures_above_control_floor (T : ℕ) (hT : 31944497961369600 ≤ T) :
    (365 : ℝ) < expectedFailures (touchedQubits 4096 2049) T := by
  refine lt_of_lt_of_le ?_ (expectedFailures_mono _ hT)
  unfold expectedFailures
  rw [paperIdleRate_eq]
  norm_num [touchedQubits, roundNs]

#verify_clean sequential_tasks_le
#verify_clean factories_deliver_le
#verify_clean cells_name_the_control_four_times
#verify_clean magic_state_floor
#verify_clean magic_state_floor_no_constant_bit
#verify_clean control_wire_floor
#verify_clean failures_above_magic_floor
#verify_clean failures_above_control_floor

end FormalRV.Audit.Vanilla.SystemBounds
