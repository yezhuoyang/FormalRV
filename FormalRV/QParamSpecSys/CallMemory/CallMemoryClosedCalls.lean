import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily

/-! A reusable opaque-memory proof for repeated calls borrowing one fixed port. Each call owns
a declared private block until its full return time and returns no private allocation. Private
identities may vary by occurrence or be reused after return. This is canonical frame admission;
the callee's separate implementation proof must establish its actual private releases. -/
namespace FormalRV.QParamSpecSys.CallMemoryClosedCalls
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false

def summary (key : Lifetimes.Key) (privateKeys : Nat → List Lifetimes.Key)
    (slots epoch period i : Nat) : Summary :=
  ⟨epoch + i * period, epoch + (i + 1) * period, [key], privateKeys i, slots, []⟩

def body (key : Lifetimes.Key) (privateKeys : Nat → List Lifetimes.Key)
    (slots epoch period i : Nat) : List Action :=
  [.call (summary key privateKeys slots epoch period i)]

def boundary (key : Lifetimes.Key) (slots epoch period : Nat) : Nat → State
  | 0 => initial [key]
  | i + 1 => ⟨⟨[⟨key, epoch + (i + 1) * period⟩], 1,
      epoch + (i + 1) * period⟩, [], 1 + slots⟩

theorem action_count (key : Lifetimes.Key) (privateKeys : Nat → List Lifetimes.Key)
    (slots epoch period n : Nat) :
    (CallMemoryIterations.actions (body key privateKeys slots epoch period) n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [CallMemoryIterations.actions, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at *
      simpa [body] using congrArg (· + 1) ih

theorem chunk_eq (key : Lifetimes.Key) (privateKeys : Nat → List Lifetimes.Key)
    (slots epoch period i : Nat) :
    CallMemoryIterations.chunk (body key privateKeys slots epoch period) i =
      [.enter i (summary key privateKeys slots epoch period i),
       .leave i (summary key privateKeys slots epoch period i)] := by
  simp [CallMemoryIterations.chunk, CallMemoryIterations.offset, action_count,
    CallMemoryIterations.indexed, body, List.zipIdx_cons]

theorem local_order (env : String → Nat) (key : Lifetimes.Key)
    (privateKeys : Nat → List Lifetimes.Key) (slots epoch period i : Nat) (positive : 0 < period) :
    (CallMemoryIterations.chunk (body key privateKeys slots epoch period) i).Pairwise
      (CallMemoryIterations.before env) := by
  rw [chunk_eq]
  simp [List.pairwise_cons, CallMemoryIterations.before, Event.time, Event.rank,
    summary, Nat.add_mul, positive]

theorem between (env : String → Nat) (key : Lifetimes.Key)
    (privateKeys : Nat → List Lifetimes.Key) (slots epoch period i j : Nat)
    (positive : 0 < period) (less : i < j)
    (a b : Event) (ha : a ∈ CallMemoryIterations.chunk
      (body key privateKeys slots epoch period) i)
    (hb : b ∈ CallMemoryIterations.chunk (body key privateKeys slots epoch period) j) :
    CallMemoryIterations.before env a b := by
  have starts : i * period < j * period := Nat.mul_lt_mul_of_pos_right less positive
  have separated : (i + 1) * period ≤ j * period :=
    Nat.mul_le_mul_right period (by omega)
  simp only [Nat.add_mul, Nat.one_mul] at separated
  rw [chunk_eq] at ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [CallMemoryIterations.before, Event.time, Event.rank, summary, Nat.add_mul,
      positive] <;> omega

theorem local_run (timing : SysParams) (env : String → Nat) (key : Lifetimes.Key)
    (privateKeys : Nat → List Lifetimes.Key) (slots epoch period i : Nat)
    (distinct : Lifetimes.unique (privateKeys i) = true) (disjoint : key ∉ privateKeys i) :
    run timing env (CallMemoryIterations.chunk (body key privateKeys slots epoch period) i)
      (boundary key slots epoch period i) =
      some (boundary key slots epoch period (i + 1)) := by
  have scope : CallMemoryClosedFamily.Scope [key]
      (summary key privateKeys slots epoch period i) := by
    refine ⟨?_, by simp [summary], ?_, rfl⟩
    · simpa [summary, Summary.valid, disjoint, Lifetimes.unique, Nat.add_mul] using distinct
    · intro other member equal
      simp only [List.mem_singleton] at equal
      exact disjoint (equal ▸ member)
  have closed : CallMemoryClosedFamily.Closed [key] (epoch + i * period) (1 + slots)
      (boundary key slots epoch period i) := by
    cases i <;> constructor <;>
      simp [boundary, initial, Lifetimes.initial]
  rw [chunk_eq]
  rw [CallMemoryClosedFamily.roundtrip timing env i closed scope (Nat.le_refl _)]
  cases i <;>
    simp [CallMemoryClosedFamily.returned, CallMemoryClosedFamily.locked,
      boundary, initial, Lifetimes.initial, summary]

/-- One local entry/return proof constructs every loop length, with exact global call IDs. -/
def certificate (timing : SysParams) (env : String → Nat) (key : Lifetimes.Key)
    (privateKeys : Nat → List Lifetimes.Key) (slots epoch period n : Nat)
    (positive : 0 < period)
    (distinct : ∀ i, Lifetimes.unique (privateKeys i) = true)
    (disjoint : ∀ i, key ∉ privateKeys i) :
    Certificate timing env (CallMemoryIterations.actions
      (body key privateKeys slots epoch period) n) [key] :=
  CallMemoryIterations.certificate timing env (body key privateKeys slots epoch period)
    (boundary key slots epoch period) [key] n rfl (by simp [Lifetimes.unique])
    (by cases n <;> rfl)
    (fun i _ ↦ local_order env key privateKeys slots epoch period i positive)
    (fun i j hij _ a ha b hb ↦ between env key privateKeys slots epoch period i j
      positive hij a b ha hb)
    (fun i _ ↦ local_run timing env key privateKeys slots epoch period i (distinct i) (disjoint i))

theorem final_peak (timing : SysParams) (env : String → Nat) (key : Lifetimes.Key)
    (privateKeys : Nat → List Lifetimes.Key) (slots epoch period n : Nat)
    (positive : 0 < period) (distinct : ∀ i, Lifetimes.unique (privateKeys i) = true)
    (disjoint : ∀ i, key ∉ privateKeys i) :
    (certificate timing env key privateKeys slots epoch period n positive distinct disjoint).final.peak
      = if n = 0 then 1 else 1 + slots := by
  cases n <;> rfl

#verify_clean action_count
#verify_clean chunk_eq
#verify_clean local_order
#verify_clean between
#verify_clean local_run
#verify_clean certificate
#verify_clean final_peak
end FormalRV.QParamSpecSys.CallMemoryClosedCalls
