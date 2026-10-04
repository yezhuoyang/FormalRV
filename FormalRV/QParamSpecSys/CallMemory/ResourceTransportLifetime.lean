import FormalRV.QParamSpecSys.Composition.ResourceTransport
import FormalRV.QParamSpecSys.Core.OrderingTransport
import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract

/-! Reuse a complete local lifetime contract after injective address rebinding. Borrowing,
returns, readiness and the peak are derived from local instruction images, not supplied as
new execution premises. The canonical lifetime checker and its source ordering stay unchanged.
-/
namespace FormalRV.QParamSpecSys.ResourceTransport
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (ρ : Renaming) (fromEnv toEnv : String → Nat)

theorem qubit_eraseDups (keys : List Key) :
    (keys.map ρ.qubit).eraseDups = keys.eraseDups.map ρ.qubit := by
  have go (keys seen : List Key) :
      List.eraseDupsBy.loop (· == ·) (keys.map ρ.qubit) (seen.map ρ.qubit) =
        (List.eraseDupsBy.loop (· == ·) keys seen).map ρ.qubit := by
    induction keys generalizing seen with
    | nil => simp [List.eraseDupsBy.loop]
    | cons key keys ih =>
      simp only [List.map_cons, List.eraseDupsBy.loop, List.any_map, Function.comp_def,
        qubit_beq]
      split
      · exact ih seen
      · exact ih (key :: seen)
  exact go keys []

theorem borrowed_image {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    borrowed toEnv targets = (borrowed fromEnv sources).map ρ.qubit := by
  let step (env : String → Nat) (state : List Key × List Key) (op : SysOp) :=
    (state.1 ++ LifetimeFrame.opened env op,
      state.2 ++ (usedKeys env op ++ releasedKeys env op).filter
        (fun key ↦ !state.1.contains key))
  have scan (seen inputs : List Key) :
      targets.foldl (step toEnv) (seen.map ρ.qubit, inputs.map ρ.qubit) =
      let result := sources.foldl (step fromEnv) (seen, inputs)
      (result.1.map ρ.qubit, result.2.map ρ.qubit) := by
    induction images generalizing seen inputs with
    | nil => rfl
    | cons h tail ih =>
      simp only [List.foldl_cons, step, LifetimeFrame.opened, h.allocation, h.work, h.used,
        h.release, ← List.map_append, List.filter_map, Function.comp_def, qubit_contains]
      exact ih _ _
  have result := congrArg Prod.snd (scan [] [])
  simp only [List.map_nil] at result
  change (targets.foldl (step toEnv) ([], [])).2.eraseDups =
    (sources.foldl (step fromEnv) ([], [])).2.eraseDups.map ρ.qubit
  rw [result, qubit_eraseDups]

@[simp] theorem memory_initial (inputs : List Key) :
    memory ρ (initial inputs) = initial (inputs.map ρ.qubit) := by
  simp [memory, initial, lease, List.map_map, Function.comp_def]

theorem retained_image (inputs : List Key) (state : Ledger) :
    retained (inputs.map ρ.qubit) (memory ρ state) = (retained inputs state).map (lease ρ) := by
  simp [retained, memory, lease, List.filter_map, Function.comp_def]

theorem preserves_image {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (inputs : List Key) (state : Ledger) :
    preservesInputs toEnv (inputs.map ρ.qubit) targets (memory ρ state) =
      preservesInputs fromEnv inputs sources state := by
  have released : targets.all (fun op ↦ (releasedKeys toEnv op).all
      (fun key ↦ !(inputs.map ρ.qubit).contains key)) =
      sources.all (fun op ↦ (releasedKeys fromEnv op).all (fun key ↦ !inputs.contains key)) := by
    induction images with
    | nil => rfl
    | cons h tail ih => simp only [List.all_cons, h.release, List.all_map,
        Function.comp_def, qubit_contains, ih]
  simp only [preservesInputs, released, memory, List.all_map, List.any_map,
    Function.comp_def, lease, qubit_beq]

theorem windows_image (timing : SysParams) (start finish : Nat) {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    targets.all (fun op ↦ decide (start ≤ op.startAt.toNs toEnv ∧
      op.startAt.toNs toEnv + opHoldNsAt timing toEnv op.kind ≤ finish)) =
    sources.all (fun op ↦ decide (start ≤ op.startAt.toNs fromEnv ∧
      op.startAt.toNs fromEnv + opHoldNsAt timing fromEnv op.kind ≤ finish)) := by
  induction images with
  | nil => rfl
  | cons h tail ih => simp only [List.all_cons, h.start, h.hold timing, ih]

theorem operations_ordered {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets) :
    List.Forall₂ (OpImage ρ fromEnv toEnv)
      (ordered fromEnv sources) (ordered toEnv targets) :=
  OrderingTransport.byTime (OpImage ρ fromEnv toEnv) _ _ (fun h ↦ h.start) images

/-- Local images transport the full canonical contract, including explicit returned ancillas. -/
def lifetimeContract {timing : SysParams} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {sources targets : List SysOp}
    (images : List.Forall₂ (OpImage ρ fromEnv toEnv) sources targets)
    (source : CallLifetimeContract.Certificate timing fromEnv fields name start finish sources) :
    CallLifetimeContract.Certificate timing toEnv fields name start finish targets := by
  have sorted : List.Forall₂ (OpImage ρ fromEnv toEnv)
      (ordered fromEnv sources) (ordered toEnv targets) :=
    operations_ordered ρ fromEnv toEnv images
  have inputs := borrowed_image ρ fromEnv toEnv sorted
  refine { source with
    ledger := memory ρ source.ledger
    lifetime := ?_
    inputsUnique := ?_
    windows := ?_
    inputsPreserved := ?_
    returnedCount := ?_
    returnReady := ?_ }
  · rw [inputs, ← memory_initial, memory_run ρ timing sorted, source.lifetime]
    rfl
  · rw [inputs, unique]; exact source.inputsUnique
  · rw [windows_image ρ fromEnv toEnv timing start finish sorted]; exact source.windows
  · rw [inputs, preserves_image ρ fromEnv toEnv sorted]; exact source.inputsPreserved
  · rw [inputs, retained_image, List.length_map]; exact source.returnedCount
  · simpa only [memory, List.all_map, Function.comp_def, lease] using source.returnReady

#verify_clean qubit_eraseDups
#verify_clean borrowed_image
#verify_clean retained_image
#verify_clean preserves_image
#verify_clean windows_image
#verify_clean lifetimeContract
end FormalRV.QParamSpecSys.ResourceTransport
