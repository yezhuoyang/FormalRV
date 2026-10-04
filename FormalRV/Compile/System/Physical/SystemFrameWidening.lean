import FormalRV.Compile.System.Physical.SystemFrameNative
import FormalRV.Compile.Register.AmbientCommutation

/-! A local frame read determines its native interpretation at every larger data capacity.
The proof handles sparse annotated supports, inclusive runs and unused namespace coordinates.
It is a universal reader law, not a finite comparison of caller-width Pauli words. -/
namespace FormalRV.Compile.SystemFrameWidening

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Framework.PauliSem
open SignedPauliMatrix AddressedPauliMatrix SystemInstrument
set_option autoImplicit false

abbrev Axes := List (Lifetimes.Key × Pauli)

def dense (axes : Axes) (width base : Nat) : PauliString :=
  ⟨.plus, (List.range width).map fun i ↦ (axes.lookup (.data, base + i)).getD .I⟩

theorem dense_at (axes : Axes) (width base i : Nat) (inside : i < width) :
    pauliAt (dense axes width base) i = (axes.lookup (.data, base + i)).getD .I := by
  simp [pauliAt, dense, inside]

theorem lookup_outside (axes : Axes) (width base i : Nat)
    (bounded : ∀ pair ∈ axes, base ≤ pair.1.2 ∧ pair.1.2 < base + width)
    (outside : ¬ (base ≤ i ∧ i < base + width)) : axes.lookup (.data, i) = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair member
  have different : (.data, i) ≠ pair.1 := by
    intro same
    have h := bounded pair member
    have index := congrArg Prod.snd same
    exact outside (by simpa only [← index] using h)
  simpa only [bne_iff_ne] using different

theorem dense_native (axes : Axes) (width base data ancillas : Nat)
    (fits : base + width ≤ data)
    (bounded : ∀ pair ∈ axes, base ≤ pair.1.2 ∧ pair.1.2 < base + width) :
    ambient (ancillas + data) data (ancillas + ·) (dense axes data 0) =
      ambient (ancillas + data) width (ancillas + base + ·) (dense axes width base) := by
  have point (j : Nat) (hj : j < ancillas + data) :
      pauliAt (ambient (ancillas + data) data (ancillas + ·) (dense axes data 0)) j =
        pauliAt (ambient (ancillas + data) width (ancillas + base + ·)
          (dense axes width base)) j := by
    by_cases hit : ∃ i, i < width ∧ j = ancillas + base + i
    · obtain ⟨i, hi, rfl⟩ := hit
      have left := ambient_at (ancillas + data) data (ancillas + ·) (dense axes data 0)
        (base + i) (by omega) (by dsimp; omega)
        (by intro k hk same; dsimp only at same; omega)
      have right := ambient_at (ancillas + data) width (ancillas + base + ·)
        (dense axes width base) i hi (by dsimp; omega)
        (by intro k hk same; dsimp only at same; omega)
      rw [dense_at axes data 0 (base + i) (by omega)] at left
      rw [dense_at axes width base i hi] at right
      simp only [Nat.zero_add, Nat.add_assoc] at left right ⊢
      exact left.trans right.symm
    · have right := AmbientCommutation.outside (dense axes width base) j hj
        (fun i hi same ↦ hit ⟨i, hi, same.symm⟩)
      rw [right]
      by_cases dataHit : ancillas ≤ j ∧ j < ancillas + data
      · have index : ancillas + (j - ancillas) = j := by omega
        rw [← index, ambient_at (ancillas + data) data (ancillas + ·)
          (dense axes data 0) (j - ancillas) (by omega) (by dsimp; omega)
          (by intro k hk same; dsimp only at same; omega),
          dense_at axes data 0 (j - ancillas) (by omega)]
        have outside : ¬ (base ≤ j - ancillas ∧ j - ancillas < base + width) := by
          intro inside
          exact hit ⟨j - ancillas - base, by omega, by omega⟩
        simp only [Nat.zero_add, lookup_outside axes width base (j - ancillas) bounded outside]
        rfl
      · exact AmbientCommutation.outside (dense axes data 0) j hj
          (fun i hi same ↦ dataHit (by omega))
  change (⟨.plus, _⟩ : PauliString) = ⟨.plus, _⟩
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have inside : i < ancillas + data := by simpa using hi
    simpa [pauliAt, ambient, inside] using point i inside

/-- A successful strict local reader suffices at every larger caller capacity. -/
theorem read (space : SystemPhysicalArena.Space) (width base : Nat)
    (fits : base + width ≤ space.data) (env : Environment) (op : SysOp) (word : PauliString)
    (accepted : SystemFrameExecution.read width base env op = some word) :
    SystemFrameNative.read space env op =
      some (ambient space.width width (space.ancillas + base + ·) word) := by
  unfold SystemFrameExecution.read at accepted
  split at accepted
  next metadata =>
    unfold SystemFrameNative.read SystemFrameExecution.read
    rw [if_pos metadata]
    unfold SystemConsumer.frameWord at accepted ⊢
    obtain ⟨groups, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
    rw [parsed]
    simp only [Option.bind_eq_bind, Option.bind_some]
    dsimp only at rest
    split at rest
    next valid =>
      have parts := valid
      simp only [Bool.and_eq_true] at parts
      have bounds : ∀ pair ∈ groups.flatten,
          base ≤ pair.1.2 ∧ pair.1.2 < base + width := by
        intro pair member
        have good := List.all_eq_true.mp parts.2 pair member
        simp only [Bool.and_eq_true, decide_eq_true_eq] at good
        exact ⟨good.1.2, good.2⟩
      have larger : groups.flatten.all (fun (key, _) ↦
          key.1 == .data && 0 ≤ key.2 && key.2 < 0 + space.data) = true := by
        apply List.all_eq_true.mpr
        intro pair member
        have good := List.all_eq_true.mp parts.2 pair member
        simp only [Bool.and_eq_true, decide_eq_true_eq] at good ⊢
        exact ⟨⟨good.1.1, Nat.zero_le _⟩, by omega⟩
      simp only [parts.1.1, parts.1.2, Bool.true_and, larger, if_true]
      have same : dense groups.flatten width base = word := Option.some.inj rest
      change some (ambient space.width space.data (space.ancillas + ·)
        (dense groups.flatten space.data 0)) = _
      have widened := dense_native groups.flatten width base space.data space.ancillas fits bounds
      rw [same] at widened
      exact congrArg some widened
    · contradiction
  · contradiction

#verify_clean dense_at
#verify_clean lookup_outside
#verify_clean dense_native
#verify_clean read

end FormalRV.Compile.SystemFrameWidening
