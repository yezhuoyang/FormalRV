import FormalRV.Compile.Execution.ExecutionSimulation

/-!
# Latest-writer semantics of exported records

This module gives the latest-writer semantics of exported records: a history of `Write`s is newest first, as
in R1's export lists, and `latest`, `apply` and `lookup` read it. Calls concatenate histories
(`latest_append`, `apply_append`), guards contribute only executed writes (`optional_absent`), and loop
exports may summarize many writes (`affine_loop`); a skipped summary must prove absence of a matching key
(`absent`, `unique`). `shifted` and `latest_shifted` translate record bands, and `resolve` with
`resolve_sound` produces a sound lookup `Decision`.
-/

namespace FormalRV.Compile.RecordLedger

open FormalRV.QParamPPM
open ExecutionSimulation

structure Write where
  reg : CReg
  index : Nat
  pair : TargetExecution.Pair

def sameKey (reg : CReg) (index : Nat) (write : Write) : Prop :=
  write.reg = reg ∧ write.index = index

instance (reg : CReg) (index : Nat) (write : Write) : Decidable (sameKey reg index write) :=
  inferInstanceAs (Decidable (write.reg = reg ∧ write.index = index))

def latest (reg : CReg) (index : Nat) : List Write → Option TargetExecution.Pair
  | [] => none
  | write :: rest => if sameKey reg index write then some write.pair else latest reg index rest

def apply (writes : List Write) (initial : Records) : Records :=
  writes.foldr (fun w records ↦ records.bind w.reg w.index w.pair) initial

theorem lookup (writes : List Write) (initial : Records) (reg : CReg) (index : Nat) :
    (apply writes initial).lookup reg index =
      (latest reg index writes).orElse (fun _ ↦ initial.lookup reg index) := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      by_cases key : sameKey reg index w
      · obtain ⟨hr, hi⟩ := key
        simp [apply, latest, Records.bind, sameKey, hr, hi]
      · have reverse : ¬ (reg = w.reg ∧ index = w.index) :=
          fun h ↦ key ⟨h.1.symm, h.2.symm⟩
        simpa only [apply, List.foldr_cons, Records.bind, ite_eq_right reverse,
          latest, ite_eq_right key] using! ih

theorem latest_append (newer older : List Write) (reg : CReg) (index : Nat) :
    latest reg index (newer ++ older) =
      (latest reg index newer).orElse (fun _ ↦ latest reg index older) := by
  induction newer with
  | nil => rfl
  | cons w rest ih => simp [latest, ih]; split <;> rfl

theorem apply_append (newer older : List Write) (initial : Records) :
    apply (newer ++ older) initial = apply newer (apply older initial) := by
  simp [apply, List.foldr_append]

theorem absent (writes : List Write) (reg : CReg) (index : Nat)
    (disjoint : ∀ w ∈ writes, ¬ sameKey reg index w) : latest reg index writes = none := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      simp only [latest, ite_eq_right (disjoint w (by simp))]
      exact ih (fun x hx ↦ disjoint x (by simp [hx]))

theorem unique (writes : List Write) (reg : CReg) (index : Nat) (pair : TargetExecution.Pair)
    (present : ∃ w ∈ writes, sameKey reg index w)
    (same : ∀ w ∈ writes, sameKey reg index w → w.pair = pair) :
    latest reg index writes = some pair := by
  induction writes with
  | nil => simp at present
  | cons w rest ih =>
      by_cases key : sameKey reg index w
      · simp [latest, key, same w (by simp) key]
      · rw [latest, ite_eq_right key]
        apply ih
        · obtain ⟨x, hx, hk⟩ := present
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (key hk)
          · exact ⟨x, hx, hk⟩
        · exact fun x hx ↦ same x (by simp [hx])

def shifted (base : Nat) (w : Write) : Write :=
  { w with pair := (base + w.pair.1, base + w.pair.2) }

theorem latest_shifted (writes : List Write) (base : Nat) (reg : CReg) (index : Nat) :
    latest reg index (writes.map (shifted base)) =
      (latest reg index writes).map (fun p ↦ (base + p.1, base + p.2)) := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      change (if sameKey reg index w then some (base + w.pair.1, base + w.pair.2)
        else latest reg index (rest.map (shifted base))) =
        (if sameKey reg index w then some w.pair else latest reg index rest).map _
      by_cases key : sameKey reg index w <;> simp [key, ih]

theorem optional_absent (writes : List Write) (taken : Bool) (reg : CReg) (index : Nat)
    (disjoint : ∀ w ∈ writes, ¬ sameKey reg index w) :
    latest reg index (if taken then writes else []) = none := by
  cases taken
  · rfl
  · exact absent writes reg index disjoint

theorem affine_loop (reg : CReg) (base stride lo trips selected : Nat)
    (positive : 0 < stride) (inside : selected ∈ List.range' lo trips)
    (pairs : Nat → TargetExecution.Pair) :
    latest reg (base + stride * selected)
      ((List.range' lo trips).reverse.map (fun i ↦
        ⟨reg, base + stride * i, pairs i⟩)) = some (pairs selected) := by
  apply unique
  · exact ⟨_, List.mem_map.mpr ⟨selected, List.mem_reverse.mpr inside, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro w hw hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have eq : stride * i = stride * selected := Nat.add_left_cancel hk.2
    have same : i = selected := Nat.eq_of_mul_eq_mul_left positive eq
    subst i
    rfl

inductive Decision where
  | hit (pair : TargetExecution.Pair)
  | miss
  | unknown

def Sound (reg : CReg) (index : Nat) (chunk : List Write × Decision) : Prop :=
  match chunk.2 with
  | .hit pair => latest reg index chunk.1 = some pair
  | .miss => latest reg index chunk.1 = none
  | .unknown => True

def resolve : List (List Write × Decision) → Except Unit (Option TargetExecution.Pair)
  | [] => .ok none
  | (_, .hit pair) :: _ => .ok (some pair)
  | (_, .miss) :: rest => resolve rest
  | (_, .unknown) :: _ => .error ()

theorem resolve_sound (reg : CReg) (index : Nat) (chunks : List (List Write × Decision))
    (sound : ∀ chunk ∈ chunks, Sound reg index chunk) (result : Option TargetExecution.Pair)
    (accepted : resolve chunks = .ok result) :
    latest reg index (chunks.map Prod.fst).flatten = result := by
  induction chunks with
  | nil => exact Except.ok.inj accepted
  | cons chunk rest ih =>
      obtain ⟨writes, decision⟩ := chunk
      have first := sound (writes, decision) (by simp)
      have tail := ih (fun c hc ↦ sound c (by simp [hc]))
      cases decision with
      | hit pair =>
          change latest reg index writes = some pair at first
          have eq : some pair = result := Except.ok.inj accepted
          simpa [latest_append, first, Sound] using! eq
      | miss =>
          change latest reg index writes = none at first
          simpa [latest_append, first] using! tail accepted
      | unknown => cases accepted

#verify_clean lookup
#verify_clean latest_append
#verify_clean apply_append
#verify_clean absent
#verify_clean unique
#verify_clean latest_shifted
#verify_clean optional_absent
#verify_clean affine_loop
#verify_clean resolve_sound

end FormalRV.Compile.RecordLedger
