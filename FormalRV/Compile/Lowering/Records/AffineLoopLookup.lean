import FormalRV.Compile.Lowering.Records.AffineLoopSummary

/-!
# Affine loop-export selectors by inversion and range checking

This module computes a loop-export selector by affine inversion and range checking (`readEntry`, `readSites`,
`resolve`, with `inversion`). A certain hit has the same last writer for every allowed outcome history, and an
uncertain hit is refused; `readEntry_sound`, `readSites_sound` and `resolve_sound` prove this, with the
row-separation admission check connecting site-grouped lookup to actual iteration order.
-/

namespace FormalRV.Compile.AffineLoopLookup

open FormalRV.QParamPPM
open AffineLoopSummary (Entry cell)
open RecordLedger (Write latest sameKey)

def readEntry (count : Nat) (entry : Entry) (certain : Bool)
    (pair : Nat → TargetExecution.Pair) (reg : CReg) (index : Nat) :
    Except Unit (Option TargetExecution.Pair) :=
  if entry.reg = reg then
    if 0 < entry.stride then
      let chosen := (index - entry.base) / entry.stride
      if entry.index chosen = index ∧ chosen < count then
        if certain then .ok (some (pair chosen)) else .error ()
      else .ok none
    else .error ()
  else .ok none

theorem inversion (entry : Entry) (positive : 0 < entry.stride) (i : Nat) :
    (entry.index i - entry.base) / entry.stride = i := by
  simp only [Entry.index, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left i positive

theorem readEntry_sound (count site : Nat) (entries : Nat → Entry)
    (certain : Bool) (pairs : Nat → Nat → TargetExecution.Pair) (taken : Nat → Nat → Bool)
    (executes : certain = true → ∀ i < count, taken i site = true)
    (reg : CReg) (index : Nat) (result : Option TargetExecution.Pair)
    (accepted : readEntry count (entries site) certain (fun i ↦ pairs i site) reg index =
      .ok result) :
    latest reg index ((List.range count).reverse.flatMap
      (fun i ↦ cell entries pairs taken i site)) = result := by
  unfold readEntry at accepted
  split at accepted
  · rename_i register
    split at accepted
    · rename_i positive
      dsimp only at accepted
      split at accepted
      · rename_i hit
        split at accepted
        · rename_i known
          have value := Except.ok.inj accepted
          rw [← value]
          apply RecordLedger.unique
          · refine ⟨⟨(entries site).reg, index,
              pairs ((index - (entries site).base) / (entries site).stride) site⟩,
              ?_, register, rfl⟩
            apply List.mem_flatMap.mpr
            refine ⟨_, List.mem_reverse.mpr (List.mem_range.mpr hit.2), ?_⟩
            simp [cell, executes known _ hit.2, hit.1]
          · intro w hw key
            obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
            have wk := AffineLoopSummary.cell_key entries pairs taken i site w hw
            have solved : (index - (entries site).base) / (entries site).stride = i := by
              rw [← key.2, wk.2]
              exact inversion _ positive i
            unfold cell at hw
            split at hw
            · obtain rfl := List.mem_singleton.mp hw
              simp only [solved]
            · simp at hw
        · cases accepted
      · rename_i miss
        have result_none : none = result := Except.ok.inj accepted
        rw [← result_none]
        apply RecordLedger.absent
        intro w hw key
        obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
        have wk := AffineLoopSummary.cell_key entries pairs taken i site w hw
        have solved : (index - (entries site).base) / (entries site).stride = i := by
          rw [← key.2, wk.2]
          exact inversion _ positive i
        exact miss ⟨by rw [solved, ← wk.2]; exact key.2,
          by rw [solved]; exact List.mem_range.mp (List.mem_reverse.mp hi)⟩
    · cases accepted
  · rename_i register
    have result_none : none = result := Except.ok.inj accepted
    rw [← result_none]
    apply RecordLedger.absent
    intro w hw key
    obtain ⟨i, _, hw⟩ := List.mem_flatMap.mp hw
    exact register ((AffineLoopSummary.cell_key entries pairs taken i site w hw).1.symm.trans key.1)

def readSites (count : Nat) (entries : Nat → Entry) (certain : Nat → Bool)
    (pairs : Nat → Nat → TargetExecution.Pair) (reg : CReg) (index : Nat) :
    List Nat → Except Unit (Option TargetExecution.Pair)
  | [] => .ok none
  | site :: rest => do
      let found ← readEntry count (entries site) (certain site) (fun i ↦ pairs i site) reg index
      match found with
      | some pair => .ok (some pair)
      | none => readSites count entries certain pairs reg index rest

theorem readSites_sound (count : Nat) (entries : Nat → Entry) (certain : Nat → Bool)
    (pairs : Nat → Nat → TargetExecution.Pair) (taken : Nat → Nat → Bool)
    (reg : CReg) (index : Nat) (sites : List Nat)
    (executes : ∀ s ∈ sites, certain s = true → ∀ i < count, taken i s = true)
    (result : Option TargetExecution.Pair)
    (accepted : readSites count entries certain pairs reg index sites = .ok result) :
    latest reg index (LoopRecordSummary.grouped (List.range count).reverse sites
      (cell entries pairs taken)) = result := by
  induction sites with
  | nil => exact Except.ok.inj accepted
  | cons site rest ih =>
      cases found : readEntry count (entries site) (certain site)
          (fun i ↦ pairs i site) reg index with
      | error error => simp [readSites, found, Except.bind, Bind.bind] at accepted
      | ok value =>
          have head := readEntry_sound count site entries (certain site) pairs taken
            (executes site (by simp)) reg index value found
          change latest reg index (_ ++ _) = _
          rw [RecordLedger.latest_append, head]
          cases value with
          | none =>
              exact ih (fun s hs ↦ executes s (by simp [hs]))
                (by simpa [readSites, found, Except.bind, Bind.bind] using! accepted)
          | some pair => simpa [readSites, found, Except.bind, Bind.bind] using! accepted

def resolve (count : Nat) (sites : List Nat) (entries : Nat → Entry) (certain : Nat → Bool)
    (pairs : Nat → Nat → TargetExecution.Pair) (reg : CReg) (index : Nat) :
    Except Unit (Option TargetExecution.Pair) :=
  if AffineLoopSummary.check count sites entries then
    readSites count entries certain pairs reg index sites
  else .error ()

theorem resolve_sound (count : Nat) (sites : List Nat) (entries : Nat → Entry)
    (certain : Nat → Bool) (pairs : Nat → Nat → TargetExecution.Pair)
    (taken : Nat → Nat → Bool)
    (executes : ∀ s ∈ sites, certain s = true → ∀ i < count, taken i s = true)
    (reg : CReg) (index : Nat) (result : Option TargetExecution.Pair)
    (accepted : resolve count sites entries certain pairs reg index = .ok result) :
    latest reg index (LoopRecordSummary.executed (List.range count).reverse sites
      (cell entries pairs taken)) = result := by
  unfold resolve at accepted
  split at accepted
  · rename_i ordered
    rw [LoopRecordSummary.transpose _ _ _
      (AffineLoopSummary.separated count sites entries pairs taken ordered)]
    exact readSites_sound count entries certain pairs taken reg index sites executes result accepted
  · cases accepted

#verify_clean inversion
#verify_clean readEntry_sound
#verify_clean readSites_sound
#verify_clean resolve_sound

end FormalRV.Compile.AffineLoopLookup
