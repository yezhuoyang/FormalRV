import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine
import FormalRV.Compile.Lowering.Records.SymbolicRecordLookup
import FormalRV.Compile.Lowering.Resources.ResourcePitch

/-!
# Evaluated record summaries from symbolic loop-body exports

This module generates evaluated record summaries from symbolic body exports (`Context`, `entries`,
`cell`): single iterations use exact evaluated indices (`single`, `single_sound`), and repeated
iterations use checked affine coefficients and source write indices (`stride`, `stride_checked`).
`resolve`, `cell_eq`, `history_eq` and `lookup` show that lookup follows actual iteration order,
with arbitrary runtime outcomes.
-/

namespace FormalRV.Compile.SymbolicLoopRecords

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamPPM
open SymbolicRecordLookup (Entry)

structure Context where
  binder : String
  lower : Nat
  count : Nat
  pitch : Nat
  vars : String → Nat
  tables : FormalRV.Core.Symbolic.ArrEnv

def stride (ctx : Context) (source : Entry) : Nat :=
  (SymbolicLoopAffine.step ctx.binder source.index).getD 0

def supported (ctx : Context) (sites : List Nat) (source : Nat → Entry) : Bool :=
  sites.all (fun s ↦ (SymbolicLoopAffine.step ctx.binder (source s).index).isSome)

def entries (ctx : Context) (source : Nat → Entry) (s : Nat) : AffineLoopSummary.Entry :=
  SymbolicLoopAffine.entry (source s).reg ctx.binder (source s).index (stride ctx (source s))
    ctx.lower ctx.vars ctx.tables

def pairs (ctx : Context) (source : Nat → Entry) (i s : Nat) : TargetExecution.Pair :=
  let vars := Symbolic.Env.update ctx.vars ctx.binder (ctx.lower + i)
  ResourcePitch.band 0 ctx.pitch i
    ((source s).band.lo.eval vars ctx.tables, (source s).band.hi.eval vars ctx.tables)

def cell (ctx : Context) (source : Nat → Entry) (taken : Nat → Nat → Bool)
    (i s : Nat) : List RecordLedger.Write :=
  if taken i s then
    [⟨(source s).reg,
      (source s).index.eval (Symbolic.Env.update ctx.vars ctx.binder (ctx.lower + i)) ctx.tables,
      pairs ctx source i s⟩]
  else []

/-- One iteration needs no affine inversion or separation between different rows. -/
def single (ctx : Context) (source : Nat → Entry) (reg : CReg) (index : Nat) :
    List Nat → Except Unit (Option TargetExecution.Pair)
  | [] => .ok none
  | site :: rest =>
      if (source site).reg = reg ∧
          (source site).index.eval (Symbolic.Env.update ctx.vars ctx.binder ctx.lower) ctx.tables =
            index then
        if (source site).certain then .ok (some (pairs ctx source 0 site)) else .error ()
      else single ctx source reg index rest

theorem single_sound (ctx : Context) (sites : List Nat) (source : Nat → Entry)
    (taken : Nat → Nat → Bool)
    (executes : ∀ s ∈ sites, (source s).certain = true → taken 0 s = true)
    (reg : CReg) (index : Nat) (result : Option TargetExecution.Pair)
    (accepted : single ctx source reg index sites = .ok result) :
    RecordLedger.latest reg index (sites.flatMap (cell ctx source taken 0)) = result := by
  induction sites with
  | nil => exact Except.ok.inj accepted
  | cons site rest ih =>
      simp only [single] at accepted
      split at accepted
      · rename_i hit
        split at accepted
        · rename_i certain
          have takenHere := executes site (by simp) certain
          have equal := Except.ok.inj accepted
          rw [← equal]
          simp only [List.flatMap_cons, cell, takenHere, ite_true, List.singleton_append,
            RecordLedger.latest, RecordLedger.sameKey, Nat.add_zero, hit, and_self]
        · cases accepted
      · rename_i miss
        have tail := ih (fun s member ↦ executes s (by simp [member])) accepted
        cases outcome : taken 0 site <;>
          simpa only [List.flatMap_cons, cell, outcome, Bool.false_eq_true, ite_false, ite_true,
            List.nil_append, List.singleton_append, RecordLedger.latest, RecordLedger.sameKey,
            Nat.add_zero, miss] using tail

def resolve (ctx : Context) (sites : List Nat) (source : Nat → Entry)
    (reg : CReg) (index : Nat) : Except Unit (Option TargetExecution.Pair) :=
  if ctx.count = 0 then .ok none
  else if ctx.count = 1 then single ctx source reg index sites
  else if supported ctx sites source then
    AffineLoopLookup.resolve ctx.count sites (entries ctx source) (fun s ↦ (source s).certain)
      (pairs ctx source) reg index
  else .error ()

theorem stride_checked (accepted : supported ctx sites source = true) (member : s ∈ sites) :
    SymbolicLoopAffine.step ctx.binder (source s).index = some (stride ctx (source s)) := by
  have found := List.all_eq_true.mp accepted s member
  cases checked : SymbolicLoopAffine.step ctx.binder (source s).index with
  | none => simp [checked] at found
  | some value => simp [stride, checked]

theorem cell_eq (accepted : supported ctx sites source = true) (member : s ∈ sites)
    (taken : Nat → Nat → Bool) (i : Nat) :
    cell ctx source taken i s =
      AffineLoopSummary.cell (entries ctx source) (pairs ctx source) taken i s := by
  have indexed := SymbolicLoopAffine.entry_index (stride_checked accepted member)
    (source s).reg ctx.vars ctx.tables ctx.lower i
  simp only [cell, AffineLoopSummary.cell, entries, ← indexed]
  rfl

theorem history_eq (accepted : supported ctx sites source = true)
    (taken : Nat → Nat → Bool) :
    LoopRecordSummary.executed (List.range ctx.count).reverse sites (cell ctx source taken) =
      LoopRecordSummary.executed (List.range ctx.count).reverse sites
        (AffineLoopSummary.cell (entries ctx source) (pairs ctx source) taken) := by
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro s member
  exact cell_eq accepted member taken i

theorem lookup (ctx : Context) (sites : List Nat) (source : Nat → Entry)
    (taken : Nat → Nat → Bool)
    (executes : ∀ s ∈ sites, (source s).certain = true → ∀ i < ctx.count, taken i s = true)
    (reg : CReg) (index : Nat) (result : Option TargetExecution.Pair)
    (accepted : resolve ctx sites source reg index = .ok result)
    (base : Nat) (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply ((LoopRecordSummary.executed (List.range ctx.count).reverse sites
      (cell ctx source taken)).map (RecordLedger.shifted base)) caller).lookup reg index =
      (result.map (fun p ↦ (base + p.1, base + p.2))).orElse
        (fun _ ↦ caller.lookup reg index) := by
  unfold resolve at accepted
  split at accepted
  · rename_i empty
    have value : result = none := (Except.ok.inj accepted).symm
    subst result
    simp [empty, LoopRecordSummary.executed, RecordLedger.apply]
  · split at accepted
    · rename_i one
      have selected := single_sound ctx sites source taken
        (fun s member certain ↦ executes s member certain 0 (by omega)) reg index result accepted
      rw [RecordLedger.lookup, RecordLedger.latest_shifted]
      simp only [one, List.range_succ, List.range_zero, List.nil_append,
        List.reverse_cons, List.reverse_nil, LoopRecordSummary.executed, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, selected]
    · split at accepted
      · rename_i supported
        rw [history_eq supported taken]
        exact AffineLoopReturn.lookup ctx.count sites (entries ctx source)
          (fun s ↦ (source s).certain) (pairs ctx source) taken executes reg index result
          accepted base caller
      · cases accepted

#verify_clean stride_checked
#verify_clean single_sound
#verify_clean cell_eq
#verify_clean history_eq
#verify_clean lookup

end FormalRV.Compile.SymbolicLoopRecords
