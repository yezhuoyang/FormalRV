import FormalRV.QParamSpecSys.Core.Spec
import FormalRV.Verifier.ProofGate

/-!
# Allocation ledger for finite system regions

This module defines an explicit allocation ledger for the system AST and nanosecond timing table: keys,
`Lease` and `Ledger`, the per-operation key lists (`allocationKeys`, `workspaceKeys`, `releasedKeys`,
`usedKeys`), the transition `validStep`, `advance`, `step` and `run`, and the whole-program `check`. It
proves validity, ownership, peak and uniqueness facts such as `step_owned_ready`, `run_peak_mono`,
`run_unique`, `run_peak_attained` and `prefix_live_le_final_peak`.

## Scope

This certificate checks finite, straight-line regions. Calls, loops and runtime guards are refused by
`flatten` (`unsupported_refused`); they require a separately justified composition rule rather than the
last-iteration projection used by the reporting walks. The initial live sites are an explicit caller
obligation. Measurement preserves ownership; only `releaseAncilla` releases it, including factory
workspace. The checker validates identities, allocation widths, allocation readiness, operation exclusion
and release readiness. It does not establish a stabilizer circuit's quantum meaning, syndrome decoding
completeness or a physical implementation of a factory; those are separate contracts.
-/

namespace FormalRV.QParamSpecSys.Lifetimes

open FormalRV.System.SysProg FormalRV.QEC.Parametric

abbrev Key := Reg × Nat

/-- Every supported node is retained; unsupported control never becomes an empty trace. -/
def flatten : SysProg → Option (List SysOp)
  | .skip => some []
  | .op o => some [o]
  | .seq a b => do return (← flatten a) ++ (← flatten b)
  | .guard _ _ | .forRange _ _ _ _ _ | .call _ _ _ => none

/-- An allocated physical site remains reserved even between operations. -/
structure Lease where
  key : Key
  busyUntil : Nat
  deriving DecidableEq, Repr

/-- `peak` counts all live leases, including idle ancillas and unreleased factory workspace. -/
structure Ledger where
  live : List Lease
  peak : Nat
  lastStart : Nat
  deriving DecidableEq, Repr

/-- Inclusive printed runs and instruction counts use one expansion convention. -/
def siteKeys (env : String → Nat) (fallback : Nat) (q : Site) : List Key :=
  siteKeysAt env fallback q

def keysOf (env : String → Nat) (fallback : Nat) (qs : List Site) : List Key :=
  qs.flatMap (siteKeys env fallback)

/-- Empty or reversed ranges cannot stand for resource requests. -/
def validSites (env : String → Nat) (fallback : Nat) (qs : List Site) : Bool :=
  qs.all fun q ↦ !(siteKeys env fallback q).isEmpty

def unique (ks : List Key) : Bool := decide ks.Nodup

/-- The count names the entire allocation, not one count for each operand. -/
def allocationKeys (env : String → Nat) (o : SysOp) : List Key :=
  match o.kind with
  | .requestAncilla n => keysOf env (n.eval env) o.qubits
  | _ => []

def workspaceKeys (env : String → Nat) (o : SysOp) : List Key := keysOf env 1 o.work

def releasedKeys (env : String → Nat) (o : SysOp) : List Key :=
  match o.kind with
  | .releaseAncilla n => keysOf env (n.eval env) o.qubits
  | _ => []

def usedKeys (env : String → Nat) (o : SysOp) : List Key :=
  match o.kind with
  | .requestAncilla _ | .releaseAncilla _ => []
  | _ => keysOf env 1 o.qubits

/-- Named allocation/release counts must agree with the named physical range. -/
def shapeOK (env : String → Nat) (o : SysOp) : Bool :=
  let counted := match o.kind with
    | .requestAncilla n | .releaseAncilla n =>
        0 < n.eval env && (keysOf env (n.eval env) o.qubits).length == n.eval env &&
          validSites env (n.eval env) o.qubits
    | _ => validSites env 1 o.qubits
  let workspace := match o.kind with
    | .requestMagic _ => !o.work.isEmpty && validSites env 1 o.work
    | _ => o.work.isEmpty
  counted && workspace && unique (keysOf env
    (match o.kind with | .requestAncilla n | .releaseAncilla n => n.eval env | _ => 1)
    o.qubits) && unique (workspaceKeys env o)

def available (L : Ledger) (t : Nat) (k : Key) : Bool :=
  L.live.any fun l ↦ l.key == k && l.busyUntil ≤ t

/-- A release cannot erase a different site or release a site whose final operation is running. -/
def validStep (P : SysParams) (env : String → Nat) (L : Ledger) (o : SysOp) : Bool :=
  let t := Time.toNs env o.startAt
  let opens := allocationKeys env o ++ workspaceKeys env o
  shapeOK env o && L.lastStart ≤ t &&
    unique opens &&
    opens.all (fun k ↦ !L.live.any (fun l ↦ l.key == k)) &&
    (usedKeys env o ++ releasedKeys env o).all (available L t) &&
    -- Zero-duration releases are events; every operation that holds a site takes time.
    (match o.kind with
     | .releaseAncilla _ => true
     | _ => decide (0 < opHoldNsAt P env o.kind))

/-- Update the same identities checked by `validStep`; there is no anonymous Nat subtraction. -/
def advance (P : SysParams) (env : String → Nat) (L : Ledger) (o : SysOp) : Ledger :=
  let t := Time.toNs env o.startAt
  let finish := t + opHoldNsAt P env o.kind
  let frees := releasedKeys env o
  let uses := usedKeys env o
  let kept := (L.live.filter fun l ↦ !frees.contains l.key).map fun l ↦
    if uses.contains l.key then { l with busyUntil := finish } else l
  let opened : List Lease :=
    (allocationKeys env o ++ workspaceKeys env o).map fun k ↦ ⟨k, finish⟩
  let live := kept ++ opened
  ⟨live, max L.peak live.length, t⟩

/-- The checked transition remains executable and can be reused independently for a region. -/
def step (P : SysParams) (env : String → Nat) (L : Ledger) (o : SysOp) : Option Ledger :=
  if validStep P env L o then some (advance P env L o) else none

def run (P : SysParams) (env : String → Nat) : List SysOp → Ledger → Option Ledger
  | [], L => some L
  | o :: os, L => (step P env L o).bind (run P env os)

def initial (ks : List Key) : Ledger := ⟨ks.map (fun k ↦ ⟨k, 0⟩), ks.length, 0⟩

theorem initial_live_le_peak (ks : List Key) : (initial ks).live.length ≤ (initial ks).peak := by
  simp [initial]

theorem initial_unique (ks : List Key) (h : unique ks = true) :
    ((initial ks).live.map Lease.key).Nodup := by
  simpa [initial, List.map_map, Function.comp_def] using! (of_decide_eq_true h : ks.Nodup)

/-- A program certificate is tied to its exact supported AST and explicit input allocation. -/
def check (P : SysParams) (env : String → Nat) (inputs : List Key) (p : SysProg) :
    Option Ledger := do
  if !unique inputs then none
  else run P env (← flatten p) (initial inputs)

/-- Successful steps expose all checked preconditions for subsequent semantic proofs. -/
theorem step_valid {P : SysParams} {env : String → Nat} {L L' : Ledger} {o : SysOp}
    (h : step P env L o = some L') : validStep P env L o = true := by
  unfold step at h
  split at h
  · assumption
  · contradiction

theorem step_eq_advance {P : SysParams} {env : String → Nat} {L L' : Ledger} {o : SysOp}
    (h : step P env L o = some L') : L' = advance P env L o := by
  unfold step at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

/-- A checked instruction can only use or release identities already owned and ready. -/
theorem step_owned_ready {P : SysParams} {env : String → Nat} {L L' : Ledger} {o : SysOp}
    (h : step P env L o = some L') {k : Key}
    (hk : k ∈ usedKeys env o ++ releasedKeys env o) :
    ∃ l ∈ L.live, l.key = k ∧ l.busyUntil ≤ Time.toNs env o.startAt := by
  have hv := step_valid h
  simp only [validStep, Bool.and_eq_true] at hv
  have ha := List.all_eq_true.mp hv.1.2 k hk
  simpa [available, List.any_eq_true] using! ha

/-- Recorded peaks never fall when ownership is returned. -/
theorem step_peak_mono {P : SysParams} {env : String → Nat} {L L' : Ledger} {o : SysOp}
    (h : step P env L o = some L') : L.peak ≤ L'.peak := by
  rw [step_eq_advance h]
  exact Nat.le_max_left _ _

/-- Every successful step records the size of its complete live allocation. -/
theorem step_live_le_peak {P : SysParams} {env : String → Nat} {L L' : Ledger} {o : SysOp}
    (h : step P env L o = some L') : L'.live.length ≤ L'.peak := by
  rw [step_eq_advance h]
  exact Nat.le_max_right _ _

/-- The transition removes exactly the released identities and appends exactly the opened ones. -/
theorem advance_live_keys (P : SysParams) (env : String → Nat) (L : Ledger) (o : SysOp) :
    (advance P env L o).live.map Lease.key =
      ((L.live.map Lease.key).filter fun k ↦ !(releasedKeys env o).contains k) ++
        (allocationKeys env o ++ workspaceKeys env o) := by
  simp [advance, List.map_map, Function.comp_def, List.filter_map, apply_ite]

/-- A checked transition preserves one owner per allocated identity. -/
theorem step_unique {P : SysParams} {env : String → Nat} {L L' : Ledger} {o : SysOp}
    (hL : (L.live.map Lease.key).Nodup) (h : step P env L o = some L') :
    (L'.live.map Lease.key).Nodup := by
  have hv := step_valid h
  simp only [validStep, Bool.and_eq_true] at hv
  have hopen : (allocationKeys env o ++ workspaceKeys env o).Nodup :=
    of_decide_eq_true hv.1.1.1.2
  have hfresh := List.all_eq_true.mp hv.1.1.2
  rw [step_eq_advance h, advance_live_keys, List.nodup_append]
  refine ⟨hL.filter _, hopen, ?_⟩
  intro a ha b hb hab
  subst b
  have ha' := (List.mem_filter.mp ha).1
  obtain ⟨l, hl, hkey⟩ := List.mem_map.mp ha'
  have hf := hfresh a hb
  have hany : L.live.any (fun l ↦ l.key == a) = true :=
    List.any_eq_true.mpr ⟨l, hl, by simp [hkey]⟩
  rw [hany] at hf
  cases hf

/-- Composition uses exactly the same interpreter and carries ownership across the boundary. -/
theorem run_append (P : SysParams) (env : String → Nat) (a b : List SysOp) (L : Ledger) :
    run P env (a ++ b) L = (run P env a L).bind (run P env b) := by
  induction a generalizing L with
  | nil => rfl
  | cons o os ih =>
      simp only [List.cons_append, run]
      cases hs : step P env L o with
      | none => rfl
      | some L' => exact ih L'

theorem run_peak_mono {P : SysParams} {env : String → Nat} {os : List SysOp}
    {L L' : Ledger} (h : run P env os L = some L') : L.peak ≤ L'.peak := by
  induction os generalizing L with
  | nil => cases Option.some.inj h; exact Nat.le_refl _
  | cons o os ih =>
      simp only [run] at h
      cases hs : step P env L o with
      | none => simp [hs] at h
      | some next =>
          simp only [hs, Option.bind_some] at h
          exact (step_peak_mono hs).trans (ih h)

theorem run_live_le_peak {P : SysParams} {env : String → Nat} {os : List SysOp}
    {L L' : Ledger} (hL : L.live.length ≤ L.peak) (h : run P env os L = some L') :
    L'.live.length ≤ L'.peak := by
  induction os generalizing L with
  | nil => cases Option.some.inj h; exact hL
  | cons o os ih =>
      simp only [run] at h
      cases hs : step P env L o with
      | none => simp [hs] at h
      | some next =>
          simp only [hs, Option.bind_some] at h
          exact ih (step_live_le_peak hs) h

theorem run_unique {P : SysParams} {env : String → Nat} {os : List SysOp}
    {L L' : Ledger} (hL : (L.live.map Lease.key).Nodup) (h : run P env os L = some L') :
    (L'.live.map Lease.key).Nodup := by
  induction os generalizing L with
  | nil => cases Option.some.inj h; exact hL
  | cons o os ih =>
      simp only [run] at h
      cases hs : step P env L o with
      | none => simp [hs] at h
      | some next =>
          simp only [hs, Option.bind_some] at h
          exact ih (step_unique hL hs) h

/-- A reported peak is attained by an actual prefix allocation or is the incoming peak. -/
theorem run_peak_attained {P : SysParams} {env : String → Nat} {os : List SysOp}
    {L L' : Ledger} (h : run P env os L = some L') :
    L'.peak = L.peak ∨ ∃ a b mid,
      os = a ++ b ∧ run P env a L = some mid ∧ L'.peak = mid.live.length := by
  induction os generalizing L with
  | nil => cases Option.some.inj h; exact Or.inl rfl
  | cons o os ih =>
      simp only [run] at h
      cases hs : step P env L o with
      | none => simp [hs] at h
      | some next =>
          simp only [hs, Option.bind_some] at h
          rcases ih h with heq | ⟨a, b, mid, hab, hrun, hpeak⟩
          · have hmax : next.peak = max L.peak next.live.length := by
              rw [step_eq_advance hs]
              rfl
            by_cases hle : L.peak ≤ next.live.length
            · refine Or.inr ⟨[o], os, next, rfl, ?_, ?_⟩
              · simp [run, hs]
              · exact heq.trans (hmax.trans (Nat.max_eq_right hle))
            · exact Or.inl (heq.trans (hmax.trans (Nat.max_eq_left (by omega))))
          · refine Or.inr ⟨o :: a, b, mid, by simp [hab], ?_, hpeak⟩
            simpa [run, hs] using! hrun

/-- One final bound controls every checked prefix, including allocations idle between gates. -/
theorem prefix_live_le_final_peak {P : SysParams} {env : String → Nat}
    {a b : List SysOp} {L mid final : Ledger} (hL : L.live.length ≤ L.peak)
    (ha : run P env a L = some mid) (hab : run P env (a ++ b) L = some final) :
    mid.live.length ≤ final.peak := by
  rw [run_append, ha] at hab
  exact (run_live_le_peak hL ha).trans (run_peak_mono hab)

/-- No unsupported control construct receives a partial lifetime certificate. -/
theorem unsupported_refused (P : SysParams) (env : String → Nat) (inputs : List Key)
    (records : List RecordBand) (body : SysProg) (name : String) (args : List IdxExpr)
    (v : String) (lo hi : IdxExpr) (period start : Time) :
    check P env inputs (.guard records body) = none ∧
      check P env inputs (.forRange v lo hi period body) = none ∧
      check P env inputs (.call name args start) = none := by
  simp [check, flatten]

#verify_clean step_valid
#verify_clean initial_live_le_peak
#verify_clean initial_unique
#verify_clean step_eq_advance
#verify_clean step_owned_ready
#verify_clean step_peak_mono
#verify_clean step_live_le_peak
#verify_clean advance_live_keys
#verify_clean step_unique
#verify_clean run_append
#verify_clean run_peak_mono
#verify_clean run_live_le_peak
#verify_clean run_unique
#verify_clean run_peak_attained
#verify_clean prefix_live_le_final_peak
#verify_clean unsupported_refused

end FormalRV.QParamSpecSys.Lifetimes
