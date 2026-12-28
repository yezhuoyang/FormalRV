import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMzFragment.ReleaseCells

/-!
# The fragment, its wire conditions and its carrier

The fragment `dFrag` and its wire conditions `dSafe`; `dSafe` as a verified decision procedure
(`dSafeB_iff`, `dSafe_of_dSafeB`); the introduction calculus of `dSafe` and of `dFrag`, one rule per
constructor (`dSafe_seq_of`, `dSafe_forRange_of`, `dFrag_seq_of`); non-capture, the side condition
a name-generic gadget lemma needs (`eval_cons_of_avoids`); and the carrier `dSem`, a function
because `EGate` has no conditional constructor, with its four `.seq` equations.
-/

namespace FormalRV.Shor.ProgramAdapters.CircMzFragment

open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.Core.BaseCom
open FormalRV.Core.Symbolic
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircGateBridge
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.EGateShift
open FormalRV.Arithmetic
open FormalRV.Arithmetic (shiftGate)
open scoped Matrix

set_option autoImplicit false

/-! ## §7. The fragment, its wire conditions, and its carrier

The carrier `dSem` (§7c) is a function on labels. A measured gate `EGate` would not do, because a
conditional whose body moves amplitude has the action `if f j then … else f`, which no fixed `EGate`
has for every `f`. Such conditionals occur in the gadgets `gLoop4Step` and `gUnloop3Step` of
Gidney 2025. `CircMeasuredRailBridge.cif_channel_pureOf` gives the channel of a conditional for any
body, and `dSem` has a matching arm. -/

/-- The density-safe measured fragment. -/
def dFrag : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b =>
      (isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
        || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
        || (dFrag a && dFrag b)
  | .cif _ b => dFrag b
  | .ite _ a b => dFrag a && dFrag b
  | .forRange _ _ _ b => dFrag b
  | .forRangeDown _ _ b => dFrag b
  | .embed _ b => dFrag b
  | _ => false

/-- Wire conditions, read off the syntax at the caller's environment and offset.

* **The three release cells require `off = 0`.**  A release aliases its record slot to its qubit
  (`Circ.mz q = measure q q ⨾ cif q (X q)`), and `Circ.toBaseCom` does not shift record slots, so
  at `off ≠ 0` the two are different wires.  For the Z-basis cell the channel is still exactly
  computable but is not "clear wire `off + q`" (`CircMeasuredRailBridge.mz_channel_general`, and
  `mz_general_label_differs`); for the two X-basis cells the output at `off ≠ 0` is a mixture and no
  `pureOf → pureOf` claim holds (§6c, item 2). The release at every offset is `Circ.mzInto q rec`,
  which has a separate record slot (`CircMeasuredRailBridge.mzInto_channel_pureOf`).
* **A `cif`'s guard bound is on the record slot, unshifted.**  `Circ.cif c b` lowers to
  `Com.meas (c.eval env aenv) b' cskip`, the same index `Circ.runAt` reads with `rd s.c`, so the
  obligation is `c.eval env aenv < dim` and not `off + c.eval env aenv < dim`. -/
def dSafe (dim : Nat) : Nat → Circ → QParam.GateLang.VarEnv → QParam.GateLang.ArrEnv → Prop
  | _, .skip, _, _ => 0 < dim
  | off, .X q, env, aenv => off + q.eval env aenv < dim
  | off, .CX a b, env, aenv =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
        ∧ a.eval env aenv ≠ b.eval env aenv
  | off, .CCX a b c, env, aenv =>
      off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim ∧ off + c.eval env aenv < dim
        ∧ a.eval env aenv ≠ b.eval env aenv ∧ a.eval env aenv ≠ c.eval env aenv
        ∧ b.eval env aenv ≠ c.eval env aenv
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
        ∧ q.eval env aenv ≠ t.eval env aenv
  -- The three release cells carry `off = 0` (see §6c and the docstring above).
  | off, .seq a b, env, aenv =>
      match isMz (Circ.seq a b) with
      | some q => off = 0 ∧ off + q.eval env aenv < dim
      | none =>
        match isMx (Circ.seq a b) with
        | some q => off = 0 ∧ off + q.eval env aenv < dim
        | none =>
          match isMxRz (Circ.seq a b) with
          | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
          | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv
  -- The guard wire is the record slot, unshifted — `Circ.cif c b` lowers to
  -- `Com.meas (c.eval env aenv) b' cskip`, matching `Circ.runAt`'s `rd s.c`.  The body is still
  -- offset-shifted, because a body acts on qubits.
  | off, .cif c b, env, aenv => c.eval env aenv < dim ∧ dSafe dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then dSafe dim off a env aenv else dSafe dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv
  | off, .forRangeDown v hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv
  | off, .embed o b, env, aenv => dSafe dim (off + o.eval env aenv) b env aenv
  | _, _, _, _ => False

/-! ### §7b. `dSafe` as a verified decision procedure

`dSafe` is `Prop`-valued and quantifies over loop indices, so it has no `Decidable` instance.
`dSafeB` is a `Bool` version of it, and `dSafeB_iff` proves the two equivalent. At a concrete layout
the wire conditions follow from `(dSafeB_iff …).mp rfl`. In the other direction,
`dSafeB dim … = false` gives `¬ dSafe dim …`, so "this device is too small" can be proved as well.
Such a proof covers one layout. A theorem for every layout needs the rules of §7d. -/

/-- The `Bool` version of `pSafe`, arm for arm. -/
def pSafeB (dim : Nat) : Nat → Circ → QParam.GateLang.VarEnv → QParam.GateLang.ArrEnv → Bool
  | _, .skip, _, _ => 0 < dim
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      (off + q.eval env aenv < dim) && (off + t.eval env aenv < dim)
        && (q.eval env aenv != t.eval env aenv)
  | off, .seq a b, env, aenv => pSafeB dim off a env aenv && pSafeB dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then pSafeB dim off a env aenv else pSafeB dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
        (fun k => pSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)
  | _, _, _, _ => false

/-- The `Bool` version of `dSafe`, arm for arm. -/
def dSafeB (dim : Nat) : Nat → Circ → QParam.GateLang.VarEnv → QParam.GateLang.ArrEnv → Bool
  | _, .skip, _, _ => 0 < dim
  | off, .X q, env, aenv => off + q.eval env aenv < dim
  | off, .CX a b, env, aenv =>
      (off + a.eval env aenv < dim) && (off + b.eval env aenv < dim)
        && (a.eval env aenv != b.eval env aenv)
  | off, .CCX a b c, env, aenv =>
      (off + a.eval env aenv < dim) && (off + b.eval env aenv < dim)
        && (off + c.eval env aenv < dim)
        && (a.eval env aenv != b.eval env aenv) && (a.eval env aenv != c.eval env aenv)
        && (b.eval env aenv != c.eval env aenv)
  | off, .Rz q _, env, aenv => off + q.eval env aenv < dim
  | off, .ctrl q (.Rz t _), env, aenv =>
      (off + q.eval env aenv < dim) && (off + t.eval env aenv < dim)
        && (q.eval env aenv != t.eval env aenv)
  | off, .seq a b, env, aenv =>
      match isMz (Circ.seq a b) with
      | some q => (off == 0) && (off + q.eval env aenv < dim)
      | none =>
        match isMx (Circ.seq a b) with
        | some q => (off == 0) && (off + q.eval env aenv < dim)
        | none =>
          match isMxRz (Circ.seq a b) with
          | some (q, P) =>
              (off == 0) && ((off + q.eval env aenv < dim) && pSafeB dim off P env aenv)
          | none => dSafeB dim off a env aenv && dSafeB dim off b env aenv
  | off, .cif c b, env, aenv => (c.eval env aenv < dim) && dSafeB dim off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then dSafeB dim off a env aenv else dSafeB dim off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
        (fun k => dSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)
  | off, .forRangeDown v hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv)).all
        (fun k => dSafeB dim off b ((v, k) :: env) aenv)
  | off, .embed o b, env, aenv => dSafeB dim (off + o.eval env aenv) b env aenv
  | _, _, _, _ => false

theorem pSafeB_iff (dim : Nat) : ∀ (c : Circ) (off : Nat) (env : QParam.GateLang.VarEnv)
    (aenv : QParam.GateLang.ArrEnv),
    pSafeB dim off c env aenv = true ↔ pSafe dim off c env aenv := by
  intro c
  induction c with
  | skip => intro off env aenv; simp [pSafeB, pSafe]
  | Rz _ _ => intro off env aenv; simp [pSafeB, pSafe]
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro off env aenv; simp [pSafeB, pSafe, and_assoc]
      all_goals intro off env aenv; simp [pSafeB, pSafe]
  | seq a b iha ihb =>
      intro off env aenv
      show (pSafeB dim off a env aenv && pSafeB dim off b env aenv) = true ↔
        (pSafe dim off a env aenv ∧ pSafe dim off b env aenv)
      rw [Bool.and_eq_true, iha off env aenv, ihb off env aenv]
  | ite p x y ihx ihy =>
      intro off env aenv
      show (if p.eval env aenv then pSafeB dim off x env aenv else pSafeB dim off y env aenv) = true
        ↔ (if p.eval env aenv then pSafe dim off x env aenv else pSafe dim off y env aenv)
      by_cases hp : p.eval env aenv = true
      · rw [ite_eq_left hp, ite_eq_left hp]; exact ihx off env aenv
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, ite_false]; exact ihy off env aenv
  | forRange v lo hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
              (fun k => pSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
              pSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro off env aenv; simp [pSafeB, pSafe]

/-- **The reflection bridge.**  `dSafeB` decides `dSafe`. -/
theorem dSafeB_iff (dim : Nat) : ∀ (c : Circ) (off : Nat) (env : QParam.GateLang.VarEnv)
    (aenv : QParam.GateLang.ArrEnv),
    dSafeB dim off c env aenv = true ↔ dSafe dim off c env aenv := by
  intro c
  induction c with
  | skip => intro off env aenv; simp [dSafeB, dSafe]
  | X _ => intro off env aenv; simp [dSafeB, dSafe]
  | CX _ _ => intro off env aenv; simp [dSafeB, dSafe, and_assoc]
  | CCX _ _ _ => intro off env aenv; simp [dSafeB, dSafe, and_assoc]
  | Rz _ _ => intro off env aenv; simp [dSafeB, dSafe]
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro off env aenv; simp [dSafeB, dSafe, and_assoc]
      all_goals intro off env aenv; simp [dSafeB, dSafe]
  | seq a b iha ihb =>
      intro off env aenv
      cases hmz : isMz (Circ.seq a b) with
      | some q =>
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none => _) = true ↔ _
          rw [hmz]
          show ((off == 0) && decide (off + q.eval env aenv < dim)) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none => _)
          rw [hmz]; simp
      | none =>
      cases hmx : isMx (Circ.seq a b) with
      | some q =>
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none =>
                  match isMx (Circ.seq a b) with
                  | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                  | none => _) = true ↔ _
          rw [hmz, hmx]
          show ((off == 0) && decide (off + q.eval env aenv < dim)) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some r => off = 0 ∧ off + r.eval env aenv < dim
               | none => _)
          rw [hmz, hmx]; simp
      | none =>
      cases hmxrz : isMxRz (Circ.seq a b) with
      | some qP =>
          obtain ⟨q, P⟩ := qP
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none =>
                  match isMx (Circ.seq a b) with
                  | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                  | none =>
                    match isMxRz (Circ.seq a b) with
                    | some (r, R) =>
                        (off == 0)
                          && (decide (off + r.eval env aenv < dim) && pSafeB dim off R env aenv)
                    | none => _) = true ↔ _
          rw [hmz, hmx, hmxrz]
          show ((off == 0)
              && (decide (off + q.eval env aenv < dim) && pSafeB dim off P env aenv)) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some r => off = 0 ∧ off + r.eval env aenv < dim
               | none =>
                 match isMxRz (Circ.seq a b) with
                 | some (r, R) => off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                 | none => _)
          rw [hmz, hmx, hmxrz, Bool.and_eq_true, Bool.and_eq_true, pSafeB_iff dim P off env aenv]
          simp
      | none =>
          show (match isMz (Circ.seq a b) with
                | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                | none =>
                  match isMx (Circ.seq a b) with
                  | some r => (off == 0) && decide (off + r.eval env aenv < dim)
                  | none =>
                    match isMxRz (Circ.seq a b) with
                    | some (r, R) =>
                        (off == 0)
                          && (decide (off + r.eval env aenv < dim) && pSafeB dim off R env aenv)
                    | none => dSafeB dim off a env aenv && dSafeB dim off b env aenv) = true ↔ _
          rw [hmz, hmx, hmxrz]
          show (dSafeB dim off a env aenv && dSafeB dim off b env aenv) = true ↔
            (match isMz (Circ.seq a b) with
             | some r => off = 0 ∧ off + r.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some r => off = 0 ∧ off + r.eval env aenv < dim
               | none =>
                 match isMxRz (Circ.seq a b) with
                 | some (r, R) => off = 0 ∧ off + r.eval env aenv < dim ∧ pSafe dim off R env aenv
                 | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv)
          rw [hmz, hmx, hmxrz, Bool.and_eq_true, iha off env aenv, ihb off env aenv]
  | cif cc bb ihb =>
      intro off env aenv
      show ((cc.eval env aenv < dim) && dSafeB dim off bb env aenv) = true ↔
        (cc.eval env aenv < dim ∧ dSafe dim off bb env aenv)
      rw [Bool.and_eq_true, ihb off env aenv]; simp
  | ite p x y ihx ihy =>
      intro off env aenv
      show (if p.eval env aenv then dSafeB dim off x env aenv else dSafeB dim off y env aenv) = true
        ↔ (if p.eval env aenv then dSafe dim off x env aenv else dSafe dim off y env aenv)
      by_cases hp : p.eval env aenv = true
      · rw [ite_eq_left hp, ite_eq_left hp]; exact ihx off env aenv
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, ite_false]; exact ihy off env aenv
  | forRange v lo hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
              (fun k => dSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
              dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | forRangeDown v hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv)).all
              (fun k => dSafeB dim off b ((v, k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | embed o b ih => intro off env aenv; exact ih (off + o.eval env aenv) env aenv
  | H _ | measure _ _ | prim _ _ | call _ _ | forRangeH _ _ _ _ | cifPar _ _ _ _ _ =>
      intro off env aenv; simp [dSafeB, dSafe]

/-- The direction a caller uses: evaluate, then lift. -/
theorem dSafe_of_dSafeB {dim off : Nat} {c : Circ} {env : QParam.GateLang.VarEnv}
    {aenv : QParam.GateLang.ArrEnv}
    (h : dSafeB dim off c env aenv = true) : dSafe dim off c env aenv :=
  (dSafeB_iff dim c off env aenv).mp h

/-- The other direction: a `false` evaluation refutes the wire conditions. -/
theorem not_dSafe_of_dSafeB {dim off : Nat} {c : Circ} {env : QParam.GateLang.VarEnv}
    {aenv : QParam.GateLang.ArrEnv}
    (h : dSafeB dim off c env aenv = false) : ¬ dSafe dim off c env aenv := by
  intro hs
  rw [(dSafeB_iff dim c off env aenv).mpr hs] at h
  exact absurd h (by simp)

/-! ### §7d. The `dSafe` introduction rules

One rule for each `Circ` constructor, at symbolic wire expressions and an arbitrary environment. A
gadget's wire conditions are assembled from its parts by applying these rules, for every layout. The
`.seq` rules hide the three recogniser calls in the definition of `dSafe`. Both loop rules quantify
over `k` below the loop's own trip count: an unbounded `∀ k` premise is unsatisfiable when the index
grows past the register. Where `dSafe` unfolds to an equivalence the rule is an `Iff`. -/

section Introduction

variable {dim off : Nat} {env : QParam.GateLang.VarEnv} {aenv : QParam.GateLang.ArrEnv}

/-! #### Leaves -/

theorem dSafe_skip_iff : dSafe dim off Circ.skip env aenv ↔ 0 < dim := Iff.rfl

theorem dSafe_X_iff {q : GExpr} :
    dSafe dim off (Circ.X q) env aenv ↔ off + q.eval env aenv < dim := Iff.rfl

theorem dSafe_CX_iff {a b : GExpr} :
    dSafe dim off (Circ.CX a b) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv) := Iff.rfl

theorem dSafe_CCX_iff {a b c : GExpr} :
    dSafe dim off (Circ.CCX a b c) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ off + c.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv ∧ a.eval env aenv ≠ c.eval env aenv
          ∧ b.eval env aenv ≠ c.eval env aenv) := Iff.rfl

theorem dSafe_Rz_iff {q k : GExpr} :
    dSafe dim off (Circ.Rz q k) env aenv ↔ off + q.eval env aenv < dim := Iff.rfl

/-- The language's `CZ`/`cphase`.  The distinctness clause is needed, because `controlled_Rz` on a
single wire is not a controlled phase. `demoMxRzGadget_dSafe_refuses_aliased_fixup` (§11) shows a
layout that violates it. -/
theorem dSafe_cphase_iff {q t k : GExpr} :
    dSafe dim off (Circ.ctrl q (Circ.Rz t k)) env aenv
      ↔ (off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
          ∧ q.eval env aenv ≠ t.eval env aenv) := Iff.rfl

theorem dSafe_CZ_iff {a b : GExpr} :
    dSafe dim off (Circ.CZ a b) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv) := Iff.rfl

/-! #### Structure -/

/-- `embed` changes the offset and not the environment. -/
theorem dSafe_embed_iff {o : GExpr} {b : Circ} :
    dSafe dim off (Circ.embed o b) env aenv ↔ dSafe dim (off + o.eval env aenv) b env aenv :=
  Iff.rfl

theorem dSafe_ite_iff {p : GPred} {a b : Circ} :
    dSafe dim off (Circ.ite p a b) env aenv
      ↔ (if p.eval env aenv then dSafe dim off a env aenv else dSafe dim off b env aenv) :=
  Iff.rfl

/-- Both branches safe implies the conditional safe. `dSafe` itself asks only for the branch that is
taken, and an unbound array symbol evaluates to `0`, so the wire conditions of a table-driven gadget
at an empty `ArrEnv` can hold without checking the gates that the real table selects. -/
theorem dSafe_ite_of {p : GPred} {a b : Circ}
    (ha : dSafe dim off a env aenv) (hb : dSafe dim off b env aenv) :
    dSafe dim off (Circ.ite p a b) env aenv := by
  show (if p.eval env aenv then _ else _)
  by_cases h : p.eval env aenv = true
  · rw [ite_eq_left h]; exact ha
  · simp only [Bool.not_eq_true] at h; rw [h]; simpa using hb

/-- The classical-feedback arm: bound the guard wire, then the body.

The guard bound is `c.eval env aenv < dim`, not shifted by `off`: `Circ.cif` lowers to a
`Com.meas` on the record slot, which `Circ.toBaseCom` does not offset (see `dSafe`'s docstring).
The body's obligation still carries `off`, because a body acts on qubits. -/
theorem dSafe_cif_iff {c : GExpr} {b : Circ} :
    dSafe dim off (Circ.cif c b) env aenv
      ↔ (c.eval env aenv < dim ∧ dSafe dim off b env aenv) := Iff.rfl

/-! #### Sequencing -/

/-- The `seq` rule.  The three recogniser hypotheses are `rfl` at any concrete head that is neither
`.measure` nor `.H`. -/
theorem dSafe_seq_of {a b : Circ}
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none)
    (ha : dSafe dim off a env aenv) (hb : dSafe dim off b env aenv) :
    dSafe dim off (Circ.seq a b) env aenv := by
  show (match isMz (Circ.seq a b) with
        | some q => off = 0 ∧ off + q.eval env aenv < dim
        | none =>
          match isMx (Circ.seq a b) with
          | some q => off = 0 ∧ off + q.eval env aenv < dim
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
            | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv)
  rw [h0, h1, h2]
  exact ⟨ha, hb⟩

/-- The elimination rule for `seq`. -/
theorem dSafe_seq_elim {a b : Circ}
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none) (h : dSafe dim off (Circ.seq a b) env aenv) :
    dSafe dim off a env aenv ∧ dSafe dim off b env aenv := by
  have h' : (match isMz (Circ.seq a b) with
        | some q => off = 0 ∧ off + q.eval env aenv < dim
        | none =>
          match isMx (Circ.seq a b) with
          | some q => off = 0 ∧ off + q.eval env aenv < dim
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
            | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := h
  rw [h0, h1, h2] at h'
  exact h'

/-! #### Loops -/

/-- `forRange v lo hi b` visits exactly `k < hi − lo`, binding `v ↦ lo + k`. -/
theorem dSafe_forRange_of {v : String} {lo hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv) :
    dSafe dim off (Circ.forRange v lo hi b) env aenv := ⟨hd, hb⟩

/-- `forRangeDown v hi b` visits exactly `k < hi`, binding `v ↦ k`.  The obligation is over the set
of indices, so the descending order does not appear in it. -/
theorem dSafe_forRangeDown_of {v : String} {hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv) :
    dSafe dim off (Circ.forRangeDown v hi b) env aenv := ⟨hd, hb⟩

/-! #### The three release cells

The introduction rules for the three release cells are `dSafe_mz`, `dSafe_mx` and `dSafe_mxRz`
(§10). -/

end Introduction

/-! ### §7f. The `dFrag` introduction rules

`dFrag` is `Bool`-valued, so at concrete arguments `rfl` decides it. At symbolic arguments it does
not, because `isMxRz` decides an equality of circuits and `DecidableEq GExpr` does not reduce on a
variable. These rules, one for each constructor as in §7d, prove membership at symbolic
arguments. -/

section FragIntro

variable {a b : Circ}

theorem dFrag_skip : dFrag Circ.skip = true := rfl
theorem dFrag_X (q : GExpr) : dFrag (Circ.X q) = true := rfl
theorem dFrag_CX (x y : GExpr) : dFrag (Circ.CX x y) = true := rfl
theorem dFrag_CCX (x y z : GExpr) : dFrag (Circ.CCX x y z) = true := rfl
theorem dFrag_Rz (q k : GExpr) : dFrag (Circ.Rz q k) = true := rfl
theorem dFrag_cphase (q t k : GExpr) : dFrag (Circ.ctrl q (Circ.Rz t k)) = true := rfl
theorem dFrag_CZ (x y : GExpr) : dFrag (Circ.CZ x y) = true := rfl

theorem dFrag_embed_iff (o : GExpr) : dFrag (Circ.embed o b) = dFrag b := rfl
theorem dFrag_forRange_iff (v : String) (lo hi : GExpr) :
    dFrag (Circ.forRange v lo hi b) = dFrag b := rfl
theorem dFrag_forRangeDown_iff (v : String) (hi : GExpr) :
    dFrag (Circ.forRangeDown v hi b) = dFrag b := rfl
theorem dFrag_cif_iff (c : GExpr) : dFrag (Circ.cif c b) = dFrag b := rfl

theorem dFrag_ite_of (p : GPred) (ha : dFrag a = true) (hb : dFrag b = true) :
    dFrag (Circ.ite p a b) = true := by
  show (dFrag a && dFrag b) = true
  rw [ha, hb]; rfl

/-- The `seq` rule.  As in §7d the three recogniser hypotheses are `rfl` at any concrete head
that is neither `.measure` nor `.H` — which is every composite in the frozen program. -/
theorem dFrag_seq_of
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none)
    (ha : dFrag a = true) (hb : dFrag b = true) :
    dFrag (Circ.seq a b) = true := by
  show ((isMz (Circ.seq a b)).isSome || (isMx (Circ.seq a b)).isSome
    || (match isMxRz (Circ.seq a b) with | some (_, P) => dPhase P | none => false)
    || (dFrag a && dFrag b)) = true
  rw [h0, h1, h2, ha, hb]
  rfl

end FragIntro

/-! ### §7e. Non-capture, the side condition of a gadget lemma with arbitrary arguments

`Circ.expand` inlines a call by textual substitution (`Circ.expand1`, `substE`), so the body of a
gadget appears with its caller's expressions in place of its parameters. A lemma about a gadget body
is therefore stated for arbitrary `GExpr` arguments. It holds only if the body's own loop variables
do not occur in them, and `AvoidsVar e x` is that side condition. It is decidable, because
`freeVars` is a `List String`. -/

/-- `e` does not read the variable `x`, so pushing a binding for `x` cannot change its value. -/
def AvoidsVar (e : GExpr) (x : String) : Prop := x ∉ e.freeVars []

instance (e : GExpr) (x : String) : Decidable (AvoidsVar e x) := by
  unfold AvoidsVar; infer_instance

/-- An argument that avoids `x` keeps its value when a loop binds `x`. -/
theorem eval_cons_of_avoids {x : String} :
    ∀ (e : GExpr), AvoidsVar e x → ∀ (env : QParam.GateLang.VarEnv) (aenv : QParam.GateLang.ArrEnv)
      (v : Nat),
      e.eval ((x, v) :: env) aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s =>
      intro h env aenv v
      have hne : ¬ (x = s) := by
        intro hxs; subst hxs; exact h (by simp [FormalRV.Core.Symbolic.NExpr.freeVars])
      show ((((x, v) :: env).find? (fun p => p.1 == s)).map (·.2)).getD 0
          = ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0
      simp [hne]
  | lit n => intro _ _ _ _; rfl
  | add a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv + b.eval _ aenv = a.eval _ aenv + b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | sub a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv - b.eval _ aenv = a.eval _ aenv - b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | mul a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv * b.eval _ aenv = a.eval _ aenv * b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | div a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv / b.eval _ aenv = a.eval _ aenv / b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | pow a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv ^ b.eval _ aenv = a.eval _ aenv ^ b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | mod a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv % b.eval _ aenv = a.eval _ aenv % b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | ifLt p q a b ihp ihq iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show (if p.eval _ aenv < q.eval _ aenv then a.eval _ aenv else b.eval _ aenv)
          = (if p.eval _ aenv < q.eval _ aenv then a.eval _ aenv else b.eval _ aenv)
      rw [ihp h.1.1.1 env aenv v, ihq h.1.1.2 env aenv v, iha h.1.2 env aenv v,
          ihb h.2 env aenv v]
  | idx n i ih =>
      intro h env aenv v
      have hi : AvoidsVar i x := by simpa only [AvoidsVar, NExpr.freeVars] using h
      show (match aenv.find? (fun p => p.1 == n) with
            | some p => p.2 (i.eval ((x, v) :: env) aenv)
            | none => 0)
          = (match aenv.find? (fun p => p.1 == n) with
            | some p => p.2 (i.eval env aenv)
            | none => 0)
      rw [ih hi env aenv v]
  -- the table maximum reads `aenv` as `.idx` does and its bound is its only `env` reader
  | tableMax n i ih =>
      intro h env aenv v
      have hi : AvoidsVar i x := by simpa only [AvoidsVar, NExpr.freeVars] using h
      show FormalRV.Core.Symbolic.tableMaximum (FormalRV.Core.Symbolic.tableOf aenv n)
        (i.eval ((x, v) :: env) aenv)
          = Symbolic.tableMaximum (FormalRV.Core.Symbolic.tableOf aenv n) (i.eval env aenv)
      rw [ih hi env aenv v]
  -- A record band (`GExpr.recBand`, `GRAMMAR.md` §7) transfers like every other node: its
  --   three index expressions are the only things it reads from `env`, and the register contents
  --   come from `aenv`, which this lemma does not move.
  | recBand lo hi st ihlo ihhi ihst =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show decodeRecBand (recRegsOf aenv) (lo.eval _ aenv) (hi.eval _ aenv) (st.eval _ aenv)
          = decodeRecBand (recRegsOf aenv) (lo.eval _ aenv) (hi.eval _ aenv) (st.eval _ aenv)
      rw [ihlo h.1.1 env aenv v, ihhi h.1.2 env aenv v, ihst h.2 env aenv v]

/-- The same under two binders. -/
theorem eval_cons2_of_avoids {x y : String} (e : GExpr) (hx : AvoidsVar e x) (hy : AvoidsVar e y)
    (env : QParam.GateLang.VarEnv) (aenv : QParam.GateLang.ArrEnv) (u v : Nat) :
    e.eval ((y, u) :: (x, v) :: env) aenv = e.eval env aenv := by
  rw [eval_cons_of_avoids e hy, eval_cons_of_avoids e hx]

/-- An argument that mentions the bound variable does change its value: `i` evaluates to 7 under the
binding `i ↦ 7` and to 0 without it. -/
theorem avoids_is_a_real_condition :
    AvoidsVar (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")) "i"
    ∧ ¬ AvoidsVar (GExpr.var "i") "i"
    ∧ (GExpr.var "i").eval [("i", 7)] [] ≠ (GExpr.var "i").eval [] [] := by
  refine ⟨by simp [AvoidsVar, FormalRV.Core.Symbolic.NExpr.freeVars], by simp [AvoidsVar,
    FormalRV.Core.Symbolic.NExpr.freeVars], ?_⟩
  show (7 : Nat) ≠ 0
  omega

/-! ### §7c. The carrier `dSem`

`CircEGateBridge.toEGate` maps a circuit to an `EGate`, which is a gate, a measure-and-reset or a
sequence (`FormalRV/Shor/MeasUncompute.lean`) and cannot express a conditional (§7). `dSem` is a
function `(Nat → Bool) → (Nat → Bool)`, like `EGate.applyNat` with a conditional arm. A consumer
that needs a `Gate` or `EGate` term, for instance to count cost, has to restrict to circuits without
`.cif`. -/

/-- **The carrier.**  The fragment's semantics, offset threaded.

Like `toEGate` this is total, and it is meaningful only on the fragment: `H`, `prim`, `call`,
`cifPar` and a bare `measure` become the identity. `dFrag` excludes them.

Differences from `toEGate`:

* it clears the wire of the `mx_rz` cell (via `isMxRz`), which `toEGate` erases to the identity;
* it does not treat `mzPeepOf q c` with `c ≠ q` as a release, while `toEGate` maps it to `mz q`;
* it has a conditional arm. -/
def dSem (aenv : QParam.GateLang.ArrEnv) : Nat → Circ → QParam.GateLang.VarEnv → (Nat → Bool) →
    (Nat → Bool)
  | _, .skip, _, f => f
  | off, .X q, env, f => Gate.applyNat (shiftGate off (Gate.X (q.eval env aenv))) f
  | off, .CX a b, env, f =>
      Gate.applyNat (shiftGate off (Gate.CX (a.eval env aenv) (b.eval env aenv))) f
  | off, .CCX a b c, env, f =>
      Gate.applyNat (shiftGate off
        (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))) f
  | _, .H _, _, f => f
  | _, .Rz _ _, _, f => f
  | _, .measure _ _, _, f => f
  | _, .prim _ _, _, f => f
  | _, .call _ _ _, _, f => f
  | off, .ctrl _ b, env, f => dSem aenv off b env f
  -- a record parity is outside `dFrag` (the fragment is stated on elaborated `cif` chains)
  | _, .cifPar _ _ _ _ _, _, f => f
  | off, .cif c b, env, f =>
      -- This matches the conclusion of `cif_channel_pureOf`. The guard is read at
      -- `c.eval env aenv`, not `off + …`: the lowering does not shift record slots, and neither
      -- does `Circ.runAt`.
      if f (c.eval env aenv) then dSem aenv off b env f else f
  | off, .embed o b, env, f => dSem aenv (off + o.eval env aenv) b env f
  | off, .ite p a b, env, f =>
      if p.eval env aenv then dSem aenv off a env f else dSem aenv off b env f
  | off, .seq a b, env, f =>
      match isMz (Circ.seq a b) with
      | some q => Function.update f (off + q.eval env aenv) false
      | none =>
        match isMx (Circ.seq a b) with
        | some q => Function.update f (off + q.eval env aenv) false
        | none =>
          match isMxRz (Circ.seq a b) with
          | some (q, _) => Function.update f (off + q.eval env aenv) false
          | none => dSem aenv off b env (dSem aenv off a env f)
  | off, .forRange v lo hi b, env, f =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun g k => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) f
  | off, .forRangeH v lo hi b, env, f =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k g => dSem aenv off b ((v, lo.eval env aenv + k) :: env) g) f
  | off, .forRangeDown v hi b, env, f =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun g k => dSem aenv off b ((v, k) :: env) g) f

/-! ### The four `.seq` equations -/

theorem dSem_seq_isMz {a b : Circ} {q : GExpr} (aenv : QParam.GateLang.ArrEnv)
    (env : QParam.GateLang.VarEnv) (off : Nat)
    (h : isMz (Circ.seq a b) = some q) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none => _) = _
  rw [h]

theorem dSem_seq_isMx {a b : Circ} {q : GExpr} (aenv : QParam.GateLang.ArrEnv)
    (env : QParam.GateLang.VarEnv) (off : Nat)
    (h0 : isMz (Circ.seq a b) = none) (h : isMx (Circ.seq a b) = some q) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none => _) = _
  rw [h0, h]

theorem dSem_seq_isMxRz {a b : Circ} {q : GExpr} {P : Circ} (aenv : QParam.GateLang.ArrEnv)
    (env : QParam.GateLang.VarEnv)
    (off : Nat) (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h : isMxRz (Circ.seq a b) = some (q, P)) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (r, _) => Function.update f (off + r.eval env aenv) false
            | none => _) = _
  rw [h0, h1, h]

theorem dSem_seq_none {a b : Circ} (aenv : QParam.GateLang.ArrEnv) (env : QParam.GateLang.VarEnv)
    (off : Nat)
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = dSem aenv off b env (dSem aenv off a env f) := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none =>
            match isMxRz (Circ.seq a b) with
            | some (r, _) => Function.update f (off + r.eval env aenv) false
            | none => dSem aenv off b env (dSem aenv off a env f)) = _
  rw [h0, h1, h2]

end FormalRV.Shor.ProgramAdapters.CircMzFragment

#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.pSafeB_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_of_dSafeB
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.not_dSafe_of_dSafeB
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_skip_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_X_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_CX_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_CCX_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_Rz_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_cphase_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_CZ_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_embed_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_ite_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_ite_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_cif_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_seq_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_seq_elim
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_forRange_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafe_forRangeDown_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_skip
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_X
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_CX
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_CCX
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_Rz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_cphase
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_CZ
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_embed_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_forRange_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_forRangeDown_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_cif_iff
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_ite_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dFrag_seq_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons_of_avoids
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons2_of_avoids
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.avoids_is_a_real_condition
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_isMz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_isMx
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_isMxRz
#verify_clean FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_none
