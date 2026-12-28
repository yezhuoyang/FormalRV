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

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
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

### The target-carrier limit — identified, then closed

Measured on the frozen program, `gLoop4Step` (`Gidney2025Direct.lean:984`) and `gUnloop3Step`
(`:1035`) each carry a top-level `Circ.cif <slot> (lookupPP ⨾ embed _ gidneyCompare ⨾ mxDescending)`
whose body moves amplitude.  They were the last two gadgets outside the fragment.

**The obvious diagnosis was wrong, and the correction is the point.**  It is not that the density
rail cannot see such a conditional: `CircMeasuredRailBridge.cif_channel_pureOf` (:330) already gives
its channel, for a body that is universally quantified —

    c_eval C (pureOf dim f) = pureOf dim (if f (off + c) then f' else f)

The obstruction was entirely on the target side.  `EGate` is `base : Gate | mz : Nat | seq`
(`EGate` in `FormalRV/Shor/MeasUncompute.lean`): no conditional constructor, so no fixed `E : EGate`
satisfies `EGate.applyNat E f = if f j then … else f` for every `f`.  Any `Circ → EGate` translation
must erase the `cif`, which is sound only when both branches fix the state — i.e. only for a phase
body.

⇒ So the fix was never a bigger fragment; it was a bigger carrier.  §7c replaces the `EGate`-valued
translation with `dSem`, a function, whose conditional arm is exactly `cif_channel_pureOf`'s
conclusion.  Both gadgets are now in (measured: `Direct/DensityFragment.lean` §3).

What that cost, stated rather than hidden: the fragment's semantics is no longer a measured-gate
syntax.  A consumer that needs a `Gate`/`EGate` term — for cost counting, or to weld against
`Gate.applyNat` — must restrict to the conditional-free sub-fragment.  Nothing in the repo needs
that today (`toEGate` is untouched and still available), but it is a real narrowing of what this
column hands upward. -/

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
  `mz_general_label_differs`); for the two X-basis cells the output at `off ≠ 0` is a mixture and
  no `pureOf → pureOf` claim exists at all (§6c note 2).  ⇒ the restriction is forced, and it is
  stated here, in the wire conditions.  The release at every offset is `Circ.mzInto q rec`, which
  has a separate record slot (`CircMeasuredRailBridge.mzInto_channel_pureOf`).
* **A `cif`'s guard bound is on the record slot, unshifted.**  `Circ.cif c b` lowers to
  `Com.meas (c.eval env aenv) b' cskip`, the same index `Circ.runAt` reads with `rd s.c`, so the
  obligation is `c.eval env aenv < dim` and not `off + c.eval env aenv < dim`. -/
def dSafe (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Prop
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
  -- The three release cells carry `off = 0`, and it is forced (see §6c and the note below).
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

`dSafe` is `Prop`-valued and quantifies over loop indices, so it is not a `Decidable` instance and
`by decide` is both forbidden here and would not apply.  What is available is reflection: a `Bool`
mirror that evaluates the same conditions, plus an `Iff` proved by structural induction.

This is not `decide` in disguise, and the difference is the whole point.  `by decide` asks the
kernel to trust a `Decidable` instance it did not check; here the bridge from `Bool` to `Prop` is
`dSafeB_iff`, an ordinary theorem with an ordinary induction, and the only thing left to the kernel
is evaluating a `Bool`-valued program on closed data — which is exactly what `rfl` is for.

What it buys.  A caller at a concrete layout writes `(dSafeB_iff …).mp rfl`: the wire conditions
of a fully-inlined 2000-gate gadget are discharged by evaluation instead of by 2000 `omega`s.
And the `Iff` is two-way on purpose — `.mpr` is what makes a negative control possible: from
`dSafeB dim … = false` one gets `¬ dSafe dim …`, so "this device is too small" is a theorem rather
than a failed proof attempt.

What it does not buy: generality.  `rfl` pins one layout, exactly as `decide` would.  A theorem
that should hold at every layout must still be proved parametrically; this is the tool for the
controls and for exhibiting a shipped instance, not a substitute for the parametric statement. -/

/-- `Bool` mirror of `pSafe`, arm for arm. -/
def pSafeB (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Bool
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

/-- `Bool` mirror of `dSafe`, arm for arm. -/
def dSafeB (dim : Nat) : Nat → Circ → VarEnv → ArrEnv → Bool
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

theorem pSafeB_iff (dim : Nat) : ∀ (c : Circ) (off : Nat) (env : VarEnv) (aenv : ArrEnv),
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
theorem dSafeB_iff (dim : Nat) : ∀ (c : Circ) (off : Nat) (env : VarEnv) (aenv : ArrEnv),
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
theorem dSafe_of_dSafeB {dim off : Nat} {c : Circ} {env : VarEnv} {aenv : ArrEnv}
    (h : dSafeB dim off c env aenv = true) : dSafe dim off c env aenv :=
  (dSafeB_iff dim c off env aenv).mp h

/-- …and the direction a negative control uses: a `false` evaluation refutes the wire
conditions, so "this device is too small" becomes a theorem. -/
theorem not_dSafe_of_dSafeB {dim off : Nat} {c : Circ} {env : VarEnv} {aenv : ArrEnv}
    (h : dSafeB dim off c env aenv = false) : ¬ dSafe dim off c env aenv := by
  intro hs
  rw [(dSafeB_iff dim c off env aenv).mpr hs] at h
  exact absurd h (by simp)

/-! ### §7d. The `dSafe` introduction calculus — one rule per constructor

`dSafeB`/`rfl` (§7b) discharges the wire conditions at one layout by evaluation.  That is the right
tool for a control and the wrong tool for a theorem that should hold at every layout: `rfl` pins an
instance exactly as `decide` would.

§7d is the parametric route.  One introduction rule per `Circ` constructor, each stated at
symbolic wire expressions and an arbitrary environment, so a gadget's wire conditions are assembled
from its limbs by ordinary lemma application — no evaluation, no fixed `dim`, no fixed layout.

Why this is the reusable shape.  `dSafe` is defined by a `match` whose `.seq` arm hides three
recogniser calls; unfolding it by hand at a use site means reproducing that cascade every time (the
existing proofs in this file each carry a six-line `show`).  These rules absorb it once.

Boundedness is built in.  Both loop rules quantify over `k < <the loop's own trip count>`, never
over all `k`.  That is deliberate: an unbounded `∀ k` premise whose index outruns the register makes
the conclusion vacuous while still passing `#verify_clean`, and this module has already been bitten
by exactly that shape.

Each rule is an `Iff` where `dSafe` is an equivalence, and an implication only where the arm
genuinely loses information.  The `Iff`s let a caller eliminate as well as introduce, which is what
a negative control needs. -/

section Introduction

variable {dim off : Nat} {env : VarEnv} {aenv : ArrEnv}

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

/-- The language's `CZ`/`cphase`.  The distinctness clause is load-bearing: `controlled_Rz` on a
single wire is not a controlled phase at all, and §11's demo is where a layout that aliases them is
caught. -/
theorem dSafe_cphase_iff {q t k : GExpr} :
    dSafe dim off (Circ.ctrl q (Circ.Rz t k)) env aenv
      ↔ (off + q.eval env aenv < dim ∧ off + t.eval env aenv < dim
          ∧ q.eval env aenv ≠ t.eval env aenv) := Iff.rfl

theorem dSafe_CZ_iff {a b : GExpr} :
    dSafe dim off (Circ.CZ a b) env aenv
      ↔ (off + a.eval env aenv < dim ∧ off + b.eval env aenv < dim
          ∧ a.eval env aenv ≠ b.eval env aenv) := Iff.rfl

/-! #### Structure -/

/-- `embed` threads the offset — it does not shift the environment. -/
theorem dSafe_embed_iff {o : GExpr} {b : Circ} :
    dSafe dim off (Circ.embed o b) env aenv ↔ dSafe dim (off + o.eval env aenv) b env aenv :=
  Iff.rfl

theorem dSafe_ite_iff {p : GPred} {a b : Circ} :
    dSafe dim off (Circ.ite p a b) env aenv
      ↔ (if p.eval env aenv then dSafe dim off a env aenv else dSafe dim off b env aenv) :=
  Iff.rfl

/-- The branch not taken carries no obligation.  Combined with an unbound array symbol evaluating
to `0`, that is how a discharge at an empty `ArrEnv` can be true and nearly empty — saturate the
tables before believing an `ite`-heavy gadget's wire conditions. -/
theorem dSafe_ite_of {p : GPred} {a b : Circ}
    (ha : dSafe dim off a env aenv) (hb : dSafe dim off b env aenv) :
    dSafe dim off (Circ.ite p a b) env aenv := by
  show (if p.eval env aenv then _ else _)
  by_cases h : p.eval env aenv = true
  · rw [ite_eq_left h]; exact ha
  · simp only [Bool.not_eq_true] at h; rw [h]; simpa using hb

/-- The classical-feedback arm: bound the guard wire, then the body.

Claim restated: the guard bound is `c.eval env aenv < dim`, unshifted — `Circ.cif` lowers to a
`Com.meas` on the record slot, which `Circ.toBaseCom` does not offset (see `dSafe`'s docstring).
The body's obligation still carries `off`, because a body acts on qubits. -/
theorem dSafe_cif_iff {c : GExpr} {b : Circ} :
    dSafe dim off (Circ.cif c b) env aenv
      ↔ (c.eval env aenv < dim ∧ dSafe dim off b env aenv) := Iff.rfl

/-! #### Sequencing — the arm that hides the recogniser cascade -/

/-- The `seq` rule.  The three recogniser hypotheses are `rfl` at any concrete head that is
neither `.measure` nor `.H`, which is every composite in the frozen program. -/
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

/-- …and its elimination twin, for callers that must take a composite apart. -/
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

/-! #### Loops — bounded by construction -/

/-- `forRange v lo hi b` visits exactly `k < hi − lo`, binding `v ↦ lo + k`. -/
theorem dSafe_forRange_of {v : String} {lo hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      dSafe dim off b ((v, lo.eval env aenv + k) :: env) aenv) :
    dSafe dim off (Circ.forRange v lo hi b) env aenv := ⟨hd, hb⟩

/-- `forRangeDown v hi b` visits exactly `k < hi`, binding `v ↦ k`.  The descending order is
invisible to `dSafe` — the obligation is over the same index set — which is why this rule and
`dSafe_forRange_of` have the same shape even though the two loops emit gates in opposite orders. -/
theorem dSafe_forRangeDown_of {v : String} {hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv → dSafe dim off b ((v, k) :: env) aenv) :
    dSafe dim off (Circ.forRangeDown v hi b) env aenv := ⟨hd, hb⟩

/-! #### The three release cells

The introduction rules for the three release cells are `dSafe_mz`, `dSafe_mx` and `dSafe_mxRz`
(§10). -/

end Introduction

/-! ### §7f. The `dFrag` introduction calculus — the syntactic half, symbolically

`dFrag` is `Bool`-valued, so at concrete arguments `rfl` decides it and no calculus is needed.
At symbolic arguments it does not: `isMxRz` decides a `Circ` equality, and `DecidableEq GExpr`
cannot reduce on an opaque `GExpr` variable.  So a name-generic gadget lemma (§7e) can state its
wire conditions but not its membership — unless `dFrag` is assembled from rules.

§7f is those rules, mirroring §7d one-for-one.  With them, `dFrag` and `dSafe` are both available
at symbolic arguments, which is what lets a ∀-layout channel be stated at all. -/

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

/-! ### §7e. Non-capture — the side condition a name-generic gadget lemma needs

**Why this is a blocker and not a convenience.**  `Circ.expand` inlines by textual substitution
(`Circ.expand1` → `substE`).  So the same shipped gadget body appears under different variable
names depending on its caller: `powerProduct`'s first parameter is `k` standing alone, `a` inside
`lookupPP`, and the expression `2 * w3` inside `gLoop3Step`.  A wire-condition lemma stated about
`GExpr.var "k"` therefore cannot be cited by any of its callers, and a parametric proof cannot
compose.  Naming the arguments as arbitrary `GExpr`s fixes that — but only if they cannot be
captured by the body's own loop binders, which is a live hazard here: the `gLoop1` capture bug
(`Gidney2025Vocab.lean:35-41`) was exactly a caller's `j` captured by a callee's `j`.

`AvoidsVar e x` is that side condition.  It is decidable (`freeVars` is a `List String`), so at
each concrete call site it discharges by `simp`.

Reuse note: `CostSymFast.GExpr.eval_congr` proves the general two-environment congruence, and its
header documents why the head-pinned shape fails under a binder — worth reading before touching
this.  It is not directly usable here because its `look` is `private`, so the one-binder shift is
proved below. -/

/-- `e` does not read the variable `x`, so pushing a binding for `x` cannot change its value. -/
def AvoidsVar (e : GExpr) (x : String) : Prop := x ∉ e.freeVars []

instance (e : GExpr) (x : String) : Decidable (AvoidsVar e x) := by
  unfold AvoidsVar; infer_instance

/-- The shift lemma — what lets a caller's argument survive the callee's loop binders. -/
theorem eval_cons_of_avoids {x : String} :
    ∀ (e : GExpr), AvoidsVar e x → ∀ (env : VarEnv) (aenv : ArrEnv) (v : Nat),
      e.eval ((x, v) :: env) aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s =>
      intro h env aenv v
      have hne : ¬ (x = s) := by
        intro hxs; subst hxs; exact h (by simp [FormalRV.Symbolic.NExpr.freeVars])
      show ((((x, v) :: env).find? (fun p => p.1 == s)).map (·.2)).getD 0
          = ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0
      simp [hne]
  | lit n => intro _ _ _ _; rfl
  | add a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv + b.eval _ aenv = a.eval _ aenv + b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | sub a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv - b.eval _ aenv = a.eval _ aenv - b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | mul a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv * b.eval _ aenv = a.eval _ aenv * b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | div a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv / b.eval _ aenv = a.eval _ aenv / b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | pow a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv ^ b.eval _ aenv = a.eval _ aenv ^ b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | mod a b iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show a.eval _ aenv % b.eval _ aenv = a.eval _ aenv % b.eval _ aenv
      rw [iha h.1 env aenv v, ihb h.2 env aenv v]
  | ifLt p q a b ihp ihq iha ihb =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show (if p.eval _ aenv < q.eval _ aenv then a.eval _ aenv else b.eval _ aenv)
          = (if p.eval _ aenv < q.eval _ aenv then a.eval _ aenv else b.eval _ aenv)
      rw [ihp h.1.1.1 env aenv v, ihq h.1.1.2 env aenv v, iha h.1.2 env aenv v,
          ihb h.2 env aenv v]
  | idx n i ih =>
      intro h env aenv v
      have hi : AvoidsVar i x := by simpa only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars] using h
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
      have hi : AvoidsVar i x := by simpa only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars] using h
      show FormalRV.Symbolic.tableMaximum (FormalRV.Symbolic.tableOf aenv n)
        (i.eval ((x, v) :: env) aenv)
          = FormalRV.Symbolic.tableMaximum (FormalRV.Symbolic.tableOf aenv n) (i.eval env aenv)
      rw [ih hi env aenv v]
  -- A record band (`GExpr.recBand`, `GRAMMAR.md` §7) transfers like every other node: its
  --   three index expressions are the only things it reads from `env`, and the register contents
  --   come from `aenv`, which this lemma does not move.
  | recBand lo hi st ihlo ihhi ihst =>
      intro h env aenv v
      simp only [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars, List.mem_append, not_or] at h
      show decodeRecBand (recRegsOf aenv) (lo.eval _ aenv) (hi.eval _ aenv) (st.eval _ aenv)
          = decodeRecBand (recRegsOf aenv) (lo.eval _ aenv) (hi.eval _ aenv) (st.eval _ aenv)
      rw [ihlo h.1.1 env aenv v, ihhi h.1.2 env aenv v, ihst h.2 env aenv v]

/-- Two binders deep, which is how far every gadget in this development nests. -/
theorem eval_cons2_of_avoids {x y : String} (e : GExpr) (hx : AvoidsVar e x) (hy : AvoidsVar e y)
    (env : VarEnv) (aenv : ArrEnv) (u v : Nat) :
    e.eval ((y, u) :: (x, v) :: env) aenv = e.eval env aenv := by
  rw [eval_cons_of_avoids e hy, eval_cons_of_avoids e hx]

/-- The control, attributable: the side condition is real, not a formality.  An argument that
mentions the callee's binder is genuinely changed by it — which is the `gLoop1` capture bug in one
line. -/
theorem avoids_is_a_real_condition :
    AvoidsVar (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")) "i"
    ∧ ¬ AvoidsVar (GExpr.var "i") "i"
    ∧ (GExpr.var "i").eval [("i", 7)] [] ≠ (GExpr.var "i").eval [] [] := by
  refine ⟨by simp [AvoidsVar, FormalRV.Symbolic.NExpr.freeVars], by simp [AvoidsVar,
    FormalRV.Symbolic.NExpr.freeVars], ?_⟩
  show (7 : Nat) ≠ 0
  omega

/-! ### §7c. The carrier — a function, because `EGate` cannot express the conditional

`CircEGateBridge.toEGate` lands in `EGate = base : Gate | mz : Nat | seq`
(`EGate` in `FormalRV/Shor/MeasUncompute.lean`).  That type has **no conditional constructor**, and
the frozen program has one: `gLoop4Step` (`Gidney2025Direct.lean:984`) and `gUnloop3Step` (`:1035`)
each carry a top-level `Circ.cif <slot> (lookupPP ⨾ embed _ gidneyCompare ⨾ mxDescending)` whose
body moves amplitude.  No fixed `E : EGate` satisfies `EGate.applyNat E f = if f j then … else f`
for every `f`, so no `Circ → EGate` translation can be sound there — this module's own earlier
`dEGate` included.

The obstruction was never on the density rail: `CircMeasuredRailBridge.cif_channel_pureOf` (:330)
already gives that conditional's channel for a universally quantified body.  It was the target.

⇒ `dSem` is the target, as a function `(Nat → Bool) → (Nat → Bool)` — which is all
`EGate.applyNat` ever was.  It is the previous `dEGate`'s action arm for arm, plus one honest
conditional arm.  The proof got shorter: the `embed` and loop arms no longer need
`shiftEGate_comp` / `shiftEGate_foldl` / `CircEGateBridge.applyNat_foldl_eseq`, because `dSem`
threads the offset directly instead of shifting a term.

What is lost, stated rather than hidden: a function is not a syntax.  A consumer needing a
`Gate`/`EGate` term — to count cost, or to weld against `Gate.applyNat` — must restrict to the
conditional-free sub-fragment; `dSem_leaf` below is the shape such a bridge would start from. -/

/-- **The carrier.**  The fragment's semantics, offset threaded.

Like `toEGate` this is total and therefore lossy off the fragment (`H`, `prim`, an un-inlined
`call`, an unresolved `inv` and a bare `measure` all become the identity).  `dFrag` is the guard
that says all of that is unreachable.

Three differences from `toEGate`, each measured:
* it sees the `mx_rz` cell (via `isMxRz`), which `toEGate` erases to the identity — that erasure is
  what kept `lookupPP`, hence `gLoop3Step`, out of the fragment;
* it refuses the crossed peephole `mzPeepOf q c` with `c ≠ q`, which `toEGate` maps to `mz q` —
  correct on the denote rail, unsound here;
* it has a conditional arm, which `EGate` cannot hold. -/
def dSem (aenv : ArrEnv) : Nat → Circ → VarEnv → (Nat → Bool) → (Nat → Bool)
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
      -- The arm `EGate` cannot hold.  Matches `cif_channel_pureOf`'s conclusion exactly.
      -- The guard is read at `c.eval env aenv`, not `off + …`: the lowering branches on the
      -- record slot, which it does not offset-shift, exactly as `Circ.runAt` reads
      -- `rd s.c (c.eval env aenv)`.  Both rails branch on the same index.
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

/-! ### The four `.seq` equations, as rewrite rules -/

theorem dSem_seq_isMz {a b : Circ} {q : GExpr} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (h : isMz (Circ.seq a b) = some q) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none => _) = _
  rw [h]

theorem dSem_seq_isMx {a b : Circ} {q : GExpr} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (h0 : isMz (Circ.seq a b) = none) (h : isMx (Circ.seq a b) = some q) (f : Nat → Bool) :
    dSem aenv off (Circ.seq a b) env f = Function.update f (off + q.eval env aenv) false := by
  show (match isMz (Circ.seq a b) with
        | some r => Function.update f (off + r.eval env aenv) false
        | none =>
          match isMx (Circ.seq a b) with
          | some r => Function.update f (off + r.eval env aenv) false
          | none => _) = _
  rw [h0, h]

theorem dSem_seq_isMxRz {a b : Circ} {q : GExpr} {P : Circ} (aenv : ArrEnv) (env : VarEnv)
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

theorem dSem_seq_none {a b : Circ} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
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
