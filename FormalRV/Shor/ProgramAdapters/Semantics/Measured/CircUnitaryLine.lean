/-
  FormalRV.Shor.ProgramAdapters.CircUnitaryLine
  ══════════════════════════════════════════════
  ★★★★★ **THE MEASURED-FRAGMENT COLLAPSE — STEP 2: lift step 1 to the `Circ` side.**

  `CircBaseComMeasFragment.measFree_collapses` names the unitary of any measurement-free `BaseCom`.
  This module supplies the `Circ`-side entry point: a purely structural predicate `unitaryLineC`
  whose lowering is guaranteed to be measurement-free, so a caller holding a `Circ` gets a named
  `BaseUCom` with no `BaseCom`-level reasoning.

  ## What this covers that `straightLine` did not

  `CircBaseComGateFragment.straightLine` (`:168-177`) accepts `skip/X/CX/CCX/seq/ite/forRange/
  forRangeH/forRangeDown` and stops there, because its target is `Gate = I | X | CX | CCX | seq` and
  `Gate` has no `H` and no `Rz`.  `unitaryLineC` adds **`H`**, **`Rz`**, **`embed`**, and the
  **controlled-phase arm `ctrl _ (.Rz _ _)`** — every one of which already lowers to a single
  `Com.embedU` (`GateLangLower.lean:73-76, :101-110`).  Nothing new is proved about them; the old
  theorem simply could not SAY them.

  ⚠ The conclusion is a `BaseCom` that is measurement-free, NOT a `BaseUCom`.  Composing with step 1's
  `collapses_of_measFreeB` is what names the unitary; this module does not do it for you.

  ## What it deliberately still excludes, and why that is the honest boundary

  `measure`, `cif`, `prim`, `call`, `inv`, and the GENERAL `ctrl` are rejected.

  * `measure` / `cif` lower to `Com.meas`, which is not unitary — §3 of step 1 proves no `embedU`
    target can ever cover them.  That is step 3's job (the alternating normal form).
  * the general `.ctrl q b` arm routes through `toGate?`, which is env-dependent and returns `none`
    on `.H`/`.Rz`; a purely structural predicate cannot promise it succeeds.
  * `call` lowers to `none` unconditionally (`GateLangLower.lean:148`).

  ⇒ **Consequence for the frozen GE2021 program, stated plainly:** the prep stage (`gExpWindowPrep`,
  an `H`-loop) and the reversible arithmetic are inside this fragment.  The READ stage is NOT —
  `Circ.cphaseC c b k = .cif c (.Rz b k)` (`GateLang.lean:206`) is a `cif`, hence a measurement, and
  `mzRecord` likewise.  That is correct and expected: the read is semi-classical.  Closing the seam
  therefore genuinely requires step 3, and this module makes the split precise instead of leaving it
  as an impression.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComMeasFragment
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircUnitaryLine

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment
  (measFreeB flattenU collapses_of_measFreeB)

set_option autoImplicit false

/-! ## §1. THE FRAGMENT -/

/-- **The measurement-free `Circ` fragment.**  Strictly larger than `straightLine` on the `H` / `Rz` /
    `embed` / controlled-phase axis; strictly smaller than `lowerReady` in that it rejects `measure`
    and `cif`. -/
def unitaryLineC : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .H _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b => unitaryLineC a && unitaryLineC b
  | .ite _ a b => unitaryLineC a && unitaryLineC b
  | .embed _ b => unitaryLineC b
  | .forRange _ _ _ b => unitaryLineC b
  | .forRangeH _ _ _ b => unitaryLineC b
  | .forRangeDown _ _ b => unitaryLineC b
  | _ => false

/-! ## §2. THE FOLD HELPERS

The three loop arms are `Option`-valued folds seeded at `some Com.cskip`.  Each needs its own
accumulator induction; nothing here is specific to `measFreeB` beyond `Com.useq` preserving it. -/

private theorem foldl_lowers_measFree (aenv : ArrEnv) (dim : Nat) (b : Circ) (off : Nat)
    (idx : Nat → VarEnv)
    (hb : ∀ e : VarEnv, ∃ C : BaseCom dim,
      b.toBaseCom aenv dim e off = some C ∧ measFreeB C = true) :
    ∀ (l : List Nat) (acc : BaseCom dim), measFreeB acc = true →
      ∃ C : BaseCom dim,
        l.foldl (fun a k =>
            match a, b.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some acc) = some C
          ∧ measFreeB C = true := by
  intro l
  induction l with
  | nil => intro acc hacc; exact ⟨acc, rfl, hacc⟩
  | cons k ks ih =>
      intro acc hacc
      obtain ⟨y, hy, hym⟩ := hb (idx k)
      have hstep : (match (some acc : Option (BaseCom dim)),
                      b.toBaseCom aenv dim (idx k) off with
                    | some x, some y => some (Com.useq x y)
                    | _, _ => none) = some (Com.useq acc y) := by rw [hy]
      rw [List.foldl_cons, hstep]
      exact ih (Com.useq acc y) (by simp [measFreeB, hacc, hym])

private theorem foldr_lowers_measFree (aenv : ArrEnv) (dim : Nat) (b : Circ) (off : Nat)
    (idx : Nat → VarEnv)
    (hb : ∀ e : VarEnv, ∃ C : BaseCom dim,
      b.toBaseCom aenv dim e off = some C ∧ measFreeB C = true) :
    ∀ l : List Nat,
      ∃ C : BaseCom dim,
        l.foldr (fun k a =>
            match b.toBaseCom aenv dim (idx k) off, a with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some Com.cskip) = some C
          ∧ measFreeB C = true := by
  intro l
  induction l with
  | nil => exact ⟨Com.cskip, rfl, rfl⟩
  | cons k ks ih =>
      obtain ⟨x, hx, hxm⟩ := hb (idx k)
      obtain ⟨y, hy, hym⟩ := ih
      refine ⟨Com.useq x y, ?_, ?_⟩
      · rw [List.foldr_cons, hx, hy]
      · simp [measFreeB, hxm, hym]

/-! ## §3. ★★★★★ THE LIFT -/

/-- **★★★★★ EVERY `unitaryLineC` CIRCUIT LOWERS, AND LOWERS MEASUREMENT-FREE.**

Structural induction over `Circ`.  The leaf arms all emit a single `Com.embedU`
(`GateLangLower.lean:66-76`, `:101-110`), `seq`/`ite`/`embed` are congruences, and the three loop arms
go through §2. -/
theorem unitaryLineC_lowers_measFree (aenv : ArrEnv) (dim : Nat) :
    ∀ c : Circ, unitaryLineC c = true → ∀ (env : VarEnv) (off : Nat),
      ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C ∧ measFreeB C = true := by
  intro c
  induction c with
  | skip => intro _ _ _; exact ⟨Com.cskip, rfl, rfl⟩
  | X q => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | CX a b => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | CCX a b c => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | H q => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | Rz q k => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | measure q c => intro h; simp [unitaryLineC] at h
  | cif c b _ => intro h; simp [unitaryLineC] at h
  | cifPar _ _ _ _ _ _ => intro h; simp [unitaryLineC] at h
  | prim n as => intro h; simp [unitaryLineC] at h
  | call n as => intro h; simp [unitaryLineC] at h
  | ctrl q b _ =>
      intro h env off
      cases b <;> first
        | exact ⟨_, rfl, rfl⟩
        | simp [unitaryLineC] at h
  | embed o b ih => intro h env off; exact ih h env _
  | seq a b iha ihb =>
      intro h env off
      have h' := Bool.and_eq_true_iff.mp h
      obtain ⟨x, hx, hxm⟩ := iha h'.1 env off
      obtain ⟨y, hy, hym⟩ := ihb h'.2 env off
      refine ⟨Com.useq x y, ?_, ?_⟩
      · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [hx, hy]
      · simp [measFreeB, hxm, hym]
  | ite p a b iha ihb =>
      intro h env off
      have h' := Bool.and_eq_true_iff.mp h
      cases hp : p.eval env aenv with
      | true =>
          obtain ⟨x, hx, hxm⟩ := iha h'.1 env off
          refine ⟨x, ?_, hxm⟩
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                  else b.toBaseCom aenv dim env off) = some x
          rw [hp, if_pos rfl]; exact hx
      | false =>
          obtain ⟨y, hy, hym⟩ := ihb h'.2 env off
          refine ⟨y, ?_, hym⟩
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                  else b.toBaseCom aenv dim env off) = some y
          rw [hp]; simpa using hy
  | forRange v lo hi b ih =>
      intro h env off
      exact foldl_lowers_measFree aenv dim b off
        (fun k => (v, lo.eval env aenv + k) :: env)
        (fun e => ih h e off) _ Com.cskip rfl
  | forRangeH v lo hi b ih =>
      intro h env off
      exact foldr_lowers_measFree aenv dim b off
        (fun k => (v, lo.eval env aenv + k) :: env) (fun e => ih h e off) _
  | forRangeDown v hi b ih =>
      intro h env off
      exact foldl_lowers_measFree aenv dim b off
        (fun k => (v, k) :: env) (fun e => ih h e off) _ Com.cskip rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircUnitaryLine.unitaryLineC_lowers_measFree

/-- ⚠★★★ **THE FRAGMENT IS PROPER.**  `measure` is rejected, so §3 is not vacuously about every
    circuit.  (An earlier draft of this module shipped with NO `#verify_clean` at all while its header
    claimed one per deliverable — that process gap is what let this control go missing.) -/
theorem measure_is_outside_unitaryLine (q c : GExpr) : unitaryLineC (Circ.measure q c) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircUnitaryLine.measure_is_outside_unitaryLine

/-- ⚠★★★ …and a `cif` is too, which is what forces step 3 to exist. -/
theorem cif_is_outside_unitaryLine (c : GExpr) (b : Circ) :
    unitaryLineC (Circ.cif c b) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircUnitaryLine.cif_is_outside_unitaryLine

end FormalRV.Shor.ProgramAdapters.CircUnitaryLine
