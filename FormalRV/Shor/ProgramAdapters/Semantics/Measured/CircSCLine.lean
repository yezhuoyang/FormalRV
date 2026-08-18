/-
  FormalRV.Shor.ProgramAdapters.CircSCLine
  ═════════════════════════════════════════
  ★★★★★ **STEP 4 — the SEMI-CLASSICAL `Circ` fragment, and its normal form.**

  Steps 1–3 gave: the measurement-free collapse (`CircBaseComMeasFragment`), its `Circ`-side lift
  (`CircUnitaryLine`), and the alternating normal form for measured `BaseCom`s
  (`CircBaseComAltNF.flattenSC`).  What was still missing is the `Circ`-side entry point for the
  MEASURED fragment: a structural predicate whose lowering is guaranteed to be in `flattenSC`'s
  domain.  That is `scLineC`.

  ## The two lowering facts that make it work

  * `toBaseCom (.measure q _) = some (Com.meas n Com.cskip Com.cskip)` (`GateLangLower.lean:78`) —
    both branches are `cskip`, hence measurement-free, so `flattenSC` accepts it unconditionally.
  * `toBaseCom (.cif c b) = some (Com.meas n b' Com.cskip)` when `b` lowers to `b'`
    (`GateLangLower.lean:80-83`) — `flattenSC` accepts it exactly when `b'` is measurement-free,
    i.e. exactly when the `cif` BODY is in `unitaryLineC`.

  ⇒ `scLineC` is `unitaryLineC` plus `.measure`, plus `.cif` with a `unitaryLineC` body, closed under
  the sequencing and loop constructors.  That is **precisely one level of measurement**, which is what
  "semi-classical" means: measure, then feed the classical outcome forward into unitaries.

  ## Why this is the right fragment for GE2021 — checked, not assumed

  Both measured idioms in the frozen program are in it, and §3 proves it constructor by constructor:

  * `Circ.cphaseC c b k = .cif c (.Rz b k)` (`GateLang.lean:206`) — body `.Rz`, unitary. ✓
  * `Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))` (`:222`) —
    a `.measure`, then a `.cif` whose body is `CX ; X`, unitary. ✓

  and therefore so is the repaired `gExpWindowRead` body, which is a `forRange` over
  `(forRange … cphaseC) ⨾ H ⨾ mzRecord`.

  ⚠ SCOPE.  This module gets the program's read stage into a normal form.  It does NOT yet evaluate
  that normal form against `P_meas_SC`; that is the remaining analytic step and it is named, not
  hidden.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircUnitaryLine
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComAltNF
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircSCLine

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFreeB flattenU)
open FormalRV.Shor.ProgramAdapters.CircUnitaryLine (unitaryLineC unitaryLineC_lowers_measFree)
open FormalRV.Shor.ProgramAdapters.CircBaseComAltNF (Atom flattenSC)

set_option autoImplicit false

/-! ## §1. THE SEMI-CLASSICAL FRAGMENT -/

/-- **The semi-classical `Circ` fragment**: the unitary fragment, plus `measure`, plus `cif` whose
    body is unitary — closed under `seq` / `ite` / `embed` / the three loops.

    One level of measurement, feeding forward into unitaries.  A `cif` whose body itself measures is
    REJECTED (its lowering would be a nested `Com.meas`, which `flattenSC` refuses). -/
def scLineC : Circ → Bool
  | .measure _ _ => true
  | .cif _ b => unitaryLineC b
  | .seq a b => scLineC a && scLineC b
  | .ite _ a b => scLineC a && scLineC b
  | .embed _ b => scLineC b
  | .forRange _ _ _ b => scLineC b
  | .forRangeH _ _ _ b => scLineC b
  | .forRangeDown _ _ b => scLineC b
  | c => unitaryLineC c

/-- Shorthand: the lowered command is in `flattenSC`'s domain. -/
def FlattensOK {dim : Nat} (C : BaseCom dim) : Prop := (flattenSC C).isSome = true

/-- `Com.useq` preserves flattenability — the one structural fact the folds need. -/
theorem flattensOK_useq {dim : Nat} {x y : BaseCom dim}
    (hx : FlattensOK x) (hy : FlattensOK y) : FlattensOK (Com.useq x y) := by
  unfold FlattensOK at *
  obtain ⟨lx, hlx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨ly, hly⟩ := Option.isSome_iff_exists.mp hy
  show (match flattenSC x, flattenSC y with
        | some a, some b => some (a ++ b) | _, _ => none).isSome = true
  rw [hlx, hly]; rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.flattensOK_useq

/-! ## §2. THE FOLD HELPERS -/

private theorem foldl_flattens (aenv : ArrEnv) (dim : Nat) (b : Circ) (off : Nat)
    (idx : Nat → VarEnv)
    (hb : ∀ e : VarEnv, ∃ C : BaseCom dim,
      b.toBaseCom aenv dim e off = some C ∧ FlattensOK C) :
    ∀ (l : List Nat) (acc : BaseCom dim), FlattensOK acc →
      ∃ C : BaseCom dim,
        l.foldl (fun a k =>
            match a, b.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some acc) = some C ∧ FlattensOK C := by
  intro l
  induction l with
  | nil => intro acc hacc; exact ⟨acc, rfl, hacc⟩
  | cons k ks ih =>
      intro acc hacc
      obtain ⟨y, hy, hyf⟩ := hb (idx k)
      have hstep : (match (some acc : Option (BaseCom dim)),
                      b.toBaseCom aenv dim (idx k) off with
                    | some x, some y => some (Com.useq x y)
                    | _, _ => none) = some (Com.useq acc y) := by rw [hy]
      rw [List.foldl_cons, hstep]
      exact ih (Com.useq acc y) (flattensOK_useq hacc hyf)

private theorem foldr_flattens (aenv : ArrEnv) (dim : Nat) (b : Circ) (off : Nat)
    (idx : Nat → VarEnv)
    (hb : ∀ e : VarEnv, ∃ C : BaseCom dim,
      b.toBaseCom aenv dim e off = some C ∧ FlattensOK C) :
    ∀ l : List Nat,
      ∃ C : BaseCom dim,
        l.foldr (fun k a =>
            match b.toBaseCom aenv dim (idx k) off, a with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some Com.cskip) = some C ∧ FlattensOK C := by
  intro l
  induction l with
  | nil => exact ⟨Com.cskip, rfl, rfl⟩
  | cons k ks ih =>
      obtain ⟨x, hx, hxf⟩ := hb (idx k)
      obtain ⟨y, hy, hyf⟩ := ih
      refine ⟨Com.useq x y, ?_, flattensOK_useq hxf hyf⟩
      rw [List.foldr_cons, hx, hy]

/-! ## §3. ★★★★★ THE LIFT -/

/-- **★★★★★ EVERY `scLineC` CIRCUIT LOWERS INTO `flattenSC`'s DOMAIN.**

So a caller holding a semi-classical `Circ` gets a normal form (`CircBaseComAltNF.flattenSC_sound`
then gives the channel equality).  Structural induction over `Circ`; the unitary leaves go through
step 2's `unitaryLineC_lowers_measFree`, `measure`/`cif` through the two lowering facts in the header,
and the loops through §2. -/
theorem scLineC_flattens (aenv : ArrEnv) (dim : Nat) :
    ∀ c : Circ, scLineC c = true → ∀ (env : VarEnv) (off : Nat),
      ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C ∧ FlattensOK C := by
  intro c
  induction c with
  | skip => intro _ _ _; exact ⟨Com.cskip, rfl, rfl⟩
  | X q => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | CX a b => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | CCX a b c => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | H q => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | Rz q k => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | measure q c => intro _ _ _; exact ⟨_, rfl, rfl⟩
  | prim n as => intro h; simp [scLineC, unitaryLineC] at h
  | call n as => intro h; simp [scLineC, unitaryLineC] at h
  | inv b _ => intro h; simp [scLineC, unitaryLineC] at h
  | ctrl q b _ =>
      intro h env off
      cases b <;> first
        | exact ⟨_, rfl, rfl⟩
        | simp [scLineC, unitaryLineC] at h
  | cif c b _ =>
      intro h env off
      obtain ⟨b', hb', hbm⟩ := unitaryLineC_lowers_measFree aenv dim b h env off
      refine ⟨Com.meas (off + c.eval env aenv) b' Com.cskip, ?_, ?_⟩
      · show (match b.toBaseCom aenv dim env off with
              | some x => some (Com.meas (off + c.eval env aenv) x Com.cskip)
              | none => none) = _
        rw [hb']
      · have hflat : flattenSC (Com.meas (off + c.eval env aenv) b' (Com.cskip : BaseCom dim))
            = some [Atom.mea (off + c.eval env aenv) (flattenU b')
                      (flattenU (Com.cskip : BaseCom dim))] := by
          show (if measFreeB b' && measFreeB (Com.cskip : BaseCom dim) then
                  some [Atom.mea (off + c.eval env aenv) (flattenU b')
                          (flattenU (Com.cskip : BaseCom dim))]
                else none) = _
          rw [hbm]; rfl
        unfold FlattensOK
        rw [hflat]
        rfl
  | embed o b ih => intro h env off; exact ih h env _
  | seq a b iha ihb =>
      intro h env off
      have h' := Bool.and_eq_true_iff.mp h
      obtain ⟨x, hx, hxf⟩ := iha h'.1 env off
      obtain ⟨y, hy, hyf⟩ := ihb h'.2 env off
      refine ⟨Com.useq x y, ?_, flattensOK_useq hxf hyf⟩
      show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [hx, hy]
  | ite p a b iha ihb =>
      intro h env off
      have h' := Bool.and_eq_true_iff.mp h
      cases hp : p.eval env aenv with
      | true =>
          obtain ⟨x, hx, hxf⟩ := iha h'.1 env off
          refine ⟨x, ?_, hxf⟩
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                  else b.toBaseCom aenv dim env off) = some x
          rw [hp, if_pos rfl]; exact hx
      | false =>
          obtain ⟨y, hy, hyf⟩ := ihb h'.2 env off
          refine ⟨y, ?_, hyf⟩
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                  else b.toBaseCom aenv dim env off) = some y
          rw [hp]; simpa using hy
  | forRange v lo hi b ih =>
      intro h env off
      exact foldl_flattens aenv dim b off (fun k => (v, lo.eval env aenv + k) :: env)
        (fun e => ih h e off) _ Com.cskip rfl
  | forRangeH v lo hi b ih =>
      intro h env off
      exact foldr_flattens aenv dim b off (fun k => (v, lo.eval env aenv + k) :: env)
        (fun e => ih h e off) _
  | forRangeDown v hi b ih =>
      intro h env off
      exact foldl_flattens aenv dim b off (fun k => (v, k) :: env)
        (fun e => ih h e off) _ Com.cskip rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.scLineC_flattens

/-! ## §4. THE FROZEN PROGRAM'S TWO MEASURED IDIOMS ARE IN THE FRAGMENT

Checked by `rfl` against the language's own definitions, so this cannot drift from what the program
emits. -/

/-- **★★★★ `cphaseC` IS SEMI-CLASSICAL.**  `.cif c (.Rz b k)` — a `cif` with a unitary body. -/
theorem cphaseC_is_scLine (c b k : GExpr) : scLineC (Circ.cphaseC c b k) = true := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.cphaseC_is_scLine

/-- **★★★★ `mzRecord` IS SEMI-CLASSICAL.**  `.measure`, then a `cif` whose body is `CX ; X`. -/
theorem mzRecord_is_scLine (q rec : GExpr) : scLineC (Circ.mzRecord q rec) = true := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.mzRecord_is_scLine

/-- **★★★★★ …AND SO IS THE WHOLE READ-STAGE SHAPE.**  `forRange i ( forRange t (cphaseC …) ⨾ H ⨾ mzRecord … )`
    — the repaired `gExpWindowRead` body — is in the fragment, at ARBITRARY index expressions.

    ⇒ The program's semi-classical read has a normal form.  That was the structural blocker. -/
theorem readStageShape_is_scLine (wExpE expWireE recBaseE mE nAE : GExpr) :
    scLineC (Circ.forRange "i" (.lit 0) wExpE
      (Circ.seq
        (Circ.forRange "t" (.mul (.div (.mul mE wExpE) nAE) nAE) (.add (.mul mE wExpE) (.var "i"))
          (Circ.cphaseC (.add recBaseE (.var "t")) (.add expWireE (.var "i"))
            (.sub (.add (.mul mE wExpE) (.var "i")) (.var "t"))))
        (Circ.seq (Circ.H (.add expWireE (.var "i")))
          (Circ.mzRecord (.add expWireE (.var "i"))
            (.add (.add recBaseE (.mul mE wExpE)) (.var "i")))))) = true := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.readStageShape_is_scLine

/-! ## §5. THE BOUNDARY -/

/-- ⚠★★★★ **NESTED MEASUREMENT IS REJECTED.**  A `cif` whose body measures is outside the fragment —
    which is what makes "one level of measurement" a real restriction and not a description. -/
theorem cif_with_measuring_body_is_rejected (c q r : GExpr) :
    scLineC (Circ.cif c (Circ.measure q r)) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.cif_with_measuring_body_is_rejected

/-- ⚠★★★ **AND `call` IS STILL REJECTED** — it lowers to `none` (`GateLangLower.lean:148`), so the
    fragment cannot silently swallow an unexpanded gadget. -/
theorem call_is_rejected (n : String) (as : List GExpr) :
    scLineC (Circ.call n as MapExpr.idM) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircSCLine.call_is_rejected

end FormalRV.Shor.ProgramAdapters.CircSCLine
