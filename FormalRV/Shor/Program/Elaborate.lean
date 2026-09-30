/-
  FormalRV.Shor.Program.Elaborate — `Circ` STATIC ANALYSIS of the classical band.

  ## ⚠ WHAT THIS FILE USED TO BE, AND WHY IT SHRANK

  It used to define `Circ.elab : Nat → VarEnv → ArrEnv → Circ → Option (List Instr)`, a SECOND
  elaborator, together with its own flat `Instr` IR.  Both are DELETED.  `Circ.elab` was one of
  the sixteen rival `Circ` semantics the one-semantics norm (`FormalRV/QParam/NORM.md`) exists to
  retire: it took a circuit as data and returned a rival target IR, so "what this program means"
  had one more possible answer.  It was on the allowlist as LEGACY and is now off it.

  It is replaced, not merely removed.  The canonical path

      Circ --Circ.instantiate--> Circ (ground) --Circ.toBaseCom--> BaseCom --c_eval--> state

  (`FormalRV/QParam/CANONICAL.md`) does everything `elab` did and reaches a state, which `elab`
  could not.  In particular `elab`'s only theorem, the H-band structure theorem `elab_H_band`
  (`∀ m base`, the parametric band elaborates to `[H base, …, H (base+m-1)]`), is STRICTLY
  SUPERSEDED by `FormalRV/QParam/Ex1_ParallelH.lean`, which proves the same band statement on the
  canonical path — `elab_hBand_toBaseCom` (the lowering, at arbitrary offset) composed with
  `hBandCom_makes_uniform` (`c_eval` of the band on `|0…0⟩` is the uniform superposition, ∀ base,
  under `base + n ≤ dim`).  `elab_H_band` stopped at a `List Instr` and had to state its physics
  half in PROSE (the old §6); Ex1 proves it.

  The original file is salvaged at
  `.autoresearch/ge2021/salvage/lang-canonical-tier1/Elaborate.lean.ORIGINAL`.

  ## WHAT SURVIVES, AND WHY

  The two things below are NOT semantics: they take a circuit and return `List Nat` / `Bool`.
  They are STATIC ANALYSES of the syntax, in the same class as `Circ.wires` and `Circ.cost?`, and
  the one-semantics checker deliberately does not flag them.  Neither is replaced by anything on
  the canonical path, so neither was licensed for deletion:

    * `Circ.measSlots`   — the classical slots a program WRITES, in program order.
    * `Circ.cifSlotSafe` — the guard that no `cif` re-cohères its own condition slot.

  PURE DATA, COMPUTABLE — every claim here is `#guard`-able.  No amplitude, no `ℂ`, no state.
-/
import FormalRV.QParam.GateLang

namespace FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. `Circ.measSlots` — the classical slots a program WRITES

    `GateLang.lean:789` promises this function by name (`"use … `slotIndices` when it is 'which
    classical slots'"`); repo-wide grep found exactly one occurrence of that name — the docstring.
    It is defined here.
-/

/-- **The classical slots this circuit writes**, in program order, with duplicates.

    Only `.measure q c` writes a slot; every other constructor either writes none or inherits its
    body's.  Deliberately NOT deduplicated: a slot written TWICE is itself a defect shape.

    ⚠ `.call` returns `[]`, which is an UNDER-approximation — an un-inlined gadget may measure
    anywhere.  Any guard built on `measSlots` must first establish `!c.hasCall`
    (GateLang.lean:436) or run on `Circ.instantiate` output, which eliminates calls.  `.prim` is
    sound at `[]`: a `prim` is a named UNITARY and writes no classical slot by construction. -/
def Circ.measSlots : Circ → VarEnv → ArrEnv → List Nat
  | .skip,        _,   _    => []
  | .X _,         _,   _    => []
  | .H _,         _,   _    => []
  | .Rz _ _,      _,   _    => []
  | .CX _ _,      _,   _    => []
  | .CCX _ _ _,   _,   _    => []
  | .measure _ c, env, aenv => [c.eval env aenv]
  | .cif _ b,     env, aenv => b.measSlots env aenv
  -- a record parity runs its body once per selected record (`Circ.cifPar`'s per-record meaning)
  | .cifPar v n _ q b, env, aenv =>
      (List.range (n.eval env aenv)).flatMap (fun k =>
        if q.eval ((v, k) :: env) aenv then b.measSlots ((v, k) :: env) aenv else [])
  | .ctrl _ b,    env, aenv => b.measSlots env aenv
  -- ⚠ NOT shifted by the offset: `runAt`/`denote` do not shift classical slots.  (The deleted
  -- `Instr.shiftQ` recorded the same asymmetry on the instruction side; the semantics it was
  -- describing is `Circ.runAt` (GateLang.lean:921-927), which applies the accumulated `embed`
  -- offset to the QUBIT `q` and NOT to the slot, and `Circ.denote` (:981), which likewise
  -- returns `inner.2` unshifted.  `Circ.wires` (:714) shifts classical indices too; it
  -- over-approximates relative to the semantics it is supposed to describe.)
  | .embed _ b,   env, aenv => b.measSlots env aenv
  | .ite p a b,   env, aenv =>
      if p.eval env aenv then a.measSlots env aenv else b.measSlots env aenv
  | .seq a b,     env, aenv => a.measSlots env aenv ++ b.measSlots env aenv
  | .forRange v lo hi b, env, aenv =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.measSlots ((v, lo.eval env aenv + k) :: env) aenv)
  | .forRangeH v lo hi b, env, aenv =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.measSlots ((v, lo.eval env aenv + k) :: env) aenv)
  | .forRangeDown v hi b, env, aenv =>
      ((List.range (hi.eval env aenv)).reverse).flatMap
        (fun k => b.measSlots ((v, k) :: env) aenv)
  | .prim _ _,    _,   _    => []   -- a named UNITARY writes no classical slot
  | .call _ _ _,    _,   _    => []   -- ⚠ under-approximation; guard with `!c.hasCall`

/-! ### `measSlots` — computable checks -/

/- A program that writes slots reports them, in order, with the loop binder resolved. -/
#guard Circ.measSlots
    (.forRange "j" (.lit 0) (.var "n") (.measure (.var "j") (.add (.lit 10) (.var "j"))))
    [("n", 4)] [] = [10, 11, 12, 13]

/- A program that writes none reports `[]` — including one full of gates that are not measures. -/
#guard Circ.measSlots
    (.seq (.H (.lit 0)) (.seq (.CX (.lit 0) (.lit 1)) (.Rz (.lit 1) (.lit 3)))) [] [] = []

/- `Circ.mz q` — the repo's measure-and-reset macro (GateLang.lean:209) — writes exactly one
    slot.  ⚠ FINDING: `Circ.mz q = measure q q ; cif q (X q)` uses the SAME index `q` for the
    QUBIT and for the CLASSICAL SLOT.  Sound only because `St` keeps the two in disjoint arrays;
    it means the qubit footprint and the slot footprint of a measured program are numerically
    entangled for no reason, and any renumbering of one silently renumbers the other. -/
#guard Circ.measSlots (Circ.mz (.lit 7)) [] [] = [7]

/- The slot is NOT moved by an `embed`, matching `runAt`; the qubit would be. -/
#guard Circ.measSlots (.embed (.lit 100) (.measure (.lit 0) (.lit 3))) [] [] = [3]

/- `ite` reports the TAKEN branch only — this is a parameter-level decision, not a runtime one. -/
#guard Circ.measSlots
    (.ite (.nonzero (.var "w")) (.measure (.lit 0) (.lit 5)) (.measure (.lit 0) (.lit 6)))
    [("w", 1)] [] = [5]
#guard Circ.measSlots
    (.ite (.nonzero (.var "w")) (.measure (.lit 0) (.lit 5)) (.measure (.lit 0) (.lit 6)))
    [("w", 0)] [] = [6]

/-! ## §2. The guard `measSlots` exists to state: `cif` must not RE-COHERE its own condition

    `cif s body` runs `body` when classical slot `s` is set.  If `body` MEASURES INTO `s`, the
    branch condition is rewritten by the branch it selects.  That shape is representable in `Circ`
    and is live in the frozen program, so it needs a name and a decision procedure. -/

/-- The `cif` conditions that their own bodies write into — the WITNESS list, so a failing guard
    can say WHICH slot re-cohered rather than only that one did. -/
def Circ.cifRecoheres : Circ → VarEnv → ArrEnv → List Nat
  | .cif c b,     env, aenv =>
      (if (b.measSlots env aenv).contains (c.eval env aenv) then [c.eval env aenv] else []) ++
        b.cifRecoheres env aenv
  -- ★ each selected record is a `cif` of its own, so each is checked as one.
  | .cifPar v n c q b, env, aenv =>
      (List.range (n.eval env aenv)).flatMap (fun k =>
        if q.eval ((v, k) :: env) aenv then
          (if (b.measSlots ((v, k) :: env) aenv).contains (c.eval ((v, k) :: env) aenv)
           then [c.eval ((v, k) :: env) aenv] else []) ++ b.cifRecoheres ((v, k) :: env) aenv
        else [])
  | .ctrl _ b,    env, aenv => b.cifRecoheres env aenv
  | .embed _ b,   env, aenv => b.cifRecoheres env aenv
  | .seq a b,     env, aenv => a.cifRecoheres env aenv ++ b.cifRecoheres env aenv
  | .ite p a b,   env, aenv =>
      if p.eval env aenv then a.cifRecoheres env aenv else b.cifRecoheres env aenv
  | .forRange v lo hi b, env, aenv =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.cifRecoheres ((v, lo.eval env aenv + k) :: env) aenv)
  | .forRangeH v lo hi b, env, aenv =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.cifRecoheres ((v, lo.eval env aenv + k) :: env) aenv)
  | .forRangeDown v hi b, env, aenv =>
      ((List.range (hi.eval env aenv)).reverse).flatMap
        (fun k => b.cifRecoheres ((v, k) :: env) aenv)
  | _,            _,   _    => []

/-- No `cif` writes its own condition. -/
def Circ.cifSlotSafe (c : Circ) (env : VarEnv) (aenv : ArrEnv) : Bool :=
  (c.cifRecoheres env aenv).isEmpty

/- ⚠ POSITIVE CONTROL: the offending shape is DETECTED, and the witness is the guilty slot. -/
#guard Circ.cifRecoheres (.cif (.lit 3) (.measure (.lit 0) (.lit 3))) [] [] = [3]
#guard Circ.cifSlotSafe (.cif (.lit 3) (.measure (.lit 0) (.lit 3))) [] [] = false

/- ⚠ NEGATIVE CONTROL, ATTRIBUTABLE: the SAME shape with the body measuring into a DIFFERENT
    slot passes.  So the guard is discriminating on the slot identity, not on "contains a cif"
    or "contains a measure". -/
#guard Circ.cifSlotSafe (.cif (.lit 3) (.measure (.lit 0) (.lit 4))) [] [] = true

/- `Circ.mz` under a `cif` on the SAME slot is the live shape: `cif q (measure q q ; cif q (X q))`. -/
#guard Circ.cifSlotSafe (.cif (.lit 7) (Circ.mz (.lit 7))) [] [] = false

/- ⚠ …and `Circ.mz` ON ITS OWN is SAFE: its inner `cif q (X q)` body writes no slot.  So the
    guard is not merely reporting "this program contains an `mz`". -/
#guard Circ.cifSlotSafe (Circ.mz (.lit 7)) [] [] = true

end FormalRV.Shor.Program.GateLang
