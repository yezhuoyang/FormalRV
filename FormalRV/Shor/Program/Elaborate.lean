import FormalRV.QParam.GateLang

/-!
# Static analyses of the classical band of `Circ`

This module defines two computable static analyses of `Circ` syntax, in the same class as
`Circ.wires` and `Circ.cost?`: `Circ.measSlots`, the classical slots a program writes in program
order, and the guard `Circ.cifSlotSafe`, which checks through `Circ.cifRecoheres` that no `cif`
re-coheres its own condition slot. They return `List Nat` and `Bool`, use no amplitudes or states,
and their claims are checked by `#guard`s. The meaning of a program is given by the canonical path
`Circ.instantiate`, `Circ.toBaseCom`, `c_eval`, not here.

Because they return syntax-level data rather than a meaning, these analyses are not rival semantics
under the one-semantics norm (`FormalRV/QParam/NORM.md`), and nothing on the canonical path
(`FormalRV/QParam/CANONICAL.md`) replaces them.
-/

namespace FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. `Circ.measSlots` — the classical slots a program writes

    `Circ.footprint` in `FormalRV/QParam/GateLang/GuardsAndSemantics.lean` promises this function by
    name (`"use … `slotIndices` when it is 'which classical slots'"`); repo-wide grep found exactly
    one occurrence of that name — the docstring. It is defined here.
-/

/-- **The classical slots this circuit writes**, in program order, with duplicates.

    Only `.measure q c` writes a slot; every other constructor either writes none or inherits its
    body's.  Deliberately not deduplicated: a slot written twice is itself a defect shape.

    `.call` returns `[]`, which is an under-approximation — an un-inlined gadget may measure
    anywhere.  Any guard built on `measSlots` must first establish `!c.hasCall`
    (`Circ.hasCall` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`) or run on `Circ.instantiate`
    output, which eliminates calls.  `.prim` is sound at `[]`: a `prim` is a named unitary and
    writes no classical slot by construction. -/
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
  -- Not shifted by the offset: `runAt`/`denote` do not shift classical slots.  (The deleted
  -- `Instr.shiftQ` recorded the same asymmetry on the instruction side; the semantics it was
  -- describing is `Circ.runAt` (`FormalRV/QParam/GateLang/GuardsAndSemantics.lean`), which applies
  -- the accumulated `embed` offset to the qubit `q` and not to the slot, and `Circ.denote` (:981),
  -- which likewise returns `inner.2` unshifted.  `Circ.wires` (:714) shifts classical indices too;
  -- it over-approximates relative to the semantics it is supposed to describe.)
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
  | .prim _ _,    _,   _    => []   -- a named unitary writes no classical slot
  | .call _ _ _,    _,   _    => []   -- under-approximation; guard with `!c.hasCall`

/-! ### `measSlots` — computable checks -/

/- A program that writes slots reports them, in order, with the loop binder resolved. -/
#guard Circ.measSlots
    (.forRange "j" (.lit 0) (.var "n") (.measure (.var "j") (.add (.lit 10) (.var "j"))))
    [("n", 4)] [] = [10, 11, 12, 13]

/- A program that writes none reports `[]` — including one full of gates that are not measures. -/
#guard Circ.measSlots
    (.seq (.H (.lit 0)) (.seq (.CX (.lit 0) (.lit 1)) (.Rz (.lit 1) (.lit 3)))) [] [] = []

/- `Circ.mz q` — the repo's measure-and-reset macro (`FormalRV/QParam/GateLang/CircAndGadgets.lean`)
    — writes exactly one slot.  Finding: `Circ.mz q = measure q q ; cif q (X q)` uses the same index
    `q` for the qubit and for the classical slot.  Sound only because `St` keeps the two in disjoint
    arrays; it means the qubit footprint and the slot footprint of a measured program are
    numerically entangled for no reason, and any renumbering of one silently renumbers the other. -/
#guard Circ.measSlots (Circ.mz (.lit 7)) [] [] = [7]

/- The slot is not moved by an `embed`, matching `runAt`; the qubit would be. -/
#guard Circ.measSlots (.embed (.lit 100) (.measure (.lit 0) (.lit 3))) [] [] = [3]

/- `ite` reports the taken branch only — this is a parameter-level decision, not a runtime one. -/
#guard Circ.measSlots
    (.ite (.nonzero (.var "w")) (.measure (.lit 0) (.lit 5)) (.measure (.lit 0) (.lit 6)))
    [("w", 1)] [] = [5]
#guard Circ.measSlots
    (.ite (.nonzero (.var "w")) (.measure (.lit 0) (.lit 5)) (.measure (.lit 0) (.lit 6)))
    [("w", 0)] [] = [6]

/-! ## §2. The guard `measSlots` exists to state: `cif` must not re-cohere its own condition

    `cif s body` runs `body` when classical slot `s` is set.  If `body` measures into `s`, the
    branch condition is rewritten by the branch it selects.  That shape is representable in `Circ`
    and is live in the frozen program, so it needs a name and a decision procedure. -/

/-- The `cif` conditions that their own bodies write into — the witness list, so a failing guard
    can say which slot re-cohered rather than only that one did. -/
def Circ.cifRecoheres : Circ → VarEnv → ArrEnv → List Nat
  | .cif c b,     env, aenv =>
      (if (b.measSlots env aenv).contains (c.eval env aenv) then [c.eval env aenv] else []) ++
        b.cifRecoheres env aenv
  -- each selected record is a `cif` of its own, so each is checked as one.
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

/- Positive control: the offending shape is detected, and the witness is the guilty slot. -/
#guard Circ.cifRecoheres (.cif (.lit 3) (.measure (.lit 0) (.lit 3))) [] [] = [3]
#guard Circ.cifSlotSafe (.cif (.lit 3) (.measure (.lit 0) (.lit 3))) [] [] = false

/- Negative control, attributable: the same shape with the body measuring into a different
    slot passes.  So the guard is discriminating on the slot identity, not on "contains a cif"
    or "contains a measure". -/
#guard Circ.cifSlotSafe (.cif (.lit 3) (.measure (.lit 0) (.lit 4))) [] [] = true

/- `Circ.mz` under a `cif` on the same slot is the live shape: `cif q (measure q q ; cif q (X
q))`. -/
#guard Circ.cifSlotSafe (.cif (.lit 7) (Circ.mz (.lit 7))) [] [] = false

/- …and `Circ.mz` on its own is safe: its inner `cif q (X q)` body writes no slot.  So the
    guard is not merely reporting "this program contains an `mz`". -/
#guard Circ.cifSlotSafe (Circ.mz (.lit 7)) [] [] = true

end FormalRV.Shor.Program.GateLang
