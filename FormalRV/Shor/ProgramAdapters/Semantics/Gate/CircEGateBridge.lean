/-
  FormalRV.Shor.ProgramAdapters.CircEGateBridge
  ─────────────────────────────────────────────
  THE MEASURED-FRAGMENT `Circ` → `EGate` ACTION BRIDGE.

  ## Why this file exists

  `ProgramAdapters.CircGateBridge.applyNat_eq_toGate` relates the program language to the repo's
  reversible `Gate` IR, and it is the only kernel-checked statement on that seam.  It cannot reach
  a MEASURED gadget, for a reason that is definitional rather than incidental:

  * it is stated about `Circ.applyNat`, which has **no classical register at all** — `measure` and
    `cif` are literally the identity there — so it demands `classicalFree`;
  * and `Circ.toGate` sends `measure`/`cif` to `Gate.I`, because `Gate` has no measurement.

  The shipped GE2021 lookup `unaryQROMSeg` releases its unary AND-tree with `Circ.mz`, so
  `classicalFree = false` and the reversible bridge is closed to it.  Its honest semantics is
  `Circ.denote`, which carries the pair `(qubits, classical bits)`.

  `FormalRV.Shor.MeasUncompute.EGate` is exactly the missing target: `base Gate | mz Nat | seq`,
  with `EGate.applyNat (.mz q) f = Function.update f q false`.  Every measured gadget the repo has
  proved (`MeasUncomputeAt.unaryQROMAt` and its `_selects_word` / `_frame` / `_anc_cleared`
  induction) lives there.  This module supplies the one missing arrow.

  ## What is proved

  `denote_eq_toEGate` — for every `Circ` in the measured fragment, at EVERY parameter tuple,

      (Circ.denote env aenv c s).1 = EGate.applyNat (toEGate env aenv c) s.1.

  Eighteen constructor arms, structural induction, no `flatC`, no `#guard`, no `native_decide`.

  ## The three hypotheses, and why each is honest

  * `basisDefined` — rules out `H`, `prim`, an un-inlined `call`, an unresolved `inv`.  `Circ.denote`
    returns the state unchanged on all four, so without this the theorem would be describing a
    silent identity.  (⚠ `basisDefined` is NOT the same as "fully instantiated": a residual `.ite`
    or `.forRange` still satisfies it.  `denote` interprets those natively, so that is sound here,
    but it means `basisDefined` is not a substitute for a fuel/`hasCall` obligation.)

  * `mzOnly` (defined below) — `Circ.cif` reads the CLASSICAL register, which `EGate` does not have,
    so a general `cif` is genuinely untranslatable.  What IS translatable is the measure-and-reset
    PEEPHOLE `measure q → c ; if c then X q`: the classical bit it branches on is the one the
    immediately preceding `measure` just wrote, namely `s.1 q`, so its qubit action is the
    register-only function `Function.update s.1 q false` — which is precisely `EGate.mz q`.
    `mzOnly` says every `measure`/`cif` in the program occurs inside that peephole and nowhere else.
    `Circ.mz q` is the peephole at `c := q`; the general record-bit form is covered too.

  * `ctrlFree` — **the same trap as in `CircGateBridge`, and it is NOT papered over here.**  `EGate`
    has no controlled-block constructor, so `toEGate` must drop a `Circ.ctrl`'s control exactly as
    `Circ.toGate` does; the resulting circuit then fires unconditionally.  `ctrl_is_load_bearing`
    below EXHIBITS a concrete state at which the two sides differ, so the hypothesis is refuted-if-
    dropped, not merely convenient.  (Measured on the instantiated `unaryQROMSeg`: `ctrlFree = true`,
    so this costs the target gadget nothing — its control is a `CCX` control, not a `Circ.ctrl`.)

  ## Scope — stated on the QUBIT component only

  `Circ.mz` DIRTIES the classical register (it writes the pre-measurement value of the measured wire
  into a classical bit; `denote_mz_dirties_classical` records this).  `EGate` has no classical
  register to compare that against, so the bridge is stated on `.1` and only on `.1`.  That is not a
  weakening for the intended consumer: `unaryQROMAt_selects_word` / `_frame` / `_anc_cleared` are all
  statements about qubit wires.  It is also inductive-friendly — the IH is `∀ s`, so the `.seq` arm
  composes even though the classical component is arbitrary.

  ## What this file deliberately does NOT do

  It does not instantiate `unaryQROMSeg`, does not run the `Circ.instantiate` induction on the
  address depth `d`, and proves nothing about a QROM read.  Those are the next steps and they are
  not claimed here.  This file ships ONE reusable arrow plus its refutation witnesses.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.QParam.GateLang
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.EGateShift
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircEGateBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.EGateShift (shiftEGate applyNat_shiftEGate)
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. The measure-and-reset peephole

The one shape of classical feed-forward whose QUBIT action is a register-only function.  `measure q`
writes `s.1 q` into classical bit `c`; `cif c (X q)` then reads exactly that bit back and flips `q`
iff it was set.  Either way the wire ends at `false`.  The record bit `c` is arbitrary — it never
enters the qubit action — so the peephole is stated with `c` free and `Circ.mz` is the case `c = q`.
-/

/-- The measure-and-reset peephole: `measure q → c ; if c then X q`. -/
def mzPeepOf (q c : GExpr) : Circ := .seq (.measure q c) (.cif c (.X q))

/-- The frozen layer's own `Circ.mz` IS this peephole, at record bit `c := q`. -/
theorem mz_eq_mzPeepOf (q : GExpr) : Circ.mz q = mzPeepOf q q := rfl

/-- Recognise the peephole and return the measured wire.  Decidable: the tail is compared against
the canonical `cif` term by `Circ`'s derived `DecidableEq`, so only ONE level of pattern matching is
needed and the inversion lemma below is two `split`s rather than a 324-case analysis. -/
def mzPeep? : Circ → Option GExpr
  | .seq (.measure q c) b => if b = Circ.cif c (Circ.X q) then some q else none
  | _ => none

theorem mzPeep?_mzPeepOf (q c : GExpr) : mzPeep? (mzPeepOf q c) = some q := by
  simp [mzPeep?, mzPeepOf]

/-- **Inversion.**  The recogniser is exact: it says `some q` only on a literal peephole on `q`. -/
theorem mzPeep?_eq_some {x : Circ} {q : GExpr} (h : mzPeep? x = some q) :
    ∃ c, x = mzPeepOf q c := by
  unfold mzPeep? at h
  split at h
  · next q' c' b =>
      split at h
      · next hb =>
          refine ⟨c', ?_⟩
          rw [hb]
          simp [mzPeepOf, Option.some.inj h]
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## §2. The fragment predicate -/

/-- **The measured fragment's classical discipline.**  A bare `measure` or `cif` is REFUSED; the
only way either may appear is as the two halves of a `mzPeepOf` peephole, recognised at the `.seq`
node that binds them.  `Bool`-valued, hence decidable, matching `basisDefined`/`classicalFree`. -/
def mzOnly : Circ → Bool
  | .measure _ _ => false
  | .cif _ _     => false
  | .cifPar _ _ _ _ _ => false
  | .seq a b     => (mzPeep? (Circ.seq a b)).isSome || (mzOnly a && mzOnly b)
  | .ctrl _ b | .embed _ b => mzOnly b
  | .ite _ a b   => mzOnly a && mzOnly b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => mzOnly b
  | _ => true

/-- The full fragment guard: the three hypotheses of `denote_eq_toEGate` as one decidable `Bool`. -/
def mzFragment (c : Circ) : Bool := c.basisDefined && mzOnly c && c.ctrlFree

theorem mzOnly_mzPeepOf (q c : GExpr) : mzOnly (mzPeepOf q c) = true := by
  show ((mzPeep? (mzPeepOf q c)).isSome
          || (mzOnly (Circ.measure q c) && mzOnly (Circ.cif c (Circ.X q)))) = true
  rw [mzPeep?_mzPeepOf]; rfl

theorem mzFragment_mzPeepOf (q c : GExpr) : mzFragment (mzPeepOf q c) = true := by
  show (Circ.basisDefined (mzPeepOf q c) && mzOnly (mzPeepOf q c) && Circ.ctrlFree (mzPeepOf q c))
        = true
  rw [mzOnly_mzPeepOf]; rfl

theorem mzOnly_mz (q : GExpr) : mzOnly (Circ.mz q) = true := mzOnly_mzPeepOf q q

theorem mzFragment_mz (q : GExpr) : mzFragment (Circ.mz q) = true := mzFragment_mzPeepOf q q

/-- **★ The fragment is closed under `seq`** — the reusable composition rule.

One direction only, and that is not an accident: `mzOnly (.seq a b)` is
`(mzPeep? _).isSome || (mzOnly a && mzOnly b)`, so a `seq` can be in the fragment while its halves
are NOT (that is exactly the `mzPeepOf` peephole, `mzFragment_mzPeepOf`).  The converse is false
and `mzFragment_beyond_classicalFree` already exhibits the gap.

Before this, every `mzFragment` obligation on a composite was a `by decide` at one numeral tuple
(`segProg_mzFragment`, `progLive_mzFragment`).  With it they become structural inductions. -/
theorem mzFragment_seq_of {a b : Circ} (ha : mzFragment a = true) (hb : mzFragment b = true) :
    mzFragment (Circ.seq a b) = true := by
  simp only [mzFragment, Bool.and_eq_true] at ha hb ⊢
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (Circ.basisDefined a && Circ.basisDefined b) = true
    rw [ha1, hb1]; rfl
  · show ((mzPeep? (Circ.seq a b)).isSome || (mzOnly a && mzOnly b)) = true
    rw [ha2, hb2]; simp
  · show (Circ.ctrlFree a && Circ.ctrlFree b) = true
    rw [ha3, hb3]; rfl

/-! ### The REFUTATION side of `seq`

`mzFragment_seq_of` composes membership; the lemma below is what a NEGATIVE fragment claim needs,
and it is not the contrapositive of that one.  `mzOnly (.seq a b)` is
`(mzPeep? _).isSome || (mzOnly a && mzOnly b)`, so "a half is not `mzOnly`" does NOT refute the
`seq` — the peephole is exactly the counterexample.  `basisDefined`, by contrast, is a plain
structural conjunction with no peephole escape hatch, so a single `H`/`call`/`inv`/`prim` anywhere
in either half kills the whole `seq` unconditionally.

That asymmetry is why a refutation should be routed through `basisDefined` and not through
`mzOnly`: it is the one of the three flags that cannot be rescued by a recogniser. -/

/-- **★ A `seq` whose RIGHT half is not `basisDefined` is not in the fragment.**  No peephole
escape: `Circ.basisDefined (.seq a b) = a.basisDefined && b.basisDefined`. -/
theorem mzFragment_seq_false_of_right {a b : Circ} (hb : b.basisDefined = false) :
    mzFragment (Circ.seq a b) = false := by
  simp only [mzFragment, Circ.basisDefined, hb, Bool.and_false, Bool.false_and]

/-- **★ …and symmetrically for the LEFT half.** -/
theorem mzFragment_seq_false_of_left {a b : Circ} (ha : a.basisDefined = false) :
    mzFragment (Circ.seq a b) = false := by
  simp only [mzFragment, Circ.basisDefined, ha, Bool.false_and]

/-! ## §3. The translation -/

/-- **`Circ` → `EGate`**, total.  Reversible leaves go to `EGate.base`; the peephole goes to
`EGate.mz`; `embed` reuses the repo's own `EGateShift.shiftEGate`; the three loop forms build the
three `EGate.seq` association shapes `Circ.toGate` builds for `Gate`.

Like `Circ.toGate` this is TOTAL and therefore LOSSY off the fragment (`H`, `prim`, an un-inlined
`call`, an unresolved `inv`, a bare `measure`/`cif`, and a dropped `ctrl` all become `base I` or
lose their control).  `mzFragment` is the guard that says all of that is vacuous. -/
def toEGate (env : VarEnv) (aenv : ArrEnv) : Circ → EGate
  | .skip        => .base .I
  | .X q         => .base (.X (q.eval env aenv))
  | .CX a b      => .base (.CX (a.eval env aenv) (b.eval env aenv))
  | .CCX a b c   => .base (.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))
  | .H _         => .base .I
  | .Rz _ _      => .base .I
  | .measure _ _ => .base .I
  | .cif _ _     => .base .I
  | .cifPar _ _ _ _ _ => .base .I
  | .prim _ _    => .base .I
  | .call _ _ _    => .base .I
  | .ctrl _ b    => toEGate env aenv b
  | .embed o b   => shiftEGate (o.eval env aenv) (toEGate env aenv b)
  | .ite p a b   => if p.eval env aenv then toEGate env aenv a else toEGate env aenv b
  | .seq a b     =>
      match mzPeep? (Circ.seq a b) with
      | some q => .mz (q.eval env aenv)
      | none   => .seq (toEGate env aenv a) (toEGate env aenv b)
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => .seq acc (toEGate ((v, lo.eval env aenv + k) :: env) aenv b)) (.base .I)
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => .seq (toEGate ((v, lo.eval env aenv + k) :: env) aenv b) acc) (.base .I)
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => .seq acc (toEGate ((v, k) :: env) aenv b)) (.base .I)

/-- The peephole lowers to `EGate.mz` on the measured wire. -/
theorem toEGate_mzPeepOf (env : VarEnv) (aenv : ArrEnv) (q c : GExpr) :
    toEGate env aenv (mzPeepOf q c) = EGate.mz (q.eval env aenv) := by
  show (match mzPeep? (mzPeepOf q c) with
        | some q' => EGate.mz (q'.eval env aenv)
        | none => EGate.seq _ _) = _
  rw [mzPeep?_mzPeepOf]

theorem toEGate_mz (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    toEGate env aenv (Circ.mz q) = EGate.mz (q.eval env aenv) := toEGate_mzPeepOf env aenv q q

/-- Off the peephole, `.seq` lowers componentwise. -/
theorem toEGate_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ)
    (h : mzPeep? (Circ.seq a b) = none) :
    toEGate env aenv (Circ.seq a b) = EGate.seq (toEGate env aenv a) (toEGate env aenv b) := by
  show (match mzPeep? (Circ.seq a b) with
        | some q => EGate.mz (q.eval env aenv)
        | none => EGate.seq _ _) = _
  rw [h]

/-! ### `seq` REASSOCIATION, on the flattened rail

A shipped three-stage gadget is right-nested, `a ⨾ (b ⨾ c)`, so its two-stage PREFIX `a ⨾ b` is not
a subterm of it, and a theorem about that prefix is, on the face of it, a theorem about a different
circuit.  `eflat` is what makes the prefix legitimate: it erases `seq` association
(`eflat (.seq x y) = eflat x ++ eflat y`), so the shipped nesting and the prefix-then-tail nesting
have the SAME atom list — and every consumer of a lowering (`LowersToReader`, the T-count, the
Toffoli count, `applyNat_eq_of_eflat_eq`) reads only that list.

The four `mzPeep?` side conditions are the price of `toEGate`'s peephole arm; each is `rfl` whenever
the relevant head is not a literal `.measure`. -/

/-- **★ Reassociation, on the flattened `EGate` image.**  `a ⨾ (b ⨾ c)` and `(a ⨾ b) ⨾ c` flatten to
the same atoms — the fact that licenses stating a lookup-add PREFIX's obligations on `a ⨾ b` when
the frozen program ships `a ⨾ (b ⨾ c)`. -/
theorem eflat_toEGate_seq_assoc (env : VarEnv) (aenv : ArrEnv) (a b c : Circ)
    (h1 : mzPeep? (Circ.seq a (Circ.seq b c)) = none)
    (h2 : mzPeep? (Circ.seq b c) = none)
    (h3 : mzPeep? (Circ.seq a b) = none)
    (h4 : mzPeep? (Circ.seq (Circ.seq a b) c) = none) :
    eflat (toEGate env aenv (Circ.seq a (Circ.seq b c)))
      = eflat (toEGate env aenv (Circ.seq (Circ.seq a b) c)) := by
  rw [toEGate_seq env aenv _ _ h1, toEGate_seq env aenv _ _ h2,
      toEGate_seq env aenv _ _ h4, toEGate_seq env aenv _ _ h3]
  show eflat _ ++ (eflat _ ++ eflat _) = (eflat _ ++ eflat _) ++ eflat _
  rw [List.append_assoc]

/-! ## §4. The mz arm — NOT `rfl`

Under `Circ.denote` the peephole's `true` branch flips the wire to `false` and its `false` branch is
literally the identity, while `EGate.mz` is `Function.update _ q false` in both.  The `false` branch
therefore closes only by `funext` plus the measured bit's own value; there is no definitional path. -/

/-- **The peephole's qubit action IS `EGate.mz`'s.** -/
theorem denote_mzPeepOf (env : VarEnv) (aenv : ArrEnv) (q c : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (mzPeepOf q c) s).1
      = Function.update s.1 (q.eval env aenv) false := by
  have hread : (Circ.denote env aenv (Circ.measure q c) s).2 (c.eval env aenv)
      = s.1 (q.eval env aenv) := by
    show (fun j => if j = c.eval env aenv then s.1 (q.eval env aenv) else s.2 j)
          (c.eval env aenv) = _
    simp
  by_cases h : s.1 (q.eval env aenv) = true
  · have hstep : Circ.denote env aenv (mzPeepOf q c) s
        = Circ.denote env aenv (Circ.X q) (Circ.denote env aenv (Circ.measure q c) s) := by
      show (if (Circ.denote env aenv (Circ.measure q c) s).2 (c.eval env aenv) then _ else _) = _
      rw [hread, if_pos h]
    rw [hstep]
    funext j
    show (if j = q.eval env aenv then !(s.1 (q.eval env aenv)) else s.1 j) = _
    rw [Function.update_apply, h]
    by_cases hj : j = q.eval env aenv
    · rw [if_pos hj, if_pos hj]; rfl
    · rw [if_neg hj, if_neg hj]
  · have hstep : Circ.denote env aenv (mzPeepOf q c) s
        = Circ.denote env aenv (Circ.measure q c) s := by
      show (if (Circ.denote env aenv (Circ.measure q c) s).2 (c.eval env aenv) then _ else _) = _
      rw [hread, if_neg h]
    rw [hstep]
    funext j
    show s.1 j = _
    rw [Function.update_apply]
    by_cases hj : j = q.eval env aenv
    · rw [if_pos hj, hj]; simpa using h
    · rw [if_neg hj]

theorem denote_mz (env : VarEnv) (aenv : ArrEnv) (q : GExpr)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (Circ.mz q) s).1 = Function.update s.1 (q.eval env aenv) false :=
  denote_mzPeepOf env aenv q q s

/-! ## §5. Loop plumbing (the `EGate` analogue of `CircGateBridge`'s two fold rules) -/

/-- `EGate.applyNat` distributes over a LEFT fold of `EGate.seq` (`forRange`, `forRangeDown`). -/
theorem applyNat_foldl_eseq (h : Nat → EGate) :
    ∀ (ks : List Nat) (g0 : EGate) (f : Nat → Bool),
      EGate.applyNat (ks.foldl (fun acc k => EGate.seq acc (h k)) g0) f
        = ks.foldl (fun acc k => EGate.applyNat (h k) acc) (EGate.applyNat g0 f) := by
  intro ks
  induction ks with
  | nil => intro g0 f; rfl
  | cons k ks ih => intro g0 f; simpa using ih (EGate.seq g0 (h k)) f

/-- `EGate.applyNat` distributes over a RIGHT fold of `EGate.seq` (`forRangeH`).  The right-hand
side is the SAME left fold: the two association shapes have one action. -/
theorem applyNat_foldr_eseq (h : Nat → EGate) :
    ∀ (ks : List Nat) (f : Nat → Bool),
      EGate.applyNat (ks.foldr (fun k acc => EGate.seq (h k) acc) (EGate.base Gate.I)) f
        = ks.foldl (fun acc k => EGate.applyNat (h k) acc) f := by
  intro ks
  induction ks with
  | nil => intro f; rfl
  | cons k ks ih => intro f; simpa using ih (EGate.applyNat (h k) f)

/-! ## §5b. ★ The TERM-level loop rule — the `EGate` analogue of `toGate_forRange_fixed`

`CircGateBridge.toGate_forRange_fixed` (`:284`) is the rule that lets a caller replace a whole
`Circ.forRange` by a recursively-defined `Gate` accumulator, from a per-`k` body equation alone.
Its `EGate` counterpart did not exist, which is why every fold-level weld in the frozen GE2021
layer was a `#guard` at one parameter tuple rather than a theorem at all of them.

The proof is the same three moves — rewrite the body under the fold's lambda, then induct on the
range — and nothing about `EGate` changes them: only the seed (`EGate.base Gate.I` for `Gate.I`)
and the sequencer differ.

⚠ This is a statement about the emitted TERM, so it inherits the `.call` trap: it says nothing
about a body that is still an un-inlined `Circ.call`, whose `toEGate` image is `base I`.  Pair it
with a `hasCall = false` obligation, exactly as `segProg_hasCall` does in §9. -/

/-- **★ Accumulate loop rule, fixed body, arbitrary bounds** — the `EGate` analogue of
`CircGateBridge.toGate_forRange_fixed`.  Given a per-`k` lowering of the loop BODY, the whole
`forRange` lowers to any accumulator `rec` satisfying `rec 0 = base I` and
`rec (n+1) = seq (rec n) (cell n)` — which is exactly how `WindowedComposed`'s measured folds
(`multiplyAddAt`, `modExpAt`) are built. -/
theorem toEGate_forRange_fixed (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (rec : Nat → EGate) (cell : Nat → EGate)
    (h0 : rec 0 = EGate.base Gate.I)
    (hS : ∀ n, rec (n+1) = EGate.seq (rec n) (cell n))
    (hbody : ∀ k, toEGate ((v, lo.eval env aenv + k) :: env) aenv b = cell k) :
    toEGate env aenv (.forRange v lo hi b) = rec (hi.eval env aenv - lo.eval env aenv) := by
  show (List.range _).foldl
        (fun acc k => EGate.seq acc (toEGate ((v, lo.eval env aenv + k) :: env) aenv b))
        (EGate.base Gate.I) = _
  have hf : (fun (acc : EGate) (k : Nat) =>
              EGate.seq acc (toEGate ((v, lo.eval env aenv + k) :: env) aenv b))
          = (fun (acc : EGate) (k : Nat) => EGate.seq acc (cell k)) := by
    funext acc k; rw [hbody k]
  rw [hf]
  have key : ∀ (n : Nat), (List.range n).foldl (fun acc k => EGate.seq acc (cell k))
      (EGate.base Gate.I) = rec n := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ m ih => rw [List.range_succ, List.foldl_append, ih, hS]; rfl
  exact key _

/-- **The `seqAll` shape.**  `Shor.WindowedComposed.seqAll` is `List.foldl EGate.seq (base I)`, so
this equation says a lowered `forRange` **IS** `seqAll` of its mapped bodies — definitionally, with
no unfolding on the consumer's side.  That is what makes `tcount_seqAll_const`
(`WindowedComposed.lean:51`) and `tcount_foldl_seq_const` (`:37`) apply to the frozen program's
loops.  Stated with the fold spelled out so this module keeps its four-import closure. -/
theorem toEGate_forRange_foldl_map (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) :
    toEGate env aenv (.forRange v lo hi b)
      = (((List.range (hi.eval env aenv - lo.eval env aenv)).map
            (fun k => toEGate ((v, lo.eval env aenv + k) :: env) aenv b)).foldl
          EGate.seq (EGate.base Gate.I)) := by
  show (List.range _).foldl
        (fun acc k => EGate.seq acc (toEGate ((v, lo.eval env aenv + k) :: env) aenv b))
        (EGate.base Gate.I) = _
  rw [List.foldl_map]

/-- **`forRangeH` (right fold), map form.**  The head-first association shape.  There is
deliberately no `_fixed` accumulator variant here: `List.range (n+1) = List.range n ++ [n]` grows at
the TAIL, which a `foldr` consumes last, so no `rec (n+1) = seq (cell n) (rec n)` recursion matches
it — `CircGateBridge.toGate_forRangeH` (`Equiv.lean:163`) needs the separate `foldr_range_stride2`
engine for the same reason.  What is true and cheap is the map form, and at the level of the ACTION
the distinction vanishes anyway: `applyNat_foldl_eseq` and `applyNat_foldr_eseq` both reduce to the
SAME left fold of actions. -/
theorem toEGate_forRangeH_foldr_map (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) :
    toEGate env aenv (.forRangeH v lo hi b)
      = (((List.range (hi.eval env aenv - lo.eval env aenv)).map
            (fun k => toEGate ((v, lo.eval env aenv + k) :: env) aenv b)).foldr
          EGate.seq (EGate.base Gate.I)) := by
  show (List.range _).foldr
        (fun k acc => EGate.seq (toEGate ((v, lo.eval env aenv + k) :: env) aenv b) acc)
        (EGate.base Gate.I) = _
  rw [List.foldr_map]

/-! ## §6. ★★★ THE BRIDGE -/

/-- **★★★ THE MEASURED BRIDGE.**  On the measured fragment, the program language's `denote`
semantics acts on the QUBIT register exactly as the repo's measured `EGate` IR does — at every
parameter tuple, every environment, every array environment and every state.

This is what `CircGateBridge.applyNat_eq_toGate` cannot say: that theorem's `classicalFree`
hypothesis is refuted by a single `Circ.mz`, and its target `Gate` has no measurement at all.
Eighteen constructor arms; the only new one is the `.seq` peephole, which is `denote_mzPeepOf`. -/
theorem denote_eq_toEGate :
    ∀ (c : Circ), c.basisDefined = true → mzOnly c = true → c.ctrlFree = true →
      ∀ (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)),
        (Circ.denote env aenv c s).1 = EGate.applyNat (toEGate env aenv c) s.1 := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _ _; rfl
  | X q => intro _ _ _ _ _ _; rfl
  | CX a b => intro _ _ _ _ _ _; rfl
  | CCX a b c => intro _ _ _ _ _ _; rfl
  | H q => intro hb _ _ _ _ _; simp [Circ.basisDefined] at hb
  | Rz q k => intro _ _ _ _ _ _; rfl
  | measure q c => intro _ hm _ _ _ _; simp [mzOnly] at hm
  | cif c b _ => intro _ hm _ _ _ _; simp [mzOnly] at hm
  | cifPar _ _ _ _ _ _ => intro _ hm _ _ _ _; simp [mzOnly] at hm
  | prim n args => intro hb _ _ _ _ _; simp [Circ.basisDefined] at hb
  | call n args => intro hb _ _ _ _ _; simp [Circ.basisDefined] at hb
  | ctrl q b _ => intro _ _ hf _ _ _; simp [Circ.ctrlFree] at hf
  | embed o b ih =>
      intro hbd hm hf env aenv s
      funext i
      show (if o.eval env aenv ≤ i then
              (Circ.denote env aenv b (fun j => s.1 (j + o.eval env aenv), s.2)).1
                (i - o.eval env aenv)
            else s.1 i)
            = EGate.applyNat (shiftEGate (o.eval env aenv) (toEGate env aenv b)) s.1 i
      rw [applyNat_shiftEGate, ih hbd hm hf env aenv (fun j => s.1 (j + o.eval env aenv), s.2)]
  | ite p a b iha ihb =>
      intro hbd hm hf env aenv s
      simp only [Circ.basisDefined, mzOnly, Circ.ctrlFree, Bool.and_eq_true] at hbd hm hf
      by_cases h : p.eval env aenv = true
      · have hL : Circ.denote env aenv (.ite p a b) s = Circ.denote env aenv a s := by
          show (if p.eval env aenv then _ else _) = _; rw [if_pos h]
        have hR : toEGate env aenv (.ite p a b) = toEGate env aenv a := by
          show (if p.eval env aenv then _ else _) = _; rw [if_pos h]
        rw [hL, hR]; exact iha hbd.1 hm.1 hf.1 env aenv s
      · have hL : Circ.denote env aenv (.ite p a b) s = Circ.denote env aenv b s := by
          show (if p.eval env aenv then _ else _) = _; rw [if_neg h]
        have hR : toEGate env aenv (.ite p a b) = toEGate env aenv b := by
          show (if p.eval env aenv then _ else _) = _; rw [if_neg h]
        rw [hL, hR]; exact ihb hbd.2 hm.2 hf.2 env aenv s
  | seq a b iha ihb =>
      intro hbd hm hf env aenv s
      cases hp : mzPeep? (Circ.seq a b) with
      | some q =>
          obtain ⟨c', hc'⟩ := mzPeep?_eq_some hp
          rw [hc', toEGate_mzPeepOf, denote_mzPeepOf]
          rfl
      | none =>
          simp only [Circ.basisDefined, Circ.ctrlFree, Bool.and_eq_true] at hbd hf
          simp only [mzOnly, hp, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hm
          rw [toEGate_seq env aenv a b hp]
          show (Circ.denote env aenv b (Circ.denote env aenv a s)).1
              = EGate.applyNat (toEGate env aenv b) (EGate.applyNat (toEGate env aenv a) s.1)
          rw [ihb hbd.2 hm.2 hf.2 env aenv (Circ.denote env aenv a s),
              iha hbd.1 hm.1 hf.1 env aenv s]
  | forRange v lo hi b ih =>
      intro hbd hm hf env aenv s
      show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s).1
            = EGate.applyNat ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun acc k => EGate.seq acc (toEGate ((v, lo.eval env aenv + k) :: env) aenv b))
              (EGate.base Gate.I)) s.1
      rw [applyNat_foldl_eseq]
      have key : ∀ (ks : List Nat) (t : (Nat → Bool) × (Nat → Bool)),
          (ks.foldl (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) t).1
            = ks.foldl (fun acc k =>
                EGate.applyNat (toEGate ((v, lo.eval env aenv + k) :: env) aenv b) acc) t.1 := by
        intro ks
        induction ks with
        | nil => intro t; rfl
        | cons k ks ihk =>
            intro t
            rw [List.foldl_cons, List.foldl_cons,
                ihk (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b t),
                ih hbd hm hf ((v, lo.eval env aenv + k) :: env) aenv t]
      exact key _ s
  | forRangeH v lo hi b ih =>
      intro hbd hm hf env aenv s
      show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) s).1
            = EGate.applyNat ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
              (fun k acc => EGate.seq (toEGate ((v, lo.eval env aenv + k) :: env) aenv b) acc)
              (EGate.base Gate.I)) s.1
      rw [applyNat_foldr_eseq]
      have key : ∀ (ks : List Nat) (t : (Nat → Bool) × (Nat → Bool)),
          (ks.foldl (fun acc k => Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b acc) t).1
            = ks.foldl (fun acc k =>
                EGate.applyNat (toEGate ((v, lo.eval env aenv + k) :: env) aenv b) acc) t.1 := by
        intro ks
        induction ks with
        | nil => intro t; rfl
        | cons k ks ihk =>
            intro t
            rw [List.foldl_cons, List.foldl_cons,
                ihk (Circ.denote ((v, lo.eval env aenv + k) :: env) aenv b t),
                ih hbd hm hf ((v, lo.eval env aenv + k) :: env) aenv t]
      exact key _ s
  | forRangeDown v hi b ih =>
      intro hbd hm hf env aenv s
      show (((List.range (hi.eval env aenv)).reverse).foldl
              (fun acc k => Circ.denote ((v, k) :: env) aenv b acc) s).1
            = EGate.applyNat (((List.range (hi.eval env aenv)).reverse).foldl
              (fun acc k => EGate.seq acc (toEGate ((v, k) :: env) aenv b))
              (EGate.base Gate.I)) s.1
      rw [applyNat_foldl_eseq]
      have key : ∀ (ks : List Nat) (t : (Nat → Bool) × (Nat → Bool)),
          (ks.foldl (fun acc k => Circ.denote ((v, k) :: env) aenv b acc) t).1
            = ks.foldl (fun acc k =>
                EGate.applyNat (toEGate ((v, k) :: env) aenv b) acc) t.1 := by
        intro ks
        induction ks with
        | nil => intro t; rfl
        | cons k ks ihk =>
            intro t
            rw [List.foldl_cons, List.foldl_cons,
                ihk (Circ.denote ((v, k) :: env) aenv b t),
                ih hbd hm hf ((v, k) :: env) aenv t]
      exact key _ s

/-! ## §7. The forms a consumer wants -/

/-- The bridge under the single decidable guard. -/
theorem denote_eq_toEGate_of_mzFragment (c : Circ) (h : mzFragment c = true)
    (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv c s).1 = EGate.applyNat (toEGate env aenv c) s.1 := by
  simp only [mzFragment, Bool.and_eq_true] at h
  exact denote_eq_toEGate c h.1.1 h.1.2 h.2 env aenv s

/-- **Term-level lowering ⟹ action agreement**, the `EGate` analogue of
`CircGateBridge.applyNat_eq_of_toGate_eq`.  Feed it any `toEGate` equation — e.g. the
`unaryQROMSeg = unaryQROMAt` transport, when that lands — and it returns the pointwise agreement a
`MeasUncomputeAt` theorem consumes. -/
theorem denote_eq_of_toEGate_eq {env : VarEnv} {aenv : ArrEnv} {c : Circ} {g : EGate}
    (h : mzFragment c = true) (hg : toEGate env aenv c = g) :
    ∀ s : (Nat → Bool) × (Nat → Bool), (Circ.denote env aenv c s).1 = EGate.applyNat g s.1 := by
  intro s
  rw [denote_eq_toEGate_of_mzFragment c h env aenv s, hg]

/-! ## §8. Anti-vacuity — the fragment is NOT empty, and the hypotheses are NOT bookkeeping

Everything above would be true of the empty fragment.  These are the witnesses that it is not, and
the refutations that pin each side condition down. -/

/-- The reference gadget: a bare measure-and-reset lowers to `EGate.mz` on wire 7. -/
theorem toEGate_mz_witness : toEGate [] [] (Circ.mz (.lit 7)) = EGate.mz 7 :=
  toEGate_mz [] [] (.lit 7)

/-- A two-gate program CONTAINING a measurement lowers componentwise — so the peephole is
recognised inside a larger circuit, not only as a whole program. -/
theorem toEGate_seq_witness :
    toEGate [] [] (Circ.seq (Circ.X (.lit 0)) (Circ.mz (.lit 1)))
      = EGate.seq (EGate.base (Gate.X 0)) (EGate.mz 1) := by
  rw [toEGate_seq [] [] _ _ (by rfl), toEGate_mz]
  rfl

theorem mzFragment_seq_witness :
    mzFragment (Circ.seq (Circ.X (.lit 0)) (Circ.mz (.lit 1))) = true := by decide

/-- **★ The fragment STRICTLY extends `CircGateBridge`'s.**  This program is inside `mzFragment`
and outside `classicalFree`, so it is reachable here and provably unreachable there. -/
theorem mzFragment_beyond_classicalFree :
    ∃ c : Circ, mzFragment c = true ∧ c.classicalFree = false :=
  ⟨Circ.seq (Circ.X (.lit 0)) (Circ.mz (.lit 1)), mzFragment_seq_witness, by decide⟩

/-- **The measurement is not a no-op**, and the two sides agree on it: wire 1 starts `true` and both
semantics end it at `false`. -/
theorem mz_action_witness :
    (Circ.denote [] [] (Circ.mz (.lit 1)) (fun _ => true, fun _ => false)).1 1 = false
      ∧ EGate.applyNat (toEGate [] [] (Circ.mz (.lit 1))) (fun _ => true) 1 = false
      ∧ (fun (_ : Nat) => true) 1 = true := by decide

/-- **Why the bridge is stated on `.1` alone.**  `Circ.mz` writes the pre-measurement value of the
measured wire into the classical register, and `EGate` has nothing to compare that against. -/
theorem denote_mz_dirties_classical :
    (Circ.denote [] [] (Circ.mz (.lit 1)) (fun _ => true, fun _ => false)).2 1 = true := by decide

/-- **★ `ctrlFree` is LOAD-BEARING, not bookkeeping.**  `toEGate` drops a `Circ.ctrl`'s control (it
has nowhere to put it), so with the control LOW the program does nothing while its image fires.
Concrete refutation, exactly parallel to `CircGateBridge.lo_normalisation_is_false`. -/
theorem ctrl_is_load_bearing :
    ∃ (c : Circ) (s : (Nat → Bool) × (Nat → Bool)),
      c.basisDefined = true ∧ mzOnly c = true ∧ c.ctrlFree = false ∧
        (Circ.denote [] [] c s).1 ≠ EGate.applyNat (toEGate [] [] c) s.1 := by
  refine ⟨Circ.ctrl (.lit 0) (Circ.X (.lit 1)), (fun _ => false, fun _ => false),
          rfl, rfl, rfl, ?_⟩
  intro h
  exact absurd (congrFun h 1) (by decide)

/-! ### §8b. The loop rule is not vacuous, and its `.call` side condition is real -/

/-- The accumulator `rec` the loop rule wants, for a two-iteration `X` sweep. -/
private def xRec (base : Nat) : Nat → EGate
  | 0     => EGate.base Gate.I
  | (n+1) => EGate.seq (xRec base n) (EGate.base (Gate.X (base + n)))

/-- **★ The loop rule fires on a real loop.**  `for k in [0,3): X (5+k)` lowers to the three-step
accumulator — a `∀`-shaped rule applied at a concrete instance, so the statement is checked to be
inhabited rather than merely well-formed. -/
theorem toEGate_forRange_fixed_witness :
    toEGate [] [] (Circ.forRange "k" (.lit 0) (.lit 3) (Circ.X (.add (.lit 5) (.var "k"))))
      = xRec 5 3 := by
  refine toEGate_forRange_fixed [] [] "k" (.lit 0) (.lit 3) _ (xRec 5)
      (fun k => EGate.base (Gate.X (5 + k))) rfl (fun _ => rfl) (fun k => ?_)
  -- ⚠ trap §8.4: the loop rule binds `k` to `lo.eval env aenv + k`, i.e. `0 + k`, which is NOT
  -- definitionally `k` (`Nat.add` recurses on its SECOND argument).  `rfl` alone fails here.
  show EGate.base (Gate.X (5 + (0 + k))) = EGate.base (Gate.X (5 + k))
  rw [Nat.zero_add]

/-- …and the accumulator is genuinely three distinct gates, not a collapsed identity.  (`EGate` has
no `DecidableEq`, so this is `noConfusion` rather than `decide`.) -/
theorem xRec_nondegenerate : xRec 5 3 ≠ EGate.base Gate.I := by
  show EGate.seq (xRec 5 2) (EGate.base (Gate.X (5 + 2))) ≠ _
  exact fun h => EGate.noConfusion h

/-- **★ The `.call` trap, exhibited.**  A loop whose body is an un-inlined `Circ.call` lowers to a
fold of `base I` — the loop rule is TRUE about it and says nothing.  This is why every fold-level
use must be paired with a `hasCall = false` obligation (plan §8.1).  Here the two-iteration loop
over an un-inlined call has the SAME action as `skip`. -/
theorem toEGate_forRange_call_is_identity (f : Nat → Bool) :
    EGate.applyNat
        (toEGate [] [] (Circ.forRange "k" (.lit 0) (.lit 2) (Circ.call "unaryQROMSeg" [] MapExpr.idM))) f
      = EGate.applyNat (toEGate [] [] Circ.skip) f := by
  rfl

/-- …and the loop it is a decoy for is NOT the identity, so the pairing obligation is load-bearing
rather than defensive. -/
theorem toEGate_forRange_X_is_not_identity :
    EGate.applyNat
        (toEGate [] [] (Circ.forRange "k" (.lit 0) (.lit 2) (Circ.X (.add (.lit 5) (.var "k")))))
        (fun _ => false) 5 = true := by decide

/-- **`basisDefined` is load-bearing.**  An un-inlined `call` is the identity under `denote` and
`base I` under `toEGate`, so the theorem would be about a silent no-op; but the surrounding program
is not, so the equation genuinely fails. -/
theorem basisDefined_is_load_bearing :
    ∃ (c : Circ) (s : (Nat → Bool) × (Nat → Bool)),
      c.basisDefined = false ∧
        (Circ.denote [] [] c s).1 = s.1 ∧ EGate.applyNat (toEGate [] [] c) s.1 = s.1 := by
  refine ⟨Circ.call "unaryQROMSeg" [] MapExpr.idM, (fun _ => false, fun _ => false), rfl, rfl, rfl⟩

/-! ### The peephole is EXACT — near-misses are refused

`mzOnly` accepts `measure q → c ; if c then X q` and nothing else.  Two near-misses that a looser
recogniser would have swallowed: -/

/-- A `cif` reading a DIFFERENT classical bit from the one just measured is refused — its qubit
action is not a register-only function. -/
theorem mzOnly_rejects_crossed_bit :
    mzOnly (Circ.seq (Circ.measure (.lit 0) (.lit 1)) (Circ.cif (.lit 2) (Circ.X (.lit 0))))
      = false := by decide

/-- The frozen layer's `Circ.mzRecord` (measure, COPY the outcome to a record wire, then reset) is
refused: it writes a second qubit inside the `cif`, so its action is not `EGate.mz`. -/
theorem mzOnly_rejects_mzRecord :
    mzOnly (Circ.mzRecord (.lit 0) (.lit 3)) = false := by decide

/-- But the general record-bit peephole IS accepted — `Circ.mz` is not the only member. -/
theorem mzOnly_accepts_general_record_bit :
    mzOnly (mzPeepOf (.lit 0) (.lit 1)) = true := mzOnly_mzPeepOf _ _

/-! ## §9. ★★★ The fragment REACHES the shipped GE2021 QROM reader

The witnesses in §8 are hand-built.  This section binds the predicate to the program the GE2021
chain actually runs: `ge2021FullShor → gModExpRwLoaded → … → gLaRunwayAt → unaryQROMSeg`, named
through the string `"unaryQROMSeg"` and the frozen gadget library `gidneyGadgets`, so it is the
program's own reader and not a copy of it.

Nothing here is a claim about what the reader COMPUTES — that is the transport, and it is not in
this file.  What is claimed is exactly the membership question this module exists to answer: the
measured gadget that `CircGateBridge` provably cannot reach IS inside this bridge's fragment, and so
its `Circ.denote` qubit action is an `EGate` action. -/

open FormalRV.Shor.Program.GidneyPrograms (arrs gidneyGadgets)

/-- The certificate's layout, matching `GE2021QROMCertificate.eSeg`: `d = 3` (eight addresses),
`W = 6`, segment-major `segLen = 3`, `segStride = 5`, `posStride = 1`. -/
def segEnv : VarEnv :=
  [("d",3),("W",6),("addrBase",10),("ancBase",13),("posBase",0),("posStride",1)
  ,("segLen",3),("segStride",5),("ctrl",20),("base",0),("tOff",0),("cb",30)]

/-- The SHIPPED reader, instantiated at fuel `6·d + 5 = 23`. -/
def segProg : Circ :=
  Circ.instantiate gidneyGadgets arrs 23 segEnv
    (.call "unaryQROMSeg"
      [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
       .var "segLen", .var "segStride", .var "ctrl", .var "base", .var "tOff", .var "cb"] MapExpr.idM)

/-- The paired fuel obligation.  Without it the residual `.call` would read as the IDENTITY under
both `Circ.denote` and `EGate.applyNat`, and every statement below would be about a no-op. -/
theorem segProg_hasCall : segProg.hasCall = false := by decide

/-- **★ The shipped reader is INSIDE the fragment.** -/
theorem segProg_mzFragment : mzFragment segProg = true := by decide

/-- **★ …and OUTSIDE `CircGateBridge`'s.**  `applyNat_eq_toGate` demands `classicalFree`, which this
program refutes, so the reversible bridge is provably closed to it.  These two lines together are
the reason this module exists. -/
theorem segProg_not_classicalFree : segProg.classicalFree = false := by decide

/-- **★★★ The payoff.**  The measured GE2021 QROM reader's qubit action, at every environment,
array environment and state, IS the action of a repo `EGate` — the IR in which
`MeasUncomputeAt.unaryQROMAt_selects_word` / `_frame` / `_anc_cleared` are proved.

This says nothing about WHICH `EGate` it is, nor what word it reads; that transport is the next
step and is not claimed here. -/
theorem segProg_bridged (env : VarEnv) (aenv : ArrEnv) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv segProg s).1 = EGate.applyNat (toEGate env aenv segProg) s.1 :=
  denote_eq_toEGate_of_mzFragment segProg segProg_mzFragment env aenv s

end FormalRV.Shor.ProgramAdapters.CircEGateBridge

-- Axiom-cleanliness gates.  Every theorem in this module, including the refutations: a `sorry` in a
-- "load-bearing" witness would be exactly the kind of thing that makes a scope note dishonest.
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mz_eq_mzPeepOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzPeep?_mzPeepOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzPeep?_eq_some
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzOnly_mzPeepOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_mzPeepOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzOnly_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_mzPeepOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_mzPeepOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.applyNat_foldl_eseq
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.applyNat_foldr_eseq
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_forRange_fixed
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_forRange_foldl_map
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_forRangeH_foldr_map
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_forRange_fixed_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.xRec_nondegenerate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_forRange_call_is_identity
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_forRange_X_is_not_identity
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_toEGate_of_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_eq_of_toEGate_eq
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_mz_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.toEGate_seq_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_seq_of
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_seq_false_of_right
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_seq_false_of_left
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.eflat_toEGate_seq_assoc
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_seq_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzFragment_beyond_classicalFree
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mz_action_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_mz_dirties_classical
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.ctrl_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.basisDefined_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzOnly_rejects_crossed_bit
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzOnly_rejects_mzRecord
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.mzOnly_accepts_general_record_bit
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.segProg_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.segProg_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.segProg_not_classicalFree
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateBridge.segProg_bridged
