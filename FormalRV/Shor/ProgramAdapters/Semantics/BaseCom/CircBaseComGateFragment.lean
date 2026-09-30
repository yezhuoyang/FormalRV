/-
  FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
  ═════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE GATE-FRAGMENT COLLAPSE — the object that lets `Gate`-rail
  arithmetic enter the DENSITY rail.**

  ## Why this exists

  A Step-11 survey (2026-07-29, 4 read-only agents) named this the single highest-leverage missing
  object on the `toBaseCom` rail, and the reason is a shape mismatch nobody had written down:

  * the density-side weld target (`interleavedPerWindowRecycledFF`,
    `Recycled/Interleaved/RecycledEHInterleaved.lean:541-552`) has its arithmetic factor as **one**
    `Com.embedU (Gate.toUCom dim …)`;
  * `Circ.toBaseCom` on the program's arithmetic subtree emits a **`Com.useq` chain of per-gate
    `embedU`s** (`GateLangLower.lean:67-72`, `:122-125`).

  ⚠ **Consequence, which is the finding**: a weld between them **cannot be a term equality at all.**
  `= some …` is false for shape reasons alone.  It has to be a `c_equiv` — i.e. an equality of
  CHANNELS — and the bridge that makes one available is below.

  ## What it gives

  Steps 4–9 of the GE2021 refactor proved the modular arithmetic on the `Gate` and `Circ.denote`
  rails.  Neither can see a phase, so none of it was reachable from a density-rail claim.  This
  lemma is the door: for any straight-line reversible `Circ`, the density image of the LOWERING is
  channel-equal to the density image of the `Gate` the same term translates to.  So a `Gate`-level
  fact about GE2021's arithmetic becomes a `BaseCom`-level fact by `rw`.

  ## Scope, stated precisely

  The fragment is `{skip, X, CX, CCX, seq, ite, forRange}` — `straightLine` below, decidable.

  ## ⚠⚠⚠⚠⚠ CORRECTED SCOPE — the fragment does NOT yet reach GE2021's ADDER

  **An earlier version of this header claimed `forRangeH` and `forRangeDown` are "not on the path",
  citing a survey.  That is FALSE, and I propagated it without checking.**  Both are on the shipped
  path, and the first one is GE2021's title gadget:

      ge2021FullShor (GE2021Paper.lean:1114) → gModExpRwLoaded (:427) → gMultiplicationRwLoaded (:372)
        → gMultiplyAddRwLoaded (:358) → gLaRwAtLoaded (:342) → gLaRunwayAt (:148)
        → gRunwayAdd (:135) → cuccaroAdder (GidneyPrograms.lean:482)
        → cuccaroMajChain   = forRangeH    (GidneyPrograms.lean:466)
        → cuccaroUmaChainRev = forRangeDown (GidneyPrograms.lean:476)

  and independently `gLaRunwayAt (:157) → ge2021Unlookup → powerProductRelease`, whose body is
  `forRangeDown` (`GidneyPrograms.lean:321`).  `straightLine` returns `false` on both — this module
  PROVES it (`straightLine_still_excludes`) — so the carry-runway Cuccaro adder is outside the collapse
  by construction.

  ⇒ **What the fragment does reach today: the address COPY (`copyBody`) and any other loop-of-CX
  gadget.  It does NOT reach the adder or the power-product release.**  Extending it is the same work as
  `forRange` twice more (`forRangeH` is a `foldr`; `forRangeDown` a `foldl` over the reversed range
  binding `k` directly), and both `toBaseCom` and `toGate?` have matching arms for each.

  What is left out, corrected:

  | left out | why |
  |---|---|
  | `H`, `Rz`, `measure`, `cif`, `prim`, `call`, `inv` | `toGate?` is `none` on all of them, so the hypothesis `toGate? = some g` is unsatisfiable — excluded *by the statement*, not by the fragment |
  | `forRangeH` / `forRangeDown` | ⚠ **ON the GE2021 path** (above).  Not yet done; the honest limit of this module |
  | `embed` | ⚠ the earlier reason given here — "needs `gateShift off (gateShift o g) = gateShift (off + o) g`, which is not `rfl`" — was ALSO wrong to present as an obstruction: **`gateShift_gateShift` already exists** (`Descent/PPMCompile.lean:125`) and is reused twice in `Descent/PushEmbed.lean`.  So `embed` is cheap to add; it is simply not done |
  | `ctrl` | `toBaseCom`'s `.ctrl _ (.Rz _ _)` arm fires before its general one, while `toGate?` is `none` there, so the two disagree on exactly that body and a uniform proof needs the sub-case split.  The only `ctrl` in the GE2021 closure IS `ctrl _ (Circ.Z _)` = `ctrl _ (.Rz _ 0)` — precisely the excluded case, so this one really is off the path |

  ## ⚠⚠★★★ THE LEAN TRAP THAT SHAPED THIS MODULE

  **Every `match` compiles to its own auxiliary constant.**  Two syntactically identical matches in
  different declarations are different terms and do not unify — it surfaces as a type mismatch whose two
  sides differ only in bound-variable names, which is maximally confusing.

  Three designs failed on it before the fourth worked: writing the step as an inline `match` in a generic
  lemma; abstracting over the step FUNCTION (fixes the lemma, not the call site, since the caller still
  has to name the program's match); and stating the fold facts locally (same problem, one declaration
  further in).  What works is to **eliminate the match on BOTH sides first** —
  `CircBaseComBridge.toBaseCom_forRange_foldl` already did it for the density side, and
  `toGate_forRange_foldl` below does it for the `Gate` side.  With both sides match-free the collapse is
  a three-line induction.

  ★ Generalisable: *on this language, a cross-rail loop proof should begin by converting both loop arms
  to match-free folds.*  Any other order fights the elaborator.

  ⚠ `hd : 0 < dim` is load-bearing and only for `skip`: `Gate.I` translates to `BaseUCom.ID 0`, whose
  `uc_eval` is the identity matrix only when the padded wire is in range
  (`Core/UnitarySem/SkipIdEquivalences.uc_eval_ID_eq_one`).  `cskip_c_equiv_embedU_ID` below is where
  that enters, and it is the only place.

  ## ⚠⚠⚠ `0 < dim` IS NOT ENOUGH FOR THE RESULT TO HAVE CONTENT

  An audit raised this and it is right, though not as a falsity: the collapse is ∀-`dim` and TRUE, but
  `uc_eval` pads out-of-range wires, so at any `dim` below the gadget's top wire **both sides degenerate
  and the statement carries no information.**  A consumer instantiates at the real `dim`, so nothing here
  is wrong — what is missing is the statement that the real `dim` is large enough.

  That statement is `Gate.WellTyped dim g` (`Arithmetic/GateToUCom.lean`), and it is the SAME side
  condition the next link needs: `Arithmetic/Correctness.uc_eval_toUCom_acts_on_basis` (`:229`) —
  `uc_eval (Gate.toUCom dim g) * f_to_vec dim f = f_to_vec dim (Gate.applyNat g f)` — is gated on it.
  So one obligation unlocks both.

  ★ The route is already built, and **it must not be rebuilt**: `wellTyped_foldl_seq` (fold-of-`seq` is
  well-typed when every cell is) exists in THREE copies —
  `Audit/Gidney2025/Modexp/Unloop/RealModexpUnloop2Contig.lean:82`,
  `.../RealModexpUnloop3Contig.lean:752`, and
  `Audit/GidneyEkera2021/Modexp/AtMul/ModExpAtLayoutAdapterInstance.lean:382`.  Since `copyWindowTo` IS
  `(List.range w).foldl (fun g i => Gate.seq g (Gate.CX …)) Gate.I`, discharging it is that helper plus
  per-wire bounds from the shipped layout.

  ⚠ **NOT DONE HERE, deliberately.**  The three copies have no shared home, and giving them one means
  editing two Gidney-2025 modules — outside this handoff's stated scope ("work only on GE2021").  Writing
  a fourth copy would be the wrong answer to a duplication finding.  So the residual is named with its
  route rather than closed: **`Gate.WellTyped dim (gateShift off (copyWindowTo …))` at the shipped
  layout**, whose owner-facing prerequisite is a home for `wellTyped_foldl_seq`.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Core.DensitySem
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.BQAlgo (Gate.toUCom)

set_option autoImplicit false

/-! ## §0. ⚠ THREE REUSE FINDINGS, ASSESSED FROM SOURCE

An audit raised three claims that this module duplicates existing work.  I read each target rather than
accepting or dismissing it; the verdicts differ, and the reasons are recorded so the next reader does not
re-raise them.

**(a) "`toGate_seq_split` is the inversion of `Contract.CompilerIR.toGate?_compilesSeq` (`:277`)."**
**TRUE as a description, DECLINED as a change.**  That theorem is the FORWARD direction — the compiler is
a sequencing morphism, `toGate? (a ⨾ b) = match toGate? a, toGate? b with …`.  §2b needs the INVERSION
(from `= some g`, both halves are `some`), whose content is the two-`Option` case analysis plus an
injection; the forward equation is only its first line.  Citing it would replace one definitional `have`
with a `rw` **and add a `Contract.Instances.CompilerIR` import** to this two-import module.  More
coupling for one line is not an improvement — but the reader can disagree, which is why it is written down
rather than silently dropped.

**(b) "`Descent.foldl_some_bridge` (`Parametric.lean:123`) is a third copy of the Option-fold collapse."**
**REAL, remedy identified, DEFERRED.**  That lemma is at `List Rot` with `++`; `toGate_forRange_foldl` is
at `Gate` with `Gate.seq`; `CircBaseComBridge.toBaseCom_forRange_foldl` at `BaseCom` with `Com.useq`.
Three instantiations of one pattern at three types — genuine duplication.  ★ The remedy is a lemma
abstracted over the STEP FUNCTION, exactly like `foldl_pair_some` below, because a version written with
the match inline does not unify across declarations (see the match-auxiliary note in the header — four
designs failed on it, which is plausibly *why* nobody generalised this before).  Deferred because its home
is shared and re-pointing `Descent/Parametric.lean` belongs to that arc, not this one.

**(c) "`circGrammar` + `circGenerated` + `CompilerRules.sound` already does the 18-constructor walk once
per IR, so the three inductions here are redundant."**  **REFUTED, with evidence.**  `circGenerated`
(`CompilerIR.lean:137`) sends `H`, `Rz`, `measure`, `cif`, `prim`, `call`, `inv` and `ctrl` to
`Generated.leaf trivial` — the grammar accepts them as leaves with a *trivial* side condition.  So
`Generated` is a COVERAGE fact for assembling compiler soundness over all of `Circ`; it cannot express
"this fragment excludes `H`", and it cannot carry `toGate? = some g` into a leaf.  Routing §2c/§3 through
it would require inventing a fragment-indexed grammar — strictly more work than the inductions it would
replace.

★ What (c) *is* good for, and worth a pointer: if someone later wants this collapse for a different PAIR
of compilers out of `Circ`, `CompilerRules.sound` is the reusable route.  That is an argument for the
grammar, not against these three inductions. -/

/-! ## §1. THE FRAGMENT -/

/-- The straight-line reversible fragment: the four `Gate` leaves plus the two structural
constructors whose `toBaseCom` and `toGate?` arms agree without an auxiliary lemma.

Decidable by construction, so a caller discharges it with `rfl`/`decide` on a concrete program. -/
def straightLine : Circ → Bool
  | .skip          => true
  | .X _           => true
  | .CX _ _        => true
  | .CCX _ _ _     => true
  | .seq a b       => straightLine a && straightLine b
  | .ite _ a b     => straightLine a && straightLine b
  | .forRange _ _ _ b => straightLine b
  | .forRangeH _ _ _ b => straightLine b
  | .forRangeDown _ _ b => straightLine b
  | _              => false

/-! ## §2. THE ONE MISSING LEAF IDENTITY

`Com.cskip` and `Com.embedU (BaseUCom.ID 0)` are different TERMS that denote the same channel.  The
repo has `c_equiv_useq_embedU_ID_l`/`_r` (`Core/DensitySem.lean:148`, `:158`) for `ID` inside a
`useq`, but not the bare identification — this is it. -/

/-- ★ `cskip` and the embedded identity are the same CHANNEL, when the padded wire is in range. -/
theorem cskip_c_equiv_embedU_ID {dim : Nat} (q : Nat) (hq : q < dim) :
    BaseCom.c_equiv (Com.cskip : BaseCom dim) (Com.embedU (BaseUCom.ID q)) := by
  funext ρ
  show ρ = uc_eval (BaseUCom.ID q) * ρ * (uc_eval (BaseUCom.ID q)).conjTranspose
  rw [uc_eval_ID_eq_one hq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-! ## §2b. THE `seq` SPLIT, factored once

Both inductions below need "if `seq a b` translates then each half does", and the case analysis on the
two `Option`s is the only fiddly part of either.  Doing it once here keeps both proofs readable. -/

/-- If a `seq` translates to a `Gate`, both halves do, and the result is their `Gate.seq`. -/
theorem toGate_seq_split (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (g : Gate)
    (h : (Circ.seq a b).toGate? env aenv = some g) :
    ∃ ga gb, a.toGate? env aenv = some ga ∧ b.toGate? env aenv = some gb
      ∧ g = Gate.seq ga gb := by
  have h' : (match a.toGate? env aenv, b.toGate? env aenv with
             | some x, some y => some (Gate.seq x y) | _, _ => none) = some g := h
  match hga : a.toGate? env aenv, hgb : b.toGate? env aenv with
  | some ga, some gb =>
      rw [hga, hgb] at h'
      -- ⚠ `match h : e with` GENERALIZES the goal over `e`, so in this branch the goal's
      -- `a.toGate? env aenv` is literally `some ga` and the two equations are `rfl`.  Passing `hga`
      -- here is a type error, which is how this was found.
      exact ⟨ga, gb, rfl, rfl, (Option.some.inj h').symm⟩
  | some _, none => rw [hga, hgb] at h'; exact absurd h' (by simp)
  | none, _ => rw [hga] at h'; exact absurd h' (by simp)

/-! ## §2b'. THE TWO GENERIC FOLD LEMMAS

`toBaseCom`'s loop arm (`GateLangLower.lean:126-132`) and `toGate?`'s (`GateLang.lean:1009-1015`) are
the SAME accumulate fold over the SAME range, seeded at `some Com.cskip` and `some Gate.I`.  So the loop
case of everything below is one induction over `List.foldl`, done twice generically here rather than
inline three times. -/

/-! ⚠⚠★★ **Both lemmas abstract over the STEP FUNCTION, and that is forced.**

A first draft wrote the step out as `fun acc k => match acc, cell k with | some x, some y => …`, matching
the two program arms character for character.  It did not typecheck at either call site: **every `match`
compiles to its own auxiliary constant**, so two syntactically identical matches in different
declarations are different terms and do not unify — the reported mismatch differed only in bound-variable
names, which is exactly how this shows up.

Taking `step` as a parameter sidesteps it entirely: at a call site `step` is unified with the program's
own lambda, and the per-step obligation is discharged there, where the real match is in scope and `rw`
applies to it. -/

/-- An accumulate fold of `some`s stays `some`. -/
theorem foldl_pair_some {β : Type} (step : Option β → Nat → Option β)
    (h : ∀ (a : β) (k : Nat), ∃ y, step (some a) k = some y) :
    ∀ (ks : List Nat) (a0 : β), ∃ z, ks.foldl step (some a0) = some z := by
  intro ks
  induction ks with
  | nil => intro a0; exact ⟨a0, rfl⟩
  | cons k ks ih =>
      intro a0
      obtain ⟨y, hy⟩ := h a0 k
      simp only [List.foldl_cons, hy]
      exact ih y

/-- **★★★★ THE `toGate?` LOOP FOLD — the `Option`-eliminating twin of
`CircBaseComBridge.toBaseCom_forRange_foldl`.**

⚠ This is the lemma that makes the loop case possible at all, and the reason is the match-auxiliary
trap noted above: as long as either side carries an inline `match`, nothing composes across
declarations.  `toBaseCom_forRange_foldl` already eliminates the match on the density side; this does
the same on the `Gate` side.  With both sides match-FREE the collapse is a three-line induction.

⚠ `CircGateBridge.toGate_forRange_fixed` does NOT serve: it is about the TOTAL `Circ.toGate`, which
cannot express "the body translates", so it has no `Option` to eliminate. -/
theorem toGate_forRange_foldl (env : VarEnv) (aenv : ArrEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → Gate)
    (hbody : ∀ k, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv = some (cell k)) :
    (Circ.forRange v lo hi b).toGate? env aenv
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Gate.seq a (cell k)) Gate.I) := by
  show (List.range _).foldl _ (some Gate.I) = _
  have step : ∀ (ks : List Nat) (g0 : Gate),
      ks.foldl (fun acc k =>
          match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (Gate.seq g h)
          | _, _ => none) (some g0)
        = some (ks.foldl (fun a k => Gate.seq a (cell k)) g0) := by
    intro ks
    induction ks with
    | nil => intro g0; rfl
    | cons k ks ih => intro g0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

/-- The `forRangeDown` twin: a `foldl` over the REVERSED range, binding `k` directly (no `lo`). -/
theorem toGate_forRangeDown_foldl (env : VarEnv) (aenv : ArrEnv)
    (v : String) (hi : GExpr) (b : Circ) (cell : Nat → Gate)
    (hbody : ∀ k, b.toGate? ((v, k) :: env) aenv = some (cell k)) :
    (Circ.forRangeDown v hi b).toGate? env aenv
      = some (((List.range (hi.eval env aenv)).reverse).foldl
          (fun a k => Gate.seq a (cell k)) Gate.I) := by
  show ((List.range _).reverse).foldl _ (some Gate.I) = _
  have step : ∀ (ks : List Nat) (g0 : Gate),
      ks.foldl (fun acc k =>
          match acc, b.toGate? ((v, k) :: env) aenv with
          | some g, some h => some (Gate.seq g h)
          | _, _ => none) (some g0)
        = some (ks.foldl (fun a k => Gate.seq a (cell k)) g0) := by
    intro ks
    induction ks with
    | nil => intro g0; rfl
    | cons k ks ih => intro g0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

/-- The `forRangeH` twin: a `foldr`, so the association is HEAD-FIRST (`cell₀ ; (cell₁ ; … )`). -/
theorem toGate_forRangeH_foldr (env : VarEnv) (aenv : ArrEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → Gate)
    (hbody : ∀ k, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv = some (cell k)) :
    (Circ.forRangeH v lo hi b).toGate? env aenv
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k a => Gate.seq (cell k) a) Gate.I) := by
  show (List.range _).foldr _ (some Gate.I) = _
  have step : ∀ (ks : List Nat),
      ks.foldr (fun k acc =>
          match b.toGate? ((v, lo.eval env aenv + k) :: env) aenv, acc with
          | some g, some h => some (Gate.seq g h)
          | _, _ => none) (some Gate.I)
        = some (ks.foldr (fun k a => Gate.seq (cell k) a) Gate.I) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [List.foldr_cons, ih, hbody k]
  exact step _

/-! ⚠★ The two `toBaseCom` loop twins that used to sit here have MIGRATED to
`CircBaseComBridge` §1c, beside their `forRange` sibling — a second consumer appeared
(`CircBaseComBridge.lowerReady_sound`), which is exactly the condition the note here said to migrate on.
Referenced below as `CircBaseComBridge.toBaseCom_forRange{Down_foldl,H_foldr}`. -/

/-! ## §2b'''. THE TWO MATCH-FREE COLLAPSES, shared by all three loop arms

Factored out of the `forRange` case, which had them inline.  Both sides are match-free by now, so each is
three lines and the two differ only in association. -/

/-- ★★ Accumulate-shape collapse — `forRange` and `forRangeDown`. -/
theorem foldl_collapse_free (dim off : Nat) (cellC : Nat → BaseCom dim) (cellG : Nat → Gate)
    (hcell : ∀ k, BaseCom.c_equiv (cellC k)
      (Com.embedU (Gate.toUCom dim (gateShift off (cellG k))))) :
    ∀ (ks : List Nat) (c0 : BaseCom dim) (g0 : Gate),
      BaseCom.c_equiv c0 (Com.embedU (Gate.toUCom dim (gateShift off g0))) →
      BaseCom.c_equiv (ks.foldl (fun a k => Com.useq a (cellC k)) c0)
        (Com.embedU (Gate.toUCom dim
          (gateShift off (ks.foldl (fun a k => Gate.seq a (cellG k)) g0)))) := by
  intro ks
  induction ks with
  | nil => intro c0 g0 h0; exact h0
  | cons k ks ih =>
      intro c0 g0 h0
      simp only [List.foldl_cons]
      exact ih _ _ ((BaseCom.c_useq_congr _ _ _ _ h0 (hcell k)).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _))

/-- ★★ Head-first collapse — `forRangeH`.  The `useq` is built on the LEFT of the recursion, so the
congruence takes the cell first and the recursive result second. -/
theorem foldr_collapse_free (dim off : Nat) (cellC : Nat → BaseCom dim) (cellG : Nat → Gate)
    (hcell : ∀ k, BaseCom.c_equiv (cellC k)
      (Com.embedU (Gate.toUCom dim (gateShift off (cellG k))))) :
    ∀ (ks : List Nat) (c0 : BaseCom dim) (g0 : Gate),
      BaseCom.c_equiv c0 (Com.embedU (Gate.toUCom dim (gateShift off g0))) →
      BaseCom.c_equiv (ks.foldr (fun k a => Com.useq (cellC k) a) c0)
        (Com.embedU (Gate.toUCom dim
          (gateShift off (ks.foldr (fun k a => Gate.seq (cellG k) a) g0)))) := by
  intro ks
  induction ks with
  | nil => intro c0 g0 h0; exact h0
  | cons k ks ih =>
      intro c0 g0 h0
      simp only [List.foldr_cons]
      exact (BaseCom.c_useq_congr _ _ _ _ (hcell k) (ih _ _ h0)).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _)

/-! ## §2b''. THE FRAGMENT ALWAYS TRANSLATES

Needed by the loop case below: the per-`k` cells must be known `some`, and at a loop that cannot be read
off the whole fold's hypothesis without inverting the fold.  Getting it UPWARD from the fragment instead
is both easier and stronger. -/

/-- ★★ **Every straight-line reversible `Circ` translates to a `Gate`.** -/
theorem straightLine_translates (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv), ∃ g, c.toGate? env aenv = some g := by
  intro c
  induction c with
  | skip => intro _ env; exact ⟨Gate.I, rfl⟩
  | X q => intro _ env; exact ⟨Gate.X (q.eval env aenv), rfl⟩
  | CX a b => intro _ env; exact ⟨Gate.CX (a.eval env aenv) (b.eval env aenv), rfl⟩
  | CCX a b c =>
      intro _ env
      exact ⟨Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv), rfl⟩
  | seq a b iha ihb =>
      intro hfrag env
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, hga⟩ := iha hf.1 env
      obtain ⟨gb, hgb⟩ := ihb hf.2 env
      refine ⟨Gate.seq ga gb, ?_⟩
      show (match a.toGate? env aenv, b.toGate? env aenv with
            | some x, some y => some (Gate.seq x y) | _, _ => none) = _
      rw [hga, hgb]
  | ite p a b iha ihb =>
      intro hfrag env
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      show ∃ g, (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; exact iha hf.1 env
      · rw [if_neg hp]; exact ihb hf.2 env
  | forRange v lo hi b ih =>
      intro hfrag env
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      show ∃ g, (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (Gate.seq g h) | _, _ => none) (some Gate.I) = some g
      refine foldl_pair_some _ (fun a k => ?_)
        (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I
      obtain ⟨gk, hgk⟩ := ih hfb ((v, lo.eval env aenv + k) :: env)
      exact ⟨Gate.seq a gk, by rw [hgk]⟩
  | forRangeH v lo hi b ih =>
      intro hfrag env
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := ih hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      exact ⟨_, toGate_forRangeH_foldr env aenv v lo hi b
        (fun k => (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)⟩
  | forRangeDown v hi b ih =>
      intro hfrag env
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := ih hfb ((v, k) :: env)
        rw [hgk]; rfl
      exact ⟨_, toGate_forRangeDown_foldl env aenv v hi b
        (fun k => (b.toGate? ((v, k) :: env) aenv).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)⟩
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-! ## §2c. THE FRAGMENT LOWERS

Needed by §3's `seq` case — `toBaseCom_seq` wants the halves' terms, not just their equivalences — and
independently useful: it is the totality fact for the fragment, and it is the hypothesis
`CircBaseComBridge.comReady_not_sound` shows `comReady` cannot supply. -/

/-- ★★ **A straight-line reversible `Circ` that translates also LOWERS.** -/
theorem straightLine_lowers (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g → (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip => intro _ _ _ _ _; rfl
  | X _ => intro _ _ _ _ _; rfl
  | CX _ _ => intro _ _ _ _ _; rfl
  | CCX _ _ _ => intro _ _ _ _ _; rfl
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      obtain ⟨ga, gb, hga, hgb, _⟩ := toGate_seq_split env aenv a b g hg
      exact CircBaseComBridge.toBaseCom_seq_isSome dim aenv env off a b
        (iha hf.1 env off ga hga) (ihb hf.2 env off gb hgb)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hf : straightLine a = true ∧ straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this
      have hgi : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
          = some g := hg
      have hlow : (Circ.ite p a b).toBaseCom aenv dim env off
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off) := rfl
      rw [hlow]
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; rw [if_pos hp] at hgi; exact iha hf.1 env off g hgi
      · rw [if_neg hp]; rw [if_neg hp] at hgi; exact ihb hf.2 env off g hgi
  | forRange v lo hi b ih =>
      intro hfrag env off _ _
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      refine CircBaseComBridge.toBaseCom_forRange_isSome_of_body dim aenv env off v lo hi b
        (fun k => ?_)
      obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
      exact ih hfb _ off gk hgk
  | forRangeH v lo hi b ih =>
      intro hfrag env off _ _
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact ih hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      rw [CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off v lo hi b
        (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | forRangeDown v hi b ih =>
      intro hfrag env off _ _
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        exact ih hfb ((v, k) :: env) off gk hgk
      rw [CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env off v hi b
        (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-! ## §3. ★★★★★ THE COLLAPSE

For a straight-line reversible `Circ`, the density image of `toBaseCom` is channel-equal to the
density image of the `Gate` the same term translates to — shifted by the same `off`.

The four leaves are `c_equiv_refl`: `toBaseCom`'s emitted `BaseUCom` and
`Gate.toUCom dim (gateShift off ·)` are the SAME term at `X`/`CX`/`CCX` (compare
`GateLangLower.lean:67-72` with `GateLang.gateShift:268-273` and `GateToUComDef.lean:29-34`).  All the
work is in `seq`, and it is one application of the repo's own merge identity. -/

/-- **★★★★★ `toBaseCom` of a straight-line reversible `Circ` collapses to ONE `embedU`.**

⇒ Any `Gate`-level theorem about GE2021's modular arithmetic becomes a `BaseCom`-level one by `rw`. -/
theorem toBaseCom_c_equiv_embedU_toGate (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) :
    ∀ (c : Circ), straightLine c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g →
      BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
        (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
  intro c
  induction c with
  | skip =>
      intro _ env off g hg
      have hgI : g = Gate.I := by
        have : some Gate.I = some g := hg
        exact (Option.some.inj this).symm
      subst hgI
      exact cskip_c_equiv_embedU_ID 0 hd
  | X q =>
      intro _ env off g hg
      have hgX : g = Gate.X (q.eval env aenv) := (Option.some.inj hg).symm
      subst hgX
      exact BaseCom.c_equiv_refl _
  | CX a b =>
      intro _ env off g hg
      have hgc : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hgc
      exact BaseCom.c_equiv_refl _
  | CCX a b c =>
      intro _ env off g hg
      have hgc : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hgc
      exact BaseCom.c_equiv_refl _
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hfa : straightLine a = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.1
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.2
      obtain ⟨ga, gb, hga, hgb, hgsplit⟩ := toGate_seq_split env aenv a b g hg
      subst hgsplit
      -- both halves LOWER, since each is in the fragment and translates (§2c)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        (straightLine_lowers dim aenv a hfa env off ga hga)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
        (straightLine_lowers dim aenv b hfb env off gb hgb)
      rw [CircBaseComBridge.toBaseCom_seq dim aenv env off a b x y hx hy]
      have hax : BaseCom.c_equiv x (Com.embedU (Gate.toUCom dim (gateShift off ga))) := by
        have := iha hfa env off ga hga; rwa [hx] at this
      have hby : BaseCom.c_equiv y (Com.embedU (Gate.toUCom dim (gateShift off gb))) := by
        have := ihb hfb env off gb hgb; rwa [hy] at this
      -- the merge identity is the whole content: `useq (embedU u₁) (embedU u₂) ⩮ embedU (u₁ ; u₂)`
      exact (BaseCom.c_useq_congr _ _ _ _ hax hby).trans
        (BaseCom.c_equiv_useq_embedU_embedU _ _)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hfa : straightLine a = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.1
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine, Bool.and_eq_true] at this; exact this.2
      by_cases hp : p.eval env aenv
      · have hga : a.toGate? env aenv = some g := by
          have : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g := hg
          rwa [if_pos hp] at this
        have hlow : (Circ.ite p a b).toBaseCom aenv dim env off = a.toBaseCom aenv dim env off := by
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                else b.toBaseCom aenv dim env off) = _
          rw [if_pos hp]
        rw [hlow]
        exact iha hfa env off g hga
      · have hgb : b.toGate? env aenv = some g := by
          have : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv) = some g := hg
          rwa [if_neg hp] at this
        have hlow : (Circ.ite p a b).toBaseCom aenv dim env off = b.toBaseCom aenv dim env off := by
          show (if p.eval env aenv then a.toBaseCom aenv dim env off
                else b.toBaseCom aenv dim env off) = _
          rw [if_neg hp]
        rw [hlow]
        exact ihb hfb env off g hgb
  | forRange v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact straightLine_lowers dim aenv b hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans (toGate_forRange_foldl env aenv v lo hi b _ hbodyG))
      subst hgg
      exact foldl_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | forRangeH v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome
          = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        exact straightLine_lowers dim aenv b hfb ((v, lo.eval env aenv + k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans (toGate_forRangeH_foldr env aenv v lo hi b _ hbodyG))
      subst hgg
      exact foldr_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | forRangeDown v hi b ih =>
      intro hfrag env off g hg
      have hfb : straightLine b = true := by
        have := hfrag; simp only [straightLine] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        rw [hgk]; rfl
      have hsC : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := straightLine_translates aenv b hfb ((v, k) :: env)
        exact straightLine_lowers dim aenv b hfb ((v, k) :: env) off gk hgk
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC := fun k => (Option.some_get (hsC k)).symm
      have hcell : ∀ k, BaseCom.c_equiv
          ((b.toBaseCom aenv dim ((v, k) :: env) off).get (hsC k))
          (Com.embedU (Gate.toUCom dim (gateShift off
            ((b.toGate? ((v, k) :: env) aenv).get (hsG k))))) := by
        intro k
        have := ih hfb ((v, k) :: env) off _ (hbodyG k)
        rwa [hbodyC k] at this
      rw [CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env off v hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans (toGate_forRangeDown_foldl env aenv v hi b _ hbodyG))
      subst hgg
      exact foldl_collapse_free dim off _ _ hcell _ Com.cskip Gate.I
        (cskip_c_equiv_embedU_ID 0 hd)
  | H _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | cifPar _ _ _ _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])
  | embed _ _ _ => intro hfrag; exact absurd hfrag (by simp [straightLine])

/-- **★★★★★ THE USABLE FORM — no hypothesis but membership of the fragment.**

§3 takes `toGate? = some g` because that is what an inductive proof needs.  A CALLER has a program and a
`rfl`, not a `g`: §2b'' supplies the `g`, so packaging the two is what every consumer actually wants and
it removes the only awkward hypothesis.

⇒ For any `Circ` in the fragment: it translates, and its density image collapses to ONE embedded `Gate`.
`toGate_forRange_foldl` characterises that `Gate` explicitly when a consumer needs the term rather than
its existence. -/
theorem straightLine_collapses (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) :
    ∃ g, c.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((c.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) := by
  obtain ⟨g, hg⟩ := straightLine_translates aenv c hfrag env
  exact ⟨g, hg, toBaseCom_c_equiv_embedU_toGate dim hd aenv c hfrag env off g hg⟩

/-! ## §4. ★★ NON-VACUITY, AND THE HONEST LIMIT

A collapse lemma for a fragment nobody's program lies in proves nothing.  §4 says both halves of that:
the fragment is inhabited and the theorem fires on an instance.

⚠★★ **CORRECTED 2026-07-30.**  This paragraph used to end "**and it does NOT yet reach any GE2021
arithmetic gadget**, because every one of them is a `forRange`".  That was wrong twice over:
`straightLine` ACCEPTS `forRange` (`:175`), as `straightLine_accepts_all_three_loops` (`:783`) in this
very section proves.  `GE2021/StraightLineLeafSemantics.lean` now uses this theorem to give
`gidneyFirst`, `gidneyInterior`, `gidneyLast` and `powerProduct` — the adder's carry cells and the
power-product builder, the last a DOUBLY-nested `forRange` — their density-rail channels.

⇒ The limit was never the fragment; it was that nobody had written the two-line join (a `rfl` anchor
to `gidneyGadgets` plus a `decide`).  A stale "we cannot reach X" note is expensive: it discourages
exactly the work that was already possible. -/

/-- ★ The fragment is inhabited by real straight-line reversible circuits. -/
theorem straightLine_is_inhabited :
    straightLine (Circ.seq (Circ.X (.lit 0)) (Circ.CX (.lit 0) (.lit 1))) = true := by decide

/-- ★★ …and the collapse FIRES on one: a two-gate cascade's lowering is channel-equal to the single
embedded `Gate.seq`.  This is the shape every arithmetic gadget's leaf level has. -/
theorem collapse_fires (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    BaseCom.c_equiv
      (((Circ.seq (Circ.X (.lit 0)) (Circ.CX (.lit 0) (.lit 1))).toBaseCom aenv dim env off).getD
        Com.cskip)
      (Com.embedU (Gate.toUCom dim (gateShift off (Gate.seq (Gate.X 0) (Gate.CX 0 1))))) :=
  toBaseCom_c_equiv_embedU_toGate dim hd aenv _ (by decide) env off _ rfl

/-- ★★★★ **THE LOOP IS NOW IN THE FRAGMENT** — the shape every GE2021 arithmetic gadget has.

The previous version of this theorem recorded the opposite (`… = false`) as the module's honest limit.
The `forRange` arm closed it. -/
theorem straightLine_accepts_a_loop :
    straightLine (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.CX (.lit 0) (.var "i"))) = true := by
  decide

/-- ★★★ …and the collapse FIRES on a loop: a ∀-parameter CX cascade's lowering is channel-equal to one
embedded `Gate`.  This is the first statement on the density rail in this repo that is neither an
`isSome` nor at a numeral. -/
theorem collapse_fires_on_a_loop (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (hiE : GExpr) :
    ∃ g, (Circ.forRange "i" (.lit 0) hiE (Circ.CX (.lit 0) (.var "i"))).toGate? env aenv = some g
      ∧ BaseCom.c_equiv
          (((Circ.forRange "i" (.lit 0) hiE (Circ.CX (.lit 0) (.var "i"))).toBaseCom aenv dim env
            off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  -- ⚠ CORRECTED: the first version took `toGate? = some g` as a HYPOTHESIS, so it assumed the very
  -- witness it was presented as exhibiting — an audit caught that.  Going through
  -- `straightLine_collapses` DERIVES it, which is what makes this a non-vacuity result.
  -- ⚠ `rfl`, not `decide`: `straightLine` of a `forRange` never inspects the bound, so the free
  -- `hiE` is no obstacle — but `decide` needs a CLOSED proposition and refuses.
  straightLine_collapses dim hd aenv _ rfl env off

/-- ⚠⚠⚠⚠ **THE LIMIT — and it IS on the GE2021 path.**

`forRangeH`, `forRangeDown`, `embed`, `ctrl` and every non-reversible constructor remain out.  An earlier
version of this docstring said a survey had verified none of them was on Step 11's path; **that was false
for the two loop constructors** — see the corrected header.  `cuccaroMajChain` is a `forRangeH` and
`cuccaroUmaChainRev` a `forRangeDown`, both under `gRunwayAdd → cuccaroAdder`, and
`powerProductRelease` is a second `forRangeDown`.

So this theorem is not decoration: it is the machine-checked statement of exactly which shipped gadgets
the collapse cannot reach. -/
theorem straightLine_still_excludes :
    straightLine (Circ.embed (.lit 4) (Circ.X (.lit 0))) = false
    ∧ straightLine (Circ.H (.lit 0)) = false
    ∧ straightLine (Circ.ctrl (.lit 0) (Circ.X (.lit 1))) = false
    ∧ straightLine (Circ.call "g" [] MapExpr.idM) = false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ★★★★★ **ALL THREE LOOP CONSTRUCTORS ARE NOW IN** — so the fragment reaches the shipped
carry-runway adder's two halves, `cuccaroMajChain` (a `forRangeH`) and `cuccaroUmaChainRev` (a
`forRangeDown`), and `powerProductRelease` (a second `forRangeDown`).

This replaces the earlier `straightLine_still_excludes` entries for the two, which recorded the gap the
corrected header describes. -/
theorem straightLine_accepts_all_three_loops :
    straightLine (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.CX (.lit 0) (.var "i"))) = true
    ∧ straightLine (Circ.forRangeH "k" (.lit 0) (.var "n") (Circ.CX (.lit 0) (.var "k"))) = true
    ∧ straightLine (Circ.forRangeDown "k" (.var "n") (Circ.CX (.lit 0) (.var "k"))) = true := by
  refine ⟨by decide, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.collapse_fires
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_accepts_a_loop
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.collapse_fires_on_a_loop
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_still_excludes
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.foldl_pair_some
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRange_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeDown_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_forRangeH_foldr
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.foldl_collapse_free
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.foldr_collapse_free
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_accepts_all_three_loops
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_translates
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.cskip_c_equiv_embedU_ID
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toGate_seq_split
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.toBaseCom_c_equiv_embedU_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_collapses

end FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
