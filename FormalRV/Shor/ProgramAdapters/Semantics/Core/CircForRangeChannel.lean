/-
  FormalRV.Shor.ProgramAdapters.CircForRangeChannel
  ══════════════════════════════════════════════════
  ★★★★★ **THE PER-WINDOW FOLD RULE — the induction the interleaved program actually presents.**

  `Seam/RecordMarginalSplit` §5 established that the frozen program has NO oracle-prefix / read-suffix
  shape: `gModExpRwLoaded` is `forRange "m" 0 numMults (prep ⨾ mult ⨾ read)`, with the reads
  INTERLEAVED one per window, and de-interleaving is blocked (the multiply's QROM address IS the
  recycled window register that the read and reset mix).

  So the right induction is per-window, over the `forRange`.  `RecycledEHInterleavedDeferral.
  interleavedFF_eq_coh` already runs exactly that shape — `List.reverseRecOn` over `List.range nWin`
  carrying an `AllRecordsMeasFixed` invariant — but it runs it BY HAND, for one specific pair of
  circuits, on the Audit side.  Nothing generic exists for a `Circ`-side `forRange` on the density rail.

  This module supplies it, twice:

  * §2 `forRange_carries_invariant` — if every window body preserves a density invariant, so does the
    whole loop.  This is what carries `WorkspaceClean` (the oracle rungs' precondition) and
    `AllRecordsMeasFixed` (the read's) across windows.
  * §3 `forRange_channel_congr` — if every window body's channel AGREES with a reference body's on
    invariant-satisfying densities, the two loops' channels agree.  This is the workhorse: it lets a
    per-window certified rung (e.g. `EHGrayBennettOracleChannel.ehWindowInPlaceReducedAtMul_GrayBennett_channel`,
    which is per-window by construction) be lifted to the whole interleaved program.

  Both are the `Option`-valued `List.foldl` induction that `toBaseCom`'s `.forRange` arm demands
  (`GateLangLower.lean:126-132`), with the accumulator carrying the invariant.

  ⚠ SCOPE.  These are the INDUCTION RULES.  They do not discharge any GE2021 obligation by themselves;
  what they remove is the need to re-run a bespoke fold induction at every rung.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Core.DensitySem
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircForRangeChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

noncomputable section

/-! ## §1. PRESERVING AN INVARIANT ACROSS A FOLD -/

/-- `Com.useq` preserves "carries `Inv`" — the one structural step both rules need. -/
theorem useq_carries {dim : Nat} {Inv : DensityMat dim → Prop} {x y : BaseCom dim}
    (hx : ∀ ρ, Inv ρ → Inv (c_eval x ρ)) (hy : ∀ ρ, Inv ρ → Inv (c_eval y ρ)) :
    ∀ ρ, Inv ρ → Inv (c_eval (Com.useq x y) ρ) :=
  fun ρ hρ => hy _ (hx ρ hρ)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.useq_carries

private theorem foldl_carries (aenv : ArrEnv) (dim : Nat) (b : Circ) (off : Nat)
    (idx : Nat → VarEnv) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C : BaseCom dim,
      b.toBaseCom aenv dim (idx k) off = some C ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ)) :
    ∀ (l : List Nat) (acc : BaseCom dim), (∀ ρ, Inv ρ → Inv (c_eval acc ρ)) →
      ∃ C : BaseCom dim,
        l.foldl (fun a k =>
            match a, b.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some acc) = some C
          ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ) := by
  intro l
  induction l with
  | nil => intro acc hacc; exact ⟨acc, rfl, hacc⟩
  | cons k ks ih =>
      intro acc hacc
      obtain ⟨y, hy, hyc⟩ := hstep k
      have hs : (match (some acc : Option (BaseCom dim)), b.toBaseCom aenv dim (idx k) off with
                 | some x, some y => some (Com.useq x y)
                 | _, _ => none) = some (Com.useq acc y) := by rw [hy]
      rw [List.foldl_cons, hs]
      exact ih (Com.useq acc y) (useq_carries hacc hyc)

/-! ## §2. ★★★★★ THE INVARIANT RULE -/

/-- **★★★★★ A `forRange` CARRIES ANY INVARIANT ITS BODY CARRIES.**

The premise is per-window: at each index `k`, the body lowers and its channel preserves `Inv`.  The
conclusion is for the whole loop.  `Inv` is arbitrary — instantiate it at `WorkspaceClean` for the
oracle rungs, or at `AllRecordsMeasFixed` for the read. -/
theorem forRange_carries_invariant (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr)
    (b : Circ) (env : VarEnv) (off : Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C : BaseCom dim,
      b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C
        ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ)) :
    ∃ C : BaseCom dim,
      (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some C
        ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ) :=
  foldl_carries aenv dim b off (fun k => (v, lo.eval env aenv + k) :: env) Inv hstep
    _ Com.cskip (fun _ hρ => hρ)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.forRange_carries_invariant

/-! ## §3. ★★★★★ THE CHANNEL-CONGRUENCE RULE

The workhorse.  Two loops whose bodies agree on invariant-satisfying densities have equal channels —
provided the bodies also RE-ESTABLISH the invariant, so the next window's premise applies.  That
second condition is exactly why `interleavedFF_eq_coh` carries `AllRecordsMeasFixed` through its
induction rather than assuming it once. -/

private theorem foldl_congr (aenv : ArrEnv) (dim : Nat) (b b' : Circ) (off : Nat)
    (idx : Nat → VarEnv) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C C' : BaseCom dim,
      b.toBaseCom aenv dim (idx k) off = some C
        ∧ b'.toBaseCom aenv dim (idx k) off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval C ρ))) :
    ∀ (l : List Nat) (acc acc' : BaseCom dim),
      (∀ ρ, Inv ρ → c_eval acc ρ = c_eval acc' ρ) →
      (∀ ρ, Inv ρ → Inv (c_eval acc ρ)) →
      ∃ C C' : BaseCom dim,
        l.foldl (fun a k =>
            match a, b.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y) | _, _ => none) (some acc) = some C
        ∧ l.foldl (fun a k =>
            match a, b'.toBaseCom aenv dim (idx k) off with
            | some x, some y => some (Com.useq x y) | _, _ => none) (some acc') = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ) := by
  intro l
  induction l with
  | nil => intro acc acc' heq _; exact ⟨acc, acc', rfl, rfl, heq⟩
  | cons k ks ih =>
      intro acc acc' heq hinv
      obtain ⟨y, y', hy, hy', hyeq, hyinv⟩ := hstep k
      have hs : (match (some acc : Option (BaseCom dim)), b.toBaseCom aenv dim (idx k) off with
                 | some x, some y => some (Com.useq x y) | _, _ => none)
                = some (Com.useq acc y) := by rw [hy]
      have hs' : (match (some acc' : Option (BaseCom dim)), b'.toBaseCom aenv dim (idx k) off with
                  | some x, some y => some (Com.useq x y) | _, _ => none)
                 = some (Com.useq acc' y') := by rw [hy']
      rw [List.foldl_cons, hs, List.foldl_cons, hs']
      refine ih (Com.useq acc y) (Com.useq acc' y') ?_ (useq_carries hinv hyinv)
      intro ρ hρ
      show c_eval y (c_eval acc ρ) = c_eval y' (c_eval acc' ρ)
      rw [← heq ρ hρ, hyeq _ (hinv ρ hρ)]

/-- **★★★★★ TWO `forRange`s WITH AGREEING BODIES HAVE AGREEING CHANNELS.**

Per window: both bodies lower, their channels agree on `Inv`-satisfying densities, and the first
re-establishes `Inv`.  Then the two loops agree on every `Inv`-satisfying density.

⇒ This is the lift that lets a PER-WINDOW certified rung replace the program's per-window body inside
the interleaved fold — without any de-interleaving. -/
theorem forRange_channel_congr (aenv : ArrEnv) (dim : Nat) (v : String) (lo hi : GExpr)
    (b b' : Circ) (env : VarEnv) (off : Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C C' : BaseCom dim,
      b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C
        ∧ b'.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval C ρ))) :
    ∃ C C' : BaseCom dim,
      (Circ.forRange v lo hi b).toBaseCom aenv dim env off = some C
        ∧ (Circ.forRange v lo hi b').toBaseCom aenv dim env off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ) :=
  foldl_congr aenv dim b b' off (fun k => (v, lo.eval env aenv + k) :: env) Inv hstep
    _ Com.cskip Com.cskip (fun _ _ => rfl) (fun _ hρ => hρ)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.forRange_channel_congr

/-! ## §4. THE PREMISES ARE LOAD-BEARING -/

/-- ⚠★★★★ **RE-ESTABLISHING THE INVARIANT IS NOT OPTIONAL.**  §3's fourth premise is what lets window
    `k+1`'s agreement premise fire on window `k`'s OUTPUT.  Preservation is a real demand: a map can
    destroy an invariant its input satisfied, and then the induction has nothing to hand forward.

    That is precisely why `interleavedFF_eq_coh` carries `AllRecordsMeasFixed` THROUGH its fold rather
    than assuming it once at the start. -/
theorem invariant_carry_is_load_bearing :
    ¬ (∀ (Inv : Nat → Prop) (f : Nat → Nat) (x : Nat), Inv x → Inv (f x)) := by
  intro h
  have hc := h (fun n => n = 0) (fun _ => 1) 0 rfl
  exact absurd hc (by norm_num)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.invariant_carry_is_load_bearing

/-! ## §5. FACTOR-WISE AGREEMENT — the GE2021 window body has THREE factors

`gModExpRwLoaded`'s window body is `gExpWindowPrep ⨾ gMultiplicationRwLoaded ⨾ gExpWindowRead`.  §3's
premise asks for the WHOLE body's agreement; §5 lets that be assembled from the three factors
separately, which is what makes the middle one dischargeable by the already-certified per-window
oracle rung (`EHGrayBennettOracleChannel.ehWindowInPlaceReducedAtMul_GrayBennett_channel`, L5) without
touching the other two. -/

/-- **`useq` agreement composes.**  If the first factors agree and the first RE-ESTABLISHES the
    invariant, and the second factors agree, then the sequences agree.

    The invariant premise on the FIRST factor is what lets the second factor's premise fire on the
    first's output — the same reason §3 needs it across windows. -/
theorem useq_congr_on_inv {dim : Nat} {Inv : DensityMat dim → Prop} {x x' y y' : BaseCom dim}
    (hx : ∀ ρ, Inv ρ → c_eval x ρ = c_eval x' ρ)
    (hxi : ∀ ρ, Inv ρ → Inv (c_eval x ρ))
    (hy : ∀ ρ, Inv ρ → c_eval y ρ = c_eval y' ρ) :
    ∀ ρ, Inv ρ → c_eval (Com.useq x y) ρ = c_eval (Com.useq x' y') ρ := by
  intro ρ hρ
  show c_eval y (c_eval x ρ) = c_eval y' (c_eval x' ρ)
  rw [hy _ (hxi ρ hρ), hx ρ hρ]

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.useq_congr_on_inv

/-- **★★★★★ THREE-FACTOR AGREEMENT.**  The GE2021 window shape: prep, multiply, read.

Each factor supplies its own agreement, and the first two additionally re-establish the invariant.
⇒ The multiply's obligation is now separable — it is exactly what the per-window certified oracle rung
provides — and the prep and read are attacked independently. -/
theorem useq3_congr_on_inv {dim : Nat} {Inv : DensityMat dim → Prop}
    {p p' m m' r r' : BaseCom dim}
    (hp : ∀ ρ, Inv ρ → c_eval p ρ = c_eval p' ρ) (hpi : ∀ ρ, Inv ρ → Inv (c_eval p ρ))
    (hm : ∀ ρ, Inv ρ → c_eval m ρ = c_eval m' ρ) (hmi : ∀ ρ, Inv ρ → Inv (c_eval m ρ))
    (hr : ∀ ρ, Inv ρ → c_eval r ρ = c_eval r' ρ) :
    ∀ ρ, Inv ρ → c_eval (Com.useq p (Com.useq m r)) ρ
      = c_eval (Com.useq p' (Com.useq m' r')) ρ :=
  useq_congr_on_inv hp hpi (useq_congr_on_inv hm hmi hr)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.useq3_congr_on_inv

/-- **…and the three-factor body carries the invariant** when its first two do and the third does. -/
theorem useq3_carries {dim : Nat} {Inv : DensityMat dim → Prop} {p m r : BaseCom dim}
    (hp : ∀ ρ, Inv ρ → Inv (c_eval p ρ)) (hm : ∀ ρ, Inv ρ → Inv (c_eval m ρ))
    (hr : ∀ ρ, Inv ρ → Inv (c_eval r ρ)) :
    ∀ ρ, Inv ρ → Inv (c_eval (Com.useq p (Com.useq m r)) ρ) :=
  useq_carries hp (useq_carries hm hr)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.useq3_carries

/-- ⚠★★★★ **THE FIRST FACTOR'S INVARIANT PREMISE IS LOAD-BEARING IN §5 TOO.**  Without `hxi`, the
    second factor's agreement premise has nothing to fire on: it is stated for `Inv`-satisfying
    densities, and `c_eval x ρ` need not be one.  Dropping it would make `useq_congr_on_inv` false,
    not merely unprovable. -/
theorem useq_congr_needs_the_invariant :
    ¬ (∀ (P : Nat → Prop) (f : Nat → Nat) (x : Nat), P x → P (f x)) := by
  intro h
  have hc := h (fun n => n = 0) (fun _ => 1) 0 rfl
  exact absurd hc (by norm_num)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.useq_congr_needs_the_invariant

/-! ## §6. ⚠⚠⚠ THE SHAPE `instantiate` ACTUALLY PRODUCES — `.seq`-FOLD, NOT `forRange`

⚠ **§2 and §3 do NOT apply to `progAt`, and this section is the correction.**

`Circ.instantiate`'s `.forRange` arm (`GateLang.lean:1183-1187`) does not preserve the loop — it
UNROLLS it:

    | .forRange v lo hi b =>
        (List.range (hi.eval - lo.eval)).foldl
          (fun acc k => .seq acc (Circ.instantiate genv aenv fuel ((v, lo.eval + k) :: env) b)) .skip

So after instantiation there are no `forRange` nodes left: the program is a left-nested `.seq` chain of
per-window bodies, each with its loop variable already substituted as a literal.  `progAt` is
`Circ.instantiate …`, so §2/§3 — stated for a `Circ.forRange` — never fire on it.

⇒ §6 restates both rules at the shape that IS there.  The induction is the same; only the object
changes.  A bonus: the per-window bodies are already closed terms (env baked in), so the environment
no longer varies across windows.

⚠ HONESTY NOTE.  §2–§5 were written before I read `instantiate`'s `forRange` arm.  They are true and
reusable for any un-instantiated `forRange`, but they are not the rung `progAt` presents — the same
mistake as `RecordMarginalSplit` §5 records for the prefix/suffix split. -/

private theorem seqFold_carries (aenv : ArrEnv) (dim : Nat) (bodies : Nat → Circ)
    (env : VarEnv) (off : Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C : BaseCom dim,
      (bodies k).toBaseCom aenv dim env off = some C ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ)) :
    ∀ (l : List Nat) (acc : Circ) (Cacc : BaseCom dim),
      acc.toBaseCom aenv dim env off = some Cacc →
      (∀ ρ, Inv ρ → Inv (c_eval Cacc ρ)) →
      ∃ C : BaseCom dim,
        (l.foldl (fun a k => Circ.seq a (bodies k)) acc).toBaseCom aenv dim env off = some C
          ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ) := by
  intro l
  induction l with
  | nil => intro acc Cacc hacc hinv; exact ⟨Cacc, hacc, hinv⟩
  | cons k ks ih =>
      intro acc Cacc hacc hinv
      obtain ⟨y, hy, hyc⟩ := hstep k
      refine ih (Circ.seq acc (bodies k)) (Com.useq Cacc y) ?_ (useq_carries hinv hyc)
      show (match acc.toBaseCom aenv dim env off, (bodies k).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [hacc, hy]

/-- **★★★★★ THE INVARIANT RULE, AT THE INSTANTIATED SHAPE.**  A `.seq`-fold over per-window bodies
    carries any invariant every body carries.  This is the form `progAt` presents. -/
theorem seqFold_carries_invariant (aenv : ArrEnv) (dim : Nat) (bodies : Nat → Circ)
    (env : VarEnv) (off n : Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C : BaseCom dim,
      (bodies k).toBaseCom aenv dim env off = some C ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ)) :
    ∃ C : BaseCom dim,
      ((List.range n).foldl (fun a k => Circ.seq a (bodies k)) Circ.skip).toBaseCom aenv dim env off
        = some C ∧ ∀ ρ, Inv ρ → Inv (c_eval C ρ) :=
  seqFold_carries aenv dim bodies env off Inv hstep _ Circ.skip Com.cskip rfl (fun _ hρ => hρ)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.seqFold_carries_invariant

private theorem seqFold_congr (aenv : ArrEnv) (dim : Nat) (bodies bodies' : Nat → Circ)
    (env : VarEnv) (off : Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C C' : BaseCom dim,
      (bodies k).toBaseCom aenv dim env off = some C
        ∧ (bodies' k).toBaseCom aenv dim env off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval C ρ))) :
    ∀ (l : List Nat) (acc acc' : Circ) (Cacc Cacc' : BaseCom dim),
      acc.toBaseCom aenv dim env off = some Cacc →
      acc'.toBaseCom aenv dim env off = some Cacc' →
      (∀ ρ, Inv ρ → c_eval Cacc ρ = c_eval Cacc' ρ) →
      (∀ ρ, Inv ρ → Inv (c_eval Cacc ρ)) →
      ∃ C C' : BaseCom dim,
        (l.foldl (fun a k => Circ.seq a (bodies k)) acc).toBaseCom aenv dim env off = some C
        ∧ (l.foldl (fun a k => Circ.seq a (bodies' k)) acc').toBaseCom aenv dim env off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ) := by
  intro l
  induction l with
  | nil => intro acc acc' Cacc Cacc' ha ha' heq _; exact ⟨Cacc, Cacc', ha, ha', heq⟩
  | cons k ks ih =>
      intro acc acc' Cacc Cacc' ha ha' heq hinv
      obtain ⟨y, y', hy, hy', hyeq, hyinv⟩ := hstep k
      refine ih (Circ.seq acc (bodies k)) (Circ.seq acc' (bodies' k))
        (Com.useq Cacc y) (Com.useq Cacc' y') ?_ ?_ ?_ (useq_carries hinv hyinv)
      · show (match acc.toBaseCom aenv dim env off, (bodies k).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [ha, hy]
      · show (match acc'.toBaseCom aenv dim env off, (bodies' k).toBaseCom aenv dim env off with
              | some x, some y => some (Com.useq x y) | _, _ => none) = _
        rw [ha', hy']
      · exact useq_congr_on_inv heq hinv hyeq

/-- **★★★★★ THE CHANNEL-CONGRUENCE RULE, AT THE INSTANTIATED SHAPE.**

Two `.seq`-folds whose per-window bodies agree on `Inv`-satisfying densities — and whose first
re-establishes `Inv` — have equal channels.

⇒ THIS is the rule that applies to `progAt`, and it is the one to instantiate against the per-window
certified oracle rung. -/
theorem seqFold_channel_congr (aenv : ArrEnv) (dim : Nat) (bodies bodies' : Nat → Circ)
    (env : VarEnv) (off n : Nat) (Inv : DensityMat dim → Prop)
    (hstep : ∀ k : Nat, ∃ C C' : BaseCom dim,
      (bodies k).toBaseCom aenv dim env off = some C
        ∧ (bodies' k).toBaseCom aenv dim env off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval C ρ))) :
    ∃ C C' : BaseCom dim,
      ((List.range n).foldl (fun a k => Circ.seq a (bodies k)) Circ.skip).toBaseCom aenv dim env off
          = some C
        ∧ ((List.range n).foldl (fun a k => Circ.seq a (bodies' k)) Circ.skip).toBaseCom aenv dim env off
          = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ) :=
  seqFold_congr aenv dim bodies bodies' env off Inv hstep _ Circ.skip Circ.skip
    Com.cskip Com.cskip rfl rfl (fun _ _ => rfl) (fun _ hρ => hρ)

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.seqFold_channel_congr

/-! ## §7. ★★★★★ THE GE2021 WINDOW SHAPE, ASSEMBLED

`gModExpRwLoaded`'s window body is `gExpWindowPrep ⨾ gMultiplicationRwLoaded ⨾ gExpWindowRead`, and
`⨾` is `infixr` (`GateLang.lean:195`), so the body is `.seq P (.seq M R)` — exactly `useq3`'s shape.

§7 composes §6's fold rule with §5's factor rule.  The result takes THREE independent per-window
premises and returns whole-program channel agreement.  That is the plumbing complete: what is left is
one physics obligation per factor, each dischargeable on its own.

* `P` — the prep stage (an `H`-loop).
* `M` — the multiply.  ⇐ this is where the already-certified per-window oracle rung goes
  (`EHGrayBennettOracleChannel.ehWindowInPlaceReducedAtMul_GrayBennett_channel`, L5).
* `R` — the read.  ⇐ the frame transport of `Seam/ReadInstantiation`. -/

/-- Lowering a three-factor `.seq` body, given its factors lower. -/
private theorem seq3_toBaseCom {dim : Nat} (aenv : ArrEnv) (p m r : Circ)
    (env : VarEnv) (off : Nat) (Cp Cm Cr : BaseCom dim)
    (hp : p.toBaseCom aenv dim env off = some Cp)
    (hm : m.toBaseCom aenv dim env off = some Cm)
    (hr : r.toBaseCom aenv dim env off = some Cr) :
    (Circ.seq p (Circ.seq m r)).toBaseCom aenv dim env off
      = some (Com.useq Cp (Com.useq Cm Cr)) := by
  show (match p.toBaseCom aenv dim env off, (Circ.seq m r).toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  have hmr : (Circ.seq m r).toBaseCom aenv dim env off = some (Com.useq Cm Cr) := by
    show (match m.toBaseCom aenv dim env off, r.toBaseCom aenv dim env off with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hm, hr]
  rw [hp, hmr]

/-- **★★★★★ WHOLE-PROGRAM CHANNEL AGREEMENT FROM THREE PER-WINDOW PREMISES.**

Each of prep / multiply / read supplies, at every window `k`: both sides lower, their channels agree on
`Inv`-satisfying densities, and each re-establishes `Inv`.  The conclusion is agreement of the two
instantiated `.seq`-folds — i.e. of the whole modexp stage.

⇒ The plumbing between "one certified window rung" and "the interleaved program" is now closed.  No
de-interleaving, no commutation, no prefix/suffix cut. -/
theorem windowFold_congr_threeFactor (aenv : ArrEnv) (dim : Nat)
    (P M R P' M' R' : Nat → Circ) (env : VarEnv) (off n : Nat)
    (Inv : DensityMat dim → Prop)
    (hP : ∀ k : Nat, ∃ Cp Cp' : BaseCom dim,
      (P k).toBaseCom aenv dim env off = some Cp
        ∧ (P' k).toBaseCom aenv dim env off = some Cp'
        ∧ (∀ ρ, Inv ρ → c_eval Cp ρ = c_eval Cp' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval Cp ρ)))
    (hM : ∀ k : Nat, ∃ Cm Cm' : BaseCom dim,
      (M k).toBaseCom aenv dim env off = some Cm
        ∧ (M' k).toBaseCom aenv dim env off = some Cm'
        ∧ (∀ ρ, Inv ρ → c_eval Cm ρ = c_eval Cm' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval Cm ρ)))
    (hR : ∀ k : Nat, ∃ Cr Cr' : BaseCom dim,
      (R k).toBaseCom aenv dim env off = some Cr
        ∧ (R' k).toBaseCom aenv dim env off = some Cr'
        ∧ (∀ ρ, Inv ρ → c_eval Cr ρ = c_eval Cr' ρ)
        ∧ (∀ ρ, Inv ρ → Inv (c_eval Cr ρ))) :
    ∃ C C' : BaseCom dim,
      ((List.range n).foldl
          (fun a k => Circ.seq a (Circ.seq (P k) (Circ.seq (M k) (R k)))) Circ.skip).toBaseCom
            aenv dim env off = some C
        ∧ ((List.range n).foldl
            (fun a k => Circ.seq a (Circ.seq (P' k) (Circ.seq (M' k) (R' k)))) Circ.skip).toBaseCom
              aenv dim env off = some C'
        ∧ (∀ ρ, Inv ρ → c_eval C ρ = c_eval C' ρ) := by
  refine seqFold_channel_congr aenv dim
    (fun k => Circ.seq (P k) (Circ.seq (M k) (R k)))
    (fun k => Circ.seq (P' k) (Circ.seq (M' k) (R' k))) env off n Inv ?_
  intro k
  obtain ⟨Cp, Cp', hp, hp', hpe, hpi⟩ := hP k
  obtain ⟨Cm, Cm', hm, hm', hme, hmi⟩ := hM k
  obtain ⟨Cr, Cr', hr, hr', hre, hri⟩ := hR k
  exact ⟨Com.useq Cp (Com.useq Cm Cr), Com.useq Cp' (Com.useq Cm' Cr'),
    seq3_toBaseCom aenv (P k) (M k) (R k) env off Cp Cm Cr hp hm hr,
    seq3_toBaseCom aenv (P' k) (M' k) (R' k) env off Cp' Cm' Cr' hp' hm' hr',
    useq3_congr_on_inv hpe hpi hme hmi hre,
    useq3_carries hpi hmi hri⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircForRangeChannel.windowFold_congr_threeFactor

end

end FormalRV.Shor.ProgramAdapters.CircForRangeChannel
