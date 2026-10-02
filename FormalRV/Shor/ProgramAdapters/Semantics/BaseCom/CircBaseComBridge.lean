/-
  FormalRV.Shor.ProgramAdapters.CircBaseComBridge
  ──────────────────────────────────────────────
  The `Circ` → `BaseCom` lowering, with THEOREMS.

  `GateLangLower.lean` defines `Circ.comReady`, `Circ.toBaseCom` and `Circ.toBaseCom!` and contains
  **zero theorems**; repo-wide, `SemiClassicalWeld.lean` was its only consumer.  This module is the
  first proof-level statement about that lowering, and it exists because the lowering had a silent
  soundness hole.

  ## Why this is not in `GateLangLower.lean`

  That module is in the FROZEN program layer (`check_layering` R8: the frozen layer may import only
  itself, `Core/*` and Mathlib) and has a **4-module import closure**.  `#verify_clean` lives in
  `FormalRV.Verifier.ProofGate`, which is neither.  Gating from outside is the same choice
  `FormalRV/Contract/README.md` records for the obligation layer.

  ## ★★★ THE DEFECT THIS MODULE PINS

  `Circ.toBaseCom!` is `(… ).getD Com.cskip` (`GateLangLower.lean:127`) — a lowering that FAILS
  becomes the IDENTITY, silently.  `Circ.comReady` is the intended totality guard, but its `.ctrl`
  arm is `b.comReady`, which for `b = .Rz _ _` falls through to `| _ => true`.  Meanwhile the
  general `.ctrl` arm of `toBaseCom` routes the body through `toGate?`, which is `none` on `.Rz`
  (`GateLang.lean:984`) because `Gate` is `{I,X,CX,CCX,seq}` with no Z.

  Since `Circ.CZ a b = .ctrl a (.Rz b 0)`, that made **every controlled phase in the language lower
  to `none`** while `comReady` reported `true` — so a weld written through `toBaseCom!` over any
  program containing a `CZ` was a true theorem about `Com.cskip`.  That is the paper's own
  `maskedPhaseFlips` (`GidneyPrograms.lean:298`) and hence `phaseupPP`.  Same class as the recorded
  "loop4 is an identity" defect.

  `§1` proves the repair.  `§2` proves, in the kernel, that `comReady` is STILL not a sound totality
  guard for other bodies — recorded as a theorem rather than a comment, because a comment is what
  let this survive in the first place.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

set_option autoImplicit false

/-! ## §1. Controlled phase now lowers — and to the RIGHT operator

The emitted term is definitionally `FormalRV.Framework.BaseUCom.controlled_Rz` at the same
arguments (`QPE/QPE.lean:50`), which is what connects this to the proved controlled-phase theory.
That link is `rfl`, but it cannot be *stated* here: `QPE` is outside this module's import closure by
design.  It is stated wherever both are visible. -/

/-- **★ `CZ` lowers.**  Before the `.ctrl (.Rz)` arm this was `none`. -/
theorem cz_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : GExpr) :
    ((Circ.CZ a b).toBaseCom aenv dim env off).isSome = true := rfl

/-- **★ `cphase` lowers**, at every angle index. -/
theorem cphase_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b k : GExpr) :
    ((Circ.cphase a b k).toBaseCom aenv dim env off).isSome = true := rfl

/-- **★ The explicit lowered operator** — the standard 5-gate controlled-`Rz` decomposition, at the
language's own angle convention `-π/2^k`.  Stated so a consumer can `rw` rather than `unfold`. -/
theorem cphase_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b k : GExpr) :
    (Circ.cphase a b k).toBaseCom aenv dim env off
      = some (Com.embedU
          (let lam : ℝ := -(Real.pi / (2 : ℝ) ^ (k.eval env aenv))
           let cq := off + a.eval env aenv
           let ct := off + b.eval env aenv
           UCom.seq (BaseUCom.Rz (lam / 2) cq)
             (UCom.seq (BaseUCom.CNOT cq ct)
               (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
                 (UCom.seq (BaseUCom.CNOT cq ct)
                   (BaseUCom.Rz (lam / 2) ct)))))) := rfl

/-- `Circ.Z` is `Rz _ 0`, which already had an arm; recorded so the `Z`/`CZ` pair is covered. -/
theorem z_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    ((Circ.Z q).toBaseCom aenv dim env off).isSome = true := rfl

/-! ### `cphaseC` — the CLASSICALLY-controlled phase

⚠ Not to be confused with `cphase` above.  `Circ.cphase a b k = .ctrl a (.Rz b k)` is a COHERENT
two-qubit gate; `Circ.cphaseC c b k = .cif c (.Rz b k)` (`GateLang.lean:206`) is a genuine
measure-and-feed-forward — the classical bit `c` is READ and the rotation is applied only on
outcome 1.  They lower to different things (`embedU` of a 5-gate decomposition vs a two-branch
`Com.meas`), and the semi-classical QFT arm of the GE2021 program is built from the SECOND.

The lowered term below is **definitionally** `QFT.SemiClassical.SemiClassicalQFT.scCPhase`
(`SemiClassicalQFT.lean:49`) at `ctrl := c`, `tgt := off + b`, `θ := -(π/2^k)` — the object
the repo's whole deferred-measurement theory is stated about.  That identification is `rfl` and is
made in `CircRecordChannel.lean`, which already carries the heavy closure; here the term is written
out in raw `Com` constructors so THIS module keeps its two-import closure.

⚠⚠ **RESTATED 2026-08-17 — the guard index is `c`, NOT `off + c`.**  The `.cif` arm of
`Circ.toBaseCom` used to emit `Com.meas (off + c.eval env aenv) …`, re-MEASURING the source qubit,
because `.measure q c` discarded its record index `c` and the outcome only survived on the wire it
came from.  The arm now reads a REAL record slot, and record slots are not shifted by `off` — the
reference semantics `Circ.runAt` never shifted them either (`rd s.c (c.eval env aenv)` against
`rd s.q (off + …)`).  So the CLAIM changed: what was `off + c` is now `c`.  At `off = 0` — where
every existing consumer sits — the two agree, which is why nothing downstream moves. -/

/-- **★ The classically-controlled phase lowers**, at every angle index. -/
theorem cphaseC_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) :
    ((Circ.cphaseC c b k).toBaseCom aenv dim env off).isSome = true := rfl

/-- **★ The explicit lowered channel** — a two-branch measurement on the RECORD SLOT `c`, with
`Rz (-(π/2^k))` fed forward on the `|1⟩` branch and nothing on the `|0⟩` branch.

⚠ CLAIM CHANGED (see the note above): the measured index is `c.eval env aenv`, where it used to be
`off + c.eval env aenv`.  The TARGET is still offset-shifted — it is a qubit. -/
theorem cphaseC_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) :
    (Circ.cphaseC c b k).toBaseCom aenv dim env off
      = some (Com.meas (c.eval env aenv)
          (Com.embedU
            (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) (off + b.eval env aenv)))
          Com.cskip) := rfl

/-! ## §1b. ★★★ THE RECORDING CONSTRUCTORS LOWER — the hinge for the measured/feed-forward transplant

`Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))`
(`GateLang.lean:504`) is the constructor a previous audit called "outside every bridge, therefore
without semantics".  That conflated two things.  It IS outside `toEGate`'s fragment — necessarily,
since `EGate.mz` DISCARDS the bit it measures and `Gate` has no classical register.  But it lowers
here without trouble, because `BaseCom` has a real `Com.meas` with two branches.

⚠⚠⚠ **RESTATED 2026-08-17 — AND WHAT `mzRecord` LOWERS TO IS NO LONGER THE SHAPE THE PROSE BELOW
NAMED.**  The `.measure q c` arm used to DISCARD `c` and emit `Com.meas (off+q) cskip cskip`, a bare
collapse; `mzRecord` then recovered the bit by RE-measuring `q` under the `cif` and copying it out
with `CX q rec`.  The arm now WRITES the outcome: `Com.meas (off+q) (embedU (X c)) cskip`.  So
`mzRecord`'s first arm — whose record index is `q` ITSELF, the alias `Circ.classicalOK` used to
demand — emits `X` ON THE MEASURED QUBIT.  The equation below states exactly that, and it is what
the emitted term is; I am not weakening it to hide the shape.

★ **The old claim's citation is now FALSE and is withdrawn.**  This block used to assert the RHS was
"definitionally `recordResetBody (off+q) (off+rec)`" (`RecycledQFT/Support/RecycledOutcomeRecord.lean:80`),
with the ~27 gated theorems there — `recordMeas_ctrl_reset`, `cnot_records_bit`,
`record_reset_factorization`, `recycledIterMeasRec_factorization` — stated about that shape.  The
outer measurement is no longer `Com.meas _ cskip cskip`, so that `rfl` does not hold any more and the
identification is NOT re-asserted here.  Whether those theorems still apply is a question for the
module that carries that 284-module closure, not for this one.

★★★ **`Circ.mzInto` is the constructor that now does the job**, and its lowering (below) IS the
clean two-slot shape: measure the qubit and write the outcome to the record slot, then feed the
record back to reset the qubit.  It needs no `CX` copy, because the record write is no longer a
no-op.  New consumers should reach for `mzInto`, not `mzRecord`. -/

/-- **★★★ The measured-and-recorded reset lowers to a genuine two-branch channel.**

⚠ CLAIM CHANGED, twice over, and both changes are forced by the new `measure`/`cif` arms:
  * the OUTER measurement's `|1⟩` branch is no longer `Com.cskip` — it is `embedU (X q)`, the record
    write, and `mzRecord`'s record slot IS `q` (it measures `q` into itself);
  * the INNER `cif`'s guard index is `q.eval env aenv`, not `off + q.eval env aenv` — record slots
    are not offset-shifted, matching `Circ.runAt`'s `rd s.c`.
Note the two indices in the `Com.meas` heads therefore DIFFER at `off ≠ 0`: the outer one is a qubit
(`off + q`), the inner one a record slot (`q`).  That asymmetry is the alias convention `mzRecord`
was built on showing through; `mzInto` below does not have it. -/
theorem mzRecord_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q rec : GExpr) :
    (Circ.mzRecord q rec).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
          (Com.meas (q.eval env aenv)
            (Com.useq
              (Com.embedU (BaseUCom.CNOT (off + q.eval env aenv) (off + rec.eval env aenv)))
              (Com.embedU (BaseUCom.X (off + q.eval env aenv))))
            Com.cskip)) := rfl

/-- **★ …hence it lowers at all** — the fact a consumer needs and `comReady` cannot supply. -/
theorem mzRecord_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) : ((Circ.mzRecord q rec).toBaseCom aenv dim env off).isSome = true := rfl

/-- **★★★ NEW — `Circ.mzInto q rec` lowers to the honest measure-into-a-record channel.**

`mzInto q rec = .seq (.measure q rec) (.cif rec (.X q))` (`GateLang.lean:522`).  The two `Com.meas`
heads read DIFFERENT things and that is the point: the first measures the QUBIT `off + q` and writes
its outcome to the RECORD slot `rec`; the second reads that RECORD slot `rec` and resets the qubit.
No `CX` copy, and the record keeps holding the outcome after `q` is reset and reused — which is what
`mzRecord` could not do while `.measure`'s record index was discarded. -/
theorem mzInto_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q rec : GExpr) :
    (Circ.mzInto q rec).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (rec.eval env aenv))) Com.cskip)
          (Com.meas (rec.eval env aenv)
            (Com.embedU (BaseUCom.X (off + q.eval env aenv)))
            Com.cskip)) := rfl

/-- **★ …and it lowers at all.** -/
theorem mzInto_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) : ((Circ.mzInto q rec).toBaseCom aenv dim env off).isSome = true := rfl

/-- **★★ THE BARE `measure` ARM, stated** — the equation everything in §1b factors through, and the
one that changed.  The record index is NOT shifted by `off`; the qubit index is. -/
theorem measure_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q c : GExpr) :
    (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip) := rfl

/-! ## §1c. ★★★ THE LOOP RULE for the H-FAITHFUL rail

`Circ.toBaseCom` is the ONLY rail that keeps `H` and `Rz`: `applyNat`, `denote`, `toGate` and
`toEGate` all send `.H`/`.Rz` to the identity (`GateLang.lean:243,244,926,927,284`; `Circ.Z`,
`Circ.CZ` and `Circ.cphase` are all `Rz`-based, `:200,:202,:204`).  So every phase-carrying claim
about the frozen program — the semi-classical QFT, the measured unlookup's masked phase flips, the
coset prep's Hadamard sweep — has to be made here or not at all.

And until now it could not be made about a LOOP.  The `.forRange` arm (`GateLangLower.lean:126-132`)
is an **`Option`-valued** `List.foldl`, not `js.foldl (Com.useq ·) cskip`, and no lemma turned one
into the other; the only existing `toBaseCom` welds are `by rfl` at concrete numerals over a
different gadget set.  These three rules are the parametric replacement — the `BaseCom` analogues
of `CircGateBridge.toGate_forRange_fixed` and `CircEGateBridge.toEGate_forRange_fixed`, proved by
the same two moves (rewrite under the fold's lambda, then induct on the range).

⚠ Same `.call` caveat as its siblings: these are statements about the emitted TERM.  An un-inlined
`Circ.call` lowers to `none`, which makes the whole fold `none` — so unlike the basis rails the
trap here is loud rather than silent, but a consumer still owes a `hasCall = false` obligation to
get a `some` at all. -/

/-- Sequencing lowers componentwise, when both halves do. -/
theorem toBaseCom_seq (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim env off = some x) (hb : b.toBaseCom aenv dim env off = some y) :
    (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x y) := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [ha, hb]

/-- **★★★ The loop's lowering, as an explicit fold.**  The primary form: `toBaseCom` of a
`forRange` is `some` of the `Com.useq` fold of its per-`k` bodies.  Everything else derives. -/
theorem toBaseCom_forRange_foldl (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Com.useq a (cell k)) Com.cskip) := by
  show (List.range _).foldl _ (some Com.cskip) = _
  have step : ∀ (ks : List Nat) (c0 : BaseCom dim),
      ks.foldl (fun acc k =>
          match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some c0)
        = some (ks.foldl (fun a k => Com.useq a (cell k)) c0) := by
    intro ks
    induction ks with
    | nil => intro c0; rfl
    | cons k ks ih => intro c0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

/-- **★★★ Accumulate loop rule for `toBaseCom`** — the `BaseCom` analogue of
`toGate_forRange_fixed` / `toEGate_forRange_fixed`.  Given a per-`k` lowering of the loop BODY, the
whole `forRange` lowers to any accumulator `rec` with `rec 0 = cskip` and
`rec (n+1) = useq (rec n) (cell n)`.

This is what makes an H-faithful claim about a loop possible at ALL PARAMETERS rather than at a
numeral. -/
theorem toBaseCom_forRange_fixed (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (rec : Nat → BaseCom dim) (cell : Nat → BaseCom dim)
    (h0 : rec 0 = Com.cskip)
    (hS : ∀ n, rec (n + 1) = Com.useq (rec n) (cell n))
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = some (rec (hi.eval env aenv - lo.eval env aenv)) := by
  rw [toBaseCom_forRange_foldl dim aenv env off v lo hi b cell hbody]
  have key : ∀ n : Nat,
      (List.range n).foldl (fun a k => Com.useq a (cell k)) Com.cskip = rec n := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ m ih => rw [List.range_succ, List.foldl_append, ih, hS]; rfl
  rw [key]

/-- **★ …and the loop LOWERS AT ALL**, which is the obligation `toBaseCom!` needs — the fold is
`none` the moment any body is, so this is not automatic. -/
theorem toBaseCom_forRange_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    ((Circ.forRange v lo hi b).toBaseCom aenv dim env off).isSome = true := by
  rw [toBaseCom_forRange_foldl dim aenv env off v lo hi b cell hbody]
  rfl

/-! ### §1c'. THE OTHER TWO LOOP FORMS, match-eliminated

⚠ MIGRATED here from `CircBaseComGateFragment` when a second consumer appeared (`lowerReady_sound`
below).  They belong beside `toBaseCom_forRange_foldl`: same job, same proof shape, and the survey that
mapped this rail listed their absence as a gap.

`forRangeH` folds with `List.foldr` (head-first association); `forRangeDown` with `List.foldl` over the
REVERSED range, binding `k` directly with no `lo` offset. -/

/-- `toBaseCom` of a `forRangeDown`, match-eliminated. -/
theorem toBaseCom_forRangeDown_foldl (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off = some (cell k)) :
    (Circ.forRangeDown v hi b).toBaseCom aenv dim env off
      = some (((List.range (hi.eval env aenv)).reverse).foldl
          (fun a k => Com.useq a (cell k)) Com.cskip) := by
  show ((List.range _).reverse).foldl _ (some Com.cskip) = _
  have step : ∀ (ks : List Nat) (c0 : BaseCom dim),
      ks.foldl (fun acc k =>
          match acc, b.toBaseCom aenv dim ((v, k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some c0)
        = some (ks.foldl (fun a k => Com.useq a (cell k)) c0) := by
    intro ks
    induction ks with
    | nil => intro c0; rfl
    | cons k ks ih => intro c0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

/-- ★★ **`toBaseCom` of a RECORD PARITY, match-eliminated** — the per-record `Com.meas` chain:
    one `Com.meas rec(k) (body) cskip` per selected `k < n`, `cskip` for the rest, accumulated
    left to right.  This is `Circ.cifPar`'s lowering written out (RECORD_PARITY_GUARD.md §7); a row
    proof for an involutive body starts here.  The body must be an admitted one (`Circ.parBody`). -/
theorem toBaseCom_cifPar_foldl (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (n c : GExpr) (q : GPred) (b : Circ) (hpb : Circ.parBody b = true)
    (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off = some (cell k)) :
    (Circ.cifPar v n c q b).toBaseCom aenv dim env off
      = some ((List.range (n.eval env aenv)).foldl
          (fun a k => Com.useq a (if q.eval ((v, k) :: env) aenv
              then Com.meas (c.eval ((v, k) :: env) aenv) (cell k) Com.cskip
              else Com.cskip)) Com.cskip) := by
  have hdef : (Circ.cifPar v n c q b).toBaseCom aenv dim env off
      = (List.range (n.eval env aenv)).foldl
          (fun acc k =>
            match acc, (if q.eval ((v, k) :: env) aenv then
                          (match b.toBaseCom aenv dim ((v, k) :: env) off with
                           | some b' => some (Com.meas (c.eval ((v, k) :: env) aenv) b' Com.cskip)
                           | none    => none)
                        else some Com.cskip) with
            | some x, some y => some (Com.useq x y)
            | _, _ => none)
          (some Com.cskip) := by
    show (match Circ.parBody b with
          | false => none
          | true => _) = _
    rw [hpb]
    rfl
  rw [hdef]
  have step : ∀ (ks : List Nat) (c0 : BaseCom dim),
      ks.foldl (fun acc k =>
          match acc, (if q.eval ((v, k) :: env) aenv then
                        (match b.toBaseCom aenv dim ((v, k) :: env) off with
                         | some b' => some (Com.meas (c.eval ((v, k) :: env) aenv) b' Com.cskip)
                         | none    => none)
                      else some Com.cskip) with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some c0)
        = some (ks.foldl (fun a k => Com.useq a (if q.eval ((v, k) :: env) aenv
              then Com.meas (c.eval ((v, k) :: env) aenv) (cell k) Com.cskip
              else Com.cskip)) c0) := by
    intro ks
    induction ks with
    | nil => intro c0; rfl
    | cons k ks ih =>
        intro c0
        by_cases hq : q.eval ((v, k) :: env) aenv = true
        · simp only [List.foldl_cons, hq, if_true, hbody k]; exact ih _
        · simp only [List.foldl_cons, hq, Bool.false_eq_true, if_false]; exact ih _
  exact step _ _

/-- `toBaseCom` of a `forRangeH`, match-eliminated. -/
theorem toBaseCom_forRangeH_foldr (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    (Circ.forRangeH v lo hi b).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k a => Com.useq (cell k) a) Com.cskip) := by
  show (List.range _).foldr _ (some Com.cskip) = _
  have step : ∀ (ks : List Nat),
      ks.foldr (fun k acc =>
          match b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off, acc with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some Com.cskip)
        = some (ks.foldr (fun k a => Com.useq (cell k) a) Com.cskip) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [List.foldr_cons, ih, hbody k]
  exact step _


/-! ### §1d. ★★ THE TOTALITY COLUMN — `isSome` in, `isSome` out

⚠ The rules above are VALUE-level: each needs an explicit `cell` for the loop body.  That is right for
a weld, and wrong for the prior question a weld has to answer first — *does this program lower at all?*
`toBaseCom!` is `.getD Com.cskip`, so a `none` anywhere makes every claim through it a claim about the
identity (§2, `ctrl_H`).  A totality argument over a composite therefore needs `isSome` to compose, and
until now it could not: a caller holding only `isSome` for the parts had to invent a `cell` to use
`toBaseCom_forRange_isSome`.

★ These two are what the value-level rules could not give, and they are the ones a caller reaching for
"my program lowers" actually wants. -/

/-- **★★ Sequencing preserves lowerability.** -/
theorem toBaseCom_seq_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.seq a b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  rw [toBaseCom_seq dim aenv env off a b x y hx hy]
  rfl

/-- **★★ …and so does a `forRange`, from the BODY's lowerability alone** — no `cell` required.

The proof recovers a `cell` from the per-`k` witnesses with `Option.get`, which is exactly the step a
caller would otherwise have to do by hand at every call site. -/
theorem toBaseCom_forRange_isSome_of_body (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (hbody : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true) :
    ((Circ.forRange v lo hi b).toBaseCom aenv dim env off).isSome = true := by
  refine toBaseCom_forRange_isSome dim aenv env off v lo hi b
    (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hbody k)) ?_
  intro k
  exact (Option.some_get (hbody k)).symm

/-! ### The rule FIRES, and the H it carries is not erased

A loop rule for a rail nobody can instantiate proves nothing; and the whole reason this rail
matters is that it keeps `H`.  Both are witnessed. -/

/-- **★ The Hadamard sweep lowers to a real `npar`-style chain** — three genuine `Com.embedU
BaseUCom.H` steps, at every base.  Contrast `Bodies.hadamardsBody_denote_is_identity`: on the basis
rails the SAME loop is the identity. -/
theorem toBaseCom_hadamards_witness (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.H (.add (.lit 5) (.var "i")))).toBaseCom aenv dim
        env 0
      = some (Com.useq (Com.useq (Com.useq Com.cskip
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 0))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 1))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 2)))))) := rfl

/-- …and the `H`s really are present in the lowered term — the rail is faithful where the basis
rails are blind. -/
theorem toBaseCom_keeps_H (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr) :
    (Circ.H q).toBaseCom aenv dim env 0
      = some (Com.embedU (BaseUCom.H (0 + q.eval env aenv))) := rfl

/-! ## §1e. ★★★★★ `lowerReady` — A **SOUND** TOTALITY GUARD, and the `ProgramSeam.lowers` supplier

§2 proves `comReady` unsound: it says `true` on `ctrl _ (H _)` while `toBaseCom` says `none`, and
`toBaseCom!` turns that into `Com.cskip`.  A defect recorded as a theorem is better than a comment, but
the repo still had **no sound decidable guard** — so `ProgramSeam.lowers`
(`GE2021/Seam/EndToEnd.lean:111`), one of the top-level boundary's two fields, had no supplier at all.

★★★ **This is that supplier.**  `lowerReady` is decidable, so a caller discharges it with `rfl`/`decide`
on a concrete program, and `lowerReady_sound` turns it into the `isSome` the seam asks for.

⚠ **Conservative at `ctrl`, deliberately.**  `toBaseCom`'s general `.ctrl` arm succeeds only when the body
lies in the `Gate` fragment AND `Gate.ctrlBy` accepts it (it refuses a `CCX`).  Rather than mirror that
two-part condition, `lowerReady` accepts only `ctrl _ (.Rz _ _)` — the arm with its own case in the
lowering.  That is SOUND, because it under-approximates.

⚠⚠ **CORRECTED — an earlier version of this paragraph added "and it is sufficient: the GE2021 gadget
closure's only `ctrl` is `ctrl _ (Circ.Z _)`".  That was inherited from a survey I did not check, and
`gidneyGadgets` has TWO** — `maskedPhaseFlips` (`:340`, the `CZ`) and `cosetPrep` (`:409`, whose body is a
loop).  It is true of the gadgets REACHABLE from `ge2021FullShor` and false of the library.  §1f' records
the measurement and what it costs.  Widening it later is a strictly local change.

★ Note what `lowerReady` does NOT exclude, and why that is the point: `H`, `Rz`, `measure` and `cif` are
all ACCEPTED.  They are outside the reversible fragment of `CircBaseComGateFragment`, but `toBaseCom` has
real arms for them — that is what "H-faithful rail" means.  So the totality guard and the reversible
fragment are different predicates with different jobs, and conflating them is how `comReady` went wrong. -/

/-- Is the body of a `ctrl` one the lowering has a dedicated arm for? -/
def ctrlRz : Circ → Bool
  | .Rz _ _ => true
  | _       => false

/-- Inversion for `ctrlRz`, in term mode so the catch-all is allowed. -/
theorem ctrlRz_inv : ∀ (b : Circ), ctrlRz b = true → ∃ t k, b = Circ.Rz t k := by
  -- ⚠ `cases` first, so each residual scrutinee is a CONCRETE constructor and `simp [ctrlRz]` can
  -- reduce it.  An equation-compiler catch-all leaves the scrutinee a variable and `simp` stalls.
  intro b
  cases b <;> intro h <;>
    first
      -- ⚠ the POSITIVE case must come first: a failing inner `by simp` ERRORS rather than failing the
      -- alternative, so `first` never falls through to it.
      | exact ⟨_, _, rfl⟩
      | exact absurd h (by simp [ctrlRz])

/-- **★★★ THE SOUND TOTALITY GUARD.**  Decidable, and `lowerReady_sound` below proves it implies the
lowering succeeds — which `comReady` provably does not (§2). -/
def lowerReady : Circ → Bool
  | .skip           => true
  | .X _            => true
  | .CX _ _         => true
  | .CCX _ _ _      => true
  | .H _            => true
  | .Rz _ _         => true
  | .measure _ _    => true
  | .cif _ b        => lowerReady b
  -- ★ a record parity lowers exactly when its body is an admitted one (`Circ.parBody`)
  | .cifPar _ _ _ _ b => Circ.parBody b
  | .ctrl _ b       => ctrlRz b
  | .embed _ b      => lowerReady b
  | .ite _ a b      => lowerReady a && lowerReady b
  | .seq a b        => lowerReady a && lowerReady b
  | .forRange _ _ _ b     => lowerReady b
  | .forRangeH _ _ _ b    => lowerReady b
  | .forRangeDown _ _ b   => lowerReady b
  | .call _ _ _       => false
  | .prim _ _       => false

/-- A `cif` lowers when its body does.

⚠ The `show` pattern was `Com.meas (off + c.eval env aenv) x Com.cskip` and is now
`Com.meas (c.eval env aenv) x Com.cskip`: a `cif` reads a RECORD SLOT, which `toBaseCom` no longer
offset-shifts (records are not qubits, and `Circ.runAt` never shifted them).  The CLAIM — "a `cif`
lowers when its body does" — is unchanged; only the term the proof has to match moved. -/
theorem cif_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.cif c b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hb
  show (match b.toBaseCom aenv dim env off with
        | some x => some (Com.meas (c.eval env aenv) x Com.cskip)
        | none => none).isSome = true
  rw [hb']
  rfl

/-- **★ …and the explicit `cif` equation**, which is what a weld wants.  Recorded because §1b's
constructors are all built from it and the guard index moved. -/
theorem cif_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (b' : BaseCom dim) (hb : b.toBaseCom aenv dim env off = some b') :
    (Circ.cif c b).toBaseCom aenv dim env off
      = some (Com.meas (c.eval env aenv) b' Com.cskip) := by
  show (match b.toBaseCom aenv dim env off with
        | some x => some (Com.meas (c.eval env aenv) x Com.cskip)
        | none => none) = _
  rw [hb]

/-- **★★★★★ `lowerReady` IS SOUND** — it implies the lowering succeeds, at every environment and offset.

⇒ This is the supplier for `ProgramSeam.lowers`: `⟨lowerReady_sound _ _ _ (by decide) _ 0, …⟩`. -/
theorem lowerReady_sound (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), lowerReady c = true → ∀ (env : VarEnv) (off : Nat),
      (c.toBaseCom aenv dim env off).isSome = true := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | X _ => intro _ _ _; rfl
  | CX _ _ => intro _ _ _; rfl
  | CCX _ _ _ => intro _ _ _; rfl
  | H _ => intro _ _ _; rfl
  | Rz _ _ => intro _ _ _; rfl
  | measure _ _ => intro _ _ _; rfl
  | cif c b ih =>
      intro hlr env off
      exact cif_toBaseCom_isSome dim aenv env off c b (ih hlr env off)
  | cifPar v n c q b _ =>
      intro hlr env off
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true :=
        fun k => Circ.toBaseCom_isSome_of_parBody aenv dim hlr _ off
      rw [toBaseCom_cifPar_foldl dim aenv env off v n c q b hlr
        (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | ctrl cq b _ =>
      intro hlr env off
      obtain ⟨t, k, rfl⟩ := ctrlRz_inv b hlr
      rfl
  | embed o b ih =>
      intro hlr env off
      exact ih hlr env (off + o.eval env aenv)
  | ite p a b iha ihb =>
      intro hlr env off
      have hf : lowerReady a = true ∧ lowerReady b = true := by
        have := hlr; simp only [lowerReady, Bool.and_eq_true] at this; exact this
      show (if p.eval env aenv then a.toBaseCom aenv dim env off
            else b.toBaseCom aenv dim env off).isSome = true
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; exact iha hf.1 env off
      · rw [if_neg hp]; exact ihb hf.2 env off
  | seq a b iha ihb =>
      intro hlr env off
      have hf : lowerReady a = true ∧ lowerReady b = true := by
        have := hlr; simp only [lowerReady, Bool.and_eq_true] at this; exact this
      exact toBaseCom_seq_isSome dim aenv env off a b (iha hf.1 env off) (ihb hf.2 env off)
  | forRange v lo hi b ih =>
      intro hlr env off
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      exact toBaseCom_forRange_isSome_of_body dim aenv env off v lo hi b
        (fun k => ih hfb _ off)
  | forRangeH v lo hi b ih =>
      intro hlr env off
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true :=
        fun k => ih hfb _ off
      rw [toBaseCom_forRangeH_foldr dim aenv env off v lo hi b
        (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | forRangeDown v hi b ih =>
      intro hlr env off
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k, (b.toBaseCom aenv dim ((v, k) :: env) off).isSome = true :=
        fun k => ih hfb _ off
      rw [toBaseCom_forRangeDown_foldl dim aenv env off v hi b
        (fun k => (b.toBaseCom aenv dim ((v, k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | call _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])
  | prim _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])

/-- ⚠★★★ **AND IT IS STRICTLY BETTER THAN `comReady`** — `comReady` says `true` on the witness §2 uses,
`lowerReady` says `false`.  So the replacement is not a rename. -/
theorem lowerReady_rejects_comReady_witness :
    (Circ.ctrl (.lit 0) (Circ.H (.lit 1))).comReady = true
    ∧ lowerReady (Circ.ctrl (.lit 0) (Circ.H (.lit 1))) = false := by
  refine ⟨by decide, by decide⟩

/-- ⚠★★ **…and it accepts the H-faithful constructors**, which is the whole point of this rail: `H`,
`Rz`, `measure`, `cif` and the classically-controlled phase all pass, so `lowerReady` is not the
reversible fragment under another name. -/
theorem lowerReady_accepts_the_phase_layer :
    lowerReady (Circ.H (.lit 0)) = true
    ∧ lowerReady (Circ.Rz (.lit 0) (.lit 2)) = true
    ∧ lowerReady (Circ.measure (.lit 0) (.lit 0)) = true
    ∧ lowerReady (Circ.cphaseC (.lit 5) (.lit 0) (.lit 2)) = true
    ∧ lowerReady (Circ.mzRecord (.lit 0) (.lit 9)) = true
    ∧ lowerReady (Circ.mzInto (.lit 0) (.lit 9)) = true
    ∧ lowerReady (Circ.CZ (.lit 0) (.lit 1)) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## §1f. ★★★★★ INLINING PRESERVES LOWERABILITY — the route to `lowers` for a real program

`lowerReady` rejects `Circ.call`, and every shipped GE2021 body reaches its leaves through calls.  So a
consumer needs `lowerReady` of the INSTANTIATED program, and evaluating that on a large concrete term is
the wrong instrument (kernel cost, and it pins the result to one instance).

★ The structural route: a predicate that is `lowerReady` **except that it permits calls**, invariant under
substitution, preserved by one inlining step, and collapsing to `lowerReady` once no call remains.  Then
"the instantiated program lowers" follows from "every gadget body in the library is `lowerReadyUC`" — a
per-gadget, per-library fact, checked once.

⚠⚠ **What this does NOT do, and the language says why.**  `Circ.expand`'s own docstring
(`GateLangLower`'s sibling, `GateLang.lean:428-433`) records that the library is **not** non-recursive:
`unaryQROM` recurses on its address width, `expand1` does not fold `ite`, so `expand` runs out of fuel
leaving calls behind.  Reaching `hasCall = false` for GE2021 therefore needs `expandAt`/`instantiate`
(which do fold the parameter branch), not `expand`.  §1f gives the preservation and the fixpoint step; the
termination argument for the recursive gadget is a separate obligation and is NOT supplied here. -/

/-- `lowerReady`, except that an un-inlined `call` is PERMITTED.  Everything else is identical, so §1f's
last lemma collapses one into the other the moment no call remains. -/
def lowerReadyUC : Circ → Bool
  | .skip           => true
  | .X _            => true
  | .CX _ _         => true
  | .CCX _ _ _      => true
  | .H _            => true
  | .Rz _ _         => true
  | .measure _ _    => true
  | .call _ _ _       => true
  | .cif _ b        => lowerReadyUC b
  | .cifPar _ _ _ _ b => Circ.parBody b
  | .ctrl _ b       => ctrlRz b
  | .embed _ b      => lowerReadyUC b
  | .ite _ a b      => lowerReadyUC a && lowerReadyUC b
  | .seq a b        => lowerReadyUC a && lowerReadyUC b
  | .forRange _ _ _ b   => lowerReadyUC b
  | .forRangeH _ _ _ b  => lowerReadyUC b
  | .forRangeDown _ _ b => lowerReadyUC b
  | .prim _ _       => false

/-- `ctrlRz` only inspects the head constructor, and `substE` preserves it. -/
theorem ctrlRz_substE (σ : List (String × GExpr)) (b : Circ) :
    ctrlRz (b.substE σ) = ctrlRz b := by cases b <;> rfl

/-- …and `expand1` preserves it too, on the arm that matters. -/
theorem ctrlRz_expand1 (genv : GadgetEnv) (b : Circ) (h : ctrlRz b = true) :
    ctrlRz (b.expand1 genv) = true := by
  obtain ⟨t, k, rfl⟩ := ctrlRz_inv b h
  rfl

/-- **★★ `lowerReadyUC` is invariant under substitution** — it reads constructors only, and `substE` is
constructor-preserving on every arm. -/
theorem lowerReadyUC_substE :
    ∀ (c : Circ) (σ : List (String × GExpr)), lowerReadyUC (c.substE σ) = lowerReadyUC c := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X _ => intro _; rfl
  | CX _ _ => intro _; rfl
  | CCX _ _ _ => intro _; rfl
  | H _ => intro _; rfl
  | Rz _ _ => intro _; rfl
  | measure _ _ => intro _; rfl
  | call _ _ => intro _; rfl
  | prim _ _ => intro _; rfl
  | cif _ b ih => intro σ; exact ih σ
  | cifPar _ _ _ _ b _ => intro σ; exact Circ.parBody_substE b _
  | ctrl _ b _ => intro σ; exact ctrlRz_substE σ b
  | embed _ b ih => intro σ; exact ih σ
  | ite _ a b iha ihb =>
      intro σ
      show (lowerReadyUC _ && lowerReadyUC _) = _
      rw [iha σ, ihb σ]; rfl
  | seq a b iha ihb =>
      intro σ
      show (lowerReadyUC _ && lowerReadyUC _) = _
      rw [iha σ, ihb σ]; rfl
  | forRange _ _ _ b ih => intro σ; exact ih _
  | forRangeH _ _ _ b ih => intro σ; exact ih _
  | forRangeDown _ _ b ih => intro σ; exact ih _

/-- `ctrlRz` survives placement: the only body it accepts is an `.Rz`, and `place` maps an `.Rz`
to an `.Rz` (it moves the WIRE and leaves the angle index alone, `GateLang.lean:656`). -/
theorem ctrlRz_place (m : MapExpr) (b b' : Circ) (hp : Circ.place m b = some b')
    (h : ctrlRz b = true) : ctrlRz b' = true := by
  obtain ⟨t, k, rfl⟩ := ctrlRz_inv b h
  cases ht : m.apply t with
  | none => rw [Circ.place, ht] at hp; exact absurd hp (by simp)
  | some t' => rw [Circ.place, ht] at hp; cases Option.some.inj hp; rfl

/-- ★★ **REVERSAL PRESERVES LOWERING-READINESS**, for both reversal functions.

    ⚠ THE `ctrl` CASE IS THE ONE THAT LOOKS LIKE IT SHOULD FAIL AND DOES NOT.  `lowerReadyUC` on a
    `.ctrl` is `ctrlRz`, which is HEAD-SENSITIVE — it accepts `.Rz _ _` and nothing else — so a
    traversal that reordered the controlled body would break it.  Reversal does not: `Circ.reverse`
    and `Circ.reverse` leave `.Rz` EXACTLY unchanged (they cannot negate the angle — `Circ.Rz`'s
    sign convention is fixed, which is what `Circ.reverseOk` refuses `.Rz` for), so the head the
    guard inspects survives.

    ⚠ `.inv` and `.prim` are VACUOUS here, not handled: `lowerReadyUC` is `false` on both, so the
    hypothesis is unavailable. -/
theorem lowerReadyUC_reverse : ∀ (c : Circ),
    lowerReadyUC c = true → lowerReadyUC (Circ.reverse c) = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | call _ _ _ => intro _; rfl
  | prim _ _ => intro h; exact absurd h (by simp [lowerReadyUC])
  | cif _ b ih => intro h; exact ih h
  | embed _ b ih => intro h; exact ih h
  | ctrl _ b _ =>
      intro h
      obtain ⟨t, k, rfl⟩ := ctrlRz_inv b h
      rfl
  | ite _ a b iha ihb =>
      intro h
      simp only [lowerReadyUC, Bool.and_eq_true] at h
      show (lowerReadyUC _ && lowerReadyUC _) = true
      rw [iha h.1, ihb h.2]; rfl
  | seq a b iha ihb =>
      intro h
      simp only [lowerReadyUC, Bool.and_eq_true] at h
      show (lowerReadyUC _ && lowerReadyUC _) = true
      rw [iha h.1, ihb h.2]; rfl
  | forRange _ _ _ b ih =>
      intro h
      show lowerReadyUC (Circ.substE _ (Circ.reverse b)) = true
      rw [lowerReadyUC_substE]; exact ih h
  | forRangeH _ _ _ b ih =>
      intro h
      show lowerReadyUC (Circ.substE _ (Circ.reverse b)) = true
      rw [lowerReadyUC_substE]; exact ih h
  | forRangeDown _ _ b ih => intro h; exact ih h
  | cifPar _ _ _ _ b _ =>
      intro h
      show Circ.parBody b.reverse = true
      rw [Circ.parBody_reverse]; exact h

/-- **★ PLACEMENT PRESERVES `lowerReadyUC`.**  ∀ body, ∀ map, ∀ result.

⚠ Required by the `.call` arms below and new with the placement field: a call whose map is not the
identity inlines its PLACED body, so `expand1`/`instantiate` now reach `Circ.place m (callee body)`
and the preservation has to be a theorem rather than an accident.  The two arms `lowerReadyUC`
REFUSES — `.inv` and `.prim` — are discharged by the hypothesis and by `place`'s own `prim`
refusal respectively, not by a catch-all. -/
theorem lowerReadyUC_place : ∀ (b : Circ) (m : MapExpr) (b' : Circ),
    Circ.place m b = some b' → lowerReadyUC b = true → lowerReadyUC b' = true := by
  intro b
  induction b with
  | skip => intro m b' hp _; cases Option.some.inj hp; rfl
  | X q => intro m b' hp _
           cases hq : m.apply q with
           | none => rw [Circ.place, hq] at hp; exact absurd hp (by simp)
           | some q' => rw [Circ.place, hq] at hp; cases Option.some.inj hp; rfl
  | H q => intro m b' hp _
           cases hq : m.apply q with
           | none => rw [Circ.place, hq] at hp; exact absurd hp (by simp)
           | some q' => rw [Circ.place, hq] at hp; cases Option.some.inj hp; rfl
  | Rz q k => intro m b' hp _
              cases hq : m.apply q with
              | none => rw [Circ.place, hq] at hp; exact absurd hp (by simp)
              | some q' => rw [Circ.place, hq] at hp; cases Option.some.inj hp; rfl
  | CX a c => intro m b' hp _
              cases h1 : m.apply a <;> cases h2 : m.apply c <;>
                simp_all [Circ.place, lowerReadyUC] <;> subst hp <;> rfl
  | CCX a c d => intro m b' hp _
                 cases h1 : m.apply a <;> cases h2 : m.apply c <;> cases h3 : m.apply d <;>
                   simp_all [Circ.place, lowerReadyUC] <;> subst hp <;> rfl
  | measure q c => intro m b' hp _
                   cases h1 : m.apply q <;> cases h2 : m.apply c <;>
                     simp_all [Circ.place, lowerReadyUC] <;> subst hp <;> rfl
  | call n args p =>
      intro m b' hp _
      cases hc : m.comp p with
      | none => rw [Circ.place, hc] at hp; exact absurd hp (by simp)
      | some p' => rw [Circ.place, hc] at hp; cases Option.some.inj hp; rfl
  -- ★ REFUSED BY HYPOTHESIS / BY `place` ITSELF, NOT BY A CATCH-ALL.
  | prim _ _ => intro _ _ hp _; exact absurd hp (by simp [Circ.place])
  | cif c bd ih =>
      intro m b' hp hu
      have hu' : lowerReadyUC bd = true := by simpa [lowerReadyUC] using hu
      -- ⚠ NO `m.apply c` SPLIT (2026-08-31).  `Circ.place` no longer maps a RECORD slot — the
      --   record namespace is global and a gadget's record base already arrives in the caller's
      --   absolute frame — so the guard rides through unchanged and only the body is placed.
      --   This arm followed `GateLang.Circ.place`'s old two-way `match`; it now follows the
      --   `Option.map` the fixed definition uses, exactly as `Circ.loopBinders_place` does.
      -- ★ `Option.map_eq_some_iff` is the spelling `GateLang.Circ.place`'s own repaired proofs
      --   use (`:1960`, `:1965`, `:1970`); `Option.map_some'` does not exist in this Mathlib.
      simp only [Circ.place, Option.map_eq_some_iff] at hp
      obtain ⟨bd', hb, rfl⟩ := hp
      simpa [lowerReadyUC] using ih m bd' hb hu'
  | ctrl c bd _ =>
      intro m b' hp hu
      have hu' : ctrlRz bd = true := by simpa [lowerReadyUC] using hu
      cases h1 : m.apply c with
      | none => simp [Circ.place, h1] at hp
      | some c' =>
          cases hb : Circ.place m bd with
          | none => simp [Circ.place, h1, hb] at hp
          | some bd' =>
              simp only [Circ.place, h1, hb, Option.some.injEq] at hp
              subst hp
              simpa [lowerReadyUC] using ctrlRz_place m bd bd' hb hu'
  | embed o bd ih =>
      intro m b' hp hu
      cases hc : m.comp (MapExpr.shift o) with
      | none => rw [Circ.place, hc] at hp; exact absurd hp (by simp)
      | some m' =>
          rw [Circ.place, hc] at hp
          exact ih m' _ hp (by simpa [lowerReadyUC] using hu)
  | ite p a c iha ihc =>
      intro m b' hp hu
      have hu' := Bool.and_eq_true_iff.mp hu
      cases ha : Circ.place m a with
      | none => simp [Circ.place, ha] at hp
      | some a' =>
          cases hc : Circ.place m c with
          | none => simp [Circ.place, ha, hc] at hp
          | some c' =>
              simp only [Circ.place, ha, hc, Option.some.injEq] at hp
              subst hp
              exact Bool.and_eq_true_iff.mpr ⟨iha m a' ha hu'.1, ihc m c' hc hu'.2⟩
  | seq a c iha ihc =>
      intro m b' hp hu
      have hu' := Bool.and_eq_true_iff.mp hu
      cases ha : Circ.place m a with
      | none => simp [Circ.place, ha] at hp
      | some a' =>
          cases hc : Circ.place m c with
          | none => simp [Circ.place, ha, hc] at hp
          | some c' =>
              simp only [Circ.place, ha, hc, Option.some.injEq] at hp
              subst hp
              exact Bool.and_eq_true_iff.mpr ⟨iha m a' ha hu'.1, ihc m c' hc hu'.2⟩
  | forRange v lo hi bd ih =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp; cases Option.some.inj hp
          exact ih m bd' hb (by simpa [lowerReadyUC] using hu)
  | forRangeH v lo hi bd ih =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp; cases Option.some.inj hp
          exact ih m bd' hb (by simpa [lowerReadyUC] using hu)
  | forRangeDown v hi bd ih =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp; cases Option.some.inj hp
          exact ih m bd' hb (by simpa [lowerReadyUC] using hu)
  | cifPar v n c q bd _ =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp; cases Option.some.inj hp
          exact Circ.parBody_place hb hu

/-- **★★★★★ ONE INLINING STEP PRESERVES `lowerReadyUC`**, provided every gadget body in the library is
itself `lowerReadyUC`.

That hypothesis is a per-library fact, independent of the program — which is the point: it is checked once
for `ge2021Gadgets ++ gidneyGadgets` and then holds for every program over them. -/
theorem lowerReadyUC_expand1 (genv : GadgetEnv)
    (hlib : ∀ d ∈ genv, lowerReadyUC d.body = true) :
    ∀ (c : Circ), lowerReadyUC c = true → lowerReadyUC (c.expand1 genv) = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X _ => intro _; rfl
  | CX _ _ => intro _; rfl
  | CCX _ _ _ => intro _; rfl
  | H _ => intro _; rfl
  | Rz _ _ => intro _; rfl
  | measure _ _ => intro _; rfl
  | call n args m =>
      intro _
      -- ⚠ THE PLACEMENT SPLITS THIS ARM (`GateLang.lean:702-710`): identity inlines the body as
      -- written, a real map inlines the PLACED body (`lowerReadyUC_place`), and a REFUSED map
      -- hands back the un-inlined call — which `lowerReadyUC` accepts (`:522`).
      -- ⚠ THE DIRECTION SPLITS THIS ARM TOO, since 2026-08-17: a call whose name `isRev` inlines
      -- the FORWARD gadget and applies `Circ.reverse`.  `lowerReadyUC_reverse` is what carries
      -- the library's readiness across that — and it is a real obligation, because `lowerReadyUC`
      -- on a `.ctrl` is the HEAD-SENSITIVE `ctrlRz`.
      simp only [Circ.expand1]
      match hf : genv.find (if isRev n then dropRev n else n) with
      | some d =>
          have hbody0 : lowerReadyUC (d.body.substE (d.params.zip args)) = true := by
            rw [lowerReadyUC_substE]
            exact hlib d (List.mem_of_find?_eq_some hf)
          have hbody : lowerReadyUC
              (if isRev n then (d.body.substE (d.params.zip args)).reverse
               else d.body.substE (d.params.zip args)) = true := by
            by_cases hrv : isRev n
            · simp only [hrv, if_true]; exact lowerReadyUC_reverse _ hbody0
            · simp only [hrv, Bool.false_eq_true, if_false]; exact hbody0
          simp only [hf]
          by_cases hm : m.isId = true
          · simpa [hm] using hbody
          · simp only [hm, Bool.false_eq_true, if_false]
            cases hpl : Circ.place m (if isRev n then (d.body.substE (d.params.zip args)).reverse
                                      else d.body.substE (d.params.zip args)) with
            | none => rfl
            | some b' => simpa using lowerReadyUC_place _ m b' hpl hbody
      | none => simp only [hf]; rfl
  | prim _ _ => intro h; exact absurd h (by simp [lowerReadyUC])
  | cif _ b ih => intro h; exact ih h
  | ctrl _ b _ => intro h; exact ctrlRz_expand1 genv b h
  | embed _ b ih => intro h; exact ih h
  | ite _ a b iha ihb =>
      intro h
      have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
        have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
      show (lowerReadyUC _ && lowerReadyUC _) = true
      rw [iha hf.1, ihb hf.2]; rfl
  | seq a b iha ihb =>
      intro h
      have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
        have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
      show (lowerReadyUC _ && lowerReadyUC _) = true
      rw [iha hf.1, ihb hf.2]; rfl
  | forRange _ _ _ b ih => intro h; exact ih h
  | forRangeH _ _ _ b ih => intro h; exact ih h
  | forRangeDown _ _ b ih => intro h; exact ih h
  | cifPar _ _ _ _ b _ =>
      intro h
      show Circ.parBody (b.expand1 genv) = true
      match b, h with
      | .X _, _ => rfl
      | .CX _ _, _ => rfl
      | .Rz _ _, _ => rfl
      | .ctrl _ (.Rz _ _), _ => rfl

/-- **★★★★★ AT THE FIXPOINT THE TWO PREDICATES AGREE** — no call left, so `lowerReadyUC` IS `lowerReady`.

⇒ Composed with `lowerReady_sound`, this is the route to `ProgramSeam.lowers`:
`lowerReadyUC` of the library (once) + inlining to a call-free term + `lowerReady_sound`. -/
theorem lowerReady_of_lowerReadyUC :
    ∀ (c : Circ), lowerReadyUC c = true → c.hasCall = false → lowerReady c = true := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X _ => intro _ _; rfl
  | CX _ _ => intro _ _; rfl
  | CCX _ _ _ => intro _ _; rfl
  | H _ => intro _ _; rfl
  | Rz _ _ => intro _ _; rfl
  | measure _ _ => intro _ _; rfl
  | call _ _ => intro _ hc; exact absurd hc (by simp [Circ.hasCall])
  | prim _ _ => intro h _; exact absurd h (by simp [lowerReadyUC])
  | cif _ b ih => intro h hc; exact ih h hc
  | cifPar _ _ _ _ b _ => intro h _; exact h
  | ctrl _ b _ => intro h _; exact h
  | embed _ b ih => intro h hc; exact ih h hc
  | ite _ a b iha ihb =>
      intro h hc
      have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
        have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
      have hcf : a.hasCall = false ∧ b.hasCall = false := by
        have := hc; simp only [Circ.hasCall, Bool.or_eq_false_iff] at this; exact this
      show (lowerReady a && lowerReady b) = true
      rw [iha hf.1 hcf.1, ihb hf.2 hcf.2]; rfl
  | seq a b iha ihb =>
      intro h hc
      have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
        have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
      have hcf : a.hasCall = false ∧ b.hasCall = false := by
        have := hc; simp only [Circ.hasCall, Bool.or_eq_false_iff] at this; exact this
      show (lowerReady a && lowerReady b) = true
      rw [iha hf.1 hcf.1, ihb hf.2 hcf.2]; rfl
  | forRange _ _ _ b ih => intro h hc; exact ih h hc
  | forRangeH _ _ _ b ih => intro h hc; exact ih h hc
  | forRangeDown _ _ b ih => intro h hc; exact ih h hc

/-- ⚠★★ **The two predicates are NOT the same** — `lowerReadyUC` permits a call and `lowerReady` does
not, so `lowerReady_of_lowerReadyUC`'s `hasCall` hypothesis is load-bearing rather than bookkeeping. -/
theorem lowerReadyUC_is_weaker :
    lowerReadyUC (Circ.call "g" [] MapExpr.idM) = true ∧ lowerReady (Circ.call "g" [] MapExpr.idM) = false := by
  refine ⟨by decide, by decide⟩

/-! ### §1f'. ⚠⚠⚠⚠⚠ THE LIBRARY HYPOTHESIS IS **NOT** SATISFIED BY THE FULL SHIPPED LIBRARY

`lowerReadyUC_expand1` needs `∀ d ∈ genv, lowerReadyUC d.body = true`.  I checked whether
`ge2021Gadgets ++ gidneyGadgets` satisfies it.  **It does not**, and finding out cost one grep:

| gadget | why it fails | reachable from `ge2021FullShor`? |
|---|---|---|
| `cosetPrep` (`GidneyPrograms.lean:405-411`) | its `ctrl` body is a `forRange`, not an `.Rz`, so `ctrlRz` is `false` | **NO** — grep for `"cosetPrep"` finds only its own definition and the comment above it; nothing calls it |
| the dlog row-loop gadget at `GidneyPrograms.lean:1133,1136` | uses `Circ.inv`, which `lowerReadyUC` rejects | **NO** — its params are `dlogBase`/`addBase`; it is Gidney-2025's loop3 arm |

⇒ **The route survives, but only over a REACHABLE-restricted `genv`.**  A consumer must pass the gadgets
actually called from `ge2021FullShor`, not the whole library.  That is legitimate — `expand1` leaves a call
to an absent gadget as a `.call`, which `lowerReadyUC` permits — but it means the library fact is about the
LIVE set, and computing that set is a prerequisite nobody had written down.

⚠⚠ **AND IT CORRECTS A CLAIM OF MINE, for the second time from the same source.**  §1e's note said "the
GE2021 gadget closure's only `ctrl` is `ctrl _ (Circ.Z _)`", inherited from a survey I did not check.
There are **two** `ctrl`s in `gidneyGadgets` — `maskedPhaseFlips` (`:340`, the `CZ`, reachable) and
`cosetPrep` (`:409`, unreachable).  The claim is true of the reachable set and false of the library, and I
stated it of "the closure" without saying which.  This is the same failure as the `forRangeH`/`forRangeDown`
correction, from the same survey, and it is why the standing rule now reads *verify the claims that flatter
you*.

★ Note also what this shows about the conservatism: `cosetPrep` **does** lower — its `ctrl` body is
`toGate?`-able and `Gate.ctrlBy` accepts a fold of `X`/`I` — so `lowerReady` is strictly
under-approximating there, not detecting a real failure.  Widening the `ctrl` arm to
"`toGate?`-able and `ctrlBy`-able" would admit it; that is a local change and is not needed for the
reachable set. -/

/-- ⚠★★★ **ANY `ctrl` whose body is a LOOP fails `lowerReadyUC`** — which is exactly `cosetPrep`'s shape
(`GidneyPrograms.lean:409`: `ctrl (base+i) (forRange "b" … )`).

Stated at the shape and ∀-arguments rather than by transcribing the gadget: it cannot rot if the library is
reordered, and it does not depend on `GPred`'s internals. -/
theorem ctrl_of_loop_fails_lowerReadyUC (cq : GExpr) (v : String) (lo hi : GExpr) (b : Circ) :
    lowerReadyUC (Circ.ctrl cq (Circ.forRange v lo hi b)) = false := rfl

/-! ### §1f''. ★★★★★ THE LIVE SET, MEASURED — the hypothesis HOLDS where it has to

§1f' shows the hypothesis fails on the whole library.  So I computed the set actually reachable from
`ge2021FullShor` (`GE2021Paper.lean:1083-1127`) by transitive closure over `gc "…"` / `Circ.call "…"`,
ignoring commented-out lines, and checked every member.  Result:

| | |
|---|---|
| gadgets DEFINED in `GE2021Paper` + `GidneyPrograms` | **123** |
| gadgets REACHABLE from `ge2021FullShor` | **32** |
| reachable gadgets with `Circ.inv` or `Circ.prim` | **0** |
| reachable gadgets with a `ctrl` | **1** — `maskedPhaseFlips`, body `ctrl _ (Circ.Z _)` = `ctrl _ (.Rz _ 0)`, which `lowerReadyUC` **ACCEPTS** |

⇒ **★★★★★ `lowerReadyUC` holds on every gadget reachable from `ge2021FullShor`.**  So
`lowerReadyUC_expand1`'s hypothesis is satisfiable at the live set, and §1f's route is not blocked by the
library.  The seven hazardous gadgets (`cosetPrep`, `gModExpLoaded`, `inner`, `perPrimeBody`,
`prefixAndStep`, `rowLoop2`, `wordCnotsRev`) are all UNREACHABLE — legacy, exactly the
live-versus-legacy split this repo has recorded before at module granularity.

★★ **And the call graph has exactly ONE cycle: `unaryQROMSeg` calls itself** (`GidneyPrograms.lean:158`,
`:164`).  That is the recursion `Circ.expand`'s docstring warns about — it names `unaryQROM`, but the LIVE
recursive gadget is the segmented variant.  Its recursion is **structural and guarded**:
`ite (nz (v "d"))` with the recursive calls at `d - 1` (`:154-167`), bottoming out at `d = 0`.

⇒ **The remaining obligation on `lowers`, stated exactly:** `Circ.instantiate` terminates here because it
folds the `ite` on the now-literal `d` while `expand` does not — so a consumer supplies fuel linear in the
address depth.  That is one gadget with structural recursion on one parameter, **not** "the library is
recursive".

⚠ Method note, so this is reproducible and its status is clear: the four counts above come from a
read-only static analysis of the two program files, **not** from a Lean proof.  They are measurements that
tell a prover what to prove; the two shape facts they turn on are gated below. -/

/-- ★★★ **The one reachable `ctrl` shape is ACCEPTED** — `maskedPhaseFlips`' body is `ctrl _ (Z _)`, and
`Circ.Z q = .Rz q 0`, so `lowerReadyUC` passes it.  ∀-argument, so it is a fact about the shape rather
than a transcription of the gadget. -/
theorem ctrl_of_Rz_passes_lowerReadyUC (c q k : GExpr) :
    lowerReadyUC (Circ.ctrl c (Circ.Rz q k)) = true := rfl

/-- ★★ …and the `Z` spelling specifically, since that is what the library writes. -/
theorem ctrl_of_Z_passes_lowerReadyUC (c q : GExpr) :
    lowerReadyUC (Circ.ctrl c (Circ.Z q)) = true := rfl

/-! ## §1g. ★★★★★ `instantiate` PRESERVES `lowerReadyUC` — the usable half of §1f

§1f is stated for `Circ.expand1`, and `expand1` is **not** the function a consumer uses: it does not fold
`ite`, so it diverges on the live recursive gadget (`unaryQROMSeg`).  `Circ.instantiate` is the one that
terminates — it evaluates call arguments to literals, folds the parameter branch, and UNROLLS the loops
into `Com.seq` chains.

★ So the preservation lemma has to be re-proved for `instantiate`, and its shape is different: the
recursion is on FUEL with the circuit changing, so the induction is on fuel with `c` and `env`
generalised, and the two loop arms need fold lemmas because `instantiate` emits a `foldl`/`foldr` of
`Circ.seq` rather than a loop constructor. -/

/-- An accumulate fold of `Circ.seq` stays `lowerReadyUC` when every cell is. -/
theorem lowerReadyUC_foldl_seq (f : Nat → Circ) (hf : ∀ k, lowerReadyUC (f k) = true) :
    ∀ (ks : List Nat) (acc : Circ), lowerReadyUC acc = true →
      lowerReadyUC (ks.foldl (fun a k => Circ.seq a (f k)) acc) = true := by
  intro ks
  induction ks with
  | nil => intro acc h; exact h
  | cons k ks ih =>
      intro acc h
      refine ih (Circ.seq acc (f k)) ?_
      show (lowerReadyUC acc && lowerReadyUC (f k)) = true
      rw [h, hf k]; rfl

/-- …and the head-first fold likewise. -/
theorem lowerReadyUC_foldr_seq (f : Nat → Circ) (hf : ∀ k, lowerReadyUC (f k) = true) :
    ∀ (ks : List Nat) (acc : Circ), lowerReadyUC acc = true →
      lowerReadyUC (ks.foldr (fun k a => Circ.seq (f k) a) acc) = true := by
  intro ks
  induction ks with
  | nil => intro acc h; exact h
  | cons k ks ih =>
      intro acc h
      show (lowerReadyUC (f k) && lowerReadyUC (ks.foldr _ acc)) = true
      rw [hf k, ih acc h]; rfl

/-- The `ctrl` guard survives instantiation: an `.Rz` body stays an `.Rz`. -/
theorem ctrlRz_instantiate (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (fuel : Nat) (env : VarEnv) (b : Circ), ctrlRz b = true →
      ctrlRz (Circ.instantiate genv aenv fuel env b) = true := by
  intro fuel env b h
  obtain ⟨t, k, rfl⟩ := ctrlRz_inv b h
  cases fuel <;> rfl

/-- **★★★★★ INSTANTIATION PRESERVES LOWERABILITY.**

Given the library hypothesis — which §1f'' MEASURES to hold on every gadget reachable from
`ge2021FullShor` — instantiating a `lowerReadyUC` program yields a `lowerReadyUC` program, at every fuel.

⇒ With `lowerReady_of_lowerReadyUC` and `lowerReady_sound`, this is the complete chain to
`ProgramSeam.lowers`, modulo one hypothesis: that the fuel was enough to leave no `call`. -/
theorem lowerReadyUC_instantiate (genv : GadgetEnv) (aenv : ArrEnv)
    (hlib : ∀ d ∈ genv, lowerReadyUC d.body = true) :
    ∀ (fuel : Nat) (env : VarEnv) (c : Circ), lowerReadyUC c = true →
      lowerReadyUC (Circ.instantiate genv aenv fuel env c) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact h
  | succ n ih =>
      intro env c h
      cases c with
      | skip => rfl
      | X _ => rfl
      | CX _ _ => rfl
      | CCX _ _ _ => rfl
      | H _ => rfl
      | Rz _ _ => rfl
      | measure _ _ => rfl
      | prim _ _ => exact absurd h (by simp [lowerReadyUC])
      | call nm args m =>
          -- ⚠ Same three-way split as `expand1`, PLUS the direction.  Here the reversal is applied
          -- to the FULLY INSTANTIATED body (that is what makes it term-identical to the old `.inv`
          -- node).  ★ There used to be TWO lemmas here, one per reverse function; the functions
          -- merged, so this is the same lemma the branch above uses.
          simp only [Circ.instantiate]
          match hf : genv.find (if isRev nm then dropRev nm else nm) with
          | some d =>
              have hbody : lowerReadyUC (d.body.substE (d.params.zip
                  (args.map (fun e => GExpr.lit (e.eval env aenv))))) = true := by
                rw [lowerReadyUC_substE]
                exact hlib d (List.mem_of_find?_eq_some hf)
              have hinner : lowerReadyUC (Circ.instantiate genv aenv n env
                  (if m.isId then
                     d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))
                   -- ★ the place-REFUSAL fallback names the FORWARD gadget: `GateLang.lean` §9
                   -- strips the `!rev!` marker there so the outer flip cannot be applied twice.
                   else (Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                     (args.map (fun e => GExpr.lit (e.eval env aenv)))))).getD
                       (Circ.call (if isRev nm then dropRev nm else nm) args m))) = true := by
                refine ih env _ ?_
                by_cases hm : m.isId = true
                · simpa [hm] using hbody
                · simp only [hm, Bool.false_eq_true, if_false]
                  cases hpl : Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                      (args.map (fun e => GExpr.lit (e.eval env aenv))))) with
                  | none => rfl
                  | some b' =>
                      simpa using lowerReadyUC_place _ (m.freeze env aenv) b' hpl hbody
              simp only [hf]
              -- ⚠ the direction guard now appears TWICE in the unfolded term — once choosing
              -- whether to reverse, once inside the place-refusal fallback's NAME — so `hrv` has
              -- to be pushed through `hinner` as well as through the goal.
              by_cases hrv : isRev nm
              · simp only [hrv, if_true]
                exact lowerReadyUC_reverse _ (by simpa only [hrv, if_true] using hinner)
              · simp only [hrv, Bool.false_eq_true, if_false]
                simpa only [hrv, Bool.false_eq_true, if_false] using hinner
          | none => simp only [hf]; rfl
      | cif cq b => exact ih env b h
      | ctrl q b => exact ctrlRz_instantiate genv aenv n env b h
      | embed o b => exact ih env b h
      | ite p a b =>
          have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
            have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
          show lowerReadyUC (if p.eval env aenv then Circ.instantiate genv aenv n env a
                             else Circ.instantiate genv aenv n env b) = true
          by_cases hp : p.eval env aenv
          · rw [if_pos hp]; exact ih env a hf.1
          · rw [if_neg hp]; exact ih env b hf.2
      | seq a b =>
          have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
            have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
          show (lowerReadyUC _ && lowerReadyUC _) = true
          rw [ih env a hf.1, ih env b hf.2]; rfl
      | forRange v lo hi b =>
          exact lowerReadyUC_foldl_seq _ (fun k => ih _ b h) _ Circ.skip rfl
      | forRangeH v lo hi b =>
          exact lowerReadyUC_foldr_seq _ (fun k => ih _ b h) _ Circ.skip rfl
      | forRangeDown v hi b =>
          exact lowerReadyUC_foldl_seq _ (fun k => ih _ b h) _ Circ.skip rfl
      -- ★ a record parity whose body does not read the binder instantiates to ONE node over the
      --   instantiated body, which is still a parity leaf; any other instantiates to its per-record
      --   `cif` chain, every cell a `cif` of the instantiated admitted body or a `skip`.
      | cifPar v n0 c q b =>
          have hb : lowerReadyUC b = true := by
            match b, h with
            | .X _, _ => rfl
            | .CX _ _, _ => rfl
            | .Rz _ _, _ => rfl
            | .ctrl _ (.Rz _ _), _ => rfl
          have hpar : ∀ m, Circ.parBody (Circ.instantiate genv aenv m env b) = true := by
            intro m
            match b, h with
            | .X _, _ => rcases m with _ | _ <;> rfl
            | .CX _ _, _ => rcases m with _ | _ <;> rfl
            | .Rz _ _, _ => rcases m with _ | _ <;> rfl
            | .ctrl _ (.Rz _ _), _ => rcases m with _ | _ | _ <;> rfl
          show lowerReadyUC (if Circ.parBody b && !((Circ.freeVars [] b).contains v) then _
            else _) = true
          split
          · exact hpar n
          refine lowerReadyUC_foldl_seq (fun k => if q.eval ((v, k) :: env) aenv
              then Circ.cif (.lit (c.eval ((v, k) :: env) aenv))
                     (Circ.instantiate genv aenv n ((v, k) :: env) b)
              else Circ.skip) (fun k => ?_) _ Circ.skip rfl
          dsimp only
          split
          · exact ih _ b hb
          · rfl

/-- **★★★★★ THE COMPLETE CHAIN TO `ProgramSeam.lowers`.**

Library `lowerReadyUC` (§1f'' measures it true on the live set) + the program `lowerReadyUC` + enough fuel
to leave no `call` ⇒ the instantiated program LOWERS.

⚠ The `hcall` hypothesis is the one residual: it says the fuel sufficed.  §1f'' reduces it to a single
self-recursive gadget (`unaryQROMSeg`, structural in its address depth `d`), so it is a fuel bound rather
than an open problem — but it is a hypothesis here, not a theorem.

## ⚠⚠ WHAT DISCHARGING `hcall` ACTUALLY NEEDS — assessed, not attempted

Worth writing down because the shape is not obvious and a reader may expect a short lemma:

`instantiate` spends fuel ONLY at `.call` (it recurses at `fuel - 1` there and at the SAME fuel on every
other subterm, `GateLang.lean:1167-1205`).  So `hcall` holds exactly when every call-chain from the
program is shorter than `fuel` — i.e. it needs a **call-depth measure** relative to `genv`.

★ And that measure is not structurally recursive on `Circ`: at a `.call` it must look the callee up in
`genv` and descend, which is the same non-structural recursion `instantiate` itself has.  Writing it
therefore needs either its own fuel (making the statement circular) or a well-founded measure — and the
well-founded one exists here only because §1f'' MEASURED the live call graph: 31 acyclic gadgets plus one
self-recursion whose parameter `d` strictly decreases and is a literal after substitution.

⇒ **Discharging `hcall` is: (i) a call-depth function on the acyclic part, (ii) a decreasing-`d` argument
for `unaryQROMSeg`, (iii) their sum as the fuel bound.**  That is a real increment, not a lemma, and it is
about the gadget library rather than about semantics.  It is deliberately NOT attempted here; a
consumer may instead discharge `hcall` by evaluation at a concrete program, at kernel cost. -/
theorem instantiated_program_lowers (genv : GadgetEnv) (aenv : ArrEnv) (dim : Nat)
    (hlib : ∀ d ∈ genv, lowerReadyUC d.body = true)
    (fuel : Nat) (env : VarEnv) (c : Circ) (hc : lowerReadyUC c = true)
    (hcall : (Circ.instantiate genv aenv fuel env c).hasCall = false) (off : Nat) :
    ((Circ.instantiate genv aenv fuel env c).toBaseCom aenv dim env off).isSome = true :=
  lowerReady_sound dim aenv _
    (lowerReady_of_lowerReadyUC _ (lowerReadyUC_instantiate genv aenv hlib fuel env c hc) hcall)
    env off

/-! ## §2. ⚠ `comReady` IS STILL NOT A SOUND TOTALITY GUARD

⚠ **UPDATED 2026-08-13 — the `.ctrl` arm of `toBaseCom` was REWIRED through the Core control
compiler** (`Com.control?`, Core/ControlCompile.lean §4; the arm change is in
`GateLangLower.lean`).  The OLD witness here was `.ctrl _ (.H _)`: the old arm routed the body
through `Circ.toGate?`, which refuses `H`, so `comReady` said `true` while the lowering said
`none`.  That witness is DEAD — a controlled `H` now lowers (`ctrlH_toBaseCom_isSome` below
pins the flip) — but the GUARD IS STILL UNSOUND, because the rewired arm still refuses a body
whose lowering carries a MEASUREMENT (a controlled measurement is not a controlled unitary),
and `comReady`'s `.ctrl` arm accepts `.measure` bodies.  The witness below is that program.

This is proved rather than commented because the same gap, uncommented, is what made every `CZ`
weld vacuous.  Anyone lowering must pair an `isSome` fact about the ACTUAL program, not
`comReady`. -/

/-- The OLD witness body: a Hadamard under a quantum control. -/
private def ctrlH : Circ := .ctrl (.lit 0) (.H (.lit 1))

/-- **`comReady` accepts it.** -/
theorem ctrlH_comReady : ctrlH.comReady = true := rfl

/-- **…and since the 2026-08-13 `.ctrl`-arm rewire the lowering accepts it too** — the old
    refusal (`ctrlH_toBaseCom_none`, deleted) is the defect the control compiler closed.  The
    guard `0 ∉ support(H 1)` is discharged definitionally at offset 0. -/
theorem ctrlH_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (ctrlH.toBaseCom aenv dim env 0).isSome = true := rfl

/-- The LIVE witness body: a MEASUREMENT under a quantum control.  `comReady`'s `.ctrl` arm
    only asks `b.comReady`, and `.measure` is `comReady`; but the rewired lowering refuses a
    measured body under a control (`Com.control?`'s `meas` arm is `none`). -/
private def ctrlMeas : Circ := .ctrl (.lit 0) (.measure (.lit 1) (.lit 1))

/-- **`comReady` accepts it.** -/
theorem ctrlMeas_comReady : ctrlMeas.comReady = true := rfl

/-- **…but the lowering REFUSES it** — controlled measurement is not a controlled unitary. -/
theorem ctrlMeas_toBaseCom_none (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ctrlMeas.toBaseCom aenv dim env off = none := rfl

/-- **★★★ THE FALSIFICATION, in the kernel: `comReady` does not imply the lowering succeeds.**
So `comReady` must never be used to justify a total lowering. -/
theorem comReady_not_sound :
    ¬ (∀ (c : Circ) (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat),
        c.comReady = true → (c.toBaseCom aenv dim env off).isSome = true) := by
  intro h
  have := h ctrlMeas 4 [] [] 0 ctrlMeas_comReady
  rw [ctrlMeas_toBaseCom_none 4 [] [] 0] at this
  exact absurd this (by decide)

/-! ⚠ LANE REAP 2026-08-13 — the companion `ctrlH_toBaseCom_bang_is_cskip` used to sit here,
proving `ctrlH.toBaseCom! aenv dim env = Com.cskip` — "on that program the total lowering IS the
identity, so any theorem proved through it says nothing".  `Circ.toBaseCom!` has now been DELETED
outright (`Shor/Program/GateLangLower.lean`), which is the stronger fix: the trap cannot be walked
into if the function does not exist.  `comReady_not_sound` above carries the whole remaining content —
`comReady` still does NOT imply the lowering succeeds (witness: a MEASURED body under `ctrl` is
still refused, correctly, by the rewired arm), and that is the fact every caller of
`Circ.toBaseCom` needs.  (`ctrlH_toBaseCom_none` is GONE because the 2026-08-13 `.ctrl`-arm rewire
through `Com.control?` made it FALSE: a controlled `H` now lowers via the ABC decomposition — that
refusal was the defect the control compiler closed.) -/

end FormalRV.Shor.ProgramAdapters.CircBaseComBridge

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cz_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cphase_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cphase_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.z_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cphaseC_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cphaseC_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrlH_comReady
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.comReady_not_sound
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.mzRecord_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.mzRecord_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.mzInto_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.mzInto_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.measure_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_fixed
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeH_foldr
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrlRz_inv
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cif_toBaseCom_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.cif_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_sound
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrlRz_substE
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrlRz_expand1
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC_substE
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC_expand1
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_of_lowerReadyUC
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC_is_weaker
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrl_of_loop_fails_lowerReadyUC
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrl_of_Rz_passes_lowerReadyUC
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrl_of_Z_passes_lowerReadyUC
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC_foldr_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.ctrlRz_instantiate
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC_instantiate
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.instantiated_program_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_rejects_comReady_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReady_accepts_the_phase_layer
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_isSome_of_body
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_hadamards_witness
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_keeps_H
