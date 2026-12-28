import FormalRV.Shor.Program.GateLangLower
import FormalRV.Verifier.ProofGate

/-!
# Theorems about the `Circ` to `BaseCom` lowering

This module proves the properties of `Circ.toBaseCom` that `GateLangLower` defines without theorems.
Controlled and classically controlled phases lower, to the standard controlled-`Rz` decomposition
(`cz_toBaseCom_isSome`, `cphase_toBaseCom`, `cphaseC_toBaseCom`), and so do the recording
constructors (`mzRecord_toBaseCom`, `mzInto_toBaseCom`, `measure_toBaseCom`); sequencing and the
three loop forms lower as explicit folds (`toBaseCom_seq`, `toBaseCom_forRange_foldl`,
`toBaseCom_forRangeDown_foldl`, `toBaseCom_forRangeH_foldr`, `toBaseCom_cifPar_foldl`) that keep
their `H` gates (`toBaseCom_keeps_H`). `lowerReady` is a sound totality guard (`lowerReady_sound`),
and its call-tolerant form `lowerReadyUC` is preserved by placement, reversal, expansion and
`instantiate` (`lowerReadyUC_instantiate`), so an instantiated program lowers
(`instantiated_program_lowers`); `ctrl_of_loop_fails_lowerReadyUC` records where that hypothesis
fails. `comReady_not_sound` shows in the kernel that `Circ.comReady` is not a sound guard. The
module is outside `GateLangLower` so that `#verify_clean` can gate it.

`Circ.comReady`'s `.ctrl` arm only asks that the body be `comReady`, so it accepts a measurement
under a quantum control, which the lowering refuses (`comReady_not_sound`). `comReady` must
therefore not be used to justify a total lowering. A total wrapper such as
`(c.toBaseCom aenv dim env 0).getD Com.cskip` would turn a failed lowering into a true theorem about
the identity, so statements here are about `Circ.toBaseCom … = some …`. `GateLangLower` is in the
frozen program layer, which by rule R8 of `check_layering.py` imports no proof module, and
`#verify_clean` lives in `FormalRV.Verifier.ProofGate`.
-/

namespace FormalRV.Shor.ProgramAdapters.CircBaseComBridge

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

set_option autoImplicit false

/-! ## §1. The lowering of a controlled phase

The emitted term is definitionally `FormalRV.Framework.BaseUCom.controlled_Rz` at the same
arguments (`controlled_Rz` in `FormalRV/QPE/QPE.lean`), which connects this to the controlled-phase
theory there. That link is `rfl`, but it is not stated here, because this module does not import
`QPE`. -/

/-- **`CZ` lowers**, through the `.ctrl (.Rz _ _)` arm. -/
theorem cz_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : GExpr) :
    ((Circ.CZ a b).toBaseCom aenv dim env off).isSome = true := rfl

/-- **`cphase` lowers**, at every angle index. -/
theorem cphase_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b k : GExpr) :
    ((Circ.cphase a b k).toBaseCom aenv dim env off).isSome = true := rfl

/-- **The explicit lowered operator** — the standard 5-gate controlled-`Rz` decomposition, at the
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

/-- `Circ.Z` lowers: it is `Rz _ 0`. -/
theorem z_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    ((Circ.Z q).toBaseCom aenv dim env off).isSome = true := rfl

/-! ### `cphaseC` — the classically-controlled phase

Not to be confused with `cphase` above.  `Circ.cphase a b k = .ctrl a (.Rz b k)` is a coherent
two-qubit gate; `Circ.cphaseC c b k = .cif c (.Rz b k)`
(`FormalRV/QParam/GateLang/CircAndGadgets.lean`) is a genuine measure-and-feed-forward — the
classical bit `c` is read and the rotation is applied only on outcome 1.  They lower to different
things (`embedU` of a 5-gate decomposition vs a two-branch `Com.meas`), and the semi-classical QFT
arm of the GE2021 program is built from the second.

The lowered term below is the semi-classical controlled phase at `ctrl := c`, `tgt := off + b`,
`θ := -(π/2^k)`, written out in raw `Com` constructors so this module keeps its two-import closure.

The guard index is `c`, not `off + c`: the `.cif` arm of `Circ.toBaseCom` reads a record slot,
and record slots are not shifted by `off`, as in the reference semantics `Circ.runAt`
(`rd s.c (c.eval env aenv)` against `rd s.q (off + …)`).  At `off = 0` the two agree. -/

/-- **The classically-controlled phase lowers**, at every angle index. -/
theorem cphaseC_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) :
    ((Circ.cphaseC c b k).toBaseCom aenv dim env off).isSome = true := rfl

/-- **The explicit lowered channel** — a two-branch measurement on the record slot `c`, with
`Rz (-(π/2^k))` fed forward on the `|1⟩` branch and nothing on the `|0⟩` branch.

The measured index is the record slot `c.eval env aenv`; the target is offset-shifted, because it
is a qubit. -/
theorem cphaseC_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) :
    (Circ.cphaseC c b k).toBaseCom aenv dim env off
      = some (Com.meas (c.eval env aenv)
          (Com.embedU
            (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) (off + b.eval env aenv)))
          Com.cskip) := rfl

/-! ## §1b. The recording constructors lower — the hinge for the measured/feed-forward transplant

`Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))` (`GateLang.lean`) is
outside `toEGate`'s fragment — necessarily, since `EGate.mz` discards the bit it measures and
`Gate` has no classical register — but it lowers here, because `BaseCom` has a real `Com.meas`
with two branches.

The `.measure q c` arm writes the outcome: `Com.meas (off+q) (embedU (X c)) cskip`.  So
`mzRecord`'s first arm, whose record index is `q` itself, emits `X` on the measured qubit, and the
equation below states exactly that shape.  Its outer measurement is not the bare collapse
`Com.meas _ cskip cskip`.

`Circ.mzInto` lowers to the clean two-slot shape: measure the qubit and write the outcome to the
record slot, then feed the record back to reset the qubit.  It needs no `CX` copy, because the
record write is not a no-op.  New consumers should use `mzInto`, not `mzRecord`. -/

/-- **The measured-and-recorded reset lowers to a genuine two-branch channel.**

  * the outer measurement's `|1⟩` branch is `embedU (X q)`, the record write, and `mzRecord`'s
    record slot is `q` (it measures `q` into itself);
  * the inner `cif`'s guard index is `q.eval env aenv`, not `off + q.eval env aenv` — record slots
    are not offset-shifted, matching `Circ.runAt`'s `rd s.c`.
So the two indices in the `Com.meas` heads differ at `off ≠ 0`: the outer one is a qubit
(`off + q`), the inner one a record slot (`q`).  `mzInto` below does not have this asymmetry. -/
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

/-- `mzRecord` lowers, at every environment and offset. -/
theorem mzRecord_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) : ((Circ.mzRecord q rec).toBaseCom aenv dim env off).isSome = true := rfl

/-- **`Circ.mzInto q rec` measures `q` into the record `rec` and resets `q`.**

`mzInto q rec = .seq (.measure q rec) (.cif rec (.X q))`
(`FormalRV/QParam/GateLang/CircAndGadgets.lean`).  The first `Com.meas` measures the qubit `off + q`
and writes its outcome to the record slot `rec`. The second reads the slot `rec` and resets the
qubit. There is no `CX` copy, and the record keeps the outcome after `q` is reset and reused. -/
theorem mzInto_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q rec : GExpr) :
    (Circ.mzInto q rec).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (rec.eval env aenv))) Com.cskip)
          (Com.meas (rec.eval env aenv)
            (Com.embedU (BaseUCom.X (off + q.eval env aenv)))
            Com.cskip)) := rfl

/-- **…and it lowers at all.** -/
theorem mzInto_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) : ((Circ.mzInto q rec).toBaseCom aenv dim env off).isSome = true := rfl

/-- **The lowering of a bare `measure`.**  The record index is not shifted by `off`; the qubit index
is. -/
theorem measure_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q c : GExpr) :
    (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip) := rfl

/-! ## §1c. Loop rules for `Circ.toBaseCom`

`Circ.toBaseCom` keeps `H` and `Rz`, while `applyNat`, `denote`, `toGate` and `toEGate` send them to
the identity (`Circ.Z`, `Circ.CZ` and `Circ.cphase` are all `Rz`-based). Claims that depend on a
phase, such as those about the semi-classical QFT, the masked phase flips of the measured unlookup
and the Hadamard sweep of the coset preparation, are therefore made on `Circ.toBaseCom`.

The `.forRange` arm (`FormalRV/Shor/Program/GateLangLower.lean`) is an `Option`-valued `List.foldl`.
The rules below turn it into `some` of a fold of `Com.useq`, for all parameters. They are the
`BaseCom` analogues of `CircGateBridge.toGate_forRange_fixed` and
`CircEGateBridge.toEGate_forRange_fixed`.

A `Circ.call` that is not inlined lowers to `none`, which makes the whole fold `none`. A program
must therefore satisfy `hasCall = false` to lower. -/

/-- Sequencing lowers componentwise, when both halves do. -/
theorem toBaseCom_seq (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (x y : BaseCom dim)
    (ha : a.toBaseCom aenv dim env off = some x) (hb : b.toBaseCom aenv dim env off = some y) :
    (Circ.seq a b).toBaseCom aenv dim env off = some (Com.useq x y) := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [ha, hb]

/-- **The loop's lowering, as an explicit fold.**  The primary form: `toBaseCom` of a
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

/-- **Accumulate loop rule for `toBaseCom`** — the `BaseCom` analogue of
`toGate_forRange_fixed` / `toEGate_forRange_fixed`.  Given a per-`k` lowering of the loop body, the
whole `forRange` lowers to any accumulator `rec` with `rec 0 = cskip` and
`rec (n+1) = useq (rec n) (cell n)`.

This is what makes an H-faithful claim about a loop possible at all parameters rather than at a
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

/-- **The loop lowers** when every body does. The fold is `none` as soon as one body is. -/
theorem toBaseCom_forRange_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    ((Circ.forRange v lo hi b).toBaseCom aenv dim env off).isSome = true := by
  rw [toBaseCom_forRange_foldl dim aenv env off v lo hi b cell hbody]
  rfl

/-! ### §1c'. The other two loop forms, match-eliminated

`forRangeH` folds with `List.foldr` (head-first association); `forRangeDown` with `List.foldl` over
the reversed range, binding `k` directly with no `lo` offset. -/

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

/-- **`toBaseCom` of a record parity, match-eliminated** — the per-record `Com.meas` chain:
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
        · simp only [List.foldl_cons, hq, ite_true, hbody k]; exact ih _
        · simp only [List.foldl_cons, hq, Bool.false_eq_true, ite_false]; exact ih _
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

/-! ### §1d. Lowerability composes

The rules above need an explicit `cell` for the loop body. The two rules below ask only that the
parts lower (`isSome`) and conclude that the composite lowers. This matters because a failed
lowering replaced by `Com.cskip` would make a statement about the program a statement about the
identity. -/

/-- **Sequencing preserves lowerability.** -/
theorem toBaseCom_seq_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (ha : (a.toBaseCom aenv dim env off).isSome = true)
    (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.seq a b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  rw [toBaseCom_seq dim aenv env off a b x y hx hy]
  rfl

/-- **…and so does a `forRange`, from the BODY's lowerability alone** — no `cell` required.

The proof recovers a `cell` from the per-`k` witnesses with `Option.get`. -/
theorem toBaseCom_forRange_isSome_of_body (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (hbody : ∀ k, (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).isSome = true) :
    ((Circ.forRange v lo hi b).toBaseCom aenv dim env off).isSome = true := by
  refine toBaseCom_forRange_isSome dim aenv env off v lo hi b
    (fun k => (b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off).get (hbody k)) ?_
  intro k
  exact (Option.some_get (hbody k)).symm

/-! ### Witnesses: the loop rule applies, and `H` is kept -/

/-- **The Hadamard sweep lowers to a chain** of three `Com.embedU BaseUCom.H` steps. -/
theorem toBaseCom_hadamards_witness (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 3) (Circ.H (.add (.lit 5) (.var "i")))).toBaseCom aenv dim
        env 0
      = some (Com.useq (Com.useq (Com.useq Com.cskip
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 0))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 1))))))
          (Com.embedU (BaseUCom.H (0 + (5 + (0 + 2)))))) := rfl

/-- The lowering keeps `H`, which the bit-value semantics erase. -/
theorem toBaseCom_keeps_H (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr) :
    (Circ.H q).toBaseCom aenv dim env 0
      = some (Com.embedU (BaseUCom.H (0 + q.eval env aenv))) := rfl

/-! ## §1e. `lowerReady`, a sound guard for the lowering

§2 proves that `comReady` does not imply that a circuit lowers. `lowerReady` is a decidable guard
that does (`lowerReady_sound`), so a caller can discharge it by `rfl` or `decide` on a concrete
program.

It is conservative at `ctrl`: it accepts only `ctrl _ (.Rz _ _)`, while `toBaseCom` also lowers
other controlled bodies through `Com.control?`, for example a controlled `H` (§2). It accepts `H`,
`Rz`, `measure` and `cif`, which are outside the reversible fragment of
`CircBaseComGateFragment`. -/

/-- Is the body of a `ctrl` one the lowering has a dedicated arm for? -/
def ctrlRz : Circ → Bool
  | .Rz _ _ => true
  | _       => false

/-- Inversion for `ctrlRz`, in term mode so the catch-all is allowed. -/
theorem ctrlRz_inv : ∀ (b : Circ), ctrlRz b = true → ∃ t k, b = Circ.Rz t k := by
  -- `cases` first, so each residual scrutinee is a concrete constructor and `simp [ctrlRz]` can
  -- reduce it.  An equation-compiler catch-all leaves the scrutinee a variable and `simp` stalls.
  intro b
  cases b <;> intro h <;>
    first
      -- the positive case must come first: a failing inner `by simp` errors rather than failing the
      -- alternative, so `first` never falls through to it.
      | exact ⟨_, _, rfl⟩
      | exact absurd h (by simp [ctrlRz])

/-- **A sound guard for the lowering.**  It is decidable, and by `lowerReady_sound` it implies that
the lowering succeeds, which `comReady` does not (§2). -/
def lowerReady : Circ → Bool
  | .skip           => true
  | .X _            => true
  | .CX _ _         => true
  | .CCX _ _ _      => true
  | .H _            => true
  | .Rz _ _         => true
  | .measure _ _    => true
  | .cif _ b        => lowerReady b
  -- a record parity lowers exactly when its body is an admitted one (`Circ.parBody`)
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

The `show` pattern is `Com.meas (c.eval env aenv) x Com.cskip`, with no `off +`: a `cif` reads a
record slot, which `toBaseCom` does not offset-shift (records are not qubits, and `Circ.runAt` does
not shift them). -/
theorem cif_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (hb : (b.toBaseCom aenv dim env off).isSome = true) :
    ((Circ.cif c b).toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hb
  show (match b.toBaseCom aenv dim env off with
        | some x => some (Com.meas (c.eval env aenv) x Com.cskip)
        | none => none).isSome = true
  rw [hb']
  rfl

/-- **The lowering of a `cif`**, as an equation. -/
theorem cif_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (b' : BaseCom dim) (hb : b.toBaseCom aenv dim env off = some b') :
    (Circ.cif c b).toBaseCom aenv dim env off
      = some (Com.meas (c.eval env aenv) b' Com.cskip) := by
  show (match b.toBaseCom aenv dim env off with
        | some x => some (Com.meas (c.eval env aenv) x Com.cskip)
        | none => none) = _
  rw [hb]

/-- **`lowerReady` is sound** — it implies the lowering succeeds, at every environment and offset.

For a concrete program the hypothesis holds by `decide`. -/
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
      · rw [ite_eq_left hp]; exact iha hf.1 env off
      · rw [ite_eq_right hp]; exact ihb hf.2 env off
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

/-- **`lowerReady` differs from `comReady`**: on a Hadamard under a control `comReady` is `true` and
`lowerReady` is `false`. This circuit does lower (`ctrlH_toBaseCom_isSome`), so `lowerReady` is
sound but not complete. -/
theorem lowerReady_rejects_comReady_witness :
    (Circ.ctrl (.lit 0) (Circ.H (.lit 1))).comReady = true
    ∧ lowerReady (Circ.ctrl (.lit 0) (Circ.H (.lit 1))) = false := by
  refine ⟨by decide, by decide⟩

/-- **`lowerReady` accepts the phase and measurement constructors**: `H`, `Rz`, `measure`, the
classically controlled phase, the two recording resets and `CZ`. -/
theorem lowerReady_accepts_the_phase_layer :
    lowerReady (Circ.H (.lit 0)) = true
    ∧ lowerReady (Circ.Rz (.lit 0) (.lit 2)) = true
    ∧ lowerReady (Circ.measure (.lit 0) (.lit 0)) = true
    ∧ lowerReady (Circ.cphaseC (.lit 5) (.lit 0) (.lit 2)) = true
    ∧ lowerReady (Circ.mzRecord (.lit 0) (.lit 9)) = true
    ∧ lowerReady (Circ.mzInto (.lit 0) (.lit 9)) = true
    ∧ lowerReady (Circ.CZ (.lit 0) (.lit 1)) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## §1f. Inlining preserves lowerability

`lowerReady` rejects `Circ.call`, and library gadgets reach their leaves through calls. Evaluating
`lowerReady` on a large instantiated program is expensive for the kernel and covers one instance
only.

`lowerReadyUC` is `lowerReady` except that it permits calls. It is invariant under substitution, one
inlining step preserves it when every gadget body of the library satisfies it, and it agrees with
`lowerReady` once no call remains. So "the instantiated program lowers" follows from a fact about
each gadget body, checked once per library.

`Circ.expand` does not remove the calls of a recursive gadget: `unaryQROM` recurses on its address
width and `expand1` does not fold `ite`, so `expand` runs out of fuel with calls left. To reach
`hasCall = false` use `Circ.instantiate`, which folds the parameter branch (§1g). That the recursion
terminates within the given fuel is not proved here. -/

/-- `lowerReady`, except that an un-inlined `call` is permitted.  The two agree when no call remains
(`lowerReady_of_lowerReadyUC`). -/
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

/-- **`lowerReadyUC` is invariant under substitution** — it reads constructors only, and `substE` is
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
to an `.Rz` (it moves the wire and leaves the angle index alone, `Circ.substE` in
`FormalRV/QParam/GateLang/CircAndGadgets.lean`). -/
theorem ctrlRz_place (m : MapExpr) (b b' : Circ) (hp : Circ.place m b = some b')
    (h : ctrlRz b = true) : ctrlRz b' = true := by
  obtain ⟨t, k, rfl⟩ := ctrlRz_inv b h
  cases ht : m.apply t with
  | none => rw [Circ.place, ht] at hp; exact absurd hp (by simp)
  | some t' => rw [Circ.place, ht] at hp; cases Option.some.inj hp; rfl

/-- **Reversal preserves lowering-readiness**, for both reversal functions.

    The `ctrl` case is the one that looks like it should fail and does not.  `lowerReadyUC` on a
    `.ctrl` is `ctrlRz`, which is head-sensitive — it accepts `.Rz _ _` and nothing else — so a
    traversal that reordered the controlled body would break it.  Reversal does not: `Circ.reverse`
    and `Circ.reverse` leave `.Rz` exactly unchanged (they cannot negate the angle — `Circ.Rz`'s
    sign convention is fixed, which is what `Circ.reverseOk` refuses `.Rz` for), so the head the
    guard inspects survives.

    `.inv` and `.prim` are vacuous here, not handled: `lowerReadyUC` is `false` on both, so the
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

/-- **Placement preserves `lowerReadyUC`.**  ∀ body, ∀ map, ∀ result.

Required by the `.call` arms below and new with the placement field: a call whose map is not the
identity inlines its placed body, so `expand1`/`instantiate` now reach `Circ.place m (callee body)`
and the preservation has to be a theorem rather than an accident.  The two arms `lowerReadyUC`
refuses — `.inv` and `.prim` — are discharged by the hypothesis and by `place`'s own `prim`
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
                simp_all [Circ.place, lowerReadyUC]; subst hp; rfl
  | CCX a c d => intro m b' hp _
                 cases h1 : m.apply a <;> cases h2 : m.apply c <;> cases h3 : m.apply d <;>
                   simp_all [Circ.place, lowerReadyUC]; subst hp; rfl
  | measure q c => intro m b' hp _
                   cases h1 : m.apply q <;> cases h2 : m.apply c <;>
                     simp_all [Circ.place, lowerReadyUC] <;> subst hp <;> rfl
  | call n args p =>
      intro m b' hp _
      cases hc : m.comp p with
      | none => rw [Circ.place, hc] at hp; exact absurd hp (by simp)
      | some p' => rw [Circ.place, hc] at hp; cases Option.some.inj hp; rfl
  -- Refused by hypothesis / by `place` itself, not by a catch-all.
  | prim _ _ => intro _ _ hp _; exact absurd hp (by simp [Circ.place])
  | cif c bd ih =>
      intro m b' hp hu
      have hu' : lowerReadyUC bd = true := by simpa [lowerReadyUC] using hu
      -- `Circ.place` does not map a record slot: the record namespace is global and a gadget's
      --   record base already arrives in the caller's absolute frame.  So the guard is unchanged
      --   and only the body is placed.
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

/-- **One inlining step preserves `lowerReadyUC`**, provided every gadget body in the library is
itself `lowerReadyUC`.

That hypothesis is a fact about the library and does not depend on the program. -/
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
      -- The placement splits this arm (`GateLang.lean`): identity inlines the body as
      -- written, a real map inlines the placed body (`lowerReadyUC_place`), and a refused map
      -- hands back the un-inlined call — which `lowerReadyUC` accepts.
      -- The direction splits this arm too: a call whose name `isRev` inlines the forward gadget
      -- and applies `Circ.reverse`.  `lowerReadyUC_reverse` is what carries
      -- the library's readiness across that — and it is a real obligation, because `lowerReadyUC`
      -- on a `.ctrl` is the head-sensitive `ctrlRz`.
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
            · simp only [hrv, ite_true]; exact lowerReadyUC_reverse _ hbody0
            · simp only [hrv, Bool.false_eq_true, ite_false]; exact hbody0
          simp only
          by_cases hm : m.isId = true
          · simpa [hm] using hbody
          · simp only [hm, Bool.false_eq_true, ite_false]
            cases hpl : Circ.place m (if isRev n then (d.body.substE (d.params.zip args)).reverse
                                      else d.body.substE (d.params.zip args)) with
            | none => rfl
            | some b' => simpa using lowerReadyUC_place _ m b' hpl hbody
      | none => simp only; rfl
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

/-- **At the fixpoint the two predicates agree** — no call left, so `lowerReadyUC` is `lowerReady`.

Together with `lowerReady_sound` it shows that a call-free program over a `lowerReadyUC` library
lowers. -/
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

/-- **The two predicates differ on a call**: `lowerReadyUC` permits it and `lowerReady` does not. So
`lowerReady_of_lowerReadyUC` needs its `hasCall` hypothesis. -/
theorem lowerReadyUC_is_weaker :
    lowerReadyUC (Circ.call "g" [] MapExpr.idM) = true ∧ lowerReady (Circ.call "g" [] MapExpr.idM) =
    false := by
  refine ⟨by decide, by decide⟩

/-! ### §1f'. Where the library hypothesis fails

`lowerReadyUC_expand1` needs `∀ d ∈ genv, lowerReadyUC d.body = true`. The full library
`gidneyGadgets` does not satisfy it: `cosetPrep`
(`FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`) has a `ctrl` whose body is a `forRange`,
which `ctrlRz` rejects. A consumer must therefore pass a `genv` with only the gadgets the program
calls. This is sound, because `expand1` leaves a call to an absent gadget as a `.call`, which
`lowerReadyUC` permits.

The other `ctrl` in the library is the one of `maskedPhaseFlips`, whose body is a `Z`, that is an
`.Rz`, and it is accepted (§1f''). -/

/-- **A `ctrl` whose body is a loop fails `lowerReadyUC`**, for all arguments. This is the shape of
`cosetPrep` (`FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`):
`ctrl (base+i) (forRange "b" … )`. -/
theorem ctrl_of_loop_fails_lowerReadyUC (cq : GExpr) (v : String) (lo hi : GExpr) (b : Circ) :
    lowerReadyUC (Circ.ctrl cq (Circ.forRange v lo hi b)) = false := rfl

/-! ### §1f''. The controlled phase is accepted -/

/-- **A controlled `Rz` passes `lowerReadyUC`**, for all arguments. The `ctrl` of `maskedPhaseFlips`
has this shape: its body is `ctrl _ (Z _)`, and `Circ.Z q = .Rz q 0`. -/
theorem ctrl_of_Rz_passes_lowerReadyUC (c q k : GExpr) :
    lowerReadyUC (Circ.ctrl c (Circ.Rz q k)) = true := rfl

/-- The same for the spelling `Circ.Z`, which the library uses. -/
theorem ctrl_of_Z_passes_lowerReadyUC (c q : GExpr) :
    lowerReadyUC (Circ.ctrl c (Circ.Z q)) = true := rfl

/-! ## §1g. `instantiate` preserves `lowerReadyUC`

§1f is stated for `Circ.expand1`, which does not fold `ite` and so never finishes the recursive
gadgets such as `unaryQROMSeg`. `Circ.instantiate` does: it evaluates call arguments to literals,
folds the parameter branch, and unrolls the loops into `Com.seq` chains.

The recursion of `instantiate` is on fuel with the circuit changing, so the induction is on fuel
with `c` and `env` generalised, and the two loop arms need fold lemmas because `instantiate` emits a
`foldl`/`foldr` of `Circ.seq` rather than a loop constructor. -/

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

/-- **Instantiation preserves lowerability.**

If every gadget body of the library is `lowerReadyUC`, then instantiating a `lowerReadyUC` program
yields a `lowerReadyUC` program, at every fuel. `instantiated_program_lowers` combines this with
`lowerReady_sound`. -/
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
          -- Same three-way split as `expand1`, plus the direction.  Here the reversal is applied
          -- to the fully instantiated body.  There is one reverse function, so this is the same
          -- lemma the branch above uses.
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
                   -- the place-refusal fallback names the forward gadget: `GateLang.lean` §9
                   -- strips the `!rev!` marker there so the outer flip cannot be applied twice.
                   else (Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                     (args.map (fun e => GExpr.lit (e.eval env aenv)))))).getD
                       (Circ.call (if isRev nm then dropRev nm else nm) args m))) = true := by
                refine ih env _ ?_
                by_cases hm : m.isId = true
                · simpa [hm] using hbody
                · simp only [hm, Bool.false_eq_true, ite_false]
                  cases hpl : Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                      (args.map (fun e => GExpr.lit (e.eval env aenv))))) with
                  | none => rfl
                  | some b' =>
                      simpa using lowerReadyUC_place _ (m.freeze env aenv) b' hpl hbody
              simp only
              -- the direction guard now appears twice in the unfolded term — once choosing
              -- whether to reverse, once inside the place-refusal fallback's name — so `hrv` has
              -- to be pushed through `hinner` as well as through the goal.
              by_cases hrv : isRev nm
              · simp only [hrv, ite_true]
                exact lowerReadyUC_reverse _ (by simpa only [hrv, ite_true] using hinner)
              · simp only [hrv, Bool.false_eq_true, ite_false]
                simpa only [hrv, Bool.false_eq_true, ite_false] using hinner
          | none => simp only; rfl
      | cif cq b => exact ih env b h
      | ctrl q b => exact ctrlRz_instantiate genv aenv n env b h
      | embed o b => exact ih env b h
      | ite p a b =>
          have hf : lowerReadyUC a = true ∧ lowerReadyUC b = true := by
            have := h; simp only [lowerReadyUC, Bool.and_eq_true] at this; exact this
          show lowerReadyUC (if p.eval env aenv then Circ.instantiate genv aenv n env a
                             else Circ.instantiate genv aenv n env b) = true
          by_cases hp : p.eval env aenv
          · rw [ite_eq_left hp]; exact ih env a hf.1
          · rw [ite_eq_right hp]; exact ih env b hf.2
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
      -- a record parity whose body does not read the binder instantiates to one node over the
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
          split
          · exact ih _ b hb
          · rfl

/-- **An instantiated program lowers.**  If the gadget bodies and the program are `lowerReadyUC` and
the fuel leaves no `call`, the instantiated program lowers at every offset.

`hcall`, which says that the fuel sufficed, is a hypothesis and is not proved here. For a concrete
program it can be discharged by evaluation. A general bound would need the call depth of the
library, where the recursive readers (`unaryQROMSeg`, `unaryQROMSegCoh`) decrease their address
depth `d` at each call. -/
theorem instantiated_program_lowers (genv : GadgetEnv) (aenv : ArrEnv) (dim : Nat)
    (hlib : ∀ d ∈ genv, lowerReadyUC d.body = true)
    (fuel : Nat) (env : VarEnv) (c : Circ) (hc : lowerReadyUC c = true)
    (hcall : (Circ.instantiate genv aenv fuel env c).hasCall = false) (off : Nat) :
    ((Circ.instantiate genv aenv fuel env c).toBaseCom aenv dim env off).isSome = true :=
  lowerReady_sound dim aenv _
    (lowerReady_of_lowerReadyUC _ (lowerReadyUC_instantiate genv aenv hlib fuel env c hc) hcall)
    env off

/-! ## §2. `comReady` is not a sound guard for the lowering

The `.ctrl` arm of `toBaseCom` goes through the Core control compiler (`Com.control?`,
Core/ControlCompile.lean §4; the arm is in `GateLangLower.lean`), so a controlled `H` lowers
(`ctrlH_toBaseCom_isSome` below). The guard is unsound because the arm refuses a body whose
lowering carries a measurement (a controlled measurement is not a controlled unitary), and
`comReady`'s `.ctrl` arm accepts `.measure` bodies.  The witness below is that program.

A statement about a lowered program therefore needs an `isSome` fact about that program (§1e), not
`comReady`. -/

/-- A Hadamard under a quantum control. -/
private def ctrlH : Circ := .ctrl (.lit 0) (.H (.lit 1))

/-- **`comReady` accepts it.** -/
theorem ctrlH_comReady : ctrlH.comReady = true := rfl

/-- **…and the lowering accepts it too**, through the control compiler.  The guard
    `0 ∉ support(H 1)` is discharged definitionally at offset 0. -/
theorem ctrlH_toBaseCom_isSome (dim : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (ctrlH.toBaseCom aenv dim env 0).isSome = true := rfl

/-- The witness body: a measurement under a quantum control.  `comReady`'s `.ctrl` arm only asks
    `b.comReady`, and `.measure` is `comReady`; but the lowering refuses a measured body under a
    control (`Com.control?`'s `meas` arm is `none`). -/
private def ctrlMeas : Circ := .ctrl (.lit 0) (.measure (.lit 1) (.lit 1))

/-- **`comReady` accepts it.** -/
theorem ctrlMeas_comReady : ctrlMeas.comReady = true := rfl

/-- **…but the lowering refuses it** — controlled measurement is not a controlled unitary. -/
theorem ctrlMeas_toBaseCom_none (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ctrlMeas.toBaseCom aenv dim env off = none := rfl

/-- **`comReady` does not imply that the lowering succeeds**, so it must not be used to justify a
total lowering. -/
theorem comReady_not_sound :
    ¬ (∀ (c : Circ) (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat),
        c.comReady = true → (c.toBaseCom aenv dim env off).isSome = true) := by
  intro h
  have := h ctrlMeas 4 [] [] 0 ctrlMeas_comReady
  rw [ctrlMeas_toBaseCom_none 4 [] [] 0] at this
  exact absurd this (by decide)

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
