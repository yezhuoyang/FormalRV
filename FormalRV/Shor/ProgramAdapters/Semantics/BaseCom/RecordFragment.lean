/-
  FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordFragment
  ══════════════════════════════════════════════════════════════
  ★★★★★★ **THE CARRIER, NOT THE PHYSICS, WAS THE OBSTRUCTION.**

  `CircMzFragment.dSem`'s carrier is `(Nat → Bool) → (Nat → Bool)` — a POINT MAP.  A RECORDED
  release keeps its outcome, so one input basis state maps to TWO weighted outputs.  A point map
  cannot express that, and that — not physics — is why `gLoop3Step`'s limb 6 left the fragment.

  This module generalises the carrier to a finitely-supported weighted list of basis states
  (`RDist = List (ℝ × (Nat → Bool))`) and re-proves the channel theorem on the FF rail, where the
  classical record lives ON WIRES (`recBase + slot`) and therefore stays inside the state.

  ⚠ CARRIER CHANGED FROM THE BRIEF'S SUGGESTION, deliberately and cheaply: the brief proposed
  `(Nat → Bool) → ℝ`.  A `List (ℝ × (Nat → Bool))` needs no `DecidableEq (Nat → Bool)`, no
  finite-support side condition and no `Finset` construction, and its `rMass` is a plain `List.sum`.
  Same content, far less Lean.

  ⚠ SECOND DEVIATION FROM THE BRIEF, and it is a CORRECTION: the brief's `measure q c` arm splits
  1/2–1/2.  That is FALSE on the FF rail for a bare `.measure`: on a BASIS input `Com.meas` branches
  DETERMINISTICALLY (`CircMeasuredRailBridge.c_eval_meas_pureOf`).  The split comes from the `H`, not
  from the measurement.  So the bare `.measure` arm here is an exact POINT map — XOR-exact, needing
  no record-clear hypothesis — and the 1/2–1/2 split lives in the RECOGNISED RELEASE CELL arm, where
  the `H` is.

  ⚠ SCOPE: 14 of the 18 `Circ` constructors are covered; `H` alone, `forRangeH`, `call`, `inv`,
  `prim` and a general (non-phase) `ctrl` are REFUSED by the guard, not silently mishandled.

  ★ THIRD: the release arm is proved for an ARBITRARY record bit `f (recBase+s)`, not only for a
  clear record.  That matters structurally: `seq` composes through intermediate states in which the
  record is ALREADY SET (that is the whole point of a record), so a clear-record hypothesis would not
  survive composition.  The `b0 = false` case is `RecordedRelease.ff_mxAtCell_records_and_releases`,
  reused; the `b0 = true` case (where the release FAILS to release — the guard fires on both
  branches) is proved here and is itself the attributable evidence that `RecBandClear` is real.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordedRelease
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.RecordFragment

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf c_eval_embedU_pureOf)
open FormalRV.Shor.ProgramAdapters.CircBaseComFF (toBaseComFF)
open FormalRV.Shor.ProgramAdapters.RecordedRelease (mxAtCell toBaseComFF_mxAtCell h_branch_density
  ff_mxAtCell_records_and_releases)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dSem dFrag dSafe leaf_channel rz_channel_pureOf
  cphase_channel_pureOf dPhase pSafe pSafe_channel_id mxRzCell isMz isMx isMxRz isMz_eq_some
  isMx_eq_some isMxRz_eq_some pSafeB pSafeB_iff)
open FormalRV.BQAlgo
open FormalRV.Arithmetic (shiftGate)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE RECOGNISER — and the slot check the shape probe was missing

⚠ `RecordedRelease.isMxAt` is a SHAPE PROBE: it matches `.seq (.H q) (.seq (.measure _ s) (.cif _
(.X _)))` and throws the measure slot, the cif slot and the reset wire away without comparing them.
A fragment guard built on it would fire on `H q ; measure q s ; cif t (X u)` with `s ≠ t` — a
circuit whose conditional reads a record NOBODY WROTE — and the channel theorem below would be
FALSE on it.  `isMxAtS` checks the whole term against `mxAtCell q s`, exactly as
`CircMzFragment.isMxRz` checks its four index positions. -/

/-- Recognise the RECORDED X-basis release `mxAtCell q s = H q ⨾ measure q s ⨾ cif s (X q)`, for ANY
    slot `s` — including `s ≠ q`, which is what the frozen `gidneyModAddBackRec` limb does and what
    every `CircMzFragment` recogniser refuses. -/
def isMxAtS : Circ → Option (GExpr × GExpr)
  | .seq (.H q) (.seq (.measure q1 s1) (.cif s2 (.X q2))) =>
      if Circ.seq (Circ.H q) (Circ.seq (Circ.measure q1 s1) (Circ.cif s2 (Circ.X q2)))
          = mxAtCell q s1 then some (q, s1) else none
  | _ => none

theorem isMxAtS_mxAtCell (q s : GExpr) : isMxAtS (mxAtCell q s) = some (q, s) := by
  show (if mxAtCell q s = mxAtCell q s then some (q, s) else none) = some (q, s)
  rw [if_pos rfl]

/-- Inversion: the recogniser fires only on a literal recorded release. -/
theorem isMxAtS_eq_some {c : Circ} {q s : GExpr} (h : isMxAtS c = some (q, s)) :
    c = mxAtCell q s := by
  unfold isMxAtS at h
  split at h
  · next q0 q1 s1 s2 q2 =>
      split at h
      · next heq =>
          have hq : q0 = q := congrArg Prod.fst (Option.some.inj h)
          have hs : s1 = s := congrArg Prod.snd (Option.some.inj h)
          subst hq; subst hs
          exact heq
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ### §1b. ★★★★★★ THE SECOND ARM — the PHASE-FIXUP release `mx_rz`, at an ARBITRARY slot

`isMxAtS` requires a BARE `.X q` under the `cif`.  The frozen `lookupPP` release
(`powerProductRelease`) puts a DIAGONAL FIXUP in front of it — `cif s (P ⨾ X q)` — and that one
constructor is the ONLY reason `dFragR` refused `gLoop3StepOn`  (measured: `whyR = ["H(bare)"]`,
one occurrence, `P = CZ (pp+S) (addr+i)`, `dPhase P = true`).

⚠ Two soundness requirements, both discharged below rather than assumed:
* every index position is compared, exactly as `isMxAtS` does — a recogniser that fired on a
  mismatched `(measure slot, cif slot, reset wire)` triple would make §5's channel equation FALSE;
* `dPhase P` is REQUIRED.  A fixup that moves amplitude is not invisible on the diagonal, and the
  state action below (identical to the bare arm's) would be wrong for it. -/

/-- The `mx_rz` release with the slot named SEPARATELY from the wire.  At `s = q` this is exactly
    `CircMzFragment.mxRzCell q P`; the frozen `lookupPP` release is that instance. -/
def mxRzAtCell (q s : GExpr) (P : Circ) : Circ :=
  Circ.seq (Circ.H q) (Circ.seq (Circ.measure q s) (Circ.cif s (Circ.seq P (Circ.X q))))

theorem mxRzAtCell_at_slot_eq_wire (q : GExpr) (P : Circ) : mxRzAtCell q q P = mxRzCell q P := rfl

/-- Recognise the phase-fixup release, returning the wire, the slot AND the fixup.  ⚠ The `if`
    compares the WHOLE term against `mxRzAtCell q s1 P`, so the measure slot, the `cif` slot and the
    reset wire must agree; and `dPhase P` is a second, independent gate. -/
def isMxRzAtS : Circ → Option (GExpr × GExpr × Circ)
  | .seq (.H q) (.seq (.measure q1 s1) (.cif s2 (.seq P (.X q2)))) =>
      if Circ.seq (Circ.H q) (Circ.seq (Circ.measure q1 s1) (Circ.cif s2 (Circ.seq P (Circ.X q2))))
          = mxRzAtCell q s1 P then
        (if dPhase P = true then some (q, s1, P) else none)
      else none
  | _ => none

theorem isMxRzAtS_mxRzAtCell (q s : GExpr) (P : Circ) (hP : dPhase P = true) :
    isMxRzAtS (mxRzAtCell q s P) = some (q, s, P) := by
  show (if mxRzAtCell q s P = mxRzAtCell q s P
        then (if dPhase P = true then some (q, s, P) else none) else none) = some (q, s, P)
  rw [if_pos rfl, if_pos hP]

/-- Inversion: the recogniser fires only on a literal `mx_rz` cell WITH an admissible fixup. -/
theorem isMxRzAtS_eq_some {c : Circ} {q s : GExpr} {P : Circ}
    (h : isMxRzAtS c = some (q, s, P)) : c = mxRzAtCell q s P ∧ dPhase P = true := by
  unfold isMxRzAtS at h
  split at h
  · next q0 q1 s1 s2 P0 q2 =>
      split at h
      · next heq =>
          split at h
          · next hp =>
              have hq : q0 = q := congrArg (fun t => t.1) (Option.some.inj h)
              have hs : s1 = s := congrArg (fun t => t.2.1) (Option.some.inj h)
              have hP : P0 = P := congrArg (fun t => t.2.2) (Option.some.inj h)
              subst hq; subst hs; subst hP
              exact ⟨heq, hp⟩
          · exact absurd h (by simp)
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ### The two recognisers are DISJOINT — proved, not assumed

`isMxAtS` wants a bare `.X q` under the `cif`; `isMxRzAtS` wants `.seq P (.X q)`.  Those shapes
exclude each other, so neither can fire where the other does — for EVERY `c`, not only on the two
literal cells.  This is what makes the order of the arms in `dSemR`/`dSafeR` irrelevant. -/

theorem isMxRzAtS_none_of_mxAtCell (q s : GExpr) : isMxRzAtS (mxAtCell q s) = none := rfl

theorem isMxAtS_none_of_mxRzAtCell (q s : GExpr) (P : Circ) : isMxAtS (mxRzAtCell q s P) = none :=
  rfl

/-- ★★★★★ **PAIRWISE DISJOINT, ∀ `c`.** -/
theorem recognisers_disjoint (c : Circ) :
    (∀ q s, isMxAtS c = some (q, s) → isMxRzAtS c = none)
    ∧ (∀ q s P, isMxRzAtS c = some (q, s, P) → isMxAtS c = none) := by
  refine ⟨fun q s h => ?_, fun q s P h => ?_⟩
  · rw [isMxAtS_eq_some h]; exact isMxRzAtS_none_of_mxAtCell q s
  · rw [(isMxRzAtS_eq_some h).1]; exact isMxAtS_none_of_mxRzAtCell q s P

/-- ★ **ONE RECOGNISER FOR BOTH CELLS.**  `dSemR`, `dSafeR` and `dFragR` consult this; the state
    action of the two cells is the SAME (a `dPhase` fixup is invisible on the diagonal — that is
    §4b's content), so only the wire and the slot are returned here. -/
def isReleaseS (c : Circ) : Option (GExpr × GExpr) :=
  match isMxAtS c with
  | some (q, s) => some (q, s)
  | none => match isMxRzAtS c with
            | some (q, s, _) => some (q, s)
            | none => none

/-- The fixup a recognised release carries — `Circ.skip` for the bare cell. -/
def releaseBody (c : Circ) : Circ :=
  match isMxRzAtS c with
  | some (_, _, P) => P
  | none => Circ.skip

theorem isReleaseS_of_mxAtS {c : Circ} {q s : GExpr} (h : isMxAtS c = some (q, s)) :
    isReleaseS c = some (q, s) := by
  show (match isMxAtS c with
        | some (r, t) => some (r, t)
        | none => match isMxRzAtS c with | some (r, t, _) => some (r, t) | none => none) = _
  rw [h]

theorem isReleaseS_of_mxRzAtS {c : Circ} {q s : GExpr} {P : Circ}
    (h : isMxRzAtS c = some (q, s, P)) : isReleaseS c = some (q, s) := by
  have h0 : isMxAtS c = none := (recognisers_disjoint c).2 q s P h
  show (match isMxAtS c with
        | some (r, t) => some (r, t)
        | none => match isMxRzAtS c with | some (r, t, _) => some (r, t) | none => none) = _
  rw [h0, h]

theorem isReleaseS_none {c : Circ} (h0 : isMxAtS c = none) (h1 : isMxRzAtS c = none) :
    isReleaseS c = none := by
  show (match isMxAtS c with
        | some (r, t) => some (r, t)
        | none => match isMxRzAtS c with | some (r, t, _) => some (r, t) | none => none) = _
  rw [h0, h1]

theorem releaseBody_of_mxRzAtS {c : Circ} {q s : GExpr} {P : Circ}
    (h : isMxRzAtS c = some (q, s, P)) : releaseBody c = P := by
  show (match isMxRzAtS c with | some (_, _, R) => R | none => Circ.skip) = _
  rw [h]

theorem releaseBody_of_mxAtS {c : Circ} {q s : GExpr} (h : isMxAtS c = some (q, s)) :
    releaseBody c = Circ.skip := by
  show (match isMxRzAtS c with | some (_, _, R) => R | none => Circ.skip) = _
  rw [(recognisers_disjoint c).1 q s h]

theorem isReleaseS_mxAtCell (q s : GExpr) : isReleaseS (mxAtCell q s) = some (q, s) :=
  isReleaseS_of_mxAtS (isMxAtS_mxAtCell q s)

theorem isReleaseS_mxRzAtCell (q s : GExpr) (P : Circ) (hP : dPhase P = true) :
    isReleaseS (mxRzAtCell q s P) = some (q, s) :=
  isReleaseS_of_mxRzAtS (isMxRzAtS_mxRzAtCell q s P hP)

/-! ## §2. THE CARRIER — a weighted list of basis states -/

/-- A finitely-supported sub-probability distribution over basis labels. -/
abbrev RDist : Type := List (ℝ × (Nat → Bool))

/-- The density matrix a distribution denotes. -/
def rMass (dim : Nat) (l : RDist) : DensityMat dim :=
  (l.map (fun p => ((p.1 : ℝ) : ℂ) • pureOf dim p.2)).sum

/-- Distribution bind — the convolution `seq` needs. -/
def rBind (l : RDist) (k : (Nat → Bool) → RDist) : RDist :=
  l.flatMap (fun p => (k p.2).map (fun r => (p.1 * r.1, r.2)))

theorem rMass_nil (dim : Nat) : rMass dim [] = 0 := rfl

theorem rMass_cons (dim : Nat) (p : ℝ × (Nat → Bool)) (l : RDist) :
    rMass dim (p :: l) = ((p.1 : ℂ)) • pureOf dim p.2 + rMass dim l := rfl

theorem rMass_point (dim : Nat) (f : Nat → Bool) : rMass dim [((1 : ℝ), f)] = pureOf dim f := by
  rw [rMass_cons, rMass_nil]
  simp

theorem rMass_append (dim : Nat) (l1 l2 : RDist) :
    rMass dim (l1 ++ l2) = rMass dim l1 + rMass dim l2 := by
  induction l1 with
  | nil => rw [List.nil_append, rMass_nil, zero_add]
  | cons p t ih => rw [List.cons_append, rMass_cons, rMass_cons, ih, add_assoc]

theorem rMass_smul_map (dim : Nat) (w : ℝ) (l : RDist) :
    rMass dim (l.map (fun r => (w * r.1, r.2))) = ((w : ℂ)) • rMass dim l := by
  induction l with
  | nil => simp [rMass_nil]
  | cons p t ih =>
      rw [List.map_cons, rMass_cons, rMass_cons, ih, smul_add, smul_smul]
      push_cast
      rfl

/-- ★★★★★ **THE LINEARITY STEP** — a channel applied to a distribution is the distribution of the
    channel's action, provided the channel is known on every basis state. -/
theorem c_eval_rMass (dim : Nat) (B : BaseCom dim) (l : RDist) (k : (Nat → Bool) → RDist)
    (hk : ∀ g, c_eval B (pureOf dim g) = rMass dim (k g)) :
    c_eval B (rMass dim l) = rMass dim (rBind l k) := by
  induction l with
  | nil => rw [rMass_nil, BaseCom.c_eval_zero]; rfl
  | cons p t ih =>
      rw [rMass_cons, BaseCom.c_eval_add, BaseCom.c_eval_smul, hk p.2, ih]
      show _ = rMass dim (((k p.2).map (fun r => (p.1 * r.1, r.2))) ++ rBind t k)
      rw [rMass_append, rMass_smul_map]

/-! ## §3. THE SEMANTICS, THE GUARD AND THE WIRE CONDITIONS -/

/-- ★★★★★★ **THE RELEASE CELL'S STATE ACTION** — two half-weight branches sharing a data label,
    distinguished by the record wire.  `b0 = f (recBase+s)` is the record's PRIOR value.

⚠ The SAME distribution serves BOTH release arms.  That is not an assumption: §4's
`ff_release_rz_general` proves it for the phase-fixup cell, and the reason is that a `dPhase` body
fixes every basis state (`pSafe_channel_id`), so it is invisible between the measurement and the
reset. -/
def releaseDist (aenv : ArrEnv) (recBase off : Nat) (env : VarEnv) (q s : GExpr)
    (f : Nat → Bool) : RDist :=
  [((1 : ℝ)/2, update f (off + q.eval env aenv) (f (recBase + s.eval env aenv))),
   ((1 : ℝ)/2, update (update f (off + q.eval env aenv) (f (recBase + s.eval env aenv)))
                (recBase + s.eval env aenv) (! f (recBase + s.eval env aenv)))]

/-- ★★★★★★ **THE RECORD-AWARE CARRIER.**  `recBase` is the record band's base, exactly as in
    `toBaseComFF`.  Total, and therefore lossy off the fragment — `dFragR` is the guard. -/
def dSemR (aenv : ArrEnv) (recBase : Nat) : Nat → Circ → VarEnv → (Nat → Bool) → RDist
  | _, .skip, _, f => [(1, f)]
  | off, .X q, env, f => [(1, Gate.applyNat (shiftGate off (Gate.X (q.eval env aenv))) f)]
  | off, .CX a b, env, f =>
      [(1, Gate.applyNat (shiftGate off (Gate.CX (a.eval env aenv) (b.eval env aenv))) f)]
  | off, .CCX a b c, env, f =>
      [(1, Gate.applyNat (shiftGate off
        (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))) f)]
  | _, .H _, _, f => [(1, f)]
  | _, .Rz _ _, _, f => [(1, f)]
  -- ★ EXACT, and a POINT map: on a basis state the measurement outcome is `f (off+q)`, and the
  --   record wire is XORed with it.  No record-clear hypothesis anywhere.
  | off, .measure q c, env, f =>
      [(1, if f (off + q.eval env aenv)
           then update f (recBase + c.eval env aenv) (! f (recBase + c.eval env aenv))
           else f)]
  | _, .prim _ _, _, f => [(1, f)]
  | _, .call _ _ _, _, f => [(1, f)]
  | off, .ctrl _ b, env, f => dSemR aenv recBase off b env f
  -- a record parity is outside `dFragR` (stated on elaborated `cif` chains)
  | _, .cifPar _ _ _ _ _, _, f => [(1, f)]
  -- ★ THE RECORD FEEDS BACK: the guard reads the RECORD wire `recBase + c`, not `off + c`.
  | off, .cif c b, env, f =>
      if f (recBase + c.eval env aenv) then dSemR aenv recBase off b env f else [(1, f)]
  | off, .embed o b, env, f => dSemR aenv recBase (off + o.eval env aenv) b env f
  | off, .ite p a b, env, f =>
      if p.eval env aenv then dSemR aenv recBase off a env f else dSemR aenv recBase off b env f
  | off, .seq a b, env, f =>
      match isReleaseS (Circ.seq a b) with
      -- ★★★★★★ THE ARM A POINT MAP CANNOT HOLD — and it now covers BOTH release cells.
      | some (q, s) => releaseDist aenv recBase off env q s f
      | none => rBind (dSemR aenv recBase off a env f) (fun g => dSemR aenv recBase off b env g)
  | off, .forRange v lo hi b, env, f =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => rBind acc (fun g => dSemR aenv recBase off b ((v, lo.eval env aenv + k) :: env) g))
        [(1, f)]
  | off, .forRangeH v lo hi b, env, f =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc => rBind acc (fun g => dSemR aenv recBase off b ((v, lo.eval env aenv + k) :: env) g))
        [(1, f)]
  | off, .forRangeDown v hi b, env, f =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => rBind acc (fun g => dSemR aenv recBase off b ((v, k) :: env) g))
        [(1, f)]

/-- The record-aware fragment guard.

⚠ SCOPE, stated rather than hidden: `.forRangeH` is REFUSED.  `dSemR` has an arm for it, but
`toBaseComFF` builds it with a `foldr` rather than the `foldl` of the other two loops, so §4b's fold
lemma does not serve it and the soundness theorem below does not cover it.  A guard that admitted
what the theorem does not prove would be exactly the vacuity trap this repo keeps hitting.
⇒ `dFragR` is therefore INCOMPARABLE with `dFrag`: WIDER on the recorded release, on the bare
`.measure` and on record-guarded `cif`; NARROWER on `.forRangeH` only. -/
def dFragR : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .measure _ _ => true
  | .cif _ b => dFragR b
  | .ite _ a b => dFragR a && dFragR b
  | .embed _ b => dFragR b
  | .seq a b => (isReleaseS (Circ.seq a b)).isSome || (dFragR a && dFragR b)
  | .forRange _ _ _ b => dFragR b
  | .forRangeDown _ _ b => dFragR b
  | _ => false

/-- Wire conditions on the FF rail.  ⚠ Two arms genuinely differ from `CircMzFragment.dSafe`:
    `.measure` now needs its RECORD wire in range, and `.cif`'s guard bound is on `recBase + c`
    rather than `off + c`. -/
def dSafeR (dim recBase : Nat) : Nat → Circ → VarEnv → ArrEnv → Prop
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
  | off, .measure q c, env, aenv =>
      off + q.eval env aenv < dim ∧ recBase + c.eval env aenv < dim
  | off, .cif c b, env, aenv =>
      recBase + c.eval env aenv < dim ∧ dSafeR dim recBase off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then dSafeR dim recBase off a env aenv
      else dSafeR dim recBase off b env aenv
  | off, .embed o b, env, aenv => dSafeR dim recBase (off + o.eval env aenv) b env aenv
  | off, .seq a b, env, aenv =>
      match isReleaseS (Circ.seq a b) with
      -- ⚠ THE FOURTH CONJUNCT IS THE NEW ARM'S OBLIGATION: the phase fixup's own wire conditions.
      --   For the BARE cell `releaseBody = Circ.skip` and this degenerates to `0 < dim`.
      | some (q, s) =>
          off + q.eval env aenv < dim ∧ recBase + s.eval env aenv < dim
            ∧ off + q.eval env aenv ≠ recBase + s.eval env aenv
            ∧ pSafe dim off (releaseBody (Circ.seq a b)) env aenv
      | none => dSafeR dim recBase off a env aenv ∧ dSafeR dim recBase off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
        dSafeR dim recBase off b ((v, lo.eval env aenv + k) :: env) aenv
  | off, .forRangeDown v hi b, env, aenv =>
      0 < dim ∧ ∀ k, k < hi.eval env aenv → dSafeR dim recBase off b ((v, k) :: env) aenv
  | _, _, _, _ => False

/-! ### The `.seq` equations as rewrite rules -/

theorem dSemR_seq_release {a b : Circ} {q s : GExpr} (aenv : ArrEnv) (recBase : Nat) (env : VarEnv)
    (off : Nat) (h : isReleaseS (Circ.seq a b) = some (q, s)) (f : Nat → Bool) :
    dSemR aenv recBase off (Circ.seq a b) env f = releaseDist aenv recBase off env q s f := by
  show (match isReleaseS (Circ.seq a b) with
        | some (r, t) => releaseDist aenv recBase off env r t f
        | none => _) = _
  rw [h]

theorem dSemR_seq_none {a b : Circ} (aenv : ArrEnv) (recBase : Nat) (env : VarEnv) (off : Nat)
    (h : isReleaseS (Circ.seq a b) = none) (f : Nat → Bool) :
    dSemR aenv recBase off (Circ.seq a b) env f
      = rBind (dSemR aenv recBase off a env f)
          (fun g => dSemR aenv recBase off b env g) := by
  show (match isReleaseS (Circ.seq a b) with
        | some (r, t) => releaseDist aenv recBase off env r t f
        | none => rBind (dSemR aenv recBase off a env f)
                    (fun g => dSemR aenv recBase off b env g)) = _
  rw [h]

theorem dSafeR_seq_release {a b : Circ} {q s : GExpr} (dim recBase : Nat) (env : VarEnv)
    (aenv : ArrEnv) (off : Nat) (h : isReleaseS (Circ.seq a b) = some (q, s)) :
    dSafeR dim recBase off (Circ.seq a b) env aenv
      = (off + q.eval env aenv < dim ∧ recBase + s.eval env aenv < dim
          ∧ off + q.eval env aenv ≠ recBase + s.eval env aenv
          ∧ pSafe dim off (releaseBody (Circ.seq a b)) env aenv) := by
  show (match isReleaseS (Circ.seq a b) with
        | some (r, t) =>
            off + r.eval env aenv < dim ∧ recBase + t.eval env aenv < dim
              ∧ off + r.eval env aenv ≠ recBase + t.eval env aenv
              ∧ pSafe dim off (releaseBody (Circ.seq a b)) env aenv
        | none => dSafeR dim recBase off a env aenv ∧ dSafeR dim recBase off b env aenv) = _
  rw [h]

theorem dSafeR_seq_none {a b : Circ} (dim recBase : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (h : isReleaseS (Circ.seq a b) = none) :
    dSafeR dim recBase off (Circ.seq a b) env aenv
      = (dSafeR dim recBase off a env aenv ∧ dSafeR dim recBase off b env aenv) := by
  show (match isReleaseS (Circ.seq a b) with
        | some (r, t) =>
            off + r.eval env aenv < dim ∧ recBase + t.eval env aenv < dim
              ∧ off + r.eval env aenv ≠ recBase + t.eval env aenv
              ∧ pSafe dim off (releaseBody (Circ.seq a b)) env aenv
        | none => dSafeR dim recBase off a env aenv ∧ dSafeR dim recBase off b env aenv) = _
  rw [h]

theorem dFragR_seq_release {a b : Circ} {q s : GExpr}
    (h : isReleaseS (Circ.seq a b) = some (q, s)) : dFragR (Circ.seq a b) = true := by
  show ((isReleaseS (Circ.seq a b)).isSome || (dFragR a && dFragR b)) = true
  rw [h]
  rfl

theorem dFragR_seq_of {a b : Circ} (ha : dFragR a = true) (hb : dFragR b = true) :
    dFragR (Circ.seq a b) = true := by
  show ((isReleaseS (Circ.seq a b)).isSome || (dFragR a && dFragR b)) = true
  rw [ha, hb, Bool.and_self, Bool.or_true]

/-! ## §4. ★★★★★★ THE RELEASE CELL AT AN ARBITRARY RECORD BIT

`RecordedRelease.ff_mxAtCell_records_and_releases` assumes `f (recBase+s) = false`.  That hypothesis
CANNOT be carried through `seq` — after one release the record wire is set, and the next cell sees a
dirty band.  So the arm is proved here for both values of the record bit.

⚠ AND THE TWO CASES ARE GENUINELY DIFFERENT PHYSICS.  At `b0 = false` the cell releases the wire
(both branches carry `off+q = 0`).  At `b0 = true` the guard fires on the branch it should not and
the wire ends at `1` in BOTH branches — the release FAILS.  That is `RecBandClear`'s content, here
as an equation rather than as a `#guard`. -/

theorem ff_release_general (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q s : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + s.eval env aenv < dim)
    (hne : off + q.eval env aenv ≠ recBase + s.eval env aenv) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (mxAtCell q s) env off = some C
      ∧ c_eval C (pureOf dim f) = rMass dim (releaseDist aenv recBase off env q s f) := by
  have hrj : ¬ (recBase + s.eval env aenv = off + q.eval env aenv) := fun h => hne h.symm
  refine ⟨_, toBaseComFF_mxAtCell aenv dim recBase off env q s, ?_⟩
  show _ = rMass dim
      [((1 : ℝ)/2, update f (off + q.eval env aenv) (f (recBase + s.eval env aenv))),
       ((1 : ℝ)/2, update (update f (off + q.eval env aenv) (f (recBase + s.eval env aenv)))
                    (recBase + s.eval env aenv) (! f (recBase + s.eval env aenv)))]
  have hmass : ∀ g h : Nat → Bool,
      rMass dim [((1 : ℝ)/2, g), ((1 : ℝ)/2, h)]
        = ((1 : ℂ)/2) • pureOf dim g + ((1 : ℂ)/2) • pureOf dim h := by
    intro g h
    rw [rMass_cons, rMass_cons, rMass_nil, add_zero]
    push_cast
    rfl
  by_cases hb : f (recBase + s.eval env aenv) = true
  · -- ⚠ THE DIRTY-RECORD CASE: the guard fires on both branches and the wire is NOT released.
    rw [hmass, hb]
    have hru : (update f (off + q.eval env aenv) true) (recBase + s.eval env aenv) = true := by
      simp [update, hrj, hb]
    have hX : c_eval (Com.embedU (BaseUCom.X (recBase + s.eval env aenv) : BaseUCom dim))
          (pureOf dim (update f (off + q.eval env aenv) true))
        = pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) false) := by
      refine c_eval_embedU_pureOf dim _ _ _ ?_
      rw [f_to_vec_X_uc_eval dim _ hrec _]
      congr 1
      funext i
      by_cases hi : i = recBase + s.eval env aenv
      · subst hi; simp [update, hrj, hb]
      · simp [update, hi]
    have hmid : c_eval (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (recBase + s.eval env aenv))) Com.cskip)
          (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim)) (pureOf dim f))
        = ((1 : ℂ)/2) • pureOf dim (update (update f (off + q.eval env aenv) true)
              (recBase + s.eval env aenv) false)
          + ((1 : ℂ)/2) • pureOf dim (update f (off + q.eval env aenv) false) := by
      rw [BaseCom.c_eval_meas, h_branch_density dim _ hq f true, h_branch_density dim _ hq f false,
        BaseCom.c_eval_skip, BaseCom.c_eval_smul, hX]
    have hg1 : c_eval (Com.meas (recBase + s.eval env aenv)
          (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)
          (pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) false))
        = pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) false) := by
      rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
        if_neg (by simp [update])]
      exact BaseCom.c_eval_skip _
    have hg0 : c_eval (Com.meas (recBase + s.eval env aenv)
          (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)
          (pureOf dim (update f (off + q.eval env aenv) false))
        = pureOf dim (update f (off + q.eval env aenv) true) := by
      rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
        if_pos (by simp [update, hrj, hb])]
      refine c_eval_embedU_pureOf dim _ _ _ ?_
      rw [f_to_vec_X_uc_eval dim _ hq _]
      congr 1
      funext i
      by_cases hi : i = off + q.eval env aenv
      · subst hi; simp [update]
      · simp [update, hi]
    rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq, hmid, BaseCom.c_eval_add,
      BaseCom.c_eval_smul, BaseCom.c_eval_smul, hg1, hg0]
    exact add_comm _ _
  · -- THE CLEAN CASE: reuse the already-proved theorem.
    simp only [Bool.not_eq_true] at hb
    obtain ⟨C, hC, hv⟩ :=
      ff_mxAtCell_records_and_releases dim recBase off aenv env q s f hq hrec hne hb
    have hCC := Option.some.inj (hC.symm.trans (toBaseComFF_mxAtCell aenv dim recBase off env q s))
    rw [hCC] at hv
    rw [hv, hmass, hb]
    simp

/-! ## §4b. ★★★★★★ THE NEW ARM — the PHASE-FIXUP release, and why its state action is the SAME

The claim "a `dPhase` fixup is invisible on the density rail" is VERIFIED here, not assumed:

* §4b.1 `toBaseComFF_eq_toBaseCom_of_dPhase` — on the six `dPhase` constructors the FF rail and the
  ordinary rail emit the SAME `BaseCom`.  (They must: none of those constructors touches a record.)
* §4b.2 `ffPhase_channel_id` — hence `CircMzFragment.pSafe_channel_id` transfers, and a fixup's FF
  channel FIXES every `pureOf`.
* §4b.3 `ff_release_rz_general` — so the cell's third stage acts exactly as the bare reset does, and
  the resulting distribution is LITERALLY `releaseDist`, the same term the bare arm produces. -/

/-- ★★★★ The two lowerings AGREE on the phase sub-language. -/
theorem toBaseComFF_eq_toBaseCom_of_dPhase (aenv : ArrEnv) (dim recBase : Nat) :
    ∀ (c : Circ), dPhase c = true → ∀ (env : VarEnv) (off : Nat),
      toBaseComFF aenv dim recBase c env off = c.toBaseCom aenv dim env off := by
  intro c
  induction c with
  | skip => intro _ _ _; rfl
  | Rz q k => intro _ _ _; rfl
  | ctrl q bb ihb =>
      intro hp env off
      cases bb
      case Rz t k => rfl
      all_goals exact absurd hp (by simp [dPhase])
  | seq a b iha ihb =>
      intro hp env off
      have hp' := (Bool.and_eq_true _ _).mp hp
      show (match toBaseComFF aenv dim recBase a env off, toBaseComFF aenv dim recBase b env off with
            | some x, some y => some (Com.useq x y) | _, _ => none)
          = (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y) | _, _ => none)
      rw [iha hp'.1 env off, ihb hp'.2 env off]
  | ite p a b iha ihb =>
      intro hp env off
      have hp' := (Bool.and_eq_true _ _).mp hp
      show (if p.eval env aenv then toBaseComFF aenv dim recBase a env off
            else toBaseComFF aenv dim recBase b env off)
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off)
      by_cases hpe : p.eval env aenv
      · rw [if_pos hpe, if_pos hpe]; exact iha hp'.1 env off
      · rw [if_neg hpe, if_neg hpe]; exact ihb hp'.2 env off
  | forRange v lo hi b ihb =>
      intro hp env off
      show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun acc k => match acc,
                  toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off with
                | some x, some y => some (Com.useq x y) | _, _ => none) (some Com.cskip)
          = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun acc k => match acc,
                  b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
                | some x, some y => some (Com.useq x y) | _, _ => none) (some Com.cskip)
      have hfun : (fun (acc : Option (BaseCom dim)) (k : Nat) => match acc,
                  toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off with
                | some x, some y => some (Com.useq x y) | _, _ => none)
          = (fun (acc : Option (BaseCom dim)) (k : Nat) => match acc,
                  b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
                | some x, some y => some (Com.useq x y) | _, _ => none) := by
        funext acc k
        rw [ihb hp ((v, lo.eval env aenv + k) :: env) off]
      exact congrArg
        (fun F => List.foldl F (some Com.cskip)
          (List.range (hi.eval env aenv - lo.eval env aenv))) hfun
  | X _ | CX _ _ | CCX _ _ _ | H _ | measure _ _ | cif _ _ | cifPar _ _ _ _ _ | prim _ _ | call _ _
  | embed _ _ | forRangeH _ _ _ _ | forRangeDown _ _ _ =>
      intro hp; exact absurd hp (by simp [dPhase])

/-- ★★★★★ A phase fixup's FF channel FIXES every basis state. -/
theorem ffPhase_channel_id (dim : Nat) (P : Circ) (hP : dPhase P = true)
    (aenv : ArrEnv) (recBase : Nat) (env : VarEnv) (off : Nat) (hs : pSafe dim off P env aenv) :
    ∃ Pc : BaseCom dim, toBaseComFF aenv dim recBase P env off = some Pc
      ∧ ∀ f : Nat → Bool, c_eval Pc (pureOf dim f) = pureOf dim f := by
  obtain ⟨C, hC, hv⟩ := pSafe_channel_id dim P hP aenv env off hs
  exact ⟨C, by rw [toBaseComFF_eq_toBaseCom_of_dPhase aenv dim recBase P hP env off]; exact hC, hv⟩

/-- ★★★★★★ **THE NEW ARM'S CHANNEL.**  The phase-fixup release has EXACTLY the bare release's
    state action — `releaseDist`, the same term — at an arbitrary record bit.

⚠ `hP`/`hps` are load-bearing: without them `Pc` is an arbitrary command and the two `hg` steps
below are false.  §7's `isMxRzAtS_rejects_moving_body` is the attributable control. -/
theorem ff_release_rz_general (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q s : GExpr) (P : Circ) (f : Nat → Bool)
    (hP : dPhase P = true)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + s.eval env aenv < dim)
    (hne : off + q.eval env aenv ≠ recBase + s.eval env aenv)
    (hps : pSafe dim off P env aenv) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (mxRzAtCell q s P) env off = some C
      ∧ c_eval C (pureOf dim f) = rMass dim (releaseDist aenv recBase off env q s f) := by
  obtain ⟨Pc, hPc, hPv⟩ := ffPhase_channel_id dim P hP aenv recBase env off hps
  have hrj : ¬ (recBase + s.eval env aenv = off + q.eval env aenv) := fun h => hne h.symm
  -- The FF lowering, with the fixup in front of the reset.
  have hbody : toBaseComFF aenv dim recBase (Circ.cif s (Circ.seq P (Circ.X q))) env off
      = some (Com.meas (recBase + s.eval env aenv)
          (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip) := by
    show (match (match toBaseComFF aenv dim recBase P env off,
                       toBaseComFF aenv dim recBase (Circ.X q) env off with
                 | some x, some y => some (Com.useq x y) | _, _ => none) with
          | some b' => some (Com.meas (recBase + s.eval env aenv) b' Com.cskip)
          | none => none) = _
    rw [hPc]
    rfl
  have hlow : toBaseComFF aenv dim recBase (mxRzAtCell q s P) env off
      = some (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
          (Com.useq
            (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (recBase + s.eval env aenv))) Com.cskip)
            (Com.meas (recBase + s.eval env aenv)
              (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip))) := by
    show (match toBaseComFF aenv dim recBase (Circ.H q) env off,
                (match toBaseComFF aenv dim recBase (Circ.measure q s) env off,
                       toBaseComFF aenv dim recBase (Circ.cif s (Circ.seq P (Circ.X q))) env off with
                 | some x, some y => some (Com.useq x y) | _, _ => none) with
          | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hbody]
    rfl
  refine ⟨_, hlow, ?_⟩
  show _ = rMass dim
      [((1 : ℝ)/2, update f (off + q.eval env aenv) (f (recBase + s.eval env aenv))),
       ((1 : ℝ)/2, update (update f (off + q.eval env aenv) (f (recBase + s.eval env aenv)))
                    (recBase + s.eval env aenv) (! f (recBase + s.eval env aenv)))]
  have hmass : ∀ g h : Nat → Bool,
      rMass dim [((1 : ℝ)/2, g), ((1 : ℝ)/2, h)]
        = ((1 : ℂ)/2) • pureOf dim g + ((1 : ℂ)/2) • pureOf dim h := by
    intro g h
    rw [rMass_cons, rMass_cons, rMass_nil, add_zero]
    push_cast
    rfl
  by_cases hb : f (recBase + s.eval env aenv) = true
  · -- THE DIRTY-RECORD CASE
    rw [hmass, hb]
    have hX : c_eval (Com.embedU (BaseUCom.X (recBase + s.eval env aenv) : BaseUCom dim))
          (pureOf dim (update f (off + q.eval env aenv) true))
        = pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) false) := by
      refine c_eval_embedU_pureOf dim _ _ _ ?_
      rw [f_to_vec_X_uc_eval dim _ hrec _]
      congr 1
      funext i
      by_cases hi : i = recBase + s.eval env aenv
      · subst hi; simp [update, hrj, hb]
      · simp [update, hi]
    have hmid : c_eval (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (recBase + s.eval env aenv))) Com.cskip)
          (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim)) (pureOf dim f))
        = ((1 : ℂ)/2) • pureOf dim (update (update f (off + q.eval env aenv) true)
              (recBase + s.eval env aenv) false)
          + ((1 : ℂ)/2) • pureOf dim (update f (off + q.eval env aenv) false) := by
      rw [BaseCom.c_eval_meas, h_branch_density dim _ hq f true, h_branch_density dim _ hq f false,
        BaseCom.c_eval_skip, BaseCom.c_eval_smul, hX]
    have hg1 : c_eval (Com.meas (recBase + s.eval env aenv)
          (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)
          (pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) false))
        = pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) false) := by
      rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
        if_neg (by simp [update])]
      exact BaseCom.c_eval_skip _
    have hg0 : c_eval (Com.meas (recBase + s.eval env aenv)
          (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)
          (pureOf dim (update f (off + q.eval env aenv) false))
        = pureOf dim (update f (off + q.eval env aenv) true) := by
      rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
        if_pos (by simp [update, hrj, hb]), BaseCom.c_eval_useq,
        hPv (update f (off + q.eval env aenv) false)]
      refine c_eval_embedU_pureOf dim _ _ _ ?_
      rw [f_to_vec_X_uc_eval dim _ hq _]
      congr 1
      funext i
      by_cases hi : i = off + q.eval env aenv
      · subst hi; simp [update]
      · simp [update, hi]
    rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq, hmid, BaseCom.c_eval_add,
      BaseCom.c_eval_smul, BaseCom.c_eval_smul, hg1, hg0]
    exact add_comm _ _
  · -- THE CLEAN CASE
    simp only [Bool.not_eq_true] at hb
    rw [hmass, hb]
    have hX : c_eval (Com.embedU (BaseUCom.X (recBase + s.eval env aenv) : BaseUCom dim))
          (pureOf dim (update f (off + q.eval env aenv) true))
        = pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) true) := by
      refine c_eval_embedU_pureOf dim _ _ _ ?_
      rw [f_to_vec_X_uc_eval dim _ hrec _]
      congr 1
      funext i
      by_cases hi : i = recBase + s.eval env aenv
      · subst hi; simp [update, hrj, hb]
      · simp [update, hi]
    have hmid : c_eval (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (recBase + s.eval env aenv))) Com.cskip)
          (c_eval (Com.embedU (BaseUCom.H (off + q.eval env aenv) : BaseUCom dim)) (pureOf dim f))
        = ((1 : ℂ)/2) • pureOf dim (update (update f (off + q.eval env aenv) true)
              (recBase + s.eval env aenv) true)
          + ((1 : ℂ)/2) • pureOf dim (update f (off + q.eval env aenv) false) := by
      rw [BaseCom.c_eval_meas, h_branch_density dim _ hq f true, h_branch_density dim _ hq f false,
        BaseCom.c_eval_skip, BaseCom.c_eval_smul, hX]
    have hg1 : c_eval (Com.meas (recBase + s.eval env aenv)
          (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)
          (pureOf dim (update (update f (off + q.eval env aenv) true)
            (recBase + s.eval env aenv) true))
        = pureOf dim (update (update f (off + q.eval env aenv) false)
            (recBase + s.eval env aenv) true) := by
      rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
        if_pos (by simp [update]), BaseCom.c_eval_useq,
        hPv (update (update f (off + q.eval env aenv) true) (recBase + s.eval env aenv) true)]
      refine c_eval_embedU_pureOf dim _ _ _ ?_
      rw [f_to_vec_X_uc_eval dim _ hq _]
      congr 1
      funext i
      by_cases hi : i = off + q.eval env aenv
      · subst hi; simp [update, hne]
      · by_cases hk : i = recBase + s.eval env aenv
        · subst hk; simp [update, hrj]
        · simp [update, hi, hk]
    have hg0 : c_eval (Com.meas (recBase + s.eval env aenv)
          (Com.useq Pc (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip)
          (pureOf dim (update f (off + q.eval env aenv) false))
        = pureOf dim (update f (off + q.eval env aenv) false) := by
      rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hrec _ _ _,
        if_neg (by simp [update, hrj, hb])]
      exact BaseCom.c_eval_skip _
    rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq, hmid, BaseCom.c_eval_add,
      BaseCom.c_eval_smul, BaseCom.c_eval_smul, hg1, hg0]
    exact add_comm _ _

/-! ## §4c. ★★★★★ THE FOLD — one lemma serving both `foldl` loop constructors

`toBaseComFF`'s `forRange` / `forRangeDown` arms both `List.foldl` an `Option (BaseCom dim)`
accumulator, and `dSemR`'s mirror `foldl`s an `RDist` accumulator through `rBind`.  The two folds
are locked together by generalising BOTH accumulators and inducting on the index list. -/

theorem foldl_channel_rMass (dim : Nat) (aenv : ArrEnv) (recBase off : Nat) (b : Circ)
    (E : Nat → VarEnv) :
    ∀ (L : List Nat) (A : BaseCom dim) (d : (Nat → Bool) → RDist),
      (∀ k ∈ L, ∃ Bk : BaseCom dim, toBaseComFF aenv dim recBase b (E k) off = some Bk
          ∧ ∀ g, c_eval Bk (pureOf dim g) = rMass dim (dSemR aenv recBase off b (E k) g)) →
      (∀ f, c_eval A (pureOf dim f) = rMass dim (d f)) →
      ∃ C : BaseCom dim,
        L.foldl (fun acc k =>
            match acc, toBaseComFF aenv dim recBase b (E k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) (some A) = some C
        ∧ ∀ f, c_eval C (pureOf dim f)
            = rMass dim (L.foldl
                (fun acc k => rBind acc (fun g => dSemR aenv recBase off b (E k) g)) (d f)) := by
  intro L
  induction L with
  | nil => intro A d _ hA; exact ⟨A, rfl, hA⟩
  | cons k t ih =>
      intro A d hall hA
      obtain ⟨Bk, hBk, hBv⟩ := hall k (List.mem_cons_self)
      obtain ⟨C, hC, hCv⟩ := ih (Com.useq A Bk)
        (fun f => rBind (d f) (fun g => dSemR aenv recBase off b (E k) g))
        (fun j hj => hall j (List.mem_cons_of_mem _ hj))
        (fun f => by rw [BaseCom.c_eval_useq, hA f]; exact c_eval_rMass dim Bk _ _ hBv)
      refine ⟨C, ?_, hCv⟩
      show (t.foldl _ (match (some A : Option (BaseCom dim)),
              toBaseComFF aenv dim recBase b (E k) off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none)) = some C
      rw [hBk]; exact hC

/-! ## §5. ★★★★★★ THE SOUNDNESS THEOREM

⚠ ARMS COVERED, exactly (14 of the 18 `Circ` constructors): `skip`, `X`, `CX`, `CCX`, `Rz`, `ctrl`
(controlled phase only), `measure`, `cif`, `ite`, `embed`, `forRange`, `forRangeDown`, and `seq` —
the last in BOTH forms, the RECOGNISED RECORDED RELEASE and the generic convolution.
⚠ ARMS NOT COVERED, and REFUSED by `dFragR` so that nothing here is vacuous on them: `H` (alone),
`forRangeH` (a `foldr`, see §4b), `call`, `inv`, `prim`, and a general (non-phase) `ctrl`.

★ NO record-clear hypothesis and NO restriction on `f`: the statement is `∀ f`. -/
theorem dFragR_channel_dSemR (dim recBase : Nat) (hd : 0 < dim) :
    ∀ c : Circ, dFragR c = true →
      ∀ (aenv : ArrEnv) (env : VarEnv) (off : Nat), dSafeR dim recBase off c env aenv →
        ∃ C : BaseCom dim, toBaseComFF aenv dim recBase c env off = some C
          ∧ ∀ f : Nat → Bool,
              c_eval C (pureOf dim f) = rMass dim (dSemR aenv recBase off c env f) := by
  intro c
  induction c with
  | cifPar _ _ _ _ _ _ => intro h; exact absurd h (by simp [dFragR])
  | skip =>
      intro _ aenv env off hs
      refine ⟨Com.cskip, rfl, fun f => ?_⟩
      rw [show dSemR aenv recBase off Circ.skip env f = [((1 : ℝ), f)] from rfl, rMass_point]
      exact leaf_channel dim hd aenv Circ.skip rfl env off Gate.I rfl hs _ rfl f
  | X q =>
      intro _ aenv env off hs
      refine ⟨Com.embedU (BaseUCom.X (off + q.eval env aenv)), rfl, fun f => ?_⟩
      rw [show dSemR aenv recBase off (Circ.X q) env f
            = [((1 : ℝ), Gate.applyNat (shiftGate off (Gate.X (q.eval env aenv))) f)] from rfl,
        rMass_point]
      exact leaf_channel dim hd aenv (Circ.X q) rfl env off (Gate.X (q.eval env aenv)) rfl hs _ rfl f
  | CX a b =>
      intro _ aenv env off hs
      obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)), rfl,
        fun f => ?_⟩
      rw [show dSemR aenv recBase off (Circ.CX a b) env f
            = [((1 : ℝ), Gate.applyNat (shiftGate off
                (Gate.CX (a.eval env aenv) (b.eval env aenv))) f)] from rfl, rMass_point]
      refine leaf_channel dim hd aenv (Circ.CX a b) rfl env off
        (Gate.CX (a.eval env aenv) (b.eval env aenv)) rfl ?_ _ rfl f
      exact ⟨by omega, by omega, by omega⟩
  | CCX a b c =>
      intro _ aenv env off hs
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
      refine ⟨_, rfl, fun f => ?_⟩
      rw [show dSemR aenv recBase off (Circ.CCX a b c) env f
            = [((1 : ℝ), Gate.applyNat (shiftGate off
                (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))) f)] from rfl,
        rMass_point]
      refine leaf_channel dim hd aenv (Circ.CCX a b c) rfl env off
        (Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv)) rfl ?_ _ rfl f
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | H q => intro hfrag _ _ _ _; exact absurd hfrag (by simp [dFragR])
  | Rz q k =>
      intro _ aenv env off hs
      refine ⟨Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
        (off + q.eval env aenv)), rfl, fun f => ?_⟩
      rw [show dSemR aenv recBase off (Circ.Rz q k) env f = [((1 : ℝ), f)] from rfl, rMass_point]
      exact rz_channel_pureOf dim _ hs _ f
  | measure q cc =>
      intro _ aenv env off hs
      obtain ⟨hq, hr⟩ := hs
      refine ⟨_, rfl, fun f => ?_⟩
      rw [show dSemR aenv recBase off (Circ.measure q cc) env f
            = [((1 : ℝ), if f (off + q.eval env aenv)
                 then update f (recBase + cc.eval env aenv) (! f (recBase + cc.eval env aenv))
                 else f)] from rfl, rMass_point,
        FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hq _ _ f]
      by_cases h : f (off + q.eval env aenv) = true
      · rw [if_pos h, if_pos h]
        exact c_eval_embedU_pureOf dim _ _ _ (f_to_vec_X_uc_eval dim _ hr f)
      · simp only [Bool.not_eq_true] at h
        rw [if_neg (by simp [h]), if_neg (by simp [h])]
        exact BaseCom.c_eval_skip _
  | prim n args => intro hfrag _ _ _ _; exact absurd hfrag (by simp [dFragR])
  | call n args => intro hfrag _ _ _ _; exact absurd hfrag (by simp [dFragR])
  | ctrl q bb ihb =>
      intro hfrag aenv env off hs
      cases bb
      case Rz t k =>
          obtain ⟨h1, h2, h3⟩ := hs
          refine ⟨Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
            (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))), rfl, fun f => ?_⟩
          rw [show dSemR aenv recBase off (Circ.ctrl q (Circ.Rz t k)) env f = [((1 : ℝ), f)] from rfl,
            rMass_point]
          exact cphase_channel_pureOf dim _ _ h1 h2 (by omega) _ f
      all_goals exact absurd hfrag (by simp [dFragR])
  | cif cc bb ihb =>
      intro hfrag aenv env off hs
      obtain ⟨hc, hbs⟩ : recBase + cc.eval env aenv < dim
        ∧ dSafeR dim recBase off bb env aenv := hs
      obtain ⟨B, hB, hBv⟩ := ihb hfrag aenv env off hbs
      refine ⟨Com.meas (recBase + cc.eval env aenv) B Com.cskip, ?_, fun f => ?_⟩
      · show (match toBaseComFF aenv dim recBase bb env off with
              | some b' => some (Com.meas (recBase + cc.eval env aenv) b' Com.cskip)
              | none => none) = _
        rw [hB]
      · rw [show dSemR aenv recBase off (Circ.cif cc bb) env f
              = (if f (recBase + cc.eval env aenv) then dSemR aenv recBase off bb env f
                 else [((1 : ℝ), f)]) from rfl,
          FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim _ hc _ _ f]
        by_cases h : f (recBase + cc.eval env aenv) = true
        · rw [if_pos h, if_pos h]; exact hBv f
        · simp only [Bool.not_eq_true] at h
          rw [if_neg (by simp [h]), if_neg (by simp [h]), rMass_point]
          exact BaseCom.c_eval_skip _
  | embed o bb ihb =>
      intro hfrag aenv env off hs
      obtain ⟨B, hB, hBv⟩ := ihb hfrag aenv env (off + o.eval env aenv) hs
      exact ⟨B, hB, hBv⟩
  | ite p aa bb iha ihb =>
      intro hfrag aenv env off hs
      have hfa : dFragR aa = true ∧ dFragR bb = true := by
        have : (dFragR aa && dFragR bb) = true := hfrag
        exact ⟨(Bool.and_eq_true _ _).mp this |>.1, (Bool.and_eq_true _ _).mp this |>.2⟩
      by_cases hp : p.eval env aenv
      · have hs' : dSafeR dim recBase off aa env aenv := by
          have h0 : (if p.eval env aenv then dSafeR dim recBase off aa env aenv
                     else dSafeR dim recBase off bb env aenv) := hs
          rw [if_pos hp] at h0; exact h0
        obtain ⟨A, hA, hAv⟩ := iha hfa.1 aenv env off hs'
        refine ⟨A, ?_, fun f => ?_⟩
        · show (if p.eval env aenv then toBaseComFF aenv dim recBase aa env off
                else toBaseComFF aenv dim recBase bb env off) = _
          rw [if_pos hp]; exact hA
        · rw [show dSemR aenv recBase off (Circ.ite p aa bb) env f
                = (if p.eval env aenv then dSemR aenv recBase off aa env f
                   else dSemR aenv recBase off bb env f) from rfl, if_pos hp]
          exact hAv f
      · have hs' : dSafeR dim recBase off bb env aenv := by
          have h0 : (if p.eval env aenv then dSafeR dim recBase off aa env aenv
                     else dSafeR dim recBase off bb env aenv) := hs
          rw [if_neg hp] at h0; exact h0
        obtain ⟨B, hB, hBv⟩ := ihb hfa.2 aenv env off hs'
        refine ⟨B, ?_, fun f => ?_⟩
        · show (if p.eval env aenv then toBaseComFF aenv dim recBase aa env off
                else toBaseComFF aenv dim recBase bb env off) = _
          rw [if_neg hp]; exact hB
        · rw [show dSemR aenv recBase off (Circ.ite p aa bb) env f
                = (if p.eval env aenv then dSemR aenv recBase off aa env f
                   else dSemR aenv recBase off bb env f) from rfl, if_neg hp]
          exact hBv f
  | seq aa bb iha ihb =>
      intro hfrag aenv env off hs
      -- ★ THREE cases now: the bare release, the PHASE-FIXUP release, and the generic convolution.
      cases hcell : isMxAtS (Circ.seq aa bb) with
      | some qs =>
          obtain ⟨q, s⟩ := qs
          have hrel : isReleaseS (Circ.seq aa bb) = some (q, s) := isReleaseS_of_mxAtS hcell
          have hshape : Circ.seq aa bb = mxAtCell q s := isMxAtS_eq_some hcell
          have hb := (dSafeR_seq_release dim recBase env aenv off hrel) ▸ hs
          obtain ⟨C, hC, _⟩ := ff_release_general dim recBase off aenv env q s (fun _ => false)
            hb.1 hb.2.1 hb.2.2.1
          refine ⟨C, by rw [hshape]; exact hC, fun f => ?_⟩
          obtain ⟨C2, hC2, hv2⟩ := ff_release_general dim recBase off aenv env q s f
            hb.1 hb.2.1 hb.2.2.1
          have hCC : C2 = C := by rw [hC2] at hC; exact Option.some.inj hC
          rw [← hCC, hv2, dSemR_seq_release aenv recBase env off hrel f]
      | none =>
        cases hrz : isMxRzAtS (Circ.seq aa bb) with
        | some qsP =>
            obtain ⟨q, s, P⟩ := qsP
            have hrel : isReleaseS (Circ.seq aa bb) = some (q, s) := isReleaseS_of_mxRzAtS hrz
            obtain ⟨hshape, hP⟩ := isMxRzAtS_eq_some hrz
            have hb := (dSafeR_seq_release dim recBase env aenv off hrel) ▸ hs
            have hbody : releaseBody (Circ.seq aa bb) = P := releaseBody_of_mxRzAtS hrz
            rw [hbody] at hb
            obtain ⟨C, hC, _⟩ := ff_release_rz_general dim recBase off aenv env q s P
              (fun _ => false) hP hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
            refine ⟨C, by rw [hshape]; exact hC, fun f => ?_⟩
            obtain ⟨C2, hC2, hv2⟩ := ff_release_rz_general dim recBase off aenv env q s P f
              hP hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
            have hCC : C2 = C := by rw [hC2] at hC; exact Option.some.inj hC
            rw [← hCC, hv2, dSemR_seq_release aenv recBase env off hrel f]
        | none =>
            have hrel : isReleaseS (Circ.seq aa bb) = none := isReleaseS_none hcell hrz
            have hfa : dFragR aa = true ∧ dFragR bb = true := by
              have h0 : ((isReleaseS (Circ.seq aa bb)).isSome
                  || (dFragR aa && dFragR bb)) = true := hfrag
              rw [hrel] at h0
              simp only [Option.isSome_none, Bool.false_or] at h0
              exact ⟨(Bool.and_eq_true _ _).mp h0 |>.1, (Bool.and_eq_true _ _).mp h0 |>.2⟩
            have hsa : dSafeR dim recBase off aa env aenv ∧ dSafeR dim recBase off bb env aenv :=
              (dSafeR_seq_none dim recBase env aenv off hrel) ▸ hs
            obtain ⟨A, hA, hAv⟩ := iha hfa.1 aenv env off hsa.1
            obtain ⟨B, hB, hBv⟩ := ihb hfa.2 aenv env off hsa.2
            refine ⟨Com.useq A B, ?_, fun f => ?_⟩
            · show (match toBaseComFF aenv dim recBase aa env off,
                          toBaseComFF aenv dim recBase bb env off with
                    | some x, some y => some (Com.useq x y)
                    | _, _ => none) = _
              rw [hA, hB]
            · rw [BaseCom.c_eval_useq, hAv f, dSemR_seq_none aenv recBase env off hrel f]
              exact c_eval_rMass dim B _ _ hBv
  | forRange v lo hi bb ihb =>
      intro hfrag aenv env off hs
      obtain ⟨_, hk⟩ : 0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          dSafeR dim recBase off bb ((v, lo.eval env aenv + k) :: env) aenv := hs
      obtain ⟨C, hC, hCv⟩ := foldl_channel_rMass dim aenv recBase off bb
        (fun k => (v, lo.eval env aenv + k) :: env)
        (List.range (hi.eval env aenv - lo.eval env aenv)) Com.cskip (fun f => [((1 : ℝ), f)])
        (fun k hkm => ihb hfrag aenv _ off (hk k (List.mem_range.mp hkm)))
        (fun f => by rw [rMass_point]; exact BaseCom.c_eval_skip _)
      exact ⟨C, hC, hCv⟩
  | forRangeH v lo hi bb ihb => intro hfrag _ _ _ _; exact absurd hfrag (by simp [dFragR])
  | forRangeDown v hi bb ihb =>
      intro hfrag aenv env off hs
      obtain ⟨_, hk⟩ : 0 < dim ∧ ∀ k, k < hi.eval env aenv →
          dSafeR dim recBase off bb ((v, k) :: env) aenv := hs
      obtain ⟨C, hC, hCv⟩ := foldl_channel_rMass dim aenv recBase off bb (fun k => (v, k) :: env)
        ((List.range (hi.eval env aenv)).reverse) Com.cskip (fun f => [((1 : ℝ), f)])
        (fun k hkm => ihb hfrag aenv _ off
          (hk k (List.mem_range.mp (List.mem_reverse.mp hkm))))
        (fun f => by rw [rMass_point]; exact BaseCom.c_eval_skip _)
      exact ⟨C, hC, hCv⟩

/-! ## §6. ANTI-DUPLICATION — where the new carrier AGREES with the old point map, and where it
CANNOT

⚠ THE ANSWER IS NOT "everywhere", and that is a FINDING rather than a failure.  On the FF rail the
record SURVIVES, so a cell that writes a record maps one basis state to TWO labels that differ on the
record wire.  `CircMzFragment.dSem` is a point map, so it cannot be that.  The honest statement is:

* on the RECORD-FREE sub-fragment (`dDet`), `dSemR` IS a point mass, and its label is exactly `dSem`;
* at `Circ.mz q` — which BOTH guards accept — the two disagree, measurably: `dSemR` has length 2. -/

/-- The record-free sub-fragment: no `measure`, no `cif`, no release cell. -/
def dDet : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .ite _ a b => dDet a && dDet b
  | .embed _ b => dDet b
  | .seq a b => dDet a && dDet b
  | _ => false

/-- On a record-free `.seq` NONE of the five release recognisers can fire: all five require the head
    to be a `.measure` or an `.H`, and `dDet` admits neither. -/
theorem recognisers_none_of_dDet {a b : Circ} (h : dDet (Circ.seq a b) = true) :
    isMxAtS (Circ.seq a b) = none
      ∧ isMxRzAtS (Circ.seq a b) = none
      ∧ FormalRV.Shor.ProgramAdapters.CircMzFragment.isMz (Circ.seq a b) = none
      ∧ FormalRV.Shor.ProgramAdapters.CircMzFragment.isMx (Circ.seq a b) = none
      ∧ FormalRV.Shor.ProgramAdapters.CircMzFragment.isMxRz (Circ.seq a b) = none := by
  have ha : dDet a = true := ((Bool.and_eq_true _ _).mp h).1
  cases a
  case H q => exact absurd ha (by simp [dDet])
  case measure q c => exact absurd ha (by simp [dDet])
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isReleaseS_none_of_dDet {a b : Circ} (h : dDet (Circ.seq a b) = true) :
    isReleaseS (Circ.seq a b) = none :=
  isReleaseS_none (recognisers_none_of_dDet h).1 (recognisers_none_of_dDet h).2.1

/-- ★★★★ **THE OLD CARRIER IS THE SPECIAL CASE — on the record-free sub-fragment.**  There `dSemR`
    is a POINT MASS whose single label is exactly `CircMzFragment.dSem`'s. -/
theorem dSemR_point_of_dDet (aenv : ArrEnv) (recBase : Nat) :
    ∀ (c : Circ), dDet c = true → ∀ (off : Nat) (env : VarEnv) (f : Nat → Bool),
      dSemR aenv recBase off c env f = [((1 : ℝ), dSem aenv off c env f)] := by
  intro c
  induction c with
  | cifPar _ _ _ _ _ _ => intro h; exact absurd h (by simp [dDet])
  | skip => intro _ off env f; rfl
  | X q => intro _ off env f; rfl
  | CX a b => intro _ off env f; rfl
  | CCX a b c => intro _ off env f; rfl
  | H q => intro h; exact absurd h (by simp [dDet])
  | Rz q k => intro _ off env f; rfl
  | measure q c => intro h; exact absurd h (by simp [dDet])
  | prim n args => intro h; exact absurd h (by simp [dDet])
  | call n args => intro h; exact absurd h (by simp [dDet])
  | ctrl q bb ihb =>
      intro h off env f
      cases bb
      case Rz t k => rfl
      all_goals exact absurd h (by simp [dDet])
  | cif cc bb ihb => intro h; exact absurd h (by simp [dDet])
  | embed o bb ihb =>
      intro h off env f
      exact ihb h (off + o.eval env aenv) env f
  | ite p aa bb iha ihb =>
      intro h off env f
      have h2 := (Bool.and_eq_true _ _).mp h
      show (if p.eval env aenv then dSemR aenv recBase off aa env f
            else dSemR aenv recBase off bb env f) = _
      by_cases hp : p.eval env aenv
      · rw [if_pos hp, iha h2.1 off env f]
        show _ = [((1 : ℝ), if p.eval env aenv then dSem aenv off aa env f
                            else dSem aenv off bb env f)]
        rw [if_pos hp]
      · rw [if_neg hp, ihb h2.2 off env f]
        show _ = [((1 : ℝ), if p.eval env aenv then dSem aenv off aa env f
                            else dSem aenv off bb env f)]
        rw [if_neg hp]
  | seq aa bb iha ihb =>
      intro h off env f
      have h2 := (Bool.and_eq_true _ _).mp h
      obtain ⟨_, _, hmz, hmx, hmxrz⟩ := recognisers_none_of_dDet h
      have hcell : isReleaseS (Circ.seq aa bb) = none := isReleaseS_none_of_dDet h
      rw [dSemR_seq_none aenv recBase env off hcell f, iha h2.1 off env f,
        FormalRV.Shor.ProgramAdapters.CircMzFragment.dSem_seq_none aenv env off hmz hmx hmxrz f]
      show rBind [((1 : ℝ), dSem aenv off aa env f)] _ = _
      rw [show rBind [((1 : ℝ), dSem aenv off aa env f)]
              (fun g => dSemR aenv recBase off bb env g)
            = (dSemR aenv recBase off bb env (dSem aenv off aa env f)).map
                (fun r => ((1 : ℝ) * r.1, r.2)) from by simp [rBind],
        ihb h2.2 off env (dSem aenv off aa env f)]
      simp
  | forRange v lo hi bb ihb => intro h; exact absurd h (by simp [dDet])
  | forRangeH v lo hi bb ihb => intro h; exact absurd h (by simp [dDet])
  | forRangeDown v hi bb ihb => intro h; exact absurd h (by simp [dDet])

/-! ## §7. ⚠★★★★★ ANTI-VACUITY — every new definition DISCRIMINATES -/

/-- ⚠★★★★★ **THE SLOT CHECK THE SHAPE PROBE WAS MISSING.**  On a cell whose measure slot (`1`) is
    NOT the slot its conditional reads (`2`), `RecordedRelease.isMxAt` still fires — it never
    compares them — while `isMxAtS` returns `none`.  A guard built on the probe would therefore admit
    a circuit whose conditional reads a record nobody wrote, and §5's channel equation would be false
    on it. -/
theorem isMxAtS_rejects_mismatched_slots :
    isMxAtS (Circ.seq (Circ.H (GExpr.lit 0))
        (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
          (Circ.cif (GExpr.lit 2) (Circ.X (GExpr.lit 0))))) = none
    ∧ FormalRV.Shor.ProgramAdapters.RecordedRelease.isMxAt
        (Circ.seq (Circ.H (GExpr.lit 0))
          (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
            (Circ.cif (GExpr.lit 2) (Circ.X (GExpr.lit 0)))))
      = some (GExpr.lit 0, GExpr.lit 1) := by
  refine ⟨?_, rfl⟩
  show (if Circ.seq (Circ.H (GExpr.lit 0))
          (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
            (Circ.cif (GExpr.lit 2) (Circ.X (GExpr.lit 0))))
        = mxAtCell (GExpr.lit 0) (GExpr.lit 1) then some (GExpr.lit 0, GExpr.lit 1) else none)
      = none
  refine if_neg ?_
  intro hh
  injection hh with _ h1
  injection h1 with _ h2
  injection h2 with h3 _
  exact absurd h3 (by simp)

/-- ★★★★★ **ITEM 4 — THE CELL IS ADMITTED, AND THE IMPROVEMENT IS ATTRIBUTABLE.**  `dFragR` accepts
    the recorded release at EVERY slot; `CircMzFragment.dFrag` — the record-blind guard — returns
    `false` on the very same term once the slot differs from the wire. -/
theorem dFragR_admits_the_cell (q s : GExpr) :
    dFragR (mxAtCell q s) = true
    ∧ dFrag (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) = false :=
  ⟨dFragR_seq_release (isReleaseS_mxAtCell q s), rfl⟩

/-- ★★★★★★ **THE NEW ARM ADMITS THE PHASE-FIXUP CELL** — at EVERY slot and for EVERY admissible
    fixup, and `CircMzFragment.dFrag` refuses the same term once the slot differs from the wire. -/
theorem dFragR_admits_the_rz_cell (q s : GExpr) (P : Circ) (hP : dPhase P = true) :
    dFragR (mxRzAtCell q s P) = true
    ∧ dFrag (mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.Rz (GExpr.lit 0) (GExpr.lit 0)))
        = false :=
  ⟨dFragR_seq_release (isReleaseS_mxRzAtCell q s P hP), rfl⟩

/-- ⚠★★★ **AND `dFragR` REFUSES THINGS** — a bare `H` (which `dSemR` erases to the identity while
    `toBaseComFF` emits a real Hadamard), a `call`, and every loop (§5 does not cover them). -/
theorem dFragR_discriminates :
    dFragR (Circ.H (GExpr.lit 0)) = false
    ∧ dFragR (Circ.call "f" [] MapExpr.idM) = false
    ∧ dFragR (Circ.forRangeH "i" (GExpr.lit 0) (GExpr.lit 4) Circ.skip) = false
    ∧ dFragR (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 4) (Circ.H (GExpr.lit 0))) = false
    ∧ dFragR (Circ.seq (Circ.H (GExpr.lit 0)) (Circ.X (GExpr.lit 1))) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **`dSafeR` IS NEITHER TRIVIALLY TRUE NOR TRIVIALLY FALSE** — the same cell is safe at
    `dim = 4` with the record band at `2`, and UNSAFE at `dim = 2`, where the record wire `3` does
    not exist. -/
theorem dSafeR_inhabited_and_refutable :
    dSafeR 4 2 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) [] []
    ∧ ¬ dSafeR 2 2 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) [] [] := by
  have hpos := dSafeR_seq_release (a := Circ.H (GExpr.lit 0))
    (b := Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
            (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0))))
    4 2 [] [] 0 (isReleaseS_mxAtCell (GExpr.lit 0) (GExpr.lit 1))
  have hneg := dSafeR_seq_release (a := Circ.H (GExpr.lit 0))
    (b := Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
            (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0))))
    2 2 [] [] 0 (isReleaseS_mxAtCell (GExpr.lit 0) (GExpr.lit 1))
  show dSafeR 4 2 0 (Circ.seq (Circ.H (GExpr.lit 0)) _) [] []
    ∧ ¬ dSafeR 2 2 0 (Circ.seq (Circ.H (GExpr.lit 0)) _) [] []
  rw [hpos, hneg]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show (0 : Nat) + 0 < 4
    norm_num
  · show (2 : Nat) + 1 < 4
    norm_num
  · show ¬ ((0 : Nat) + 0 = 2 + 1)
    norm_num
  · show (0 : Nat) < 4
    norm_num
  · rintro ⟨_, h2, _, _⟩
    exact absurd (show (2 : Nat) + 1 < 2 from h2) (by norm_num)

/-- ⚠★★★★★ **AND THE CARRIER CHANGE IS NECESSARY, MEASURED.**  On the recorded release `dSemR`
    returns a TWO-point distribution.  No point map can be that, so the generalisation is not
    decoration — it is what `CircMzFragment.dSem`'s type forbade. -/
theorem dSemR_release_is_not_a_point_mass (aenv : ArrEnv) (recBase off : Nat) (env : VarEnv)
    (q s : GExpr) (f : Nat → Bool) :
    (dSemR aenv recBase off (mxAtCell q s) env f).length = 2 := by
  show (dSemR aenv recBase off (Circ.seq (Circ.H q)
      (Circ.seq (Circ.measure q s) (Circ.cif s (Circ.X q)))) env f).length = 2
  rw [dSemR_seq_release aenv recBase env off (isReleaseS_mxAtCell q s) f]
  rfl

/-! ### §7b. ★★★★★ THE RECOGNISER FIRES AT THE FROZEN LIMB'S OWN INDICES

`gidneyModAddBackRec` (`Gidney2025Vocab.lean:187-195`) ends

    … ⨾ H (3*(bits+1)+2) ⨾ measure (3*(bits+1)+2) rslot ⨾ cif rslot (X (3*(bits+1)+2))

and `⨾` is `infixr` (`GateLang.lean:195`), so those last three statements ARE the right-nested term
`mxAtCell (3*(bits+1)+2) rslot` sitting as the tail of the limb.  The two controls below transcribe
that shape — an ARITHMETIC wire expression and a VARIABLE slot, not `lit` toys — and show (i) the
recogniser fires on it and (ii) `dFragR`'s structural recursion reaches it THROUGH A PREFIX, which
is how it would meet the limb.

⚠ NOT CLAIMED: that `dFragR (gLoop3StepOn …) = true`.  What still blocks it, precisely: the frozen
limbs are `Circ.call` nodes (`gc "…" […]`), which `dFragR` refuses and `toBaseComFF` sends to `none`,
so the step must be INLINED first; and any `.forRangeH` surviving the inlining is refused (§4b). -/

/-- The frozen limb's release wire, transcribed: `3*(bits+1)+2`. -/
def frozenReleaseWire : GExpr :=
  GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "bits") (GExpr.lit 1))) (GExpr.lit 2)

/-- ★★★★★ **THE FROZEN SHAPE IS RECOGNISED**, at the frozen wire expression and the frozen slot
    VARIABLE `rslot` — and `dFragR` still accepts it under a prefix, which is the position it
    actually occupies inside `gidneyModAddBackRec`. -/
theorem frozen_release_tail_is_recognised :
    isMxAtS (mxAtCell frozenReleaseWire (GExpr.var "rslot"))
      = some (frozenReleaseWire, GExpr.var "rslot")
    ∧ dFragR (Circ.seq (Circ.CX (GExpr.var "a") (GExpr.var "b"))
        (mxAtCell frozenReleaseWire (GExpr.var "rslot"))) = true := by
  exact ⟨isMxAtS_mxAtCell _ _,
    dFragR_seq_of (by rfl) (dFragR_admits_the_cell frozenReleaseWire (GExpr.var "rslot")).1⟩

/-! ### §7c. ⚠★★★★★ THE NEW ARM'S OWN ANTI-VACUITY CONTROLS

Four separate things could be wrong with `isMxRzAtS`, and each gets its own control:
its INDEX check, its `dPhase` check, its DISJOINTNESS from `isMxAtS`, and the monotonicity of
`dFragR` (adding a disjunct can only ADMIT more, so every old refusal is at risk). -/

/-- A shipped-shaped fixup: a `CZ`, which is what the frozen `powerProductRelease` carries. -/
def sampleFixup : Circ := Circ.ctrl (GExpr.lit 7) (Circ.Rz (GExpr.lit 8) (GExpr.lit 0))

theorem sampleFixup_dPhase : dPhase sampleFixup = true := rfl

/-- ⚠★★★★★ **CONTROL 1 — THE `cif` SLOT IS COMPARED.**  Measure slot `1`, conditional slot `2`:
    `isMxRzAtS` returns `none`.  A recogniser that fired here would send §4b's channel equation to a
    circuit whose conditional reads a record nobody wrote. -/
theorem isMxRzAtS_rejects_mismatched_cif_slot :
    isMxRzAtS (Circ.seq (Circ.H (GExpr.lit 0))
        (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
          (Circ.cif (GExpr.lit 2) (Circ.seq sampleFixup (Circ.X (GExpr.lit 0)))))) = none := by
  show (if Circ.seq (Circ.H (GExpr.lit 0))
          (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
            (Circ.cif (GExpr.lit 2) (Circ.seq sampleFixup (Circ.X (GExpr.lit 0)))))
        = mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) sampleFixup
        then (if dPhase sampleFixup = true then some (GExpr.lit 0, GExpr.lit 1, sampleFixup)
              else none)
        else none) = none
  refine if_neg ?_
  intro hh
  injection hh with _ h1
  injection h1 with _ h2
  injection h2 with h3 _
  exact absurd h3 (by simp)

/-- ⚠★★★★★ **CONTROL 2 — THE RESET WIRE IS COMPARED.**  The cell measures wire `0` but resets wire
    `5`: `isMxRzAtS` returns `none`.  Firing here would claim a release of a wire the cell never
    touched. -/
theorem isMxRzAtS_rejects_mismatched_reset_wire :
    isMxRzAtS (Circ.seq (Circ.H (GExpr.lit 0))
        (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
          (Circ.cif (GExpr.lit 1) (Circ.seq sampleFixup (Circ.X (GExpr.lit 5)))))) = none := by
  show (if Circ.seq (Circ.H (GExpr.lit 0))
          (Circ.seq (Circ.measure (GExpr.lit 0) (GExpr.lit 1))
            (Circ.cif (GExpr.lit 1) (Circ.seq sampleFixup (Circ.X (GExpr.lit 5)))))
        = mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) sampleFixup
        then (if dPhase sampleFixup = true then some (GExpr.lit 0, GExpr.lit 1, sampleFixup)
              else none)
        else none) = none
  refine if_neg ?_
  intro hh
  injection hh with _ h1
  injection h1 with _ h2
  injection h2 with _ h3
  injection h3 with _ h4
  injection h4 with h5
  exact absurd h5 (by simp)

/-- ⚠★★★★★★ **CONTROL 3 — A BODY THAT MOVES AMPLITUDE IS REJECTED.**  Two witnesses, separately:
    an `X` fixup and a `CX` fixup.  Neither is `dPhase`, so `isMxRzAtS` returns `none` — and
    therefore `dFragR` REFUSES the whole cell, which is the third conjunct.  Without the `dPhase`
    gate §4b's `ffPhase_channel_id` would be unavailable and the state action below would be false
    for these two circuits. -/
theorem isMxRzAtS_rejects_moving_body :
    isMxRzAtS (mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.X (GExpr.lit 3))) = none
    ∧ isMxRzAtS (mxRzAtCell (GExpr.lit 0) (GExpr.lit 1)
        (Circ.CX (GExpr.lit 3) (GExpr.lit 4))) = none
    ∧ dFragR (mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.X (GExpr.lit 3))) = false
    ∧ dFragR (mxRzAtCell (GExpr.lit 0) (GExpr.lit 1)
        (Circ.CX (GExpr.lit 3) (GExpr.lit 4))) = false := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · show (if mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.X (GExpr.lit 3))
          = mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.X (GExpr.lit 3))
          then (if dPhase (Circ.X (GExpr.lit 3)) = true
                then some (GExpr.lit 0, GExpr.lit 1, Circ.X (GExpr.lit 3)) else none)
          else none) = none
    rw [if_pos rfl]
    exact if_neg (by simp [dPhase])
  · show (if mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.CX (GExpr.lit 3) (GExpr.lit 4))
          = mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) (Circ.CX (GExpr.lit 3) (GExpr.lit 4))
          then (if dPhase (Circ.CX (GExpr.lit 3) (GExpr.lit 4)) = true
                then some (GExpr.lit 0, GExpr.lit 1, Circ.CX (GExpr.lit 3) (GExpr.lit 4))
                else none)
          else none) = none
    rw [if_pos rfl]
    exact if_neg (by simp [dPhase])

/-- ⚠★★★★★ **CONTROL 4 — THE TWO RECOGNISERS NEVER BOTH FIRE.**  Concretely on the two literal
    cells, and (`recognisers_disjoint`, §1b) for EVERY `c`.  So the order of the arms inside
    `isReleaseS` is immaterial and `dSemR`'s meaning does not depend on it. -/
theorem recognisers_disjoint_measured (q s : GExpr) :
    isMxRzAtS (mxAtCell q s) = none
    ∧ isMxAtS (mxRzAtCell q s sampleFixup) = none
    ∧ (isMxAtS (mxAtCell q s)).isSome = true
    ∧ (isMxRzAtS (mxRzAtCell q s sampleFixup)).isSome = true := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [isMxAtS_mxAtCell]; rfl
  · rw [isMxRzAtS_mxRzAtCell q s sampleFixup sampleFixup_dPhase]; rfl

/-! ### §7d. ★★★★★★ THE OLD FRAGMENT IS CONTAINED IN THE NEW ONE

⚠ This is the load-bearing bridge for the frozen column: every ∀-layout `dFrag` lemma the
Gidney-2025 adapter already proved transfers to `dFragR` for free.  It is NOT a weakening —
§7's controls show `dFragR` still refuses a bare `H`, a `call`, a `forRangeH` and a moving fixup.

★ NO side condition, and that is worth stating: `dFrag` cannot accept a `forRangeH` anywhere
(its own guard refuses it, and `dPhase` refuses it inside a fixup), so the one place where `dFragR`
is NARROWER than `dFrag` is unreachable from `dFrag c = true`. -/
theorem dFrag_le_dFragR : ∀ c : Circ, dFrag c = true → dFragR c = true := by
  intro c
  induction c with
  | cifPar _ _ _ _ _ _ => intro h; exact absurd h (by simp [dFrag])
  | skip => intro _; rfl
  | X q => intro _; rfl
  | CX a b => intro _; rfl
  | CCX a b c => intro _; rfl
  | H q => intro h; exact absurd h (by simp [dFrag])
  | Rz q k => intro _; rfl
  | measure q c => intro _; rfl
  | prim n args => intro h; exact absurd h (by simp [dFrag])
  | call n args => intro h; exact absurd h (by simp [dFrag])
  | ctrl q bb ihb =>
      intro h
      cases bb
      case Rz t k => rfl
      all_goals exact absurd h (by simp [dFrag])
  | cif cc bb ihb => intro h; exact ihb h
  | embed o bb ihb => intro h; exact ihb h
  | ite p aa bb iha ihb =>
      intro h
      have h2 := (Bool.and_eq_true _ _).mp h
      show (dFragR aa && dFragR bb) = true
      rw [iha h2.1, ihb h2.2]
      rfl
  | forRange v lo hi bb ihb => intro h; exact ihb h
  | forRangeH v lo hi bb ihb => intro h; exact absurd h (by simp [dFrag])
  | forRangeDown v hi bb ihb => intro h; exact ihb h
  | seq aa bb iha ihb =>
      intro h
      have h0 : ((isMz (Circ.seq aa bb)).isSome || (isMx (Circ.seq aa bb)).isSome
        || (match isMxRz (Circ.seq aa bb) with | some (_, P) => dPhase P | none => false)
        || (dFrag aa && dFrag bb)) = true := h
      rcases (Bool.or_eq_true _ _).mp h0 with h123 | h4
      · rcases (Bool.or_eq_true _ _).mp h123 with h12 | h3
        · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
          · -- `isMz` fired: `Circ.mz q` is accepted by `dFragR`'s generic `.seq` arm.
            cases hm : isMz (Circ.seq aa bb) with
            | none => rw [hm] at h1; exact absurd h1 (by simp)
            | some q =>
                have hs : Circ.seq aa bb = Circ.mz q := isMz_eq_some hm
                rw [hs]
                rfl
          · -- `isMx` fired: this is `mxAtCell q q`, which `isReleaseS` recognises.
            cases hm : isMx (Circ.seq aa bb) with
            | none => rw [hm] at h2; exact absurd h2 (by simp)
            | some q =>
                have hs : Circ.seq aa bb = Circ.seq (Circ.H q) (Circ.mz q) := isMx_eq_some hm
                rw [hs]
                exact dFragR_seq_release (isReleaseS_mxAtCell q q)
        · -- `isMxRz` fired WITH `dPhase`: this is `mxRzAtCell q q P`, the NEW arm.
          cases hm : isMxRz (Circ.seq aa bb) with
          | none => rw [hm] at h3; exact absurd h3 (by simp)
          | some qP =>
              obtain ⟨q, P⟩ := qP
              rw [hm] at h3
              have hs : Circ.seq aa bb = mxRzCell q P := isMxRz_eq_some hm
              rw [hs, ← mxRzAtCell_at_slot_eq_wire q P]
              exact dFragR_seq_release (isReleaseS_mxRzAtCell q q P h3)
      · have h5 := (Bool.and_eq_true _ _).mp h4
        exact dFragR_seq_of (iha h5.1) (ihb h5.2)


/-! ## §9. ★★★★★★ THE `dSafeR` COLUMN — the wire-condition half of `dFragR_channel_dSemR`

`dFragR_channel_dSemR` needs BOTH halves.  §5 and the adapter's `RecordedStepFragment` close the
SYNTACTIC half ∀ layout; this section builds the WIRE half, and it does so in the only two forms
that are honest about what is and is not transferable:

* §9a — a CONDITIONAL BRIDGE `dSafe → dSafeR`, gated on a syntactic side condition `recFree`.  ⚠ Its
  reach was MEASURED, not assumed, and the measurement is the finding: of `gLoop3Step`'s eight
  limbs only the FOUR `cxCascade`s are `recFree`.  `lookupPP`, `modAddSub`, `mxSweep` and
  `modAddBackRec` all carry a record and all fall outside it, so the bridge alone cannot assemble
  the gadget.  It is stated anyway because it IS the whole content of the record-free limbs.
* §9b — a REFLECTION `dSafeRB`/`dSafeRB_iff`, mirroring `CircMzFragment.dSafeB`/`dSafeB_iff` arm for
  arm.  This is what carries the four remaining limbs, at a concrete layout, by evaluation.

⚠ WHY THERE IS NO UNCONDITIONAL `dSafe → dSafeR`, restated as a fact rather than as an excuse:
`dSafe` has no record band at all, so it constrains `off + c.eval` where `dSafeR` constrains
`recBase + c.eval`, and it says NOTHING about `off + q ≠ recBase + s`.  At `recBase = 0` the second
of those is FALSE on the shipped gadget (§9c's collision control), so no unconditional bridge can
exist. -/

/-! ### §9a. THE CHEAP BRIDGE -/

/-- The syntactic side condition under which `dSafe` already says everything `dSafeR` wants: no
    `.measure`, no `.cif`, and — because every release recogniser demands an `.H` or a `.measure`
    head — no recognised release either.  ⚠ `.H` is refused as well; `dSafe`'s own catch-all is
    `False` there, so this loses nothing. -/
def recFree : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | .seq a b => recFree a && recFree b
  | .ite _ a b => recFree a && recFree b
  | .embed _ b => recFree b
  | .forRange _ _ _ b => recFree b
  | .forRangeDown _ _ b => recFree b
  | _ => false

/-- On a `recFree` `.seq` NONE of the five recognisers can fire: all five require the head to be a
    `.measure` or an `.H`, and `recFree` admits neither. -/
theorem recognisers_none_of_recFree {a b : Circ} (h : recFree (Circ.seq a b) = true) :
    isMxAtS (Circ.seq a b) = none
      ∧ isMxRzAtS (Circ.seq a b) = none
      ∧ isMz (Circ.seq a b) = none
      ∧ isMx (Circ.seq a b) = none
      ∧ isMxRz (Circ.seq a b) = none := by
  have ha : recFree a = true := ((Bool.and_eq_true _ _).mp h).1
  cases a
  case H q => exact absurd ha (by simp [recFree])
  case measure q c => exact absurd ha (by simp [recFree])
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ★★★★★ **THE CONDITIONAL BRIDGE.**  Every ∀-layout `_dSafe` lemma the adapter already proved
    transfers to `dSafeR` — for the record-free limbs, and for those only. -/
theorem dSafe_le_dSafeR (dim recBase : Nat) :
    ∀ (c : Circ), recFree c = true → ∀ (off : Nat) (env : VarEnv) (aenv : ArrEnv),
      dSafe dim off c env aenv → dSafeR dim recBase off c env aenv := by
  intro c
  induction c with
  | cifPar _ _ _ _ _ _ => intro hr; exact absurd hr (by simp [recFree])
  | skip => intro _ off env aenv h; exact h
  | X q => intro _ off env aenv h; exact h
  | CX a b => intro _ off env aenv h; exact h
  | CCX a b c => intro _ off env aenv h; exact h
  | Rz q k => intro _ off env aenv h; exact h
  | H q => intro hr; exact absurd hr (by simp [recFree])
  | measure q c => intro hr; exact absurd hr (by simp [recFree])
  | cif cc bb ihb => intro hr; exact absurd hr (by simp [recFree])
  | prim n args => intro hr; exact absurd hr (by simp [recFree])
  | call n args => intro hr; exact absurd hr (by simp [recFree])
  | forRangeH v lo hi bb ihb => intro hr; exact absurd hr (by simp [recFree])
  | ctrl q bb ihb =>
      intro hr off env aenv h
      cases bb
      case Rz t k => exact h
      all_goals exact absurd hr (by simp [recFree])
  | embed o bb ihb => intro hr off env aenv h; exact ihb hr (off + o.eval env aenv) env aenv h
  | ite p aa bb iha ihb =>
      intro hr off env aenv h
      have hr2 := (Bool.and_eq_true _ _).mp hr
      have h0 : (if p.eval env aenv then dSafe dim off aa env aenv
                 else dSafe dim off bb env aenv) := h
      show (if p.eval env aenv then dSafeR dim recBase off aa env aenv
            else dSafeR dim recBase off bb env aenv)
      by_cases hp : p.eval env aenv
      · rw [if_pos hp] at h0 ⊢; exact iha hr2.1 off env aenv h0
      · rw [if_neg hp] at h0 ⊢; exact ihb hr2.2 off env aenv h0
  | forRange v lo hi bb ihb =>
      intro hr off env aenv h
      obtain ⟨hd, hk⟩ : 0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
          dSafe dim off bb ((v, lo.eval env aenv + k) :: env) aenv := h
      exact ⟨hd, fun k hkk => ihb hr off _ aenv (hk k hkk)⟩
  | forRangeDown v hi bb ihb =>
      intro hr off env aenv h
      obtain ⟨hd, hk⟩ : 0 < dim ∧ ∀ k, k < hi.eval env aenv →
          dSafe dim off bb ((v, k) :: env) aenv := h
      exact ⟨hd, fun k hkk => ihb hr off _ aenv (hk k hkk)⟩
  | seq aa bb iha ihb =>
      intro hr off env aenv h
      obtain ⟨hA, hB, hmz, hmx, hmxrz⟩ := recognisers_none_of_recFree hr
      have hr2 := (Bool.and_eq_true _ _).mp hr
      have hsplit : dSafe dim off aa env aenv ∧ dSafe dim off bb env aenv := by
        have h0 : (match isMz (Circ.seq aa bb) with
                   | some q => off = 0 ∧ off + q.eval env aenv < dim
                   | none =>
                     match isMx (Circ.seq aa bb) with
                     | some q => off = 0 ∧ off + q.eval env aenv < dim
                     | none =>
                       match isMxRz (Circ.seq aa bb) with
                       | some (q, P) => off = 0 ∧ off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
                       | none => dSafe dim off aa env aenv ∧ dSafe dim off bb env aenv) := h
        rw [hmz, hmx, hmxrz] at h0
        exact h0
      rw [dSafeR_seq_none dim recBase env aenv off (isReleaseS_none hA hB)]
      exact ⟨iha hr2.1 off env aenv hsplit.1, ihb hr2.2 off env aenv hsplit.2⟩

/-! ### §9b. ★★★★★ `dSafeR` AS A VERIFIED DECISION PROCEDURE

Exactly `CircMzFragment` §7b's device, re-run for the record-aware conditions.  ⚠ NOT `decide`: the
`Bool → Prop` bridge is `dSafeRB_iff`, an ordinary induction, and the kernel is asked only to
evaluate a `Bool`-valued program on closed data.  ★ And the `Iff` is two-way ON PURPOSE — `.mpr` is
what turns "this layout is too small" and "this record band collides" into THEOREMS (§9c). -/

/-- `Bool` mirror of `dSafeR`, arm for arm.  The fixup's own conditions reuse `pSafeB`. -/
def dSafeRB (dim recBase : Nat) : Nat → Circ → VarEnv → ArrEnv → Bool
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
  | off, .measure q c, env, aenv =>
      (off + q.eval env aenv < dim) && (recBase + c.eval env aenv < dim)
  | off, .cif c b, env, aenv =>
      (recBase + c.eval env aenv < dim) && dSafeRB dim recBase off b env aenv
  | off, .ite p a b, env, aenv =>
      if p.eval env aenv then dSafeRB dim recBase off a env aenv
      else dSafeRB dim recBase off b env aenv
  | off, .embed o b, env, aenv => dSafeRB dim recBase (off + o.eval env aenv) b env aenv
  | off, .seq a b, env, aenv =>
      match isReleaseS (Circ.seq a b) with
      | some (q, s) =>
          (off + q.eval env aenv < dim) && (recBase + s.eval env aenv < dim)
            && (off + q.eval env aenv != recBase + s.eval env aenv)
            && pSafeB dim off (releaseBody (Circ.seq a b)) env aenv
      | none => dSafeRB dim recBase off a env aenv && dSafeRB dim recBase off b env aenv
  | off, .forRange v lo hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
        (fun k => dSafeRB dim recBase off b ((v, lo.eval env aenv + k) :: env) aenv)
  | off, .forRangeDown v hi b, env, aenv =>
      (0 < dim) && (List.range (hi.eval env aenv)).all
        (fun k => dSafeRB dim recBase off b ((v, k) :: env) aenv)
  | _, _, _, _ => false

/-- ★★★★★ **THE REFLECTION BRIDGE.**  `dSafeRB` decides `dSafeR`. -/
theorem dSafeRB_iff (dim recBase : Nat) :
    ∀ (c : Circ) (off : Nat) (env : VarEnv) (aenv : ArrEnv),
      dSafeRB dim recBase off c env aenv = true ↔ dSafeR dim recBase off c env aenv := by
  intro c
  induction c with
  | cifPar _ _ _ _ _ _ => intro off env aenv; simp [dSafeRB, dSafeR]
  | skip => intro off env aenv; simp [dSafeRB, dSafeR]
  | X _ => intro off env aenv; simp [dSafeRB, dSafeR]
  | CX _ _ => intro off env aenv; simp [dSafeRB, dSafeR, and_assoc]
  | CCX _ _ _ => intro off env aenv; simp [dSafeRB, dSafeR, and_assoc]
  | Rz _ _ => intro off env aenv; simp [dSafeRB, dSafeR]
  | measure _ _ => intro off env aenv; simp [dSafeRB, dSafeR]
  | ctrl _ bb ih =>
      cases bb
      case Rz _ _ => intro off env aenv; simp [dSafeRB, dSafeR, and_assoc]
      all_goals intro off env aenv; simp [dSafeRB, dSafeR]
  | cif cc bb ihb =>
      intro off env aenv
      show ((recBase + cc.eval env aenv < dim) && dSafeRB dim recBase off bb env aenv) = true ↔
        (recBase + cc.eval env aenv < dim ∧ dSafeR dim recBase off bb env aenv)
      rw [Bool.and_eq_true, ihb off env aenv]; simp
  | embed o b ih => intro off env aenv; exact ih (off + o.eval env aenv) env aenv
  | ite p x y ihx ihy =>
      intro off env aenv
      show (if p.eval env aenv then dSafeRB dim recBase off x env aenv
            else dSafeRB dim recBase off y env aenv) = true
        ↔ (if p.eval env aenv then dSafeR dim recBase off x env aenv
           else dSafeR dim recBase off y env aenv)
      by_cases hp : p.eval env aenv = true
      · rw [if_pos hp, if_pos hp]; exact ihx off env aenv
      · simp only [Bool.not_eq_true] at hp
        rw [hp]; simp only [Bool.false_eq_true, if_false]; exact ihy off env aenv
  | forRange v lo hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
              (fun k => dSafeRB dim recBase off b ((v, lo.eval env aenv + k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv - lo.eval env aenv →
              dSafeR dim recBase off b ((v, lo.eval env aenv + k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | forRangeDown v hi b ih =>
      intro off env aenv
      show ((0 < dim) && (List.range (hi.eval env aenv)).all
              (fun k => dSafeRB dim recBase off b ((v, k) :: env) aenv)) = true
        ↔ (0 < dim ∧ ∀ k, k < hi.eval env aenv →
              dSafeR dim recBase off b ((v, k) :: env) aenv)
      rw [Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mp (h2 k hk)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => (ih off _ aenv).mpr (h2 k hk)⟩
  | seq a b iha ihb =>
      intro off env aenv
      cases hrel : isReleaseS (Circ.seq a b) with
      | some qs =>
          obtain ⟨q, s⟩ := qs
          show (match isReleaseS (Circ.seq a b) with
                | some (r, t) =>
                    decide (off + r.eval env aenv < dim) && decide (recBase + t.eval env aenv < dim)
                      && (off + r.eval env aenv != recBase + t.eval env aenv)
                      && pSafeB dim off (releaseBody (Circ.seq a b)) env aenv
                | none => _) = true ↔ _
          rw [hrel, dSafeR_seq_release dim recBase env aenv off hrel,
            pSafeB_iff dim (releaseBody (Circ.seq a b)) off env aenv |>.symm.trans Iff.rfl]
          simp [and_assoc, pSafeB_iff dim (releaseBody (Circ.seq a b)) off env aenv]
      | none =>
          show (match isReleaseS (Circ.seq a b) with
                | some (r, t) =>
                    decide (off + r.eval env aenv < dim) && decide (recBase + t.eval env aenv < dim)
                      && (off + r.eval env aenv != recBase + t.eval env aenv)
                      && pSafeB dim off (releaseBody (Circ.seq a b)) env aenv
                | none => dSafeRB dim recBase off a env aenv
                          && dSafeRB dim recBase off b env aenv) = true ↔ _
          rw [hrel, dSafeR_seq_none dim recBase env aenv off hrel, Bool.and_eq_true,
            iha off env aenv, ihb off env aenv]
  | H _ | prim _ _ | call _ _ | forRangeH _ _ _ _ =>
      intro off env aenv; simp [dSafeRB, dSafeR]

/-- ★★ The direction a caller uses: evaluate, then lift. -/
theorem dSafeR_of_dSafeRB {dim recBase off : Nat} {c : Circ} {env : VarEnv} {aenv : ArrEnv}
    (h : dSafeRB dim recBase off c env aenv = true) : dSafeR dim recBase off c env aenv :=
  (dSafeRB_iff dim recBase c off env aenv).mp h

/-- ★★ …and the direction the NEGATIVE controls use. -/
theorem not_dSafeR_of_dSafeRB {dim recBase off : Nat} {c : Circ} {env : VarEnv} {aenv : ArrEnv}
    (h : dSafeRB dim recBase off c env aenv = false) : ¬ dSafeR dim recBase off c env aenv := by
  intro hs
  rw [(dSafeRB_iff dim recBase c off env aenv).mpr hs] at h
  exact absurd h (by simp)

/-! ### §9c. ⚠★★★★★ THE BRIDGE'S REACH IS BOUNDED — and the bound is a theorem

⚠ A conditional bridge whose side condition held everywhere would be an unconditional bridge; one
whose side condition held nowhere would be decoration.  Neither: `recFree` accepts the `cxCascade`
shape and REFUSES every recording limb.  These are the two witnesses, and §9's header records the
per-limb measurement they generalise. -/

theorem recFree_discriminates :
    recFree (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true
    ∧ recFree (Circ.seq (Circ.CX (GExpr.lit 0) (GExpr.lit 1))
        (Circ.CCX (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 2))) = true
    ∧ recFree (Circ.measure (GExpr.lit 0) (GExpr.lit 1)) = false
    ∧ recFree (Circ.cif (GExpr.lit 1) (Circ.X (GExpr.lit 0))) = false
    ∧ recFree (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) = false
    ∧ recFree (mxRzAtCell (GExpr.lit 0) (GExpr.lit 1) sampleFixup) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **THE REFLECTION IS NOT VACUOUS EITHER**, in both directions, on the recorded cell. -/
theorem dSafeRB_inhabited_and_refutable :
    dSafeRB 4 2 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) [] [] = true
    ∧ dSafeRB 2 2 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) [] [] = false
    ∧ dSafeR 4 2 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) [] []
    ∧ ¬ dSafeR 2 2 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 1)) [] [] :=
  ⟨rfl, rfl, dSafeR_of_dSafeRB rfl, not_dSafeR_of_dSafeRB rfl⟩

/-- ⚠★★★★★★ **THE COLLISION CONTROL, IN MINIATURE.**  At `recBase = 0` the record wire of the cell
    `mxAtCell (lit 0) (lit 0)` IS its data wire, so the release cannot release: `dSafeR`'s third
    conjunct fails even though `dim` is enormous.  This is why no unconditional `dSafe → dSafeR`
    can exist — `dSafe` has no record band and therefore cannot see this. -/
theorem dSafeR_refutes_colliding_record_band :
    dSafeRB 1000 0 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] [] = false
    ∧ ¬ dSafeR 1000 0 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] []
    ∧ dSafeRB 1000 500 0 (mxAtCell (GExpr.lit 0) (GExpr.lit 0)) [] [] = true :=
  ⟨rfl, not_dSafeR_of_dSafeRB rfl, rfl⟩

/-! ## §8. VERIFIER GATE — every deliverable, axioms listed -/

#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxAtS_mxAtCell
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxAtS_eq_some
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.rMass_point
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.rMass_append
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.rMass_smul_map
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.c_eval_rMass
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.foldl_channel_rMass
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSemR_seq_release
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSemR_seq_none
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.ff_release_general
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dFragR_channel_dSemR
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.recognisers_none_of_dDet
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSemR_point_of_dDet
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxAtS_rejects_mismatched_slots
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dFragR_admits_the_cell
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dFragR_discriminates
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSafeR_inhabited_and_refutable
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSemR_release_is_not_a_point_mass
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.frozen_release_tail_is_recognised
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxRzAtS_mxRzAtCell
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxRzAtS_eq_some
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.recognisers_disjoint
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.toBaseComFF_eq_toBaseCom_of_dPhase
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.ffPhase_channel_id
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.ff_release_rz_general
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dFragR_admits_the_rz_cell
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxRzAtS_rejects_mismatched_cif_slot
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxRzAtS_rejects_mismatched_reset_wire
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.isMxRzAtS_rejects_moving_body
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.recognisers_disjoint_measured
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dFrag_le_dFragR
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.recognisers_none_of_recFree
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSafe_le_dSafeR
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSafeRB_iff
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSafeR_of_dSafeRB
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.not_dSafeR_of_dSafeRB
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.recFree_discriminates
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSafeRB_inhabited_and_refutable
#verify_clean FormalRV.Shor.ProgramAdapters.RecordFragment.dSafeR_refutes_colliding_record_band

end

end FormalRV.Shor.ProgramAdapters.RecordFragment
