/-
  FormalRV.Shor.ProgramAdapters.CircBaseComFF
  ═══════════════════════════════════════════
  ★★★★★ **A FEED-FORWARD-FAITHFUL LOWERING — and the record-band question that outlives it.**

  ## ⚠⚠ 2026-08-18 — THE DEFECT THIS FILE WAS BUILT AROUND HAS BEEN FIXED AT THE SOURCE

  This header used to open with a section called "The defect", quoting `Circ.toBaseCom` as

      | .measure q _, env, off => some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
      | .cif c b,     env, off => … some (Com.meas (off + c.eval env aenv) b' Com.cskip)

  and arguing that the `_` — the CLASSICAL SLOT — was **discarded**, so the outcome survived only on
  the quantum wire and a `cif` sitting at a different `embed` offset than its `mz` branched on a
  DIFFERENT wire than the one measured.  Its last paragraph said *"Editing `Circ.toBaseCom` is not
  available: it is frozen-layer code …"*.

  **That is now history.  `Circ.toBaseCom` WAS edited, and it honours the record index**
  (`Shor/Program/GateLangLower.lean:97-99` and `:102-105`):

      | .measure q c, env, off =>
          some (Com.meas (off + q.eval env aenv)
                  (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip)
      | .cif c b,     env, off => … some (Com.meas (c.eval env aenv) b' Com.cskip)

  The canonical rail now RECORDS onto index `c` and BRANCHES on index `c`, and neither index is
  shifted by `off` — which is precisely this file's discipline at `recBase = 0`.

  ⇒ **§3 has been restated.**  It used to prove the defect (`toBaseCom_composite_reads_the_wrong_wire`,
  `defect_is_inhabited`, `toBaseCom_composite_is_fine_at_zero_base`).  Those three statements are now
  FALSE of the current `Circ.toBaseCom` — its `.cif` no longer emits `off + c` — so they have been
  REPLACED, in place and named here so the change is not silent, by theorems saying what the canonical
  rail does now.  Nothing was weakened: the new §3 has FEWER hypotheses than the old one (the fix holds
  at every base, where the defect needed `0 < base`).

  ## ★ WHERE THE TWO RAILS STAND — read this before assuming they are interchangeable

  **CONVERGED — the two CLASSICAL arms.**  `toBaseComFF … recBase` and `Circ.toBaseCom` emit the same
  shape; the sole difference is the record BASE: `recBase + c` here, bare `c` there.  Setting
  `recBase = 0` makes them agree up to `Nat.zero_add`.

  ⚠ That difference is not cosmetic, and it is the reason this file still has content.  `recBase = 0`
  lays the record band ON TOP OF the qubit index space — and `recBandDisjoint_fails_at_zero`
  (§FF-H.2) proves `RecBandDisjoint dim 0` is UNSATISFIABLE for `Circ.measure q q`.  So the canonical
  rail is the FF rail with the record band's disjointness obligation pushed onto the caller, exactly
  as `GateLangLower.lean`'s own arm comment says ("RECORDS START AT |0>… A SLOT IS WRITTEN AT MOST
  ONCE… a precondition on the INPUT STATE, not something this arm can enforce").

  **STILL DIVERGENT — the general `.ctrl` arm.**  `Circ.toBaseCom` was rewired (2026-08-13) to lower
  the BODY and compile the control with `Com.control?` (`GateLangLower.lean:177-180`); §1 below still
  carries the RETIRED route (`Circ.toGate?` + `Gate.ctrlBy`), which refuses every body outside
  {I,X,CX}.  `rails_diverge_at_general_ctrl` (§3) exhibits a body where the two visibly part: FF
  returns `none` where the canonical rail hands the leaf to `Com.control?`.
  ⇒ The old line "`toBaseComFF` is `toBaseCom` with two arms changed" is withdrawn: as of today the
  classical arms differ only by `recBase`, and the arm that actually differs is `.ctrl`.

  ## What this lowering is

  `toBaseComFF`'s two classical arms:

  * `.measure q c` COPIES the outcome onto a RECORD WIRE `recBase + c`, using the pattern
    `Com.meas j (embedU (X r)) cskip` that `DensityStepChannels.record_wire_copies_the_outcome`
    (`:347`) already proves copies an outcome;
  * `.cif c b` branches on that record wire `recBase + c`.

  The record index `recBase + c` does **not** mention `off`, so `Circ.embed` cannot shift it — which is
  precisely `runAt`'s slot discipline, now expressed on a rail that also sees `H` and superposition.
  `Circ.toBaseCom` now does the same thing at `recBase = 0`; what `recBase` buys on top of that is a
  record band that can be placed DISJOINT from the qubits (§FF-H.2).

  ## ⚠ WHAT IS AND IS NOT PROVED HERE — read before quoting anything below

  PROVED: the two arm equations (by `rfl`, so they anchor the definition); the CONVERGENCE of the two
  rails' classical arms on the composite shape, as an equation with no side hypotheses; a DIVERGENCE
  witness at the general `.ctrl` arm; and an offset-INDEPENDENCE equation for the record wire.

  NOT PROVED, and deliberately not claimed:
  * **No totality theorem.**  There is no `lowerReadyFF_sound` yet.  `toBaseCom`'s costs four helper
    lemmas about `foldl`/`foldr` over `Option` (`CircBaseComBridge.lean:445-470`); the FF analogues
    are not written, so nothing here says the FF image of the whole G25 program EXISTS.
  * **No channel equation.**  Nothing here computes `c_eval` of an FF image.
  * **No wire conditions.**  Faithfulness of the record band needs `recBase` disjoint from the
    computational band and the record wires starting in `|0⟩`.  Those are REAL hypotheses that a
    consumer must supply; this module does not discharge them and states no theorem that needs them.
  * ⇒ **This module does not yet make any existing density theorem transport.**  It establishes the
    obstruction and the shape of the repair.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
-- §FF-H needs the density semantics (`DensityMat`, `c_eval`); `BaseComFold` is the same route
-- `HoareDensity` takes, and it imports only `Core.DensitySem`, so there is no cycle.
import FormalRV.Shor.ProgramAdapters.BaseComFold
-- §FF-H.5 REUSES the existing raw-`Com` measurement rule rather than proving one:
-- `CircMeasuredRailBridge.c_eval_meas_pureOf` is stated about `Com.meas` with only `n < dim`, so it
-- transports to the FF rail unchanged.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
-- §FF-H.6's coherent version reuses `CircPairRail.cif_pair_channel` + `embedU_X_pair`, both raw-`Com`.
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComFF

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (lowerReady ctrlRz_inv)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE LOWERING

Identical to `Circ.toBaseCom` except in the `.measure` and `.cif` arms.  Every other arm is copied
verbatim so that the two agree wherever the classical constructors do not occur. -/

/-- **Feed-forward-faithful lowering.**  `recBase` is the base of a RECORD BAND: the classical slot
    `c` of the source language is modelled by the physical wire `recBase + c`, which `Circ.embed`
    cannot shift — matching `Circ.runAt`'s treatment of classical slots. -/
noncomputable def toBaseComFF (aenv : ArrEnv) (dim : Nat) (recBase : Nat) :
    Circ → VarEnv → Nat → Option (BaseCom dim)
  | .skip,      _,   _   => some Com.cskip
  | .X q,       env, off => some (Com.embedU (BaseUCom.X (off + q.eval env aenv)))
  | .CX a b,    env, off =>
      some (Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)))
  | .CCX a b c, env, off =>
      some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
        (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))))
  | .H q,       env, off => some (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
  | .Rz q k,    env, off =>
      some (Com.embedU
        (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) (off + q.eval env aenv)))
  -- ★ THE FIRST CHANGED ARM.  Measure the wire, and COPY the outcome onto record wire `recBase + c`.
  --   `Com.meas j A B` runs `A` exactly when wire `j` reads 1, so this is a controlled `X` on the
  --   record wire — the pattern `record_wire_copies_the_outcome` proves copies an outcome.
  | .measure q c, env, off =>
      some (Com.meas (off + q.eval env aenv)
        (Com.embedU (BaseUCom.X (recBase + c.eval env aenv))) Com.cskip)
  -- ★ THE SECOND CHANGED ARM.  Branch on the RECORD wire, whose index does not mention `off`.
  | .cif c b,   env, off =>
      match toBaseComFF aenv dim recBase b env off with
      | some b' => some (Com.meas (recBase + c.eval env aenv) b' Com.cskip)
      | none    => none
  -- ★ a record parity, per record, branching on each selected RECORD wire — `Circ.toBaseCom`'s
  --   `.cifPar` arm with this rail's record resolution, and like it only over an admitted body.
  | .cifPar v n c q b, env, off =>
      match Circ.parBody b with
      | false => none
      | true =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          match acc, (if q.eval ((v, k) :: env) aenv then
                        (match toBaseComFF aenv dim recBase b ((v, k) :: env) off with
                         | some b' => some (Com.meas (recBase + c.eval ((v, k) :: env) aenv) b' Com.cskip)
                         | none    => none)
                      else some Com.cskip) with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .ctrl q (.Rz t k), env, off =>
      let lam : ℝ := -(Real.pi / (2 : ℝ) ^ (k.eval env aenv))
      let cq := off + q.eval env aenv
      let ct := off + t.eval env aenv
      some (Com.embedU
        (UCom.seq (BaseUCom.Rz (lam / 2) cq)
          (UCom.seq (BaseUCom.CNOT cq ct)
            (UCom.seq (BaseUCom.Rz (-(lam / 2)) ct)
              (UCom.seq (BaseUCom.CNOT cq ct)
                (BaseUCom.Rz (lam / 2) ct))))))
  | .ctrl q b,  env, off =>
      match b.toGate? env aenv with
      | some g =>
          match Gate.ctrlBy (q.eval env aenv) g with
          | some g' => some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (gateShift off g')))
          | none    => none
      | none   => none
  | .embed o b, env, off => toBaseComFF aenv dim recBase b env (off + o.eval env aenv)
  | .ite p a b, env, off =>
      if p.eval env aenv then toBaseComFF aenv dim recBase a env off
      else toBaseComFF aenv dim recBase b env off
  | .seq a b,   env, off =>
      match toBaseComFF aenv dim recBase a env off, toBaseComFF aenv dim recBase b env off with
      | some x, some y => some (Com.useq x y)
      | _, _ => none
  | .forRange v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .forRangeH v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off, acc with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .forRangeDown v hi b, env, off =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, toBaseComFF aenv dim recBase b ((v, k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .call _ _ _,  _,   _   => none
  | .prim _ _,  _,   _   => none

/-! ## §2. ANCHORS — the two changed arms, by `rfl`

If the definition above ever drifts, these fail and every claim below fails with them. -/

/-- The measurement arm records onto `recBase + c`, and the recorded index does NOT mention `off`. -/
theorem toBaseComFF_measure (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (q c : GExpr) :
    toBaseComFF aenv dim recBase (Circ.measure q c) env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (recBase + c.eval env aenv))) Com.cskip) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_measure

/-- The `cif` arm branches on `recBase + c`, which likewise does NOT mention `off`. -/
theorem toBaseComFF_cif (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (c : GExpr)
    (b : Circ) (b' : BaseCom dim) (hb : toBaseComFF aenv dim recBase b env off = some b') :
    toBaseComFF aenv dim recBase (Circ.cif c b) env off
      = some (Com.meas (recBase + c.eval env aenv) b' Com.cskip) := by
  show (match toBaseComFF aenv dim recBase b env off with
        | some x => some (Com.meas (recBase + c.eval env aenv) x Com.cskip)
        | none => none) = _
  rw [hb]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_cif

/-! ## §3. ★★★★★ THE TWO RAILS, COMPARED — ON AN ABSTRACTED SHAPE, NOT ON THE FROZEN TERM

⚠⚠ **§3 USED TO BE "THE DEFECT, MACHINE-CHECKED".  IT IS NOT ANY MORE, AND THE THREE STATEMENTS IT
CARRIED ARE NAMED HERE SO THE CHANGE IS NOT SILENT:**

    toBaseCom_composite_reads_the_wrong_wire  — measurement at `off+base+w`, branch at `off+w`, `≠`
    defect_is_inhabited                       — the same conclusion instantiated at `base = 76`
    toBaseCom_composite_is_fine_at_zero_base  — the negative control at `base = 0`

All three are **FALSE of today's `Circ.toBaseCom`**.  Its `.cif` arm now emits
`Com.meas (c.eval env aenv) …` with no `off` at all, and its `.measure` arm now emits a recording
`X` at index `c` instead of `Com.cskip` (`GateLangLower.lean:97-99, 102-105`) — so both the emitted
term and the disequality they asserted are wrong.  They are REPLACED below, not weakened and not
deleted: the replacement has STRICTLY FEWER hypotheses than the defect theorem had (that one needed
`0 < base`; the fix holds at every base, `0` included, which is why the old `base = 0` control had to
be re-aimed as well — see `toBaseCom_composite_record_is_base_free`).

The shape under study is unchanged:

    Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)

quantified over `base`, `w`, `body`, `off`, `env`, `aenv`.  It is still NOT stated about the frozen
`gLoop4Step` term (`Gidney2025Direct.lean:977-990`), whose flag `Circ.mz` sits inside the callee
`gidneyModAddBack` with intervening statements between it and the `cif`; nothing here is a claim
about that program, only about a pattern it contains BY READING.  Same for `gUnloop3Step`
(`:1048-1058`), whose base is `helpBase`. -/

/-- ★★★★★ **THE COMPOSITE ON THE CANONICAL RAIL — one record index, written and read.**

    For the shape `embed base (measure w w) ⨾ cif w body`, `Circ.toBaseCom` emits a `Com` that
    measures QUANTUM wire `off + base + w`, records the outcome at index `w`, and then branches on
    index `w`.  **The written index and the read index are the same term**, and neither mentions
    `off` or `base` — which is the property the old §3 proved was missing.

    ⚠ Read the emitted term, not the name: the record index is BARE `w`, i.e. this rail is
    `toBaseComFF` at `recBase = 0`.  It lives in the same index space as the qubits, so the caller
    still owes `RecBandDisjoint`-style separation — and `recBandDisjoint_fails_at_zero` (§FF-H.2)
    shows that at `recBase = 0` the obligation is not free.

    ★ No `hbase`: this holds at EVERY base, where the statement it replaces needed `0 < base`. -/
theorem toBaseCom_composite_records_and_reads_one_slot
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (base w : GExpr) (body : Circ)
    (body' : BaseCom dim) (hb : body.toBaseCom aenv dim env off = some body') :
    (Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + base.eval env aenv + w.eval env aenv)
            (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip)
          (Com.meas (w.eval env aenv) body' Com.cskip)) := by
  show (match (Circ.embed base (Circ.measure w w)).toBaseCom aenv dim env off,
              (Circ.cif w body).toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  show (match some (Com.meas (off + base.eval env aenv + w.eval env aenv)
                      (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip),
              (match body.toBaseCom aenv dim env off with
               | some x => some (Com.meas (w.eval env aenv) x Com.cskip)
               | none => none) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseCom_composite_records_and_reads_one_slot

/-- ★★★★★ **THE FIX IS EXHIBITED AT THE FROZEN LAYOUT'S OWN BASE, WITH NO HYPOTHESES LEFT.**
    (Replaces `defect_is_inhabited`, which exhibited the defect at the same base.)

    `layoutD` (`Gidney2025Direct.lean:1572-1582`) puts `expBase = 3·(24+1)+1 = 76` and
    `accBase = expBase + m + 3(D+2) > 76`, so a nonzero base is not hypothetical.  At `base = 76`,
    `body = skip`: the outcome is recorded at index `w` and the guard reads index `w`.

    ⚠ The second conjunct is the part worth reading, and it cuts BOTH ways.  The measured QUANTUM
    wire `off + 76 + w` is a DIFFERENT index from the record `w` — which is why the record survives
    the source qubit's reset, and simultaneously why the record band's disjointness is a real
    obligation: at `recBase = 0` the record `w` is itself a legal qubit index. -/
theorem fix_is_exhibited_at_layout_base (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (w : GExpr) :
    (Circ.seq (Circ.embed (GExpr.lit 76) (Circ.measure w w)) (Circ.cif w Circ.skip)).toBaseCom
        aenv dim env off
        = some (Com.useq
            (Com.meas (off + 76 + w.eval env aenv)
              (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip)
            (Com.meas (w.eval env aenv) Com.cskip Com.cskip))
      ∧ off + 76 + w.eval env aenv ≠ w.eval env aenv :=
  ⟨toBaseCom_composite_records_and_reads_one_slot aenv dim off env (GExpr.lit 76) w Circ.skip
      Com.cskip rfl,
   by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.fix_is_exhibited_at_layout_base

/-- ⚠★★★★★ **ATTRIBUTABLE CONTROL — the record index is BASE-FREE, and something else is not.**
    (Re-aims `toBaseCom_composite_is_fine_at_zero_base`, whose point — "the divergence is caused by
    the embed base" — no longer has a divergence to attribute.)

    A base-independence claim is worthless unless the base moves something.  So: at two bases with
    different values the composite lowers to two terms whose MEASURED wires provably differ, while
    the recorded index and the guarded index are literally the same term `w.eval env aenv` in both.

    ⇒ `Circ.embed` still shifts quantum wires and still does not touch record indices; what changed
    is that the `cif` now reads the record instead of a shifted wire. -/
theorem toBaseCom_composite_record_is_base_free
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (base₁ base₂ w : GExpr) (body : Circ)
    (body' : BaseCom dim) (hb : body.toBaseCom aenv dim env off = some body')
    (hne : base₁.eval env aenv ≠ base₂.eval env aenv) :
    ((Circ.seq (Circ.embed base₁ (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv dim env off
        = some (Com.useq
            (Com.meas (off + base₁.eval env aenv + w.eval env aenv)
              (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip)
            (Com.meas (w.eval env aenv) body' Com.cskip)))
      ∧ ((Circ.seq (Circ.embed base₂ (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv dim env off
        = some (Com.useq
            (Com.meas (off + base₂.eval env aenv + w.eval env aenv)
              (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip)
            (Com.meas (w.eval env aenv) body' Com.cskip)))
      ∧ off + base₁.eval env aenv + w.eval env aenv ≠ off + base₂.eval env aenv + w.eval env aenv :=
  ⟨toBaseCom_composite_records_and_reads_one_slot aenv dim off env base₁ w body body' hb,
   toBaseCom_composite_records_and_reads_one_slot aenv dim off env base₂ w body body' hb,
   by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseCom_composite_record_is_base_free

/-- ⚠★★★★★ **WHERE THE TWO RAILS STILL PART: THE GENERAL `.ctrl` ARM.**

    The classical arms have converged (up to `recBase`), but §1's general `.ctrl` arm is the RETIRED
    route — `Circ.toGate?` + `Gate.ctrlBy` — which is `none` on every body outside `{I, X, CX}`,
    while `Circ.toBaseCom` was rewired (2026-08-13) to lower the body and hand the result to
    `Com.control?` (`GateLangLower.lean:177-180`).  On a controlled `H` the two sides are visibly
    different objects: FF REFUSES, the canonical rail routes an `H` leaf into the control compiler.

    ⚠ Stated as two equations, not as a disequality: whether `Com.control?` SUCCEEDS on that leaf
    depends on its per-leaf adequacy guard, and `GateLangLower.lean:162-176` records that the
    semantic adequacy of that arm is OPEN.  Claiming `none ≠ some …` here would be claiming something
    about `Com.control?` that this file has not checked. -/
theorem rails_diverge_at_general_ctrl (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv)
    (q t : GExpr) :
    toBaseComFF aenv dim recBase (Circ.ctrl q (Circ.H t)) env off = none
      ∧ (Circ.ctrl q (Circ.H t)).toBaseCom aenv dim env off
          = Com.control? (off + q.eval env aenv)
              (Com.embedU (BaseUCom.H (off + t.eval env aenv))) :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.rails_diverge_at_general_ctrl

/-! ## §4. ★★★★★ THE FIX — the same composite, lowered feed-forward-faithfully

`toBaseComFF`'s record wire is `recBase + c`, with no `off` and no `base` anywhere.  §4 exhibits the
whole composite so that the write target and the read wire are both visible in one term: the `X` that
records the outcome targets `recBase + w`, and the guard that reads it measures `recBase + w`.  Same
index, at EVERY offset and EVERY base — including the nonzero bases where §3 proves `toBaseCom`
diverges.  That is the repair, and it is an equation about the lowering, not an assertion about it. -/

/-- ★★★★★ **THE FIX.**  Compare the emitted term with §3's: the recording `X` targets
    `recBase + w` and the guard measures `recBase + w`.  Neither mentions `off` or `base`. -/
theorem toBaseComFF_composite_writes_and_reads_one_record
    (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (base w : GExpr) (body : Circ)
    (body' : BaseCom dim) (hb : toBaseComFF aenv dim recBase body env off = some body') :
    toBaseComFF aenv dim recBase
        (Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)) env off
      = some (Com.useq
          (Com.meas (off + base.eval env aenv + w.eval env aenv)
            (Com.embedU (BaseUCom.X (recBase + w.eval env aenv))) Com.cskip)
          (Com.meas (recBase + w.eval env aenv) body' Com.cskip)) := by
  show (match toBaseComFF aenv dim recBase (Circ.embed base (Circ.measure w w)) env off,
              toBaseComFF aenv dim recBase (Circ.cif w body) env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  show (match some (Com.meas (off + base.eval env aenv + w.eval env aenv)
                      (Com.embedU (BaseUCom.X (recBase + w.eval env aenv))) Com.cskip),
              (match toBaseComFF aenv dim recBase body env off with
               | some x => some (Com.meas (recBase + w.eval env aenv) x Com.cskip)
               | none => none) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]

#verify_clean
  FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_composite_writes_and_reads_one_record

/-! ## §5. ★★★★★ THE TOTALITY COLUMN — the FF image EXISTS

Everything in §3–§4 is about single statements.  Until the FF lowering is known to SUCCEED on a whole
program, every downstream FF claim is a claim about `none` — the exact vacuity `toBaseCom!`'s
`.getD Com.cskip` produces, which this repo has already been bitten by (`CircBaseComBridge` §2).

§5 removes that.  The guard is **`lowerReady` itself, unchanged**: it is a predicate on the SYNTAX and
mentions no lowering, so the very same decidable check that `CircBaseComBridge.lowerReady_sound`
consumes also certifies the FF image.  In particular
`Inline.lowerReady_expand_gShor`-style `rfl` facts transfer verbatim.

The four helper rules below mirror `CircBaseComBridge` §1c'/§1d one-for-one; the arms they range over
are copied verbatim in §1, so the proofs are the same proofs. -/

/-- Sequencing preserves FF-lowerability. -/
theorem toBaseComFF_seq_isSome (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv) (off : Nat)
    (a b : Circ)
    (ha : (toBaseComFF aenv dim recBase a env off).isSome = true)
    (hb : (toBaseComFF aenv dim recBase b env off).isSome = true) :
    ((toBaseComFF aenv dim recBase (Circ.seq a b) env off)).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
  show (match toBaseComFF aenv dim recBase a env off, toBaseComFF aenv dim recBase b env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none).isSome = true
  rw [hx, hy]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_seq_isSome

/-- A `cif` FF-lowers when its body does.  ⚠ This docstring used to read "this is where the FF and
    the frozen lowering differ in CONTENT (record wire vs `off + c`)".  **No longer true**:
    `Circ.toBaseCom`'s `cif` arm now branches on the bare record index `c` (`GateLangLower.lean:104`),
    so the two differ only by the record BASE (`recBase + c` vs `c`).  They still agree in TOTALITY,
    which is why the guard is shared. -/
theorem cif_toBaseComFF_isSome (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (hb : (toBaseComFF aenv dim recBase b env off).isSome = true) :
    ((toBaseComFF aenv dim recBase (Circ.cif c b) env off)).isSome = true := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hb
  rw [toBaseComFF_cif aenv dim recBase off env c b b' hb']
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.cif_toBaseComFF_isSome

/-- `toBaseComFF` of a `forRange`, match-eliminated. -/
theorem toBaseComFF_forRange_foldl (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off
      = some (cell k)) :
    toBaseComFF aenv dim recBase (Circ.forRange v lo hi b) env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun a k => Com.useq a (cell k)) Com.cskip) := by
  show (List.range _).foldl _ (some Com.cskip) = _
  have step : ∀ (ks : List Nat) (c0 : BaseCom dim),
      ks.foldl (fun acc k =>
          match acc, toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some c0)
        = some (ks.foldl (fun a k => Com.useq a (cell k)) c0) := by
    intro ks
    induction ks with
    | nil => intro c0; rfl
    | cons k ks ih => intro c0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_forRange_foldl

/-- …hence a `forRange` FF-lowers from the BODY's lowerability alone, with no `cell` supplied. -/
theorem toBaseComFF_forRange_isSome_of_body (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv)
    (off : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (hbody : ∀ k, (toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off).isSome
      = true) :
    ((toBaseComFF aenv dim recBase (Circ.forRange v lo hi b) env off)).isSome = true := by
  rw [toBaseComFF_forRange_foldl aenv dim recBase env off v lo hi b
      (fun k => (toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off).get
        (hbody k))
      (fun k => (Option.some_get (hbody k)).symm)]
  rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_forRange_isSome_of_body

/-- `toBaseComFF` of a `forRangeDown`, match-eliminated. -/
theorem toBaseComFF_forRangeDown_foldl (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv) (off : Nat)
    (v : String) (hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, toBaseComFF aenv dim recBase b ((v, k) :: env) off = some (cell k)) :
    toBaseComFF aenv dim recBase (Circ.forRangeDown v hi b) env off
      = some (((List.range (hi.eval env aenv)).reverse).foldl
          (fun a k => Com.useq a (cell k)) Com.cskip) := by
  show ((List.range _).reverse).foldl _ (some Com.cskip) = _
  have step : ∀ (ks : List Nat) (c0 : BaseCom dim),
      ks.foldl (fun acc k =>
          match acc, toBaseComFF aenv dim recBase b ((v, k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some c0)
        = some (ks.foldl (fun a k => Com.useq a (cell k)) c0) := by
    intro ks
    induction ks with
    | nil => intro c0; rfl
    | cons k ks ih => intro c0; simp only [List.foldl_cons, hbody k]; exact ih _
  exact step _ _

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_forRangeDown_foldl

/-- `toBaseComFF` of a `forRangeH`, match-eliminated. -/
theorem toBaseComFF_forRangeH_foldr (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hbody : ∀ k, toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off
      = some (cell k)) :
    toBaseComFF aenv dim recBase (Circ.forRangeH v lo hi b) env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldr
          (fun k a => Com.useq (cell k) a) Com.cskip) := by
  show (List.range _).foldr _ (some Com.cskip) = _
  have step : ∀ (ks : List Nat),
      ks.foldr (fun k acc =>
          match toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off, acc with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some Com.cskip)
        = some (ks.foldr (fun k a => Com.useq (cell k) a) Com.cskip) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [List.foldr_cons, ih, hbody k]
  exact step _

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_forRangeH_foldr


/-- A left fold of `Com.useq` over cells that all lower lowers. -/
private theorem ff_parity_fold_isSome {dim : Nat} (cell : Nat → Option (BaseCom dim))
    (hc : ∀ k, (cell k).isSome = true) :
    ∀ (l : List Nat) (seed : Option (BaseCom dim)), seed.isSome = true →
      (l.foldl (fun acc k => match acc, cell k with
                             | some x, some y => some (Com.useq x y)
                             | _, _ => none) seed).isSome = true := by
  intro l
  induction l with
  | nil => intro seed h; exact h
  | cons k ks ih =>
      intro seed h
      simp only [List.foldl_cons]
      apply ih
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hc k)
      rw [hx, hy]; rfl

/-- **★★★★★ `lowerReady` IS SOUND FOR THE FF LOWERING TOO** — the same decidable syntactic guard
    certifies that the feed-forward-faithful image exists, at every dimension, record base,
    environment and offset.

    ⇒ Every `lowerReady (Circ.expand envD fuel …) = true` fact already proved by `rfl` in
    `Gidney2025/Program/Inline.lean` (§55, including `gShor` at fuel 7) transfers to `toBaseComFF`
    with no new computation. -/
theorem lowerReady_soundFF (aenv : ArrEnv) (dim recBase : Nat) :
    ∀ (c : Circ), lowerReady c = true → ∀ (env : VarEnv) (off : Nat),
      (toBaseComFF aenv dim recBase c env off).isSome = true := by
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
      exact cif_toBaseComFF_isSome aenv dim recBase env off c b (ih hlr env off)
  | cifPar v n c q b _ =>
      intro hlr env off
      have hb : ∀ e o, (toBaseComFF aenv dim recBase b e o).isSome = true := by
        intro e o
        match b, hlr with
        | .X _, _ => rfl
        | .CX _ _, _ => rfl
        | .Rz _ _, _ => rfl
        | .ctrl _ (.Rz _ _), _ => rfl
      have hp : Circ.parBody b = true := by simpa [lowerReady] using hlr
      show (match Circ.parBody b with | false => none | true => _).isSome = true
      rw [hp]
      refine ff_parity_fold_isSome _ (fun k => ?_) _ (some Com.cskip) rfl
      dsimp only
      split
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb ((v, k) :: env) off)
        rw [hy]; rfl
      · rfl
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
      show (if p.eval env aenv then toBaseComFF aenv dim recBase a env off
            else toBaseComFF aenv dim recBase b env off).isSome = true
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; exact iha hf.1 env off
      · rw [if_neg hp]; exact ihb hf.2 env off
  | seq a b iha ihb =>
      intro hlr env off
      have hf : lowerReady a = true ∧ lowerReady b = true := by
        have := hlr; simp only [lowerReady, Bool.and_eq_true] at this; exact this
      exact toBaseComFF_seq_isSome aenv dim recBase env off a b (iha hf.1 env off) (ihb hf.2 env off)
  | forRange v lo hi b ih =>
      intro hlr env off
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      exact toBaseComFF_forRange_isSome_of_body aenv dim recBase env off v lo hi b
        (fun k => ih hfb _ off)
  | forRangeH v lo hi b ih =>
      intro hlr env off
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k,
          (toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off).isSome = true :=
        fun k => ih hfb _ off
      rw [toBaseComFF_forRangeH_foldr aenv dim recBase env off v lo hi b
        (fun k => (toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | forRangeDown v hi b ih =>
      intro hlr env off
      have hfb : lowerReady b = true := by
        have := hlr; simp only [lowerReady] at this; exact this
      have hs : ∀ k, (toBaseComFF aenv dim recBase b ((v, k) :: env) off).isSome = true :=
        fun k => ih hfb _ off
      rw [toBaseComFF_forRangeDown_foldl aenv dim recBase env off v hi b
        (fun k => (toBaseComFF aenv dim recBase b ((v, k) :: env) off).get (hs k))
        (fun k => (Option.some_get (hs k)).symm)]
      rfl
  | call _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])
  | prim _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.lowerReady_soundFF

/-! ## §6. THE WIRE AUDITOR — ⚠ NOW AN AUDITOR OF THE **OLD** OFFSET DISCIPLINE

⚠⚠ **SCOPE CORRECTION (2026-08-18).**  This section's prose used to say that both collectors thread
`off` through `Circ.embed` *"exactly as `Circ.toBaseCom` does … they report the wires the frozen
lowering actually touches"*.  **That is now false for `cifGuardWires`.**  `Circ.toBaseCom`'s `cif`
arm branches on the BARE record index `c` (`GateLangLower.lean:104`), with no `off`; `cifGuardWires`
still adds `off`.  `measWires` is unaffected — the measured QUANTUM wire is still `off + q`
(`GateLangLower.lean:97-98`).

The definitions are deliberately LEFT AS THEY ARE, and so are the two theorems below, because they
are still exactly right for the question they were built for: *does this source program name a `cif`
guard slot at an `off` different from the `mz` that writes it?*  That is a property of the SOURCE
text's naming hygiene, and it is what `Gidney2025/Program/DensityFF.lean`'s `rfl` audits report.
What changed is the CONSEQUENCE: on the old rail a nonempty `orphanGuards` meant the emitted `Com`
branched on an unwritten wire; on today's rail it means only that the program relies on the record
index being offset-free, which the lowering now guarantees.

★ The auditor that matches TODAY's rail already exists and is NOT re-created here (one canonical
path): `Circ.measSlots` (`Shor/Program/Elaborate.lean:62`) collects the classical slots a program
WRITES, offset-free — `#guard Circ.measSlots (.embed (.lit 100) (.measure (.lit 0) (.lit 3))) [] []
= [3]` (`Elaborate.lean:113`) is precisely the `embed`-transparency the new `.measure` arm has.  A
record-side orphan check belongs there, against a matching offset-free `cif`-slot collector, not in
this file. -/

/-- Every wire a program's `.measure`s measure.  ★ Still matches `Circ.toBaseCom`'s measured wire
    (`off + q`) after the 2026-08-18 change. -/
def measWires (aenv : ArrEnv) : Circ → VarEnv → Nat → List Nat
  | .measure q _, env, off => [off + q.eval env aenv]
  | .cif _ b,   env, off => measWires aenv b env off
  | .cifPar v n _ q b, env, off =>
      (List.range (n.eval env aenv)).flatMap (fun k =>
        if q.eval ((v, k) :: env) aenv then measWires aenv b ((v, k) :: env) off else [])
  | .ctrl _ b,  env, off => measWires aenv b env off
  | .embed o b, env, off => measWires aenv b env (off + o.eval env aenv)
  | .ite p a b, env, off =>
      if p.eval env aenv then measWires aenv a env off else measWires aenv b env off
  | .seq a b,   env, off => measWires aenv a env off ++ measWires aenv b env off
  | .forRange v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => measWires aenv b ((v, lo.eval env aenv + k) :: env) off)
  | .forRangeH v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => measWires aenv b ((v, lo.eval env aenv + k) :: env) off)
  | .forRangeDown v hi b, env, off =>
      ((List.range (hi.eval env aenv)).reverse).flatMap
        (fun k => measWires aenv b ((v, k) :: env) off)
  | _, _, _ => []

/-- Every wire a program's `.cif`s BRANCH on, under the OLD (pre-2026-08-18) `toBaseCom` offset
    discipline.  ⚠ `Circ.toBaseCom` no longer adds `off` here — it branches on the bare record index
    `c`.  Read this as "the guard slot, shifted to the site's embed offset", which is the quantity
    the orphan audit below is about. -/
def cifGuardWires (aenv : ArrEnv) : Circ → VarEnv → Nat → List Nat
  | .cif c b,   env, off => (off + c.eval env aenv) :: cifGuardWires aenv b env off
  | .cifPar v n c q b, env, off =>
      (List.range (n.eval env aenv)).flatMap (fun k =>
        if q.eval ((v, k) :: env) aenv
        then (off + c.eval ((v, k) :: env) aenv) :: cifGuardWires aenv b ((v, k) :: env) off
        else [])
  | .ctrl _ b,  env, off => cifGuardWires aenv b env off
  | .embed o b, env, off => cifGuardWires aenv b env (off + o.eval env aenv)
  | .ite p a b, env, off =>
      if p.eval env aenv then cifGuardWires aenv a env off else cifGuardWires aenv b env off
  | .seq a b,   env, off => cifGuardWires aenv a env off ++ cifGuardWires aenv b env off
  | .forRange v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => cifGuardWires aenv b ((v, lo.eval env aenv + k) :: env) off)
  | .forRangeH v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => cifGuardWires aenv b ((v, lo.eval env aenv + k) :: env) off)
  | .forRangeDown v hi b, env, off =>
      ((List.range (hi.eval env aenv)).reverse).flatMap
        (fun k => cifGuardWires aenv b ((v, k) :: env) off)
  | _, _, _ => []

/-- **ORPHAN GUARDS** — the shifted guard slots a program branches on that are not among the wires
    it measures.

    ⚠ The old docstring continued: *"On the `toBaseCom` rail each of these is a conditional reading a
    wire no measurement ever wrote: at best stale data, at worst a live data wire of another
    register."*  **Withdrawn as of 2026-08-18** — `Circ.toBaseCom`'s `cif` reads the record index
    unshifted, so a nonempty list no longer implies the emitted `Com` misreads.  It now says: this
    program contains a `cif` whose guard slot is written under a DIFFERENT embed offset, i.e. a
    program that would have been misread by the old lowering and is only correct because the record
    index is offset-free.  That is still worth flagging, and it is still decidable. -/
def orphanGuards (aenv : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) : List Nat :=
  (cifGuardWires aenv c env off).filter (fun w => !((measWires aenv c env off).contains w))

/-- ★ A well-formed measure-and-reset has NO orphan guard: `Circ.mz` puts its `measure` and its `cif`
    at the same `off`, so the guard wire is measured.  This is the control that makes a nonempty
    `orphanGuards` mean something. -/
theorem mz_has_no_orphan (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    orphanGuards aenv (Circ.mz q) env off = [] := by
  have hm : measWires aenv (Circ.mz q) env off = [off + q.eval env aenv] := rfl
  have hc : cifGuardWires aenv (Circ.mz q) env off = [off + q.eval env aenv] := rfl
  show List.filter (fun w => !((measWires aenv (Circ.mz q) env off).contains w))
      (cifGuardWires aenv (Circ.mz q) env off) = []
  rw [hm, hc]
  simp

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.mz_has_no_orphan

/-- ★ …and the auditor DOES fire on the cross-offset pattern: an `mz` under `Circ.embed base`
    followed by a bare `cif` at the same RELATIVE index orphans the guard whenever `base ≠ 0`.
    Together with `mz_has_no_orphan` this shows `orphanGuards` separates the two cases rather than
    always firing.

    ⚠ The word "defective" has been removed from this docstring.  Since 2026-08-18 this pattern
    lowers CORRECTLY — `toBaseCom_composite_records_and_reads_one_slot` (§3) shows the record index
    is `w` on both sides.  What the nonempty list now reports is that the program's `cif` and its
    `mz` sit at different embed offsets, i.e. that the program DEPENDS on the record index being
    offset-free.  The theorem's content is unchanged; only what it licenses you to conclude is. -/
theorem embedded_mz_then_bare_cif_orphans (aenv : ArrEnv) (env : VarEnv) (off : Nat) (base w : GExpr)
    (hbase : 0 < base.eval env aenv) :
    orphanGuards aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off
      = [off + w.eval env aenv] := by
  have hm : measWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off
      = [off + base.eval env aenv + w.eval env aenv] := rfl
  have hc : cifGuardWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off
      = [off + base.eval env aenv + w.eval env aenv, off + w.eval env aenv] := rfl
  show List.filter
      (fun x => !((measWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip))
        env off).contains x))
      (cifGuardWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off)
        = [off + w.eval env aenv]
  rw [hm, hc]
  simp
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.embedded_mz_then_bare_cif_orphans

/-! ### §6b. COMPUTE-BODIED CONDITIONALS — telling an adaptive guard from an `mz` tail

A second auditor, for a question `orphanGuards` does not answer: does a program contain a conditional
whose body COMPUTES, as opposed to one that merely corrects?

⚠ This is genuinely not a naive scan.  A measured-uncompute program is full of `Circ.cif` — every
`Circ.mz q = measure q q ⨾ cif q (X q)` contributes one, and every phase fixup contributes another —
so counting `cif` nodes says nothing.  The DISCRIMINATOR used here is the **Toffoli**: reversible
arithmetic (adders, comparators, table lookups) emits `CCX`; the corrections a release emits (`X`
reset, `CZ`/`Rz` vent) never do.  So "a `cif` whose body contains a `CCX`" separates the paper's
adaptive `if …mx_rz(): lookup ; compare ; release` from ordinary measure-and-reset. -/

/-- Does this circuit contain a Toffoli anywhere? -/
def hasToffoli : Circ → Bool
  | .CCX _ _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => hasToffoli b
  | .ite _ a b | .seq a b => hasToffoli a || hasToffoli b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasToffoli b
  | _ => false

/-- **Does this circuit contain a COMPUTE-BODIED conditional** — a `Circ.cif` whose body performs
    reversible arithmetic (detected by a `CCX`) rather than a correction? -/
def hasComputeBodiedCif : Circ → Bool
  | .cif _ b => hasToffoli b || hasComputeBodiedCif b
  | .cifPar _ _ _ _ b => hasToffoli b || hasComputeBodiedCif b
  | .ctrl _ b | .embed _ b => hasComputeBodiedCif b
  | .ite _ a b | .seq a b => hasComputeBodiedCif a || hasComputeBodiedCif b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasComputeBodiedCif b
  | _ => false

/-- ★ The discriminator is sharp on the two shapes that matter: a measure-and-reset tail is NOT
    compute-bodied, while a conditional wrapping a Toffoli IS. -/
theorem hasComputeBodiedCif_discriminates (q a b c : GExpr) :
    hasComputeBodiedCif (Circ.mz q) = false
      ∧ hasComputeBodiedCif (Circ.cif q (Circ.CCX a b c)) = true :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.hasComputeBodiedCif_discriminates

end

/-! ## §FF-H. ★★★★★★ THE FEED-FORWARD HOARE TRIPLE

⚠⚠ **THE MOTIVATION IN THIS PARAGRAPH IS HISTORICAL, AND THE CORRECTION IS PART OF THE RECORD.**
It used to read: *"`HoareDensity.HTriple` is hardwired to `Circ.toBaseCom`, whose `.measure` arm
**discards the classical slot** — `GateLangLower.lean:78` is literally `| .measure q _, env, off =>
…`.  So no assertion `HTriple` can state mentions a measurement OUTCOME."*  As of 2026-08-18 that
arm is `| .measure q c, env, off => Com.meas (off + q) (embedU (X c)) cskip` — the slot is kept, and
`HTriple` is no longer blind to outcomes for THAT reason.

What survives, and is why §FF-H still has content: `HTriple`'s and `HTripleFF`'s assertions have type
`DensityMat dim → Prop`, which has no slot for a record whatever the lowering does (§FF-H.3), and the
canonical rail lays its records at bare `c`, i.e. inside the qubit index space — the `recBase = 0`
case that `recBandDisjoint_fails_at_zero` (§FF-H.2) shows is not satisfiable for `measure q q`.

`HTripleFF` is the same judgement over `toBaseComFF`, which copies each outcome onto a record wire
`recBase + c` that `Circ.embed` cannot shift and that a caller can place OFF the computational band.

★ The three structural rules re-prove VERBATIM from `HoareDensity`: `skip`, `seq` and `conseq` use
only `c_eval_useq` and composition of the lowering, and neither knows WHICH lowering it is.  That is
the whole reason this tier is cheap to start.

⚠ What this does NOT yet carry, stated so nobody quotes it as more: the record band's side
conditions (`recBase` disjoint from the computational band, record wires starting in `|0⟩`) are not
assumed or discharged here, and no assertion below is INDEXED by the record — so a postcondition
still cannot say "conditioned on record `m`, the phase is `(−1)^{f m}`".  Those are the next two
steps, and they are where the tier's real content is. -/

section FFHoare

open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail
  (outerOf cifSem cifKappa cif_pair_channel embedU_X_pair)

variable {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv}

/-- **★★★★★★ A HOARE TRIPLE ON THE FEED-FORWARD RAIL.**  `c` lowers through `toBaseComFF`, and its
    channel carries `P` to `Q`. -/
def HTripleFF (dim recBase off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P : DensityMat dim → Prop) (c : Circ) (Q : DensityMat dim → Prop) : Prop :=
  ∃ C : BaseCom dim, toBaseComFF aenv dim recBase c env off = some C ∧ ∀ ρ, P ρ → Q (c_eval C ρ)

/-- **SKIP.** -/
theorem htripleFF_skip (P : DensityMat dim → Prop) :
    HTripleFF dim recBase off env aenv P Circ.skip P :=
  ⟨Com.cskip, rfl, fun _ h => h⟩

/-- **★★★★★ SEQ.**  The engine is `c_eval_useq`, which is `rfl` — exactly as on the `toBaseCom`
    rail, because the rule never inspects the lowering. -/
theorem htripleFF_seq (P Q R : DensityMat dim → Prop) (a b : Circ)
    (ha : HTripleFF dim recBase off env aenv P a Q)
    (hb : HTripleFF dim recBase off env aenv Q b R) :
    HTripleFF dim recBase off env aenv P (Circ.seq a b) R := by
  obtain ⟨A, hA, hPQ⟩ := ha
  obtain ⟨B, hB, hQR⟩ := hb
  refine ⟨Com.useq A B, ?_, fun ρ hp => ?_⟩
  · show (match toBaseComFF aenv dim recBase a env off, toBaseComFF aenv dim recBase b env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hB]
  · exact hQR _ (hPQ ρ hp)

/-- **★★★★★ CONSEQUENCE.**  Strengthen the pre, weaken the post. -/
theorem htripleFF_conseq (P P' Q Q' : DensityMat dim → Prop) (c : Circ)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ, Q ρ → Q' ρ)
    (h : HTripleFF dim recBase off env aenv P c Q) :
    HTripleFF dim recBase off env aenv P' c Q' := by
  obtain ⟨C, hC, hPQ⟩ := h
  exact ⟨C, hC, fun ρ hp => hQ _ (hPQ ρ (hP ρ hp))⟩

/-- ⚠★★★ **THE LOWERING REQUIREMENT BITES HERE TOO.**  `Circ.call` does not lower, so it has no
    FF triple either — the discipline is not weakened by moving rails. -/
theorem callFF_has_no_triple (P Q : DensityMat dim → Prop) (n : String) (args : List GExpr) :
    ¬ HTripleFF dim recBase off env aenv P (Circ.call n args MapExpr.idM) Q := by
  rintro ⟨C, hC, -⟩
  rw [show toBaseComFF aenv dim recBase (Circ.call n args MapExpr.idM) env off = none from rfl] at hC
  simp at hC

/-! ### §FF-H.2 ★★★★★ THE RECORD BAND'S SIDE CONDITIONS

The file's own header names the two obligations an FF image needs before any SEMANTIC claim is made
through it: *"a faithful record band needs `recBase` disjoint from the computational band and record
wires starting in `|0⟩`."*  They split by kind — one syntactic, one about the state — so they are
two definitions, not one.

★ Both are stated against `measWires`/`cifGuardWires`, the file's existing enumerations, so the
obligation is about the wires this program actually touches rather than a blanket range. -/

/-- **SYNTACTIC half.**  Every record wire is on the device and is not a wire the program itself
    measures or guards on.  (`measWires` reports the ABSOLUTE wire, `embed` included.) -/
def RecBandDisjoint (dim recBase : Nat) (aenv : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) :
    Prop :=
  (∀ w ∈ measWires aenv c env off, recBase + w < dim)
  ∧ (∀ w ∈ measWires aenv c env off, ∀ v ∈ measWires aenv c env off, recBase + w ≠ v)
  ∧ (∀ w ∈ measWires aenv c env off, ∀ v ∈ cifGuardWires aenv c env off, recBase + w ≠ v)

/-- **STATE half.**  On a basis input, every record wire starts at `0` — without which the
    recording `CX` sets a wire that already read 1 and the record is wrong, not merely absent. -/
def RecBandClear (recBase : Nat) (aenv : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat)
    (f : Nat → Bool) : Prop :=
  ∀ w ∈ measWires aenv c env off, f (recBase + w) = false

/-- ⚠★★★★ **THE DISJOINTNESS OBLIGATION IS NOT FREE** — at `recBase = 0` a program that measures any
    wire violates it, because the record wire IS the measured wire.  So `RecBandDisjoint` rules
    something out, which is what a side condition has to do to be worth stating. -/
theorem recBandDisjoint_fails_at_zero (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (hq : 0 + q.eval env aenv < dim) :
    ¬ RecBandDisjoint dim 0 aenv (Circ.measure q q) env 0 := by
  rintro ⟨-, hne, -⟩
  have hm : (0 + q.eval env aenv) ∈ measWires aenv (Circ.measure q q) env 0 := by
    show (0 + q.eval env aenv) ∈ [0 + q.eval env aenv]
    exact List.mem_singleton_self _
  exact hne _ hm _ hm (Nat.zero_add _)

/-- ★★ …and it is INHABITED: a program that measures nothing satisfies it at every `recBase`, so the
    predicate is not empty either. -/
theorem recBandDisjoint_skip (dim recBase : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    RecBandDisjoint dim recBase aenv Circ.skip env off :=
  ⟨by simp [measWires], by simp [measWires], by simp [measWires]⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.recBandDisjoint_fails_at_zero
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.recBandDisjoint_skip

/-! ### §FF-H.3 ★★★★★★ RECORD-INDEXED ASSERTIONS — the one genuinely new predicate FORM

`HTriple`'s and `HTripleFF`'s assertions are `DensityMat dim → Prop`.  That type has **no slot for a
measurement outcome**, so no assertion in either can say anything conditioned on what was measured —
which is what every feed-forward gadget in the program does.

A record-indexed assertion takes the record as a first argument.  This is not a stronger logic; it
is a wider assertion language, and it is the reason the FF tier needs new definitions at all rather
than just a new lowering. -/

/-- An assertion indexed by the measurement record. -/
abbrev RecPred (dim : Nat) : Type := (Nat → Bool) → DensityMat dim → Prop

/-- **★★★★★ THE RECORD-INDEXED TRIPLE.**  The record threads through unchanged: this states what an
    assertion may MENTION, and does not yet model how the record is produced.

    ⚠ That limitation is the next step, not an oversight — a rule that grows the record needs the
    `.measure` arm's semantics, which is where `RecBandDisjoint`/`RecBandClear` become load-bearing. -/
def HTripleRec (dim recBase off : Nat) (env : VarEnv) (aenv : ArrEnv)
    (P : RecPred dim) (c : Circ) (Q : RecPred dim) : Prop :=
  ∃ C : BaseCom dim, toBaseComFF aenv dim recBase c env off = some C
    ∧ ∀ m ρ, P m ρ → Q m (c_eval C ρ)

/-- **SEQ**, unchanged in shape — the record is a parameter, so composition does not see it. -/
theorem htripleRec_seq (P Q R : RecPred dim) (a b : Circ)
    (ha : HTripleRec dim recBase off env aenv P a Q)
    (hb : HTripleRec dim recBase off env aenv Q b R) :
    HTripleRec dim recBase off env aenv P (Circ.seq a b) R := by
  obtain ⟨A, hA, hPQ⟩ := ha
  obtain ⟨B, hB, hQR⟩ := hb
  refine ⟨Com.useq A B, ?_, fun m ρ hp => ?_⟩
  · show (match toBaseComFF aenv dim recBase a env off, toBaseComFF aenv dim recBase b env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hB]
  · exact hQR m _ (hPQ m ρ hp)

/-- **CONSEQUENCE**, at every record. -/
theorem htripleRec_conseq (P P' Q Q' : RecPred dim) (c : Circ)
    (hP : ∀ m ρ, P' m ρ → P m ρ) (hQ : ∀ m ρ, Q m ρ → Q' m ρ)
    (h : HTripleRec dim recBase off env aenv P c Q) :
    HTripleRec dim recBase off env aenv P' c Q' := by
  obtain ⟨C, hC, hPQ⟩ := h
  exact ⟨C, hC, fun m ρ hp => hQ m _ (hPQ m ρ (hP m ρ hp))⟩

/-- ★★★ **AN ASSERTION THE UNINDEXED FORM CANNOT EXPRESS**: "if the record read 1 on wire `w` the
    state is `A`, otherwise `B`".  Its truth depends on the record, not only on the state. -/
def BranchOnRecord (dim w : Nat) (A B : DensityMat dim) : RecPred dim :=
  fun m ρ => if m w then ρ = A else ρ = B

/-- ⚠★★★★ **AND IT GENUINELY DEPENDS ON THE RECORD** — whenever `A ≠ B`, the two records disagree
    about the same state, so `BranchOnRecord` is not secretly a bare `DensityMat dim → Prop`.

    ⇒ Without a control like this, "we added a record index" would be a change of type with no
    change of content. -/
theorem branchOnRecord_is_record_dependent (dim w : Nat) (A B : DensityMat dim) (hAB : A ≠ B) :
    ∃ m₁ m₂ : Nat → Bool, ∃ ρ : DensityMat dim,
      BranchOnRecord dim w A B m₁ ρ ∧ ¬ BranchOnRecord dim w A B m₂ ρ := by
  refine ⟨fun i => i == w, fun _ => false, A, ?_, ?_⟩
  · show (if (w == w) then A = A else A = B)
    simp
  · show ¬ (if false then A = A else A = B)
    simpa using hAB

/-! ### §FF-H.4 ⚠ NUMERICAL VALIDATION FIRST — what `mzRecord` actually does, before any rule

Repo discipline, and the right order here: `c_eval` and `toBaseComFF` are both `noncomputable`, so
the CHANNEL cannot be `#eval`'d.  What CAN be evaluated is `Circ.runOnC` — the executable bit-value
semantics, which models the qubit array AND the classical register — and `Circ.mzRecord`'s recording
step is a `CX` between QUBITS, so its intent is fully visible there.

`Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))`:
measure `q` into slot `q`; if it read 1, copy `q` onto `rec` and flip `q` back.

★ Wires: `q = 0`, `rec = 1`, two qubits, one classical slot.  Input `x` is a bitmask over the qubits.

⚠ These are `#guard`s on `runOnC`, NOT on the FF channel — a different rail.  They pin the GADGET's
intent; they do not stand in for the rule.  Saying which is which is the point of stating it here. -/

-- x = 0 (q reads 0): nothing fires — record stays 0, source stays 0.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 0 == ([false, false], [false])
-- x = 1 (q reads 1): the outcome is RECORDED on wire 1 and the source is RESET to 0.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 1 == ([false, true], [true])

/-! ⚠⚠ **AND THE ATTRIBUTABLE NEGATIVE CONTROL** — this is what makes `RecBandClear` a real side
condition rather than a decoration.  Start the record wire at 1 (`x = 2`, i.e. `rec` already set)
and the recording is WRONG: on a source that reads 0 the record stays 1, and on a source that reads
1 the `CX` clears it to 0.  In both cases the record is the NEGATION of the outcome. -/

-- rec starts 1, q reads 0 → record wrongly reads 1.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 2 == ([false, true], [false])
-- rec starts 1, q reads 1 → the CX CLEARS it: record wrongly reads 0.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 3 == ([false, false], [true])

/-! ⇒ Measured, not assumed: the record is `rec₀ XOR outcome`.  `RecBandClear` (`rec₀ = 0`) is
exactly the hypothesis that turns that into `outcome`, and the two guards above are the evidence
that dropping it gives the wrong answer rather than merely a weaker one. -/

/-! ### §FF-H.5 ★★★★★★ THE RECORDING MEASUREMENT — REUSED, NOT RE-PROVED

⚠ **Do not prove a recording-measurement channel here.  It exists.**
`FormalRV/QFT/RecycledQFT/Support/RecycledOutcomeRecord.lean` already carries it, for the recycled-QFT
column, kernel-clean:

  * `recordResetBody {dim} (ctrl rec) : BaseCom dim := Com.useq (embedU (CNOT ctrl rec)) (embedU (X ctrl))`
    (`:80`) — parametric in BOTH wires and in `dim`;
  * `recordMeas_ctrl_reset {dim} (ctrl rec) (hc : ctrl < dim) (hr : rec < dim) (hcr : ctrl ≠ rec)`
    (`:279`) and its right mirror `recordMeas_ctrl_reset_right` (`:396`) — the measured control is
    left `proj ctrl false`-supported on both sides, i.e. RESET.  **Arbitrary wire, arbitrary `dim`.**
  * `record_reset_factorization` (`:584`) — the full tensor factorization
    `c_eval (Com.meas 0 (recordResetBody 0 rec) cskip) σ = kronSq proj0 (recordedReduced t rec σ)`,
    for an ARBITRARY `σ`, where `recordedReduced` is the SUM OF BOTH MEASURED BRANCHES with the CNOT
    explicit — so `rec` genuinely holds the bit rather than it being traced away.
  * `cnot_records_bit` (`:637`) — the non-vacuity guard: on `f ctrl = true`, `f rec = false`, the
    CNOT maps `|f⟩` to `|update f rec true|`.

★ Only the FACTORIZATION is wire-0-specific, because `kronSq`/`ptraceFirst 1 t` factor the LEADING
wire.  The FF rail does not need that presentation — it needs the reset-and-record CHANNEL, and that
is already parametric.

⇒ So the only thing missing was a BRIDGE: which `Circ` lowers, through `toBaseComFF`, to
`recordResetBody`'s shape.  §FF-H.5 supplies it and nothing else.  The `BaseCom` below is
`recordResetBody (off + q) (off + rec)` unfolded — spelled out rather than imported, so this file
gains no dependency on the RecycledQFT column and either side can be moved without breaking the other. -/

/-- **★★★★★★ THE RECORD GROWS.**  On a basis input with a CLEAR record wire, the FF lowering of
    `Circ.measure q c` leaves the record wire holding the measured bit.

    ★ Reused, not re-proved: `toBaseComFF_measure` (`:179`, `rfl`) gives the `BaseCom`;
    `CircMeasuredRailBridge.c_eval_meas_pureOf` splits the branch — it is stated about a RAW
    `Com.meas`, so it transports to this rail unchanged; `CircTwoRailBridge.c_eval_embedU_pureOf`
    fed `f_to_vec_X_uc_eval` discharges the recording `X`.  No projector algebra here.

    ⚠ `hclear` is `RecBandClear`'s content at this wire, and it is what merges the two branches.
    Without it the record is `rec₀ XOR outcome` — measured in §FF-H.4's negative controls. -/
theorem ff_measure_grows_the_record (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q c : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + c.eval env aenv < dim)
    (hclear : f (recBase + c.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (Circ.measure q c) env off = some C
      ∧ c_eval C (pureOf dim f)
          = pureOf dim (update f (recBase + c.eval env aenv) (f (off + q.eval env aenv))) := by
  refine ⟨_, toBaseComFF_measure aenv dim recBase off env q c, ?_⟩
  rw [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim
        (off + q.eval env aenv) hq _ _ f]
  by_cases h : f (off + q.eval env aenv) = true
  · rw [if_pos h,
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f _
        (f_to_vec_X_uc_eval dim (recBase + c.eval env aenv) hrec f), hclear, h]
    rfl
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h])]
    show c_eval (Com.cskip : BaseCom dim) (pureOf dim f) = _
    rw [BaseCom.c_eval_skip, h]
    congr 1
    funext i
    by_cases hi : i = recBase + c.eval env aenv
    · subst hi; simp [update, hclear]
    · simp [update, hi]

/-- **★★★★★★ THE SAME RULE AT PAIR (OFF-DIAGONAL) STRENGTH — which is the one the algorithm needs.**

    On `|f⟩⟨g|` the FF measurement records BOTH labels' bits, with coefficient `[f n = g n]`: the
    measurement **annihilates pairs whose labels disagree on the measured wire**, which is exactly
    the decoherence a measurement should cause, and it is visible here rather than hidden in an
    existential.

    ★ Again reused, not re-proved: `CircPairRail.cif_pair_channel` (raw `Com`) with its hypothesis
    discharged verbatim by the existing `embedU_X_pair`.

    ⇒ Since `outerOf_self = pureOf` by `rfl`, this SUBSUMES the diagonal rule above at `g := f`,
    where the coefficient is `1`. -/
theorem ff_measure_grows_the_record_pair (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q c : GExpr) (f g : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + c.eval env aenv < dim)
    (hf : f (recBase + c.eval env aenv) = false)
    (hg : g (recBase + c.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (Circ.measure q c) env off = some C
      ∧ c_eval C (outerOf dim f g)
          = (if f (off + q.eval env aenv) = g (off + q.eval env aenv) then (1 : ℂ) else 0)
              • outerOf dim
                  (update f (recBase + c.eval env aenv) (f (off + q.eval env aenv)))
                  (update g (recBase + c.eval env aenv) (g (off + q.eval env aenv))) := by
  refine ⟨_, toBaseComFF_measure aenv dim recBase off env q c, ?_⟩
  have hsem : ∀ h : Nat → Bool, h (recBase + c.eval env aenv) = false →
      cifSem (off + q.eval env aenv)
          (fun h' => update h' (recBase + c.eval env aenv) (!h' (recBase + c.eval env aenv))) h
        = update h (recBase + c.eval env aenv) (h (off + q.eval env aenv)) := by
    intro h hh
    by_cases hb : h (off + q.eval env aenv) = true
    · simp only [cifSem, hb, if_true, hh, Bool.not_false]
    · simp only [Bool.not_eq_true] at hb
      simp only [cifSem, hb, if_false, Bool.false_eq_true]
      funext i
      by_cases hi : i = recBase + c.eval env aenv
      · subst hi; simp [update, hh]
      · simp [update, hi]
  rw [cif_pair_channel dim (off + q.eval env aenv) hq _
      (fun h' => update h' (recBase + c.eval env aenv) (!h' (recBase + c.eval env aenv)))
      (fun _ _ => (1 : ℂ))
      (fun f' g' => embedU_X_pair dim (recBase + c.eval env aenv) hrec f' g') f g,
    hsem f hf, hsem g hg]
  congr 1
  by_cases hfg : f (off + q.eval env aenv) = g (off + q.eval env aenv)
  · simp [cifKappa, hfg]
  · simp [cifKappa, hfg]

/-! ### §FF-H.7 ★★★★★ `Circ.mz` ON THE FF RAIL — the record SURVIVES the reset

`Circ.mz q = .seq (.measure q q) (.cif q (.X q))`.

⚠ This paragraph used to say: *"On the PLAIN rail its outcome is lost: the `.measure` arm discards
the slot and the `.cif` re-reads the DATA wire, which the reset then clears."*  **Withdrawn
2026-08-18** — the canonical `.measure` arm keeps the slot, so on the plain rail `mz q` now records
at index `q` and the `cif` reads index `q`.  The outcome is NOT lost there any more.

⚠⚠ But note what `mz q` becomes on the canonical rail, because it is the sharpest illustration of the
`recBase` gap: the source aliases data wire and slot (`measure q q`), so at `recBase = 0` the record
index `q` IS the measured wire's index.  On the FF rail at `recBase ≠ 0` the outcome lands on
`recBase + q` — a wire the reset cannot touch, so the two `update`s in
`ff_mz_records_and_resets`'s conclusion are at genuinely different indices.

⚠ Measured, not assumed: that theorem's `hne` hypothesis is UNUSED (the compiler says so), because
the nested `update`s already give the right answer when the two indices coincide — the outer one
wins.  It is left in the statement as documentation of the intended regime, not as a load-bearing
hypothesis; do not cite it as evidence that the separation was needed.

⚠ This is the shape `Inline.mzDescendingBody_records_last` proves on the `denote` rail (bit-values,
classical register, one loop index).  §FF-H.7 is the DENSITY-rail counterpart, so the record fact
lives where coherence does. -/

-- ★ NUMERICS FIRST: `Circ.mz` measures and resets, with the outcome in the classical register.
--   (`runOnC`, the executable rail — one qubit, one slot.)
#guard (Circ.mz (GExpr.lit 0)).runOnC [] [] 1 1 0 == ([false], [false])
#guard (Circ.mz (GExpr.lit 0)).runOnC [] [] 1 1 1 == ([false], [true])

/-- The FF lowering of `Circ.mz`: record onto `recBase + q`, then reset `off + q` conditioned on
    THAT wire — two measurements, the second reading the first's record. -/
theorem toBaseComFF_mz (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (q : GExpr) :
    toBaseComFF aenv dim recBase (Circ.mz q) env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (recBase + q.eval env aenv))) Com.cskip)
          (Com.meas (recBase + q.eval env aenv)
            (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)) := rfl

/-- **★★★★★★ `Circ.mz` RECORDS AND RESETS.**  The record wire ends holding the measured bit and the
    data wire ends at `0` — so this is a MEASUREMENT, not merely a reset, and the distinction is
    visible in the conclusion.

    ★ Both halves are the reused rule: `ff_measure_grows_the_record`'s ingredients applied twice. -/
theorem ff_mz_records_and_resets (dim recBase off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q : GExpr) (f : Nat → Bool)
    (hq : off + q.eval env aenv < dim)
    (hrec : recBase + q.eval env aenv < dim)
    (hne : off + q.eval env aenv ≠ recBase + q.eval env aenv)
    (hclear : f (recBase + q.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      toBaseComFF aenv dim recBase (Circ.mz q) env off = some C
      ∧ c_eval C (pureOf dim f)
          = pureOf dim
              (update (update f (recBase + q.eval env aenv) (f (off + q.eval env aenv)))
                (off + q.eval env aenv) false) := by
  refine ⟨_, toBaseComFF_mz aenv dim recBase off env q, ?_⟩
  rw [BaseCom.c_eval_useq,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim
      (off + q.eval env aenv) hq _ _ f]
  by_cases h : f (off + q.eval env aenv) = true
  · rw [if_pos h,
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f _
        (f_to_vec_X_uc_eval dim (recBase + q.eval env aenv) hrec f), hclear,
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim
        (recBase + q.eval env aenv) hrec _ _ _]
    rw [if_pos (by simp [update]),
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ _ _
        (f_to_vec_X_uc_eval dim (off + q.eval env aenv) hq _)]
    congr 1
    funext i
    by_cases hi : i = off + q.eval env aenv
    · subst hi; simp [update, hne, h]
    · by_cases hj : i = recBase + q.eval env aenv
      · subst hj; simp [update, Ne.symm hne, h]
      · simp [update, hi, hj]
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h])]
    show c_eval (Com.meas (recBase + q.eval env aenv) _ Com.cskip)
      (c_eval (Com.cskip : BaseCom dim) (pureOf dim f)) = _
    rw [BaseCom.c_eval_skip,
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim
        (recBase + q.eval env aenv) hrec _ _ f, if_neg (by simp [hclear])]
    show c_eval (Com.cskip : BaseCom dim) (pureOf dim f) = _
    rw [BaseCom.c_eval_skip]
    congr 1
    funext i
    by_cases hi : i = off + q.eval env aenv
    · subst hi; simp [update, hne, h]
    · by_cases hj : i = recBase + q.eval env aenv
      · subst hj; simp [update, Ne.symm hne, hclear, h]
      · simp [update, hi, hj]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.ff_measure_grows_the_record
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.ff_measure_grows_the_record_pair
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.ff_mz_records_and_resets

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.htripleRec_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.htripleRec_conseq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.branchOnRecord_is_record_dependent

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.htripleFF_skip
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.htripleFF_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.htripleFF_conseq
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.callFF_has_no_triple

end FFHoare

end FormalRV.Shor.ProgramAdapters.CircBaseComFF
