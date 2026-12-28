import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
-- §FF-H needs the density semantics (`DensityMat`, `c_eval`).
import FormalRV.Shor.ProgramAdapters.BaseComFold
-- §FF-H.5 uses `CircMeasuredRailBridge.c_eval_meas_pureOf`, a rule about any `Com.meas`.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
-- §FF-H.5's pair version uses `CircPairRail.cif_pair_channel` and `embedU_X_pair`.
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Verifier.ProofGate

/-!
# Feed-forward-faithful lowering of `Circ` with a record band

This module defines `toBaseComFF`, a lowering of `Circ` to `BaseCom` in which `.measure q c` copies
the outcome onto the record wire `recBase + c` and `.cif c b` branches on that wire
(`toBaseComFF_measure`, `toBaseComFF_cif`); the record index does not mention the `embed` offset, so
placement cannot shift it. Its classical arms agree with `Circ.toBaseCom` at `recBase = 0`
(`toBaseCom_composite_records_and_reads_one_slot`, `toBaseCom_composite_record_is_base_free`), the
general `.ctrl` arm still diverges (`rails_diverge_at_general_ctrl`), and a positive `recBase` lets
the record band sit disjoint from the qubits, which `recBandDisjoint_fails_at_zero` shows is
impossible at `0`. It proves the FF image exists through sequencing and the three loop forms, with
`lowerReady` sound for it (`lowerReady_soundFF`), gives a source-level wire auditor of offset
hygiene (`measWires`, `cifGuardWires`, `orphanGuards`) and a test for compute-bodied conditionals
(`hasComputeBodiedCif`). It then states the record-band side
conditions `RecBandDisjoint` and `RecBandClear`, and shows that a recording measurement grows the
record and that `Circ.mz` records and resets (`ff_measure_grows_the_record`,
`ff_mz_records_and_resets`).

## The two rails

The classical arms of `toBaseComFF … recBase` and `Circ.toBaseCom` have the same shape and differ
only in the record base: `recBase + c` here, bare `c` there. At `recBase = 0` the record band lies
on top of the qubit index space, so the canonical rail is this rail with the record band's
disjointness obligation pushed onto the caller. The general `.ctrl` arm still differs: §1 keeps the
route through `Circ.toGate?` and `Gate.ctrlBy`, which refuses every body outside `{I, X, CX}`, while
`Circ.toBaseCom` lowers the body and hands it to `Com.control?`.

## Side conditions

A faithful record band needs `recBase` disjoint from the computational band and the record wires
starting in `|0⟩` (`RecBandDisjoint`, `RecBandClear`). These are real hypotheses that a consumer
must supply: this module states them, and `ff_measure_grows_the_record` takes the content of
`RecBandClear` at its wire as a hypothesis, but nothing here discharges them.
-/

namespace FormalRV.Shor.ProgramAdapters.CircBaseComFF

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (lowerReady ctrlRz_inv)

set_option autoImplicit false

noncomputable section

/-! ## §1. The lowering

Identical to `Circ.toBaseCom` except in the `.measure` and `.cif` arms.  Every other arm is copied
verbatim so that the two agree wherever the classical constructors do not occur. -/

/-- **Feed-forward-faithful lowering.**  `recBase` is the base of a record band: the classical slot
    `c` of the source language is modelled by the physical wire `recBase + c`, which `Circ.embed`
    cannot shift — matching `Circ.runAt`'s treatment of classical slots. -/
noncomputable def toBaseComFF (aenv : ArrEnv) (dim : Nat) (recBase : Nat) :
    Circ → VarEnv → Nat → Option (BaseCom dim)
  | .skip,      _,   _   => some Com.cskip
  | .X q,       env, off => some (Com.embedU (BaseUCom.X (off + q.eval env aenv)))
  | .CX a b,    env, off =>
      some (Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)))
  | .CCX a b c, env, off =>
      some (Com.embedU (FormalRV.Arithmetic.Gate.toUCom dim
        (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))))
  | .H q,       env, off => some (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
  | .Rz q k,    env, off =>
      some (Com.embedU
        (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) (off + q.eval env aenv)))
  -- Measure the wire, and copy the outcome onto record wire `recBase + c`.
  --   `Com.meas j A B` runs `A` exactly when wire `j` reads 1, so this is a controlled `X` on the
  --   record wire.
  | .measure q c, env, off =>
      some (Com.meas (off + q.eval env aenv)
        (Com.embedU (BaseUCom.X (recBase + c.eval env aenv))) Com.cskip)
  -- Branch on the record wire, whose index does not mention `off`.
  | .cif c b,   env, off =>
      match toBaseComFF aenv dim recBase b env off with
      | some b' => some (Com.meas (recBase + c.eval env aenv) b' Com.cskip)
      | none    => none
  -- a record parity, per record, branching on each selected record wire — `Circ.toBaseCom`'s
  --   `.cifPar` arm with this rail's record resolution, and like it only over an admitted body.
  | .cifPar v n c q b, env, off =>
      match Circ.parBody b with
      | false => none
      | true =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          match acc, (if q.eval ((v, k) :: env) aenv then
                        (match toBaseComFF aenv dim recBase b ((v, k) :: env) off with
                         | some b' => some (Com.meas (recBase + c.eval ((v, k) :: env) aenv) b'
                           Com.cskip)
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
          | some g' => some (Com.embedU (FormalRV.Arithmetic.Gate.toUCom dim (gateShift off g')))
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

/-! ## §2. Anchors — the two changed arms, by `rfl`

If the definition above ever drifts, these fail and every claim below fails with them. -/

/-- The measurement arm records onto `recBase + c`, and the recorded index does not mention
`off`. -/
theorem toBaseComFF_measure (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (q c : GExpr) :
    toBaseComFF aenv dim recBase (Circ.measure q c) env off
      = some (Com.meas (off + q.eval env aenv)
          (Com.embedU (BaseUCom.X (recBase + c.eval env aenv))) Com.cskip) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_measure

/-- The `cif` arm branches on `recBase + c`, which likewise does not mention `off`. -/
theorem toBaseComFF_cif (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (c : GExpr)
    (b : Circ) (b' : BaseCom dim) (hb : toBaseComFF aenv dim recBase b env off = some b') :
    toBaseComFF aenv dim recBase (Circ.cif c b) env off
      = some (Com.meas (recBase + c.eval env aenv) b' Com.cskip) := by
  show (match toBaseComFF aenv dim recBase b env off with
        | some x => some (Com.meas (recBase + c.eval env aenv) x Com.cskip)
        | none => none) = _
  rw [hb]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_cif

/-! ## §3. A measurement followed by its conditional, under `Circ.toBaseCom`

The statements are about the shape

    Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)

for every `base`, `w`, `body`, `off`, `env` and `aenv`. `Circ.toBaseCom` flips the record wire `c`
in its `.measure` arm and branches on wire `c` in its `.cif` arm, and neither index is shifted by
`off` or by the `embed`. So the outcome is written to and read from one wire, at every base. -/

/-- **The composite under `Circ.toBaseCom` writes and reads one record index.**

    The emitted `Com` measures wire `off + base + w`, records the outcome at index `w`, and then
    branches on index `w`. The record index is bare `w`, as in `toBaseComFF` at `recBase = 0`, so it
    lies in the index space of the qubits and the caller has to keep the two apart (see
    `recBandDisjoint_fails_at_zero`). -/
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

/-- **An instance at base 76, with `body = skip`.**

    The outcome is recorded at index `w` and the guard reads index `w`. The measured wire
    `off + 76 + w` is a different index, so resetting the source qubit does not change the
    record. -/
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

/-- **The record index does not depend on the base, and the measured wire does.**

    At two bases with different values the composite lowers to two terms whose measured wires
    differ, while the recorded index and the guarded index are the same term `w.eval env aenv` in
    both. -/
theorem toBaseCom_composite_record_is_base_free
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (base₁ base₂ w : GExpr) (body : Circ)
    (body' : BaseCom dim) (hb : body.toBaseCom aenv dim env off = some body')
    (hne : base₁.eval env aenv ≠ base₂.eval env aenv) :
    ((Circ.seq (Circ.embed base₁ (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv dim env off
        = some (Com.useq
            (Com.meas (off + base₁.eval env aenv + w.eval env aenv)
              (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip)
            (Com.meas (w.eval env aenv) body' Com.cskip)))
      ∧ ((Circ.seq (Circ.embed base₂ (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv
      dim env off = some (Com.useq
            (Com.meas (off + base₂.eval env aenv + w.eval env aenv)
              (Com.embedU (BaseUCom.X (w.eval env aenv))) Com.cskip)
            (Com.meas (w.eval env aenv) body' Com.cskip)))
      ∧ off + base₁.eval env aenv + w.eval env aenv ≠ off + base₂.eval env aenv + w.eval env aenv :=
  ⟨toBaseCom_composite_records_and_reads_one_slot aenv dim off env base₁ w body body' hb,
   toBaseCom_composite_records_and_reads_one_slot aenv dim off env base₂ w body body' hb,
   by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseCom_composite_record_is_base_free

/-- **The two lowerings differ at the general `.ctrl` arm.**

    `toBaseComFF` uses `Circ.toGate?` and `Gate.ctrlBy`, which give `none` on every body outside
    `{I, X, CX}`. `Circ.toBaseCom` lowers the body and passes the result to `Com.control?`
    (`GateLangLower.lean`). The witness is a controlled `H`. The theorem does not say whether
    `Com.control?` succeeds on it. -/
theorem rails_diverge_at_general_ctrl (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv)
    (q t : GExpr) :
    toBaseComFF aenv dim recBase (Circ.ctrl q (Circ.H t)) env off = none
      ∧ (Circ.ctrl q (Circ.H t)).toBaseCom aenv dim env off
          = Com.control? (off + q.eval env aenv)
              (Com.embedU (BaseUCom.H (off + t.eval env aenv))) :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.rails_diverge_at_general_ctrl

/-! ## §4. The same composite under `toBaseComFF`

The record wire of `toBaseComFF` is `recBase + c`, with no `off` and no `base`. The recording `X`
targets `recBase + w` and the guard measures `recBase + w`, at every offset and every base. -/

/-- **The composite writes and reads one record wire.**  The recording `X` targets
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

/-! ## §5. The lowering succeeds on `lowerReady` circuits

`lowerReady` is a decidable predicate on the syntax. `CircBaseComBridge.lowerReady_sound` uses it to
show that `Circ.toBaseCom` succeeds, and this section shows that it is sufficient for `toBaseComFF`
as well (`lowerReady_soundFF`). Statements about the `toBaseComFF` image of a program need this,
because the lowering can return `none`. The helper rules follow `CircBaseComBridge` §1c' and §1d. -/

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

/-- A `cif` FF-lowers when its body does.  The FF and the frozen lowering do not differ in
    content here: `Circ.toBaseCom`'s `cif` arm branches on the bare record index `c`
    (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), so the two differ only by the
    record base (`recBase + c` vs `c`). They agree in totality, which is why the guard is shared. -/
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
theorem toBaseComFF_forRangeDown_foldl (aenv : ArrEnv) (dim recBase : Nat) (env : VarEnv)
    (off : Nat) (v : String) (hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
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

/-- **`lowerReady` is sound for the FF lowering too** — the same decidable syntactic guard
    certifies that the feed-forward-faithful image exists, at every dimension, record base,
    environment and offset.

    ⇒ Every `lowerReady (Circ.expand envD fuel …) = true` fact proved by `rfl` transfers to
    `toBaseComFF` with no new computation. -/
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
      · rw [ite_eq_left hp]; exact iha hf.1 env off
      · rw [ite_eq_right hp]; exact ihb hf.2 env off
  | seq a b iha ihb =>
      intro hlr env off
      have hf : lowerReady a = true ∧ lowerReady b = true := by
        have := hlr; simp only [lowerReady, Bool.and_eq_true] at this; exact this
      exact toBaseComFF_seq_isSome aenv dim recBase env off a b (iha hf.1 env off)
        (ihb hf.2 env off)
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
        (fun k => (toBaseComFF aenv dim recBase b ((v, lo.eval env aenv + k) :: env) off).get
        (hs k)) (fun k => (Option.some_get (hs k)).symm)]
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

/-! ## §6. The wire auditor — source-level offset hygiene

`measWires` and `cifGuardWires` thread `off` through `Circ.embed`.  For `measWires` this is the
wire `Circ.toBaseCom` measures (`off + q`).  For `cifGuardWires` it is not: `Circ.toBaseCom`'s `cif`
arm branches on the bare record index `c`, with no `off`.  The two theorems below answer a question
about the source text: does this program name a `cif` guard slot at an `off` different from the
`mz` that writes it?  A nonempty `orphanGuards` means the program relies on the record index being
offset-free, which the lowering guarantees; it does not mean the emitted `Com` misreads.

The auditor of the classical slots a program writes, offset-free, is `Circ.measSlots`
(`Shor/Program/Elaborate.lean`): `#guard Circ.measSlots (.embed (.lit 100) (.measure (.lit 0)
(.lit 3))) [] [] = [3]` is the `embed`-transparency of the `.measure` arm.  A record-side orphan
check belongs there, against a matching offset-free `cif`-slot collector, not in this file. -/

/-- Every wire a program's `.measure`s measure; this matches `Circ.toBaseCom`'s measured wire
    (`off + q`). -/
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

/-- Every guard slot a program's `.cif`s branch on, shifted to the site's embed offset.
    `Circ.toBaseCom` does not add `off` here — it branches on the bare record index `c` — so this
    is the quantity the orphan audit below is about, not a lowered wire. -/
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

/-- **Orphan guards** — the shifted guard slots a program branches on that are not among the wires
    it measures.

    A nonempty list means the program contains a `cif` whose guard slot is written under a
    different embed offset, so it is correct only because the record index is offset-free.
    `Circ.toBaseCom`'s `cif` reads the record index unshifted, so the emitted `Com` does not
    misread; the condition is still worth flagging, and it is decidable. -/
def orphanGuards (aenv : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) : List Nat :=
  (cifGuardWires aenv c env off).filter (fun w => !((measWires aenv c env off).contains w))

/-- A well-formed measure-and-reset has no orphan guard: `Circ.mz` puts its `measure` and its `cif`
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

/-- …and the auditor does fire on the cross-offset pattern: an `mz` under `Circ.embed base`
    followed by a bare `cif` at the same relative index orphans the guard whenever `base ≠ 0`.
    Together with `mz_has_no_orphan` this shows `orphanGuards` separates the two cases rather than
    always firing.

    This pattern lowers correctly: `toBaseCom_composite_records_and_reads_one_slot` (§3) shows
    the record index is `w` on both sides.  The nonempty list reports that the program's `cif` and
    its `mz` sit at different embed offsets, i.e. that the program depends on the record index
    being offset-free. -/
theorem embedded_mz_then_bare_cif_orphans (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (base w : GExpr) (hbase : 0 < base.eval env aenv) :
    orphanGuards aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off
      = [off + w.eval env aenv] := by
  have hm : measWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off
      = [off + base.eval env aenv + w.eval env aenv] := rfl
  have hc : cifGuardWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env
    off = [off + base.eval env aenv + w.eval env aenv, off + w.eval env aenv] := rfl
  show List.filter
      (fun x => !((measWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip))
        env off).contains x))
      (cifGuardWires aenv (Circ.seq (Circ.embed base (Circ.mz w)) (Circ.cif w Circ.skip)) env off)
        = [off + w.eval env aenv]
  rw [hm, hc]
  simp
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.embedded_mz_then_bare_cif_orphans

/-! ### §6b. Compute-bodied conditionals — telling an adaptive guard from an `mz` tail

A second auditor, for a question `orphanGuards` does not answer: does a program contain a
conditional whose body computes, as opposed to one that merely corrects?

This is genuinely not a naive scan.  A measured-uncompute program is full of `Circ.cif` — every
`Circ.mz q = measure q q ⨾ cif q (X q)` contributes one, and every phase fixup contributes another —
so counting `cif` nodes says nothing.  The discriminator used here is the **Toffoli**: reversible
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

/-- **Does this circuit contain a compute-bodied conditional** — a `Circ.cif` whose body performs
    reversible arithmetic (detected by a `CCX`) rather than a correction? -/
def hasComputeBodiedCif : Circ → Bool
  | .cif _ b => hasToffoli b || hasComputeBodiedCif b
  | .cifPar _ _ _ _ b => hasToffoli b || hasComputeBodiedCif b
  | .ctrl _ b | .embed _ b => hasComputeBodiedCif b
  | .ite _ a b | .seq a b => hasComputeBodiedCif a || hasComputeBodiedCif b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasComputeBodiedCif b
  | _ => false

/-- The discriminator is sharp on the two shapes that matter: a measure-and-reset tail is not
    compute-bodied, while a conditional wrapping a Toffoli is. -/
theorem hasComputeBodiedCif_discriminates (q a b c : GExpr) :
    hasComputeBodiedCif (Circ.mz q) = false
      ∧ hasComputeBodiedCif (Circ.cif q (Circ.CCX a b c)) = true :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.hasComputeBodiedCif_discriminates

end

section FFHoare

open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail
  (outerOf cifSem cifKappa cif_pair_channel embedU_X_pair)

variable {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv}

/-! ### §ff-H.2 The record band's side conditions

A semantic claim through the FF image needs the record band to be disjoint from the qubits and the
record wires to start in `|0⟩`. The first condition is about the syntax and the second about the
state, so they are two definitions. Both are stated over the wires the program measures
(`measWires`) and guards on (`cifGuardWires`). Both take `recBase + w` as the record wire of a
measured wire `w`. That is the wire `toBaseComFF` writes when the slot of the measurement equals its
absolute wire, as in `Circ.measure q q` at offset 0. -/

/-- **The syntactic condition.**  For every measured wire `w`, the wire `recBase + w` is on the
device and is not a wire that the program measures or guards on. (`measWires` reports the absolute
wire, `embed` included.) -/
def RecBandDisjoint (dim recBase : Nat) (aenv : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) :
    Prop :=
  (∀ w ∈ measWires aenv c env off, recBase + w < dim)
  ∧ (∀ w ∈ measWires aenv c env off, ∀ v ∈ measWires aenv c env off, recBase + w ≠ v)
  ∧ (∀ w ∈ measWires aenv c env off, ∀ v ∈ cifGuardWires aenv c env off, recBase + w ≠ v)

/-- **The condition on the state.**  On a basis input, `recBase + w` starts at `0` for every
measured wire `w`. Otherwise the recording `X` flips a wire that already reads 1 and the record is
wrong. -/
def RecBandClear (recBase : Nat) (aenv : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat)
    (f : Nat → Bool) : Prop :=
  ∀ w ∈ measWires aenv c env off, f (recBase + w) = false

/-- At `recBase = 0` the program `Circ.measure q q` violates `RecBandDisjoint`, because the record
wire is the measured wire. -/
theorem recBandDisjoint_fails_at_zero (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (hq : 0 + q.eval env aenv < dim) :
    ¬ RecBandDisjoint dim 0 aenv (Circ.measure q q) env 0 := by
  rintro ⟨-, hne, -⟩
  have hm : (0 + q.eval env aenv) ∈ measWires aenv (Circ.measure q q) env 0 := by
    show (0 + q.eval env aenv) ∈ [0 + q.eval env aenv]
    exact List.mem_singleton_self _
  exact hne _ hm _ hm (Nat.zero_add _)

/-- A program that measures nothing satisfies `RecBandDisjoint` at every `recBase`. -/
theorem recBandDisjoint_skip (dim recBase : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    RecBandDisjoint dim recBase aenv Circ.skip env off :=
  ⟨by simp [measWires], by simp [measWires], by simp [measWires]⟩

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.recBandDisjoint_fails_at_zero
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.recBandDisjoint_skip

/-! ### §FF-H.3 Record-indexed assertions

An assertion of type `DensityMat dim → Prop` cannot be conditioned on a measurement outcome. A
record-indexed assertion takes the record as its first argument. -/

/-- An assertion indexed by the measurement record. -/
abbrev RecPred (dim : Nat) : Type := (Nat → Bool) → DensityMat dim → Prop

/-- **An assertion the unindexed form cannot express**: "if the record read 1 on wire `w` the
    state is `A`, otherwise `B`".  Its truth depends on the record, not only on the state. -/
def BranchOnRecord (dim w : Nat) (A B : DensityMat dim) : RecPred dim :=
  fun m ρ => if m w then ρ = A else ρ = B

/-- `BranchOnRecord` depends on the record: when `A ≠ B`, two records disagree about the same
state. -/
theorem branchOnRecord_is_record_dependent (dim w : Nat) (A B : DensityMat dim) (hAB : A ≠ B) :
    ∃ m₁ m₂ : Nat → Bool, ∃ ρ : DensityMat dim,
      BranchOnRecord dim w A B m₁ ρ ∧ ¬ BranchOnRecord dim w A B m₂ ρ := by
  refine ⟨fun i => i == w, fun _ => false, A, ?_, ?_⟩
  · show (if (w == w) then A = A else A = B)
    simp
  · show ¬ (if false then A = A else A = B)
    simpa using hAB

/-! ### §FF-H.4 What `Circ.mzRecord` does on bit values

`Circ.mzRecord q rec = .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))` measures `q` into
slot `q`. If it read 1, it copies `q` onto `rec` and flips `q` back.

The `#guard`s below run it with `Circ.runOnC`, the executable bit-value semantics with a qubit array
and a classical register. The wires are `q = 0` and `rec = 1`, with two qubits and one classical
slot, and the input `x` is a bitmask over the qubits. They do not test the FF channel, which is
noncomputable. -/

-- x = 0 (q reads 0): the record and the source stay 0.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 0 == ([false, false], [false])
-- x = 1 (q reads 1): the outcome is recorded on wire 1 and the source is reset to 0.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 1 == ([false, true], [true])

/-! **Negative control for `RecBandClear`.**  Start the record wire at 1 (`x = 2`, i.e. `rec`
already set) and the recording is wrong: on a source that reads 0 the record stays 1, and on a
source that reads 1 the `CX` clears it to 0.  In both cases the record is the negation of the
outcome. -/

-- rec starts 1, q reads 0 → record wrongly reads 1.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 2 == ([false, true], [false])
-- rec starts 1, q reads 1 → the CX clears it: record wrongly reads 0.
#guard (Circ.mzRecord (GExpr.lit 0) (GExpr.lit 1)).runOnC [] [] 2 1 3 == ([false, false], [true])

/-! In these four runs the record ends as `rec₀ XOR outcome`, which is the outcome exactly when
`rec₀ = 0` (`RecBandClear`). -/

/-! ### §ff-H.5 The recording measurement

The FF lowering of `Circ.measure q c` measures wire `off + q` and, on outcome `1`, applies `X` to
the record wire `recBase + c`.  On a clear record wire that leaves the record holding the measured
bit, at an arbitrary wire and an arbitrary `dim`. -/

/-- **The record grows.**  On a basis input with a clear record wire, the FF lowering of
    `Circ.measure q c` leaves the record wire holding the measured bit.

    The hypothesis `hclear` is the content of `RecBandClear` at this wire. Without it the record
    would be `rec₀ XOR outcome`. -/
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
  · rw [ite_eq_left h,
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f _
        (f_to_vec_X_uc_eval dim (recBase + c.eval env aenv) hrec f), hclear, h]
    rfl
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h])]
    show c_eval (Com.cskip : BaseCom dim) (pureOf dim f) = _
    rw [BaseCom.c_eval_skip, h]
    congr 1
    funext i
    by_cases hi : i = recBase + c.eval env aenv
    · subst hi; simp [update, hclear]
    · simp [update, hi]

/-- **The same rule for an off-diagonal pair `|f⟩⟨g|`.**

    The FF measurement records both labels' bits, with coefficient `[f n = g n]` for the measured
    wire `n`: a pair whose labels disagree on the measured wire is annihilated, which is the
    decoherence a measurement causes. At `g := f` the coefficient is `1` and this is the diagonal
    rule above. -/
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
    · simp only [cifSem, hb, ite_true, hh, Bool.not_false]
    · simp only [Bool.not_eq_true] at hb
      simp only [cifSem, hb, ite_false, Bool.false_eq_true]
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

/-! ### §FF-H.7 `Circ.mz` under `toBaseComFF`

`Circ.mz q = .seq (.measure q q) (.cif q (.X q))` uses its data wire as its record slot. Under
`Circ.toBaseCom` at offset 0 the record index is the measured wire, so the reset clears the record.
Under `toBaseComFF` the outcome goes to `recBase + q`, which the reset leaves alone when it differs
from `off + q`.

The hypothesis `hne` of `ff_mz_records_and_resets` states that the two indices differ. The proof
does not use it: when they coincide, the outer `update` gives the right value. -/

-- `Circ.mz` measures and resets, with the outcome in the classical register
--   (`runOnC`, one qubit, one slot).
#guard (Circ.mz (GExpr.lit 0)).runOnC [] [] 1 1 0 == ([false], [false])
#guard (Circ.mz (GExpr.lit 0)).runOnC [] [] 1 1 1 == ([false], [true])

/-- The FF lowering of `Circ.mz`: record onto `recBase + q`, then reset `off + q` conditioned on
    that wire — two measurements, the second reading the first's record. -/
theorem toBaseComFF_mz (aenv : ArrEnv) (dim recBase off : Nat) (env : VarEnv) (q : GExpr) :
    toBaseComFF aenv dim recBase (Circ.mz q) env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (recBase + q.eval env aenv))) Com.cskip)
          (Com.meas (recBase + q.eval env aenv)
            (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)) := rfl

/-- **`Circ.mz` records and resets.**  The record wire ends holding the measured bit and the
    data wire ends at `0`. -/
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
  · rw [ite_eq_left h,
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f _
        (f_to_vec_X_uc_eval dim (recBase + q.eval env aenv) hrec f), hclear,
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim
        (recBase + q.eval env aenv) hrec _ _ _]
    rw [ite_eq_left (by simp [update]),
      FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ _ _
        (f_to_vec_X_uc_eval dim (off + q.eval env aenv) hq _)]
    congr 1
    funext i
    by_cases hi : i = off + q.eval env aenv
    · subst hi; simp [update, h]
    · by_cases hj : i = recBase + q.eval env aenv
      · subst hj; simp [update, h]
      · simp [update, hi, hj]
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h])]
    show c_eval (Com.meas (recBase + q.eval env aenv) _ Com.cskip)
      (c_eval (Com.cskip : BaseCom dim) (pureOf dim f)) = _
    rw [BaseCom.c_eval_skip,
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf dim
        (recBase + q.eval env aenv) hrec _ _ f, ite_eq_right (by simp [hclear])]
    show c_eval (Com.cskip : BaseCom dim) (pureOf dim f) = _
    rw [BaseCom.c_eval_skip]
    congr 1
    funext i
    by_cases hi : i = off + q.eval env aenv
    · subst hi; simp [update, h]
    · by_cases hj : i = recBase + q.eval env aenv
      · subst hj; simp [update, hclear, h]
      · simp [update, hi, hj]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.ff_measure_grows_the_record
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.ff_measure_grows_the_record_pair
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseComFF_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.ff_mz_records_and_resets

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.branchOnRecord_is_record_dependent


end FFHoare

end FormalRV.Shor.ProgramAdapters.CircBaseComFF
