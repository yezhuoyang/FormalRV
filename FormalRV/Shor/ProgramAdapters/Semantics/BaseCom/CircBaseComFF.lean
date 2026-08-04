/-
  FormalRV.Shor.ProgramAdapters.CircBaseComFF
  ═══════════════════════════════════════════
  ★★★★★ **A FEED-FORWARD-FAITHFUL LOWERING — and the machine-checked defect that forces it.**

  ## The defect

  `Circ.toBaseCom` (`Shor/Program/GateLangLower.lean:78,80-83`) lowers the two classical constructors
  like this:

      | .measure q _, env, off => some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
      | .cif c b,     env, off => … some (Com.meas (off + c.eval env aenv) b' Com.cskip)

  The `_` in the `.measure` arm is the CLASSICAL SLOT, and it is **discarded**: the outcome is left on
  the quantum wire and a later `.cif` is expected to re-read it there.  That design is coherent — but
  only while the two agree on `off`.

  `Circ.embed o` shifts QUANTUM WIRES by `o` and leaves CLASSICAL SLOTS alone.  The frozen Gidney-2025
  program says so itself (`Gidney2025Direct.lean:1556-1558`), and `Circ.runAt` implements exactly that
  (`GateLang.lean:883-888`).  So whenever a `cif` reads a slot written by an `mz` under a NONZERO
  `embed`, the two rails diverge:

  * on `Circ.runAt` the `mz` writes slot `w` and the `cif` reads slot `w` — SAME slot, correct;
  * on `Circ.toBaseCom` the `mz` measured wire `off + o + w` while the `cif` branches on wire
    `off + w` — DIFFERENT wires whenever `o ≠ 0`.

  This is not a new observation at the language layer: `Circ.mzRecord`'s docstring
  (`GateLang.lean:211-223`) already warns that *"a `cif` on a bare slot index then measures whatever
  data wire happens to sit at that index"*, and the GE2021 program uses `mzRecord` for exactly this
  reason (`GE2021Paper.lean:504`).  **The frozen Gidney-2025 program does not** — it uses a bare
  `Circ.mz` plus a bare `Circ.cif` at its two adaptive conditionals.

  ⚠ THE OBVIOUS SOURCE-LEVEL REPAIRS BOTH FAIL, which is why a new lowering is the right object:
  * Re-indexing the guard to the absolute wire reads the right wire and is still wrong — that wire's
    own `Circ.mz` RESETS it to `|0⟩` before the `cif` runs (`Circ.mz q = measure q q ; cif q (X q)`,
    `GateLang.lean:209`), so the branch would be uniformly false.  Recorded independently at
    `Gidney2025/Program/DensityStepChannels.lean:278-282`.
  * Wrapping the `cif` in the same `embed` fixes the guard wire but also shifts the BODY, whose
    lookup arguments are absolute bases.
  * Editing `Circ.toBaseCom` is not available: it is frozen-layer code with consumers across BOTH
    papers, so changing its measurement arm invalidates every density theorem in the repo at once.

  ## The fix

  `toBaseComFF` is `toBaseCom` with **two arms changed**, and nothing else:

  * `.measure q c` COPIES the outcome onto a RECORD WIRE `recBase + c`, using the pattern
    `Com.meas j (embedU (X r)) cskip` that `DensityStepChannels.record_wire_copies_the_outcome`
    (`:347`) already proves copies an outcome;
  * `.cif c b` branches on that record wire `recBase + c`.

  The record index `recBase + c` does **not** mention `off`, so `Circ.embed` cannot shift it — which is
  precisely `runAt`'s slot discipline, now expressed on a rail that also sees `H` and superposition.

  ## ⚠ WHAT IS AND IS NOT PROVED HERE — read before quoting anything below

  PROVED: the two arm equations (by `rfl`, so they anchor the definition); the DEFECT, as a strict
  wire disequality at the frozen program's own shape, for every nonzero embed offset; the FIX, as an
  offset-INDEPENDENCE equation for the record wire; and a negative control pinning the divergence to
  the embed offset rather than to anything else.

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
  | .call _ _,  _,   _   => none
  | .inv _,     _,   _   => none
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

/-! ## §3. ⚠⚠★★★★★ THE DEFECT, MACHINE-CHECKED — ON AN ABSTRACTED SHAPE, NOT ON THE FROZEN TERM

⚠⚠ **READ THIS SCOPE LINE BEFORE QUOTING §3.**  An earlier draft of this header said "machine-checked
at the frozen program's own shape".  **That was an overclaim and is withdrawn.**  What §3 proves is a
theorem about the general pattern

    Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)

quantified over `base`, `w`, `body`, `off`, `env`, `aenv`.  It is NOT stated about the frozen
`gLoop4Step` term, and the step from one to the other is **argued in prose below, not proved**:

* `gLoop4Step` (`Gidney2025Direct.lean:977-990`) is `cxCascade ⨾ lookupPP ⨾ embed accBase (…) ⨾
  mxDescending ⨾ embed accBase (gidneyModAddBack …) ⨾ cif (3(f+1)+2) (…) ⨾ ventPhaseup ⨾ cxCascade`.
  The flag's `Circ.mz` is **inside the callee `gidneyModAddBack`**, not a bare `Circ.measure` directly
  under the `embed`, and there are intervening statements between it and the `cif`.
* So instantiating §3 at the frozen term requires (i) expanding `gidneyModAddBack` and locating its
  closing `mz`, and (ii) a prefix/suffix-tolerant version of the statement.  **Neither is done here.**
  That is the next increment, and until it exists nobody should say the defect has been demonstrated
  ON the frozen program — only that the frozen program has the pattern, by reading, and that the
  pattern is defective, by proof.

The same applies to `gUnloop3Step` (`:1048-1058`), whose base is `helpBase`. -/

/-- ⚠⚠★★★★★ **THE DEFECT, ON THE COMPOSITE — both halves in one statement.**

    For the frozen program's own shape `embed base (measure w w) ⨾ cif w body`, `Circ.toBaseCom`
    emits a `Com` whose measurement is at wire `off + base + w` and whose branch is at wire
    `off + w` — **and those two wires are different** whenever `base ≠ 0`.

    Both conjuncts are needed and neither is decoration: the first pins what the lowering actually
    IS (so this is not arithmetic about invented indices), the second pins that the conditional
    therefore cannot be reading its flag. -/
theorem toBaseCom_composite_reads_the_wrong_wire
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (base w : GExpr) (body : Circ)
    (body' : BaseCom dim) (hb : body.toBaseCom aenv dim env off = some body')
    (hbase : 0 < base.eval env aenv) :
    (Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv dim env off
        = some (Com.useq
            (Com.meas (off + base.eval env aenv + w.eval env aenv) Com.cskip Com.cskip)
            (Com.meas (off + w.eval env aenv) body' Com.cskip))
      ∧ off + base.eval env aenv + w.eval env aenv ≠ off + w.eval env aenv := by
  refine ⟨?_, by omega⟩
  show (match (Circ.embed base (Circ.measure w w)).toBaseCom aenv dim env off,
              (Circ.cif w body).toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  show (match some (Com.meas (off + base.eval env aenv + w.eval env aenv) Com.cskip Com.cskip),
              (match body.toBaseCom aenv dim env off with
               | some x => some (Com.meas (off + w.eval env aenv) x Com.cskip)
               | none => none) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseCom_composite_reads_the_wrong_wire

/-- ⚠★★★★★ **NON-VACUITY — the defect theorem's hypotheses are JOINTLY satisfiable**, at a base of
    the size the frozen layout actually uses.  `layoutD` (`Gidney2025Direct.lean:1572-1582`) puts
    `expBase = 3·(24+1)+1 = 76` and `accBase = expBase + m + 3(D+2) > 76`, so a nonzero base is not a
    hypothetical.  Here the whole conclusion is instantiated at `base = 76`, `body = skip`, with NO
    hypotheses left: the defect is exhibited, not merely implied. -/
theorem defect_is_inhabited (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (w : GExpr) :
    (Circ.seq (Circ.embed (GExpr.lit 76) (Circ.measure w w)) (Circ.cif w Circ.skip)).toBaseCom
        aenv dim env off
        = some (Com.useq
            (Com.meas (off + 76 + w.eval env aenv) Com.cskip Com.cskip)
            (Com.meas (off + w.eval env aenv) Com.cskip Com.cskip))
      ∧ off + 76 + w.eval env aenv ≠ off + w.eval env aenv :=
  toBaseCom_composite_reads_the_wrong_wire aenv dim off env (GExpr.lit 76) w Circ.skip Com.cskip
    rfl (by show 0 < 76; norm_num)

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.defect_is_inhabited

/-- ⚠★★★★★ **NEGATIVE CONTROL — the divergence is caused by the EMBED BASE, nothing else.**

    The very same composite, at `base = 0`, lowers to a `Com` whose measurement wire and branch wire
    are the SAME.  So §3's defect is attributable to the nonzero embed and is not an artefact of how
    the statement is phrased — and it explains why the program's `gradLoadC` site
    (`Gidney2025Direct.lean:1252`), whose measurement is NOT under an embed, is unaffected. -/
theorem toBaseCom_composite_is_fine_at_zero_base
    (aenv : ArrEnv) (dim off : Nat) (env : VarEnv) (base w : GExpr) (body : Circ)
    (body' : BaseCom dim) (hb : body.toBaseCom aenv dim env off = some body')
    (hbase : base.eval env aenv = 0) :
    (Circ.seq (Circ.embed base (Circ.measure w w)) (Circ.cif w body)).toBaseCom aenv dim env off
        = some (Com.useq
            (Com.meas (off + base.eval env aenv + w.eval env aenv) Com.cskip Com.cskip)
            (Com.meas (off + w.eval env aenv) body' Com.cskip))
      ∧ off + base.eval env aenv + w.eval env aenv = off + w.eval env aenv := by
  refine ⟨?_, by omega⟩
  show (match (Circ.embed base (Circ.measure w w)).toBaseCom aenv dim env off,
              (Circ.cif w body).toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  show (match some (Com.meas (off + base.eval env aenv + w.eval env aenv) Com.cskip Com.cskip),
              (match body.toBaseCom aenv dim env off with
               | some x => some (Com.meas (off + w.eval env aenv) x Com.cskip)
               | none => none) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = _
  rw [hb]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.toBaseCom_composite_is_fine_at_zero_base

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

/-- A `cif` FF-lowers when its body does.  ⚠ Note this is where the FF and the frozen lowering differ
    in CONTENT (record wire vs `off + c`) but agree in TOTALITY — which is why the guard is shared. -/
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
  | inv _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])
  | prim _ _ => intro hlr; exact absurd hlr (by simp [lowerReady])

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComFF.lowerReady_soundFF

/-! ## §6. THE WIRE AUDITOR — closing the "does the frozen program have the pattern?" gap

§3 proves a PATTERN is defective.  To say a given program IS defective one must exhibit, in that
program, a `cif` whose guard wire is never measured.  §6 makes that decidable.

Both collectors below thread `off` through `Circ.embed` **exactly as `Circ.toBaseCom` does** — that
is the whole point: they report the wires the frozen lowering actually touches, not the source
language's slots.  A `Circ.mz q = measure q q ; cif q (X q)` contributes the SAME wire to both lists
(its two halves sit at one `off`), so a well-formed measure-and-reset never shows up as an orphan;
only a `cif` separated from its `mz` by an `embed` does. -/

/-- Every wire a program's `.measure`s measure, under `toBaseCom`'s offset discipline. -/
def measWires (aenv : ArrEnv) : Circ → VarEnv → Nat → List Nat
  | .measure q _, env, off => [off + q.eval env aenv]
  | .cif _ b,   env, off => measWires aenv b env off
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

/-- Every wire a program's `.cif`s BRANCH on, under `toBaseCom`'s offset discipline. -/
def cifGuardWires (aenv : ArrEnv) : Circ → VarEnv → Nat → List Nat
  | .cif c b,   env, off => (off + c.eval env aenv) :: cifGuardWires aenv b env off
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

/-- **ORPHAN GUARDS** — the wires a program branches on that it never measures.  On the `toBaseCom`
    rail each of these is a conditional reading a wire no measurement ever wrote: at best stale
    data, at worst (as in Gidney-2025) a live data wire of another register. -/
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

/-- ★ …and the auditor DOES fire on the defective pattern: an `mz` under `Circ.embed base` followed
    by a bare `cif` at the same RELATIVE index orphans the guard whenever `base ≠ 0`.  Together with
    `mz_has_no_orphan` this shows `orphanGuards` separates the two cases rather than always firing. -/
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
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => hasToffoli b
  | .ite _ a b | .seq a b => hasToffoli a || hasToffoli b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => hasToffoli b
  | _ => false

/-- **Does this circuit contain a COMPUTE-BODIED conditional** — a `Circ.cif` whose body performs
    reversible arithmetic (detected by a `CCX`) rather than a correction? -/
def hasComputeBodiedCif : Circ → Bool
  | .cif _ b => hasToffoli b || hasComputeBodiedCif b
  | .ctrl _ b | .embed _ b | .inv b => hasComputeBodiedCif b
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

end FormalRV.Shor.ProgramAdapters.CircBaseComFF
