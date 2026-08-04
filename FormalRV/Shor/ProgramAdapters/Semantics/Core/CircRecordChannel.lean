/-
  FormalRV.Shor.ProgramAdapters.CircRecordChannel
  ──────────────────────────────────────────────
  ★★★ THE HINGE: the shipped program's measured-and-recorded reset, identified with the object the
  repo's density-channel theory is already stated about.

  ## What this closes

  A previous audit concluded that the measured / feed-forward fragment "has no semantics" and needed
  new mathematics.  That was wrong twice over:

  * `Circ.denote` is total on `measure`/`cif` and its state is `(qubits, classical bits)`;
  * `Circ.toBaseCom` lowers them into `BaseCom`, whose `Com.meas` arm is a genuine two-projector
    branch sum (`Core/DensitySem.lean:36`).

  What `mzRecord` is outside is `toEGate`'s fragment — necessarily, because `EGate.mz` DISCARDS the
  measured bit and `Gate` has no classical register.  `mzOnly_rejects_mzRecord`
  (`CircEGateBridge.lean:505`) says exactly that and nothing more; it is a `Bool` equation about one
  syntactic predicate at one literal instance, and it names no semantics function.

  ## The one line that unlocks the transplant

  `CircBaseComBridge.mzRecord_toBaseCom` gives the lowering in raw `Com` constructors.  §1 below
  observes that its inner body is **definitionally `recordResetBody`** — so the ~27 gated theorems in
  `RecycledQFT/Support/RecycledOutcomeRecord.lean`, all stated about
  `Com.meas ctrl (recordResetBody ctrl rec) Com.cskip`, apply to the SHIPPED PROGRAM with no
  re-proving.  §2 transports one of them to show the connection is real rather than notional.

  This module is separate from `CircBaseComBridge` because `RecycledOutcomeRecord`'s import closure
  is 284 modules and that bridge's is 4.  A consumer that only needs the lowering must not be made
  to carry the density theory.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircRecordChannel

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord

set_option autoImplicit false

/-! ## §1. The identification -/

/-- **The lowered `cif` body IS `recordResetBody`** — definitionally, not up to a rewrite. -/
theorem inner_eq_recordResetBody (dim ctrl rec : Nat) :
    (Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec))
      (Com.embedU (BaseUCom.X ctrl)) : BaseCom dim)
      = recordResetBody ctrl rec := rfl

/-- **★★★ THE HINGE.**  `Circ.mzRecord` lowers to the outer measurement followed by exactly the
shape every recorded-reset theorem in the repo is stated about. -/
theorem mzRecord_toBaseCom_record (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) :
    (Circ.mzRecord q rec).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
          (Com.meas (off + q.eval env aenv)
            (recordResetBody (off + q.eval env aenv) (off + rec.eval env aenv))
            Com.cskip)) := rfl

/-! ## §2. A transported theorem, to show the hinge bears weight

`recordMeas_ctrl_reset` (`RecycledOutcomeRecord.lean:279`) says the recycled wire is returned to
`|0⟩` support by the measured record-reset.  It is stated about
`Com.meas ctrl (recordResetBody ctrl rec) Com.cskip`; by §1 that is literally the second component
of the shipped program's lowering, so the transport is an application, not a proof. -/

/-- **★ The recycled wire really is returned to `|0⟩`, for the PROGRAM's own recorded reset.**
No new density reasoning: this is `recordMeas_ctrl_reset` at the lowered term. -/
theorem mzRecord_ctrl_reset (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr)
    (hc : off + q.eval env aenv < dim) (hr : off + rec.eval env aenv < dim)
    (hcr : off + q.eval env aenv ≠ off + rec.eval env aenv)
    (τ : DensityMat dim) :
    BaseUCom.proj (off + q.eval env aenv) dim false
        * BaseCom.c_eval (Com.meas (off + q.eval env aenv)
            (recordResetBody (off + q.eval env aenv) (off + rec.eval env aenv)) Com.cskip) τ
      = BaseCom.c_eval (Com.meas (off + q.eval env aenv)
          (recordResetBody (off + q.eval env aenv) (off + rec.eval env aenv)) Com.cskip) τ :=
  recordMeas_ctrl_reset _ _ hc hr hcr τ

/-! ## §3. The SECOND hinge — `cphaseC` IS `scCPhase`

The measured/feed-forward arm of the GE2021 exponent register is built from two constructors, not
one: `Circ.mzRecord` (§1–§2) reads a window bit, and `Circ.cphaseC` (`GateLang.lean:206`) applies
the classically-controlled phase correction.  The repo's deferred-measurement theory — the whole
`scCPhase_recFold_coherent` / `c_eval_recFold_crz_eq` family — is stated about
`SemiClassicalQFT.scCPhase` (`SemiClassicalQFT.lean:49`), and until now nothing said the shipped
program's constructor lowers to it.  It does, definitionally.

⚠ The angle is the language's own convention `-(π/2^k)`, so a consumer instantiating a fold's angle
function must supply `fun t => -(π/2^(…))` and not the bare gap index.  This is where plan finding
**C-3** (the shipped `gExpWindowPrep` passes `(g−t)+1` where the repo convention wants the gap)
becomes visible as a mismatch of ARGUMENTS rather than of objects: the lowering below is correct at
every `k`, and it is the CALLER that picks the wrong `k`. -/

/-- **★★★ The classically-controlled phase lowers to `scCPhase`** — definitionally, so every
theorem in the semi-classical / recycled deferral theory applies to the shipped program's own
constructor with nothing to re-prove.

Pairs with `CircBaseComBridge.cphaseC_toBaseCom_isSome`, which is the `isSome` obligation any use
of `toBaseCom!` must carry (`comReady_not_sound`). -/
theorem cphaseC_toBaseCom_scCPhase (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) :
    (Circ.cphaseC c b k).toBaseCom aenv dim env off
      = some (FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase (dim := dim)
          (off + c.eval env aenv) (off + b.eval env aenv)
          (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))) := rfl

/-- **…and the measurement inside it is REAL.**  `scCPhase_c_eval` exhibits both projected
branches, so the lowering is not a coherent gate wearing a measurement's name.  Transported here at
the program's own wire indices. -/
theorem cphaseC_c_eval (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c b k : GExpr) (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval (FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase (dim := dim)
        (off + c.eval env aenv) (off + b.eval env aenv)
        (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))) ρ
      = BaseCom.c_eval
          (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv)))
            (off + b.eval env aenv)))
          (BaseUCom.proj (off + c.eval env aenv) dim true * ρ
            * (BaseUCom.proj (off + c.eval env aenv) dim true).conjTranspose)
        + (BaseUCom.proj (off + c.eval env aenv) dim false * ρ
            * (BaseUCom.proj (off + c.eval env aenv) dim false).conjTranspose) :=
  FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase_c_eval _ _ _ ρ

/-- **⚠ `cphaseC` and `cphase` are DIFFERENT objects**, and the difference is a measurement.  The
coherent `Circ.cphase` lowers to an `embedU` (a unitary); the classical `Circ.cphaseC` lowers to a
`Com.meas`.  A weld that confused them would replace a channel by a unitary silently, so the
distinction is recorded as a Prop. -/
theorem cphaseC_ne_cphase_lowering (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b k : GExpr) :
    (Circ.cphaseC a b k).toBaseCom aenv dim env off
      ≠ (Circ.cphase a b k).toBaseCom aenv dim env off := by
  rw [cphaseC_toBaseCom_scCPhase, CircBaseComBridge.cphase_toBaseCom]
  -- one is a `Com.meas`, the other a `Com.embedU`; distinct constructors.
  simp [FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase]

end FormalRV.Shor.ProgramAdapters.CircRecordChannel

#verify_clean FormalRV.Shor.ProgramAdapters.CircRecordChannel.inner_eq_recordResetBody
#verify_clean FormalRV.Shor.ProgramAdapters.CircRecordChannel.mzRecord_toBaseCom_record
#verify_clean FormalRV.Shor.ProgramAdapters.CircRecordChannel.mzRecord_ctrl_reset
#verify_clean FormalRV.Shor.ProgramAdapters.CircRecordChannel.cphaseC_toBaseCom_scCPhase
#verify_clean FormalRV.Shor.ProgramAdapters.CircRecordChannel.cphaseC_c_eval
#verify_clean FormalRV.Shor.ProgramAdapters.CircRecordChannel.cphaseC_ne_cphase_lowering
