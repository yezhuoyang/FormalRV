/-
  FormalRV.Shor.Program.GateLangLower — lowering `Circ` into the repo's FULL quantum IR.

  `Circ.toGate?` targets `Gate` = X/CX/CCX, the reversible-classical fragment, so it refuses
  `H`, `Rz`, `measure` and `cif` — exactly the constructors GE2021's interleaved, recycled
  semi-classical QFT is made of.  The fix is to lower into a richer target.  The repo already
  has one:

      UCom U dim   : seq | app1 | app2 | app3            -- carries H, Rz, CNOT, …
      Com  U dim   : cskip | useq | embedU | meas        -- `meas n c₁ c₂` = measure wire `n`,
                                                            run `c₁` if 1, `c₂` if 0

  `Com.meas` is measurement WITH classical branching, so our `measure`/`cif` pair lowers
  directly, and the derived `mz q c = measure q c ; cif c (X q)` becomes
  `Com.meas q (X q) cskip` — measure, flip back if it read 1.  That is measure-and-reset stated
  as what it physically is.

  ## The classical-bit convention

  Our `measure q c` stores an outcome in classical register slot `c`, and `cif c body` may use
  it arbitrarily later.  `Com.meas` instead FUSES measurement with its use, so a stored bit has
  no direct counterpart.  We therefore lower under the convention that a classical slot is
  identified with the wire it was measured from, i.e. `cif c body ↦ Com.meas c body cskip`.
  This is sound because measuring an already-collapsed wire is idempotent — re-measuring
  returns the same outcome — so repeated uses of one measurement lower to repeated `meas` on a
  wire that has already collapsed.  Programs must therefore use `measure q q`.

  ## An honest limitation, stated up front

  Every gate in the target is NONCOMPUTABLE: `BaseUCom.H`/`X`/`Rz`/`CNOT` live inside
  `noncomputable section` (Core/QuantumGate.lean:71-204) because they carry real angles, and
  `Gate.toUCom` is a `noncomputable def`.  So this lowering CANNOT be `#eval`-ed, flattened, or
  numerically welded the way `toGate?` was.  Anything proved about it has to be proved, not
  evaluated.  That is a property of the repo's quantum IR, not of this lowering — and it is
  precisely why the reversible fragment was the part we could check numerically.
-/
import FormalRV.QParam.GateLang
import FormalRV.Core.GateToUComDef
import FormalRV.Core.ControlCompile

namespace FormalRV.Shor.Program.GateLang

open FormalRV.Framework
open FormalRV.BQAlgo (Gate.toUCom)

/-- The fragment `toBaseCom` accepts: anything except an un-inlined `call`, an unresolved
    `inv`, or a `prim` (a NAMED unitary has no `BaseCom` body — lowering it would silently
    emit nothing).  (Unlike `toGate?`, `H`/`Rz`/`measure`/`cif` are all in range here.) -/
def Circ.comReady : Circ → Bool
  | .call _ _ _       => false
  | .prim _ _         => false
  | .cif _ b | .ctrl _ b | .embed _ b => b.comReady
  -- ★ a record parity lowers only over a `Circ.parBody` body (one unitary leaf)
  | .cifPar _ _ _ _ b => Circ.parBody b
  | .ite _ a b | .seq a b => a.comReady && b.comReady
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.comReady
  | _                 => true

/-- **Lowering into the repo's `BaseCom`.**  `off` accumulates `embed` shifts, exactly as in
    `runAt`.  Returns `none` only when the program still contains an un-inlined `call`/`inv`
    or a `prim`, or a quantum `ctrl` whose body either does not itself lower, LOWERS TO A
    MEASUREMENT (a controlled measurement is not a controlled unitary — refusing is the
    correct semantics, not a limitation), or has the control wire inside one of its own
    gates' wire footprints (where the projector semantics of a control is provably false —
    `Framework.control_formula_fails_on_support_wire`).

    `Rz q k` carries the angle `-π/2^k`, matching the language's documented meaning and the
    repo's own QFT ladder angle `ladderAngleAt`. -/
noncomputable def Circ.toBaseCom (aenv : ArrEnv) (dim : Nat) :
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
  -- ★★★ MEASURE, AND ACTUALLY RECORD IT.  The second index is no longer discarded.
  --
  -- This arm used to read `| .measure q _, env, off => Com.meas (off + q) cskip cskip` — it
  -- PATTERN-MATCHED THE RECORD INDEX AWAY, so the outcome was stored nowhere and a later `cif c`
  -- could only recover it by RE-MEASURING the source qubit.  That is why `Circ.classicalOK`
  -- demanded `q == c`: the alias was not a convention, it was the only way the value survived.
  --
  -- `Com` has no classical store (`c_eval` threads one density matrix), so the record lives on a
  -- WIRE: measure the qubit and, on outcome 1, flip the record wire.  Same construction the
  -- feed-forward rail uses (`CircBaseComFF`: `Com.meas j (embedU (X r)) cskip`), now on the
  -- canonical one.  The record keeps holding the outcome after the source qubit is reset or
  -- reused — exactly what the aliased form could not do.
  --
  -- ⚠⚠⚠ **THIS WRITES `r := r₀ XOR outcome`, NOT `r := outcome`, AND THE DIFFERENCE IS A
  -- PRECONDITION AND A DISCIPLINE.**  `Com` has no way to CLEAR a wire, so:
  --   (i)  RECORDS START AT |0>.  That is the contract, and it is what makes the XOR an
  --        assignment.  It is a precondition on the INPUT STATE, not something this arm can
  --        enforce — nothing in `toBaseCom` inspects the initial value of wire `c`.
  --   (ii) A SLOT IS WRITTEN AT MOST ONCE.  A second `measure _ -> c[k]` would XOR the second
  --        outcome onto the first and destroy both.  `FormalRV/QParamSpec/Parser.lean`'s `checkFile` REFUSES
  --        a program that writes a slot twice, which is where (ii) is actually enforced.
  -- Under (i) and (ii) the record holds the outcome, and a `cif` on it reads exactly that.
  --
  -- ⚠ THE RECORD INDEX IS **NOT** SHIFTED BY `off`.  `Circ.runAt` does not shift it either
  -- (`rd s.c (c.eval env aenv)` against `rd s.q (off + …)`), so this is the arm-for-arm image of
  -- the reference semantics rather than a second convention.  Measured: zero measurements sit
  -- under an `embed` anywhere in the five programs or their gadget closure, so no existing term
  -- changes meaning; the choice only binds programs written from here on.
  -- ★★★ THE RECORD INDEX IS RESOLVED AGAINST THE UNIT'S RECORD BASE (2026-08-31).  `c[j]` is
  -- 0-BASED PER UNIT, so its absolute wire is `recBaseOf env + j` — the same place `blockCtx.rbase`
  -- makes `eventProb` read.  Before this the arm wrote the RAW `j`, and the two disagreed; see
  -- `recBaseVar`'s docstring for the `50_Shor.prog` defect that exposed it.
  | .measure q c, env, off =>
      some (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip)
  -- classical feedback: `meas c body cskip` runs `body` exactly when RECORD `c` reads 1.
  -- ⚠ THE GUARD MUST USE THE SAME RESOLUTION AS THE WRITE ABOVE, or a `cif` reads a wire the
  -- `measure` never wrote.
  | .cif c b,   env, off =>
      match b.toBaseCom aenv dim env off with
      | some b' => some (Com.meas (c.eval env aenv) b' Com.cskip)
      | none    => none
  -- ★★ A RECORD PARITY LOWERS PER RECORD — the reviewed lowering (RECORD_PARITY_GUARD.md §7):
  --   `Com.meas rec(k) B' cskip` for every selected `k < n`, in order, `cskip` for the rest — the
  --   image of `forRange v 0 n (ite cond (cif rec body) skip)`.  For an involutive body the
  --   product is the body applied once iff the parity is 1.  No fresh wire.
  --   ⚠ ONLY OVER A `Circ.parBody` BODY — one unitary leaf — so a lowered parity always carries its
  --   body's lowering (and cost), selected record or not; any other body is refused.
  | .cifPar v n c q b, env, off =>
      match Circ.parBody b with
      | false => none
      | true =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          match acc, (if q.eval ((v, k) :: env) aenv then
                        (match b.toBaseCom aenv dim ((v, k) :: env) off with
                         | some b' => some (Com.meas (c.eval ((v, k) :: env) aenv) b' Com.cskip)
                         | none    => none)
                      else some Com.cskip) with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  -- ★ CONTROLLED PHASE — this arm must precede the general `.ctrl` arm below.
  --
  -- `Circ.CZ a b = .ctrl a (.Rz b 0)` and `Circ.cphase a b k = .ctrl a (.Rz b k)`
  -- (GateLang.lean:202/204).  The general `.ctrl` arm routes its body through
  -- `toGate?`, which is `none` on `.Rz` (GateLang.lean:984) because `Gate` is
  -- `{I,X,CX,CCX,seq}` with no Z.  So before this arm existed, EVERY controlled
  -- phase in the language lowered to `none` -- and since `toBaseCom!` is
  -- `.getD Com.cskip`, any weld through it over a program containing a `CZ` was a
  -- true theorem about the IDENTITY.  That is the paper's own `maskedPhaseFlips`
  -- (GidneyPrograms.lean:298) and therefore `phaseupPP`.
  --
  -- The emitted term is DEFINITIONALLY `FormalRV.Framework.BaseUCom.controlled_Rz`
  -- (QPE/QPE.lean:50) at the same arguments, so the link to the proved
  -- controlled-phase theory is `rfl` in any module that can see both.  It is
  -- written out rather than imported because this module sits in the FROZEN
  -- program layer (check_layering R8) with a 4-module import closure, and QPE is
  -- neither `Core/*` nor part of that layer.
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
  -- ★ GENERAL QUANTUM CONTROL — REWIRED (2026-08-13) through the Core control compiler.
  --
  -- Lower the BODY (recursively, so `H`/`Rz`/nested loops are all in range — the old
  -- route through `Circ.toGate?` + `Gate.ctrlBy` refused every body outside {I,X,CX}
  -- because `Gate` has no 3-control gate), then compile the control with
  -- `Com.control?` (Core/ControlCompile.lean §4): per-`embedU`-leaf `BaseUCom.control`
  -- — {R, CNOT} is CLOSED under one control (ABC decomposition + the proved CCX tree) —
  -- guarded per leaf by the adequacy hypothesis `control ∉ leaf.support`, with
  -- `cskip ↦ cskip` and `meas ↦ none`.
  --
  -- ⚠ Deliberately NOT "extract the composite unitary and control it": the extractor
  -- maps `cskip` to `SKIP = ID 0`, a gate AT WIRE 0, and every unrolled loop lowers
  -- with a `cskip` seed — the whole-body route is NON-UNITARY at control wire 0 over
  -- any loop (numerics: .recycle_design/validate_ctrl_arm_rewire.py, check N1a).
  --
  -- A MEASURED body under `ctrl` stays `none` (`Com.control?`'s `meas` arm): a
  -- controlled measurement is not a controlled unitary, and refusing is the correct
  -- semantics — the caller must restructure, not this arm reinterpret.
  --
  -- ⚠⚠ ADEQUACY IS NOT PROVED, AND THE TWO CITATIONS THAT SAID IT WAS DID NOT EXIST.
  -- This comment used to read: "Adequacy: `FormalRV/QParam/CtrlRewire.lean` (projector
  -- formula for the compiled term); regression vs the old route:
  -- `FormalRV.QParam.ExD.ctrl_rewire_regression`."  Checked 2026-08-14: the FILE has never
  -- existed, and the named regression is declared NOWHERE — the only occurrence of either
  -- string in the repository was this comment pointing at itself.  So every controlled body
  -- this arm brings into range has a `BaseCom` term and NO theorem saying that term means
  -- "controlled".  `Core/ControlCompile.lean:239-242` says the same thing from the other
  -- side ("Adequacy ... lives downstream where the extractor is visible").
  --
  -- WHAT IS ACTUALLY PROVED about this arm, and it is syntax only:
  --   `FormalRV.QParam.Ex4.toBaseCom_ctrl_arm`                     — what the arm emits
  --   `FormalRV.QParam.Ex4.toBaseCom_ctrl_{ctrl_Rz,embed_Rz,seq_Rz,X}_lowers`
  --   `FormalRV.QParam.Ex4.toBaseCom_ctrl_on_own_wire_is_refused`  — the `CX q q` gain
  -- The SEMANTIC obligation — `c_eval` of the compiled term is the controlled channel — is
  -- OPEN.  Do not cite this arm as adequate until it is discharged.
  | .ctrl q b,  env, off =>
      match b.toBaseCom aenv dim env off with
      | some bc => Com.control? (off + q.eval env aenv) bc
      | none    => none
  | .embed o b, env, off => b.toBaseCom aenv dim env (off + o.eval env aenv)
  | .ite p a b, env, off =>
      if p.eval env aenv then a.toBaseCom aenv dim env off else b.toBaseCom aenv dim env off
  | .seq a b,   env, off =>
      match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
      | some x, some y => some (Com.useq x y)
      | _, _ => none
  | .forRange v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  -- head-first association: `cell₀ ; (cell₁ ; (… ; cskip))`
  | .forRangeH v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off, acc with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .forRangeDown v hi b, env, off =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, b.toBaseCom aenv dim ((v, k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .call _ _ _, _,  _   => none
  -- a NAMED unitary has no `BaseCom` body; refuse rather than emit nothing
  | .prim _ _,  _,   _   => none

/-- ★ An admitted record-parity body (`Circ.parBody`) lowers, at every environment and offset, to ONE
    unitary leaf. -/
theorem Circ.toBaseCom_of_parBody (aenv : ArrEnv) (dim : Nat) {b : Circ} (hb : Circ.parBody b = true)
    (env : VarEnv) (off : Nat) : ∃ U, b.toBaseCom aenv dim env off = some (Com.embedU U) := by
  match b, hb with
  | .X _, _ => exact ⟨_, rfl⟩
  | .CX _ _, _ => exact ⟨_, rfl⟩
  | .Rz _ _, _ => exact ⟨_, rfl⟩
  | .ctrl _ (.Rz _ _), _ => exact ⟨_, rfl⟩

theorem Circ.toBaseCom_isSome_of_parBody (aenv : ArrEnv) (dim : Nat) {b : Circ}
    (hb : Circ.parBody b = true) (env : VarEnv) (off : Nat) :
    (b.toBaseCom aenv dim env off).isSome = true := by
  obtain ⟨U, hU⟩ := Circ.toBaseCom_of_parBody aenv dim hb env off
  rw [hU]; rfl

/-! ⚠ LANE REAP 2026-08-13 — `Circ.toBaseCom!` DELETED (was here).  It read

      noncomputable def Circ.toBaseCom! aenv dim env c := (c.toBaseCom aenv dim env 0).getD Com.cskip

and it is a VACUITY GENERATOR, not a convenience.  `.getD Com.cskip` turns a lowering FAILURE
into a true theorem about the IDENTITY circuit: any weld `toBaseCom! … = X` over a fragment
this lowering refuses (`.call`, `.inv`, `.prim` — see the three `none` arms above) still
type-checks the moment `X` happens to be `cskip`, and a specification satisfied by `cskip` is
satisfied by nothing.  ⚠ The failure is REAL, not hypothetical: the refusal arms are reachable
from ordinary un-expanded `Circ.call`.

Its only five call sites (`Shor/Program/SemiClassicalWeld.lean`) are migrated to
`Circ.toBaseCom … = some …`, which is strictly stronger — it proves the lowering TOTAL at that
point instead of assuming it.  ★ Callers must handle the `Option`.  Do not re-add a total
wrapper: there is no honest default, because `cskip` is a legitimate program and therefore
cannot double as "failed". -/

end FormalRV.Shor.Program.GateLang
