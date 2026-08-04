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
import FormalRV.Shor.Program.GateLang
import FormalRV.Core.GateToUComDef

namespace FormalRV.Shor.Program.GateLang

open FormalRV.Framework
open FormalRV.BQAlgo (Gate.toUCom)

/-- The fragment `toBaseCom` accepts: anything except an un-inlined `call`, an unresolved
    `inv`, or a `prim` (a NAMED unitary has no `BaseCom` body — lowering it would silently
    emit nothing).  (Unlike `toGate?`, `H`/`Rz`/`measure`/`cif` are all in range here.) -/
def Circ.comReady : Circ → Bool
  | .call _ _         => false
  | .inv _            => false
  | .prim _ _         => false
  | .cif _ b | .ctrl _ b | .embed _ b => b.comReady
  | .ite _ a b | .seq a b => a.comReady && b.comReady
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.comReady
  | _                 => true

/-- **Lowering into the repo's `BaseCom`.**  `off` accumulates `embed` shifts, exactly as in
    `runAt`.  Returns `none` only when the program still contains an un-inlined `call`/`inv`,
    or a quantum `ctrl` whose body cannot be controlled inside `Gate` (a `CCX` under a control
    needs an ancilla).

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
  -- measure and record; the outcome is used by a later `cif` on the same wire
  | .measure q _, env, off => some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
  -- classical feedback: `meas c body cskip` runs `body` exactly when wire `c` reads 1
  | .cif c b,   env, off =>
      match b.toBaseCom aenv dim env off with
      | some b' => some (Com.meas (off + c.eval env aenv) b' Com.cskip)
      | none    => none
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
  -- quantum control: lower the body into `Gate`, add the control there, re-embed
  | .ctrl q b,  env, off =>
      match b.toGate? env aenv with
      | some g =>
          match Gate.ctrlBy (q.eval env aenv) g with
          | some g' => some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim (gateShift off g')))
          | none    => none
      | none   => none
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
  | .call _ _,  _,   _   => none
  | .inv _,     _,   _   => none
  -- a NAMED unitary has no `BaseCom` body; refuse rather than emit nothing
  | .prim _ _,  _,   _   => none

/-- Total lowering with an explicit default. -/
noncomputable def Circ.toBaseCom! (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (c : Circ) :
    BaseCom dim :=
  (c.toBaseCom aenv dim env 0).getD Com.cskip

end FormalRV.Shor.Program.GateLang
