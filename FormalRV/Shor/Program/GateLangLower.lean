import FormalRV.QParam.GateLang
import FormalRV.Core.GateToUComDef
import FormalRV.Core.ControlCompile

/-!
# Lowering `Circ` into the density IR `BaseCom`

`Circ.toGate?` targets the reversible fragment `X`/`CX`/`CCX` and refuses `H`, `Rz`, `measure` and
`cif`; this module lowers `Circ` into `BaseCom` instead (`Circ.toBaseCom`), whose `Com.meas` is
measurement with classical branching. `Circ.comReady` is the accepted fragment (no un-inlined
`call`, unresolved `inv` or `prim`), and `Circ.toBaseCom_of_parBody` and
`Circ.toBaseCom_isSome_of_parBody` cover parallel bodies. The target gates are noncomputable
(`BaseUCom.H`, `X`, `Rz`, `CNOT` and `Gate.toUCom` carry real angles), so the lowering cannot be
evaluated and is reasoned about by proof.

## The classical-record convention

`Com` has no classical store, so a record lives on a wire. `measure q c` lowers to
`Com.meas q (X c) cskip`, which flips record wire `c` on outcome 1, and `cif c body` lowers to
`Com.meas c body cskip`, which runs `body` exactly when record `c` reads 1; neither record index is
shifted by the `embed` offset, as in `Circ.runAt`. The flip writes `c XOR outcome`, so it is an
assignment only under two disciplines: records start at `|0⟩`, a precondition on the input state
that the lowering cannot enforce, and each slot is written at most once, which `checkFile` in
`FormalRV/QParamSpec/Parser.lean` enforces.
-/

namespace FormalRV.Shor.Program.GateLang

open FormalRV.Framework
open FormalRV.Arithmetic (Gate.toUCom)

/-- The fragment `toBaseCom` accepts: anything except an un-inlined `call`, an unresolved
    `inv`, or a `prim` (a named unitary has no `BaseCom` body — lowering it would silently
    emit nothing).  (Unlike `toGate?`, `H`/`Rz`/`measure`/`cif` are all in range here.) -/
def Circ.comReady : Circ → Bool
  | .call _ _ _       => false
  | .prim _ _         => false
  | .cif _ b | .ctrl _ b | .embed _ b => b.comReady
  -- a record parity lowers only over a `Circ.parBody` body (one unitary leaf)
  | .cifPar _ _ _ _ b => Circ.parBody b
  | .ite _ a b | .seq a b => a.comReady && b.comReady
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.comReady
  | _                 => true

/-- **Lowering into the repo's `BaseCom`.**  `off` accumulates `embed` shifts, exactly as in
    `runAt`.  Returns `none` only when the program still contains an un-inlined `call`/`inv`
    or a `prim`, or a quantum `ctrl` whose body either does not itself lower, lowers to a
    measurement (a controlled measurement is not a controlled unitary — refusing is the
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
      some (Com.embedU (FormalRV.Arithmetic.Gate.toUCom dim
        (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))))
  | .H q,       env, off => some (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
  | .Rz q k,    env, off =>
      some (Com.embedU
        (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))) (off + q.eval env aenv)))
  -- Measure and record.  `Com` has no classical store (`c_eval` threads one density matrix), so
  -- the record lives on a wire: measure the qubit and, on outcome 1, flip the record wire, the
  -- construction of the feed-forward rail (`CircBaseComFF`: `Com.meas j (embedU (X r)) cskip`).
  -- The record keeps the outcome after the source qubit is reset or reused, so a later `cif c`
  -- reads it without re-measuring.
  --
  -- This writes `r := r₀ XOR outcome`, not `r := outcome`.  `Com` cannot clear a wire, so:
  --   (i)  records start at |0>.  This is a precondition on the input state, and it makes the
  --        XOR an assignment; nothing in `toBaseCom` inspects the initial value of wire `c`.
  --   (ii) a slot is written at most once.  A second `measure _ -> c[k]` would XOR the second
  --        outcome onto the first; `FormalRV/QParamSpec/Parser.lean`'s `checkFile` refuses a
  --        program that writes a slot twice.
  -- Under (i) and (ii) the record holds the outcome, and a `cif` on it reads exactly that.
  --
  -- The record index is not shifted by `off`.  `Circ.runAt` does not shift it either
  -- (`rd s.c (c.eval env aenv)` against `rd s.q (off + …)`), so this arm is the image of the
  -- reference semantics.  The index is already absolute: the spec parser resolves a 0-based slot
  -- `c[j]` against the program's record base (`recBaseVar` in `QParamSpec/Parser.lean`).
  | .measure q c, env, off =>
      some (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip)
  -- classical feedback: `meas c body cskip` runs `body` exactly when record `c` reads 1.
  -- The guard must use the same resolution as the write above, or a `cif` reads a wire the
  -- `measure` never wrote.
  | .cif c b,   env, off =>
      match b.toBaseCom aenv dim env off with
      | some b' => some (Com.meas (c.eval env aenv) b' Com.cskip)
      | none    => none
  -- A record parity lowers per record — the reviewed lowering (RECORD_PARITY_GUARD.md §7):
  --   `Com.meas rec(k) B' cskip` for every selected `k < n`, in order, `cskip` for the rest — the
  --   image of `forRange v 0 n (ite cond (cif rec body) skip)`.  For an involutive body the
  --   product is the body applied once iff the parity is 1.  No fresh wire.
  --   Only over a `Circ.parBody` body — one unitary leaf — so a lowered parity always carries its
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
  -- Controlled phase — this arm must precede the general `.ctrl` arm below.
  --
  -- `Circ.CZ a b = .ctrl a (.Rz b 0)` and `Circ.cphase a b k = .ctrl a (.Rz b k)`
  -- (`Circ.CZ` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`/204).  The general `.ctrl` arm
  -- routes its body through `toGate?`, which is `none` on `.Rz`
  -- (`FormalRV/QParam/GateLang/GuardsAndSemantics.lean`) because `Gate` is `{I,X,CX,CCX,seq}` with
  -- no Z.  So before this arm existed, every controlled phase in the language lowered to `none` --
  -- and since `toBaseCom!` is `.getD Com.cskip`, any weld through it over a program containing a
  -- `CZ` was a true theorem about the identity.  That is the paper's own `maskedPhaseFlips`
  -- (`gidneyGadgets` in `FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`) and therefore
  -- `phaseupPP`.
  --
  -- The emitted term is definitionally `FormalRV.Framework.BaseUCom.controlled_Rz`
  -- (`controlled_Rz` in `FormalRV/QPE/QPE.lean`) at the same arguments, so the link to the proved
  -- controlled-phase theory is `rfl` in any module that can see both.  It is
  -- written out rather than imported because this module sits in the frozen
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
  -- General quantum control, through the Core control compiler.
  --
  -- Lower the body (recursively, so `H`/`Rz`/nested loops are all in range), then compile the
  -- control with `Com.control?` (Core/ControlCompile.lean §4): per-`embedU`-leaf
  -- `BaseUCom.control` — {R, CNOT} is closed under one control (ABC decomposition + the proved
  -- CCX tree) — guarded per leaf by the adequacy hypothesis `control ∉ leaf.support`, with
  -- `cskip ↦ cskip` and `meas ↦ none`.
  --
  -- The arm does not extract the composite unitary and control it: the extractor maps `cskip`
  -- to `SKIP = ID 0`, a gate at wire 0, and every unrolled loop lowers with a `cskip` seed, so
  -- the whole-body route is not unitary at control wire 0 over any loop.
  --
  -- A measured body under `ctrl` stays `none` (`Com.control?`'s `meas` arm): a controlled
  -- measurement is not a controlled unitary, so the caller must restructure.
  --
  -- What the arm emits is `FormalRV.QParam.ExJK.toBaseCom_ctrl_arm`.  That the compiled term is
  -- the controlled channel is `c_eval_control?_eq` in
  -- `FormalRV.SQIRPort.ControlChannel` (`QPE/ControlCompileChannel.lean`).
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
  -- a named unitary has no `BaseCom` body; refuse rather than emit nothing
  | .prim _ _,  _,   _   => none

/-- An admitted record-parity body (`Circ.parBody`) lowers, at every environment and offset, to one
    unitary leaf. -/
theorem Circ.toBaseCom_of_parBody (aenv : ArrEnv) (dim : Nat) {b : Circ}
    (hb : Circ.parBody b = true)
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

/-! There is no total wrapper `(c.toBaseCom aenv dim env 0).getD Com.cskip`.  It would turn a
lowering failure into a theorem about the identity circuit: any equation over a fragment this
lowering refuses (`.call`, `.inv`, `.prim` — the `none` arms above) would hold as soon as the
other side is `cskip`, and a specification satisfied by `cskip` is satisfied by nothing.  Callers
state `Circ.toBaseCom … = some …`, which proves the lowering total at that point, and handle the
`Option`.  `cskip` is a legitimate program, so it cannot double as "failed". -/

/-- **The lowering of the X-basis release `measStep`**: the `H`, the measurement writing record
    `s`, and the record-controlled fixup and reset. -/
theorem measStep_toBaseCom (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (q s : GExpr) (body : Circ) (P : BaseCom dim)
    (hb : body.toBaseCom aenv dim env off = some P) :
    (measStep q s body).toBaseCom aenv dim env off
      = some (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
          (Com.useq (Com.meas (off + q.eval env aenv)
                      (Com.embedU (BaseUCom.X (s.eval env aenv))) Com.cskip)
            (Com.meas (s.eval env aenv)
              (Com.useq P (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip))) := by
  simp only [measStep, Circ.toBaseCom, hb]

end FormalRV.Shor.Program.GateLang
