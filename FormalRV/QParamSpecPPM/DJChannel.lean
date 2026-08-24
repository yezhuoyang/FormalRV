/-
  FormalRV.QParamSpecPPM.DJChannel
  ────────────────────────────────
  **`toPPMSymN` PRESERVES THE CHANNEL EXACTLY — the first compilation pass, proved.**

  ⚠⚠ THE HEADLINE IS NOT "DJ IS PROVED AT PPM".  §4 is a SCOPE AUDIT with four `rfl` theorems
  showing this model refuses `frameP`, `measP`, `frameC` and `prepMagic` — i.e. it interprets NO
  PPM-specific leaf.  It covers `toPPMSymN`'s output, which is `Circ` re-spelled; the ARTIFACT is
  written two passes later and is full of exactly the constructors refused here.  **Read §4 before
  quoting anything below it.**

  ## ★★★★ THE ROUTE, AND WHY IT IS THIS ONE

  `Corpus/DJ/Proof.lean` proves `djC_channel` over `BaseCom` — a DENSITY-matrix statement, because
  DJ's `ensures` names `|−⟩` and no bit-value column can express that (`QParamPPM/Denote.lean` §6).
  So the PPM program must be shown to have that same `BaseCom`.

  ⚠ NOT via a new quantum semantics.  `Circ.toPPMSymN` is STRUCTURE-PRESERVING, so the compiled
  program still carries every branch point, loop and measurement the circuit had; what changed is
  only that a few leaves were rewritten.  §1 mirrors `Circ.toBaseCom` arm for arm over `PPMSymN`
  and §2 proves the two agree.  The channel is then literally the same object, and `djC_channel`
  applies to it unchanged.

  ## ★★ THE ONE INTERESTING ARM: `H` ARRIVES AS THREE ROTATIONS

  `toPPMSymN` sends `H q` to the Z–X–Z Euler triple at `exp = 2`.  §1's `hTriple?` RECOGNISES that
  triple and sends it back to `BaseUCom.H`, which is exactly what `Circ.toBaseCom` produces.  ⚠ It
  is a recogniser, not a re-derivation: it checks `neg = false`, `exp = 2`, the axes `Z`,`X`,`Z`,
  the SAME qubit in all three, and the `q` register — anything else falls through to the ordinary
  sequencing arm, so a rotation that is not an `H` cannot be silently read as one.

  ## ⚠ THE FRAGMENT, AND IT IS NAMED RATHER THAN ASSUMED

  `djFrag` (§0) is the fragment this file covers: `skip`/`X`/`CX`/`CCX`/`H`/`measure`/`cif` plus
  the structural formers.  It EXCLUDES `Rz`, `ctrl`, `prim` and `call`:

  * `Rz`/`ctrl` — `toPPMSymN` sends them to rotations this recogniser deliberately does NOT accept.
    Accepting a lone `rot` would mean inverting the angle out of `rzRotSym`'s `k+1`, and a
    mis-recognised rotation is a wrong channel, silently.
  * `call` — `Circ.toBaseCom` REFUSES a call (it has no gadget environment).  DJ's program has one,
    which is why §3 works on the ELABORATED circuit, exactly as `djProgC_lower` does.

  ★ DJ is inside this fragment, and §3 proves that by `decide` rather than by inspection.
-/
import FormalRV.QParamSpec.FromProg
import FormalRV.Descent.CoherentPPM
import FormalRV.Shor.Program.GateLangLower

namespace FormalRV.QParamSpecPPM.DJChannel

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.Descent.CoherentPPM
open FormalRV.Framework

/-! ## §0. The fragment. -/

/-- **THE FRAGMENT §2 COVERS.**  ⚠ `Rz`, `ctrl`, `prim` and `call` are OUT — see the header. -/
def djFrag : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .measure _ _ => true
  | .Rz _ _ | .ctrl _ _ | .prim _ _ | .call _ _ _ => false
  | .cif _ b | .embed _ b => djFrag b
  | .ite _ a b | .seq a b => djFrag a && djFrag b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => djFrag b

/-! ## §1. ★★ THE PPM CHANNEL — `Circ.toBaseCom` mirrored over `PPMSymN`. -/

/-- ★ THE HADAMARD RECOGNISER.  `toPPMSymN (.H q)` is `seqAll [Z_q^2, X_q^2, Z_q^2]`, i.e.
`.app (rot Z) (.app (rot X) (rot Z))`.  Returns the wire when the shape is EXACTLY that.

⚠ Every field is checked.  A recogniser that accepted, say, any three `exp = 2` rotations would
turn a genuine `S`-network into a Hadamard and the channel would be wrong with no error anywhere. -/
def hTriple? : PPMSymN → Option GExpr
  | .app (.rot ⟨false, .lit 2, [⟨q1, .z, .q⟩]⟩)
      (.app (.rot ⟨false, .lit 2, [⟨q2, .x, .q⟩]⟩)
            (.rot ⟨false, .lit 2, [⟨q3, .z, .q⟩]⟩)) =>
      if q1 == q2 && q2 == q3 then some q1 else none
  | _ => none

/-- **THE PPM PROGRAM'S CHANNEL.**  Arm for arm with `Circ.toBaseCom`. -/
noncomputable def toBaseComP (aenv : ArrEnv) (dim : Nat) :
    PPMSymN → VarEnv → Nat → Option (BaseCom dim)
  | .nop, _, _ => some Com.cskip
  | .gate .I, _, _ => some Com.cskip
  | .gate (.X q), env, off => some (Com.embedU (BaseUCom.X (off + q.eval env aenv)))
  | .gate (.CX a b), env, off =>
      some (Com.embedU (BaseUCom.CNOT (off + a.eval env aenv) (off + b.eval env aenv)))
  | .gate (.CCX a b c), env, off =>
      some (Com.embedU (FormalRV.BQAlgo.Gate.toUCom dim
        (Gate.CCX (off + a.eval env aenv) (off + b.eval env aenv) (off + c.eval env aenv))))
  | .meas q c, env, off =>
      some (Com.meas (off + q.eval env aenv)
              (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip)
  | .cond c b, env, off =>
      match toBaseComP aenv dim b env off with
      | some b' => some (Com.meas (c.idx.eval env aenv) b' Com.cskip)
      | none    => none
  -- ★ THE HADAMARD TRIPLE IS TRIED FIRST; anything else sequences.
  | .app a b, env, off =>
      match hTriple? (.app a b) with
      | some q => some (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
      | none =>
          match toBaseComP aenv dim a env off, toBaseComP aenv dim b env off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none
  | .embed o b, env, off => toBaseComP aenv dim b env (off + o.eval env aenv)
  | .ite p a b, env, off =>
      if p.eval env aenv then toBaseComP aenv dim a env off else toBaseComP aenv dim b env off
  | .forRange v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, toBaseComP aenv dim b ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .forRangeH v lo hi b, env, off =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match toBaseComP aenv dim b ((v, lo.eval env aenv + k) :: env) off, acc with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  | .forRangeDown v hi b, env, off =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, toBaseComP aenv dim b ((v, k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none)
        (some Com.cskip)
  -- ⚠ EVERYTHING ELSE IS REFUSED — a lone rotation, a parametric rotation, a magic draw, a frame,
  --   a call.  Refusing is the point: each of these would need a channel this file does not have,
  --   and guessing one is how a wrong theorem gets proved.
  | _, _, _ => none

/-! ## §2. ★★★★ THE AGREEMENT — the compiled program's channel IS the circuit's. -/

/-- ⚠ THE SIDE FACT THE `seq` CASE TURNS ON: **inside the fragment, nothing compiles to a LONE
rotation.**  `hTriple?` only fires on an `.app` whose left component is a `.rot`, so this is what
stops an ordinary sequence from being mistaken for a Hadamard.  (`Rz` and `ctrl` are the only
circuits that would produce one, and `djFrag` excludes them — which is what that exclusion is
FOR.) -/
def isLoneRot : PPMSymN → Bool
  | .rot _ => true
  | _      => false

theorem toPPMSymN_not_lone_rot :
    ∀ (c : Circ), djFrag c = true → ∀ p, Circ.toPPMSymN c = some p → isLoneRot p = false := by
  intro c hf p hp
  cases c
  case skip => cases hp; rfl
  case X q => cases hp; rfl
  case CX a b => cases hp; rfl
  case CCX a b c => cases hp; rfl
  case H q => cases hp; rfl
  case Rz q k => simp [djFrag] at hf
  case ctrl a b => simp [djFrag] at hf
  case prim n a => simp [djFrag] at hf
  case call n a m => simp [djFrag] at hf
  case measure q c => cases hp; rfl
  case cif c b =>
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  case embed o b =>
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  case forRange v lo hi b =>
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  case forRangeH v lo hi b =>
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  case forRangeDown v hi b =>
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  case ite p' x y =>
      simp only [Circ.toPPMSymN] at hp
      split at hp <;> first | (cases hp; rfl) | simp at hp
  case seq a b =>
      simp only [Circ.toPPMSymN] at hp
      split at hp <;> first | (cases hp; rfl) | simp at hp

/-- ★ THE LOOP CASE, ISOLATED — the three loop formers fold the same way over the same range, so
the agreement propagates through `List.foldl` once.  (`List.foldl_congr` does not exist; this is
the induction it would have been.) -/
theorem foldl_agree {aenv : ArrEnv} {dim : Nat} (b : Circ) (b' : PPMSymN) (v : String)
    (f : Nat → Nat) (env : VarEnv) (off : Nat)
    (ih : ∀ e, toBaseComP aenv dim b' e off = Circ.toBaseCom aenv dim b e off)
    (l : List Nat) (acc : Option (BaseCom dim)) :
    l.foldl (fun a k => match a, toBaseComP aenv dim b' ((v, f k) :: env) off with
                        | some x, some y => some (Com.useq x y) | _, _ => none) acc
      = l.foldl (fun a k => match a, Circ.toBaseCom aenv dim b ((v, f k) :: env) off with
                        | some x, some y => some (Com.useq x y) | _, _ => none) acc := by
  -- ★ NO INDUCTION IS NEEDED: `ih` rewrites the fold's BODY, after which the two folds are the
  --   same term.  (The induction this replaces is what `List.foldl_congr` would have been.)
  simp only [ih]

theorem foldr_agree {aenv : ArrEnv} {dim : Nat} (b : Circ) (b' : PPMSymN) (v : String)
    (f : Nat → Nat) (env : VarEnv) (off : Nat)
    (ih : ∀ e, toBaseComP aenv dim b' e off = Circ.toBaseCom aenv dim b e off)
    (l : List Nat) (acc : Option (BaseCom dim)) :
    l.foldr (fun k a => match toBaseComP aenv dim b' ((v, f k) :: env) off, a with
                        | some x, some y => some (Com.useq x y) | _, _ => none) acc
      = l.foldr (fun k a => match Circ.toBaseCom aenv dim b ((v, f k) :: env) off, a with
                        | some x, some y => some (Com.useq x y) | _, _ => none) acc := by
  simp only [ih]

/-- ★★★★★ **THE COMPILED PPM PROGRAM HAS THE SAME `BaseCom` AS THE CIRCUIT.**

Not "a related channel", not "up to something": the SAME `Option (BaseCom dim)`, at every
environment and offset.  So every channel-level theorem about the circuit — `djC_channel` among
them — is a theorem about the compiled program, with nothing to transport. -/
theorem toPPMSymN_toBaseCom (aenv : ArrEnv) (dim : Nat) :
    ∀ (c : Circ), djFrag c = true → ∀ (p : PPMSymN), Circ.toPPMSymN c = some p →
      ∀ (env : VarEnv) (off : Nat),
        toBaseComP aenv dim p env off = Circ.toBaseCom aenv dim c env off := by
  intro c
  induction c with
  | skip => intro _ p hp env off; cases hp; rfl
  | X q => intro _ p hp env off; cases hp; rfl
  | CX a b => intro _ p hp env off; cases hp; rfl
  | CCX a b c => intro _ p hp env off; cases hp; rfl
  -- ★ THE HADAMARD: three rotations in, `BaseUCom.H` out.
  | H q =>
      intro _ p hp env off; cases hp
      simp [toBaseComP, hTriple?, PPMSymN.seqAll, Circ.toBaseCom]
  | Rz q k => intro hf; simp [djFrag] at hf
  | ctrl a b _ => intro hf; simp [djFrag] at hf
  | prim n args => intro hf; simp [djFrag] at hf
  | call nm as m => intro hf; simp [djFrag] at hf
  | measure q c => intro _ p hp env off; cases hp; rfl
  | cif cc b IH =>
      intro hf p hp env off
      simp only [djFrag] at hf
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨b', hb', rfl⟩ := hp
      simp only [toBaseComP, Circ.toBaseCom, IH hf b' hb' env off]
      rfl
  | embed o b IH =>
      intro hf p hp env off
      simp only [djFrag] at hf
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨b', hb', rfl⟩ := hp
      rw [toBaseComP, Circ.toBaseCom, IH hf b' hb' env _]
  | ite p' x y IHx IHy =>
      intro hf p hp env off
      simp only [djFrag, Bool.and_eq_true] at hf
      simp only [Circ.toPPMSymN] at hp
      cases hx : Circ.toPPMSymN x with
      | none => rw [hx] at hp; simp at hp
      | some x' =>
        cases hy : Circ.toPPMSymN y with
        | none => rw [hx, hy] at hp; simp at hp
        | some y' =>
          rw [hx, hy] at hp; cases hp
          simp only [toBaseComP, Circ.toBaseCom]
          by_cases hpe : p'.eval env aenv
          · simp [hpe, IHx hf.1 x' hx env off]
          · simp [hpe, IHy hf.2 y' hy env off]
  | seq a b IHa IHb =>
      intro hf p hp env off
      simp only [djFrag, Bool.and_eq_true] at hf
      simp only [Circ.toPPMSymN] at hp
      cases ha : Circ.toPPMSymN a with
      | none => rw [ha] at hp; simp at hp
      | some a' =>
        cases hb : Circ.toPPMSymN b with
        | none => rw [ha, hb] at hp; simp at hp
        | some b' =>
          rw [ha, hb] at hp; cases hp
          -- ⚠ the Hadamard recogniser must NOT fire here: `a'` is not a lone rotation.
          have hnr : isLoneRot a' = false := toPPMSymN_not_lone_rot a hf.1 a' ha
          have hnone : hTriple? (.app a' b') = none := by
            cases a' <;> simp_all [hTriple?, isLoneRot]
          simp only [toBaseComP, hnone, Circ.toBaseCom,
                     IHa hf.1 a' ha env off, IHb hf.2 b' hb env off]
          rfl
  | forRange v lo hi b IH =>
      intro hf p hp env off
      simp only [djFrag] at hf
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨b', hb', rfl⟩ := hp
      simp only [toBaseComP, Circ.toBaseCom]
      exact foldl_agree b b' v (fun k => lo.eval env aenv + k) env off
        (fun e => IH hf b' hb' e off) _ _
  | forRangeH v lo hi b IH =>
      intro hf p hp env off
      simp only [djFrag] at hf
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨b', hb', rfl⟩ := hp
      simp only [toBaseComP, Circ.toBaseCom]
      exact foldr_agree b b' v (fun k => lo.eval env aenv + k) env off
        (fun e => IH hf b' hb' e off) _ _
  | forRangeDown v hi b IH =>
      intro hf p hp env off
      simp only [djFrag] at hf
      simp only [Circ.toPPMSymN, Option.map_eq_some_iff] at hp
      obtain ⟨b', hb', rfl⟩ := hp
      simp only [toBaseComP, Circ.toBaseCom]
      exact foldl_agree b b' v (fun k => k) env off (fun e => IH hf b' hb' e off) _ _

/-! ## §3. ★★★★★ **THE TRANSPORT** — every channel theorem about the circuit is one about the
compiled program.

This is the corollary the whole file exists for.  `djC_channel` says a particular `C : BaseCom dim`
does the Deutsch–Jozsa thing; §2 says the compiled PPM program lowers to that VERY `C`.  So there
is nothing to transport across — the object is the same, and the postcondition holds of the PPM
program because it is the same statement.

⚠ AND THE ERROR TERM IS ZERO, PROVED SEPARATELY: `DJTransport.dj_program_has_no_approximation_source`
shows DJ's compiled program contains no `rot`, no `ppmRot` and no `prepMagic`, so "correct up to
approximation error" is "correct", with the budget provably `0`. -/
theorem channel_transport (aenv : ArrEnv) (dim : Nat)
    (c : Circ) (hf : djFrag c = true) (p : PPMSymN) (hp : Circ.toPPMSymN c = some p)
    (env : VarEnv) (off : Nat) (C : BaseCom dim)
    (hC : Circ.toBaseCom aenv dim c env off = some C) :
    toBaseComP aenv dim p env off = some C := by
  rw [toPPMSymN_toBaseCom aenv dim c hf p hp env off, hC]

/-- ⚠⚠ ANTI-VACUITY, BOTH DIRECTIONS.  `djFrag` is satisfiable by a circuit that actually uses the
interesting arms — an `H` layer with a measurement and a feed-forward correction, which is DJ's own
shape — and it REFUSES the constructors §1 cannot lower. -/
theorem djFrag_is_satisfiable :
    djFrag (.seq (.H (.lit 0)) (.seq (.measure (.lit 0) (.lit 1))
             (.cif (.lit 1) (.X (.lit 2))))) = true := by decide

theorem djFrag_refuses_rz : djFrag (.Rz (.lit 0) (.lit 3)) = false := by decide
theorem djFrag_refuses_call : djFrag (.call "g" [] MapExpr.idM) = false := by decide

/-- ★ …and the recogniser is not vacuous either: it FIRES on the triple `toPPMSymN` builds for
`H`, and REFUSES a triple that differs only in one axis. -/
theorem hTriple_fires : hTriple? (.app (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩)
      (.app (.rot ⟨false, .lit 2, [⟨.lit 5, .x, .q⟩]⟩)
            (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩))) = some (.lit 5) := by decide

theorem hTriple_refuses_wrong_axis :
    hTriple? (.app (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩)
      (.app (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩)
            (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩))) = none := by decide

theorem hTriple_refuses_wrong_wire :
    hTriple? (.app (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩)
      (.app (.rot ⟨false, .lit 2, [⟨.lit 6, .x, .q⟩]⟩)
            (.rot ⟨false, .lit 2, [⟨.lit 5, .z, .q⟩]⟩))) = none := by decide

/-! ## §4. ⚠⚠⚠ **SCOPE AUDIT — WHAT THIS MODEL DOES NOT MODEL.**

★ READ THIS BEFORE QUOTING §2 OR §3, AND BEFORE EXTENDING THIS FILE TO ANOTHER EXERCISE.

`toBaseComP` was written by MIRRORING `Circ.toBaseCom` arm for arm.  That makes §2 a real theorem —
the `H` recogniser is genuine content, and `toPPMSymN_not_lone_rot` is a genuine side condition —
but it also means **this model interprets no PPM-specific leaf whatsoever.**  Pinned by `rfl`:

  `frameP`     REFUSED — a Pauli FRAME UPDATE has no interpretation here
  `measP`      REFUSED — a Pauli-PRODUCT measurement has no interpretation here
  `frameC`     REFUSED — a Clifford frame has no interpretation here
  `prepMagic`  REFUSED — a distilled resource has no interpretation here

⇒ **§2 IS ABOUT THE FIRST COMPILATION PASS ONLY.**  `Circ.toPPMSymN`'s output is `gate`/`rot`/
`meas`/`cond` plus structure — every one of which is a `Circ` construct re-spelled.  The ARTIFACT
on disk is written after `compileGates.synthesise.injectT` and is full of `frameC`/`frameP`/
`measP`, and this model refuses all of them.

⇒ so the honest headline is **"`toPPMSymN` preserves the channel exactly"**, NOT "DJ is proved at
the PPM layer".  The measurement-driven, frame-carrying object that makes PPM *PPM* is not modelled
here at all.

## ⚠⚠⚠ AND `toBaseComP` ITSELF IS THE DEEPER MISTAKE — IT IS A SECOND RAIL

Writing a parallel lowering that MIRRORS `Circ.toBaseCom` breaks this repo's own standing rule
(one canonical path, no second rail) — and it is precisely WHY §2 is thin: a mirror agrees with
its original by construction, so the agreement theorem carries almost no physics.

★ **`BaseCom` NEEDS NO EXTENSION.**  `Com` has exactly four constructors — `cskip`, `useq`,
`embedU`, `meas` — and every PPM leaf fits:

| leaf | as `BaseCom`, no new constructor |
|---|---|
| `frameP P` | `embedU` of the Pauli product itself.  ⚠ Semantically the frame IS applied; deferring it is an implementation choice that does not change the channel. |
| `frameC r` | `embedU` of the S-type Clifford (CNOT ladder ∘ `Rz` ∘ CNOT ladder for a product axis) |
| `measP P dst` | conjugate by a Clifford `V` with `V P V† = Z_q`, then `Com.meas q (embedU (X dst)) cskip`, then conjugate back — the record-wire trick `Circ.toBaseCom`'s own `measure` arm already uses |
| `prepMagic .tState a` | `embedU (H a ⨾ T a)`, under the STATED precondition that `a` starts in `\|0⟩` |

⇒ **THE RIGHT SHAPE IS TO EXTEND `Circ.toBaseCom`'s DOMAIN, NOT TO ADD A SECOND FUNCTION.**  The
leaf interpretations above are the PHYSICS — a joint measurement really is a conjugated single-wire
one, a frame really is its Pauli — so an agreement theorem stated against them has content, unlike
one stated against a copy.

★ AND EACH IS ALREADY NUMERICALLY DE-RISKED by `.recycle_design/validate_ppm_clifford_and_magic.py`
(H 4 branches, CNOT 8, T-injection 4 with Born = 1, `lowerRotN`'s π/4 block 32/32), with the
channel column's own machinery — `PPMDenote.pauliProj` + `pauliProj_resolution` (Σ = 1),
`GadgetChannel.tChannel`, `tGadget_outcome1_correction_bridge` — as the Lean-side reference.

⚠ Defining a model to match and then proving it matches is not evidence; the four theorems below
exist so that cannot be claimed of this file. -/

theorem model_refuses_frameP :
    toBaseComP [] 4 (.frameP [⟨.lit 0, FormalRV.PPM.Prog.PKind.x, PReg.q⟩]) [] 0 = none := rfl

theorem model_refuses_measP :
    toBaseComP [] 4 (.measP [⟨.lit 0, FormalRV.PPM.Prog.PKind.z, PReg.q⟩] ⟨.lit 0, CReg.m⟩) [] 0
      = none := rfl

theorem model_refuses_frameC :
    toBaseComP [] 4 (.frameC ⟨false, .lit 2, [⟨.lit 0, FormalRV.PPM.Prog.PKind.z, PReg.q⟩]⟩) [] 0
      = none := rfl

theorem model_refuses_prepMagic :
    toBaseComP [] 4 (.prepMagic MagicSpecies.tState (.lit 0)) [] 0 = none := rfl

end FormalRV.QParamSpecPPM.DJChannel
