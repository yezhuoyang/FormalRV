/-
  FormalRV.Contract.Instances.CompilerIR
  ──────────────────────────────────────
  The `Circ → Rot → PPM` DESCENT as an INSTANCE of the generic COMPILER
  CERTIFICATE vocabulary (`Contract.Obligation` §9, `Contract.Transfer` §7).

  `Contract.Obligation` is deliberately compiler-agnostic: it names no IR, no
  gate and no cost.  This module supplies, once, the data a `Circ`-rooted
  compiler needs, and then discharges all five compiler obligations against the
  descent that `FormalRV/Descent/` proved by hand:

    | obligation          | discharged by                                    |
    |---------------------|--------------------------------------------------|
    | `SrcGrammar`        | `circGrammar` + `circGenerated`                  |
    | `CompilerRules`     | `circSoundRules` **and** `circSqRules`           |
    | `CompilesTo`        | `rots?_compilesTo`, `toPPM?_compilesTo`          |
    | `Anchored`          | `toPPM?_anchored` (magic-`T` = source `T`-count) |
    | `ParametricSquare`  | `toPPMSym_parametricSquare`                      |
    | `ApproxCompiles`    | `param_ground_approx` (at a ZERO budget)         |

  ## What this module is FOR, and what it is not

  It is not a re-proof.  Every semantic fact it uses is already a theorem in
  `FormalRV/Descent/`; what is new is that those facts are now stated in a
  vocabulary that names no `Circ`, so a second compiler — out of a different
  source IR, into a different target — instantiates the same five obligations
  and inherits the same composition laws.

  ## ★ The reuse evidence is inside this module, not promised for later

  `circGrammar` and `circGenerated` mention NO compiler: they are a fact about
  the source language `Circ` and its eighteen constructors.  Two genuinely
  different compilers are then run through them WITHOUT changing one character
  of the abstraction:

    * `Circ.rots?`     — the GROUND compiler, `Circ → Option (List Rot)`,
                         whose local obligation is `Descent.SoundAt` (an
                         equation against `Circ.toGate?`, under `ctrlFree`);
    * `Circ.toPPMSym`  — the PARAMETRIC compiler, `Circ → Option PPMSym`,
                         whose local obligation is `Descent.SqAt` (a
                         one-directional square against the ground route, with
                         no precondition at all).

  The two obligations have different SHAPES (an `Option` equation versus an
  implication), different preconditions, and different targets.  They share
  `circGrammar`, `circGenerated` and `CompilerRules.sound`, and each contributes
  exactly FIVE proofs where the hand-written assembly (`Descent.soundAt`,
  `Descent.sqAt`) contributed eighteen.

  ## Layering

  `Instances/*` is the only tier that may name an IR (`Contract/README.md`), and
  the `check_layering.py` tier table files this module at SEMANTICS, whose
  outward imports are unconstrained.  `Contract.Obligation` and
  `Contract.Transfer` still import nothing from `FormalRV`.
-/
import FormalRV.Contract.Transfer
import FormalRV.Descent.Parametric
import FormalRV.Verifier.ProofGate

namespace FormalRV.Contract.CompilerIR

open FormalRV.Descent
open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)

/-! ## §1. The source language, as a `SrcGrammar`

`Circ` has eighteen constructors and exactly five RULE FORMS.  Recording that
split once is what lets every compiler out of `Circ` contribute five proofs
instead of eighteen.

Note which constructors are LEAVES: not only `skip`/`X`/`CX`/`CCX`, but also
`H`, `Rz`, `measure`, `cif`, `call`, `prim`, `inv` and `ctrl` — the ones a
reversible-fragment compiler REFUSES.  A refusal carries no sub-obligation
either, so the fragment boundary is a leaf rather than a special case; that is
the same observation that makes `CompilesTo` an equation between `Option`s. -/

/-- The compilation context: the variable environment, the array environment,
and the qubit offset.  `embed` moves the offset; the loop forms extend the
variable environment. -/
abbrev CCtx : Type := VarEnv × ArrEnv × Nat

/-- The three loop forms of `Circ`, as the grammar's `Loop` data. -/
inductive CircLoop where
  /-- `forRange v lo hi` — ascending, tail-associated (`foldl`). -/
  | up (v : String) (lo hi : GExpr)
  /-- `forRangeH v lo hi` — ascending, HEAD-associated (`foldr`). -/
  | headFirst (v : String) (lo hi : GExpr)
  /-- `forRangeDown v hi` — descending. -/
  | down (v : String) (hi : GExpr)
  deriving Repr, DecidableEq

/-- The leaves: every constructor with no sub-obligation, INCLUDING the eight
that the reversible fragment refuses. -/
def circLeaf : Circ → Prop
  | .seq _ _ | .embed _ _ | .ite _ _ _
  | .forRange _ _ _ _ | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => False
  | _ => True

/-- The loop constructor, uniform in the three forms. -/
def circLoop : CircLoop → Circ → Circ
  | .up v lo hi, b        => .forRange v lo hi b
  | .headFirst v lo hi, b => .forRangeH v lo hi b
  | .down v hi, b         => .forRangeDown v hi b

/-- The context the loop body is compiled in at iteration `k`.  This is the one
place the three loop forms differ in the CONTEXT they bind: `up` and
`headFirst` shift by `lo`, `down` does not. -/
def circEnter : CircLoop → Nat → CCtx → CCtx
  | .up v lo _, k, ctx        => ((v, lo.eval ctx.1 ctx.2.1 + k) :: ctx.1, ctx.2.1, ctx.2.2)
  | .headFirst v lo _, k, ctx => ((v, lo.eval ctx.1 ctx.2.1 + k) :: ctx.1, ctx.2.1, ctx.2.2)
  | .down v _, k, ctx         => ((v, k) :: ctx.1, ctx.2.1, ctx.2.2)

/-- **The `Circ` grammar.**  Compiler-independent: it mentions `rots?`,
`toPPMSym`, `toGate?` and every semantics nowhere. -/
def circGrammar : SrcGrammar CCtx Circ where
  seqOp := { seq := Circ.seq }
  leaf := circLeaf
  Wrap := GExpr
  wrapSrc := fun o b => .embed o b
  move := fun o ctx => (ctx.1, ctx.2.1, ctx.2.2 + o.eval ctx.1 ctx.2.1)
  Br := GPred
  branch := fun p a b => .ite p a b
  Loop := CircLoop
  loop := circLoop
  enter := circEnter

/-- **★ COVERAGE.**  Every `Circ` program is generated by the five rule forms.

This is the eighteen-case constructor walk, and it happens EXACTLY ONCE for the
whole IR: it mentions no compiler, so every compiler out of `Circ` — present or
future — gets its assembly step from `CompilerRules.sound` without repeating
it. -/
theorem circGenerated : ∀ (c : Circ) (ctx : CCtx), Generated circGrammar ctx c := by
  intro c
  induction c with
  | skip => exact fun _ => Generated.leaf trivial
  | X q => exact fun _ => Generated.leaf trivial
  | CX a b => exact fun _ => Generated.leaf trivial
  | CCX a b c => exact fun _ => Generated.leaf trivial
  | H q => exact fun _ => Generated.leaf trivial
  | Rz q k => exact fun _ => Generated.leaf trivial
  | measure q c => exact fun _ => Generated.leaf trivial
  | cif c b _ => exact fun _ => Generated.leaf trivial
  | cifPar _ _ _ _ _ _ => exact fun _ => Generated.leaf trivial
  | prim n args => exact fun _ => Generated.leaf trivial
  | call n args => exact fun _ => Generated.leaf trivial
  | ctrl c b _ => exact fun _ => Generated.leaf trivial
  | embed o b ih => exact fun ctx => Generated.wrap (G := circGrammar) o (ih _)
  | ite p a b iha ihb =>
      exact fun ctx => Generated.branch (G := circGrammar) p (iha ctx) (ihb ctx)
  | seq a b iha ihb => exact fun ctx => Generated.seq (G := circGrammar) (iha ctx) (ihb ctx)
  | forRange v lo hi b ih =>
      exact fun ctx => Generated.loop (G := circGrammar) (.up v lo hi) (fun k => ih _)
  | forRangeH v lo hi b ih =>
      exact fun ctx => Generated.loop (G := circGrammar) (.headFirst v lo hi) (fun k => ih _)
  | forRangeDown v hi b ih =>
      exact fun ctx => Generated.loop (G := circGrammar) (.down v hi) (fun k => ih _)

/-! ## §2. COMPILER ONE — the ground compiler `Circ.rots?`

Local obligation: `Descent.SoundAt`, carrying the fragment condition
`ctrlFree`.  The five fields below are the descent's own rule lemmas, unchanged;
what the abstraction supplies is the ASSEMBLY. -/

/-- The ground compiler's local obligation, in the grammar's `Ctx`-indexed
shape.  The fragment condition is IN the obligation, so the leaf rule for `ctrl`
is discharged by the precondition rather than by a missing case. -/
def SoundOb (ctx : CCtx) (c : Circ) : Prop :=
  c.ctrlFree = true → SoundAt ctx.1 ctx.2.1 ctx.2.2 c

/-- **★ COMPILER ONE'S FIVE RULES.**  Each field is one of `Descent`'s own
`S_*` lemmas; nothing here is a new proof about rotations. -/
theorem circSoundRules : CompilerRules circGrammar SoundOb where
  R_leaf := by
    rintro ⟨env, aenv, off⟩ s hs
    cases s with
    | skip => exact fun _ => S_Skip env aenv off
    | X q => exact fun _ => S_X env aenv off q
    | CX a b => exact fun _ => S_CX env aenv off a b
    | CCX a b c => exact fun _ => S_CCX env aenv off a b c
    | H q => exact fun _ => S_H env aenv off q
    | Rz q k => exact fun _ => S_Rz env aenv off q k
    | measure q c => exact fun _ => S_Measure env aenv off q c
    | cif c b => exact fun _ => S_Cif env aenv off c b
    | cifPar v n c q b => exact fun _ => FormalRV.Descent.S_CifPar env aenv off v n c q b
    | prim n args => exact fun _ => S_Prim env aenv off n args
    | call n args => exact fun _ => S_Call env aenv off n args
    | ctrl c b => intro hf; simp [Circ.ctrlFree] at hf
    | seq a b => exact hs.elim
    | embed o b => exact hs.elim
    | ite p a b => exact hs.elim
    | forRange v lo hi b => exact hs.elim
    | forRangeH v lo hi b => exact hs.elim
    | forRangeDown v hi b => exact hs.elim
  R_seq := by
    rintro ⟨env, aenv, off⟩ a b ha hb hf
    -- `Circ.ctrlFree`'s `seq` arm shares its right-hand side with `ite`, and since the GateLang
    -- merge also with the two new `forRange*` arms, so `simp [Circ.ctrlFree]` no longer reduces at
    -- a bare constructor.  The unfolding is still definitional; `show` takes it.
    have hf' := (Bool.and_eq_true _ _).mp
      (show (a.ctrlFree && b.ctrlFree) = true from hf)
    exact S_Seq (ha hf'.1) (hb hf'.2)
  R_wrap := by
    rintro o ⟨env, aenv, off⟩ b hb hf
    exact S_Embed (hb hf)
  R_branch := by
    rintro p ⟨env, aenv, off⟩ a b ha hb hf
    have hf' := (Bool.and_eq_true _ _).mp
      (show (a.ctrlFree && b.ctrlFree) = true from hf)
    exact S_Ite (ha hf'.1) (hb hf'.2)
  R_loop := by
    rintro l ⟨env, aenv, off⟩ b hb
    cases l with
    | up v lo hi => exact fun hf => S_ForRange (fun k => hb k hf)
    | headFirst v lo hi => exact fun hf => S_ForRangeH (fun k => hb k hf)
    | down v hi => exact fun hf => S_ForRangeDown (fun k => hb k hf)

/-- **`Descent.soundAt`, RE-DERIVED through the abstraction.**  The headline
subject `SoundAt` is `Descent`'s, not this module's — the abstraction earns the
same conclusion, it does not restate it. -/
theorem soundAt_via_rules (c : Circ) (hf : c.ctrlFree = true)
    (env : VarEnv) (aenv : ArrEnv) (off : Nat) : SoundAt env aenv off c :=
  circSoundRules.sound (circGenerated c (env, aenv, off)) hf

/-! ### §2a. The obligation itself: `CompilesTo` at both descent stages -/

/-- **`[C-Sound]` for the rotation compiler.**  `Circ.rots?` agrees with the
program's own `Gate`-IR meaning read through the Clifford+T dictionary. -/
theorem rots?_compilesTo (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    CompilesTo (fun c : Circ => c.ctrlFree = true)
      (Circ.rots? env aenv off) (Circ.toGate? env aenv)
      (fun g => gateRots (gateShift off g)) :=
  fun c hc => soundAt c hc env aenv off

/-- **`[C-Sound]` for the whole descent**, target = a PPM program. -/
theorem toPPM?_compilesTo (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    CompilesTo (fun c : Circ => c.ctrlFree = true)
      (Circ.toPPM? env aenv off a s) (Circ.toGate? env aenv)
      (fun g => lowerFlat a s (gateRots (gateShift off g))) := by
  intro c hc
  show (Circ.rots? env aenv off c).map (lowerFlat a s) = _
  rw [rots?_eq_toGate? c hc env aenv off]
  cases Circ.toGate? env aenv c <;> rfl

/-- The one-directional consequence, for free. -/
theorem toPPM?_compilesSoundly (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    CompilesSoundly (fun c : Circ => c.ctrlFree = true)
      (Circ.toPPM? env aenv off a s) (Circ.toGate? env aenv)
      (fun g => lowerFlat a s (gateRots (gateShift off g))) :=
  (toPPM?_compilesTo env aenv off a s).compilesSoundly

/-! ### §2b. `[C-Seq]` through the abstract rule

`Descent.S_Seq` is a hand proof by case analysis.  Here the same conclusion is
obtained from `CompilesTo.seq`, whose only inputs are that BOTH routes are
sequencing homomorphisms and that the dictionary is a sequencing morphism.  No
rotation semantics appears. -/

/-- The source sequencing constructor. -/
def circSeqOp : SeqOp Circ := { seq := Circ.seq }
/-- The `Gate`-side sequencing constructor. -/
def gateSeqOp : SeqOp Gate := { seq := Gate.seq }
/-- The rotation-side sequencing constructor: list concatenation. -/
def rotSeqOp : SeqOp (List Rot) := { seq := fun x y => x ++ y }

theorem rots?_compilesSeq (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    CompilesSeq circSeqOp rotSeqOp (Circ.rots? env aenv off) := by
  intro a b
  show (match Circ.rots? env aenv off a, Circ.rots? env aenv off b with
        | some g, some h => some (g ++ h) | _, _ => none) = _
  cases Circ.rots? env aenv off a <;> cases Circ.rots? env aenv off b <;> rfl

theorem toGate?_compilesSeq (env : VarEnv) (aenv : ArrEnv) :
    CompilesSeq circSeqOp gateSeqOp (Circ.toGate? env aenv) := by
  intro a b
  show (match Circ.toGate? env aenv a, Circ.toGate? env aenv b with
        | some g, some h => some (Gate.seq g h) | _, _ => none) = _
  cases Circ.toGate? env aenv a <;> cases Circ.toGate? env aenv b <;> rfl

/-- **`S_Seq`, re-derived from the abstract `[C-Seq]` rule.**  The two local
obligations go in; the composite comes out; the only extra input is
`gateRots_shift_seq`, i.e. that the dictionary is a sequencing morphism. -/
theorem S_Seq_via_contract {env : VarEnv} {aenv : ArrEnv} {off : Nat} {a b : Circ}
    (ha : SoundAt env aenv off a) (hb : SoundAt env aenv off b) :
    SoundAt env aenv off (a ⨾ b) :=
  CompilesTo.seq (rots?_compilesSeq env aenv off) (toGate?_compilesSeq env aenv)
    (fun g h => gateRots_shift_seq off g h) ha hb

/-! ## §3. THE RESOURCE ANCHOR

`Descent.toPPM?_magicT` says the compiled PPM program's magic-`T` budget equals
the source program's own `Gate`-level `T`-count.  As an `Anchored` certificate,
the source model is PARTIAL (a program outside the fragment predicts nothing)
and the target model is total — which is precisely the shape
`Contract.Anchored` was given. -/

/-- The source-side cost model: what the `Circ` program's own `Gate` meaning
predicts.  Partial, because a program outside the fragment has no meaning. -/
def circTcount (env : VarEnv) (aenv : ArrEnv) : CostModel Circ (Option Nat) where
  name := "tcount"
  eval := fun c => (Circ.toGate? env aenv c).map FormalRV.Framework.Gate.tcount

/-- The target-side cost model: magic `T` states the PPM program consumes. -/
def ppmMagicT : CostModel PPMProg Nat where
  name := "magicT"
  eval := FormalRV.Resource.countMagicT

/-- **★ THE ANCHOR.**  The descent is `Anchored`: no erasing compiler can
occupy this slot, because the right-hand side is computed from the SOURCE
(`Transfer.erasing_compiler_is_not_anchored` proves the exclusion at the level
of the vocabulary). -/
theorem toPPM?_anchored (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    Anchored (circTcount env aenv) ppmMagicT (fun c : Circ => c.ctrlFree = true)
      (Circ.toPPM? env aenv off a s) := by
  intro c P hc hP
  show (Circ.toGate? env aenv c).map FormalRV.Framework.Gate.tcount
        = some (FormalRV.Resource.countMagicT P)
  cases hg : Circ.toGate? env aenv c with
  | none =>
      exfalso
      rw [Circ.toPPM?, rots?_eq_toGate? c hc env aenv off, hg] at hP
      exact absurd hP (by simp)
  | some g =>
      have hm := toPPM?_magicT c hc env aenv off a s g hg P hP
      simp only [Option.map_some]
      rw [hm]

/-- The `≤` companion, for free. -/
theorem toPPM?_anchoredBy (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    AnchoredBy (circTcount env aenv) ppmMagicT (fun c : Circ => c.ctrlFree = true)
      (Circ.toPPM? env aenv off a s) :=
  (toPPM?_anchored env aenv off a s).anchoredBy

/-! ## §4. THE PARAMETRIC / GROUND SQUARE

`Descent.toPPMSym_elab`, as a `ParametricSquare`.  Everything the ground route
carries is then inherited by the parametric route with NO new semantics — which
is what §4a demonstrates for both the soundness certificate and the anchor. -/

theorem toPPMSym_parametricSquare (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    ParametricSquare (fun _ : Circ => True) Circ.toPPMSym
      (PPMSym.elab env aenv off a s) (Circ.toPPM? env aenv off a s) :=
  fun c p _ h => toPPMSym_elab c p h env aenv off a s

/-! ### §4a. Inheritance — the parametric route needs no proof of its own -/

/-- **★ The parametric route's SOUNDNESS, inherited.**  Note the conclusion is
`CompilesSoundly` and not `CompilesTo`: the two routes' domains genuinely
differ, and `Transfer.compilesSoundly_not_compilesTo` records why the stronger
form is unavailable. -/
theorem param_compilesSoundly (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    CompilesSoundly (fun c : Circ => c.ctrlFree = true)
      (fun c => (Circ.toPPMSym c).map (PPMSym.elab env aenv off a s))
      (Circ.toGate? env aenv)
      (fun g => lowerFlat a s (gateRots (gateShift off g))) :=
  ((toPPMSym_parametricSquare env aenv off a s).mono_pre (fun _ _ => trivial)).compilesSoundly
    (toPPM?_compilesTo env aenv off a s)

/-- **★ The parametric route's ANCHOR, inherited.**  A parametric compiler that
proves no resource theorem of its own is still anchored. -/
theorem param_anchored (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    Anchored (circTcount env aenv) ppmMagicT (fun c : Circ => c.ctrlFree = true)
      (fun c => (Circ.toPPMSym c).map (PPMSym.elab env aenv off a s)) :=
  ((toPPMSym_parametricSquare env aenv off a s).mono_pre (fun _ _ => trivial)).anchored
    (toPPM?_anchored env aenv off a s)

/-! ## §5. COMPILER TWO — the parametric compiler `Circ.toPPMSym`

★ THIS IS THE REUSE EVIDENCE.  A second, genuinely different compiler is run
through `circGrammar` and `circGenerated` — the SAME grammar, unchanged — and
contributes its own five rule proofs.

The two obligations are not variants of one another:

  | | compiler one (`rots?`) | compiler two (`toPPMSym`) |
  |---|---|---|
  | shape | `Option` EQUATION | one-directional IMPLICATION |
  | precondition | `ctrlFree` | none |
  | target | `List Rot` | `PPMSym` |
  | `ctrl` handled by | the precondition | the compiler's own refusal |

Nothing in `SrcGrammar`, `CompilerRules`, `Generated` or `CompilerRules.sound`
was touched to admit the second one. -/

/-- Compiler two's local obligation: `Descent.SqAt`, with no precondition. -/
def SqOb (ctx : CCtx) (c : Circ) : Prop := SqAt ctx.1 ctx.2.1 ctx.2.2 c

/-- **★ COMPILER TWO'S FIVE RULES**, over the SAME grammar. -/
theorem circSqRules : CompilerRules circGrammar SqOb where
  R_leaf := by
    rintro ⟨env, aenv, off⟩ s hs
    cases s with
    | skip => exact P_Skip env aenv off
    | X q => exact P_X env aenv off q
    | CX a b => exact P_CX env aenv off a b
    | CCX a b c => exact P_CCX env aenv off a b c
    | H q => exact P_H env aenv off q
    | Rz q k => exact P_Rz env aenv off q k
    | measure q c => exact P_Measure env aenv off q c
    | cif c b => exact P_Cif env aenv off c b
    | cifPar v n c q b => exact P_CifPar env aenv off v n c q b
    | prim n args => exact P_Prim env aenv off n args
    | call n args => exact P_Call env aenv off n args
    | ctrl c b => exact P_Ctrl env aenv off c b
    | seq a b => exact hs.elim
    | embed o b => exact hs.elim
    | ite p a b => exact hs.elim
    | forRange v lo hi b => exact hs.elim
    | forRangeH v lo hi b => exact hs.elim
    | forRangeDown v hi b => exact hs.elim
  R_seq := by
    rintro ⟨env, aenv, off⟩ a b ha hb
    exact P_Seq ha hb
  R_wrap := by
    rintro o ⟨env, aenv, off⟩ b hb
    exact P_Embed hb
  R_branch := by
    rintro p ⟨env, aenv, off⟩ a b ha hb
    exact P_Ite ha hb
  R_loop := by
    rintro l ⟨env, aenv, off⟩ b hb
    cases l with
    | up v lo hi => exact P_ForRange (fun k => hb k)
    | headFirst v lo hi => exact P_ForRangeH (fun k => hb k)
    | down v hi => exact P_ForRangeDown (fun k => hb k)

/-- **`Descent.sqAt`, RE-DERIVED** — same `circGenerated`, same
`CompilerRules.sound`, different compiler. -/
theorem sqAt_via_rules (c : Circ) (env : VarEnv) (aenv : ArrEnv) (off : Nat) :
    SqAt env aenv off c :=
  circSqRules.sound (circGenerated c (env, aenv, off))

/-! ## §6. APPROXIMATE COMPILATION, at a zero budget

`ApproxCompiles` is stated over an ABSTRACT deviation, so an EXACT compiler is
the `eps = 0` case of an approximate one rather than a separate notion.  Here
that is instantiated at the discrete deviation, against the ground/parametric
square: on every source the parametric compiler accepts, the two routes deviate
by zero.

★ HONEST SCOPE.  This does NOT instantiate `ApproxCompiles` at an operator
norm.  The norm-valued instance — where the budget is a real tail bound and
`ApproxCompiles.trans` / `.seq` carry it through a product — is
`FormalRV.Descent.Approx.prod_dist_le`'s territory and is deliberately NOT
imported here: pulling `Mathlib.Analysis.CStarAlgebra.Matrix` into a
`Contract/Instances` module would put an analysis closure underneath every
consumer that merely wants to STATE a compiler obligation.  The slot is
declared, filled at the trivial deviation, and labelled. -/

/-- The discrete deviation: `0` on agreement, `1` otherwise.  A `Preorder` and
an `Add` on `Nat` are all `ApproxCompiles` needs, which is the point of leaving
`dev` abstract. -/
def eqDev {T : Type} [DecidableEq T] (x y : T) : Nat := if x = y then 0 else 1

/-- **The commuting square, as approximate compilation at budget `0`.** -/
theorem param_ground_approx (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    ApproxCompiles (eqDev (T := Option PPMProg))
      (fun c : Circ => (Circ.toPPMSym c).map (PPMSym.elab env aenv off a s))
      (Circ.toPPM? env aenv off a s)
      (fun c : Circ => (Circ.toPPMSym c).isSome = true)
      (fun _ => 0) := by
  intro c hc
  show eqDev ((Circ.toPPMSym c).map (PPMSym.elab env aenv off a s))
       (Circ.toPPM? env aenv off a s c) ≤ 0
  cases hp : Circ.toPPMSym c with
  | none => rw [hp] at hc; exact absurd hc (by simp)
  | some p =>
      -- `cases hp :` already rewrote `Circ.toPPMSym c` in the goal, so only the ground side needs
      -- the commuting-square lemma.
      rw [toPPMSym_elab c p hp env aenv off a s]
      simp [eqDev]

/-! ## §7. The aggregate, and the numeric sanity check

`CertifiedCompiler` collects the soundness certificate and the anchor; it
creates nothing (`Transfer.certifiedCompiler_iff`). -/

/-- **★★ THE DESCENT IS A CERTIFIED COMPILER.** -/
theorem descent_certified (env : VarEnv) (aenv : ArrEnv) (off a s : Nat) :
    CertifiedCompiler (fun c : Circ => c.ctrlFree = true)
      (Circ.toPPM? env aenv off a s) (Circ.toGate? env aenv)
      (fun g => lowerFlat a s (gateRots (gateShift off g)))
      (circTcount env aenv) ppmMagicT where
  sound := toPPM?_compilesTo env aenv off a s
  anchor := toPPM?_anchored env aenv off a s

-- The anchor is not vacuous on the real object: the vanilla-Shor multiplier is
-- in the fragment, compiles, and its two counts are equal and NONZERO.
#guard (shorArith 2 3 2 2).ctrlFree = true
#guard ((circTcount [] []).eval (shorArith 2 3 2 2))
        = some (ppmMagicT.eval ((shorArithPPM 2 3 2 2 40).getD []))
#guard ((circTcount [] []).eval (shorArith 2 3 2 2)) ≠ some 0

/-! ## §8. Axiom-cleanliness gates.

The `Contract` layer carries no `#verify_clean` by design (importing the gate
would break `Obligation.lean`'s import invariant); it is gated TRANSITIVELY,
from the instance modules.  These gates therefore cover `Obligation` §9 and
`Transfer` §7 as well as this module. -/

#verify_clean FormalRV.Contract.CompilerIR.circGenerated
#verify_clean FormalRV.Contract.CompilerIR.circSoundRules
#verify_clean FormalRV.Contract.CompilerIR.soundAt_via_rules
#verify_clean FormalRV.Contract.CompilerIR.rots?_compilesTo
#verify_clean FormalRV.Contract.CompilerIR.toPPM?_compilesTo
#verify_clean FormalRV.Contract.CompilerIR.toPPM?_compilesSoundly
#verify_clean FormalRV.Contract.CompilerIR.rots?_compilesSeq
#verify_clean FormalRV.Contract.CompilerIR.toGate?_compilesSeq
#verify_clean FormalRV.Contract.CompilerIR.S_Seq_via_contract
#verify_clean FormalRV.Contract.CompilerIR.toPPM?_anchored
#verify_clean FormalRV.Contract.CompilerIR.toPPM?_anchoredBy
#verify_clean FormalRV.Contract.CompilerIR.toPPMSym_parametricSquare
#verify_clean FormalRV.Contract.CompilerIR.param_compilesSoundly
#verify_clean FormalRV.Contract.CompilerIR.param_anchored
#verify_clean FormalRV.Contract.CompilerIR.circSqRules
#verify_clean FormalRV.Contract.CompilerIR.sqAt_via_rules
#verify_clean FormalRV.Contract.CompilerIR.param_ground_approx
#verify_clean FormalRV.Contract.CompilerIR.descent_certified
-- the vocabulary itself, gated transitively
#verify_clean FormalRV.Contract.CompilerRules.sound
#verify_clean FormalRV.Contract.compilerRules_iff_closed
#verify_clean FormalRV.Contract.CompilesTo.seq
#verify_clean FormalRV.Contract.CompilesTo.comp
#verify_clean FormalRV.Contract.CompilesTo.compilesSoundly
#verify_clean FormalRV.Contract.compilesSoundly_not_compilesTo
#verify_clean FormalRV.Contract.Anchored.comp
#verify_clean FormalRV.Contract.Anchored.no_erasure
#verify_clean FormalRV.Contract.erasing_compiler_is_not_anchored
#verify_clean FormalRV.Contract.ApproxCompiles.trans
#verify_clean FormalRV.Contract.ApproxCompiles.seq
#verify_clean FormalRV.Contract.ApproxCompiles.mono_eps
#verify_clean FormalRV.Contract.ParametricSquare.compilesSoundly
#verify_clean FormalRV.Contract.ParametricSquare.anchored
#verify_clean FormalRV.Contract.certifiedCompiler_iff

end FormalRV.Contract.CompilerIR
