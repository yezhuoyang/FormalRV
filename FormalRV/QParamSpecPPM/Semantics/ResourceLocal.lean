import FormalRV.QParamSpecPPM.Semantics.Obligation

/-!
# Resource-local junk for the PPM obligation

This module defines `ResourceLocal`, the relation under which a compiled channel need only reproduce the
source's up to a channel that touches only resource wires, since a compiled PPM program also acts on
ancilla and record wires. `satisfiesWriter_junk` shows that such junk does not affect a writer
postcondition, `mixOn` is a witness that is not the identity (`mixOn_resourceLocal`, `mixOn_absorbs_X`),
and `ppmSpecSat_of_resourceLocal` transports the spec obligation.

Equality of channels is the wrong relation: a compiled `.qppm` program prepares ancillas in non-`|0⟩`
states and leaves measurement outcomes on record wires, so `c_eval Cp = c_eval Cs` is false.
`specTriple`'s writer arm only asks that the output be stabilised by the band projector `P`, so the
compiled channel may differ from the source's by any `J` that commutes with `P`:
`ResourceLocal P J := ∀ σ, P * J σ * Pᴴ = J (P * σ * Pᴴ)`. It is stated as commutation rather than as
a data-resource tensor factorisation because `toCircFresh` allocates resource wires by index, with no
split of the index space; commutation follows from such a split, is all the transfer uses, and can be
checked one gadget at a time.

`mixOn A` is the twirl over `{1, X_A}`, a witness that the relation is inhabited by something other
than the identity; it is not a model of a spent rotation ancilla, which is a replacement channel. The
module computes no gadget's channel: the compiled-versus-source relation enters
`ppmSpecSat_of_resourceLocal` as the hypothesis `hLower`, and the transport covers the writer arm only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Junk

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Obligation
open Matrix

/-! ## §1 The relation -/

/-- **A channel that the band projector cannot see.**  `Pᴴ`, not `P`: `Writer.proj` is not
assumed Hermitian anywhere, and `satisfiesWriter` is written with the conjugate transpose. -/
def ResourceLocal {dim : Nat} (P : Square dim) (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ σ, P * J σ * Pᴴ = J (P * σ * Pᴴ)

/-- **A resource-local channel preserves the writer arm.**  This is what replaces
`c_eval Cp ρ = c_eval Cs ρ`: the compiled fragment need not reproduce the source's channel, only
reproduce it up to `J`. -/
theorem satisfiesWriter_junk (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (w : Writer)
    (J : DensityMat dim → DensityMat dim)
    (hJ : ResourceLocal (Writer.proj de fuel c dim w) J)
    (σ : DensityMat dim) (h : satisfiesWriter de fuel c dim w σ) :
    satisfiesWriter de fuel c dim w (J σ) := by
  show Writer.proj de fuel c dim w * J σ * (Writer.proj de fuel c dim w)ᴴ = J σ
  rw [hJ σ]
  exact congrArg J h

/-! ### §1b Anti-vacuity, both ways

At `J = id` the interface degenerates to channel equality — which is exactly the transport that
discharged all five units of the small ladder (`Examples/PauliLadder.lean`, `ppmSpecSat_of_denote_cEquiv`).
So §3 is a strict generalisation of a lane with five closed rows, not a new and untested shape.

And `id` is not the only inhabitant — §2 exhibits `mixOn`, which is what a rotation gadget
actually leaves on its ancilla.  Without both facts the reader cannot tell whether `ResourceLocal`
is a real constraint or a tautology. -/

theorem resourceLocal_id {dim : Nat} (P : Square dim) : ResourceLocal P (fun σ => σ) :=
  fun _ => rfl

/-! ## §2 The witness — `ResourceLocal` is not just `id`

Without this section the interface would be read as "the compiler changes nothing".  `mixOn A`
is a genuine two-Kraus channel that forgets wire `A`'s `X` information, and `mixOn_absorbs_X` below
proves it is not `id`.

**It is a witness, not a claim about `quarterRot`.**  An earlier version of this comment said
`mixOn A` is "the channel a rotation gadget leaves behind on its ancilla".  That is not proved and
is very probably false: `QuarterRotChannel`'s branches leave the ancilla in `|+⟩` or `|−⟩`
independently of the data, which is a replacement channel (trace out `A`, tensor a fixed state),
whereas `mixOn` is a twirl over `{1, X_A}` — unital, and it keeps whatever was on `A` before.  The
two agree on nothing in particular.  Which channel `quarterRot` actually leaves is settled by a leaf
proof (◻ owed, `LoweringComposition.lean`), not by this witness. -/

/-- **"Forget wire `A`" — the average over `X_A`.**  A two-Kraus channel, not an abstraction. -/
noncomputable def mixOn (dim A : Nat) (σ : DensityMat dim) : DensityMat dim :=
  (1 / 2 : ℂ) • (σ + pad_u dim A σx * σ * pad_u dim A σx)

/-- **`mixOn A` is resource-local for any band projector built off wire `A`.**

The hypotheses are the caller's obligation and they are the real content: `P` must commute with
`X_A` both ways.  For a projector padded at a wire `≠ A` that is `pad_u_disjoint_comm`; stating it
as a hypothesis keeps the disjointness checkable per gadget instead of assumed globally.

The proof is the two commutations and linearity, nothing else. -/
theorem mixOn_resourceLocal {dim A : Nat} (P : Square dim)
    (hPX : P * pad_u dim A σx = pad_u dim A σx * P)
    (hXP : pad_u dim A σx * Pᴴ = Pᴴ * pad_u dim A σx) :
    ResourceLocal P (mixOn dim A) := by
  intro σ
  show P * ((1 / 2 : ℂ) • (σ + pad_u dim A σx * σ * pad_u dim A σx)) * Pᴴ
      = (1 / 2 : ℂ) • (P * σ * Pᴴ
          + pad_u dim A σx * (P * σ * Pᴴ) * pad_u dim A σx)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  refine congrArg (fun M => (1 / 2 : ℂ) • (P * σ * Pᴴ + M)) ?_
  -- the junk term: push `P` through `X_A` on the left and `Pᴴ` through it on the right
  calc P * (pad_u dim A σx * σ * pad_u dim A σx) * Pᴴ
      = (P * pad_u dim A σx) * σ * (pad_u dim A σx * Pᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (pad_u dim A σx * P) * σ * (Pᴴ * pad_u dim A σx) := by rw [hPX, hXP]
    _ = pad_u dim A σx * (P * σ * Pᴴ) * pad_u dim A σx := by
        simp only [Matrix.mul_assoc]

/-- **`mixOn A` really does forget wire `A`** — it is invariant under `X_A`, which `id` is not.

This is the anti-vacuity for §2, and it is the property that makes `mixOn` the right shape for a
rotation gadget's leftover ancilla: whatever the branch put there, the channel cannot tell.  Without
it `mixOn` is just "some other function" and §2 says nothing about the compiler. -/
theorem mixOn_absorbs_X {dim A : Nat} (hA : A < dim) (σ : DensityMat dim) :
    mixOn dim A (pad_u dim A σx * σ * pad_u dim A σx) = mixOn dim A σ := by
  have hxx : pad_u dim A σx * pad_u dim A σx = (1 : Square dim) := by
    rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hA]
  show (1 / 2 : ℂ) • _ = (1 / 2 : ℂ) • _
  congr 1
  rw [show pad_u dim A σx * (pad_u dim A σx * σ * pad_u dim A σx) * pad_u dim A σx
        = (pad_u dim A σx * pad_u dim A σx) * σ * (pad_u dim A σx * pad_u dim A σx) by
        simp only [Matrix.mul_assoc], hxx, Matrix.one_mul, Matrix.mul_one]
  exact add_comm _ _

/-- And the hypotheses of §2 are met by a genuinely disjoint wire — so `mixOn` is not a channel
nothing satisfies.  `pad_u_disjoint_comm` is the repo's own lemma; this is it in the shape
`mixOn_resourceLocal` consumes. -/
theorem padded_proj_commutes_off_wire (dim A B : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A < dim) (hB : B < dim) (hAB : B ≠ A) :
    pad_u dim B M * pad_u dim A σx = pad_u dim A σx * pad_u dim B M :=
  pad_u_disjoint_comm dim B A M σx hB hA hAB

/-! ## §3 The transport

The shape is the canonical one: the source triple (proved on the `.prog` rail) plus a local fact
about the compilation.  Nothing about the program's mathematics is re-derived on this side.

It covers the `writer` arm only, and that restriction is real.  `specTriple`'s other arm
(`satisfiesKetStab`) is an equality of forgotten states, and a compilation that leaves an outcome on
a record wire cannot satisfy it — the junk is exactly what an equality forbids.  `hW` is therefore a
genuine side condition, and stating it keeps the owed work visible. -/

theorem ppmSpecSat_of_resourceLocal
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : QParamPPMAST}
    -- `src` is a function of the environment, not a fixed `Circ`.  The source side must inline
    --   its gadget calls before it can lower (`Circ.toBaseCom` refuses a `.call`), and `elabAt`
    --   substitutes the environment while doing so — so a fixed `Circ` could not name it.
    {src : VarEnv → Circ}
    -- `J` is indexed by the environment as well as `dim`, and every hypothesis below is
    --     guarded by `b.pre`.  Unguarded, this interface would be vacuous for `DJ`: at `dim = 0`
    --     an unguarded `∀ dim c, WriterAvoids …` demands `w < 0` of the single wire a `Band.one`
    --     names (`Examples/DJ/PPMProof.dj_hAvoid_unguarded_is_unsat`), and an unguarded `hLower`
    --     is refuted by trace (one `J` cannot serve both an `n` whose compiled records fit and
    --     one whose do not).  The junk a compilation leaves is `Θ(n)` wires wide, so it cannot
    --     be a function of `dim` alone.  The proof below has `hpre` in scope from `intro`, so the
    --     guard costs nothing.
    (J : (dim : Nat) → VarEnv → DensityMat dim → DensityMat dim)
    -- (0) no binder prefix.  `underBinders` introduces a `∀ j < e` and the junk argument would
    --     have to run under it.  Every block this interface is for (`DJ`, `Grover`,
    --     `MeasAdder`) has `binders = []`, so the restriction is a stated hypothesis rather
    --     than a case swept under a `simp`.
    (hbind : b.binders = [])
    -- (1) the compiled channel is the source's, up to `J`
    (hLower : ∀ (dim : Nat) (env : VarEnv), b.pre de fuel (ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp
          ∧ (src env).toBaseCom aenv dim env 0 = some Cs
          ∧ ∀ ρ, c_eval Cp ρ = J dim env (c_eval Cs ρ))
    -- (2) the `ensures` is a bare band writer
    (post : Assertion) (w : Writer)
    (hpost : b.ensures = some post) (hW : Assertion.asWriter post = some w)
    -- (3) `J` is invisible to **this block's** writer — not to every writer.
    --     The `∀ w` form was unsatisfiable for any non-trivial `J`: a writer naming the junk wire
    --     demands `J` commute with a projector on the wire `J` forgets, and
    --     `LoweringComposition.mixOn_not_resourceLocal_at_its_own_wire` refutes exactly that.
    --     Only `J = id` met the old hypothesis, i.e. the interface was vacuous for the cases it
    --     was built for.  The proof below uses it at one writer, which is what it now asks for.
    (hJ : ∀ (dim : Nat) (env : VarEnv), b.pre de fuel (ctxOfEnv dim env) →
        ResourceLocal (Writer.proj de fuel (ctxOfEnv dim env) dim w) (J dim env))
    -- (4) …and the source satisfies the block
    (hSrc : ∀ (dim : Nat) (env : VarEnv),
        b.pre de fuel (ctxOfEnv dim env) →
          ∀ Cs : BaseCom dim,
            (src env).toBaseCom aenv dim env 0 = some Cs →
            specTriple b de fuel (ctxOfEnv dim env) dim Cs) :
    ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hCp, hCs, hJeq⟩ := hLower dim env hpre
  refine ⟨Cp, hCp, ?_⟩
  have hs := hSrc dim env hpre Cs hCs
  -- both triples read the same block, so they differ only in the command
  unfold specTriple at hs ⊢
  rw [hbind] at hs ⊢
  simp only [underBinders, hpost, hW] at hs ⊢
  cases hpreE : b.assumes with
  | none => rw [hpreE] at hs; exact absurd hs not_false
  | some pre =>
      -- `cases hpreE` substitutes in the goal only — `hs` predates it and must be rewritten.
      rw [hpreE] at hs
      simp only [hW] at hs ⊢
      rw [hJeq]
      exact satisfiesWriter_junk de fuel _ dim w (J dim env) (hJ dim env hpre) _ hs

end FormalRV.QParamSpecPPM.Junk
