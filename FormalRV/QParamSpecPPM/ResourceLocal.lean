/-
  FormalRV.QParamSpecPPM.ResourceLocal
  ────────────────────────────────────
  **THE LEAF-LOCAL INTERFACE FOR GAP 1 — the compiled channel need only reproduce the source's UP
  TO A CHANNEL THAT TOUCHES ONLY RESOURCE WIRES.**

  ## ⚠⚠ WHY `c_equiv` IS THE WRONG RELATION, MEASURED

  A `.qppm` obligation cannot be discharged by showing the compiled program has the SAME channel as
  the source: the compiled program acts on wires the source never touches.  Measured on the shipped
  `10_DJ.qppm`: **214 `anc[…]` and 281 `m[…]` mentions.**  A `|Y+⟩` preparation puts an ancilla in a
  non-`|0⟩` state; a `measure … -> m[k]` leaves an outcome on a record wire.  So
  `c_eval Cp = c_eval Cs` is FALSE, and a transport resting on it is vacuous — this file exists
  because an earlier version of `DJPPMStatus` shipped exactly that.

  ## ★★★★ WHAT IS TRUE, AND IT IS CHECKABLE PER GADGET

  `specTriple`'s writer arm asks only that the output be STABILISED by the band projector `P`.  So
  the compiled channel may differ from the source's by any `J` that **commutes with `P`**:

      ResourceLocal P J   :=   ∀ σ, P * J σ * Pᴴ = J (P * σ * Pᴴ)

  ⚠ STATED AS COMMUTATION, NOT AS A TENSOR FACTORISATION, AND THAT IS FORCED.  `toCircFresh`
  allocates resource wires BY INDEX; there is no data⊗resource split of the index space to appeal
  to.  Commutation is implied by such a split, is all the transfer below uses, and can be checked
  one gadget at a time.

  ## ★★ AND `ResourceLocal` IS NOT SATISFIED ONLY BY `id`

  §2 exhibits `mixOn A` — the twirl over `{1, X_A}`, a two-Kraus channel — and proves it
  resource-local for any band that misses `A`, plus `mixOn_absorbs_X` to show it is not `id`.
  Without §2 the interface could be read as "the compiler changes nothing", which is not what it
  says.

  ⚠ IT IS A WITNESS, NOT A MODEL OF `quarterRot`.  A spent rotation ancilla is a REPLACEMENT
  channel (the branches leave `|+⟩`/`|−⟩` regardless of what was there); `mixOn` is a TWIRL.  §2
  says the interface is inhabited by something non-trivial, and nothing about which channel the
  gadget leaves — that is a LEAF proof, still owed.

  ## ⚠⚠⚠ WHAT THIS DOES **NOT** DO

  It does not compute any gadget's channel.  Gap 1 is now **one leaf-local hypothesis** —
  `hLower : ∀ ρ, c_eval Cp ρ = J (c_eval Cs ρ)` — instead of an unstructured "the channels agree",
  and for `10_DJ` every OTHER hypothesis is discharged (`DJPPMStatus`).  Supplying `hLower` still
  needs the `quarterRot` gadget's channel identity at arbitrary wires and a composition rule along
  the chain.  ◻ OWED.

  ## ⚠ PROVENANCE

  `QParamSpecPPM/CompilerCorrect.lean` and `PPM/Proofs/JunkChannel.lean` (deleted 2026-08-28 by
  `fc401acd`, on the owner's instruction that the proof path be redesigned) carried this interface.
  This is a fresh, minimal statement of it against the CURRENT `Obligation.ppmSpecSat` — 1 definition
  and 5 theorems, not the ~4400-line lane — kept because the owner's own note said the deletion was
  "so the approach can be redesigned", and because §2's witness and §4's control are what make the
  interface non-vacuous.  ⚠ It restores no computation and no `.qppm` row.
-/
import FormalRV.QParamSpecPPM.Obligation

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

/-! ## §1 THE RELATION -/

/-- **A CHANNEL THAT THE BAND PROJECTOR CANNOT SEE.**  ⚠ `Pᴴ`, not `P`: `Writer.proj` is not
assumed Hermitian anywhere, and `satisfiesWriter` is written with the conjugate transpose. -/
def ResourceLocal {dim : Nat} (P : Square dim) (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ σ, P * J σ * Pᴴ = J (P * σ * Pᴴ)

/-- ★★★ **A RESOURCE-LOCAL CHANNEL PRESERVES THE WRITER ARM.**  This is what replaces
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

/-! ### §1b ⚠⚠ ANTI-VACUITY, BOTH WAYS

★ AT `J = id` THE INTERFACE DEGENERATES TO CHANNEL EQUALITY — which is exactly the transport that
DISCHARGED all five units of the small ladder (`Examples/PauliLadder.lean`, `ppmSpecSat_of_denote_cEquiv`).
So §3 is a strict GENERALISATION of a lane with five closed rows, not a new and untested shape.

⚠ AND `id` IS NOT THE ONLY INHABITANT — §2 exhibits `mixOn`, which is what a rotation gadget
actually leaves on its ancilla.  Without both facts the reader cannot tell whether `ResourceLocal`
is a real constraint or a tautology. -/

theorem resourceLocal_id {dim : Nat} (P : Square dim) : ResourceLocal P (fun σ => σ) :=
  fun _ => rfl

/-! ## §2 ★★ THE WITNESS — `ResourceLocal` IS NOT JUST `id`

⚠ WITHOUT THIS SECTION THE INTERFACE WOULD BE READ AS "the compiler changes nothing".  `mixOn A`
is a genuine two-Kraus channel that forgets wire `A`'s `X` information, and `mixOn_absorbs_X` below
proves it is not `id`.

⚠⚠ **IT IS A WITNESS, NOT A CLAIM ABOUT `quarterRot`.**  An earlier version of this comment said
`mixOn A` IS "the channel a rotation gadget leaves behind on its ancilla".  That is not proved and
is very probably FALSE: `QuarterRotChannel`'s branches leave the ancilla in `|+⟩` or `|−⟩`
independently of the data, which is a REPLACEMENT channel (trace out `A`, tensor a fixed state),
whereas `mixOn` is a TWIRL over `{1, X_A}` — unital, and it keeps whatever was on `A` before.  The
two agree on nothing in particular.  Which channel `quarterRot` actually leaves is settled by a LEAF
proof (◻ owed, `LoweringComposition.lean`), not by this witness. -/

/-- **"FORGET WIRE `A`" — the average over `X_A`.**  A two-Kraus channel, not an abstraction. -/
noncomputable def mixOn (dim A : Nat) (σ : DensityMat dim) : DensityMat dim :=
  (1 / 2 : ℂ) • (σ + pad_u dim A σx * σ * pad_u dim A σx)

/-- ★★★★ **`mixOn A` IS RESOURCE-LOCAL FOR ANY BAND PROJECTOR BUILT OFF WIRE `A`.**

⚠ THE HYPOTHESES ARE THE CALLER'S OBLIGATION AND THEY ARE THE REAL CONTENT: `P` must commute with
`X_A` both ways.  For a projector padded at a wire `≠ A` that is `pad_u_disjoint_comm`; stating it
as a hypothesis keeps the disjointness CHECKABLE per gadget instead of assumed globally.

★ The proof is the two commutations and linearity, nothing else. -/
theorem mixOn_resourceLocal {dim A : Nat} (P : Square dim)
    (hPX : P * pad_u dim A σx = pad_u dim A σx * P)
    (hXP : pad_u dim A σx * Pᴴ = Pᴴ * pad_u dim A σx) :
    ResourceLocal P (mixOn dim A) := by
  intro σ
  show P * ((1 / 2 : ℂ) • (σ + pad_u dim A σx * σ * pad_u dim A σx)) * Pᴴ
      = (1 / 2 : ℂ) • (P * σ * Pᴴ
          + pad_u dim A σx * (P * σ * Pᴴ) * pad_u dim A σx)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  congr 1
  -- the junk term: push `P` through `X_A` on the left and `Pᴴ` through it on the right
  calc P * (pad_u dim A σx * σ * pad_u dim A σx) * Pᴴ
      = (P * pad_u dim A σx) * σ * (pad_u dim A σx * Pᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (pad_u dim A σx * P) * σ * (Pᴴ * pad_u dim A σx) := by rw [hPX, hXP]
    _ = pad_u dim A σx * (P * σ * Pᴴ) * pad_u dim A σx := by
        simp only [Matrix.mul_assoc]

/-- ★★★ **`mixOn A` REALLY DOES FORGET WIRE `A`** — it is invariant under `X_A`, which `id` is not.

⚠ THIS IS THE ANTI-VACUITY FOR §2, and it is the property that makes `mixOn` the right shape for a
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

/-- ⚠ AND THE HYPOTHESES OF §2 ARE MET BY A GENUINELY DISJOINT WIRE — so `mixOn` is not a channel
nothing satisfies.  `pad_u_disjoint_comm` is the repo's own lemma; this is it in the shape
`mixOn_resourceLocal` consumes. -/
theorem padded_proj_commutes_off_wire (dim A B : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A < dim) (hB : B < dim) (hAB : B ≠ A) :
    pad_u dim B M * pad_u dim A σx = pad_u dim A σx * pad_u dim B M :=
  pad_u_disjoint_comm dim B A M σx hB hA hAB

/-! ## §3 ★★★★★ THE TRANSPORT

★ THE SHAPE IS THE CANONICAL ONE: the SOURCE triple (proved on the `.prog` rail) plus a LOCAL fact
about the compilation.  Nothing about the program's mathematics is re-derived on this side.

⚠⚠ IT COVERS THE `writer` ARM ONLY, AND THAT RESTRICTION IS REAL.  `specTriple`'s other arm
(`satisfiesKetStab`) is an EQUALITY of forgotten states, and a compilation that leaves an outcome on
a record wire cannot satisfy it — the junk is exactly what an equality forbids.  `hW` is therefore a
genuine side condition, and stating it keeps the owed work visible. -/

theorem ppmSpecSat_of_resourceLocal
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : QParamPPMAST}
    -- ⚠ `src` IS A FUNCTION OF THE ENVIRONMENT, NOT A FIXED `Circ`.  The source side must INLINE
    --   its gadget calls before it can lower (`Circ.toBaseCom` refuses a `.call`), and `elabAt`
    --   substitutes the environment while doing so — so a fixed `Circ` could not name it.
    {src : VarEnv → Circ}
    -- ⚠⚠⚠ `J` IS INDEXED BY THE ENVIRONMENT AS WELL AS `dim`, AND EVERY HYPOTHESIS BELOW IS
    --     GUARDED BY `b.pre`.  Both were free before 2026-09-03, and that made this interface
    --     VACUOUS for `10_DJ`: at `dim = 0` an unguarded `∀ dim c, WriterAvoids …` demands
    --     `w < 0` of the single wire a `Band.one` names
    --     (`Examples/DJ/PPMProof.dj_hAvoid_unguarded_is_unsat`), and an unguarded `hLower` is
    --     refuted by trace (one `J` cannot serve both an `n` whose compiled records fit and one
    --     whose do not).  The junk a compilation leaves is `Θ(n)` wires wide, so it CANNOT be a
    --     function of `dim` alone.  ★ The proof below has `hpre` in scope from `intro`, so the
    --     guard costs nothing.
    (J : (dim : Nat) → VarEnv → DensityMat dim → DensityMat dim)
    -- (0) ⚠ NO BINDER PREFIX.  `underBinders` introduces a `∀ j < e` and the junk argument would
    --     have to run under it.  Every block this interface is for (`10_DJ`, `20_Grover`,
    --     `30_MeasAdder`) has `binders = []`, so the restriction is a STATED hypothesis rather
    --     than a case swept under a `simp`.
    (hbind : b.binders = [])
    -- (1) the compiled channel IS the source's, up to `J`
    (hLower : ∀ (dim : Nat) (env : VarEnv), b.pre de fuel (ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp
          ∧ (src env).toBaseCom aenv dim env 0 = some Cs
          ∧ ∀ ρ, c_eval Cp ρ = J dim env (c_eval Cs ρ))
    -- (2) the `ensures` is a bare band writer
    (post : Assertion) (w : Writer)
    (hpost : b.ensures = some post) (hW : Assertion.asWriter post = some w)
    -- (3) ⚠⚠⚠ `J` IS INVISIBLE TO **THIS BLOCK'S** WRITER — not to every writer.
    --     The `∀ w` form was UNSATISFIABLE for any non-trivial `J`: a writer naming the junk wire
    --     demands `J` commute with a projector ON the wire `J` forgets, and
    --     `LoweringComposition.mixOn_not_resourceLocal_at_its_own_wire` refutes exactly that.
    --     Only `J = id` met the old hypothesis, i.e. the interface was vacuous for the cases it
    --     was built for.  The proof below uses it at one writer, which is what it now asks for.
    (hJ : ∀ (dim : Nat) (env : VarEnv), b.pre de fuel (ctxOfEnv dim env) →
        ResourceLocal (Writer.proj de fuel (ctxOfEnv dim env) dim w) (J dim env))
    -- (4) …and the SOURCE satisfies the block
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
  -- both triples read the SAME block, so they differ only in the command
  unfold specTriple at hs ⊢
  rw [hbind] at hs ⊢
  simp only [underBinders, hpost, hW] at hs ⊢
  cases hpreE : b.assumes with
  | none => rw [hpreE] at hs; exact absurd hs not_false
  | some pre =>
      -- ⚠ `cases hpreE` SUBSTITUTES IN THE GOAL ONLY — `hs` predates it and must be rewritten.
      rw [hpreE] at hs
      simp only [hW] at hs ⊢
      rw [hJeq]
      exact satisfiesWriter_junk de fuel _ dim w (J dim env) (hJ dim env hpre) _ hs

end FormalRV.QParamSpecPPM.Junk
