/-
  FormalRV.Examples.DJ.PPMProof
  ──────────────────────────────────
  **`DJ.qppm` AT THE PPM LAYER — GAP 2 CLOSED, GAP 1 MEASURED AND CORRECTLY STATED.**

  `DJ.prog` is the DJ that carries a spec (its Exercise sibling carries none — `ExDJResource`).

  ## ★★★★ GAP 2 — CLOSED, AT THE SOURCE

  The `requires` used to read `0 < n ∧ n + 1 ≤ dim ∧ a < 2^n`, which bounds the QUBIT band and
  reserves NOTHING for the record band `[n+1, 2n+1)` nor for the wires the COMPILER introduces.  At
  `n = 2, dim = 3` every conjunct held while the record wires were `3` and `4`, both outside the
  register — and an out-of-range wire makes `pad_u` zero, hence the channel zero, hence
  `P·0·Pᴴ = 0` **satisfies every writer**.  The row passed there for no reason at all
  (`WriterArmVacuity.lean` proves that chain).

  ★ `DJ.prog` now reads

      requires   0 < n  ∧  n + 1 + n ≤ dim  ∧  12*n + 8 ≤ dim  ∧  a < 2^n

  and §3 proves that **`djC_correct`'s three side conditions now FOLLOW from the file's own
  precondition** — `hn`, `hnd` and the `hfit` that `djC_row_is_satisfiable` used to supply by hand
  at one chosen point.  So §4's reduction no longer carries a fit hypothesis at all.

  ⚠ THE SECOND CONJUNCT IS THE RECORD BAND; THE THIRD IS THE COMPILER'S.  They are different bands
  and the second does not imply what the third is for: the PPM lowering introduces ancilla, outcome
  and parity wires this `.prog` never mentions (`9n+3 + 2 + 1` of them, measured off the compiled
  artifact), and if they fall outside `dim` the channel is zero again — the SAME vacuity one layer
  down.  `nparH` already carries this idiom (`base + 10*n + 2 ≤ dim`).

  ## ⚠⚠⚠ GAP 1 — TRUE, MEASURED, AND *NOT* WHAT THIS FILE PREVIOUSLY ASSUMED

  **THE PREVIOUS VERSION OF §4 TOOK `c_equiv Cp Cs` AS ITS HYPOTHESIS, AND THAT HYPOTHESIS IS
  UNSATISFIABLE.**  `c_equiv` is equality of the two channels on the WHOLE register, and the
  compiled program acts on wires the source never touches — measured on the shipped artifact: 214
  `anc[…]` and 281 `m[…]` mentions.  A reduction whose hypothesis cannot hold proves nothing; it is
  the `∃ c … = c • …` trap in the shape of a transport theorem.  Withdrawn.

  ★ WHAT IS ACTUALLY TRUE, and it is now checked at BUILD TIME rather than argued:
  `scripts/emitters/EmitNumericCases.lean` carries `dj1a1` and `dj1a0` — Deutsch–Jozsa's unitary core at
  `n = 1`, both secrets — and `scripts/validation/validate_ppm_numeric.py` confirms

      run(compiled, w) on |ψ⟩⊗|resources⟩  ==  scalar(w) · ( U_source|ψ⟩ ⊗ |sites(w)⟩ )

  on **64/64 outcome branches for each**.  So the DATA register does carry the source unitary; the
  branch dependence is a scalar; the resource wires end in a definite pattern.  ⚠ The readout is
  excluded from the case because the checker's reference is a flat UNITARY list — every gadget
  under test is in that prefix.

  ⇒ GAP 1 IS A PROOF GAP, NOT A CORRECTNESS GAP.  Closing it needs (a) the `quarterRot` gadget's
  CHANNEL identity at arbitrary wires — `QuarterRotGeneral` gives the four branches at every axis,
  but at the VECTOR level and for abstract `A`/`B`/`C`, so the concrete `P ⊗ Z_anc` relations and
  the lift to a density channel are still owed — and (b) a composition rule along the gadget chain.
  One gadget lowers to a `|Y+⟩` preparation, a CX parity ladder, a measurement, an unladder and two
  conditional frames — eight branches — and `DJ` has about a hundred of them.  ◻ OWED, and it is
  the central open problem of this lane, not an oversight in this file.
-/
import FormalRV.Examples.Primer.SpecTargets
import FormalRV.Examples.DJ.SpecTargets
import FormalRV.Examples.Grover.SpecTargets
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Semantics.WriterArmVacuity
import FormalRV.QParamSpecPPM.Semantics.ResourceLocal
import FormalRV.QParamSpecPPM.Semantics.LoweringComposition
import FormalRV.Examples.DJ.Proof
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.PPMProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpecPPM.Junk
-- ⚠ `djProgram` — the `DJ.qppm` `program` block — is parsed THERE, not here.
open FormalRV.Examples.DJ.SpecTargets
open FormalRV.Examples.DJ
open FormalRV.Examples.DJ.Spec
-- ★ `valN_var` — the `SExpr` value calculus `djC_correct`'s `hNc` is stated in.
open FormalRV.QParamSpec.BasisRail

/-! ## §1 THE TWO PARSES — the artifact's block, and the source's -/

-- ⚠ NOT `djF`: `DJ.prog` DECLARES `define djF(k, a, x)` and the constant would be shadowed
--   by the spec function of the same name.  A binding that silently resolves to something else is
--   the `.app => 0` failure one level up.
qppm_file_def djQppm from "FormalRV/Examples/DJ/DJ.qppm"

/-! ## §2 ★★★★ THE `.qppm` SPEC **IS** THE `.prog` SPEC, COLUMN BY COLUMN

⚠ `scripts/lean_checks/CheckQppmClauseTransfer.lean` checks this as TEXT.  Text agreement is necessary and not
sufficient — two texts can parse to different terms.  These are `rfl` against the two PARSES, so
they hold at the level the obligation is actually read, and they are what lets `djC_correct` be
cited for the `.qppm` row at all. -/

theorem dj_columns_transfer :
    djProgram.binders = djCReq.binders
  ∧ djProgram.requires = djCReq.requires
  ∧ djProgram.assumes = djCReq.assumes
  ∧ djProgram.ensures = djCReq.ensures :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★ AND THE `ensures` IS A BARE BAND WRITER — which is what puts this row on the arm
`WriterArmVacuity` shows is blind to an annihilating program. -/
theorem dj_ensures_is_a_writer :
    (djProgram.ensures.bind Assertion.asWriter).isSome = true := by decide

/-! ## §3 ★★★★★ GAP 2 CLOSED — `djC_correct`'s SIDE CONDITIONS NOW FOLLOW FROM THE FILE

⚠ THIS IS THE WHOLE POINT OF THE `.prog` EDIT.  `djC_correct` takes `hn`, `hnd` and `hfit` as
SEPARATE hypotheses, and `djC_row_is_satisfiable` supplied `hfit` BY HAND at `dim = 3, n = 1`.  A
`specSat`/`ppmSpecSat` quantifies over EVERY point the `requires` admits, so a side condition the
`requires` does not imply is a hole no amount of proving elsewhere fills. -/

/-- ★ THE `requires`, PINNED — so §3 is about the FILE and not about a restatement. -/
theorem dj_requires_pin :
    djCReq.requires
      = SProp'.and (.cmp .lt (.lit 0) (.var "n"))
          (SProp'.and (.cmp .le (((SExpr.var "n").add (.lit 1)).add (.var "n")) (.var "dim"))
            (SProp'.and (.cmp .le (((SExpr.lit 12).mul (.var "n")).add (.lit 8)) (.var "dim"))
              (.cmp .lt (.var "a") ((SExpr.lit 2).pow (.var "n"))))) := rfl

/-- ★★★★★ **EVERY SIDE CONDITION `djC_correct` NEEDS, FROM THE PARSED PRECONDITION.**

⚠ ONLY THE FIRST TWO CONJUNCTS ARE READ.  The third (`12*n + 8 ≤ dim`, the compiler's band) is not
needed by the `.prog`-side theorem and is deliberately dropped here — it is the PPM side's, and
claiming it were needed would overstate what this proof uses. -/
theorem dj_fit_from_requires (de : DefEnv) (F : Nat) (dim : Nat) (env : VarEnv)
    (h : djProgram.pre de F (ctxOfEnv dim env)) :
    0 < djN env ∧ djN env + 1 ≤ dim ∧ djN env + 1 + djN env ≤ dim := by
  unfold SpecBlock.pre at h
  rw [show djProgram.binders = [] from rfl] at h
  have h0 : SProp'.holds de F (ctxOfEnv dim env) djProgram.requires := h
  rw [show djProgram.requires = djCReq.requires from rfl, dj_requires_pin] at h0
  obtain ⟨hn, hrec, -⟩ := h0
  have hlk : (ctxOfEnv dim env).lookupVar "n" = ((djN env : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim env [] "n" (by decide)
  have hd : (ctxOfEnv dim env).lookupVar "dim" = ((dim : ℕ) : ℂ) := rfl
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlk, hd] at hn hrec
  -- ⚠ `toI_natCast` FIRES ON A SINGLE CAST; the left side here is a SUM of casts, so it is folded
  --   first.  ⚠⚠ AND `1` ARRIVES AS `((1 : ℕ) : ℂ)`, not the ℂ literal — `SExpr.evalF (.lit n)`
  --   casts, so a `norm_num` written against `(1 : ℂ)` matches nothing.
  rw [show ((djN env : ℕ) : ℂ) + ((1 : ℕ) : ℂ) + ((djN env : ℕ) : ℂ)
        = ((djN env + 1 + djN env : ℕ) : ℂ) by push_cast; ring] at hrec
  simp only [toI_natCast] at hn hrec
  omega

/-- ⚠⚠ **AND THE OLD BAD POINT IS NOW EXCLUDED.**  `n = 2, dim = 3` satisfied every conjunct of the
former `requires` and put the record wires outside the register; it fails the new one.  ★ Kept as a
theorem rather than as prose because a repair described in a comment is not checked. -/
theorem dj_old_bad_point_is_now_excluded : ¬ (2 + 1 + 2 ≤ 3) := by omega

/-! ## §4 ★★★★★★ THE REDUCTION — `ppmSpecSat` FROM **TWO LEAF-LOCAL** HYPOTHESES

★★ THE SHAPE IS THE CANONICAL ONE, and it is the same shape the `.prog` rail uses: the SOURCE
triple, plus a LOCAL fact about the compilation.  Nothing about Deutsch–Jozsa is re-derived here.

★ FOUR OF THE INTERFACE'S SIX HYPOTHESES ARE DISCHARGED BELOW, from the parsed artifact:

  | hypothesis | discharged by |
  |---|---|
  | `hbind`  — no binder prefix   | `rfl` against the parse |
  | `hpost`  — the `ensures` term | `rfl` against the parse |
  | `hW`     — it is a band WRITER| `rfl` against the parse |
  | `hSrc`   — the source triple  | §3 + `djC_correct`, at EVERY admitted point |

⚠⚠ WHAT REMAINS IS `J`, `hLower` AND `hJ`, AND THEY ARE LEAF-LOCAL BY CONSTRUCTION.  `hLower` says
the compiled channel is the source's followed by `J`; `hJ` says `J` commutes with the band
projector.  `Junk.mixOn` is the shape a rotation gadget actually leaves behind and
`Junk.mixOn_resourceLocal` discharges `hJ` for it, so neither is an abstraction nobody can meet.

⚠⚠⚠ AND `hLower` IS THE WHOLE OF GAP 1.  It is TRUE — `scripts/emitters/EmitNumericCases.lean`'s `dj1a1`
and `dj1a0` confirm it on 64/64 branches each — and it is not proved: supplying it needs the
`quarterRot` gadget's CHANNEL identity at arbitrary wires (`QuarterRotGeneral` is vector-level over
abstract `A`/`B`/`C`) and a composition rule along the chain.  ◻ OWED. -/

/-- The `ensures` assertion, pinned to the parse — so §4's `hpost` is about the FILE. -/
def djPost : Assertion :=
  { ket := .w (.tensor (.ketConst false (.range .q (.lit 0) (.var "n")))
                       (.ketMinus (.one .q (.var "n")))) }

/-- …and the band writer inside it. -/
def djW : Writer :=
  .tensor (.ketConst false (.range .q (.lit 0) (.var "n"))) (.ketMinus (.one .q (.var "n")))

theorem dj_post_pin : djProgram.ensures = some djPost := rfl
theorem dj_writer_pin : Assertion.asWriter djPost = some djW := rfl
theorem dj_binders_pin : djProgram.binders = [] := rfl

/-- ★★ **THE `.prog` TRIPLE AT EVERY POINT THE PRECONDITION ADMITS** — which is what §3 bought.
This is `djC_correct` with its three side conditions discharged FROM THE FILE, so the reduction
below cites it instead of re-deriving Deutsch–Jozsa.

⚠ IT IS ABOUT THE SOURCE COMMAND, NOT THE COMPILED ONE.  Bridging the two is GAP 1. -/
theorem dj_source_triple_at_every_admitted_point
    (de : DefEnv) (F : Nat) (dim : Nat) (env : VarEnv)
    (hpre : djProgram.pre de F (ctxOfEnv dim env))
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0 = some C) :
    specTriple djProgram de F (ctxOfEnv dim env) dim C := by
  obtain ⟨hn, hnd, hfit⟩ := dj_fit_from_requires de F dim env hpre
  refine specTriple_congr_fields dj_columns_transfer.1.symm
    dj_columns_transfer.2.2.1.symm dj_columns_transfer.2.2.2.symm ?_
  exact djC_correct de F (ctxOfEnv dim env) dim env hn hnd hfit
    (valN_var _ _ _ _ _ (ctxOfEnv_lookupVar dim env [] "n" (by decide))) C hC

/-- ★★★★★★ **`DJ.qppm` SATISFIES ITS PARSED SPEC, GIVEN ONE LEAF-LOCAL COMPILATION FACT.**

Read: exhibit a junk channel `J` that the band projector cannot see, show the compiled program is
the source program followed by `J`, and the `.qppm` obligation follows — with the precondition, the
column transfer, the three side conditions and the whole of Deutsch–Jozsa already discharged.

⚠ THE SOURCE IS `elabAt … env djProgC`, i.e. the `.prog` program with its gadget call INLINED —
`Circ.toBaseCom` refuses a `.call`, and the inlining depends on the environment, which is why the
interface takes `src : VarEnv → Circ` rather than a fixed circuit. -/
theorem dj_ppmSpecSat_of_junk
    (de : DefEnv) (F : Nat) (ifuel : Nat) (ancBase mBase measAnc : GExpr)
    (J : (dim : Nat) → VarEnv → DensityMat dim → DensityMat dim)
    (hLower : ∀ (dim : Nat) (env : VarEnv), djProgram.pre de F (ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          ppmDenote djQppm.gadgets ifuel [] dim ancBase mBase measAnc env djQppm.prog = some Cp
          ∧ (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0 = some Cs
          ∧ LowersUpToJunk Cp Cs (J dim env))
    -- ⚠ AT `djW`, THE BLOCK'S OWN WRITER — the `∀ w` form is refuted for every non-trivial `J`
    --   (`mixOn_not_resourceLocal_at_its_own_wire`) — and AT AN ADMITTED POINT, because the
    --   unguarded form is refuted too (`dj_hAvoid_unguarded_is_unsat`).
    (hJ : ∀ (dim : Nat) (env : VarEnv), djProgram.pre de F (ctxOfEnv dim env) →
        ResourceLocal (Writer.proj de F (ctxOfEnv dim env) dim djW) (J dim env)) :
    ppmSpecSat djProgram de F djQppm.gadgets ifuel [] ancBase mBase measAnc djQppm.prog :=
  ppmSpecSat_of_resourceLocal (src := fun env => FormalRV.QParam.elabAt djGadgets [] 64 env djProgC)
    J dj_binders_pin hLower djPost djW dj_post_pin dj_writer_pin hJ
    (fun dim env hpre Cs hCs => dj_source_triple_at_every_admitted_point de F dim env hpre Cs hCs)


/-! ## §5 ★★★★★ THE `.prog` EDIT AND THE SPINE'S SIDE CONDITION ARE THE SAME NUMBER

⚠ §3 read the FIRST TWO conjuncts of the `requires` and deliberately dropped the third
(`12*n + 8 ≤ dim`, the COMPILER's band) as "not needed by the `.prog`-side theorem".  That was
correct then and it is incomplete now: `LoweringComposition`'s one arithmetic side condition is
`A < dim` at every junk wire `A`, and the third conjunct is precisely what supplies it.  Without
this section the conjunct would be an unexplained number in a file nothing reads.

★ THE POINT IS THAT GAP 1's REMAINING OBLIGATION IS NOW **LEAF-SHAPED AND ARITHMETIC-FREE.**
`junkCommutesWith_mixOnList`/`junkCommutesWith_dephaseOn` ask for `A < dim ∧ ComFresh A Cs`;
`dj_junk_wire_in_range` discharges the first from the parsed file, and the second is free because
the SOURCE program never mentions an ancilla or record wire at all. -/

/-- ★★★★ **THE COMPILER'S BAND, FROM THE PARSED `requires`.**  ⚠ Same shape as
`dj_fit_from_requires`, reading the THIRD conjunct instead of the first two. -/
theorem dj_compiler_band_from_requires (de : DefEnv) (F : Nat) (dim : Nat) (env : VarEnv)
    (h : djProgram.pre de F (ctxOfEnv dim env)) :
    12 * djN env + 8 ≤ dim := by
  unfold SpecBlock.pre at h
  rw [show djProgram.binders = [] from rfl] at h
  have h0 : SProp'.holds de F (ctxOfEnv dim env) djProgram.requires := h
  rw [show djProgram.requires = djCReq.requires from rfl, dj_requires_pin] at h0
  obtain ⟨-, -, hcomp, -⟩ := h0
  have hlk : (ctxOfEnv dim env).lookupVar "n" = ((djN env : ℕ) : ℂ) :=
    ctxOfEnv_lookupVar dim env [] "n" (by decide)
  have hd : (ctxOfEnv dim env).lookupVar "dim" = ((dim : ℕ) : ℂ) := rfl
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF, hlk, hd] at hcomp
  rw [show ((12 : ℕ) : ℂ) * ((djN env : ℕ) : ℂ) + ((8 : ℕ) : ℂ)
        = ((12 * djN env + 8 : ℕ) : ℂ) by push_cast; ring] at hcomp
  simp only [toI_natCast] at hcomp
  omega

/-- ★★★★★ **EVERY WIRE IN THE COMPILER'S BAND IS INSIDE THE REGISTER** — the spine's `A < dim`,
discharged from the file for any junk wire the lowering can allocate.

⚠ THIS IS THE ANTI-VACUITY FOR THE `.prog` EDIT.  Before it, `DJ.prog`'s `requires` admitted
`n = 2, dim = 3`, the record wires fell outside the register, the channel was ZERO and the row
passed for no reason (`WriterArmVacuity`).  Now the same conjunct is what makes the junk channels
non-degenerate: `dephaseOn_ne_id` needs exactly this `A < dim`. -/
theorem dj_junk_wire_in_range (de : DefEnv) (F : Nat) (dim : Nat) (env : VarEnv)
    (hpre : djProgram.pre de F (ctxOfEnv dim env))
    (A : Nat) (hA : A < 12 * djN env + 8) : A < dim :=
  Nat.lt_of_lt_of_le hA (dj_compiler_band_from_requires de F dim env hpre)

/-- ★★★★★★ **WHAT IS LEFT OF GAP 1, AS A THEOREM RATHER THAN A COMMENT.**

Read: given the per-gadget leaves — each compiled fragment lowering its source fragment up to junk
on the compiler's band — the sequence rule assembles them, and §4 turns that into `ppmSpecSat`.
This states the assembly step at DJ's own numbers, so the remaining work is visibly a LEAF
obligation and not a program-sized one.

⚠ IT ASSUMES THE LEAVES.  `h₁`/`h₂` are exactly what `QuarterRotChannel` would have to be lifted
to, and they are not proved here or anywhere. -/
theorem dj_hLower_assembles (de : DefEnv) (F : Nat) (dim : Nat) (env : VarEnv)
    (hpre : djProgram.pre de F (ctxOfEnv dim env))
    (As : List Nat) (hAs : ∀ A ∈ As, A < 12 * djN env + 8)
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LowersUpToJunk Cp₁ Cs₁ (mixOnList dim As))
    (h₂ : LowersUpToJunk Cp₂ Cs₂ J₂)
    (hfresh : ∀ A ∈ As, ComFresh A Cs₂) :
    LowersUpToJunk (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ mixOnList dim As) :=
  lowersUpToJunk_useq_mixOnList h₁ h₂
    (fun A hA => ⟨dj_junk_wire_in_range de F dim env hpre A (hAs A hA), hfresh A hA⟩)


/-! ## §6 ★★★★★★ AND THE OBLIGATION IS DOWN TO **ONE** HYPOTHESIS

§4 left three unknowns — `J`, `hLower`, `hJ`.  `LoweringComposition` §7–§8 removes two of them, and
not by assuming anything: the junk a lowering leaves is a compiled FRAGMENT, its channel `c_eval Jc`
is therefore available for free, and `resourceLocal_writerProj_c_eval` proves that channel invisible
to the block's own band projector from a WIRE COUNT.

⇒ what a caller now supplies is `hLower` and a statement that the fragment avoids the `ensures`
band.  ⚠ `hLower` is still GAP 1 and still unproved; what has gone is everything around it. -/

/-- ★★★★★★ **`DJ.qppm` SATISFIES ITS PARSED SPEC, GIVEN ONE COMPILATION FACT.**

Read: exhibit the junk FRAGMENT the lowering leaves — a `BaseCom`, not an abstract channel — show
it avoids every wire the `ensures` names, and show the compiled program is the source followed by
it.  Everything else is discharged: the parse, the four-column transfer, the precondition, the
three side conditions, and the whole of Deutsch–Jozsa.

⚠ THE JUNK IS `c_eval (Jc dim)`, THE FRAGMENT'S OWN CHANNEL.  That is what makes `hJ` disappear
rather than move: there is no `J` to invent and no resource-locality to assume. -/
theorem dj_ppmSpecSat_of_junk_fragment
    (de : DefEnv) (F : Nat) (ifuel : Nat) (ancBase mBase measAnc : GExpr)
    (Jc : (dim : Nat) → VarEnv → BaseCom dim)
    (hAvoid : ∀ (dim : Nat) (env : VarEnv), djProgram.pre de F (ctxOfEnv dim env) →
        WriterAvoids de F (ctxOfEnv dim env) (Jc dim env) djW)
    (hLower : ∀ (dim : Nat) (env : VarEnv), djProgram.pre de F (ctxOfEnv dim env) →
        ∃ Cp Cs : BaseCom dim,
          ppmDenote djQppm.gadgets ifuel [] dim ancBase mBase measAnc env djQppm.prog = some Cp
          ∧ (FormalRV.QParam.elabAt djGadgets [] 64 env djProgC).toBaseCom [] dim env 0 = some Cs
          ∧ LowersUpToJunk Cp Cs (c_eval (Jc dim env))) :
    ppmSpecSat djProgram de F djQppm.gadgets ifuel [] ancBase mBase measAnc djQppm.prog :=
  dj_ppmSpecSat_of_junk de F ifuel ancBase mBase measAnc
    (fun dim env => c_eval (Jc dim env)) hLower
    (fun dim env hpre =>
      resourceLocal_writerProj_c_eval de F _ djW (Jc dim env) (hAvoid dim env hpre))

/-- ⚠⚠⚠ ★★★★★★ **WHY BOTH HYPOTHESES ARE GUARDED: THE UNGUARDED `hAvoid` IS UNSATISFIABLE, SO
THE ROW WAS VACUOUS UNTIL 2026-09-03.**

Until then this theorem asked for `∀ (dim : Nat) (c : Ctx), WriterAvoids de F c (Jc dim) djW` —
`dim` and `c` both free, no `pre` guard.  `djW`'s right component is `.ketMinus (.one .q n)`, and
`Band.one`'s wire list is a SINGLETON at every context (`QParamAst.lean:90`), never empty; the
`.ketMinus` arm of `WriterAvoids` demands `w < dim` of each of its members
(`LoweringComposition.lean:767`).  At `dim = 0` that is `w < 0`.  So the hypothesis was FALSE for
EVERY `Jc`, and `dj_ppmSpecSat_of_junk_fragment` proved `False → ppmSpecSat djProgram …`.

★ This theorem is kept, stated about the SHAPE rather than about the old signature, because it is
what stops the guard from being dropped again.  ⚠ The unguarded `hLower` was false too, and for an
independent reason: `Jc` fixed before `env` means ONE junk fragment must serve every `n` at a given
`dim`, while the compiled residue is `Θ(n)` wires wide — at an `n` whose records overflow `dim` the
compiled channel is `0` (`WriterArmVacuity.meas_out_of_range_is_zero`) and at `n = 0` it is
trace-preserving.  That is why `Jc` is now indexed by `env`. -/
theorem dj_hAvoid_unguarded_is_unsat (de : DefEnv) (F : Nat) (Jc : (dim : Nat) → BaseCom dim) :
    ¬ (∀ (dim : Nat) (c : Ctx), WriterAvoids de F c (Jc dim) djW) := by
  intro h
  have hr := (h 0 {}).2
  have hw := hr ((0 : Nat) + toN (SExpr.evalF de F ({} : Ctx) (SExpr.var "n")))
    (by simp [Band.wires])
  exact Nat.not_lt_zero _ hw.1

/-- ★★★★ **AND `hAvoid` IS ARITHMETIC THE FILE ALREADY PAYS FOR.**  `djW` names the qubit band
`q[0, n)` and `q[n]`; a junk fragment lives at `12*n + 8 > w` — wires the third `requires` conjunct
reserves.  ⚠ This states the SHAPE of that discharge, at one band, so the connection is checked
rather than described: given the fragment avoids each named wire, `WriterAvoids` holds. -/
theorem dj_writerAvoids_of_wires (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (Jc : BaseCom dim)
    (hl : ∀ w ∈ (Band.range .q (.lit 0) (.var "n")).wires de F c, w < dim ∧ ComFresh w Jc)
    (hr : ∀ w ∈ (Band.one .q (.var "n")).wires de F c, w < dim ∧ ComFresh w Jc) :
    WriterAvoids de F c Jc djW :=
  ⟨hl, hr⟩

/-! ### §6b ★★★★★ AND THE GUARDED `hAvoid` IS DISCHARGEABLE — SO THE GUARD IS NOT A NEW VACUITY

⚠ Tightening a hypothesis is only half a fix: a guard that nothing can satisfy leaves the theorem
`False → …` exactly as before.  These three close that: the two bands `djW` names evaluate to
`[0, n)` and `[n]` at `ctxOfEnv`, the `requires`' second conjunct (`n + 1 ≤ dim`,
`dj_fit_from_requires`) puts both inside the register, and what is left of `WriterAvoids` is
FRESHNESS ALONE — a property of the junk fragment, with no `dim` arithmetic in it.  A fragment
living above the data band therefore satisfies `hAvoid` at every admitted point. -/

/-- the two bands `djW` names, evaluated at `ctxOfEnv`. -/
theorem djW_left_wires (de : DefEnv) (F dim : Nat) (env : VarEnv) :
    (Band.range .q (.lit 0) (.var "n")).wires de F (ctxOfEnv dim env)
      = List.range (Spec.djN env) := by
  have hn : SExpr.evalF de F (ctxOfEnv dim env) (SExpr.var "n") = ((Spec.djN env : ℕ) : ℂ) :=
    valN_var _ _ _ _ _ (ctxOfEnv_lookupVar dim env [] "n" (by decide))
  have h0 : SExpr.evalF de F (ctxOfEnv dim env) (SExpr.lit 0) = ((0 : ℕ) : ℂ) := by
    simp [SExpr.evalF]
  have hz : toN (0 : ℂ) = 0 := by simp [toN, toI]
  simp [Band.wires, hn, h0, toN_cast, hz]

theorem djW_right_wires (de : DefEnv) (F dim : Nat) (env : VarEnv) :
    (Band.one .q (.var "n")).wires de F (ctxOfEnv dim env) = [0 + Spec.djN env] := by
  have hn : SExpr.evalF de F (ctxOfEnv dim env) (SExpr.var "n") = ((Spec.djN env : ℕ) : ℂ) :=
    valN_var _ _ _ _ _ (ctxOfEnv_lookupVar dim env [] "n" (by decide))
  simp [Band.wires, hn, toN_cast]

/-- ★★★★★ **THE GUARDED `hAvoid` IS DISCHARGEABLE** — by freshness on the data band alone. -/
theorem dj_hAvoid_of_fresh_on_band (de : DefEnv) (F : Nat)
    (Jc : (dim : Nat) → VarEnv → BaseCom dim)
    (hfresh : ∀ (dim : Nat) (env : VarEnv) (w : Nat), w ≤ Spec.djN env → ComFresh w (Jc dim env)) :
    ∀ (dim : Nat) (env : VarEnv), djProgram.pre de F (ctxOfEnv dim env) →
      WriterAvoids de F (ctxOfEnv dim env) (Jc dim env) djW := by
  intro dim env hpre
  obtain ⟨hn, hfit1, -⟩ := dj_fit_from_requires de F dim env hpre
  refine ⟨?_, ?_⟩
  · show ∀ w ∈ (Band.range .q (.lit 0) (.var "n")).wires de F (ctxOfEnv dim env),
      w < dim ∧ ComFresh w (Jc dim env)
    rw [djW_left_wires]
    intro w hw
    simp only [List.mem_range] at hw
    exact ⟨by omega, hfresh dim env _ (by omega)⟩
  · show ∀ w ∈ (Band.one .q (.var "n")).wires de F (ctxOfEnv dim env),
      w < dim ∧ ComFresh w (Jc dim env)
    rw [djW_right_wires]
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨by omega, hfresh dim env _ (by omega)⟩

end FormalRV.Examples.DJ.PPMProof

-- reparse-2026-09-01c — `DJ.prog`'s `requires` gained the record and compiler bands.
