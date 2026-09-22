/-
  FormalRV.QParamSpecPPM.Obligation
  ─────────────────────────────────
  **`PPM PROGRAM ⊨ SPEC` — the proposition a `.qppm`'s `assumes`/`ensures` names.**

  `SpecParse.lean` turns the artifact's clause TEXT into the `SpecBlock` that
  `QParamMeaning.specTriple` consumes.  This file says what that block is a claim ABOUT: the PPM
  program's own denotation.

  ## ★★★ THERE IS EXACTLY ONE LOWERING INTO `BaseCom`, AND THIS ROUTES INTO IT

  ```
   .prog ──parse──▸ Circ ─────────────────Circ.toBaseCom──────────────▸ BaseCom
     │               │                                                     ▲
     │               └─toQParamPPMAST;compileGates;synthesise;injectT─▸ QParamPPMAST ─┘
     │                                                            toCircFresh
     └── SpecBlock ──specTriple──▸ the .prog obligation ──TRANSPORT──▸ the .qppm one
  ```

  ⚠ NOT A SECOND SEMANTICS.  A previous `toBaseComP` mirrored `toBaseCom` arm for arm and was
  deleted (`c33d42e5`) because a mirror agrees with its original by construction.  `toCircFresh`'s
  arms are each either a LEAF INTERPRETATION — the physics, every one validated numerically before
  the Lean was written — or a structure-preserving passthrough.

  ★ AND THE COMPOSITE IS NOT THE IDENTITY, WHICH IS WHAT GIVES THE OBLIGATION CONTENT.
  `toQParamPPMAST;compileGates;injectT` turns an `H` into a measurement gadget against a `|Y+⟩` ancilla;
  `toCircFresh` sends THAT to measurements and conditional Paulis, not back to `H`.

  ## ★★ `toCircFresh`, NEVER PLAIN `toCirc`

  `toCircFresh` allocates the `m` slots — a distinct slot per site, a distinct block per loop trip.
  `Circ.toBaseCom` writes a record as an **XOR into a slot presumed `|0⟩`**, so under plain
  `toCirc` a program writing `m[0]` twice yields a circuit whose second `when m[0]` reads the XOR of
  both outcomes.  Measured before the fix: 1428 `m` writes into 30 slots; after, 1118 into 1118.

  ## ⚠⚠ WHAT THIS OBLIGATION DOES **NOT** COVER — say it here, not in a summary

  * **RESOURCE.**  `SpecBlock.resource` is EMPTY on this rail by construction (`SpecParse` §1: the
    `.qppm` resource vocabulary is `meas`/`frame`/`magicT`/`synthEps`/`bound`, which `ResKey` does
    not have), so `QParamMeaning.specCostOK` over one of these blocks is VACUOUSLY TRUE and is
    deliberately not conjoined below.  The resource column is `Spec.specPPMCostOK`'s job.
    ⚠ And `specPPMCostOK` has its own two known defects — it compares a CEILING with `==`, and
    ground `magicT` is structurally `0`.  Neither is repaired here.
  * **`outcomes`.**  `specTriple` reads `assumes`/`ensures` only; the Born read-off is a separate
    column that exists (`FormalRV.Examples.DJ.djC_outcomes`) but is not folded into `specTriple` on either rail.
    So DJ's `Pr[ c[0,n) = a ] = 1` is PARSED and CARRIED here, and it is not CLAIMED.
  * **GLOBAL PHASE.**  `specTriple` cannot see one — that is why the phase drivers demand an
    eigenvector equation instead.
  * **THE `within` BOUND.**  Cut and kept by `SpecParse.semanticLines`, and presently denoting `0`
    because `GExpr` is ℕ-valued.  The approximate units are therefore not targets.
-/
import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpec.QParamMeaning
import FormalRV.QParamPPM.ToCirc

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Obligation

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc

/-! ## §1 THE DENOTATION OF A PPM PROGRAM -/

/-- ★★ **THE ONE ARROW FROM A PPM PROGRAM TO `BaseCom`.**  Inline the gadget calls, translate the
leaves with slot allocation, then the repo's single lowering.

⚠ `Option`-valued, and the `none` cases are REAL: `toCircFresh` refuses `rot`, `ppmRot`, `frameC`,
`prepMagic .cczState` and `call`.  Census over all 227 corpus units: `rot 0`, `frameC 0`,
`cczState 0`, **`ppmRot 13`**, `call 316` (structural — `inlineCalls` resolves those).
★ `ppmRot` must STAY refused: a symbolic-depth rotation has no exact Clifford+T form, so any circuit
for it would be fabricated.  An obligation about a program containing one is unstatable, not hard —
and `ppmSpecSat` below is FALSE for such a program rather than vacuously true, because it demands
the lowering SUCCEED. -/
noncomputable def ppmDenote (genv : PPMGadgetEnv) (ifuel : Nat) (aenv : ArrEnv) (dim : Nat)
    (ancBase mBase measAnc : GExpr) (env : VarEnv) (p : QParamPPMAST) : Option (BaseCom dim) :=
  (toCircFreshInlined genv ifuel ancBase mBase measAnc p).bind
    (fun c => c.toBaseCom aenv dim env 0)

/-! ## §2 ★★★★ THE OBLIGATION -/

/-- ★★★★★ **THE PARAMETER POINT — ONE, DERIVED FROM THE CIRCUIT'S OWN ENVIRONMENT.**

⚠⚠⚠ **THIS FIXES A DEFECT THAT MADE `ppmSpecSat` UNPROVABLE FOR EVERY PARAMETRIC PROGRAM.**  The
previous shape quantified the two environments INDEPENDENTLY:

    ∀ dim (e : List (String × ℂ)), b.pre … {vars := ("dim",dim) :: e} →
      ∀ (env : VarEnv), ∃ C, ppmDenote … env p = some C ∧ specTriple b … {vars := … e} dim C

`env` (ℕ-valued) builds the CIRCUIT; `e` (ℂ-valued) reads the SPEC; nothing tied them.  So the
obligation demanded the triple even when `env` says `n = 5` and `e` says `n = 3` — at which point
the loop's trip count and the band's width disagree and the triple is FALSE.

★★ IT WAS INVISIBLE ON THE ONLY UNITS THAT HAD BEEN CLOSED.  `90_Pauli`'s program is
`frame X q[0]` and `91_PauliSeq`'s is `frame X q[0]; frame X q[1]` — LITERAL wires, so `ppmDenote`
does not depend on `env` at all and the free quantifier was harmless.  Every one of the twelve real
`PPM/Examples` artifacts IS parametric, so all of them were unprovable and nothing said so.

⇒ the spec now reads the SAME point the circuit is built at.  ⚠ A name the spec mentions and the
environment does not still evaluates to `0`, exactly as before — this weld fixes the AGREEMENT of
the two environments, not the totality of either. -/
def ctxOfEnv (dim : Nat) (env : VarEnv) : Ctx :=
  { vars := ("dim", ((dim : ℕ) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : ℕ) : ℂ))) }

/-- ★★★ **THE WELD, USABLE.**  A name the CIRCUIT reads out of `env` and the SPEC reads out of
`ctxOfEnv dim env` are the same number.  This is the lemma every parametric row needs, and it is
what the old shape could not have had.

⚠ `s ≠ "dim"` because `ctxOfEnv` puts the width FIRST: a program parameter actually called `dim`
would be shadowed by it.  ★ `Ctx.lookupVar` and `GExpr.eval`'s `.var` arm are the SAME `find?` with
the same predicate, so past the head the two walks coincide step for step. -/
theorem ctxOfEnv_lookupVar (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (s : String)
    (hs : ¬ ("dim" = s)) :
    (ctxOfEnv dim env).lookupVar s = (((GExpr.var s).eval env aenv : ℕ) : ℂ) := by
  -- ⚠ the head test is a `BEq` MATCH, not an `if`, so it needs the `== = false` form to reduce.
  have hd : (("dim" : String) == s) = false := by simpa using hs
  simp only [ctxOfEnv, Ctx.lookupVar, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?_cons, hd]
  induction env with
  | nil => simp
  | cons p ps ih =>
      by_cases h : (p.1 == s) = true
      · simp [List.find?_cons, h]
      · simp only [List.find?_cons, h, Bool.false_eq_true, if_false]
        simpa [h] using ih

/-- ★★★★ **PPM PROGRAM ⊨ SPEC.**

Read: at every `dim` and every environment the parsed `requires` admits, the PPM program LOWERS,
and its channel takes the parsed `assumes` to the parsed `ensures`.

★ THE SHAPE IS `QParamMeaning.specSat`'s, deliberately — same `∀ dim, ∀ e, pre → ∀ env, ∃ C`
skeleton, same `specTriple` on the nose.  Only the arrow differs (`ppmDenote` for
`elabAt … |>.toBaseCom`), which is exactly what makes the transport in §3 a statement about the
COMPILATION and not about two unrelated propositions.

⚠ THE `∃ C` IS NOT A LOOPHOLE HERE, BUT IT IS THE PLACE ONE WOULD LIVE.  `C` is pinned by an
EQUATION to `ppmDenote …`, not merely asserted to exist, so it cannot be witnessed by a convenient
circuit.  Compare the standing trap: a bare `∃ c` statement is satisfied by `c = 0`.

⚠⚠ AND IT IS STILL CONDITIONAL ON `b.pre` BEING SATISFIABLE.  An unsatisfiable `requires` makes
this true and empty.  `ppmSpecSat_nonvacuous` below is the companion obligation, and no unit should
be reported as proved without it. -/
noncomputable def ppmSpecSat (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (genv : PPMGadgetEnv) (ifuel : Nat) (aenv : ArrEnv)
    (ancBase mBase measAnc : GExpr) (p : QParamPPMAST) : Prop :=
  ∀ (dim : Nat) (env : VarEnv),
    b.pre de fuel (ctxOfEnv dim env) →
      ∃ C : BaseCom dim,
        ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some C
        ∧ specTriple b de fuel (ctxOfEnv dim env) dim C

/-- ★★ **THE COMPANION THAT KEEPS `ppmSpecSat` FROM BEING FREE.**

⚠ AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE.  This corpus has shipped that defect before —
a `∀ k` cell hypothesis that no `k` satisfied, and a `requires` whose bound names were free and so
read as `0 = 0`.  A unit is only proved when BOTH this and `ppmSpecSat` are.

Read: there is at least one `dim` and one environment the precondition admits. -/
-- ⚠ AT `ctxOfEnv` TOO, for the same reason `ppmSpecSat` is: a witness at some FREE `e` would not
--   show the obligation is inhabited, because the obligation only ever visits points a real
--   environment produces.
def ppmSpecSat_nonvacuous (b : SpecBlock) (de : DefEnv) (fuel : Nat) : Prop :=
  ∃ (dim : Nat) (env : VarEnv), b.pre de fuel (ctxOfEnv dim env)

/-! ## §3 THE TRANSPORT, STATED

★ The `.prog` obligation and the `.qppm` obligation differ in ONE place — the arrow into `Circ`.
So the whole transport is the agreement of two circuits under `Circ.toBaseCom`, and it factors:

| piece | status |
|---|---|
| (a) the DICTIONARY — the product of the symbolic rotations IS the gate | ✅ `gateRots_denote_applyNat`; `CheckGateDictionaryBridge` |
| (b1) the CORRECTION ALGEBRA — two independent `when`s = the parity `.correct` | ✅ `QuarterRotAlgebra.lean`, axiom-clean |
| (b2) the CHANNEL IDENTITY — the 4-branch gadget IS `exp(∓iπP/4)` | ✅ at the `Z` and `X` axes; ⚠ the MULTI-FACTOR axis (`Z⊗X`, i.e. every `CX`) is numeric-only |
| (c) COMPOSITION along the gadget chain | ⚠ open |

⚠⚠ SO A UNIT WHOSE ROTATIONS ARE MULTI-FACTOR — anything containing a `CX` — IS BLOCKED ON (b2),
not on this file.  `01_primer`'s `probe` and `kickbackCX` are exactly that case. -/

/-- **THE TRANSPORT OBLIGATION, AS A PROPOSITION.**  If the PPM program's denotation agrees with
the source circuit's, the `.prog` triple carries to the `.qppm` one — for the SAME parsed block.

★ Stated as a hypothesis rather than proved here on purpose: it is the (a)+(b1)+(b2)+(c) theorem
above, and writing it down separates "the obligation exists and is the right shape" from "the
obligation is discharged".  Conflating those two is how this lane has three times reported reach as
correctness. -/
theorem ppmSpecSat_of_denote_eq
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : QParamPPMAST}
    {src : Circ}
    -- the two lowerings agree, at every dimension and environment
    (hAgree : ∀ (dim : Nat) (env : VarEnv),
        ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p
          = src.toBaseCom aenv dim env 0)
    -- and the SOURCE circuit satisfies the block
    (hSrc : ∀ (dim : Nat) (env : VarEnv),
        b.pre de fuel (ctxOfEnv dim env) →
          ∃ C : BaseCom dim,
            src.toBaseCom aenv dim env 0 = some C
            ∧ specTriple b de fuel (ctxOfEnv dim env) dim C) :
    ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨C, hC, hspec⟩ := hSrc dim env hpre
  exact ⟨C, by rw [hAgree dim env]; exact hC, hspec⟩

/-! ## §3b ★★★★★ THE SAME TRANSPORT, AT **CHANNEL** EQUALITY — and it is the one that applies

⚠⚠ **`ppmSpecSat_of_denote_eq` DEMANDS `ppmDenote … = src.toBaseCom …`, AND THAT IS FALSE OF EVERY
UNIT IN THIS CORPUS — INCLUDING THE ONES IT WAS WRITTEN FOR.**  The compiler does not emit the
source term back: `X(0)` compiles to `frame X q[0]`, which `toCircFresh` lowers to
`Circ.seq Circ.skip (Circ.X (add (lit 0) (lit 0)))` — a `skip` from `frameCirc`'s `foldl` seed and
a placement offset, neither of them in the source.  `toBaseCom` then gives
`Com.useq Com.cskip (embedU (X 0))`, which is not the syntactic term `embedU (X 0)`.

★ AND IT DOES NOT NEED TO BE.  `specTriple` reads `C` in exactly one place — `c_eval C ρin` — so
what the transport actually requires is that the two commands are the SAME CHANNEL.  That relation
is the repo's own `c_equiv` (`Core/DensitySem.lean`), with `c_useq_congr`, `c_cskip_useq` and
`c_meas_congr` already proved about it; no new machinery.

⚠ IT IS A WEAKENING OF THE HYPOTHESIS, NOT OF THE CONCLUSION.  `ppmSpecSat` is unchanged — the same
proposition, about the same `ppmDenote`.  What changes is that a proof may now discharge it by
exhibiting a channel-equal command rather than a syntactically equal one. -/

/-- ★★★ **`specTriple` SEES THE COMMAND ONLY THROUGH ITS CHANNEL.**

The one lemma the channel-level transport needs, and the reason it is sound: `C` occurs in
`specTriple` exactly once, inside `c_eval C ρin`, so two commands with the same `c_eval` satisfy
the same blocks. -/
theorem specTriple_congr_cEquiv {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {Cp Cs : BaseCom dim} (h : BaseCom.c_equiv Cp Cs) :
    specTriple b de fuel c dim Cp → specTriple b de fuel c dim Cs := by
  unfold specTriple
  unfold BaseCom.c_equiv at h
  intro hs
  simpa [h] using hs

/-- ★★ **`specTriple` READS ONLY THREE COLUMNS.**  Two blocks agreeing on `binders`, `assumes` and
`ensures` state the same triple — even when the blocks themselves are not equal.

⚠ THEY ARE NOT EQUAL, AND THAT IS NOT A DEFECT.  A `.qppm` block and its `.prog` block differ in
`resource` by construction: `SpecParse` §1 drops the PPM resource line because its vocabulary is not
`ResKey`'s.  Without this lemma a `.prog`-side row could not be cited for the `.qppm` obligation at
all, and the two would have to be proved twice — the duplication this repo forbids. -/
theorem specTriple_congr_fields {b b' : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {C : BaseCom dim} (hb : b.binders = b'.binders) (ha : b.assumes = b'.assumes)
    (he : b.ensures = b'.ensures) :
    specTriple b de fuel c dim C → specTriple b' de fuel c dim C := by
  unfold specTriple
  rw [hb, ha, he]
  exact id

/-- ★ …and the same for the PRECONDITION, which reads `binders` and `requires`. -/
theorem pre_congr_fields {b b' : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    (hb : b.binders = b'.binders) (hr : b.requires = b'.requires) :
    b.pre de fuel c → b'.pre de fuel c := by
  unfold SpecBlock.pre
  rw [hb, hr]
  exact id

/-- ★★★★★ **THE TRANSPORT THAT THE SMALL LADDER ACTUALLY USES.**

Read: at every point the `requires` admits, the PPM program LOWERS, and what it lowers to is the
same channel as some command already known to satisfy the block.

★ THE `∃ Cs` IS NOT A LOOPHOLE.  `Cs` must satisfy `specTriple`, which is the whole obligation —
so a convenient witness buys nothing.  What the existential buys is that the caller may name the
command its `.prog`-side theorem is stated about, instead of having to make the compiler emit it. -/
theorem ppmSpecSat_of_denote_cEquiv
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : QParamPPMAST}
    (h : ∀ (dim : Nat) (env : VarEnv),
        b.pre de fuel (ctxOfEnv dim env) →
          ∃ Cp Cs : BaseCom dim,
            ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = some Cp
            ∧ BaseCom.c_equiv Cp Cs
            ∧ specTriple b de fuel (ctxOfEnv dim env) dim Cs) :
    ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨Cp, Cs, hCp, hEq, hspec⟩ := h dim env hpre
  exact ⟨Cp, hCp, specTriple_congr_cEquiv (BaseCom.c_equiv_sym hEq) hspec⟩

/-! ## §4 ⚠ THE ANTI-VACUITY CONTROLS

A transport theorem that held of ANY two programs would be worthless.  These pin that `ppmSpecSat`
is a real constraint: it is FALSE when the lowering fails, and it does not follow from nothing. -/

/-- ★ **A PROGRAM THAT DOES NOT LOWER DOES NOT SATISFY ANY SPEC** — the obligation demands the
lowering succeed, so a refused leaf makes it FALSE, not vacuously true.  This is the property that
keeps `ppmRot`'s 13 corpus sites from silently counting as proved. -/
theorem ppmSpecSat_false_of_denote_none
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {genv : PPMGadgetEnv} {ifuel : Nat}
    {aenv : ArrEnv} {ancBase mBase measAnc : GExpr} {p : QParamPPMAST}
    (dim : Nat) (env : VarEnv)
    (hpre : b.pre de fuel (ctxOfEnv dim env))
    (hnone : ppmDenote genv ifuel aenv dim ancBase mBase measAnc env p = none) :
    ¬ ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro h
  obtain ⟨_, hC, _⟩ := h dim env hpre
  rw [hnone] at hC
  simp at hC

end FormalRV.QParamSpecPPM.Obligation
