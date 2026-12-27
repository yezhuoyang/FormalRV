import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamSpec.Congr.BlockFieldCongr

/-!
# The PPM program obligation against its spec block

This module states what a `.qppm` spec block claims: `ppmDenote` is the PPM program's denotation, reached
through `toCircFresh` and the one lowering `Circ.toBaseCom`, and `ppmSpecSat` is `specTriple` on it. It
proves the transport from the `.prog` obligation when the two denotations are equal
(`ppmSpecSat_of_denote_eq`) or equal as channels (`ppmSpecSat_of_denote_cEquiv`), with the field and
channel congruences of `specTriple`, and controls such as `ppmSpecSat_false_of_denote_none`.

There is one lowering into `BaseCom`, `Circ.toBaseCom`. A `.prog` reaches it from its parsed `Circ`; the
PPM program compiled from that `Circ` (`Circ.toQParamPPMAST`) reaches it through `toCircFresh`. Each arm of
`toCircFresh` is either a leaf interpretation of a PPM instruction or a structure-preserving passthrough,
so this is not a second semantics. The composite is not the identity, which is what gives the transport
content: compilation turns an `H` into a measurement gadget against a `|Y+⟩` ancilla, and `toCircFresh`
sends that to measurements and conditional Paulis, not back to `H`.

`toCircFresh` is used, never plain `toCirc`: it allocates a distinct `m` slot per measurement site and a
distinct block per loop trip. `Circ.toBaseCom` writes a record as an XOR into a slot presumed `|0⟩`, so
under `toCirc` a program writing `m[0]` twice would have its second `when m[0]` read the XOR of both
outcomes.

## Scope

* Resource: `SpecBlock.resource` is empty on this rail (`SpecParse` §1), so `specCostOK` over these
  blocks is vacuously true and is not conjoined here; the resource column is `specPPMCostOK`'s job.
* `outcomes`: `specTriple` reads `assumes` and `ensures` only, and the Born read-off `specOutcomes` is a
  separate column, so an `outcomes` line is parsed and carried here but not claimed.
* Global phase: `specTriple` compares density matrices and cannot see one, which is why the phase
  driver `specTriple_of_phase_eigen` demands an eigenvector equation instead.
* The `within` error bound is parsed and carried (`SpecParse` §1), but `specTriple` does not read it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Obligation

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc

/-! ## §1 The denotation of A PPM program -/

/-- **The one arrow from A PPM program to `BaseCom`.**  Inline the gadget calls, translate the
leaves with slot allocation, then the repo's single lowering.

`Option`-valued, and the `none` cases are real: `toCircFresh` refuses `rot`, `ppmRot`, `frameC`,
`prepMagic .cczState` and `call`.  Census over all 227 corpus units: `rot 0`, `frameC 0`,
`cczState 0`, **`ppmRot 13`**, `call 316` (structural — `inlineCalls` resolves those).
`ppmRot` must stay refused: a symbolic-depth rotation has no exact Clifford+T form, so any circuit
for it would be fabricated.  An obligation about a program containing one is unstatable, not hard —
and `ppmSpecSat` below is false for such a program rather than vacuously true, because it demands
the lowering succeed. -/
noncomputable def ppmDenote (genv : PPMGadgetEnv) (ifuel : Nat) (aenv : ArrEnv) (dim : Nat)
    (ancBase mBase measAnc : GExpr) (env : VarEnv) (p : QParamPPMAST) : Option (BaseCom dim) :=
  (toCircFreshInlined genv ifuel ancBase mBase measAnc p).bind
    (fun c => c.toBaseCom aenv dim env 0)

/-! ## §2 The obligation -/

/-- **The parameter point — one, derived from the circuit's own environment.**

**This fixes a defect that made `ppmSpecSat` unprovable for every parametric program.**  The
previous shape quantified the two environments independently:

    ∀ dim (e : List (String × ℂ)), b.pre … {vars := ("dim",dim) :: e} →
      ∀ (env : VarEnv), ∃ C, ppmDenote … env p = some C ∧ specTriple b … {vars := … e} dim C

`env` (ℕ-valued) builds the circuit; `e` (ℂ-valued) reads the spec; nothing tied them.  So the
obligation demanded the triple even when `env` says `n = 5` and `e` says `n = 3` — at which point
the loop's trip count and the band's width disagree and the triple is false.

It was invisible on the only units that had been closed.  `Pauli`'s program is
`frame X q[0]` and `PauliSeq`'s is `frame X q[0]; frame X q[1]` — literal wires, so `ppmDenote`
does not depend on `env` at all and the free quantifier was harmless.  Every one of the twelve real
`PPM/Examples` artifacts is parametric, so all of them were unprovable and nothing said so.

⇒ the spec now reads the same point the circuit is built at.  A name the spec mentions and the
environment does not still evaluates to `0`, exactly as before — this weld fixes the agreement of
the two environments, not the totality of either. -/
def ctxOfEnv (dim : Nat) (env : VarEnv) : Ctx :=
  { vars := ("dim", ((dim : ℕ) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : ℕ) : ℂ))) }

/-- **The weld, usable.**  A name the circuit reads out of `env` and the spec reads out of
`ctxOfEnv dim env` are the same number.  This is the lemma every parametric row needs, and it is
what the old shape could not have had.

`s ≠ "dim"` because `ctxOfEnv` puts the width first: a program parameter actually called `dim`
would be shadowed by it.  `Ctx.lookupVar` and `GExpr.eval`'s `.var` arm are the same `find?` with
the same predicate, so past the head the two walks coincide step for step. -/
theorem ctxOfEnv_lookupVar (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (s : String)
    (hs : ¬ ("dim" = s)) :
    (ctxOfEnv dim env).lookupVar s = (((GExpr.var s).eval env aenv : ℕ) : ℂ) := by
  -- the head test is a `BEq` match, not an `if`, so it needs the `== = false` form to reduce.
  have hd : (("dim" : String) == s) = false := by simpa using! hs
  simp only [ctxOfEnv, Ctx.lookupVar, nexpr_eval, List.find?_cons, hd]
  induction env with
  | nil => simp
  | cons p ps ih =>
      by_cases h : (p.1 == s) = true
      · simp [List.find?_cons, h]
      · simp only [List.find?_cons, h, Bool.false_eq_true, ite_false]
        simpa [h] using! ih

/-- **PPM program ⊨ spec.**

Read: at every `dim` and every environment the parsed `requires` admits, the PPM program lowers,
and its channel takes the parsed `assumes` to the parsed `ensures`.

The shape is `QParamMeaning.specSat`'s, deliberately — same `∀ dim, ∀ e, pre → ∀ env, ∃ C`
skeleton, same `specTriple` on the nose.  Only the arrow differs (`ppmDenote` for
`elabAt … |>.toBaseCom`), which is exactly what makes the transport in §3 a statement about the
compilation and not about two unrelated propositions.

The `∃ C` is not a loophole here, but it is the place one would live.  `C` is pinned by an
equation to `ppmDenote …`, not merely asserted to exist, so it cannot be witnessed by a convenient
circuit.  Compare the standing trap: a bare `∃ c` statement is satisfied by `c = 0`.

And it is still conditional on `b.pre` being satisfiable.  An unsatisfiable `requires` makes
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

/-- **The companion that keeps `ppmSpecSat` from being free.**

An unsatisfiable hypothesis passes every gate.  This corpus has shipped that defect before —
a `∀ k` cell hypothesis that no `k` satisfied, and a `requires` whose bound names were free and so
read as `0 = 0`.  A unit is only proved when both this and `ppmSpecSat` are.

Read: there is at least one `dim` and one environment the precondition admits. -/
-- At `ctxOfEnv` too, for the same reason `ppmSpecSat` is: a witness at some free `e` would not
--   show the obligation is inhabited, because the obligation only ever visits points a real
--   environment produces.
def ppmSpecSat_nonvacuous (b : SpecBlock) (de : DefEnv) (fuel : Nat) : Prop :=
  ∃ (dim : Nat) (env : VarEnv), b.pre de fuel (ctxOfEnv dim env)

/-! ## §3 The transport, stated

The `.prog` obligation and the `.qppm` obligation differ in one place — the arrow into `Circ`.
So the whole transport is the agreement of two circuits under `Circ.toBaseCom`, and it factors:

| piece | status |
|---|---|
| (a) the dictionary — the product of the symbolic rotations is the gate | ✅ `gateRots_denote_applyNat`; `CheckGateDictionaryBridge` |
| (b1) the correction algebra — two independent `when`s = the parity `.correct` | ✅ `QuarterRotAlgebra.lean`, axiom-clean |
| (b2) the channel identity — the 4-branch gadget is `exp(∓iπP/4)` | ✅ at the `Z` and `X` axes; the multi-factor axis (`Z⊗X`, i.e. every `CX`) is numeric-only |
| (c) composition along the gadget chain | open |

So a unit whose rotations are multi-factor — anything containing a `CX` — is blocked on (b2),
not on this file.  `primer`'s `probe` and `kickbackCX` are exactly that case. -/

/-- **The transport obligation, as a proposition.**  If the PPM program's denotation agrees with
the source circuit's, the `.prog` triple carries to the `.qppm` one — for the same parsed block.

Stated as a hypothesis rather than proved here on purpose: it is the (a)+(b1)+(b2)+(c) theorem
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
    -- and the source circuit satisfies the block
    (hSrc : ∀ (dim : Nat) (env : VarEnv),
        b.pre de fuel (ctxOfEnv dim env) →
          ∃ C : BaseCom dim,
            src.toBaseCom aenv dim env 0 = some C
            ∧ specTriple b de fuel (ctxOfEnv dim env) dim C) :
    ppmSpecSat b de fuel genv ifuel aenv ancBase mBase measAnc p := by
  intro dim env hpre
  obtain ⟨C, hC, hspec⟩ := hSrc dim env hpre
  exact ⟨C, by rw [hAgree dim env]; exact hC, hspec⟩

/-! ## §3b The same transport, at channel equality — and it is the one that applies

**`ppmSpecSat_of_denote_eq` demands `ppmDenote … = src.toBaseCom …`, and that is false of every
unit in this corpus — including the ones it was written for.**  The compiler does not emit the
source term back: `X(0)` compiles to `frame X q[0]`, which `toCircFresh` lowers to
`Circ.seq Circ.skip (Circ.X (add (lit 0) (lit 0)))` — a `skip` from `frameCirc`'s `foldl` seed and
a placement offset, neither of them in the source.  `toBaseCom` then gives
`Com.useq Com.cskip (embedU (X 0))`, which is not the syntactic term `embedU (X 0)`.

And it does not need to be.  `specTriple` reads `C` in exactly one place — `c_eval C ρin` — so
what the transport actually requires is that the two commands are the same channel.  That relation
is the repo's own `c_equiv` (`Core/DensitySem.lean`), with `c_useq_congr`, `c_cskip_useq` and
`c_meas_congr` already proved about it; no new machinery.

It is a weakening of the hypothesis, not of the conclusion.  `ppmSpecSat` is unchanged — the same
proposition, about the same `ppmDenote`.  What changes is that a proof may now discharge it by
exhibiting a channel-equal command rather than a syntactically equal one. -/

/-- **`specTriple` sees the command only through its channel.**

The one lemma the channel-level transport needs, and the reason it is sound: `C` occurs in
`specTriple` exactly once, inside `c_eval C ρin`, so two commands with the same `c_eval` satisfy
the same blocks. -/
theorem specTriple_congr_cEquiv {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {Cp Cs : BaseCom dim} (h : BaseCom.c_equiv Cp Cs) :
    specTriple b de fuel c dim Cp → specTriple b de fuel c dim Cs := by
  unfold specTriple
  unfold BaseCom.c_equiv at h
  intro hs
  simpa [h] using! hs

/-- …and the same for the precondition, which reads `binders` and `requires`. -/
theorem pre_congr_fields {b b' : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    (hb : b.binders = b'.binders) (hr : b.requires = b'.requires) :
    b.pre de fuel c → b'.pre de fuel c := by
  unfold SpecBlock.pre
  rw [hb, hr]
  exact id

/-- **The transport that the small ladder actually uses.**

Read: at every point the `requires` admits, the PPM program lowers, and what it lowers to is the
same channel as some command already known to satisfy the block.

The `∃ Cs` is not a loophole.  `Cs` must satisfy `specTriple`, which is the whole obligation —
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

/-! ## §4 The anti-vacuity controls

A transport theorem that held of any two programs would be worthless.  These pin that `ppmSpecSat`
is a real constraint: it is false when the lowering fails, and it does not follow from nothing. -/

/-- **A program that does not lower does not satisfy any spec** — the obligation demands the
lowering succeed, so a refused leaf makes it false, not vacuously true.  This is the property that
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
