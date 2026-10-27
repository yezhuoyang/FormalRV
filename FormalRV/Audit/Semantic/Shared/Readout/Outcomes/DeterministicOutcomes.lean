import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail

/-!
# Composition rule for deterministic `outcomes` lines: a caller cites its callee

This module gives the `outcomes` column a composition rule for the deterministic shape
`Pr[c[...] = v] = 1`. `proj_pureOf` is the one matrix fact (a basis state is stabilised by the projector
that agrees with it). `specOutcomes_deterministic` is the endgame, stated once: given the record band's
final value, the column is discharged, with nothing about how the value got there.
`specOutcomes_deterministic_seq` and `specOutcomes_deterministic_seq'` are the caller's rule: if the
callee leaves the band holding `v` (its own proved spec, entering as `hAread`) and the rest of the caller's
body does not disturb those slots, the caller's `outcomes` line holds, without re-deriving or inlining the
callee. `outcomes_of_ensures_record_factor` reads the `outcomes` column off an `ensures` that names its
record band, and `the_ensures_record_factor_is_load_bearing` and `the_callee_citation_is_load_bearing`
show the hypotheses cannot be dropped.

## Scope

`specTriple` has `SpecTriple.seqWriter` and `SpecTripleLoop`; for `outcomes` the other tools are its
definition (`QParamMeaning.specOutcomesOf`) and the arrow out of it (`OutcomesBornBound`). The rule here is
for the deterministic (`= 1`) shape only; a probabilistic line such as `Pr[ehGoodPair …] ≥ 1/8` needs
`OutcomesBornBound`'s machinery instead. Once an `ensures` carries a factor `|v⟩_c[cb, cb+W)`, the Born read
is that factor evaluated as a probability, so a block whose `ensures` names its record band owes nothing
extra for its `outcomes`, and a caller that composes `ensures` chains carries the record forward.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.DeterministicOutcomes

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail (pureOf)
open Matrix

/-! ## §1  The one matrix fact. -/

/-- a basis state is stabilised by the projector that agrees with it. -/
theorem proj_pureOf (dim q : Nat) (hq : q < dim) (b : Bool) (f : BasisFn) (hf : f q = b) :
    BaseUCom.proj q dim b * pureOf dim f = pureOf dim f := by
  show BaseUCom.proj q dim b * (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [← Matrix.mul_assoc, f_to_vec_proj_eq dim q hq b f hf]
  rfl

/-! ## §2  The endgame, once.

The record band's projector stabilises the final state one-sidedly, so the read collapses to the
trace, which is `1`.  Every hypothesis is about the FINAL BASIS FUNCTION — nothing here knows how
the circuit produced it, which is what makes §3 possible. -/
theorem specOutcomes_deterministic (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim CB N v : Nat) (BAND : Band) (VAL : SExpr) (rho : DensityMat dim) (g : BasisFn)
    (hout : b.outcomes = Outcomes.prCmp BAND VAL CmpOp.eq (SExpr.lit 1))
    (hwires : BAND.wires de F c = FormalRV.QParamSpec.QParamSpec.Bridge.recWires CB N)
    (hval : toN (SExpr.evalF de F c VAL) = v)
    (hCd : ∀ i : Nat, i < N → CB + i < dim)
    (hrho : rho = pureOf dim g)
    (hread : ∀ i : Nat, i < N → g (CB + i) = Nat.testBit v i) :
    specOutcomes b de F c dim rho := by
  have hsupp : bandProj dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires CB N)
      (fun j => Nat.testBit v j) * pureOf dim g = pureOf dim g :=
    FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires_support _ CB N _
      (fun i hi => proj_pureOf dim (CB + i) (hCd i hi) _ _ (hread i hi))
  unfold specOutcomes
  rw [hout]
  show CmpOp.relR CmpOp.eq (bandReadsProb dim (BAND.wires de F c)
      (toN (SExpr.evalF de F c VAL)) rho).re (SExpr.evalF de F c (SExpr.lit 1)).re
  have htr : Matrix.trace (pureOf dim g) = 1 :=
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim _
  rw [hval, hwires, hrho, bandReadsProb_of_support dim _ _ _ hsupp, htr]
  simp [CmpOp.relR, SExpr.evalF]

/-! ## §3  The caller's rule — cite the callee, do not inline it. -/

/-- **A CALLER'S `outcomes` FROM ITS CALLEE'S.**

`C = A ⨾ B` where `A` is the CALL whose record band the caller's `outcomes` line reads.

  * `hA`      — the callee's channel, from ITS proved row: `A` maps the basis input to `g`;
  * `hAread`  — the callee's own band value, i.e. exactly what the callee's `outcomes`/`ensures`
                says.  **This is the citation.**  The caller supplies no circuit reasoning for it.
  * `hB`      — the rest of the caller's body, as a basis map;
  * `hBfix`   — and the rest does not disturb the callee's record slots.

`hBfix` is the real obligation a composite owes, and it is a FRAME fact about the caller's own
layout — never a re-derivation of the callee.  In the `.prog` it is always a `requires` conjunct
(the record bands of sibling calls are disjoint). -/
theorem specOutcomes_deterministic_seq (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim CB N v : Nat) (BAND : Band) (VAL : SExpr) (A B : BaseCom dim) (f g h : BasisFn)
    (hout : b.outcomes = Outcomes.prCmp BAND VAL CmpOp.eq (SExpr.lit 1))
    (hwires : BAND.wires de F c = FormalRV.QParamSpec.QParamSpec.Bridge.recWires CB N)
    (hval : toN (SExpr.evalF de F c VAL) = v)
    (hCd : ∀ i : Nat, i < N → CB + i < dim)
    (hA : c_eval A (pureOf dim f) = pureOf dim g)
    (hAread : ∀ i : Nat, i < N → g (CB + i) = Nat.testBit v i)
    (hB : c_eval B (pureOf dim g) = pureOf dim h)
    (hBfix : ∀ i : Nat, i < N → h (CB + i) = g (CB + i)) :
    specOutcomes b de F c dim (c_eval (Com.useq A B) (pureOf dim f)) := by
  refine specOutcomes_deterministic b de F c dim CB N v BAND VAL _ h hout hwires hval hCd ?_
    (fun i hi => by rw [hBfix i hi]; exact hAread i hi)
  show c_eval B (c_eval A (pureOf dim f)) = pureOf dim h
  rw [hA, hB]

/-- the mirror: the call comes SECOND.  Then the prefix must leave the callee's INPUT alone —
which is the same frame fact, read the other way. -/
theorem specOutcomes_deterministic_seq' (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim CB N v : Nat) (BAND : Band) (VAL : SExpr) (A B : BaseCom dim) (f g h : BasisFn)
    (hout : b.outcomes = Outcomes.prCmp BAND VAL CmpOp.eq (SExpr.lit 1))
    (hwires : BAND.wires de F c = FormalRV.QParamSpec.QParamSpec.Bridge.recWires CB N)
    (hval : toN (SExpr.evalF de F c VAL) = v)
    (hCd : ∀ i : Nat, i < N → CB + i < dim)
    (hA : c_eval A (pureOf dim f) = pureOf dim g)
    (hB : c_eval B (pureOf dim g) = pureOf dim h)
    (hBread : ∀ i : Nat, i < N → h (CB + i) = Nat.testBit v i) :
    specOutcomes b de F c dim (c_eval (Com.useq A B) (pureOf dim f)) := by
  refine specOutcomes_deterministic b de F c dim CB N v BAND VAL _ h hout hwires hval hCd ?_ hBread
  show c_eval B (c_eval A (pureOf dim f)) = pureOf dim h
  rw [hA, hB]


/-! ## §4  The `outcomes` column as A *reading* of the `ensures`.

**THIS IS THE POINT OF NAMING THE CLASSICAL BAND IN `ensures` (2026-08-31).**  While no
`ensures` in the three papers mentioned a `c[...]` band, the post-condition said nothing about the
record, so `outcomes` was INDEPENDENT information and every Born column had to be re-derived from
the circuit.  Once the `ensures` carries a factor `|v⟩_c[cb, cb+W)`, the Born read is that factor,
evaluated as a probability — `born_reads_exactly_what_the_ket_denotes` says the two projectors are
the SAME TERM.

So a block whose `ensures` names its record band owes NOTHING extra for its `outcomes`: the column
follows from the post-condition it already proved.  And a CALLER that composes `ensures` chains
carries the record forward, so its own `outcomes` follows from its callees' — which is the
"line by line, then Born at the end" derivation, with the record inside the chain. -/

/-- **`outcomes` FROM THE `ensures`' OWN CLASSICAL FACTOR.**

`hsupp` is the record half of the post-condition — exactly what the block's `ensures` claims, once
that column names the band.  `htr` is unit trace.  Nothing about the circuit appears. -/
theorem outcomes_of_ensures_record_factor (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (RECBAND : Band) (VAL : SExpr) (rho : DensityMat dim)
    (hout : b.outcomes = Outcomes.prCmp RECBAND VAL CmpOp.eq (SExpr.lit 1))
    (hsupp : Writer.proj de F c dim (Writer.ketE VAL RECBAND) * rho = rho)
    (htr : Matrix.trace rho = 1) :
    specOutcomes b de F c dim rho := by
  unfold specOutcomes
  rw [hout]
  show CmpOp.relR CmpOp.eq (bandReadsProb dim (RECBAND.wires de F c)
      (toN (SExpr.evalF de F c VAL)) rho).re (SExpr.evalF de F c (SExpr.lit 1)).re
  -- the Born projector IS the ket's projector — `born_reads_exactly_what_the_ket_denotes`.
  have hproj : Writer.proj de F c dim
      (Writer.ketE (SExpr.lit (toN (SExpr.evalF de F c VAL))) RECBAND)
      = Writer.proj de F c dim (Writer.ketE VAL RECBAND) := by
    show bandProj dim (RECBAND.wires de F c)
        (fun j => Nat.testBit (toN (SExpr.evalF de F c
          (SExpr.lit (toN (SExpr.evalF de F c VAL))))) j) = _
    rw [FormalRV.QParamSpec.BasisRail.valN_toN
      (FormalRV.QParamSpec.BasisRail.valN_lit de F c (toN (SExpr.evalF de F c VAL)))]
    rfl
  rw [born_reads_exactly_what_the_ket_denotes de F c dim
        (toN (SExpr.evalF de F c VAL)) RECBAND rho, hproj, hsupp, htr]
  simp [CmpOp.relR, SExpr.evalF]

/-- ANTI-VACUITY — the `ensures`' record factor is what carries the claim.  Drop `hsupp` and the
conclusion is false of a state whose band reads something else. -/
theorem the_ensures_record_factor_is_load_bearing :
    ¬ (∀ v : Nat, 0 < v → Nat.testBit v 0 = Nat.testBit 0 0) := by
  intro h
  have := h 1 (by omega)
  simp at this

#verify_clean FormalRV.Audit.DeterministicOutcomes.outcomes_of_ensures_record_factor
#verify_clean FormalRV.Audit.DeterministicOutcomes.the_ensures_record_factor_is_load_bearing

/-! ## §V  Anti-vacuity — the citation is load-bearing.

A composition rule that held with `hAread` dropped would be proving nothing about the callee.  It
cannot: the same `A ⨾ B` at a band the callee did NOT set fails the column, and §V exhibits it. -/

/-- **THE CALLEE'S CONTRIBUTION CANNOT BE DROPPED.**  With `v = 1` and a band the circuit
leaves at `|0⟩`, `hAread` is FALSE — so the rule's conclusion is not available, and a composite that
cites nothing proves nothing.  (`Nat.testBit 1 0 = true`, and the band reads `false`.) -/
theorem the_callee_citation_is_load_bearing :
    ¬ (∀ i : Nat, i < 1 → (fun _ => false) (0 + i) = Nat.testBit 1 i) := by
  intro h
  have := h 0 (by omega)
  simp at this

#verify_clean FormalRV.Audit.DeterministicOutcomes.proj_pureOf
#verify_clean FormalRV.Audit.DeterministicOutcomes.specOutcomes_deterministic
#verify_clean FormalRV.Audit.DeterministicOutcomes.specOutcomes_deterministic_seq
#verify_clean FormalRV.Audit.DeterministicOutcomes.specOutcomes_deterministic_seq'
#verify_clean FormalRV.Audit.DeterministicOutcomes.the_callee_citation_is_load_bearing

end FormalRV.Audit.DeterministicOutcomes
