import FormalRV.QParamSpecPPM.Semantics.Obligation
import FormalRV.QParamSpec.Basis.ForgetBasis

/-!
# A program that annihilates the state satisfies the writer arm

This module shows that `specTriple`'s writer arm is satisfied by a program that maps every state to zero,
and that an out-of-range record wire produces such a program. A measurement at a wire outside the
register is the zero channel (`meas_out_of_range_is_zero`, `useq_meas_out_of_range_is_zero`), the zero
state satisfies every writer (`satisfiesWriter_zero`), and so `specTriple_holds_of_zero_channel`. The
other arm does not have this hole: `satisfiesKetStab_zero_is_false`.

## The chain

`pad_u dim k M = 0` for `dim ≤ k` (`pad_u_ill_typed`), so a projector at a wire outside the register
is the zero matrix and `Com.meas k` there is the zero channel: both outcome branches are annihilated
(§1). Zero propagates through anything sequenced after it (`c_eval_zero`, `useq`). And
`P · 0 · Pᴴ = 0`, so `satisfiesWriter w 0` holds for every writer `w` (§2). A block whose `ensures`
is a bare band writer, over a program that measures out of range, therefore passes `specTriple`
(§3): the `∃ c, … = c • …` trap, satisfied by `c = 0`, one level up at the whole triple. A green
writer-arm row is weaker evidence than it looks.

## Which arm is affected

`specTriple` dispatches on `Assertion.asWriter`. A bare band writer, such as DJ's
`|0⟩_q[0,n) ⊗ |−⟩_q[n]`, goes to `satisfiesWriter` and passes on the zero channel. Any other ket goes
to `satisfiesKetStab`, an equality of forgotten states, which `0` refutes against any non-zero
target: §2b when the ket names every wire, §2c by trace when it does not.

## Where the zero channel comes from

`DJ.prog` declares `program dj[q: n + 1, c: n]`, so its record band is `[n+1, 2n+1)`. A `requires`
that bounds only the qubit band admits points such as `n = 2, dim = 3` at which the record wires lie
outside the register; DJ's `requires` now bounds the record band too, and
`dj_old_bad_point_is_now_excluded` checks that this point fails it. The repair belongs in the
`.prog`'s `requires`, not in the `.qppm`, which is compiler output. This file's result is unchanged
by it: the writer arm still cannot see a zero channel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.WriterArmVacuity

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open Matrix

/-! ## §1 AN OUT-OF-RANGE MEASUREMENT IS THE ZERO CHANNEL

BOTH BRANCHES DIE, not one.  `Com.meas` weights its two continuations by `proj k dim true` and
`proj k dim false`; at `dim ≤ k` **both** are `pad_u … = 0`, so the sum is `c_eval a 0 + c_eval b 0`
and `c_eval_zero` finishes it.  A reader expecting "the outcome-1 branch is dropped" would get the
wrong picture: nothing survives. -/

theorem meas_out_of_range_is_zero {dim k : Nat} (h : dim ≤ k) (a b : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.meas k a b) ρ = 0 := by
  have h0 : BaseUCom.proj k dim false = 0 := pad_u_ill_typed _ h
  have h1 : BaseUCom.proj k dim true = 0 := pad_u_ill_typed _ h
  show c_eval a _ + c_eval b _ = 0
  rw [h0, h1]
  simp [BaseCom.c_eval_zero]

/-- …and it poisons everything sequenced after it: `useq a b` runs `b` on `a`'s output, so a `b`
that is identically zero makes the composite identically zero whatever `a` did. -/
theorem useq_zero_right {dim : Nat} (a b : BaseCom dim) (hb : ∀ ρ, c_eval b ρ = 0) (ρ : DensityMat dim) :
    c_eval (Com.useq a b) ρ = 0 := hb _

/-- THE PACKAGED FORM: a program whose LAST component measures out of range is the zero channel,
whatever precedes it.  This is the shape a readout loop has — the `when c[k]:` is the final
statement of the final trip — which is why it is stated rather than left to the reader. -/
theorem useq_meas_out_of_range_is_zero {dim k : Nat} (h : dim ≤ k)
    (pre : BaseCom dim) (a b : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq pre (Com.meas k a b)) ρ = 0 :=
  useq_zero_right pre _ (fun _ => meas_out_of_range_is_zero h a b _) ρ

/-! ## §2 THE ZERO STATE SATISFIES EVERY WRITER -/

/-- **`P · 0 · Pᴴ = 0`.**  The projector never gets to say anything, because there is nothing to
project.  No hypothesis on `w` at all — this is not a corner case of some particular band. -/
theorem satisfiesWriter_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (w : Writer) :
    satisfiesWriter de fuel c dim w 0 := by
  show Writer.proj de fuel c dim w * 0 * (Writer.proj de fuel c dim w)ᴴ = 0
  simp

/-! ### §2b AND THE OTHER ARM DOES **NOT** HAVE THIS HOLE

`satisfiesKetStab` is an EQUALITY between two forgotten states, so `0` on the left refutes it
against any non-zero target.  That is the whole reason this file names the WRITER arm rather than
`specTriple`: the two arms behave differently, and a warning that did not distinguish them would be
half wrong. -/

theorem satisfiesKetStab_zero_is_false (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket)
    (hfull : restWires dim (Ket.wires de fuel c kt) = [])
    (hne : Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ ≠ 0) :
    ¬ satisfiesKetStab de fuel c dim kt 0 := by
  intro hsat
  exact hne (((satisfiesKetStab_eq_full de fuel c dim kt 0 hfull).mp hsat).symm)

/-! ### §2c THE SAME REFUTATION WHEN THE KET DOES *NOT* NAME EVERY WIRE — BY TRACE

`satisfiesKetStab_zero_is_false` needs `restWires … = []`.  A Σ-row whose `ensures` names only a
band (`nparH`: `Σ x . |x⟩_q[base, base+n)`) forgets the other wires, and `forgetRest` of `0` is `0`
while `forgetRest` of a genuine state is not — but saying so needs one fact about `forgetRest`:
it is a `resetChain` over ON-DEVICE wires, hence a well-formed program, hence TRACE-PRESERVING.
That fact is GENERAL and lives in the rail (`QParamSpec/Basis/ForgetBasis` §3c,
`trace_forgetRest` / `trace_forgetRest_restWires`, via `BaseComCPTP.c_eval_trace_preserving`);
only the `satisfiesKetStab` consequence is here.  So two states satisfying the same ket, one of
them `0`, force the other to have trace `0`.  No ket is ever evaluated: a row that KNOWS a
satisfying state of non-zero trace (e.g. from its `.prog` row) refutes the zero channel without
opening the `ensures`. -/

/-- Two states satisfying the same ket, one of them `0`: `forgetRest` erases the other.
`satisfiesKetStab` opens with a `let rs := …`; the two `have`s zeta-reduce it, as
`KetStabTransport.satisfiesKetStab_of_forgetRest_eq` does. -/
theorem forgetRest_eq_zero_of_satisfiesKetStab_zero (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (kt : Ket) (ρ : DensityMat dim)
    (h0 : satisfiesKetStab de fuel c dim kt 0) (h : satisfiesKetStab de fuel c dim kt ρ) :
    forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ = 0 := by
  have h0' : forgetRest dim (restWires dim (Ket.wires de fuel c kt)) 0
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt))
          (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) := h0
  have h' : forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt))
          (Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) := h
  rw [h', ← h0']
  exact c_eval_zero _

/-- **THE ZERO STATE SATISFIES NO KET THAT A STATE OF NON-ZERO TRACE SATISFIES** — for ANY
ket, whatever wires it leaves unnamed.  The general form of `satisfiesKetStab_zero_is_false`. -/
theorem satisfiesKetStab_zero_false_of_trace_ne_zero (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (kt : Ket) (ρ : DensityMat dim)
    (h : satisfiesKetStab de fuel c dim kt ρ) (hρ : Matrix.trace ρ ≠ 0) :
    ¬ satisfiesKetStab de fuel c dim kt 0 := by
  intro h0
  have heq := forgetRest_eq_zero_of_satisfiesKetStab_zero de fuel c dim kt ρ h0 h
  have ht := congrArg Matrix.trace heq
  rw [FormalRV.QParamSpec.BasisForget.trace_forgetRest_restWires, Matrix.trace_zero] at ht
  exact hρ ht

/-! ## §3 THE PUNCHLINE — a green writer-arm row over an annihilating program

READ THE HYPOTHESES.  This says nothing about any particular program being wrong.  It says the
OBLIGATION cannot tell the difference: given only that the channel is zero and the `ensures` is a
bare writer, the triple holds. -/

theorem specTriple_holds_of_zero_channel
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Assertion) (w : Writer)
    (hbind : b.binders = [])
    (hpre : b.assumes = some pre) (hpost : b.ensures = some post)
    (hw : Assertion.asWriter post = some w)
    (hzero : ∀ ρ, c_eval C ρ = 0) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  rw [hbind]
  show (match b.assumes, b.ensures with
        | some pre, some post => _
        | _, _ => False)
  rw [hpre, hpost]
  simp only [hw]
  show satisfiesWriter de fuel c dim w (c_eval C _)
  rw [hzero]
  exact satisfiesWriter_zero de fuel c dim w

end FormalRV.QParamSpecPPM.WriterArmVacuity
