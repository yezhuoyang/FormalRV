/-
  FormalRV.QParamSpecPPM.WriterArmVacuity
  ───────────────────────────────────────
  **⚠⚠⚠⚠ `specTriple`'s WRITER ARM IS SATISFIED BY A PROGRAM THAT ANNIHILATES THE STATE — and an
  out-of-range record wire produces exactly that.**

  Found while asking whether `10_DJ.qppm`'s spec can be proved.  It can be *approached*; what this
  file records is that a GREEN writer-arm row is weaker evidence than it looks, and by how much.

  ## THE CHAIN, IN THREE STEPS

  1. `pad_u dim k M = 0` for `dim ≤ k` (`pad_u_ill_typed`, already in the tree).  So a projector at
     a wire outside the register is the ZERO matrix, and **`Com.meas k` at such a `k` is the ZERO
     CHANNEL** — both outcome branches are annihilated, not just one (§1).
  2. Zero propagates: anything sequenced after a zero channel is zero (`c_eval_zero`, also already
     in the tree, plus `useq` — §1).
  3. **`satisfiesWriter w 0` holds for EVERY writer `w`** — `P · 0 · Pᴴ = 0` (§2).

  ⇒ a block whose `ensures` is a bare band writer, over a program that measures out of range,
  **passes `specTriple`** (§3).  It is the `∃ c, … = c • …` trap — satisfied by `c = 0` — one level
  up, at the whole triple.

  ## ★★ WHAT IS *NOT* AFFECTED, AND THE DISTINCTION IS THE USEFUL PART

  `specTriple` dispatches on `Assertion.asWriter`:

  | `ensures` shape | arm | zero channel? |
  |---|---|---|
  | a bare band writer, `{{ \|0⟩_q[0,n) ⊗ \|−⟩_q[n] }}` | `satisfiesWriter` | ⚠ **PASSES** |
  | any other ket | `satisfiesKetStab` | ★ an EQUALITY — fails unless the target is `0` |

  `satisfiesKetStab` compares two forgotten states, so `0` on the left refutes it against any
  non-zero target (§2b, when the ket names every wire; §2c, by TRACE, when it does not — the
  `nparH` case, `Examples/Primer/NparHPPMSpecSat.lean` §5).  **The hole is exactly the writer arm**
  — which is the arm DJ, Grover and MeasAdder all use, i.e. the corpus's main rows.

  ## ⚠⚠ WHY THIS WAS NOT HYPOTHETICAL: `10_DJ`'s OLD `requires` ADMITTED SUCH A POINT

  `10_DJ.prog` declares `program dj[q: n + 1, c: n]`, so the parser places the record band
  immediately above the qubits: slot `i` is wire `n + 1 + i`, and the band is `[n+1, 2n+1)`.  Its
  `requires` USED TO read (pre-2026-09-01; that text now survives only in the git index)

      0 < n  ∧  n + 1 ≤ dim  ∧  a < 2^n

  which bounds the QUBIT band and said nothing about the RECORD band.  At `n = 2, dim = 3` every
  conjunct held and the record wires were `3, 4` — both `≥ dim`.  ⚠ THAT HALF IS PROSE, here and
  in `Examples/DJ/PPMProof.lean`: the old `requires` survives only in the git index, so "every
  conjunct held" is not a statement about any parse in the tree and cannot be made into one.
  WHAT IS CHECKED is the other half — `dj_old_bad_point_is_now_excluded` (:157) is
  `¬ (2 + 1 + 2 ≤ 3)`: the same point now fails the NEW second conjunct.

  ★ `Examples/DJ/Proof.lean` knows: `djC_correct` (:299) takes `hfit : djN env + 1 + djN env ≤ dim`
  as a SEPARATE hypothesis, and `djC_row_is_satisfiable` (:384) supplied it by hand at
  `dim = 3, n = 1`.  So the `.prog`-side theorem alone was not of the form "`requires` ⟹ triple",
  and `specSat`/`ppmSpecSat` — which quantify over EVERY point `requires` admits — did not follow
  from it.

  ⇒ **THE GAP WAS IN THE SPEC, NOT IN THE PROGRAM.**  The repair is upstream, in `10_DJ.prog`'s
  `requires`, not here (a `.qppm` is compiler output; hand-editing it would break "the artifact is
  the compilation").  ✅ LANDED 2026-09-01, by the owner — `10_DJ.prog:52` now reads

      0 < n  ∧  n + 1 + n ≤ dim  ∧  12*n + 8 ≤ dim  ∧  a < 2^n

  (record band, then the compiler's band), `10_DJ.qppm:674` carries the same line, and
  `Examples/DJ/PPMProof.lean` derives `hfit` from it (`dj_fit_from_requires`, :134).  What this
  file proves is unchanged: the writer arm still cannot see a zero channel.  The repair removes
  the points THIS SECTION exhibits — the source record band `[n+1, 2n+1)`.  ⚠ WHETHER IT REMOVES
  ALL OF THEM IS NOT CHECKED: the third conjunct RESERVES a width (`12*n + 8 ≤ dim`) and does not
  PLACE the compiled wires, which is exactly the gap `nparH`'s own `10*n + 2` turned out to have
  (`Examples/Primer/NparHPPMSpecSat` §5).

  ⚠ SAME CLASS AS THE ELEVEN MEASURING BLOCKS already recorded (`cb + W ≤ dim` "looks like it
  separates the record band and constrains NOTHING") — but the mechanism here is the opposite of
  "false as written": the block comes out **vacuously TRUE**, which is worse, because it is green.
-/
import FormalRV.QParamSpecPPM.Obligation
import FormalRV.QParamSpec.Basis.ForgetBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.WriterArmVacuity

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open Matrix

/-! ## §1 ★★★ AN OUT-OF-RANGE MEASUREMENT IS THE ZERO CHANNEL

⚠ BOTH BRANCHES DIE, not one.  `Com.meas` weights its two continuations by `proj k dim true` and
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

/-- ★ …and it poisons everything sequenced after it: `useq a b` runs `b` on `a`'s output, so a `b`
that is identically zero makes the composite identically zero whatever `a` did. -/
theorem useq_zero_right {dim : Nat} (a b : BaseCom dim) (hb : ∀ ρ, c_eval b ρ = 0) (ρ : DensityMat dim) :
    c_eval (Com.useq a b) ρ = 0 := hb _

/-- ★ THE PACKAGED FORM: a program whose LAST component measures out of range is the zero channel,
whatever precedes it.  ⚠ This is the shape a readout loop has — the `when c[k]:` is the final
statement of the final trip — which is why it is stated rather than left to the reader. -/
theorem useq_meas_out_of_range_is_zero {dim k : Nat} (h : dim ≤ k)
    (pre : BaseCom dim) (a b : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq pre (Com.meas k a b)) ρ = 0 :=
  useq_zero_right pre _ (fun _ => meas_out_of_range_is_zero h a b _) ρ

/-! ## §2 ⚠⚠⚠ THE ZERO STATE SATISFIES EVERY WRITER -/

/-- **`P · 0 · Pᴴ = 0`.**  The projector never gets to say anything, because there is nothing to
project.  ★ No hypothesis on `w` at all — this is not a corner case of some particular band. -/
theorem satisfiesWriter_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (w : Writer) :
    satisfiesWriter de fuel c dim w 0 := by
  show Writer.proj de fuel c dim w * 0 * (Writer.proj de fuel c dim w)ᴴ = 0
  simp

/-! ### §2b ★ AND THE OTHER ARM DOES **NOT** HAVE THIS HOLE

`satisfiesKetStab` is an EQUALITY between two forgotten states, so `0` on the left refutes it
against any non-zero target.  ⚠ That is the whole reason this file names the WRITER arm rather than
`specTriple`: the two arms behave differently, and a warning that did not distinguish them would be
half wrong. -/

theorem satisfiesKetStab_zero_is_false (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (kt : Ket)
    (hfull : restWires dim (Ket.wires de fuel c kt) = [])
    (hne : Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ ≠ 0) :
    ¬ satisfiesKetStab de fuel c dim kt 0 := by
  intro hsat
  exact hne (((satisfiesKetStab_eq_full de fuel c dim kt 0 hfull).mp hsat).symm)

/-! ### §2c ★★★★ THE SAME REFUTATION WHEN THE KET DOES *NOT* NAME EVERY WIRE — BY TRACE

`satisfiesKetStab_zero_is_false` needs `restWires … = []`.  A Σ-row whose `ensures` names only a
band (`nparH`: `Σ x . |x⟩_q[base, base+n)`) forgets the other wires, and `forgetRest` of `0` is `0`
while `forgetRest` of a genuine state is not — but saying so needs one fact about `forgetRest`:
it is a `resetChain` over ON-DEVICE wires, hence a well-formed program, hence TRACE-PRESERVING.
That fact is GENERAL and lives in the rail (`QParamSpec/Basis/ForgetBasis` §3c,
`trace_forgetRest` / `trace_forgetRest_restWires`, via `BaseComCPTP.c_eval_trace_preserving`);
only the `satisfiesKetStab` consequence is here.  So two states satisfying the same ket, one of
them `0`, force the other to have trace `0`.  ★ No ket is ever evaluated: a row that KNOWS a
satisfying state of non-zero trace (e.g. from its `.prog` row) refutes the zero channel without
opening the `ensures`. -/

/-- Two states satisfying the same ket, one of them `0`: `forgetRest` erases the other.
⚠ `satisfiesKetStab` opens with a `let rs := …`; the two `have`s zeta-reduce it, as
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

/-- ★★★★ **THE ZERO STATE SATISFIES NO KET THAT A STATE OF NON-ZERO TRACE SATISFIES** — for ANY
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

/-! ## §3 ★★★★ THE PUNCHLINE — a green writer-arm row over an annihilating program

⚠⚠ READ THE HYPOTHESES.  This says nothing about any particular program being wrong.  It says the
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
