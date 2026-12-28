import FormalRV.Examples.MeasAdder.Ancilla

/-!
# The Grover readout band as a release of the measured input wires

This module proves that a readout loop of `Circ.mzInto` cells releases each wire it measures,
driving it back to `|0⟩`; it is the dual of `Ancilla.kz_recordBand`, which covers the wires the loop
does not name. The release is non-uniform across trips, so it uses the loop rule
`ez_unrollAsc_release`, and the generic forms `ez_recordBandAtWires`, `ez_recordBandAt` and
`ez_recordBand` hold over any gadget environment `genv`, band width, record base and offset,
provided the qubit band and the record band are disjoint (`hband`). For Grover,
`grover_zeroAt_inputs` shows that every input wire `i < n` ends at `|0⟩`, and
`grover_zeroAt_below_records` combines it with `Ancilla.grover_zeroAt_above_inputs` to cover the
whole band `[0, rec + n)` that the `.prog` `ensures` names; `grover_hband_is_satisfiable` and
`grover_zeroAt_inputs_is_not_vacuous` are the controls.

`kz_recordBand` is a freshness claim, uniform across trips, so the `Ledger Unit` walk `kz_unrollAsc`
proves it; a release is asymmetric (trip `i` clears wire `i`, and the other trips must only not
disturb it), which is why it needs the non-uniform rule. Nothing in the generic forms is
Grover-specific: any band of `measure i -> c[i]` followed by `when c[i]: X(i)` is an instance. The
disjointness hypothesis `hband` is load-bearing: a release conditioned on a record reading is false
from a dirty slot (`FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_cell`), and the slot stays
clean only because the bands do not overlap, which is the `.prog` rule that records live above the
qubits.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Readout

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.QParamSpec.BasisAncillaFreshness
  (KZ EZ kz_seq kz_measure kz_cif kz_X kz_H ez_unrollAsc_release ez_seq_left KB BitAt kb_unrollAsc
  kb_measure)
open FormalRV.Examples.MeasAdder.Ancilla (ez_mzInto CZc cz_seq_right)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Examples.Grover.Spec (GroverW groverLower groverEnv groverProg groverGenv)
open FormalRV.QParamSpec.BasisZeroAt (zeroAt_pureOf)
open FormalRV.Examples.Grover.Ancilla (kz_hBand kz_groverIterations
  grover_zeroAt_above_inputs grover_A_lowering_exists_at_n_four)

/-- **`ez_mzInto` with the two wire indices supplied as equations.**

Not a restatement for taste.  At a use site the cell comes out of `elabAt`, so its indices are
`GExpr.lit (GExpr.eval (("i", …) :: env) aenv …)` — defeq to the bare numbers but not syntactically
equal, and unification will not close that gap while inferring `e`/`c'` at the same time.  Taking
`Q`/`S` as parameters with proof obligations moves the work to `simp`, where it belongs. -/
theorem ez_mzInto_at {dim : Nat} (aenv : ArrEnv) (envL : VarEnv) (off : Nat) (e c' : GExpr)
    (Q S : Nat) (hQ : off + e.eval envL aenv = Q) (hS : c'.eval envL aenv = S) (h : Q ≠ S) :
    EZ dim Q S aenv envL off (Circ.mzInto e c') := by
  subst hQ; subst hS; exact ez_mzInto aenv envL off e c' h

/-- **The readout band releases wire `off + wire i` — at an arbitrary wire family.**

This is `ez_recordBandAt` with `B + x` replaced by `wire x`, and it is the version the corpus
actually needs: `Gidney2025.prog`'s `mzDescending` measures `base + stride*k`, which is not of
the form `B + k` at any `B` unless `stride = 1`.

**What `B + x` was really doing was injectivity, and nothing else.**  Read the old proof: `B + x`
is spent in exactly four `omega`s, and every one of them is discharging `wire i ≠ wire j` for
`i ≠ j`.  The cross-band facts all route through `hband` already.  So the contiguous form was never
the mathematical content — it was one family that happens to be injective, and `hinj` below is the
hypothesis that was hiding inside the arithmetic.

`iv` is a parameter too.  Shor's `measurePhase` loops on `i`; Gidney's `mzDescending` loops on
`k`.  The name reaches the proof only through the environment `elab_forRange` extends, so making it
a binder costs nothing and stops a second copy of this induction from existing for `k`.

`hinj` is bounded (`a, b < nE.eval env aenv`), for the same reason `hband` is: an unbounded
version would be unsatisfiable for a family that wraps, and `mzDescending`'s own `requires` only
separates the wires it actually visits.  See `grover_hband_is_satisfiable` for the sibling trap. -/
theorem ez_recordBandAtWires {genv : GadgetEnv} {dim : Nat}
    (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (iv : String) (nE qE cE : GExpr) (wire : Nat → Nat) (R : Nat)
    (hQ : ∀ x : Nat, qE.eval ((iv, x) :: env) aenv = wire x)
    (hCe : ∀ x : Nat, cE.eval ((iv, x) :: env) aenv = R + x)
    (hinj : ∀ a b : Nat, a < nE.eval env aenv → b < nE.eval env aenv →
      a ≠ b → wire a ≠ wire b)
    (hband : ∀ a b : Nat, a < nE.eval env aenv → b < nE.eval env aenv →
      off + wire a ≠ R + b)
    (i : Nat) (hi : i < nE.eval env aenv) :
    EZ dim (off + wire i) (R + i) aenv envL off
      (elabAt genv aenv (g + 5) env
        (Circ.forRange iv (.lit 0) nE (Circ.mzInto qE cE))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine ez_unrollAsc_release _ i (by simpa using! hi) ?_ ?_ ?_
  · -- trip `i` releases wire `off + wire i`.
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    show EZ dim (off + wire i) (R + i) aenv envL off (Circ.mzInto _ _)
    refine ez_mzInto_at aenv envL off _ _ _ _ ?_ ?_ ?_
    · show off + qE.eval ((iv, 0 + i) :: env) aenv = off + wire i
      rw [hQ, Nat.zero_add]
    · show cE.eval ((iv, 0 + i) :: env) aenv = R + i
      rw [hCe]; omega
    · exact hband i i hi hi
  · -- trips above `i` leave wire `off + wire i` alone — `hinj` at `i ≠ 0 + j`.
    intro j hij hjm
    have hjn : 0 + j < nE.eval env aenv := by
      have : (GExpr.lit 0).eval env aenv = 0 := rfl
      omega
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    refine kz_seq (kz_measure aenv envL off _ _ ?_ ?_) (kz_cif ?_ (kz_X aenv envL off _ ?_))
    · show off + wire i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]
      exact fun hh => hinj i (0 + j) hi hjn (by omega) (by omega)
    · show off + wire i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; exact hband i (0 + j) hi hjn
    · show off + wire i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; exact hband i (0 + j) hi hjn
    · show off + wire i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]
      exact fun hh => hinj i (0 + j) hi hjn (by omega) (by omega)
  · -- trips below `i` leave the slot `R + i` alone — pure `hband`, as before.
    intro j hji
    have hjn : 0 + j < nE.eval env aenv := by omega
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    refine kz_seq (kz_measure aenv envL off _ _ ?_ ?_) (kz_cif ?_ (kz_X aenv envL off _ ?_))
    · show R + i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]; exact fun hh => hband (0 + j) i hjn hi hh.symm
    · show R + i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; omega
    · show R + i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; omega
    · show R + i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]; exact fun hh => hband (0 + j) i hjn hi hh.symm

/-- **A loop of bare measurements leaves every measured wire's bit alone.**

The release lemmas above are about driving a wire to `|0⟩`.  This one is the other readout shape:
`for i: measure (band i) ↦ c[rec i]` with **no fixup at all**, whose band comes back carrying
exactly what it carried — a Z-measurement of a Z-eigenstate has a determinate outcome and does not
disturb it.  `GE2021.prog`'s `readout` is that gadget.

The tracked wire is one the loop measures, so `kz_measure`/`pz_meas` cannot be used at any trip:
they demand `q ≠ m`.  `FormalRV.Examples.Grover.Ancilla.bitAt_meas_self` is the leaf that covers
`q = m`, and `kb_measure` dispatches on the two cases.

The only hypothesis is the record/data separation — the wires may repeat, overlap or be listed
in any order; nothing here needs them distinct from each other. -/
theorem kb_measureBandAt {genv : GadgetEnv} {dim : Nat}
    (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (iv : String) (nE qE cE : GExpr) (q : Nat) (b : Bool)
    (hCe : ∀ x : Nat, x < nE.eval env aenv → q ≠ cE.eval ((iv, x) :: env) aenv) :
    KB dim q b aenv envL off
      (elabAt genv aenv (g + 2) env (Circ.forRange iv (.lit 0) nE (Circ.measure qE cE))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kb_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_measure]
  refine kb_measure aenv envL off _ _ ?_
  show q ≠ (GExpr.lit (cE.eval ((iv, (GExpr.lit 0).eval env aenv + i) :: env) aenv)).eval envL aenv
  have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [h0]
  exact hCe (0 + i) (by simpa using! hi)

/-- **The X-basis readout band also releases** — `H` before every measurement.

`Gidney2025.prog`'s `mxDescending` is `mzDescending` with an `H(base + stride*k)` in front of
each cell.  The released wire is the one the `H` acts on, and the record slot is untouched by it,
so the release argument is unchanged.

**This is not a second induction, and that matters for `one-canonical-proof-path`.**  The
induction is `ez_unrollAsc_release`, which both this lemma and `ez_recordBandAtWires` merely
instantiate — each discharges the same three premises for its own cell shape.  What differs is one
`kz_H` / `ez_seq_left` wrapper per premise and nothing else; the loop is walked once, in
`GroverAncilla`. -/
theorem ez_recordBandAtWiresH {genv : GadgetEnv} {dim : Nat}
    (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (iv : String) (nE qE cE : GExpr) (wire : Nat → Nat) (R : Nat)
    (hQ : ∀ x : Nat, qE.eval ((iv, x) :: env) aenv = wire x)
    (hCe : ∀ x : Nat, cE.eval ((iv, x) :: env) aenv = R + x)
    (hinj : ∀ a b : Nat, a < nE.eval env aenv → b < nE.eval env aenv →
      a ≠ b → wire a ≠ wire b)
    (hband : ∀ a b : Nat, a < nE.eval env aenv → b < nE.eval env aenv →
      off + wire a ≠ R + b)
    (i : Nat) (hi : i < nE.eval env aenv) :
    EZ dim (off + wire i) (R + i) aenv envL off
      (elabAt genv aenv (g + 5) env
        (Circ.forRange iv (.lit 0) nE (Circ.seq (Circ.H qE) (Circ.mzInto qE cE)))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine ez_unrollAsc_release _ i (by simpa using! hi) ?_ ?_ ?_
  · -- trip `i` releases wire `off + wire i`; its `H` only touches that same wire.
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, Circ.mzInto,
      FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    refine ez_seq_left (kz_H aenv envL off _ ?_) ?_
    · show R + i ≠ off + qE.eval ((iv, 0 + i) :: env) aenv
      -- `Nat.zero_add` is a real step: `wire (0 + i)` and `wire i` are distinct atoms to
      --   `omega`, which does not reduce under an opaque `wire`.
      rw [hQ, Nat.zero_add]; exact fun hh => hband i i hi hi hh.symm
    · show EZ dim (off + wire i) (R + i) aenv envL off (Circ.mzInto _ _)
      refine ez_mzInto_at aenv envL off _ _ _ _ ?_ ?_ ?_
      · show off + qE.eval ((iv, 0 + i) :: env) aenv = off + wire i
        rw [hQ, Nat.zero_add]
      · show cE.eval ((iv, 0 + i) :: env) aenv = R + i
        rw [hCe]; omega
      · exact hband i i hi hi
  · -- trips above `i` leave wire `off + wire i` alone — `hinj`, now also for the `H`.
    intro j hij hjm
    have hjn : 0 + j < nE.eval env aenv := by
      have : (GExpr.lit 0).eval env aenv = 0 := rfl
      omega
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, Circ.mzInto,
      FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    refine kz_seq (kz_H aenv envL off _ ?_)
      (kz_seq (kz_measure aenv envL off _ _ ?_ ?_) (kz_cif ?_ (kz_X aenv envL off _ ?_)))
    · show off + wire i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]
      exact fun hh => hinj i (0 + j) hi hjn (by omega) (by omega)
    · show off + wire i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]
      exact fun hh => hinj i (0 + j) hi hjn (by omega) (by omega)
    · show off + wire i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; exact hband i (0 + j) hi hjn
    · show off + wire i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; exact hband i (0 + j) hi hjn
    · show off + wire i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]
      exact fun hh => hinj i (0 + j) hi hjn (by omega) (by omega)
  · -- trips below `i` leave the slot `R + i` alone — pure `hband`, the `H` included.
    intro j hji
    have hjn : 0 + j < nE.eval env aenv := by omega
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, Circ.mzInto,
      FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    refine kz_seq (kz_H aenv envL off _ ?_)
      (kz_seq (kz_measure aenv envL off _ _ ?_ ?_) (kz_cif ?_ (kz_X aenv envL off _ ?_)))
    · show R + i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]; exact fun hh => hband (0 + j) i hjn hi hh.symm
    · show R + i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]; exact fun hh => hband (0 + j) i hjn hi hh.symm
    · show R + i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; omega
    · show R + i ≠ cE.eval ((iv, 0 + j) :: env) aenv
      rw [hCe]; omega
    · show R + i ≠ off + qE.eval ((iv, 0 + j) :: env) aenv
      rw [hQ]; exact fun hh => hband (0 + j) i hjn hi hh.symm

/-- **The readout band releases wire `off + (B + i)` — the based form.**

The loop `for 0 ≤ i < nE: measure qE -> c[cE]; when c[cE]: X(qE)` leaves the measured wire at `|0⟩`,
from every input state clean at that wire's own record slot.  `qE` and `cE` are arbitrary index
expressions, constrained only to walk the two bands at unit stride (`hQ`/`hCe`).

**The base had to be a term, not the `off` shift, and that is why this lemma exists.**  The
first version of this file measured the bare loop variable (`Circ.mzInto (.var "i") …`), which is
Grover's readout — its band starts at `0`.  `Shor.prog`'s `measurePhase` measures `base + i`, and
`off` cannot absorb that: `off` is the wire shift `toBaseCom` applies to the whole lowered circuit,
so moving `base` into it would move the record slot too, and the record index is deliberately not
shifted (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`).  The base belongs in the
GExpr, where the parse puts it.

The three premises of `ez_unrollAsc_release`, discharged:
  * trip `i` establishes — that is `FormalRV.Examples.MeasAdder.Ancilla.ez_mzInto`, i.e. the surface
    statement pair;
  * trips `j > i` preserve the wire — they name `B + j` and `R + j`, neither of which is `B + i`;
  * trips `j < i` preserve the slot — they name `B + j` and `R + j`, neither of which is `R + i`.
All three are `omega` once `hband` separates the two bands. -/
theorem ez_recordBandAt {genv : GadgetEnv} {dim : Nat}
    (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE qE cE : GExpr) (B R : Nat)
    (hQ : ∀ x : Nat, qE.eval (("i", x) :: env) aenv = B + x)
    (hCe : ∀ x : Nat, cE.eval (("i", x) :: env) aenv = R + x)
    (hband : ∀ a b : Nat, a < nE.eval env aenv → b < nE.eval env aenv →
      off + (B + a) ≠ R + b)
    (i : Nat) (hi : i < nE.eval env aenv) :
    EZ dim (off + (B + i)) (R + i) aenv envL off
      (elabAt genv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE (Circ.mzInto qE cE))) :=
  ez_recordBandAtWires (genv := genv) (dim := dim) aenv env envL g off "i" nE qE cE
    -- Not `by omega`: the goal is the beta-redex `(fun x => B + x) a ≠ (fun x => B + x) b`, and
    --   `omega` does not beta-reduce, so it sees two opaque atoms.  `Nat.add_left_cancel` unifies
    --   up to defeq and needs no reduction step.
    (fun x => B + x) R hQ hCe (fun _ _ _ _ hne hh => hne (Nat.add_left_cancel hh)) hband i hi

/-- **The readout band releases wire `off + i`** — Grover's shape, where the band starts
at `0` and the loop measures the bare index.

**This is `ez_recordBandAt` at `qE := .var "i"`, `B := 0`, and it is derived, not re-proved.**
The two shapes are one rule; keeping a second induction here would be the `one-canonical-proof-path`
mistake in miniature.  `0 + a` is not defeq to `a` (`Nat.add` recurses on its second argument), so
the `simpa`s below are real steps, not cosmetics. -/
theorem ez_recordBand {genv : GadgetEnv} {dim : Nat}
    (aenv : ArrEnv) (env envL : VarEnv) (g off : Nat)
    (nE recE : GExpr) (R : Nat)
    (hR : ∀ x : Nat, recE.eval (("i", x) :: env) aenv = R)
    (hband : ∀ a b : Nat, a < nE.eval env aenv → b < nE.eval env aenv → off + a ≠ R + b)
    (i : Nat) (hi : i < nE.eval env aenv) :
    EZ dim (off + i) (R + i) aenv envL off
      (elabAt genv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))) := by
  have h := ez_recordBandAt (genv := genv) (dim := dim) aenv env envL g off nE
    (.var "i") (recE.add (.var "i")) 0 R
    (fun x => by simp [nexpr_eval])
    (fun x => by simp [nexpr_eval, hR])
    (fun a b ha hb => by simpa using hband a b ha hb) i hi
  simpa using h

/-- **The `hband` hypothesis had to be band-bounded, and the unbounded form was vacuous.**

`ez_recordBand` was first written with `hband : ∀ a b, off + a ≠ R + b` — no bounds — and that
version is unsatisfiable at exactly the parameters it exists to serve: Grover has `off = 0` and
`R = rec + n`, so `a := rec + n, b := 0` reads `rec + n ≠ rec + n`.  A theorem whose hypothesis no
instance can meet proves nothing about any program, and it would have compiled and verified clean.

This is the satisfiability witness, so the bounded form is not merely weaker — it is reachable.
Grover's own precondition supplies it: the readout band is `[0, n)`, the record band is
`[rec + n, rec + 2n)`, and `GroverW.hanc`/`hrec` put `n ≤ anc ≤ rec`. -/
theorem grover_hband_is_satisfiable (n anc rec : Nat) (hanc : n ≤ anc)
    (hrec : anc + (n - 2) ≤ rec) :
    ∀ a b : Nat, a < n → b < n → 0 + a ≠ (rec + n) + b := by
  intro a b ha _ h
  omega

/-- **The input band is released — the last per-wire fact the parsed `ensures` was waiting on.**

`FormalRV/Examples/Grover/GroverLegacy.prog` reads `ensures {{ |0⟩_q[0, rec + n) }}` and records it
as stated, not proved, with `grover_A_holds` supplying "the ancilla third only".
`FormalRV/Examples/Grover/Parsed.lean` names what was left — the input band `[0, n)` — and
prescribes the fix: `kz_groverProg`'s first two factors with `hr` dropped.  That is
`kz_groverIterations`, and this is the assembly it exists for.

Three factors, composed by a rule, not by unfolding `c_eval`:
  * the slot `rec+n+i` starts clean               — `zeroAt_pureOf`, needs `rec+n+i < dim` from `hdim`;
  * `H` band and `k` iterations preserve it       — `kz_hBand` / `kz_groverIterations`, both applied
    at a record wire, which is exactly why `kz_groverIterations` carries no `hr`;
  * the readout loop releases wire `0+i` from it  — `ez_recordBand`.
`FormalRV.Examples.MeasAdder.Ancilla.cz_seq_right` welds them: `KZ` at the slot on the prefix, `CZc`
(= `EZ … 0`) on the suffix.  That rule is the one the second-rail merge left standing — using it
here is what makes this an instance of the release calculus rather than a fourth hand-rolled
composition.

`0 + i` is not defeq to `i`.  `Nat.add` recurses on its second argument, so `0 + i` does not
reduce; `ez_recordBand` releases wire `off + i` and the closing `rwa [Nat.zero_add]` is a real step.
A bare `exact` fails with a type mismatch — verified, not assumed.

The `show` is load-bearing: `rw [elab_seq]` cannot see through the `prog_def` constant
`groverProg` ("Did not find an occurrence of the pattern"), so the three-factor text must be spelled
out.  It is pinned by `Programs.grover_contains_the_diffusion`, which is `rfl`.

What this does **not** do: it does not discharge `FormalRV.Examples.Grover.Parsed.grover_A_parsed`.
That is a `specTriple`, routed through `Meaning.satisfiesWriter_ketConst_of_support`, and
`QParamMeaning` is not in this file's import closure. -/
theorem grover_zeroAt_inputs (dim n k s anc rec : Nat)
    (hW : GroverW dim n k s anc rec) (i : Nat) (hi : i < n)
    (C : BaseCom dim) (hC : groverLower dim n k s anc rec = some C) :
    ZeroAt dim i (c_eval C (pureOf dim (fun _ => false))) := by
  have hn := hW.hn
  have hanc := hW.hanc
  have hrec := hW.hrec
  have hdimW := hW.hdim
  have hsd : rec + n + i < dim := by omega
  have hez : CZc dim (0 + i) (rec + n + i) [] (groverEnv n k s anc rec)
      (elabAt groverGenv [] 32 (groverEnv n k s anc rec) groverProg) := by
    show CZc dim (0 + i) (rec + n + i) [] (groverEnv n k s anc rec)
      (elabAt groverGenv [] 32 (groverEnv n k s anc rec)
        (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "t" (.lit 0) (.var "k")
              (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
                ⨾ FormalRV.QParamSpec.Programs.groverDiffusion)
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))))
    -- 32 → 31 (H band) / 30 (iterations) / 30 (readout); lemma fuel shapes are `g+2`, `fu+15`,
    -- `g+5`.
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    refine cz_seq_right
      (kz_hBand [] (groverEnv n k s anc rec) (groverEnv n k s anc rec) 29 0 (GExpr.var "n") ?_)
      (cz_seq_right
        (kz_groverIterations (groverEnv n k s anc rec) (groverEnv n k s anc rec) 15
          hsd ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl))
        (ez_recordBand [] (groverEnv n k s anc rec) (groverEnv n k s anc rec) 25 0
          (GExpr.var "n") ((GExpr.var "rec").add (GExpr.var "n")) (rec + n)
          (fun _ => rfl) (grover_hband_is_satisfiable n anc rec hanc hrec) i hi))
    · intro w hw
      have hw' : w < n := hw
      show rec + n + i ≠ 0 + w
      omega
    · show 2 ≤ n; omega
    · show n ≤ anc; omega
    · show 0 + anc + (n - 2 - 1) < dim; omega
    · intro w hw
      have hw' : w < n := hw
      show rec + n + i ≠ 0 + w
      omega
  have hres := hez C hC (pureOf dim (fun _ => false))
    (zeroAt_pureOf dim (rec + n + i) _ hsd rfl)
  rwa [Nat.zero_add] at hres

/-- **The whole band `[0, rec+n)` — the band the `.prog`'s `ensures` actually names.**
Input band by the release above; `[n, rec+n)` by `grover_zeroAt_above_inputs`.  Two theorems, one
`by_cases`, and the `ensures` band is covered end to end at the per-wire level. -/
theorem grover_zeroAt_below_records (dim n k s anc rec : Nat)
    (hW : GroverW dim n k s anc rec) (q : Nat) (hq : q < rec + n)
    (C : BaseCom dim) (hC : groverLower dim n k s anc rec = some C) :
    ZeroAt dim q (c_eval C (pureOf dim (fun _ => false))) := by
  by_cases h : q < n
  · exact grover_zeroAt_inputs dim n k s anc rec hW q h C hC
  · exact grover_zeroAt_above_inputs dim n k s anc rec hW q (by omega) hq C hC

/-- **Control — not refusal-satisfiable, and attributable.**  A `∀ C, … = some C → …` is met by
refusal, so the lowering is exhibited first (`0 < comOps C`).  The witness is not rebuilt:
`FormalRV.Examples.Grover.Ancilla.grover_A_lowering_exists_at_n_four` already exhibits it at this
exact point. Wires `0..3` lie in `[0, n)`, which `grover_zeroAt_above_inputs` (`hlo : n ≤ q`) cannot
produce — that is what makes this control attributable to `grover_zeroAt_inputs` and not to §6b. -/
theorem grover_zeroAt_inputs_is_not_vacuous :
    ∃ C : BaseCom 16, groverLower 16 4 1 9 4 8 = some C ∧ 0 < comOps C
      ∧ ∀ i, i < 4 → ZeroAt 16 i (c_eval C (pureOf 16 (fun _ => false))) := by
  obtain ⟨C, hC, hops⟩ := grover_A_lowering_exists_at_n_four
  exact ⟨C, hC, hops, fun i hi => grover_zeroAt_inputs 16 4 1 9 4 8
    (FormalRV.Examples.Grover.Spec.GroverW.mk (by omega) (by norm_num) (by omega) (by omega)
      (by omega)) i hi C hC⟩

/-! ## §V. The verifier gate -/

#print axioms ez_mzInto_at
#print axioms ez_recordBandAt
#print axioms ez_recordBand
#print axioms grover_hband_is_satisfiable

#print axioms grover_zeroAt_inputs
#print axioms grover_zeroAt_below_records

#verify_clean FormalRV.Examples.Grover.Readout.ez_recordBandAt
#verify_clean FormalRV.Examples.Grover.Readout.ez_recordBand
#verify_clean FormalRV.Examples.Grover.Readout.grover_hband_is_satisfiable
#verify_clean FormalRV.Examples.Grover.Readout.grover_zeroAt_inputs
#verify_clean FormalRV.Examples.Grover.Readout.grover_zeroAt_below_records
#verify_clean FormalRV.Examples.Grover.Readout.grover_zeroAt_inputs_is_not_vacuous

end FormalRV.Examples.Grover.Readout
