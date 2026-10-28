import FormalRV.Examples.Grover.GadgetSpec.NonVacuity

/-!
# Grover spec: the record-band marginals at k = 0 and k = 1

This part computes the two record-band marginals that `grover_N_of_k0_and_k1` takes as hypotheses,
by `c_eval` on the lowered `BaseCom`. `gN_k0_reads` shows that at `k = 0` the marginal is `1/4`;
`gN_k1_lower` pins the `k = 1` lowering, the `gk1_*` four-coefficient calculus steps through its twelve
gates, and `gN_k1_reads` shows that the marginal is `1`. `grover_N_holds` discharges `grover_N`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

open Matrix

/-! ## §17. `hk0` is discharged — the `k = 0` record-band marginal is exactly `1/4`.

The path is `Circ --elabAt--> Circ --toBaseCom--> BaseCom --c_eval--> DensityMat`, read off with
§3's `readsProb`; there is no second semantics, and the value is computed, not assumed.

Non-vacuity.  The hypothesis `groverLower 6 2 0 3 2 2 = some C` is satisfiable and satisfied —
`gN_lower` (§15) exhibits the term, `gN_k0_exists` the existential — so there is no
`∀ C, refused → _` vacuity.  The record band is written: if it were not, the marginal would be `0`
(both record projectors would kill every label), not `1/4`.

Scope.  `(dim, n, k, s, anc, rec) = (6, 2, 0, 3, 2, 2)` is `groverNmoves`'s own configuration and
satisfies `GroverW` (its five fields are `k`-independent; cf. `grover_W_is_inhabited` at `k = 1`).
It is thin in two directions: at `n = 2` the AND chain, the `.inv` and every Toffoli are compiled
away, and at `k = 0` the Grover loop makes zero trips.  What is verified is exactly `H 0 ⨾ H 1`
followed by the two `mzInto` cells at `(0,4)` and `(1,5)` — the uniform distribution measured into
the record band.  That is `hk0`, and it refutes `groverNfalse_S_shifted`
(`1/4 ≠ 1 = groverProb 2 1`), but it consumes no oracle, no diffusion and no `mcz`; those are in
`hk1` (the `k = 1` marginal `= 1`, the next §17).  At `n = 2` the ancilla band
`[anc, anc + (n−2)) = [2, 2)` is empty, and wires `2`, `3` are never touched. -/

-- The only basis labels the `k = 0` run ever visits: inputs `0`, `1` and records `4`, `5`.
-- Wires `2` and `3` stay `false` throughout because nothing in the `k = 0` elaborate touches
-- them (the ancilla band is empty at `n = 2`).
private def gF (a b c d : Bool) : Nat → Bool :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 4 then c else if i = 5 then d else false

private theorem gF0 (a b c d : Bool) : gF a b c d 0 = a := rfl
private theorem gF1 (a b c d : Bool) : gF a b c d 1 = b := rfl
private theorem gF4 (a b c d : Bool) : gF a b c d 4 = c := rfl
private theorem gF5 (a b c d : Bool) : gF a b c d 5 = d := rfl

private theorem gU0 (a b c d x : Bool) : update (gF a b c d) 0 x = gF x b c d := by
  funext i; by_cases h : i = 0 <;> simp [update, gF, h]
private theorem gU1 (a b c d x : Bool) : update (gF a b c d) 1 x = gF a x c d := by
  funext i; by_cases h : i = 1 <;> simp [update, gF, h]
private theorem gU4 (a b c d x : Bool) : update (gF a b c d) 4 x = gF a b x d := by
  funext i; by_cases h : i = 4 <;> simp [update, gF, h]
private theorem gU5 (a b c d x : Bool) : update (gF a b c d) 5 x = gF a b c x := by
  funext i; by_cases h : i = 5 <;> simp [update, gF, h]

private theorem gFzero : (fun (_ : Nat) => false) = gF false false false false := by
  funext i; simp [gF]

-- `groverA`'s / `groverS`'s input state, relabelled into `gF`.
private theorem gPure0 : pureOf 6 (fun _ => false)
    = f_to_vec 6 (gF false false false false) * (f_to_vec 6 (gF false false false false))ᴴ := by
  rw [gFzero]
  rfl

-- SKIP is the identity channel — the fold seed of the lowered `forRange` and the false branch of
-- every lowered `.cif`; it appears THREE times in `gN_lower`'s term.
private theorem gCskip {dim : Nat} (ρ : DensityMat dim) :
    c_eval (Com.cskip : BaseCom dim) ρ = ρ := rfl

-- `(√2/2)² = 1/2` — the only real-analytic fact the section needs.
private theorem gRt : (((Real.sqrt 2 : ℝ) : ℂ) / 2) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 1/2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  linear_combination h

-- The `mzInto` cell as the term `gN_lower` actually emits; definitionally equal to the shape
-- `gN_recCell_pure` (§15) is stated at, so `unfold gCell` feeds that lemma directly.
-- It was `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`; the `CNOT` copy-out is gone
--   because the measurement writes the record slot itself.
private noncomputable def gCell (q r : Nat) : BaseCom 6 :=
  Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
    (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip)

-- `gN_lower` with the two record cells named.  NOT a second lowering: the proof is literally
-- `gN_lower`, accepted at a definitionally equal type.
private theorem gN_lower' : groverLower 6 2 0 3 2 2 = some
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
      (Com.useq Com.cskip (Com.useq (Com.useq Com.cskip (gCell 0 4)) (gCell 1 5)))) :=
  gN_lower

-- ### §17.1 The H band — the state vector after `H 0 ⨾ H 1`, as an explicit linear combination.
-- Derived from `f_to_vec_H_uc_eval` (= `f_to_vec_H_proved`) twice; the `1/2` is `gRt`.
private theorem gHband :
    uc_eval (BaseUCom.H 1 : BaseUCom 6) * (uc_eval (BaseUCom.H 0 : BaseUCom 6)
        * f_to_vec 6 (gF false false false false))
      = (((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
        + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))) := by
  rw [f_to_vec_H_uc_eval 6 0 (by norm_num), gF0, gU0, gU0]
  norm_num
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_H_uc_eval 6 1 (by norm_num), f_to_vec_H_uc_eval 6 1 (by norm_num),
    gF1, gF1, gU1, gU1, gU1, gU1]
  norm_num
  simp only [smul_smul, gRt]

-- ### §17.2 The first record cell, at `(q, r) = (0, 4)`.
-- The `1`-outcome branch: project wire `0` onto `|1⟩`, WRITE record `4` (the measurement's own
-- `X r`, where there used to be a `CNOT 0 4` copy), then reset wire `0` with `X`.
private theorem gVA :
    uc_eval (BaseUCom.X 0 : BaseUCom 6) * (uc_eval (BaseUCom.X 4 : BaseUCom 6)
        * (proj 0 6 true *
            (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
                + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
              + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
                + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false)))))))
      = ((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true true false)) := by
  have hx4 : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 4 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 4 (!(f 4))) :=
    fun f => f_to_vec_X_uc_eval 6 4 (by norm_num) f
  have hx : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 0 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 0 (!(f 0))) :=
    fun f => f_to_vec_X_uc_eval 6 0 (by norm_num) f
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 0 (by norm_num), gF0]
  norm_num
  simp only [hx4, hx, gF0, gF4, gU0, gU4]
  norm_num

-- The record slot `4` is still `|0⟩` when cell `(0,4)` runs — `gN_recCell_pure`'s
-- record-starts-at-|0⟩ contract, discharged at this state rather than assumed.
private theorem gVR :
    proj 4 6 true *
        (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
          + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))))) = 0 := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 4 (by norm_num), gF4]
  norm_num

-- The `0`-outcome branch of cell `(0,4)`: nothing happens, the other two labels survive.
private theorem gVB :
    proj 0 6 false *
        (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
          + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false)))))
      = ((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)) := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_false_on_f_to_vec 6 0 (by norm_num), gF0]
  norm_num

-- Cell `(0,4)` on the H-band state.  The output is a MIXTURE — a sum of two pure outer products —
-- which is why §17.3 has to be pushed through `BaseCom.c_eval_add`.
private theorem gCellA :
    c_eval (gCell 0 4)
        (((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
            + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))))
          * ((((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
            + (((1/2 : ℂ) • f_to_vec 6 (gF true false false false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF true true false false))))ᴴ)
      = (((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true true false)))
          * (((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true true false)))ᴴ
        + (((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))
          * (((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true false false)))ᴴ := by
  unfold gCell
  rw [gN_recCell_pure 0 4 (by norm_num) (by norm_num) _ gVR, gVA, gVB]

-- ### §17.3 The second record cell, at `(q, r) = (1, 5)` — ∀-parametric in the record-4 bit `c`,
-- so one lemma serves both branches the first cell produced.
private theorem gStep2 (c : Bool) :
    uc_eval (BaseUCom.X 1 : BaseUCom 6) * (uc_eval (BaseUCom.X 5 : BaseUCom 6)
        * (proj 1 6 true *
            (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
              + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))))
      = (1/2 : ℂ) • f_to_vec 6 (gF false false c true) := by
  have hx5 : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 5 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 5 (!(f 5))) :=
    fun f => f_to_vec_X_uc_eval 6 5 (by norm_num) f
  have hx : ∀ f : Nat → Bool, uc_eval (BaseUCom.X 1 : BaseUCom 6) * f_to_vec 6 f
      = f_to_vec 6 (update f 1 (!(f 1))) :=
    fun f => f_to_vec_X_uc_eval 6 1 (by norm_num) f
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 1 (by norm_num), gF1]
  norm_num
  simp only [hx5, hx, gF1, gF5, gU1, gU5]
  norm_num

-- Record slot `5` is still `|0⟩` when cell `(1,5)` runs — the same contract, on either branch the
-- first cell produced (`c` is the record-4 bit and is irrelevant here).
private theorem gStep2R (c : Bool) :
    proj 5 6 true *
        (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false))) = 0 := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_true_on_f_to_vec 6 5 (by norm_num), gF5]
  norm_num

-- The `0`-outcome branch of cell `(1,5)`.
private theorem gStep2' (c : Bool) :
    proj 1 6 false *
        (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
          + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))
      = (1/2 : ℂ) • f_to_vec 6 (gF false false c false) := by
  simp only [Matrix.mul_add, Matrix.mul_smul, proj_false_on_f_to_vec 6 1 (by norm_num), gF1]
  norm_num

-- Cell `(1,5)` on either branch.  Each pure input splits into two pure outputs, so the run's final
-- state is a FOUR-term mixture.
private theorem gCell2 (c : Bool) :
    c_eval (gCell 1 5)
        ((((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))
          * (((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
            + ((1/2 : ℂ) • f_to_vec 6 (gF false true c false)))ᴴ)
      = ((1/2 : ℂ) • f_to_vec 6 (gF false false c true))
            * ((1/2 : ℂ) • f_to_vec 6 (gF false false c true))ᴴ
        + ((1/2 : ℂ) • f_to_vec 6 (gF false false c false))
            * ((1/2 : ℂ) • f_to_vec 6 (gF false false c false))ᴴ := by
  unfold gCell
  rw [gN_recCell_pure 1 5 (by norm_num) (by norm_num) _ (gStep2R c), gStep2, gStep2']

-- ### §17.4 The whole `k = 0` run, as one equation.  An equal mixture of four computational basis
-- states; the record band `(4,5)` carries a faithful copy of the (measured) input band.  This is
-- the program's OWN lowering — `gN_lower'` is `gN_lower`.
private theorem gN_k0_state :
    c_eval (Com.useq
        (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
        (Com.useq Com.cskip (Com.useq (Com.useq Com.cskip (gCell 0 4)) (gCell 1 5))) : BaseCom 6)
      (pureOf 6 (fun _ => false))
      = (((1/2 : ℂ) • f_to_vec 6 (gF false false true true))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false true true))ᴴ
            + ((1/2 : ℂ) • f_to_vec 6 (gF false false true false))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false true false))ᴴ)
        + (((1/2 : ℂ) • f_to_vec 6 (gF false false false true))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false false true))ᴴ
            + ((1/2 : ℂ) • f_to_vec 6 (gF false false false false))
              * ((1/2 : ℂ) • f_to_vec 6 (gF false false false false))ᴴ) := by
  simp only [FormalRV.Framework.BaseCom.c_eval_useq, gCskip]
  rw [gPure0, FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure, FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure, gHband, gCellA,
    FormalRV.Framework.BaseCom.c_eval_add, gCell2, gCell2]

-- ### §17.5 The read-off.  `recProj 6 4 2 3 = P₄(1)·P₅(1)` (both bits of `s = 3` are set), so a
-- label contributes its full weight `1/4` when BOTH record bits are set and `0` otherwise.  `a`
-- and `b` (the input wires) are free: the read-off is blind to them, which is exactly what makes
-- the record band the observable.
private theorem gTrTerm (a b c d : Bool) :
    Matrix.trace ((proj 4 6 true * proj 5 6 true)
        * (((1/2 : ℂ) • f_to_vec 6 (gF a b c d)) * (((1/2 : ℂ) • f_to_vec 6 (gF a b c d))ᴴ)))
      = if (c && d) then (1/4 : ℂ) else 0 := by
  have hsm : ((1/2 : ℂ) • f_to_vec 6 (gF a b c d)) * (((1/2 : ℂ) • f_to_vec 6 (gF a b c d))ᴴ)
      = (1/4 : ℂ) • (f_to_vec 6 (gF a b c d) * (f_to_vec 6 (gF a b c d))ᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [hsm, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_assoc (proj 4 6 true) (proj 5 6 true),
    ← Matrix.mul_assoc (proj 5 6 true), proj_true_on_f_to_vec 6 5 (by norm_num), gF5]
  cases d with
  | false => simp
  | true =>
    simp only [if_pos]
    rw [← Matrix.mul_assoc, proj_true_on_f_to_vec 6 4 (by norm_num), gF4]
    cases c with
    | false => simp
    | true =>
      simp only [if_pos]
      have ht : Matrix.trace (f_to_vec 6 (gF a b true true)
          * (f_to_vec 6 (gF a b true true))ᴴ) = 1 :=
        FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf 6 (gF a b true true)
      rw [ht]
      norm_num

-- `hk0` — the `k = 0` record-band marginal is exactly `1/4`.  This is hypothesis `hk0` of
-- `grover_N_of_k0_and_k1` (§15), character-identical to its binder, discharged.  It is also the
-- refutation of `groverNfalse_S_shifted` at this parameter point: `1/4 ≠ 1 = groverProb 2 1`.
-- It does NOT touch `hk1`, which needs the oracle, the diffusion and the `mcz` phase kick.
theorem gN_k0_reads : ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
    readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = (1/4 : ℂ) := by
  intro C hC
  have hCeq : C = Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
      (Com.useq Com.cskip (Com.useq (Com.useq Com.cskip (gCell 0 4)) (gCell 1 5))) :=
    Option.some.inj (hC.symm.trans gN_lower')
  subst hCeq
  have hrec : recProj 6 4 2 3 = proj 4 6 true * proj 5 6 true := by
    show (1 : Square 6) * proj 4 6 true * proj 5 6 true = _
    rw [Matrix.one_mul]
  show Matrix.trace (recProj 6 4 2 3 * _) = _
  rw [hrec, gN_k0_state]
  simp only [Matrix.mul_add, Matrix.trace_add, gTrTerm]
  norm_num

-- `grover_N` now has exactly ONE open obligation, not two: the `k = 1` marginal alone.
-- Elaborated with the NAMED theorem `gN_k0_reads` (the draft's caveat about a hypothesis stand-in
-- is refuted); `#verify_clean` accepts it.
theorem grover_N_of_k1
    (hk1 : ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1) :
    grover_N :=
  grover_N_of_k0_and_k1 gN_k0_reads hk1

#verify_clean FormalRV.Examples.Grover.Spec.gN_k0_reads
#verify_clean FormalRV.Examples.Grover.Spec.grover_N_of_k1


/-! ## §17. `hk1` — the `k = 1` marginal is exactly `1`.  `gN_k1_reads` is discharged.

AT `n = 2`, `s = 3`, `k = 1` GROVER IS EXACT.  The state reaching the record band is `−|11⟩` on
wires `0,1` — a global sign, which `v * vᴴ` cancels — so the record band writes `|11⟩` onto wires
`4,5` and `readsProb 6 4 2 3` is `1` on the nose.

WHAT IS PROVED, AND ON WHICH RAIL.  Nothing here evaluates a circuit by a second route:
`gN_k1_lower` pins the `k = 1` lowering by `rfl` (exactly as §15's `gN_lower` does for `k = 0`),
and every step below is `c_eval` on that `BaseCom`, through §15's `FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure` /
`gN_recCell_pure` and the SHIPPED `f_to_vec_*` basis-action lemmas of `Core/PadAction`.

THE CIRCUIT IS READ OFF THE LOWERING, NOT ASSUMED.  `gN_k1_lower`'s `rfl` is what says the
`s = 3` X-mask is EMPTY (both bits of `3` are set), that `mcz` at `n = 2` is the bare
`CZ 0 1` branch — i.e. `BaseUCom.controlled_Rz 0 1 (−π/2⁰)`, §16's `lower_ctrl_Rz_eq` arm, with no
AND chain and no ancilla — and that the `k`-loop makes exactly one trip.

`−π/2⁰ = −π` gives `exp(iλ) = −1`, so the emitted five-gate ABC term is EXACTLY `diag(1,1,1,−1)`
with NO leftover global phase (`gk1_CZ_gen`).  That is a fact about the repo's `Rz θ = diag(1,e^{iθ})`
convention, and it is compiled here rather than asserted.
-/

/-! #### §17.1 The two-qubit basis labels, as functions `Nat → Bool` -/

/-- Basis label: wire `0 ↦ b0`, wire `1 ↦ b1`, every other wire `|0⟩`. -/
def gk1_gb (b0 b1 : Bool) : Nat → Bool :=
  fun i => if i = 0 then b0 else if i = 1 then b1 else false

theorem gk1_gb0 (b0 b1 : Bool) : gk1_gb b0 b1 0 = b0 := rfl

theorem gk1_gb1 (b0 b1 : Bool) : gk1_gb b0 b1 1 = b1 := rfl

theorem gk1_upd0 (b0 b1 x : Bool) : update (gk1_gb b0 b1) 0 x = gk1_gb x b1 := by
  funext i; by_cases h : i = 0 <;> simp [update, gk1_gb, h]

theorem gk1_upd1 (b0 b1 x : Bool) : update (gk1_gb b0 b1) 1 x = gk1_gb b0 x := by
  funext i; by_cases h : i = 1 <;> simp [update, gk1_gb, h]

theorem gk1_gb_ff : (fun _ => false) = gk1_gb false false := by
  funext i; simp [gk1_gb]

/-- After the FIRST record cell: wire `0` reset, wire `1` still set, record wire `4` written. -/
def gk1_g1 : Nat → Bool := fun i => if i = 1 then true else if i = 4 then true else false

/-- After the SECOND record cell: the input band is clean and the record band reads `s = 3`. -/
def gk1_g2 : Nat → Bool := fun i => if i = 4 then true else if i = 5 then true else false

/-! #### §17.2 The Hadamard leaf, with the sign branch already resolved

`f_to_vec_H_uc_eval` carries an `if f n then -1 else 1`; these two split it once so that the
four-term calculus below never has to. -/

theorem gk1_H_false (dim n : Nat) (h : n < dim) (f : Nat → Bool) (hf : f n = false) :
    uc_eval (BaseUCom.H n : BaseUCom dim) * f_to_vec dim f
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f n false)
        + (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f n true) := by
  rw [f_to_vec_H_uc_eval dim n h f, hf]; norm_num

theorem gk1_H_true (dim n : Nat) (h : n < dim) (f : Nat → Bool) (hf : f n = true) :
    uc_eval (BaseUCom.H n : BaseUCom dim) * f_to_vec dim f
      = (Real.sqrt 2 / 2 : ℂ) • f_to_vec dim (update f n false)
        + (-(Real.sqrt 2 / 2 : ℂ)) • f_to_vec dim (update f n true) := by
  rw [f_to_vec_H_uc_eval dim n h f, hf]; norm_num

/-! #### §17.3 A four-coefficient calculus on the two-qubit subspace of `Fin (2^6)`

The whole `n = 2` computation lives in the span of four `f_to_vec 6` labels inside a
64-dimensional space.  `gk1_st a b c d` is that span, written as an explicit combination — never as
a tensor factorisation, which the repo's `pad_u` layer does not offer. -/

/-- `a|00⟩ + b|01⟩ + c|10⟩ + d|11⟩` on wires `0,1`, all other wires `|0⟩`. -/
noncomputable def gk1_st (a b c d : ℂ) : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ :=
  a • f_to_vec 6 (gk1_gb false false) + b • f_to_vec 6 (gk1_gb false true)
    + c • f_to_vec 6 (gk1_gb true false) + d • f_to_vec 6 (gk1_gb true true)

theorem gk1_st_congr {a b c d a' b' c' d' : ℂ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    gk1_st a b c d = gk1_st a' b' c' d' := by rw [ha, hb, hc, hd]

theorem gk1_stH0 (a b c d : ℂ) :
    uc_eval (BaseUCom.H 0 : BaseUCom 6) * gk1_st a b c d
      = gk1_st ((Real.sqrt 2 / 2 : ℂ) * (a + c)) ((Real.sqrt 2 / 2 : ℂ) * (b + d))
          ((Real.sqrt 2 / 2 : ℂ) * (a - c)) ((Real.sqrt 2 / 2 : ℂ) * (b - d)) := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    gk1_H_false 6 0 (by norm_num) (gk1_gb false false) rfl,
    gk1_H_false 6 0 (by norm_num) (gk1_gb false true) rfl,
    gk1_H_true 6 0 (by norm_num) (gk1_gb true false) rfl,
    gk1_H_true 6 0 (by norm_num) (gk1_gb true true) rfl, gk1_upd0]
  module

theorem gk1_stH1 (a b c d : ℂ) :
    uc_eval (BaseUCom.H 1 : BaseUCom 6) * gk1_st a b c d
      = gk1_st ((Real.sqrt 2 / 2 : ℂ) * (a + b)) ((Real.sqrt 2 / 2 : ℂ) * (a - b))
          ((Real.sqrt 2 / 2 : ℂ) * (c + d)) ((Real.sqrt 2 / 2 : ℂ) * (c - d)) := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    gk1_H_false 6 1 (by norm_num) (gk1_gb false false) rfl,
    gk1_H_true 6 1 (by norm_num) (gk1_gb false true) rfl,
    gk1_H_false 6 1 (by norm_num) (gk1_gb true false) rfl,
    gk1_H_true 6 1 (by norm_num) (gk1_gb true true) rfl, gk1_upd1]
  module

theorem gk1_stX0 (a b c d : ℂ) :
    uc_eval (BaseUCom.X 0 : BaseUCom 6) * gk1_st a b c d = gk1_st c d a b := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_X_uc_eval 6 0 (by norm_num), gk1_gb0, Bool.not_false, Bool.not_true, gk1_upd0]
  module

theorem gk1_stX1 (a b c d : ℂ) :
    uc_eval (BaseUCom.X 1 : BaseUCom 6) * gk1_st a b c d = gk1_st b a d c := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_X_uc_eval 6 1 (by norm_num), gk1_gb1, Bool.not_false, Bool.not_true, gk1_upd1]
  module

/-- **THE LOWERED `CZ` IS EXACTLY `diag(1,1,1,−1)`.**  The lowering emits
`BaseUCom.controlled_Rz 0 1 (−(π/2⁰))` (§16's `lower_ctrl_Rz_eq` arm); the repo's convention
`Rz θ = diag(1, e^{iθ})` makes the five-gate ABC term a genuine controlled phase `e^{iλ}` with NO
residual global phase, and at `λ = −π` that phase is `−1`. -/
theorem gk1_CZ_gen (f : Nat → Bool) :
    uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom 6)
        * f_to_vec 6 f
      = (if f 0 = true ∧ f 1 = true then (-1 : ℂ) else 1) • f_to_vec 6 f := by
  have key : uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom 6)
        * f_to_vec 6 f
      = (if f 0 = true ∧ f 1 = true then
            Complex.exp (((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I) else 1)
          • f_to_vec 6 f :=
    FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct 6 0 1 (by norm_num) (by norm_num)
      (by norm_num) (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) f
  rw [key]
  congr 2
  have h : ((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I
      = -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem gk1_stCZ (a b c d : ℂ) :
    uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom 6)
        * gk1_st a b c d
      = gk1_st a b c (-d) := by
  simp only [gk1_st, Matrix.mul_add, Matrix.mul_smul, gk1_CZ_gen]
  norm_num [gk1_gb]

/-! #### §17.4 The twelve gates, one `gk1_st` step each

Read against `gN_k1_lower`: `H0 H1` (opening band), `CZ` (the oracle — its two X-masks are EMPTY
at `s = 3`), then the diffusion `H0 H1 X0 X1 CZ X0 X1 H0 H1`.  Twelve unitaries, no ancilla, no
Toffoli — which is exactly what `n = 2` compiles to. -/

theorem gk1_v1 : uc_eval (BaseUCom.H 0 : BaseUCom 6) * gk1_st 1 0 0 0
    = gk1_st (Real.sqrt 2 / 2 : ℂ) 0 (Real.sqrt 2 / 2 : ℂ) 0 := by
  rw [gk1_stH0]; exact gk1_st_congr (by ring) (by ring) (by ring) (by ring)

theorem gk1_v2 : uc_eval (BaseUCom.H 1 : BaseUCom 6)
      * gk1_st (Real.sqrt 2 / 2 : ℂ) 0 (Real.sqrt 2 / 2 : ℂ) 0
    = gk1_st (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  rw [gk1_stH1]
  exact gk1_st_congr (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)

theorem gk1_v3 : uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom 6) * gk1_st (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    = gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stCZ]

theorem gk1_v4 : uc_eval (BaseUCom.H 0 : BaseUCom 6)
      * gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st (Real.sqrt 2 / 2 : ℂ) 0 0 (Real.sqrt 2 / 2 : ℂ) := by
  rw [gk1_stH0]; exact gk1_st_congr (by ring) (by ring) (by ring) (by ring)

theorem gk1_v5 : uc_eval (BaseUCom.H 1 : BaseUCom 6)
      * gk1_st (Real.sqrt 2 / 2 : ℂ) 0 0 (Real.sqrt 2 / 2 : ℂ)
    = gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stH1]
  exact gk1_st_congr (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)
    (by linear_combination (1 / 4 : ℂ) * sqrt2_mul_sqrt2)
    (by linear_combination (-1 / 4 : ℂ) * sqrt2_mul_sqrt2)

theorem gk1_v6 : uc_eval (BaseUCom.X 0 : BaseUCom 6)
      * gk1_st (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2) := by
  rw [gk1_stX0]

theorem gk1_v7 : uc_eval (BaseUCom.X 1 : BaseUCom 6)
      * gk1_st (1 / 2) (-(1 / 2)) (1 / 2) (1 / 2)
    = gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (1 / 2) := by
  rw [gk1_stX1]

theorem gk1_v8 : uc_eval (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
      : BaseUCom 6) * gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (1 / 2)
    = gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stCZ]

theorem gk1_v9 : uc_eval (BaseUCom.X 0 : BaseUCom 6)
      * gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st (1 / 2) (-(1 / 2)) (-(1 / 2)) (1 / 2) := by
  rw [gk1_stX0]

theorem gk1_v10 : uc_eval (BaseUCom.X 1 : BaseUCom 6)
      * gk1_st (1 / 2) (-(1 / 2)) (-(1 / 2)) (1 / 2)
    = gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2)) := by
  rw [gk1_stX1]

theorem gk1_v11 : uc_eval (BaseUCom.H 0 : BaseUCom 6)
      * gk1_st (-(1 / 2)) (1 / 2) (1 / 2) (-(1 / 2))
    = gk1_st 0 0 (-(Real.sqrt 2 / 2 : ℂ)) (Real.sqrt 2 / 2 : ℂ) := by
  rw [gk1_stH0]; exact gk1_st_congr (by ring) (by ring) (by ring) (by ring)

theorem gk1_v12 : uc_eval (BaseUCom.H 1 : BaseUCom 6)
      * gk1_st 0 0 (-(Real.sqrt 2 / 2 : ℂ)) (Real.sqrt 2 / 2 : ℂ)
    = gk1_st 0 0 0 (-1) := by
  rw [gk1_stH1]
  exact gk1_st_congr (by ring) (by ring) (by ring)
    (by linear_combination (-1 / 2 : ℂ) * sqrt2_mul_sqrt2)

/-! #### §17.5 The endpoints: `|0…0⟩` in, and the global `−1` that `v * vᴴ` cancels -/

theorem gk1_init : pureOf 6 (fun _ => false) = gk1_st 1 0 0 0 * (gk1_st (1 : ℂ) 0 0 0)ᴴ := by
  have h : gk1_st (1 : ℂ) 0 0 0 = f_to_vec 6 (gk1_gb false false) := by simp [gk1_st]
  rw [h, gk1_gb_ff]
  rfl

/-- **THE GLOBAL SIGN IS HARMLESS — COMPILED, NOT ASSERTED.**  The diffusion is
`−(2|ψ⟩⟨ψ| − I)`, so the state reaching the record band is `−|11⟩`; `v * vᴴ` is blind to it. -/
theorem gk1_final : gk1_st (0 : ℂ) 0 0 (-1) * (gk1_st (0 : ℂ) 0 0 (-1))ᴴ
    = f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ := by
  have h : gk1_st (0 : ℂ) 0 0 (-1) = (-1 : ℂ) • f_to_vec 6 (gk1_gb true true) := by
    simp [gk1_st]
  rw [h, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul]
  norm_num

/-! #### §17.6 The `k = 1` lowering, explicitly — the counterpart of §15's `gN_lower`

Every claim in §17 is about THIS term and nothing else.  `rfl` is what pins it. -/

theorem gk1_useq (c₁ c₂ : BaseCom 6) (ρ : DensityMat 6) :
    c_eval (Com.useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ) := rfl

theorem gk1_cskip (ρ : DensityMat 6) : c_eval (Com.cskip : BaseCom 6) ρ = ρ := rfl

/-- The opening / diffusion Hadamard band at `n = 2` — `cskip`-seeded, as every lowered
`forRange` is. -/
noncomputable def gN_k1_hband : BaseCom 6 :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1))

/-- The diffusion X band. -/
noncomputable def gN_k1_xband : BaseCom 6 :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.X 0))) (Com.embedU (BaseUCom.X 1))

/-- **THE ORACLE'S X-MASK AT `s = 3` IS EMPTY.**  Both bits of `3` are set, so
`ite (testBit 3 i) skip (X i)` takes the `skip` branch at `i = 0` and `i = 1`: three `cskip`s, no
`X`.  This is the mask, and it is the identity channel. -/
def gN_k1_mask : BaseCom 6 := Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip

/-- **`mcz` AT `n = 2` IS THE BARE `CZ 0 1`** — the `else` branch of its compile-time
`ite (nonzero (n−2))`.  No AND chain, no ancilla, no `.inv`.  `Circ.CZ 0 1 = .ctrl 0 (.Rz 1 0)`
lowers through the DEDICATED controlled-phase arm (§16's `lower_ctrl_Rz_eq`). -/
noncomputable def gN_k1_cz : BaseCom 6 :=
  Com.embedU (BaseUCom.controlled_Rz 0 1 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))

noncomputable def gN_k1_oracle : BaseCom 6 :=
  Com.useq gN_k1_mask (Com.useq gN_k1_cz gN_k1_mask)

noncomputable def gN_k1_diff : BaseCom 6 :=
  Com.useq gN_k1_hband
    (Com.useq gN_k1_xband (Com.useq gN_k1_cz (Com.useq gN_k1_xband gN_k1_hband)))

/-- The `k`-loop at `k = 1`: the `cskip` fold seed and EXACTLY ONE trip. -/
noncomputable def gN_k1_kloop : BaseCom 6 :=
  Com.useq Com.cskip (Com.useq gN_k1_oracle gN_k1_diff)

/-- One `Circ.mzInto q r` cell, lowered — the shape §15's `gN_recCell_pure` is stated at.
    It was `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`, the `Circ.mzRecord` shape. -/
noncomputable def gN_k1_reccell (q r : Nat) : BaseCom 6 :=
  Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
    (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip)

noncomputable def gN_k1_recband : BaseCom 6 :=
  Com.useq (Com.useq Com.cskip (gN_k1_reccell 0 4)) (gN_k1_reccell 1 5)

/-- **THE `k = 1` LOWERING.**  Counterpart of §15's `gN_lower`; `rfl`, so the decomposition
above is the lowering and not a description of it. -/
theorem gN_k1_lower : groverLower 6 2 1 3 2 2
    = some (Com.useq gN_k1_hband (Com.useq gN_k1_kloop gN_k1_recband)) := by rfl

/-! #### §17.7 The unitary prefix, the record band, and the read-off -/

/-- **THE STATE REACHING THE RECORD BAND IS `|11⟩`** (up to the global sign `gk1_final`
cancels).  Grover at `n = 2`, `k = 1` is EXACT — this is that sentence as a theorem on the
program's own lowering. -/
theorem gN_k1_prefix :
    c_eval gN_k1_kloop (c_eval gN_k1_hband (pureOf 6 (fun _ => false)))
      = f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ := by
  rw [gk1_init]
  simp only [gN_k1_kloop, gN_k1_hband, gN_k1_xband, gN_k1_oracle, gN_k1_diff, gN_k1_mask,
    gN_k1_cz, gk1_useq, gk1_cskip, FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure,
    gk1_v1, gk1_v2, gk1_v3, gk1_v4, gk1_v5, gk1_v6, gk1_v7, gk1_v8, gk1_v9, gk1_v10,
    gk1_v11, gk1_v12]
  exact gk1_final

theorem gN_k1_cell0 :
    c_eval (gN_k1_reccell 0 4)
        (f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ)
      = f_to_vec 6 gk1_g1 * (f_to_vec 6 gk1_g1)ᴴ := by
  simp only [gN_k1_reccell]
  -- the record slot `4` is clear on this state, which is `gN_recCell_pure`'s new hypothesis.
  rw [gN_recCell_pure 0 4 (by norm_num) (by norm_num) (f_to_vec 6 (gk1_gb true true))
        (f_to_vec_proj_neq 6 4 (by norm_num) true (gk1_gb true true) (by simp [gk1_gb])),
    f_to_vec_proj_eq 6 0 (by norm_num) true (gk1_gb true true) rfl,
    f_to_vec_proj_neq 6 0 (by norm_num) false (gk1_gb true true) (by simp [gk1_gb]),
    f_to_vec_X_uc_eval 6 4 (by norm_num),
    f_to_vec_X_uc_eval 6 0 (by norm_num)]
  have hu : update (update (gk1_gb true true) 4 (!((gk1_gb true true) 4))) 0
      (!((update (gk1_gb true true) 4 (!((gk1_gb true true) 4))) 0)) = gk1_g1 := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [update, gk1_gb, gk1_g1]
    · by_cases h4 : i = 4
      · subst h4; simp [update, gk1_gb, gk1_g1]
      · simp [update, gk1_gb, gk1_g1, h0, h4]
  rw [hu]
  simp

theorem gN_k1_cell1 :
    c_eval (gN_k1_reccell 1 5) (f_to_vec 6 gk1_g1 * (f_to_vec 6 gk1_g1)ᴴ)
      = f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ := by
  simp only [gN_k1_reccell]
  rw [gN_recCell_pure 1 5 (by norm_num) (by norm_num) (f_to_vec 6 gk1_g1)
        (f_to_vec_proj_neq 6 5 (by norm_num) true gk1_g1 (by simp [gk1_g1])),
    f_to_vec_proj_eq 6 1 (by norm_num) true gk1_g1 rfl,
    f_to_vec_proj_neq 6 1 (by norm_num) false gk1_g1 (by simp [gk1_g1]),
    f_to_vec_X_uc_eval 6 5 (by norm_num),
    f_to_vec_X_uc_eval 6 1 (by norm_num)]
  have hu : update (update gk1_g1 5 (!(gk1_g1 5))) 1
      (!((update gk1_g1 5 (!(gk1_g1 5))) 1)) = gk1_g2 := by
    funext i
    by_cases h1 : i = 1
    · subst h1; simp [update, gk1_g1, gk1_g2]
    · by_cases h5 : i = 5
      · subst h5; simp [update, gk1_g1, gk1_g2]
      · simp [update, gk1_g1, gk1_g2, h1, h5]
  rw [hu]
  simp

theorem gN_k1_recband_pure :
    c_eval gN_k1_recband (f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ)
      = f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ := by
  show c_eval (gN_k1_reccell 1 5)
      (c_eval (gN_k1_reccell 0 4)
        (c_eval Com.cskip
          (f_to_vec 6 (gk1_gb true true) * (f_to_vec 6 (gk1_gb true true))ᴴ))) = _
  rw [gk1_cskip, gN_k1_cell0, gN_k1_cell1]

theorem gN_k1_read : readsProb 6 4 2 3 (f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ) = 1 := by
  have hrec : recProj 6 4 2 3 = proj 4 6 true * proj 5 6 true := by
    show (1 : Square 6) * proj 4 6 true * proj 5 6 true = _
    rw [Matrix.one_mul]
  show Matrix.trace (recProj 6 4 2 3 * (f_to_vec 6 gk1_g2 * (f_to_vec 6 gk1_g2)ᴴ)) = 1
  rw [hrec, Matrix.mul_assoc, ← Matrix.mul_assoc (proj 5 6 true),
    f_to_vec_proj_eq 6 5 (by norm_num) true gk1_g2 rfl,
    ← Matrix.mul_assoc (proj 4 6 true),
    f_to_vec_proj_eq 6 4 (by norm_num) true gk1_g2 rfl]
  exact FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf 6 gk1_g2

/-! #### §17.8 `hk1` — discharged

This is EXACTLY hypothesis `hk1` of §15's `grover_N_of_k0_and_k1`.  One of the two obligations that
section left open is now closed; `hk0` (the `k = 0` marginal is `1/4`) remains. -/

theorem gN_k1_reads : ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
    readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1 := by
  intro C hC
  have hCT : C = Com.useq gN_k1_hband (Com.useq gN_k1_kloop gN_k1_recband) :=
    Option.some.inj (hC.symm.trans gN_k1_lower)
  subst hCT
  show readsProb 6 4 2 3
      (c_eval gN_k1_recband
        (c_eval gN_k1_kloop (c_eval gN_k1_hband (pureOf 6 (fun _ => false))))) = 1
  rw [gN_k1_prefix, gN_k1_recband_pure]
  exact gN_k1_read

/-- **WHAT IS LEFT.**  §15's `grover_N_of_k0_and_k1` took TWO hypotheses; one is now a theorem.
`grover_N` is reduced to `hk0` alone — the `k = 0` marginal, which `gN_lower` already exhibits as an
explicit `BaseCom`.  Stated so that the remaining obligation is a TYPE, not a sentence in a
docstring. -/
theorem gN_k1_grover_N_now_needs_only_k0
    (hk0 : ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = (1/4 : ℂ)) :
    grover_N :=
  grover_N_of_k0_and_k1 hk0 gN_k1_reads

#verify_clean FormalRV.Examples.Grover.Spec.gk1_gb0
#verify_clean FormalRV.Examples.Grover.Spec.gk1_gb1
#verify_clean FormalRV.Examples.Grover.Spec.gk1_upd0
#verify_clean FormalRV.Examples.Grover.Spec.gk1_upd1
#verify_clean FormalRV.Examples.Grover.Spec.gk1_gb_ff
#verify_clean FormalRV.Examples.Grover.Spec.gk1_H_false
#verify_clean FormalRV.Examples.Grover.Spec.gk1_H_true
#verify_clean FormalRV.Examples.Grover.Spec.gk1_st_congr
#verify_clean FormalRV.Examples.Grover.Spec.gk1_stH0
#verify_clean FormalRV.Examples.Grover.Spec.gk1_stH1
#verify_clean FormalRV.Examples.Grover.Spec.gk1_stX0
#verify_clean FormalRV.Examples.Grover.Spec.gk1_stX1
#verify_clean FormalRV.Examples.Grover.Spec.gk1_CZ_gen
#verify_clean FormalRV.Examples.Grover.Spec.gk1_stCZ
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v1
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v2
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v3
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v4
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v5
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v6
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v7
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v8
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v9
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v10
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v11
#verify_clean FormalRV.Examples.Grover.Spec.gk1_v12
#verify_clean FormalRV.Examples.Grover.Spec.gk1_init
#verify_clean FormalRV.Examples.Grover.Spec.gk1_final
#verify_clean FormalRV.Examples.Grover.Spec.gk1_useq
#verify_clean FormalRV.Examples.Grover.Spec.gk1_cskip
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_lower
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_prefix
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_cell0
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_cell1
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_recband_pure
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_read
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_reads
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_grover_N_now_needs_only_k0

/-
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  ASSEMBLY NOTE FOR THE LEAD

  PLACEMENT: paste this block into `FormalRV/Examples/Grover/GadgetSpec.lean` immediately before
  `end FormalRV.Examples.Grover.Spec` (currently line 2519).  It must sit AFTER `open Matrix` (line 1429,
  `ᴴ` is scoped notation) and AFTER §15 (`FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure`, `gN_recCell_pure`,
  `grover_N_of_k0_and_k1`).  NO new imports: everything used is already in the closure —
  `f_to_vec_H_uc_eval` / `f_to_vec_X_uc_eval` / `f_to_vec_CNOT_proved` / `f_to_vec_proj_eq` /
  `f_to_vec_proj_neq` (Core/PadAction + Core/GateDecompositions),
  `FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct` (QPE/ControlledGates), and
  `CircBornRail.trace_pureOf`.

  VERIFIED by `lean_multi_attempt` at `FormalRV/QParamSpec/Grover.lean:2518` — the whole block in ONE
  snippet, zero `diagnostics` of severity error, and all 38 `#verify_clean` reporting
  `✓ verifier ACCEPTS … (axioms: [propext, Quot.sound, Classical.choice])`.  No `sorry`, no
  `decide`, no `native_decide`.  `gN_k1_lower` is `rfl` on `groverLower`, so no second evaluator is
  introduced.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
-/


/-- **`grover_N` — DISCHARGED**, by feeding both marginals to §15's reduction. -/
theorem grover_N_holds : grover_N := grover_N_of_k0_and_k1 gN_k0_reads gN_k1_reads

#verify_clean FormalRV.Examples.Grover.Spec.grover_N_holds

end FormalRV.Examples.Grover.Spec
