import FormalRV.Examples.Grover.GadgetSpec.ReadOffAndCost

/-!
# Grover spec: the non-vacuity reduction

This part refutes four of the six disjuncts of `groverNfalse` from the reference values
(`groverProb_two_one`, `grover_N_prob_shift_is_false`, `grover_N_R_blind_is_false`) and proves
`groverNfalse_reduces_to_the_two_circuit_disjuncts`. On the circuit it gives the pure-state lemmas for
the record cell (`gN_recCell_pure`), the explicit `k = 0` lowering `gN_lower`, the bridge
`gN_read_of_zeroAt`, and `grover_N_of_k0_and_k1`, which reduces `grover_N` to two record-band
marginals. It ends with the `A` lane's equational lowering of the controlled phase,
`lower_ctrl_Rz_eq`, beside the `ZeroAt` transport lemmas of `Basis/ZeroAtCalculus.lean`.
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

/-! ## §14. `N` — the reference values and the resource disjunct.  `grover_N` is proved in §17.8

**FOUR of `groverNfalse`'s SIX disjuncts are refuted here**, and the reduction itself is a theorem
(`groverNfalse_reduces_to_the_two_circuit_disjuncts`) rather than prose: what survives is exactly
`groverNfalse_S_shifted` and `groverNfalse_A_band`, the two that need `c_eval` of the `dim = 6`
lowering.  §15 reduces those and `groverNmoves`, `N`'s positive half, to two record-band marginals,
and §17.8 proves `grover_N_holds`.

Disjunct 6 is the first `N` line in this file that CONSUMES a discharged obligation:
`grover_R_count_holds` (§13.7) supplies the cost at `s = 9`, and the two closed forms differ in
`cliff` by `2·(zeroBits 0 4 − zeroBits 9 4) = 4`.  Before §13 that disjunct could only have been
`#guard`ed, which the norm says is never the claim.

`n = 2, k = 1` is the SHARP point — Grover on four elements is exact, `groverProb 2 1 = 1` — which
is why `N`'s configuration is stated there and nowhere else.
-/

/-- `groverAngle 2 = π/6` — Grover on FOUR elements, where the rotation is exactly a sixth turn. -/
theorem groverAngle_two : groverAngle 2 = Real.pi / 6 := by
  show Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ 2)) = Real.pi / 6
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) from Real.sin_pi_div_six.symm,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- **GROVER IS EXACT ON FOUR ELEMENTS**: one iteration reaches probability `1`. -/
theorem groverProb_two_one : groverProb 2 1 = 1 := by
  show Real.sin ((2 * ((1 : Nat) : ℝ) + 1) * groverAngle 2) ^ 2 = 1
  rw [groverAngle_two]
  norm_num
  rw [show (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- The `k = 0` value: the uniform state already reads `s` with probability `1/4`. -/
theorem groverProb_two_zero : groverProb 2 0 = 1 / 4 := by
  show Real.sin ((2 * ((0 : Nat) : ℝ) + 1) * groverAngle 2) ^ 2 = 1 / 4
  rw [groverAngle_two]
  norm_num

/-- The two-solution reference value at the same point — `1/4`, not `1`. -/
theorem groverProbTwo_two_one : groverProbTwo 2 1 = 1 / 4 := by
  show Real.sin ((2 * ((1 : Nat) : ℝ) + 1)
      * Real.arcsin (Real.sqrt 2 / Real.sqrt ((2 : ℝ) ^ 2))) ^ 2 / 2 = 1 / 4
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    show Real.sqrt 2 / 2 = Real.sin (Real.pi / 4) from Real.sin_pi_div_four.symm,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  norm_num
  rw [show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **`N` DISJUNCT 1 REFUTED** — the spec's own value at `k = 1` is not its value at `k = 0`. -/
theorem grover_N_prob_shift_is_false : ¬ (groverProb 2 1 = groverProb 2 0) := by
  rw [groverProb_two_one, groverProb_two_zero]
  norm_num

/-- **`N` DISJUNCT 2 REFUTED** — the one-solution and two-solution reference values differ. -/
theorem grover_N_two_solution_is_false : ¬ (groverProb 2 1 = groverProbTwo 2 1) := by
  rw [groverProb_two_one, groverProbTwo_two_one]
  norm_num

/-- **`N` DISJUNCT 6 REFUTED — `R` IS NOT BLIND TO THE MARKED STRING.**

    The first `N` disjunct that consumes a DISCHARGED obligation: `grover_R_count_holds` (§13.7)
    supplies the cost at `s = 9`, and the two closed forms differ in `cliff` by
    `2·(zeroBits 0 4 − zeroBits 9 4) = 4`.  Before §13 this disjunct could only have been
    `#guard`ed; it is now a theorem about the same walk at an abstract-then-instantiated value. -/
theorem grover_N_R_blind_is_false : ¬ groverNfalse_R_blind := by
  intro hN
  -- `groverNfalse_R_blind` is a plain `def`, so `rw` cannot see the pattern under it; the
  -- ascription is what unfolds it, by defeq.
  have h : Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8)
      = some (groverCost 4 1 0) := hN
  rw [grover_R_count_holds 4 1 9 4 8 (by omega)] at h
  have hc := Option.some.inj h
  simp only [groverCost, Cost.mk.injEq] at hc
  rw [show zeroBits 9 4 = 2 from rfl, show zeroBits 0 4 = 4 from rfl] at hc
  omega

/-- **`N`'s FALSIFIER IS NOW DOWN TO THE TWO CIRCUIT-LEVEL DISJUNCTS — AS A THEOREM.**

    Four of `groverNfalse`'s six disjuncts are refuted above (two reference values, the syntactic
    `comReady`, and the resource one).  What survives is exactly `groverNfalse_S_shifted` and
    `groverNfalse_A_band`, both of which need `c_eval` of the `dim = 6` lowering.  This theorem
    says precisely which two things are left; `grover_N_holds` (§17.8) closes them. -/
theorem groverNfalse_reduces_to_the_two_circuit_disjuncts :
    groverNfalse → groverNfalse_S_shifted ∨ groverNfalse_A_band := by
  intro h
  rcases h with h | h | h | h | h | h
  · exact absurd h grover_N_prob_shift_is_false
  · exact absurd h grover_N_two_solution_is_false
  · exact absurd h (by rw [grover_prog_is_not_comReady]; exact Bool.false_ne_true)
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h grover_N_R_blind_is_false


#verify_clean FormalRV.Examples.Grover.Spec.groverAngle_two
#verify_clean FormalRV.Examples.Grover.Spec.groverProb_two_one
#verify_clean FormalRV.Examples.Grover.Spec.groverProb_two_zero
#verify_clean FormalRV.Examples.Grover.Spec.groverProbTwo_two_one
#verify_clean FormalRV.Examples.Grover.Spec.grover_N_prob_shift_is_false
#verify_clean FormalRV.Examples.Grover.Spec.grover_N_two_solution_is_false
#verify_clean FormalRV.Examples.Grover.Spec.grover_N_R_blind_is_false
#verify_clean FormalRV.Examples.Grover.Spec.groverNfalse_reduces_to_the_two_circuit_disjuncts



/-! ## §15. `N` on the circuit — the reusable density-rail layer, and the reduction of `grover_N`.

What is below is (a) five ∀-parametric pure-state lemmas for the two `BaseCom` leaves and the whole
`mzInto` cell, (b) the EXPLICIT `k = 0` lowering, (c) both existence facts, (d) the
`ZeroAt ⇒ readsProb = 0` bridge, and (e) the reduction of `grover_N` to TWO record-band marginals
(`grover_N_of_k0_and_k1`), which §17 computes.

`gN_recCell_pure` matches the real circuit: `gN_lower` shows the `k = 0` record band is exactly
two instances of its LHS, at `(q, r) = (0, 4)` and `(1, 5)`.

TWO obligations remain, not one: `hk0` (the `k = 0` marginal is `1/4`) is NOT proved here, and
`hk1` (the `k = 1` marginal is `1`) is not either.  `grover_N_of_k0_and_k1` takes both as
hypotheses on purpose. -/

theorem gN_pure_zero {dim : Nat} :
    (0 : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) * (0 : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)ᴴ
      = (0 : DensityMat dim) := by simp

theorem gN_meas_pure {dim : Nat} (q : Nat) (c₁ c₂ : BaseCom dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas q c₁ c₂) (v * vᴴ)
      = c_eval c₁ ((proj q dim true * v) * (proj q dim true * v)ᴴ)
        + c_eval c₂ ((proj q dim false * v) * (proj q dim false * v)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, FormalRV.Shor.MeasuredANDUncompute.conj_outer_product]

-- `proj_X_swap` (`P_q(b) X_q = X_q P_q(¬b)`) lives in `Core/UComUnitary.lean`.

/-- Projectors at DISTINCT wires commute — the `Matrix.mul_assoc`-free shape the cell proof uses. -/
theorem proj_pair_comm (dim q r : Nat) (hqr : q ≠ r) (b b' : Bool)
    (w : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    proj r dim b * (proj q dim b' * w) = proj q dim b' * (proj r dim b * w) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  exact pad_u_disjoint_comm' dim r q _ _ (Ne.symm hqr)

/-- A whole readout cell — measure `q` INTO `r`, then reset `q` on the record's value — on a PURE
state, at arbitrary `dim`, `q`, `r`.  This is the shape `Circ.mzInto` actually lowers to
(`GateLang.lean` `Circ.mzInto` → `GateLangLower.lean`'s `.measure` / `.cif` / `.seq` arms).

**THE STATEMENT CHANGED, AND SO DID ITS HYPOTHESES — BOTH BECAUSE THE CELL DID.**  It used to be
stated at `Circ.mzRecord`'s lowering, `meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip`, and took
NO hypotheses: the second measurement re-read `q`, which the first had already projected, so the
branch was decided by algebra alone.  The cell is now `meas q (X r) cskip ⨾ meas r (X q) cskip` and
the second measurement guards on the RECORD, so:

  * `hv : proj r dim true * v = 0` — **THE RECORD-STARTS-AT-|0⟩ CONTRACT, AS A HYPOTHESIS.**  A write
    is `r := r XOR outcome` (`GateLangLower.lean`, `.measure` arm), so on a state where `r` is
    already set the two cancel: the guard reads `false` on a SET qubit, the reset never fires, and
    the cell does NOT release `q`.  This is a real precondition of the cell that the old shape hid,
    not a convenience added to make a proof go through.  (It is the same contract
    `FormalRV/QParamSpec/Parser.lean`'s `checkFile` enforces syntactically as write-once.)
  * `hqr : q ≠ r` and `hr : r < dim` — the two wires are distinct and the record exists.  `W`'s
    band layout (`n ≤ anc`, `anc + (n−2) ≤ rec`, `rec + n + n ≤ dim`) gives both, now that the
    record wire is `(rec+n)+i` and `hdim` bounds `rec + 2n`. -/
theorem gN_recCell_pure {dim : Nat} (q r : Nat) (hr : r < dim) (hqr : q ≠ r)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (hv : proj r dim true * v = 0) :
    c_eval (Com.useq (Com.meas q (Com.embedU (BaseUCom.X r)) Com.cskip)
        (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip) : BaseCom dim) (v * vᴴ)
      = (uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)))
          * (uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)))ᴴ
        + (proj q dim false * v) * (proj q dim false * v)ᴴ := by
  have hv0 : proj r dim false * v = v := by
    conv_rhs => rw [← Matrix.one_mul v, ← BaseUCom.proj_true_add_proj_false r dim hr]
    rw [Matrix.add_mul, hv, zero_add]
  -- outcome 1: the measurement wrote `r`, so the record guard fires and the reset runs
  have hA1 : proj r dim true
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v))
      = uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v) := by
    rw [← Matrix.mul_assoc, proj_X_swap, Matrix.mul_assoc]
    show uc_eval (BaseUCom.X r : BaseUCom dim) * (proj r dim false * (proj q dim true * v)) = _
    rw [proj_pair_comm dim q r hqr, hv0]
  have hA0 : proj r dim false
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v)) = 0 := by
    rw [← Matrix.mul_assoc, proj_X_swap, Matrix.mul_assoc]
    show uc_eval (BaseUCom.X r : BaseUCom dim) * (proj r dim true * (proj q dim true * v)) = _
    rw [proj_pair_comm dim q r hqr, hv]
    simp
  -- outcome 0: nothing was written, so the record guard does not fire — and this is exactly the
  -- branch `hv` is needed for.
  have hB1 : proj r dim true * (proj q dim false * v) = 0 := by
    rw [proj_pair_comm dim q r hqr, hv]; simp
  have hB0 : proj r dim false * (proj q dim false * v) = proj q dim false * v := by
    rw [proj_pair_comm dim q r hqr, hv0]
  show c_eval (Com.meas r _ Com.cskip) (c_eval (Com.meas q _ Com.cskip) (v * vᴴ)) = _
  rw [gN_meas_pure, FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure]
  show c_eval (Com.meas r _ Com.cskip)
      ((uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v))
          * (uc_eval (BaseUCom.X r : BaseUCom dim) * (proj q dim true * v))ᴴ
        + (proj q dim false * v) * (proj q dim false * v)ᴴ) = _
  rw [FormalRV.Framework.BaseCom.c_eval_add, gN_meas_pure, gN_meas_pure,
    hA1, hA0, hB1, hB0, gN_pure_zero,
    FormalRV.Framework.BaseCom.c_eval_zero, FormalRV.Framework.BaseCom.c_eval_zero,
    FormalRV.QParamSpec.QParamSpec.Meaning.c_eval_embedU_pure, FormalRV.Framework.BaseCom.c_eval_skip]
  simp

/-- THE `k = 0` LOWERING, EXPLICITLY.  The `k`-loop makes zero trips and is literally `cskip`:
no oracle, no diffusion, no `CZ`.  The record band is two `gN_recCell_pure` instances.

**THE TERM CHANGED WITH THE READOUT CELL.**  Each cell used to be
`meas q cskip cskip ⨾ meas q (CNOT q r ⨾ X q) cskip` — a bare collapse of the qubit, then a
RE-MEASUREMENT of the same wire guarding a `CNOT` that copied the outcome to the record.  The
lowering now honours `measure`'s record index, so the measurement writes `r` itself and the second
`Com.meas` guards on `r`: `meas q (X r) cskip ⨾ meas r (X q) cskip`.  Still two `Com.meas` per
released qubit, but ONE `Com.embedU` where there were two — that is the Clifford `groverCost` lost. -/
theorem gN_lower : groverLower 6 2 0 3 2 2 = some
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0))) (Com.embedU (BaseUCom.H 1)))
      (Com.useq Com.cskip
        (Com.useq
          (Com.useq Com.cskip
            (Com.useq (Com.meas 0 (Com.embedU (BaseUCom.X 4)) Com.cskip)
              (Com.meas 4 (Com.embedU (BaseUCom.X 0)) Com.cskip)))
          (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 5)) Com.cskip)
            (Com.meas 5 (Com.embedU (BaseUCom.X 1)) Com.cskip))))) := by rfl

/-- NON-VACUITY GUARD: neither lowering is `none`, so no `∀ C, … = some C → …` obligation below
is discharged for free. -/
theorem gN_k0_exists : ∃ C, groverLower 6 2 0 3 2 2 = some C := ⟨_, rfl⟩

theorem gN_k1_exists : ∃ C, groverLower 6 2 1 3 2 2 = some C := ⟨_, rfl⟩

/-- THE BRIDGE: if record wire `4` is `|0⟩`, the record band cannot read `s = 3` (whose bit 0 is
set).  `P₄(true)·P₄(false) = 0` after commuting `P₅` past `P₄` (disjoint wires). -/
theorem gN_read_of_zeroAt (ρ : DensityMat 6) (h : ZeroAt 6 4 ρ) :
    readsProb 6 4 2 3 ρ = 0 := by
  have hrec : recProj 6 4 2 3 = proj 4 6 true * proj 5 6 true := by
    show (1 : Square 6) * proj 4 6 true * proj 5 6 true = _
    rw [Matrix.one_mul]
  have hcomm : proj 5 6 true * proj 4 6 false = proj 4 6 false * proj 5 6 true :=
    pad_u_disjoint_comm' 6 5 4 _ _ (by norm_num)
  show Matrix.trace (recProj 6 4 2 3 * ρ) = 0
  rw [hrec, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc (proj 4 6 true), hcomm,
    ← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne 4 6 true false (by simp)]
  simp

/-- `grover_N` REDUCES TO EXACTLY TWO NUMBERS — as a theorem, not as prose.  Consumes §14's
`groverProb_two_one` and `groverNfalse_reduces_to_the_two_circuit_disjuncts`.

BOTH hypotheses are open.  `hk0` refutes `groverNfalse_S_shifted`; `hk0`+`hk1` supply
`groverNmoves`; `hk1` refutes `groverNfalse_A_band` through `gN_read_of_zeroAt`. -/
theorem grover_N_of_k0_and_k1
    (hk0 : ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = (1/4 : ℂ))
    (hk1 : ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
      readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = 1) :
    grover_N := by
  obtain ⟨C0, hC0⟩ := gN_k0_exists
  obtain ⟨C1, hC1⟩ := gN_k1_exists
  have h0 := hk0 C0 hC0
  have h1 := hk1 C1 hC1
  refine ⟨⟨C0, C1, hC0, hC1, ?_⟩, ?_⟩
  · rw [h0, h1]; norm_num
  · intro hN
    rcases groverNfalse_reduces_to_the_two_circuit_disjuncts hN with h | h
    · have hx := h C0 hC0
      rw [h0, groverProb_two_one] at hx
      norm_num at hx
    · have hx := gN_read_of_zeroAt _ (h C1 hC1)
      rw [h1] at hx
      norm_num at hx


#verify_clean FormalRV.Examples.Grover.Spec.gN_pure_zero
#verify_clean FormalRV.Examples.Grover.Spec.gN_meas_pure
-- the two algebraic facts the migrated readout cell added
#verify_clean FormalRV.Framework.proj_X_swap
#verify_clean FormalRV.Examples.Grover.Spec.proj_pair_comm
#verify_clean FormalRV.Examples.Grover.Spec.gN_recCell_pure
#verify_clean FormalRV.Examples.Grover.Spec.gN_lower
#verify_clean FormalRV.Examples.Grover.Spec.gN_k0_exists
#verify_clean FormalRV.Examples.Grover.Spec.gN_k1_exists
#verify_clean FormalRV.Examples.Grover.Spec.gN_read_of_zeroAt
#verify_clean FormalRV.Examples.Grover.Spec.grover_N_of_k0_and_k1


/-! ## §16. The `A` lane — a `ZeroAt` transport calculus.  `grover_A` is proved in `Grover/Ancilla.lean`.

`ZeroAt` had NO lemmas anywhere in the repository — it was used three times (its definition, and
inside `groverA` and `groverNfalse_A_band`) and reasoned about zero times.  The nine below give it a
transport calculus on the canonical path: conjugation by a COMMUTING unitary, the two `BaseCom`
leaves, `useq`, `+`, `meas`, and the initial state `pureOf`.

**WHAT THEY DO NOT DO.**  `zeroAt_conj`'s hypothesis is FULL
commutation — and `mcz`'s phase kick is controlled on wire `anc + n − 3` (`FormalRV/QParamSpec/Oracles.lean:65`),
the LAST ancilla, which is INSIDE the band `groverA` quantifies over (`j < n − 2`).  So at `j = n−3`
the kick does NOT commute past that wire's own projector.  `grover_A_holds`
(`FormalRV.Examples.Grover.Ancilla`) avoids the conjugation: `mcz_body_basisAct` gives the whole
compute/kick/uncompute block a diagonal basis action, which commutes with every projector.

A second gap, unlisted by the draft this section came from: `groverA` is a per-wire `ZeroAt`
statement, while the natural invariant is the BAND PRODUCT `∏_{j<n−2} proj (anc+j) dim false`.  All
nine lemmas below are at a SINGLE wire; §21.4 bridges the two shapes in both directions.
-/
-- THE NINE TRANSPORT LEMMAS MOVED OUT — `Basis/ZeroAtCalculus.lean`.  `ZeroAt` had no lemmas
--   anywhere in the repository until they were written here, but nothing in them is about
--   Grover, and `FormalRV/Audit/Textbook/Semantic/Composition/WorkBandLinearity.lean` already reached them through this file.
--   They are opened above, so every use below reads exactly as it did.

/-- **THE EQUATIONAL LOWERING OF THE CONTROLLED PHASE.**  §11's `lower_ctrl_Rz` (:1055)
    gives only `.isSome = true`; this gives the TERM, by `rfl`.  `mcz`'s kick reaches it because
    `Circ.Z q = Circ.Rz q (lit 0)` (`GateLang.lean:428`), so `Oracles.lean:65`'s
    `Circ.ctrl _ (Circ.Z _)` is in this arm's shape.

    WHAT THIS IS NOT.  The emitted term is the FIVE-GATE ABC decomposition
    `Rz(λ/2) cq ⨾ CNOT cq ct ⨾ Rz(-λ/2) ct ⨾ CNOT cq ct ⨾ Rz(λ/2) ct` — the two CNOTs are
    NOT cancelled here.  The collapse to a single controlled-diagonal is the separate SEMANTIC
    theorem `FormalRV.SQIRPort.uc_eval_controlled_Rz_eq_pad_ctrl` (`ControlledGates.lean:269`),
    which does apply to `BaseUCom.controlled_Rz` through defeq (verified) but carries THREE
    UNDISCHARGED side conditions: `cq < dim`, `ct < dim`, `cq ≠ ct`.  At the `mcz` instantiation
    those are `anc+n-3 < dim`, `n-1 < dim`, `anc+n-3 ≠ n-1`, derivable from `GroverW` but not
    yet written.  And even with the collapse, `A` still needs a proj-vs-`pad_ctrl` commutation
    ON THE CONTROL WIRE (`anc+n-3` is an ancilla), which no lemma in the tree supplies. -/
theorem lower_ctrl_Rz_eq :
    ∀ (d : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q t k : GExpr),
      (Circ.ctrl q (Circ.Rz t k)).toBaseCom aenv d env off
        = some (Com.embedU (BaseUCom.controlled_Rz (off + q.eval env aenv) (off + t.eval env aenv)
            (-(Real.pi / (2 : ℝ) ^ (k.eval env aenv))))) :=
  fun _ _ _ _ _ _ _ => rfl

#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_conj
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_conj_range
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_cskip
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_embedU_fresh
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_useq
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_add
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_meas
#verify_clean FormalRV.QParamSpec.BasisZeroAt.zeroAt_pureOf
#verify_clean FormalRV.Examples.Grover.Spec.lower_ctrl_Rz_eq

end FormalRV.Examples.Grover.Spec
