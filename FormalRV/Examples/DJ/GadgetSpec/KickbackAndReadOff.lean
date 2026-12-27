import FormalRV.Examples.DJ.GadgetSpec.LoweringAndCount

/-!
# Deutsch–Jozsa spec: the refuting read-off and the kickback calculus

This part computes the Born read-off at the falsifying configuration `n = 1, a = 2`
(`djEnvOverflow_lowering`, `ovCom_channel`, `ov_probAllRecordsZero`) and proves `dj_N_refuted_holds`.
It then builds the phase-kickback layer that `S` uses: the projector calculus on `minusAt`
(`proj_minusAt`, `minusProj_minusAt`, `minusProj_eq_pad`, `cnot_minusProj`), one cell of the joint
readout band (`recCell_minusAt`), and the joint read-off at an abstract band width
(`recProj_minusAt`, `probAllRecordsZero_minusAt`).
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open FormalRV.QParamSpec.Basis (minusAt minusAt_update_self cnot_minusAt z_minusAt x_minusAt)
open Matrix

/-! ### §12.4 `N_refuted` — the Born read-off at the falsifying configuration

This is the FIRST semantic obligation of the exercise suite to close: everything above §12.3 is
structural (groundness, the lowering's domain) or resource (`CostExpr` arithmetic).  Here the
canonical path is walked end to end — `elabAt` ⟶ `Circ.toBaseCom` ⟶ `c_eval` ⟶ a trace — on one
concrete configuration.

**Instantiation is legitimate HERE and only here.**  `SPEC_NORM.md` rule 1 says a `#guard` at one
size is a sanity check and never the claim; `N_false_at` is the one field whose CONTENT is a single
configuration, so a proof at that configuration is the whole obligation rather than a sample of it.

**The mechanism, in one line:** at `n = 1, a = 2` bit `0` of the secret is CLEAR, so `djOracle`
emits NO `CX`; the two `H 0` gates then meet with nothing between them and CANCEL, input wire `0`
never leaves `|0⟩`, both `Com.meas` nodes take their `0` branch, the record band is never written,
and `probAllRecordsZero` reads `1` where `dj_S` demands `0`.  That is exactly `W5` failing —
`djF_overflow_is_constant` (§7) is the same fact on the function side. -/

open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)

/-- **A MEASUREMENT WHOSE WIRE THE STATE ALREADY FIXES TO `0` TAKES THE `0` BRANCH, EXACTLY.**

    ∀ `dim`, ∀ wire, ∀ BOTH branch programs, ∀ pure state — the `1` branch is not "small", it is
    annihilated, so the surviving term is the `0` branch applied to the UNCHANGED state.

    Reusable: this is the shape of every `Circ.mzInto` cell in `dj`, `grover` and `measurePhase`,
    and the hypotheses are exactly the two projector facts a per-wire argument supplies. -/
theorem meas_on_clear_wire {dim n : Nat} (A B : BaseCom dim)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h1 : BaseUCom.proj n dim true * ψ = 0) (h0 : BaseUCom.proj n dim false * ψ = ψ) :
    c_eval (Com.meas n A B) (ψ * ψᴴ) = c_eval B (ψ * ψᴴ) := by
  rw [BaseCom.c_eval_meas, conj_outer_product (BaseUCom.proj n dim true) ψ,
    conj_outer_product (BaseUCom.proj n dim false) ψ, h1, h0, Matrix.conjTranspose_zero,
    Matrix.mul_zero, BaseCom.c_eval_zero, zero_add]

/-- **THE TRACE OF A TWO-BRANCH PURE STATE.**  On DISTINCT basis labels the cross terms vanish
    and the weight is `|a|² + |b|²`.  ∀ `dim`, ∀ coefficients, ∀ labels.

    The label-distinctness hypothesis is load-bearing, not bookkeeping: without it the cross
    terms contribute and the identity is false. -/
theorem trace_two_term {dim : Nat} (a b : ℂ) (f g : Nat → Bool)
    (hfg : funbool_to_nat dim f ≠ funbool_to_nat dim g) :
    Matrix.trace ((a • f_to_vec dim f + b • f_to_vec dim g)
        * (a • f_to_vec dim f + b • f_to_vec dim g)ᴴ)
      = a * star a + b * star b := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [show f_to_vec dim f * (f_to_vec dim f)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim f f from rfl,
    show f_to_vec dim f * (f_to_vec dim g)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim f g from rfl,
    show f_to_vec dim g * (f_to_vec dim f)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim g f from rfl,
    show f_to_vec dim g * (f_to_vec dim g)ᴴ
        = FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf dim g g from rfl,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    FormalRV.Shor.ProgramAdapters.CircBornRail.trace_outerOf_delta,
    ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hfg, ite_eq_right (Ne.symm hfg)]
  ring

/-- The two branch labels at `djEnvOverflow`: everything `false` except wire `1`, which carries
    `b`.  Wire `1` is the TARGET (`djN djEnvOverflow = 1`); the input band is `[0,1)`, wire `2`
    is unused padding (`rec + n = 3` qubits are declared) and the record band is `[3,4)`. -/
def ovF (b : Bool) : Nat → Bool := update (fun _ => false) 1 b

@[simp] theorem ovF_zero (b : Bool) : ovF b 0 = false := rfl
@[simp] theorem ovF_three (b : Bool) : ovF b 3 = false := rfl
@[simp] theorem ovF_one (b : Bool) : ovF b 1 = b := rfl

/-- The state after the unitary prefix: input wire `0` back in `|0⟩`, target wire `1` in `|−⟩`. -/
noncomputable def ovPsi : Matrix (Fin (2 ^ 4)) (Fin 1) ℂ :=
  (Real.sqrt 2 / 2 : ℂ) • f_to_vec 4 (ovF false)
    + ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) • f_to_vec 4 (ovF true)

/-- **THE LOWERING AT `djEnvOverflow`, WRITTEN OUT.**  `Circ.toBaseCom` is `noncomputable`, so
    this cannot be `#eval`-ed or `decide`-d — it is `rfl`, i.e. the kernel's own reduction of the
    elaborator and the lowering at this environment.  §10's `#guard` on `comReady` only said the
    lowering EXISTS; this says what it is. -/
noncomputable def djOverflowCom : BaseCom 4 :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0)))
    (Com.useq (Com.embedU (BaseUCom.X 1))
      (Com.useq (Com.embedU (BaseUCom.H 1))
        -- the ORACLE, and it is EMPTY: `testBit 2 0 = false`, so the one loop cell is `skip`
        (Com.useq (Com.useq Com.cskip Com.cskip)
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H 0)))
            -- THE RELEASE, as `Circ.mzInto 0 ((rec+n)+0)` with `rec = 2`, `n = 1`, i.e. the
            --   record slot is wire 3 (`djRecBase`).  The measurement writes record wire 3
            --   itself, and the reset is guarded by wire 3.
            (Com.useq Com.cskip
              (Com.useq (Com.meas 0 (Com.embedU (BaseUCom.X 3)) Com.cskip)
                (Com.meas 3 (Com.embedU (BaseUCom.X 0)) Com.cskip)))))))

theorem djEnvOverflow_lowering :
    (elabAt djGenv [] (djFuel djEnvOverflow) djEnvOverflow djProg).toBaseCom [] 4 djEnvOverflow 0
      = some djOverflowCom := rfl

/-- **THE TWO `H 0` GATES CANCEL.**  With no oracle `CX` between them the unitary prefix acts
    only on the target wire, and the all-zero basis state goes to `ovPsi`.

    The proof is a COMMUTATION, not a computation: `H 0` is moved past `X 1` and `H 1` by
    `pad_u_disjoint_comm` (disjoint wires) and then annihilated by `H_H_eq_one`.  Expanding the two
    `H 0`s instead would produce eight terms that have to recombine. -/
theorem ov_prefix_vector :
    uc_eval (BaseUCom.H 0 : BaseUCom 4) *
      (uc_eval (BaseUCom.H 1 : BaseUCom 4) *
        (uc_eval (BaseUCom.X 1 : BaseUCom 4) *
          (uc_eval (BaseUCom.H 0 : BaseUCom 4) * f_to_vec 4 (fun _ => false))))
      = ovPsi := by
  have hXH : uc_eval (BaseUCom.X 1 : BaseUCom 4) * uc_eval (BaseUCom.H 0 : BaseUCom 4)
      = uc_eval (BaseUCom.H 0 : BaseUCom 4) * uc_eval (BaseUCom.X 1 : BaseUCom 4) :=
    pad_u_disjoint_comm 4 1 0 _ _ (by omega) (by omega) (by omega)
  have hHH : uc_eval (BaseUCom.H 1 : BaseUCom 4) * uc_eval (BaseUCom.H 0 : BaseUCom 4)
      = uc_eval (BaseUCom.H 0 : BaseUCom 4) * uc_eval (BaseUCom.H 1 : BaseUCom 4) :=
    pad_u_disjoint_comm 4 1 0 _ _ (by omega) (by omega) (by omega)
  have hinv : uc_eval (BaseUCom.H 0 : BaseUCom 4) * uc_eval (BaseUCom.H 0 : BaseUCom 4)
      = (1 : Square 4) := H_H_eq_one 4 0 (by omega)
  rw [← Matrix.mul_assoc (uc_eval (BaseUCom.X 1 : BaseUCom 4)), hXH, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H 1 : BaseUCom 4)), hHH, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H 0 : BaseUCom 4)), hinv, Matrix.one_mul]
  -- what is left is `H 1 · X 1` on the all-zero state: the target wire in `|−⟩`
  rw [f_to_vec_X_uc_eval 4 1 (by omega), f_to_vec_H_uc_eval 4 1 (by omega)]
  show (Real.sqrt 2 / 2 : ℂ) • f_to_vec 4 (update (ovF true) 1 false)
      + ((if ovF true 1 then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ))
        • f_to_vec 4 (update (ovF true) 1 true) = ovPsi
  rw [ovF_one, ite_eq_left rfl]
  show (Real.sqrt 2 / 2 : ℂ) • f_to_vec 4 (update (update (fun _ => false) 1 true) 1 false)
      + _ • f_to_vec 4 (update (update (fun _ => false) 1 true) 1 true) = ovPsi
  rw [update_idem, update_idem]
  rfl

/-- Input wire `0` is `|0⟩`: the outcome-`1` projector ANNIHILATES the state. -/
theorem proj0_true_ovPsi : BaseUCom.proj 0 4 true * ovPsi = 0 := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_true_on_f_to_vec 4 0 (by omega), ovF_zero]
  simp

/-- …and the outcome-`0` projector FIXES it. -/
theorem proj0_false_ovPsi : BaseUCom.proj 0 4 false * ovPsi = ovPsi := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_false_on_f_to_vec 4 0 (by omega), ovF_zero]
  simp

/-- The record wire `3` reads 0 with certainty, so the TRUE projector annihilates it.  Needed now
    that the release's second `Com.meas` guards on the RECORD rather than re-measuring the qubit. -/
theorem proj3_true_ovPsi : BaseUCom.proj 3 4 true * ovPsi = 0 := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_true_on_f_to_vec 4 3 (by omega), ovF_three]
  simp

/-- The record wire `3` was never written, so the record projector fixes the state too. -/
theorem proj3_false_ovPsi : BaseUCom.proj 3 4 false * ovPsi = ovPsi := by
  simp only [ovPsi, Matrix.mul_add, Matrix.mul_smul,
    proj_false_on_f_to_vec 4 3 (by omega), ovF_three]
  simp

/-- **THE CHANNEL.**  The whole lowered program, on `|0000⟩⟨0000|`, is `|ovPsi⟩⟨ovPsi|`:
    both `Com.meas` nodes see wire `0` already clear, so neither branch body ever fires. -/
theorem ovCom_channel :
    c_eval djOverflowCom (pureOf 4 (fun _ => false)) = ovPsi * ovPsiᴴ := by
  show c_eval _ (pureOf 4 (fun _ => false)) = _
  simp only [djOverflowCom, BaseCom.c_eval_useq, BaseCom.c_eval_skip, BaseCom.c_eval_embedU,
    pureOf]
  rw [conj_outer_product (uc_eval (BaseUCom.H 0 : BaseUCom 4)) (f_to_vec 4 (fun _ => false)),
    conj_outer_product (uc_eval (BaseUCom.X 1 : BaseUCom 4)) _,
    conj_outer_product (uc_eval (BaseUCom.H 1 : BaseUCom 4)) _,
    conj_outer_product (uc_eval (BaseUCom.H 0 : BaseUCom 4)) _,
    ov_prefix_vector,
    -- the FIRST `meas` guards on the QUBIT (clear), so the record write never fires …
    meas_on_clear_wire (Com.embedU (BaseUCom.X 3)) Com.cskip ovPsi
      proj0_true_ovPsi proj0_false_ovPsi,
    BaseCom.c_eval_skip,
    -- … and the SECOND now guards on the RECORD (also clear, because nothing wrote it), so the
    -- reset never fires either.  Before the record was real this was a second read of wire 0.
    meas_on_clear_wire (Com.embedU (BaseUCom.X 0)) Com.cskip ovPsi
      proj3_true_ovPsi proj3_false_ovPsi,
    BaseCom.c_eval_skip]

/-- The state carries unit weight: `(√2/2)² + (−√2/2)² = 1`. -/
theorem ovPsi_trace : Matrix.trace (ovPsi * ovPsiᴴ) = 1 := by
  -- the two labels are `0` and `4`, and the `show` is what pins them: DEFEQ, not `decide`
  have hlab : funbool_to_nat 4 (ovF false) ≠ funbool_to_nat 4 (ovF true) := by
    show (0 : Nat) ≠ 4
    omega
  have hstar : star (Real.sqrt 2 / 2 : ℂ) = (Real.sqrt 2 / 2 : ℂ) := by simp
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [ovPsi, trace_two_term _ _ _ _ hlab, star_mul', hstar,
    show star (-1 : ℂ) = -1 from by simp]
  ring_nf
  rw [hsq]
  norm_num

/-- **THE RECORD READS `0` WITH PROBABILITY `1` AT `djEnvOverflow`** — where `dj_S` demands
    `0`, because `djA djEnvOverflow = 2 ≠ 0`.

    Routed through `probAllRecordsZero_one` (§3), so the number is the SHIPPED `outcomeProb` at
    this width and not a second read-off. -/
theorem ov_probAllRecordsZero :
    probAllRecordsZero 4 (c_eval djOverflowCom (pureOf 4 (fun _ => false))) 3 1 = 1 := by
  rw [probAllRecordsZero_one, ovCom_channel]
  show (Matrix.trace (BaseUCom.proj 3 4 false * (ovPsi * ovPsiᴴ)
      * (BaseUCom.proj 3 4 false)ᴴ)).re = 1
  rw [conj_outer_product (BaseUCom.proj 3 4 false) ovPsi, proj3_false_ovPsi, ovPsi_trace]
  simp

/-- **DISCHARGED — `DJObligations.N_refuted`.**  `dj_S` is FALSE at `djEnvOverflow`.

    Together with `djEnvOverflow_violates_exactly_W5` (§7) this is a complete negative control:
    the configuration violates exactly one `W` clause, and the spec genuinely fails there.  A
    negative control that could not be shown to fail is decoration; this one is a theorem. -/
theorem dj_N_refuted_holds : ¬ dj_N_false_at := by
  intro h
  have hS := h djOverflowCom djEnvOverflow_lowering
  rw [dj_S, show djRecBase djEnvOverflow = 3 from rfl, show djN djEnvOverflow = 1 from rfl,
    ov_probAllRecordsZero, show djA djEnvOverflow = 2 from rfl] at hS
  norm_num at hS

#verify_clean FormalRV.Examples.DJ.Spec.meas_on_clear_wire
#verify_clean FormalRV.Examples.DJ.Spec.trace_two_term
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_lowering
#verify_clean FormalRV.Examples.DJ.Spec.ov_prefix_vector
#verify_clean FormalRV.Examples.DJ.Spec.proj0_true_ovPsi
#verify_clean FormalRV.Examples.DJ.Spec.proj0_false_ovPsi
#verify_clean FormalRV.Examples.DJ.Spec.proj3_false_ovPsi
#verify_clean FormalRV.Examples.DJ.Spec.ovCom_channel
#verify_clean FormalRV.Examples.DJ.Spec.ovPsi_trace
#verify_clean FormalRV.Examples.DJ.Spec.ov_probAllRecordsZero
#verify_clean FormalRV.Examples.DJ.Spec.dj_N_refuted_holds


/-! ### §12.5 The phase-kickback calculus — the shared layer `S` uses

`S` needs no `H^{⊗n}` on a signed superposition.  The target wire sits in `|−⟩`, so every oracle
`CX` into it is phase kickback and the state never entangles.

The form matters.  The state-level statement (`cnot_minusAt`) is not enough, because when the
oracle fires the input band is in `|+…+⟩` — not a basis state, so there is nothing to apply it to
without expanding `2ⁿ` terms.  The usable form is the operator identity `cnot_minusProj`:

      CNOT b c · P₋(c)  =  Z b · P₋(c)

— on the `|−⟩` eigenspace of wire `c`, a `CNOT` INTO `c` *is* a `Z` on its control.  With it the
whole Deutsch–Jozsa front collapses per wire to `H · Z^{aᵢ} · H = X^{aᵢ}`, both of whose factors are
already in the tree, and no `2ⁿ`-term sum appears anywhere in the argument.

Everything in this section is ∀-quantified in `dim`, in the wires and in the surrounding assignment.
`§12.4`'s `ovPsi` is the `dim = 4, c = 1` instance (`ovPsi_eq_minusAt`, by `rfl`).

The state `minusAt dim c f` (`|−⟩` on wire `c`, `|f⟩` elsewhere) and its gate lemmas
(`cnot_minusAt`, `z_minusAt`, `x_minusAt`, `minusAt_update_self`) are general and live in
`QParamSpec/Basis/MinusKickback.lean`; the basis rail's `|−⟩` arm uses them too.
-/

/-! ### Labels, and the two branches of `minusAt` are distinct -/

theorem funbool_to_nat_update_ne (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    funbool_to_nat dim (update f c false) ≠ funbool_to_nat dim (update f c true) := by
  intro h
  have hc' := funbool_to_nat_agree dim _ _ h c hc
  rw [update_eq, update_eq] at hc'
  exact Bool.noConfusion hc'

/-- **THE `|−⟩` STATE CARRIES UNIT WEIGHT.**  ∀ `dim`, ∀ wire, ∀ surrounding assignment. -/
theorem trace_minusAt (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    Matrix.trace (minusAt dim c f * (minusAt dim c f)ᴴ) = 1 := by
  rw [minusAt, trace_two_term _ _ _ _ (funbool_to_nat_update_ne dim c hc f),
    star_mul', FormalRV.Shor.MeasuredANDUncompute.star_sqrt2_half, show star (-1 : ℂ) = -1 from by simp]
  ring_nf
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 from by
    rw [sq]; exact_mod_cast (by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num :
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2)]
  norm_num

/-! ### The projector calculus on `minusAt`, off the `|−⟩` wire -/

/-- A computational-basis projector on a wire OTHER than the `|−⟩` wire reads `f` there. -/
theorem proj_minusAt (dim q c : Nat) (hq : q < dim) (hqc : q ≠ c) (b : Bool) (f : Nat → Bool) :
    BaseUCom.proj q dim b * minusAt dim c f
      = if f q = b then minusAt dim c f else 0 := by
  have h0 : update f c false q = f q := update_neq f c q false hqc
  have h1 : update f c true q = f q := update_neq f c q true hqc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    FormalRV.Framework.f_to_vec_proj dim q hq b, h0, h1]
  by_cases h : f q = b <;> simp [h]

theorem proj_minusAt_eq (dim q c : Nat) (hq : q < dim) (hqc : q ≠ c) (f : Nat → Bool) :
    BaseUCom.proj q dim (f q) * minusAt dim c f = minusAt dim c f := by
  rw [proj_minusAt dim q c hq hqc (f q) f, ite_eq_left rfl]

theorem proj_minusAt_ne (dim q c : Nat) (hq : q < dim) (hqc : q ≠ c) (b : Bool)
    (f : Nat → Bool) (hb : f q ≠ b) :
    BaseUCom.proj q dim b * minusAt dim c f = 0 := by
  rw [proj_minusAt dim q c hq hqc b f, ite_eq_right hb]

/-! ### `minusProj`: the operator form, which is what lets the kickback fire mid-circuit -/

/-- `minusProj` on a basis state: a phase times the `|−⟩` state. -/
theorem minusProj_f_to_vec (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    minusProj c dim * f_to_vec dim f
      = ((if f c then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ)) • minusAt dim c f := by
  show uc_eval (BaseUCom.H c : BaseUCom dim) * BaseUCom.proj c dim true
      * uc_eval (BaseUCom.H c : BaseUCom dim) * f_to_vec dim f = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, f_to_vec_H_uc_eval dim c hc f]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    proj_true_on_f_to_vec dim c hc, proj_true_on_f_to_vec dim c hc,
    update_eq, update_eq]
  simp only [Bool.false_eq_true, ite_false, ite_true, smul_zero, zero_add]
  rw [Matrix.mul_smul, f_to_vec_H_uc_eval dim c hc, update_eq]
  simp only [ite_true, update_idem]
  rw [minusAt]

/-- `minusProj` FIXES the `|−⟩` state — so it can be inserted anywhere in the operator chain. -/
theorem minusProj_minusAt (dim c : Nat) (hc : c < dim) (f : Nat → Bool) :
    minusProj c dim * minusAt dim c f = minusAt dim c f := by
  have hcoef : (Real.sqrt 2 / 2 : ℂ) * (1 * (Real.sqrt 2 / 2 : ℂ))
      + (-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ) * ((-1 : ℂ) * (Real.sqrt 2 / 2 : ℂ)) = 1 := by
    have h := sqrt2_div2_sq
    linear_combination 2 * h
  conv_lhs => rw [minusAt]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    minusProj_f_to_vec dim c hc, minusProj_f_to_vec dim c hc,
    update_eq, update_eq, minusAt_update_self, minusAt_update_self]
  simp only [Bool.false_eq_true, ite_false, ite_true, smul_smul]
  rw [← add_smul, hcoef, one_smul]

/-- `minusProj` IS a single-wire pad — which is what makes every commutation below one lemma. -/
theorem minusProj_eq_pad (dim c : Nat) :
    minusProj c dim = pad_u dim c (rotation (Real.pi / 2) 0 Real.pi
      * BaseUCom.bool_to_matrix true * rotation (Real.pi / 2) 0 Real.pi) := by
  show pad_u dim c _ * pad_u dim c _ * pad_u dim c _ = _
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]

/-- A gate off the `|−⟩` wire commutes past `minusProj`. -/
theorem pad_comm_minusProj (dim q c : Nat) (hqc : q ≠ c) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim q A * minusProj c dim = minusProj c dim * pad_u dim q A := by
  rw [minusProj_eq_pad]
  exact pad_u_disjoint_comm' dim q c _ _ hqc

/-- **THE KICKBACK, AS AN OPERATOR IDENTITY.**  On the `|−⟩` eigenspace of wire `c`, a
    `CNOT` INTO that wire IS a `Z` on its control.

    This — not the state-level `cnot_minusAt` — is the form Deutsch–Jozsa needs, because when the
    oracle fires the input band is in `|+…+⟩`, which is NOT a basis state.  With this the whole
    front collapses to `H · Z^{aᵢ} · H = X^{aᵢ}` per wire, with no `2ⁿ`-term sum anywhere. -/
theorem cnot_minusProj (dim b c : Nat) (hb : b < dim) (hc : c < dim) (hbc : b ≠ c) :
    uc_eval (BaseUCom.CNOT b c : BaseUCom dim) * minusProj c dim
      = uc_eval (BaseUCom.Z b : BaseUCom dim) * minusProj c dim := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat_to_funbool, Matrix.mul_assoc, Matrix.mul_assoc,
    minusProj_f_to_vec dim c hc, Matrix.mul_smul, Matrix.mul_smul,
    cnot_minusAt dim b c hb hc hbc, z_minusAt dim b c hb hbc]

/-! ### §C. The joint readout band, one cell -/

/-- The dual of `meas_on_clear_wire`: a wire the state fixes to `1` takes the `1` branch. -/
theorem meas_on_set_wire {dim n : Nat} (A B : BaseCom dim)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h1 : BaseUCom.proj n dim true * ψ = ψ) (h0 : BaseUCom.proj n dim false * ψ = 0) :
    c_eval (Com.meas n A B) (ψ * ψᴴ) = c_eval A (ψ * ψᴴ) := by
  rw [BaseCom.c_eval_meas, conj_outer_product (BaseUCom.proj n dim true) ψ,
    conj_outer_product (BaseUCom.proj n dim false) ψ, h1, h0, Matrix.conjTranspose_zero,
    Matrix.mul_zero, BaseCom.c_eval_zero, add_zero]

/-- A `CNOT` entirely off the `|−⟩` wire is the ordinary basis action on both branches. -/
theorem cnot_off_minusAt (dim i r c : Nat) (hi : i < dim) (hr : r < dim) (hir : i ≠ r)
    (hic : i ≠ c) (hrc : r ≠ c) (f : Nat → Bool) :
    uc_eval (BaseUCom.CNOT i r : BaseUCom dim) * minusAt dim c f
      = minusAt dim c (update f r (xor (f r) (f i))) := by
  have hi0 : update f c false i = f i := update_neq f c i false hic
  have hi1 : update f c true i = f i := update_neq f c i true hic
  have hr0 : update f c false r = f r := update_neq f c r false hrc
  have hr1 : update f c true r = f r := update_neq f c r true hrc
  simp only [minusAt, Matrix.mul_add, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim i r _ hi hr hir, hi0, hi1, hr0, hr1,
    update_comm f c r false (xor (f r) (f i)) (Ne.symm hrc),
    update_comm f c r true (xor (f r) (f i)) (Ne.symm hrc)]

/-- One `Circ.mzInto` cell's effect on the basis assignment: copy `f i` onto the record wire `r`,
    then clear `i`. -/
def recStep (f : Nat → Bool) (i r : Nat) : Nat → Bool :=
  update (update f r (xor (f r) (f i))) i false

/-- **THE JOINT READOUT CELL, ON THE DENSITY RAIL.**  `mzInto i r`, lowered, maps the
    `|−⟩`-carrying state `minusAt dim c f` to `minusAt dim c (recStep f i r)` — the record wire
    picks up `f i` and the input wire is reset.

    ∀ `dim`, ∀ wires (only pairwise-distinctness and range are assumed), ∀ assignment. This is
    the `Layer-2` half of the handoff's "single biggest shared missing object": the same cell is the
    last line of `dj`, the last line of `grover` and the whole body of `measurePhase`.

    **AND IT NOW CARRIES `hr0 : f r = false` — THE RECORD-STARTS-AT-ZERO CONTRACT, AS A
    HYPOTHESIS.** This is not a hypothesis added to make a proof go through; it is the precondition
    the cell genuinely has, and the old shape hid it. A record write is `r := r XOR outcome`
    (`GateLangLower.lean`, `.measure` arm), so the second `Com.meas` reads `xor (f r) (f i)`. With
    `f r = false` that is the outcome and the reset fires exactly when it should. With `f r = true`
    the two cancel: the guard reads `false` on a SET input wire, the reset never runs, and the cell
    does NOT compute `recStep`. The old cell could not see this because it re-measured the qubit
    rather than the record, so its guard never depended on `f r` at all.

    ⇒ This is the same contract `FormalRV/QParamSpec/Parser.lean`'s `checkFile` enforces syntactically
    (write-once + slots in time order); here it appears as the semantic side condition it is. -/
theorem recCell_minusAt (dim i r c : Nat) (hi : i < dim) (hr : r < dim) (hir : i ≠ r)
    (hic : i ≠ c) (hrc : r ≠ c) (f : Nat → Bool) (hr0 : f r = false) :
    c_eval (Com.useq (Com.meas i (Com.embedU (BaseUCom.X r)) Com.cskip)
             (Com.meas r (Com.embedU (BaseUCom.X i)) Com.cskip))
        (minusAt dim c f * (minusAt dim c f)ᴴ)
      = minusAt dim c (recStep f i r) * (minusAt dim c (recStep f i r))ᴴ := by
  rw [BaseCom.c_eval_useq]
  by_cases h : f i
  · -- outcome 1: the record write fires, then the record guard fires and resets the qubit
    rw [meas_on_set_wire _ Com.cskip _
        (by simpa [h] using! proj_minusAt_eq dim i c hi hic f)
        (proj_minusAt_ne dim i c hi hic false f (by simp [h])),
      BaseCom.c_eval_embedU,
      conj_outer_product (uc_eval (BaseUCom.X r : BaseUCom dim)) _,
      x_minusAt dim r c hr hrc]
    -- `update f r (!f r) r` simp-normalises to `!f r`, so the rewrite that turns it into `true`
    -- is `hr0`, not a fact about `update`.
    rw [meas_on_set_wire _ Com.cskip _
        (by simpa [hr0] using! proj_minusAt_eq dim r c hr hrc (update f r (!f r)))
        (proj_minusAt_ne dim r c hr hrc false (update f r (!f r)) (by simp [hr0])),
      BaseCom.c_eval_embedU,
      conj_outer_product (uc_eval (BaseUCom.X i : BaseUCom dim)) _,
      x_minusAt dim i c hi hic]
    rw [show update (update f r (!f r)) i (!update f r (!f r) i) = recStep f i r from by
      rw [update_neq f r i (!f r) hir]
      simp [recStep, h, hr0]]
  · -- outcome 0: neither branch fires, and the record was already clear
    simp only [Bool.not_eq_true] at h
    rw [meas_on_clear_wire _ Com.cskip _
        (proj_minusAt_ne dim i c hi hic true f (by simp [h]))
        (by simpa [h] using! proj_minusAt_eq dim i c hi hic f),
      BaseCom.c_eval_skip,
      meas_on_clear_wire _ Com.cskip _
        (proj_minusAt_ne dim r c hr hrc true f (by simp [hr0]))
        (by simpa [hr0] using! proj_minusAt_eq dim r c hr hrc f),
      BaseCom.c_eval_skip]
    rw [show recStep f i r = f from by
      simp [recStep, h, hr0]
      funext x
      by_cases hx : x = i <;> by_cases hy : x = r <;> simp_all [update]]

/-! ### §D. The joint Born read-off, at an abstract band width -/

/-- Peeling the band projector at its TOP index. -/
theorem recProj_succ (dim rec n : Nat) :
    recProj dim rec (n + 1) = recProj dim rec n * BaseUCom.proj (rec + n) dim false := by
  show ((List.range (n + 1)).map _).prod = ((List.range n).map _).prod * _
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

/-- **THE BAND PROJECTOR ON A `|−⟩`-CARRYING STATE.**  It is the identity when every record wire
    reads `0`, and ANNIHILATES otherwise — no partial collapse, because each record wire is already
    in a computational eigenstate.  ∀ `dim`, ∀ band base, ∀ band WIDTH, ∀ assignment. -/
theorem recProj_minusAt (dim rec c : Nat) : ∀ (n : Nat),
    (∀ i, i < n → rec + i < dim) → (∀ i, i < n → rec + i ≠ c) → ∀ (f : Nat → Bool),
      recProj dim rec n * minusAt dim c f
        = if (List.range n).all (fun i => ! f (rec + i)) then minusAt dim c f else 0 := by
  intro n
  induction n with
  | zero => intro _ _ f; rw [recProj_zero, Matrix.one_mul]; simp
  | succ k ih =>
      intro hd hc f
      have hdk : rec + k < dim := hd k (by omega)
      have hck : rec + k ≠ c := hc k (by omega)
      rw [recProj_succ, Matrix.mul_assoc, proj_minusAt dim (rec + k) c hdk hck false f,
        List.range_succ, List.all_append]
      by_cases h : f (rec + k)
      · rw [ite_eq_right (by simp [h]), Matrix.mul_zero]
        simp [h]
      · simp only [Bool.not_eq_true] at h
        rw [ite_eq_left (by simp [h]), ih (fun i hi => hd i (by omega)) (fun i hi => hc i (by omega)) f]
        simp [h]

/-- **THE READ-OFF.**  `probAllRecordsZero` on a `|−⟩`-carrying state is `1` exactly when the
    whole record band reads `0`, and `0` otherwise.  ∀ `dim`, ∀ band, ∀ width.

    This is the last shared object between DJ's `S`, Grover's `S` and `measurePhase`. -/
theorem probAllRecordsZero_minusAt (dim rec c n : Nat) (hc : c < dim)
    (hd : ∀ i, i < n → rec + i < dim) (hne : ∀ i, i < n → rec + i ≠ c) (f : Nat → Bool) :
    probAllRecordsZero dim (minusAt dim c f * (minusAt dim c f)ᴴ) rec n
      = if (List.range n).all (fun i => ! f (rec + i)) then 1 else 0 := by
  show (Matrix.trace (recProj dim rec n * (minusAt dim c f * (minusAt dim c f)ᴴ)
      * (recProj dim rec n)ᴴ)).re = _
  rw [conj_outer_product (recProj dim rec n) (minusAt dim c f),
    recProj_minusAt dim rec c n hd hne f]
  by_cases h : (List.range n).all (fun i => ! f (rec + i))
  · rw [ite_eq_left h, ite_eq_left h, trace_minusAt dim c hc f]
    simp
  · rw [ite_eq_right h, ite_eq_right h, Matrix.conjTranspose_zero, Matrix.mul_zero]
    simp

theorem ovPsi_eq_minusAt : ovPsi = minusAt 4 1 (fun _ => false) := rfl

#verify_clean FormalRV.Examples.DJ.Spec.funbool_to_nat_update_ne
#verify_clean FormalRV.Examples.DJ.Spec.trace_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.proj_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_f_to_vec
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.minusProj_eq_pad
#verify_clean FormalRV.Examples.DJ.Spec.pad_comm_minusProj
#verify_clean FormalRV.Examples.DJ.Spec.cnot_minusProj
#verify_clean FormalRV.Examples.DJ.Spec.meas_on_set_wire
#verify_clean FormalRV.Examples.DJ.Spec.cnot_off_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.recCell_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.recProj_succ
#verify_clean FormalRV.Examples.DJ.Spec.recProj_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.probAllRecordsZero_minusAt
#verify_clean FormalRV.Examples.DJ.Spec.ovPsi_eq_minusAt

end FormalRV.Examples.DJ.Spec
