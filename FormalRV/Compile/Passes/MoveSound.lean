import FormalRV.QParamPPM.Instrument
import FormalRV.Verifier.ProofGate

/-!
# The general-basis move of the streaming pass: soundness

OCaml: `compiler/lib/qppm_passes/stream_z.ml` (`move_sequence`, `rewrite_span`), `Ppm_transfer.split_z_at`,
`erase_z_branch_at`.  Design: `docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §5.

A cold logical `c` used in arbitrary bases by a span of statements is moved to a hot scratch wire `h`:

    move_out c → h  =  splitZ c h ; eraseZ h c

  * `splitZ c h`: measure `X_h`, correct `Z_h`; measure `Z_c Z_h`, correct `X_h`;
  * `eraseZ h c`: measure `X_c`, correct `Z_c Z_h`.

The span then runs on `h` (a rename of `c`), and `c` is moved back, unless it is consumed.

The statement is the Heisenberg picture of the three measurement-and-correction stages.  Four
Hermitian involutions `X_c, Z_c, X_h, Z_h` (the two qubits' Paulis) generate the algebra; the rest of
the machine is any `R_i` commuting with all four.  The adjoint of the move acts on every operator of
`c` with rest-coefficients by renaming `c` to `h` backwards:

    T†(R₀ + X_h R₁ + Z_h R₂ + X_h Z_h R₃) = R₀ + X_c R₁ + Z_c R₂ + X_c Z_c R₃            (`move_out_sound`)

so the state of `c` is on `h` afterwards, with its correlations to the rest, and with the corrections
applied (no tracked frame is left over).  `move_back_sound` is the same theorem for the swapped
roles.  `move_span_consumed`: when the relocated span `S'` is the original `S` with `c` renamed
to `h` on the rest's observables, `(T ; S')† = S†` on them: the cold wire is dead after the span and
the scratch wire is traced out.  `move_span_back`: with the move back, the three-part program has the
adjoint of `S` on every operator of `c` with rest-coefficients.

What is not proved: that the OCaml span is the rename of the original (`hspan`, taken as hypothesis,
like `hspec` of `StreamZ.stream_sound_call`), and the Kraus form of the lattice-surgery implementation
of the measurements.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open scoped Matrix

namespace FormalRV.Compile.Passes.MoveSound

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The Paulis of the cold wire `c` and the scratch wire `h`. -/
structure Tele (d : Type*) [Fintype d] [DecidableEq d] where
  Xc : Matrix d d ℂ
  Zc : Matrix d d ℂ
  Xh : Matrix d d ℂ
  Zh : Matrix d d ℂ
  sq_Xc : Xc * Xc = 1
  sq_Zc : Zc * Zc = 1
  sq_Xh : Xh * Xh = 1
  sq_Zh : Zh * Zh = 1
  anti_c : Zc * Xc = -(Xc * Zc)
  anti_h : Zh * Xh = -(Xh * Zh)
  comm_XcXh : Xc * Xh = Xh * Xc
  comm_XcZh : Xc * Zh = Zh * Xc
  comm_ZcXh : Zc * Xh = Xh * Zc
  comm_ZcZh : Zc * Zh = Zh * Zc

/-- The swap `c ↔ h`. -/
def Tele.swap (T : Tele d) : Tele d where
  Xc := T.Xh
  Zc := T.Zh
  Xh := T.Xc
  Zh := T.Zc
  sq_Xc := T.sq_Xh
  sq_Zc := T.sq_Zh
  sq_Xh := T.sq_Xc
  sq_Zh := T.sq_Zc
  anti_c := T.anti_h
  anti_h := T.anti_c
  comm_XcXh := T.comm_XcXh.symm
  comm_XcZh := T.comm_ZcXh.symm
  comm_ZcXh := T.comm_XcZh.symm
  comm_ZcZh := T.comm_ZcZh.symm

/-- `R` commutes with the four generators. -/
structure Rest (T : Tele d) (R : Matrix d d ℂ) : Prop where
  Xc : R * T.Xc = T.Xc * R
  Zc : R * T.Zc = T.Zc * R
  Xh : R * T.Xh = T.Xh * R
  Zh : R * T.Zh = T.Zh * R

/-- The half-projector `(1 ± M)/2` on the outcome `b` (`false`: `+1`). -/
noncomputable def proj (M : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  if b then (2⁻¹ : ℂ) • (1 - M) else (2⁻¹ : ℂ) • (1 + M)

/-- The adjoint of one stage: measure `M`, correct by `C` on the outcome `-1`, in the Heisenberg
picture: `P₊ O P₊ + P₋ C O C P₋`. -/
noncomputable def stage (M C O : Matrix d d ℂ) : Matrix d d ℂ :=
  proj M false * O * proj M false + proj M true * (C * O * C) * proj M true

theorem proj_false (M : Matrix d d ℂ) : proj M false = (2⁻¹ : ℂ) • (1 + M) := by simp [proj]
theorem proj_true (M : Matrix d d ℂ) : proj M true = (2⁻¹ : ℂ) • (1 - M) := by simp [proj]

/-- A stage whose measured operator commutes with the observable and whose correction commutes with it
leaves it alone. -/
theorem stage_comm (M C O : Matrix d d ℂ) (hM : M * M = 1)
    (hMO : M * O = O * M) (hCO : C * O * C = O) : stage M C O = O := by
  have hOM : O * M = M * O := hMO.symm
  unfold stage
  rw [hCO, proj_false, proj_true]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
  have h1 : M * O * M = O := by rw [hMO, mul_assoc, hM, mul_one]
  rw [h1, hMO]
  module

/-- A stage whose correction flips the sign of the observable multiplies it by the measured operator. -/
theorem stage_anti (M C O : Matrix d d ℂ) (hM : M * M = 1)
    (hMO : M * O = O * M) (hCO : C * O * C = -O) : stage M C O = O * M := by
  unfold stage
  rw [hCO, proj_false, proj_true]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    mul_neg, neg_mul]
  have h1 : M * O * M = O := by rw [hMO, mul_assoc, hM, mul_one]
  rw [h1, hMO]
  module

namespace Tele

variable (T : Tele d)

/-- The adjoint of the move `c → h`, `T₁† ∘ T₂† ∘ T₃†`: the measurements of `X_h`, of `Z_c Z_h`, of
`X_c`, with corrections `Z_h`, `X_h`, `Z_c Z_h`. -/
noncomputable def adj (O : Matrix d d ℂ) : Matrix d d ℂ :=
  stage T.Xh T.Zh (stage (T.Zc * T.Zh) T.Xh (stage T.Xc (T.Zc * T.Zh) O))

end Tele

/-! ## Commutation tools -/

section Algebra

variable (T : Tele d)

/-- All the pair rules, in the form `a * (b * x)`. -/
theorem Zc_Xc_x (x : Matrix d d ℂ) : T.Zc * (T.Xc * x) = -(T.Xc * (T.Zc * x)) := by
  rw [← mul_assoc, T.anti_c, neg_mul, mul_assoc]
theorem Zh_Xh_x (x : Matrix d d ℂ) : T.Zh * (T.Xh * x) = -(T.Xh * (T.Zh * x)) := by
  rw [← mul_assoc, T.anti_h, neg_mul, mul_assoc]
theorem Xh_Xc_x (x : Matrix d d ℂ) : T.Xh * (T.Xc * x) = T.Xc * (T.Xh * x) := by
  rw [← mul_assoc, ← T.comm_XcXh, mul_assoc]
theorem Zh_Xc_x (x : Matrix d d ℂ) : T.Zh * (T.Xc * x) = T.Xc * (T.Zh * x) := by
  rw [← mul_assoc, ← T.comm_XcZh, mul_assoc]
theorem Xh_Zc_x (x : Matrix d d ℂ) : T.Xh * (T.Zc * x) = T.Zc * (T.Xh * x) := by
  rw [← mul_assoc, ← T.comm_ZcXh, mul_assoc]
theorem Zh_Zc_x (x : Matrix d d ℂ) : T.Zh * (T.Zc * x) = T.Zc * (T.Zh * x) := by
  rw [← mul_assoc, ← T.comm_ZcZh, mul_assoc]
theorem Xc_sq_x (x : Matrix d d ℂ) : T.Xc * (T.Xc * x) = x := by rw [← mul_assoc, T.sq_Xc, one_mul]
theorem Zc_sq_x (x : Matrix d d ℂ) : T.Zc * (T.Zc * x) = x := by rw [← mul_assoc, T.sq_Zc, one_mul]
theorem Xh_sq_x (x : Matrix d d ℂ) : T.Xh * (T.Xh * x) = x := by rw [← mul_assoc, T.sq_Xh, one_mul]
theorem Zh_sq_x (x : Matrix d d ℂ) : T.Zh * (T.Zh * x) = x := by rw [← mul_assoc, T.sq_Zh, one_mul]

/-- The rest commutes through, `R * (g * x) = g * (R * x)`. -/
theorem Rest.Xc_x {R : Matrix d d ℂ} (h : Rest T R) (x : Matrix d d ℂ) :
    R * (T.Xc * x) = T.Xc * (R * x) := by rw [← mul_assoc, h.Xc, mul_assoc]
theorem Rest.Zc_x {R : Matrix d d ℂ} (h : Rest T R) (x : Matrix d d ℂ) :
    R * (T.Zc * x) = T.Zc * (R * x) := by rw [← mul_assoc, h.Zc, mul_assoc]
theorem Rest.Xh_x {R : Matrix d d ℂ} (h : Rest T R) (x : Matrix d d ℂ) :
    R * (T.Xh * x) = T.Xh * (R * x) := by rw [← mul_assoc, h.Xh, mul_assoc]
theorem Rest.Zh_x {R : Matrix d d ℂ} (h : Rest T R) (x : Matrix d d ℂ) :
    R * (T.Zh * x) = T.Zh * (R * x) := by rw [← mul_assoc, h.Zh, mul_assoc]

end Algebra


/-! ## The move out -/

set_option hygiene false in
/-- Normal ordering `X_c < Z_c < X_h < Z_h`, the rest to the right (`T` and `hR` in scope). -/
local macro "tele" : tactic => `(tactic| simp only [mul_assoc, Zc_Xc_x T, Zh_Xh_x T, Xh_Xc_x T, Zh_Xc_x T,
    Xh_Zc_x T, Zh_Zc_x T, Xc_sq_x T, Zc_sq_x T, Xh_sq_x T, Zh_sq_x T, Rest.Xc_x T hR, Rest.Zc_x T hR,
    Rest.Xh_x T hR, Rest.Zh_x T hR, hR.Xc, hR.Zc, hR.Xh, hR.Zh, T.anti_c, T.anti_h, T.comm_XcXh.symm,
    T.comm_XcZh.symm, T.comm_ZcXh.symm, T.comm_ZcZh.symm, T.sq_Xc, T.sq_Zc, T.sq_Xh, T.sq_Zh,
    mul_neg, neg_mul, neg_neg, mul_one, one_mul] <;> try module)

variable (T : Tele d) {R : Matrix d d ℂ} (hR : Rest T R)

include hR in
theorem adj_one : T.adj R = R := by
  unfold Tele.adj
  rw [stage_comm T.Xc (T.Zc * T.Zh) R T.sq_Xc hR.Xc.symm (by tele)]
  rw [stage_comm (T.Zc * T.Zh) T.Xh R (by tele) (by tele) (by tele)]
  exact stage_comm T.Xh T.Zh R T.sq_Xh hR.Xh.symm (by tele)

include hR in
theorem adj_Zh : T.adj (T.Zh * R) = T.Zc * R := by
  unfold Tele.adj
  rw [stage_comm T.Xc (T.Zc * T.Zh) (T.Zh * R) T.sq_Xc (by tele) (by tele)]
  rw [stage_anti (T.Zc * T.Zh) T.Xh (T.Zh * R) (by tele) (by tele) (by tele)]
  have : T.Zh * R * (T.Zc * T.Zh) = T.Zc * R := by tele
  rw [this]
  exact stage_comm T.Xh T.Zh (T.Zc * R) T.sq_Xh (by tele) (by tele)

include hR in
theorem adj_Xh : T.adj (T.Xh * R) = T.Xc * R := by
  unfold Tele.adj
  rw [stage_anti T.Xc (T.Zc * T.Zh) (T.Xh * R) T.sq_Xc (by tele) (by tele)]
  rw [stage_comm (T.Zc * T.Zh) T.Xh (T.Xh * R * T.Xc) (by tele) (by tele) (by tele)]
  have h1 : T.Xh * R * T.Xc * T.Xh = T.Xh * R * T.Xc * T.Xh := rfl
  rw [stage_anti T.Xh T.Zh (T.Xh * R * T.Xc) T.sq_Xh (by tele) (by tele)]
  tele

include hR in
theorem adj_XhZh : T.adj (T.Xh * (T.Zh * R)) = T.Xc * (T.Zc * R) := by
  unfold Tele.adj
  rw [stage_anti T.Xc (T.Zc * T.Zh) (T.Xh * (T.Zh * R)) T.sq_Xc (by tele) (by tele)]
  rw [stage_anti (T.Zc * T.Zh) T.Xh (T.Xh * (T.Zh * R) * T.Xc) (by tele) (by tele) (by tele)]
  rw [stage_anti T.Xh T.Zh (T.Xh * (T.Zh * R) * T.Xc * (T.Zc * T.Zh)) T.sq_Xh (by tele) (by tele)]
  tele


/-! ## Linearity, the full statement, the span -/

theorem stage_add (M C A B : Matrix d d ℂ) : stage M C (A + B) = stage M C A + stage M C B := by
  unfold stage
  simp only [mul_add, add_mul]
  abel

theorem Tele.adj_add (A B : Matrix d d ℂ) : T.adj (A + B) = T.adj A + T.adj B := by
  unfold Tele.adj
  rw [stage_add, stage_add, stage_add]

/-- An operator of the scratch wire `h` with rest-coefficients, in the Pauli basis. -/
noncomputable def pauliH (T : Tele d) (R0 R1 R2 R3 : Matrix d d ℂ) : Matrix d d ℂ :=
  R0 + T.Xh * R1 + T.Zh * R2 + T.Xh * (T.Zh * R3)

/-- The same operator of the cold wire `c`. -/
noncomputable def pauliC (T : Tele d) (R0 R1 R2 R3 : Matrix d d ℂ) : Matrix d d ℂ :=
  R0 + T.Xc * R1 + T.Zc * R2 + T.Xc * (T.Zc * R3)

theorem Rest.swap {T : Tele d} {R : Matrix d d ℂ} (h : Rest T R) : Rest T.swap R :=
  ⟨h.Xh, h.Zh, h.Xc, h.Zc⟩

/-- **Move soundness.**  The adjoint of the move `c → h` renames the scratch wire's operators to the cold
wire's, backwards: the state of `c` is on `h` afterwards, with its correlations to the rest, up to
nothing (the corrections are applied). -/
theorem move_out_sound (T : Tele d) {R0 R1 R2 R3 : Matrix d d ℂ}
    (h0 : Rest T R0) (h1 : Rest T R1) (h2 : Rest T R2) (h3 : Rest T R3) :
    T.adj (pauliH T R0 R1 R2 R3) = pauliC T R0 R1 R2 R3 := by
  unfold pauliH pauliC
  rw [Tele.adj_add, Tele.adj_add, Tele.adj_add, adj_one T h0, adj_Xh T h1, adj_Zh T h2, adj_XhZh T h3]

/-- The move back `h → c` is the same theorem with the roles swapped. -/
theorem move_back_sound (T : Tele d) {R0 R1 R2 R3 : Matrix d d ℂ}
    (h0 : Rest T R0) (h1 : Rest T R1) (h2 : Rest T R2) (h3 : Rest T R3) :
    T.swap.adj (pauliC T R0 R1 R2 R3) = pauliH T R0 R1 R2 R3 :=
  move_out_sound T.swap h0.swap h1.swap h2.swap h3.swap

/-- **The call-level move of a consumed wire.**  The span `S` acts on `c` and the rest; the relocated span
`S'` is `S` with `c` renamed to `h` (hypothesis `hspan`: on every rest observable `R` the adjoint of `S`
is an operator of `c` with rest-coefficients and the adjoint of `S'` is the same operator of `h`).  Then
the move out followed by `S'` has the adjoint of `S` on the rest: the cold wire is dead after the span
and the scratch wire is traced out, no move back. -/
theorem move_span_consumed (T : Tele d) (Sadj Sadj' : Matrix d d ℂ → Matrix d d ℂ)
    (hspan : ∀ R, Rest T R → ∃ R0 R1 R2 R3, Rest T R0 ∧ Rest T R1 ∧ Rest T R2 ∧ Rest T R3 ∧
      Sadj R = pauliC T R0 R1 R2 R3 ∧ Sadj' R = pauliH T R0 R1 R2 R3)
    (R : Matrix d d ℂ) (hR : Rest T R) :
    T.adj (Sadj' R) = Sadj R := by
  obtain ⟨R0, R1, R2, R3, h0, h1, h2, h3, hc, hh⟩ := hspan R hR
  rw [hh, hc]
  exact move_out_sound T h0 h1 h2 h3

/-- **The move and move back of a wire that is not consumed.**  With `hspan` for the operators of `c` with
rest-coefficients, the three-part program (move out, `S'`, move back) has the adjoint of `S` on them: the
cold wire is exactly as the original leaves it. -/
theorem move_span_back (T : Tele d) (Sadj Sadj' : Matrix d d ℂ → Matrix d d ℂ)
    (hspan : ∀ R0 R1 R2 R3, Rest T R0 → Rest T R1 → Rest T R2 → Rest T R3 →
      ∃ R0' R1' R2' R3', Rest T R0' ∧ Rest T R1' ∧ Rest T R2' ∧ Rest T R3' ∧
        Sadj (pauliC T R0 R1 R2 R3) = pauliC T R0' R1' R2' R3' ∧
        Sadj' (pauliH T R0 R1 R2 R3) = pauliH T R0' R1' R2' R3')
    {R0 R1 R2 R3 : Matrix d d ℂ} (h0 : Rest T R0) (h1 : Rest T R1) (h2 : Rest T R2) (h3 : Rest T R3) :
    T.adj (Sadj' (T.swap.adj (pauliC T R0 R1 R2 R3))) = Sadj (pauliC T R0 R1 R2 R3) := by
  obtain ⟨R0', R1', R2', R3', h0', h1', h2', h3', hc, hh⟩ := hspan R0 R1 R2 R3 h0 h1 h2 h3
  rw [move_back_sound T h0 h1 h2 h3, hh, hc]
  exact move_out_sound T h0' h1' h2' h3'

end FormalRV.Compile.Passes.MoveSound

open FormalRV.Compile.Passes.MoveSound in
#verify_clean move_out_sound
open FormalRV.Compile.Passes.MoveSound in
#verify_clean move_back_sound
open FormalRV.Compile.Passes.MoveSound in
#verify_clean move_span_consumed
open FormalRV.Compile.Passes.MoveSound in
#verify_clean move_span_back
