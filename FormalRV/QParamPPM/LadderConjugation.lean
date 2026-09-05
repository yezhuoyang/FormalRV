/-
  FormalRV.QParamPPM.LadderConjugation
  ────────────────────────────────────
  **★★★★★★ THE CX LADDER CONJUGATES THE PARITY PROJECTOR INTO THE PAULI-PRODUCT PROJECTOR.**

  This is the missing FOUNDATION under `measP`, and the tree has had nothing like it: a search for
  a two-factor Pauli projector at general wires (`padZZ`, `projZZ`, …) returns NOTHING outside
  `QuarterRotChannel`'s hand-built `Fin 4` matrices, which are one data qubit plus one ancilla and
  do not lift.

  ## WHY IT IS THE FOUNDATION

  `ToCirc.measPCircAtWire` lowers `measure P -> m[k]` to

      basis-change ; CX q₁→measAnc ; … ; measure measAnc ; … ; CX q₁→measAnc ; un-basis-change

  so the compiled circuit measures `Z` on ONE ancilla.  Everything about the gadget being a
  measurement OF `P` lives in what the ladder does to that projector — and that is the single
  conjugation `CNOT · Z_t · CNOT = Z_c · Z_t`, iterated.

  ## ★★ THE PROOF IS RING ALGEBRA, AND §1 KEEPS IT THAT WAY

  `pad_ctrl` is DEFINITIONALLY `P₀ᶜ + P₁ᶜ·M_t`, so the conjugation expands into four terms of which
  two die on `P₀P₁ = 0`.  §1 does that in an arbitrary ring, from the eight facts it actually uses;
  §2 discharges those at `pad_u`.  ⚠ Deliberate: at matrix level the same argument drowns in
  `Matrix.mul_assoc` rewriting, and an abstract statement is also the honest one — nothing here is
  about matrices.

  ## ⚠⚠ WHAT THIS IS **NOT**

  It is not the `measP` channel identity, and it is not the `quarterRot` leaf.  It is the operator
  fact both of those are built on.  See `QParamSpecPPM/LoweringComposition.lean` for what the
  remaining leaf has to say, and note that §§7–8 there already remove the JUNK half of the work.
-/
import FormalRV.Core.UnitarySem.UnitarySemantics
import FormalRV.Core.UComUnitary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM.LadderConjugation

open FormalRV.Framework
open Matrix

/-! ## §1 ★★★★★ THE CONJUGATION, IN AN ARBITRARY RING -/

/-- ★★★★★★ **`(P₀ + P₁·X)·Z·(P₀ + P₁·X) = (P₀ − P₁)·Z`.**

Read: conjugating the target's `Z` by a controlled-`X` multiplies in the control's `Z`.  That is
the whole of "the ladder copies the parity onto the ancilla", with no geometry and no matrices.

⚠ EVERY HYPOTHESIS IS USED.  The two `= 0` facts kill the cross terms; `hxz` is what turns the
surviving `P₁` term's sign; the four commutations are the disjointness of control and target. -/
theorem ctrl_conj_target {R : Type} [Ring R] (p0 p1 x z : R)
    (h00 : p0 * p0 = p0) (h11 : p1 * p1 = p1) (h01 : p0 * p1 = 0) (h10 : p1 * p0 = 0)
    (hxz : x * (z * x) = -z)
    (hp0x : p0 * x = x * p0) (hp1x : p1 * x = x * p1)
    (hp0z : p0 * z = z * p0) (hp1z : p1 * z = z * p1) :
    (p0 + p1 * x) * z * (p0 + p1 * x) = (p0 - p1) * z := by
  have e1 : p0 * z * p0 = z * p0 := by
    calc p0 * z * p0 = (z * p0) * p0 := by rw [hp0z]
      _ = z * (p0 * p0) := by noncomm_ring
      _ = z * p0 := by rw [h00]
  have e2 : p0 * z * (p1 * x) = 0 := by
    calc p0 * z * (p1 * x) = (z * p0) * (p1 * x) := by rw [hp0z]
      _ = z * ((p0 * p1) * x) := by noncomm_ring
      _ = z * ((0 : R) * x) := by rw [h01]
      _ = 0 := by noncomm_ring
  have e3 : p1 * x * z * p0 = 0 := by
    calc p1 * x * z * p0 = p1 * x * (z * p0) := by noncomm_ring
      _ = p1 * x * (p0 * z) := by rw [← hp0z]
      _ = p1 * (x * p0) * z := by noncomm_ring
      _ = p1 * (p0 * x) * z := by rw [← hp0x]
      _ = (p1 * p0) * (x * z) := by noncomm_ring
      _ = (0 : R) * (x * z) := by rw [h10]
      _ = 0 := by noncomm_ring
  have e4 : p1 * x * z * (p1 * x) = -(z * p1) := by
    calc p1 * x * z * (p1 * x) = p1 * x * (z * p1) * x := by noncomm_ring
      _ = p1 * x * (p1 * z) * x := by rw [← hp1z]
      _ = p1 * (x * p1) * (z * x) := by noncomm_ring
      _ = p1 * (p1 * x) * (z * x) := by rw [← hp1x]
      _ = (p1 * p1) * (x * (z * x)) := by noncomm_ring
      _ = p1 * (x * (z * x)) := by rw [h11]
      _ = p1 * (-z) := by rw [hxz]
      _ = -(p1 * z) := by noncomm_ring
      _ = -(z * p1) := by rw [hp1z]
  calc (p0 + p1 * x) * z * (p0 + p1 * x)
      = p0 * z * p0 + p0 * z * (p1 * x) + (p1 * x * z * p0 + p1 * x * z * (p1 * x)) := by
        noncomm_ring
    _ = z * p0 + 0 + (0 + -(z * p1)) := by rw [e1, e2, e3, e4]
    _ = z * p0 - z * p1 := by noncomm_ring
    _ = p0 * z - p1 * z := by rw [hp0z, hp1z]
    _ = (p0 - p1) * z := by noncomm_ring

/-- ★ CONJUGATION BY COMMUTING FACTORS COMMUTES.  ⚠ No Hermiticity needed anywhere: the second
commutation `Qᴴ Pᴴ = Pᴴ Qᴴ` is the conjugate transpose of the first, always.
★ ONE COPY, HERE — `QParamSpecPPM/LoweringComposition.lean` uses it too. -/
theorem conj_comm_step {dim : Nat} (P Q : Square dim) (h : P * Q = Q * P) (σ : Square dim) :
    P * (Q * σ * Qᴴ) * Pᴴ = Q * (P * σ * Pᴴ) * Qᴴ := by
  have h' : Qᴴ * Pᴴ = Pᴴ * Qᴴ := by
    have hc := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hc
    exact hc
  calc P * (Q * σ * Qᴴ) * Pᴴ = (P * Q) * σ * (Qᴴ * Pᴴ) := by simp only [Matrix.mul_assoc]
    _ = (Q * P) * σ * (Pᴴ * Qᴴ) := by rw [h, h']
    _ = Q * (P * σ * Pᴴ) * Qᴴ := by simp only [Matrix.mul_assoc]

/-- ★★★★★ **THE OTHER CONTROLLED CONJUGATION** — what a rung does to the TARGET's `|0⟩` projector:
`(p₀ + p₁x)·a₀·(p₀ + p₁x) = p₀a₀ + p₁a₁`, the CORRELATED subspace.
⚠ Same four-term expansion as `ctrl_conj_target`, different surviving terms. -/
theorem ctrl_conj_targetProj {R : Type} [Ring R] (p0 p1 a0 a1 x : R)
    (h00 : p0 * p0 = p0) (h11 : p1 * p1 = p1) (h01 : p0 * p1 = 0) (h10 : p1 * p0 = 0)
    (hxa : x * (a0 * x) = a1)
    (hp0a : p0 * a0 = a0 * p0) (hp1a : p1 * a0 = a0 * p1)
    (hp0x : p0 * x = x * p0) (hp1x : p1 * x = x * p1) :
    (p0 + p1 * x) * a0 * (p0 + p1 * x) = p0 * a0 + p1 * a1 := by
  have e1 : p0 * a0 * p0 = p0 * a0 := by
    calc p0 * a0 * p0 = (a0 * p0) * p0 := by rw [hp0a]
      _ = a0 * (p0 * p0) := by noncomm_ring
      _ = a0 * p0 := by rw [h00]
      _ = p0 * a0 := by rw [hp0a]
  have e2 : p0 * a0 * (p1 * x) = 0 := by
    calc p0 * a0 * (p1 * x) = (a0 * p0) * (p1 * x) := by rw [hp0a]
      _ = a0 * ((p0 * p1) * x) := by noncomm_ring
      _ = a0 * ((0 : R) * x) := by rw [h01]
      _ = 0 := by noncomm_ring
  have e3 : p1 * x * a0 * p0 = 0 := by
    calc p1 * x * a0 * p0 = p1 * x * (a0 * p0) := by noncomm_ring
      _ = p1 * x * (p0 * a0) := by rw [← hp0a]
      _ = p1 * (x * p0) * a0 := by noncomm_ring
      _ = p1 * (p0 * x) * a0 := by rw [← hp0x]
      _ = (p1 * p0) * (x * a0) := by noncomm_ring
      _ = (0 : R) * (x * a0) := by rw [h10]
      _ = 0 := by noncomm_ring
  have e4 : p1 * x * a0 * (p1 * x) = p1 * a1 := by
    calc p1 * x * a0 * (p1 * x) = p1 * x * (a0 * p1) * x := by noncomm_ring
      _ = p1 * x * (p1 * a0) * x := by rw [← hp1a]
      _ = p1 * (x * p1) * (a0 * x) := by noncomm_ring
      _ = p1 * (p1 * x) * (a0 * x) := by rw [← hp1x]
      _ = (p1 * p1) * (x * (a0 * x)) := by noncomm_ring
      _ = p1 * (x * (a0 * x)) := by rw [h11]
      _ = p1 * a1 := by rw [hxa]
  calc (p0 + p1 * x) * a0 * (p0 + p1 * x)
      = p0 * a0 * p0 + p0 * a0 * (p1 * x) + (p1 * x * a0 * p0 + p1 * x * a0 * (p1 * x)) := by
        noncomm_ring
    _ = p0 * a0 + 0 + (0 + p1 * a1) := by rw [e1, e2, e3, e4]
    _ = p0 * a0 + p1 * a1 := by abel

/-- ★ `X_A` IS HERMITIAN — used to turn one commutation into the two `mixOn_resourceLocal` wants. -/
theorem padX_conjTranspose (dim A : Nat) :
    (pad_u dim A σx)ᴴ = pad_u dim A σx := by
  rw [pad_u_conjTranspose]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]

/-! ## §2 ★★★★★ AT THE REAL `CNOT` — `CNOT(c,t) · Z_t · CNOT(c,t) = Z_c · Z_t`

★ `ueval_cnot dim c t` is `pad_ctrl dim c t σx`, which is DEFINITIONALLY `P₀ᶜ + P₁ᶜ·X_t`, so §1
applies with no unfolding lemma at all. -/

theorem proj0_sub_proj1 : proj0 - proj1 = σz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, σz]

theorem σx_σz_σx : σx * (σz * σx) = -σz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, σz, Matrix.mul_apply, Fin.sum_univ_two]

/-- ★★★★★★ **THE LADDER'S ONE RUNG.**  Conjugating the target's `Z` by a `CNOT` multiplies in the
control's `Z` — the operator content of "the ladder copies the parity onto the ancilla".

⚠ `c ≠ t` IS LOAD-BEARING and is not decoration: at `c = t` the control decomposition collapses
(`pad_ctrl_same_qubit`) and the statement is false. -/
theorem cnot_conj_padZ (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    ueval_cnot dim c t * pad_u dim t σz * ueval_cnot dim c t
      = pad_u dim c σz * pad_u dim t σz := by
  have hcomm : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim c A * pad_u dim t B = pad_u dim t B * pad_u dim c A :=
    fun A B => pad_u_disjoint_comm dim c t A B hc ht hct
  have hstep := ctrl_conj_target (R := Square dim)
    (pad_u dim c proj0) (pad_u dim c proj1) (pad_u dim t σx) (pad_u dim t σz)
    (by rw [pad_u_mul_pad_u, proj0_mul_proj0])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj1])
    (by rw [pad_u_mul_pad_u, proj0_mul_proj1, pad_u_zero])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero])
    (by rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_σz_σx, pad_u_neg])
    (hcomm proj0 σx) (hcomm proj1 σx) (hcomm proj0 σz) (hcomm proj1 σz)
  -- `ueval_cnot` IS the projector decomposition, definitionally
  show (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx) * pad_u dim t σz
        * (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx)
      = pad_u dim c σz * pad_u dim t σz
  rw [hstep, ← pad_u_sub, proj0_sub_proj1]

/-! ## §3 ★★★★★ THE TWO-FACTOR LADDER — what a `measure Z q Z anc` actually builds

`measPCircAtWire` emits `CX Q→M ; CX A→M` before the measurement.  As a matrix the second acts
LAST, so the conjugation of `Z_M` runs outward through `CX A→M` first, then `CX Q→M`.

★ THE SECOND RUNG COSTS NOTHING NEW: after the first, the accumulated `Z_A` sits on a wire the
other `CNOT` does not touch, so it commutes past it (`pad_u_pad_ctrl_disjoint_comm`) and §2 applies
again unchanged. -/

/-- ★★★★★★ **THE PARITY LADDER TURNS THE ANCILLA'S `Z` INTO THE PAULI PRODUCT `Z_A · Z_Q · Z_M`.**

⚠⚠ THE TWO SIDES ARE IN **OPPOSITE ORDERS**, AND THAT IS THE CIRCUIT, NOT A TYPO.
`measPCircAtWire` emits `lad = CX Q→M ; CX A→M` and `unl = ws.reverse` = `CX A→M ; CX Q→M`, and
`uc_eval` of a `.seq` multiplies the SECOND factor on the LEFT.  So

    U_lad = CNOT(A,M) · CNOT(Q,M)        U_unl = CNOT(Q,M) · CNOT(A,M) = U_ladᴴ

and the operator the gadget builds is `U_unl · Π_M · U_lad`.  ★ That `U_unl` is `U_ladᴴ` is exactly
why the ladder is undone and `measAnc` comes back to `|0⟩` — the file's own claim, here as algebra.

⚠ MY FIRST TRANSCRIPTION PUT THE SAME ORDER ON BOTH SIDES.  It typechecked; it was simply a
different circuit, and only the failed proof caught it.  Same trap the deleted lane recorded at this
very function. -/
theorem ladder2_conj_padZ (dim Q A M : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) :
    (ueval_cnot dim Q M * ueval_cnot dim A M) * pad_u dim M σz
        * (ueval_cnot dim A M * ueval_cnot dim Q M)
      = pad_u dim A σz * (pad_u dim Q σz * pad_u dim M σz) := by
  have hZA : pad_u dim A σz * ueval_cnot dim Q M = ueval_cnot dim Q M * pad_u dim A σz :=
    pad_u_pad_ctrl_disjoint_comm dim A Q M σz σx (Ne.symm hQA) hAM
  calc (ueval_cnot dim Q M * ueval_cnot dim A M) * pad_u dim M σz
          * (ueval_cnot dim A M * ueval_cnot dim Q M)
      = ueval_cnot dim Q M
          * (ueval_cnot dim A M * pad_u dim M σz * ueval_cnot dim A M)
          * ueval_cnot dim Q M := by simp only [Matrix.mul_assoc]
    _ = ueval_cnot dim Q M * (pad_u dim A σz * pad_u dim M σz) * ueval_cnot dim Q M := by
        rw [cnot_conj_padZ dim A M hA hM hAM]
    _ = pad_u dim A σz * (ueval_cnot dim Q M * pad_u dim M σz * ueval_cnot dim Q M) := by
        rw [show ueval_cnot dim Q M * (pad_u dim A σz * pad_u dim M σz)
              = pad_u dim A σz * (ueval_cnot dim Q M * pad_u dim M σz) from by
              rw [← Matrix.mul_assoc, ← hZA, Matrix.mul_assoc]]
        simp only [Matrix.mul_assoc]
    _ = pad_u dim A σz * (pad_u dim Q σz * pad_u dim M σz) := by
        rw [cnot_conj_padZ dim Q M hQ hM hQM]

/-! ## §4 ★★★★★★ AND AT THE **PROJECTOR** — the gadget really is a measurement of `Z_Q · Z_A`

§3 is about the observable `Z_M`.  What the circuit actually sandwiches is the outcome PROJECTOR,
and lifting §3 to it is linearity plus one fact: the unladder undoes the ladder, `U_unl · U_lad = 1`.

★ THAT SECOND FACT IS WHY `measAnc` IS REUSABLE ACROSS THE WHOLE PROGRAM — `ToCirc` claims exactly
this in prose ("undoing the ladder XORs the parity back in, so it returns to `|0⟩` exactly"), and
here it is as the algebra the claim rests on. -/

/-- `+1` on the `false` branch, `−1` on the `true` branch — the eigenvalue the outcome records. -/
noncomputable def signOf (b : Bool) : ℂ := if b then -1 else 1

/-- ★ A computational-basis projector is `(1 ± Z)/2`. -/
theorem proj_eq_half (dim M : Nat) (hM : M < dim) (b : Bool) :
    BaseUCom.proj M dim b = (1 / 2 : ℂ) • ((1 : Square dim) + signOf b • pad_u dim M σz) := by
  have hone : (1 : Square dim) = pad_u dim M σi := (pad_u_id hM).symm
  cases b
  · show pad_u dim M proj0 = _
    rw [hone, signOf, if_neg (by decide), one_smul, ← pad_u_add, ← pad_u_smul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, σi, σz] <;> norm_num
  · show pad_u dim M proj1 = _
    rw [hone, signOf, if_pos rfl, ← pad_u_smul, ← pad_u_add, ← pad_u_smul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, σi, σz] <;> norm_num

/-- ★★ **`CNOT` IS AN INVOLUTION**, in an arbitrary ring — the four terms again, and this time three
of them collapse. -/
theorem ctrl_involutive {R : Type} [Ring R] (p0 p1 x : R)
    (h00 : p0 * p0 = p0) (h11 : p1 * p1 = p1) (h01 : p0 * p1 = 0) (h10 : p1 * p0 = 0)
    (hxx : x * x = 1) (hsum : p0 + p1 = 1) (hp0x : p0 * x = x * p0) :
    (p0 + p1 * x) * (p0 + p1 * x) = 1 := by
  have hp1x : p1 * x = x * p1 := by
    have hp1 : p1 = 1 - p0 := by rw [← hsum]; noncomm_ring
    rw [hp1, sub_mul, mul_sub, one_mul, mul_one, hp0x]
  have e2 : p0 * (p1 * x) = 0 := by
    calc p0 * (p1 * x) = (p0 * p1) * x := by noncomm_ring
      _ = (0 : R) * x := by rw [h01]
      _ = 0 := by noncomm_ring
  have e3 : p1 * x * p0 = 0 := by
    calc p1 * x * p0 = p1 * (x * p0) := by noncomm_ring
      _ = p1 * (p0 * x) := by rw [← hp0x]
      _ = (p1 * p0) * x := by noncomm_ring
      _ = (0 : R) * x := by rw [h10]
      _ = 0 := by noncomm_ring
  have e4 : p1 * x * (p1 * x) = p1 := by
    calc p1 * x * (p1 * x) = p1 * (x * p1) * x := by noncomm_ring
      _ = p1 * (p1 * x) * x := by rw [← hp1x]
      _ = (p1 * p1) * (x * x) := by noncomm_ring
      _ = p1 * (1 : R) := by rw [h11, hxx]
      _ = p1 := by noncomm_ring
  calc (p0 + p1 * x) * (p0 + p1 * x)
      = p0 * p0 + p0 * (p1 * x) + (p1 * x * p0 + p1 * x * (p1 * x)) := by noncomm_ring
    _ = p0 + 0 + (0 + p1) := by rw [h00, e2, e3, e4]
    _ = 1 := by rw [← hsum]; abel

/-- ★ `CNOT · CNOT = 1` at the real padding. -/
theorem cnot_involutive (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    ueval_cnot dim c t * ueval_cnot dim c t = 1 := by
  show (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx)
      * (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx) = 1
  refine ctrl_involutive (R := Square dim) _ _ _
    (by rw [pad_u_mul_pad_u, proj0_mul_proj0])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj1])
    (by rw [pad_u_mul_pad_u, proj0_mul_proj1, pad_u_zero])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero])
    (by rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id ht])
    (by rw [← pad_u_add, proj0_add_proj1_eq_id, pad_u_id hc])
    (pad_u_disjoint_comm dim c t proj0 σx hc ht hct)

/-- ★ …hence the unladder really does undo the ladder. -/
theorem unladder_ladder (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQM : Q ≠ M) (hAM : A ≠ M) :
    (ueval_cnot dim Q M * ueval_cnot dim A M) * (ueval_cnot dim A M * ueval_cnot dim Q M) = 1 := by
  calc (ueval_cnot dim Q M * ueval_cnot dim A M) * (ueval_cnot dim A M * ueval_cnot dim Q M)
      = ueval_cnot dim Q M * (ueval_cnot dim A M * ueval_cnot dim A M) * ueval_cnot dim Q M := by
        simp only [Matrix.mul_assoc]
    _ = ueval_cnot dim Q M * ueval_cnot dim Q M := by
        rw [cnot_involutive dim A M hA hM hAM, Matrix.mul_one]
    _ = 1 := cnot_involutive dim Q M hQ hM hQM

/-- **THE PAULI-PRODUCT PROJECTOR `(1 ± Z_A·Z_Q·Z_M)/2`, at general wires.**  ⚠ The tree had no
such thing: every existing product projector is a hand-built `Fin 4` matrix for one data qubit and
one ancilla, and does not lift. -/
noncomputable def pauliProjZZZ (dim Q A M : Nat) (b : Bool) : Square dim :=
  (1 / 2 : ℂ) • ((1 : Square dim)
    + signOf b • (pad_u dim A σz * (pad_u dim Q σz * pad_u dim M σz)))

/-- ★★★★★★ **THE COMPILED GADGET MEASURES `Z_A · Z_Q · Z_M`, NOT `Z_M`.**

Read: the ladder, the ancilla's computational-basis projector, and the unladder compose into the
eigenprojector of the Pauli PRODUCT — at arbitrary `dim` and arbitrary distinct wires, on both
outcome branches.

★ THIS IS WHAT MAKES `measP` A NON-DESTRUCTIVE JOINT MEASUREMENT, and it is the operator half of
what the deleted lane called `measP2_channel`.  ⚠ It is NOT the channel identity: `c_eval`
bookkeeping, and the `CleanAt` hypothesis that turns `Z_M` into `+1`, are still owed. -/
theorem ladder2_conj_proj (dim Q A M : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) (b : Bool) :
    (ueval_cnot dim Q M * ueval_cnot dim A M) * BaseUCom.proj M dim b
        * (ueval_cnot dim A M * ueval_cnot dim Q M)
      = pauliProjZZZ dim Q A M b := by
  rw [proj_eq_half dim M hM b, pauliProjZZZ]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, unladder_ladder dim Q A M hQ hA hM hQM hAM,
      ladder2_conj_padZ dim Q A M hQ hA hM hQA hQM hAM]

/-! ### §4b ⚠ ANTI-VACUITY — it really is a PROJECTOR of a PAULI PRODUCT

Without this, `pauliProjZZZ` is "some matrix I defined" and `ladder2_conj_proj` says only that the
ladder produces it.  The content is that the thing produced is an EIGENPROJECTOR, which needs the
observable to square to `1` — and that is exactly where the three wires being distinct is used. -/

/-- ★ Three pairwise-commuting involutions multiply to an involution. -/
theorem prod3_sq {R : Type} [Ring R] (a q m : R)
    (haq : a * q = q * a) (ham : a * m = m * a) (hqm : q * m = m * q)
    (ha : a * a = 1) (hq : q * q = 1) (hm : m * m = 1) :
    (a * (q * m)) * (a * (q * m)) = 1 := by
  calc (a * (q * m)) * (a * (q * m))
      = a * (q * (m * a)) * (q * m) := by noncomm_ring
    _ = a * (q * (a * m)) * (q * m) := by rw [← ham]
    _ = a * ((q * a) * m) * (q * m) := by noncomm_ring
    _ = a * ((a * q) * m) * (q * m) := by rw [← haq]
    _ = (a * a) * (q * (m * (q * m))) := by noncomm_ring
    _ = 1 * (q * (m * (q * m))) := by rw [ha]
    _ = q * ((m * q) * m) := by noncomm_ring
    _ = q * ((q * m) * m) := by rw [← hqm]
    _ = (q * q) * (m * m) := by noncomm_ring
    _ = 1 * 1 := by rw [hq, hm]
    _ = 1 := by noncomm_ring

/-- ★★ `(Z_A·Z_Q·Z_M)² = 1` — the three wires being DISTINCT is what makes it true. -/
theorem padZZZ_sq (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) :
    (pad_u dim A σz * (pad_u dim Q σz * pad_u dim M σz))
      * (pad_u dim A σz * (pad_u dim Q σz * pad_u dim M σz)) = 1 := by
  refine prod3_sq _ _ _
    (pad_u_disjoint_comm dim A Q σz σz hA hQ (Ne.symm hQA))
    (pad_u_disjoint_comm dim A M σz σz hA hM hAM)
    (pad_u_disjoint_comm dim Q M σz σz hQ hM hQM)
    (by rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hA])
    (by rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hQ])
    (by rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hM])

/-- ★★★★ **AND SO `pauliProjZZZ` IS IDEMPOTENT** — a genuine eigenprojector, on both branches. -/
theorem pauliProjZZZ_idem (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) (b : Bool) :
    pauliProjZZZ dim Q A M b * pauliProjZZZ dim Q A M b = pauliProjZZZ dim Q A M b := by
  have hP := padZZZ_sq dim Q A M hQ hA hM hQA hQM hAM
  rw [pauliProjZZZ]
  -- ⚠ SPLIT ON THE BRANCH FIRST.  `module` normalises `signOf b * signOf b` to `signOf b ^ 2`,
  --   which no hypothesis about the PRODUCT can then reach; at a numeral it just evaluates.
  cases b
  · rw [show signOf false = (1 : ℂ) from rfl]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
               Matrix.one_mul, Matrix.mul_one, smul_smul, hP, one_smul]
    module
  · rw [show signOf true = (-1 : ℂ) from rfl]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
               Matrix.one_mul, Matrix.mul_one, smul_smul, hP, one_smul]
    module

/-- ★ …and the two branches are complete: they sum to the identity. -/
theorem pauliProjZZZ_complete (dim Q A M : Nat) :
    pauliProjZZZ dim Q A M false + pauliProjZZZ dim Q A M true = 1 := by
  show (1 / 2 : ℂ) • ((1 : Square dim) + signOf false • _)
      + (1 / 2 : ℂ) • ((1 : Square dim) + signOf true • _) = _
  rw [show signOf false = (1 : ℂ) from rfl, show signOf true = (-1 : ℂ) from rfl]
  module

end FormalRV.QParamPPM.LadderConjugation
