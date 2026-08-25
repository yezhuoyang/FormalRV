/-
  FormalRV.PPM.Proofs.PauliProjectors
  ───────────────────────────────────
  **PAULI MEASUREMENT PROJECTORS AT `Fin (2^dim)` — THE LIFTING `QuarterRotChannel` NEEDS.**

  ## WHY THIS FILE EXISTS

  `QuarterRotChannel` proves the four-branch identities on **concrete `Fin 4` matrices acting on
  state vectors** (`quarterRot_00/01/10/11`, `quarterRotX_*`).  That is enough to validate the
  gadget and not enough to USE it: a `.qppm` gadget measures a Pauli on named wires of a `dim`-qubit
  register, and its meaning is a `BaseCom dim` channel, not a `Fin 4` vector map.

  Three things are missing, and this file is the first:

    (a) the projectors at ARBITRARY WIRES in `Fin (2^dim)`   ← here
    (b) vectors → the `c_eval` density channel
    (c) composition along the three-gadget chain

  ## ★★★★ THE ABSTRACTION IS "SELF-ADJOINT INVOLUTION", NOT "PAULI"

  Every Pauli product `P` satisfies exactly two facts — `Pᴴ = P` and `P·P = 1` — and the entire
  projector calculus follows from those two alone.  Taking that as the interface rather than an
  inductive `Pauli` type buys three things:

  * **single-qubit and PRODUCT axes are the same theorem.**  `Z` on a wire, `X` on a wire, and
    `Z⊗X` across two wires are all `SAInv dim`, so nothing has to be re-proved for the product case
    — which is precisely the case `QuarterRotChannel` records as still numeric-only.
  * closure under multiplication of COMMUTING factors (`mulComm`) is where products come from, and
    commutation on disjoint wires is `pad_u_disjoint_comm`.
  * the bridge to the existing rail is an equation, not a reimplementation: `proj_padZ_eq` says the
    `Z`-axis projector IS `BaseUCom.proj`, so every lemma already proved about `BaseUCom.proj`
    (`MeasBridge`, the release calculus, `Grover`) keeps applying unchanged.

  ⚠ SIGN CONVENTION: `b = false` is the **+1** eigenspace, matching `BaseUCom.proj q dim false`
  being the `|0⟩` projector and `Com.meas`'s `false` branch.  Getting this backwards would flip
  every measurement outcome in the corpus, so `proj_padZ_eq` pins it against the shipped definition.
-/
import FormalRV.PPM.Proofs.MeasBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.PauliProjectors

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.MeasBridge

/-! ## §1 THE INTERFACE -/

/-- ★★★★ **A SELF-ADJOINT INVOLUTION** — the only two facts about a Pauli product the projector
calculus uses.  Bundling them makes the single-qubit and product cases literally the same theorem. -/
structure SAInv (dim : Nat) where
  op : Square dim
  herm : op.conjTranspose = op
  invol : op * op = 1

namespace SAInv

variable {dim : Nat}

/-- The signed operator: `+P` on the `false` branch, `−P` on the `true` branch. -/
def signed (P : SAInv dim) (b : Bool) : Square dim :=
  if b then -P.op else P.op

@[simp] theorem signed_false (P : SAInv dim) : P.signed false = P.op := rfl
@[simp] theorem signed_true (P : SAInv dim) : P.signed true = -P.op := rfl

theorem signed_herm (P : SAInv dim) (b : Bool) : (P.signed b).conjTranspose = P.signed b := by
  cases b <;> simp [P.herm]

theorem signed_invol (P : SAInv dim) (b : Bool) : P.signed b * P.signed b = 1 := by
  cases b
  · simpa using P.invol
  · rw [signed_true, Matrix.neg_mul, Matrix.mul_neg, P.invol]
    exact neg_neg 1

/-- ★★★ **THE EIGENPROJECTOR.**  `b = false` ↦ the `+1` eigenspace. -/
noncomputable def proj (P : SAInv dim) (b : Bool) : Square dim :=
  (1 / 2 : ℂ) • (1 + P.signed b)

/-! ## §2 THE FOUR PVM LAWS — all from `Pᴴ = P` and `P·P = 1`, nothing else -/

theorem proj_herm (P : SAInv dim) (b : Bool) : (P.proj b).conjTranspose = P.proj b := by
  simp [proj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, signed_herm]

theorem proj_idem (P : SAInv dim) (b : Bool) : P.proj b * P.proj b = P.proj b := by
  have hq := P.signed_invol b
  simp only [proj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hq]
  rw [show (1 : Square dim) + P.signed b + (P.signed b + 1)
        = (2 : ℂ) • ((1 : Square dim) + P.signed b) from by
      rw [two_smul]; abel]
  rw [smul_smul]
  norm_num

/-- ★★ **RESOLUTION OF THE IDENTITY** — the two outcomes exhaust.  ⚠ This is the anti-vacuity end
of the calculus: without it a "projector" pair that annihilated everything would satisfy the other
three laws. -/
theorem proj_resolution (P : SAInv dim) : P.proj false + P.proj true = 1 := by
  simp only [proj, signed_true, signed_false]
  rw [← smul_add]
  rw [show (1 : Square dim) + P.op + (1 + -P.op) = (2 : ℂ) • (1 : Square dim) from by
    rw [two_smul]; abel]
  rw [smul_smul]
  norm_num

/-- ★★ **ORTHOGONALITY** — the two outcomes exclude each other.  This is the step that kills a
summand in every branch argument.

★ PROVED FROM RESOLUTION AND IDEMPOTENCY, NOT BY EXPANDING.  `Π₁ = 1 - Π₀`, so
`Π₁Π₀ = Π₀ - Π₀² = 0`.  ⚠ Expanding `(1-P)(1+P)` by hand works too but the rewrite chain breaks on
whichever association `simp` picks — measured, twice. -/
theorem proj_orth (P : SAInv dim) : P.proj true * P.proj false = 0 := by
  have hres : P.proj true = 1 - P.proj false := by
    rw [← P.proj_resolution]; abel
  rw [hres, Matrix.sub_mul, Matrix.one_mul, P.proj_idem false, sub_self]

theorem proj_orth' (P : SAInv dim) : P.proj false * P.proj true = 0 := by
  have hres : P.proj true = 1 - P.proj false := by
    rw [← P.proj_resolution]; abel
  rw [hres, Matrix.mul_sub, Matrix.mul_one, P.proj_idem false, sub_self]

/-! ## §3 CLOSURE — where PRODUCT axes come from -/

/-- ★★★★ **A PRODUCT OF *COMMUTING* SELF-ADJOINT INVOLUTIONS IS ONE.**  ⚠ Commutation is not
decoration: without it `(PQ)ᴴ = QP ≠ PQ` and the product is not even self-adjoint.  For Paulis on
DISJOINT wires it is `pad_u_disjoint_comm`, which is how `Z⊗X` is built. -/
noncomputable def mulComm (P Q : SAInv dim) (hc : P.op * Q.op = Q.op * P.op) : SAInv dim where
  op := P.op * Q.op
  herm := by rw [Matrix.conjTranspose_mul, P.herm, Q.herm, ← hc]
  invol := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.op, ← hc, Matrix.mul_assoc,
        Q.invol, Matrix.mul_one, P.invol]

end SAInv

/-! ## §4 THE PAULI AXES, AS `SAInv` -/

/-- The `Z` axis at wire `q`. -/
noncomputable def padZ (dim q : Nat) (h : q < dim) : SAInv dim where
  op := pad_u dim q σz
  herm := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σz, Matrix.conjTranspose_apply]
  invol := by rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id h]

/-- The `X` axis at wire `q`. -/
noncomputable def padX (dim q : Nat) (h : q < dim) : SAInv dim where
  op := pad_u dim q σx
  herm := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  invol := by rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id h]


/-- The `Y` axis at wire `q` — completes the family, and it is the axis the `quarterRot` ancilla
LIVES on: `yKet` is `Y`'s `+1` eigenvector, which is what makes the gadget work at all. -/
noncomputable def padY (dim q : Nat) (h : q < dim) : SAInv dim where
  op := pad_u dim q σy
  herm := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σy, Matrix.conjTranspose_apply]
  invol := by rw [pad_u_mul_pad_u, σy_mul_σy, pad_u_id h]

/-- ★★★ **THE PRODUCT AXIS `Z_a ⊗ Z_b` ON DISTINCT WIRES** — what `quarterRot`'s first measurement
actually is, and the case `QuarterRotChannel` could not reach. -/
noncomputable def padZZ (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) : SAInv dim :=
  SAInv.mulComm (padZ dim a ha) (padZ dim b hb) (pad_u_disjoint_comm dim a b σz σz ha hb hab)

/-- ★★★ **THE PRODUCT AXIS `Z_a ⊗ X_b`** — what `cxRotsSym` emits. -/
noncomputable def padZX (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) : SAInv dim :=
  SAInv.mulComm (padZ dim a ha) (padX dim b hb) (pad_u_disjoint_comm dim a b σz σx ha hb hab)

/-! ## §5 ★★★★★★ **THE BRIDGE — THE `Z`-AXIS PROJECTOR *IS* `BaseUCom.proj`**

⚠⚠ THIS IS THE LOAD-BEARING EQUATION OF THE FILE.  Without it §1–§4 would be a parallel calculus
that nothing already proved could talk to.  With it, every lemma about `BaseUCom.proj` — the whole
release calculus, `MeasBridge`, `Grover`'s projector algebra — applies verbatim to `SAInv.proj` at
the `Z` axis, and the new machinery is only doing work on the axes that had none. -/

theorem proj0_eq : (proj0 : Matrix (Fin 2) (Fin 2) ℂ) = (1 / 2 : ℂ) • (σi + σz) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, σi, σz, Matrix.smul_apply] <;> norm_num

theorem proj1_eq : (proj1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 / 2 : ℂ) • (σi + -σz) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, σi, σz, Matrix.smul_apply] <;> norm_num

/-- `pad_u` commutes with negation — via `pad_u_smul` at `-1`, since there is no `pad_u_neg`. -/
theorem pad_u_neg' (dim q : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim q (-M) = -pad_u dim q M := by
  rw [← neg_one_smul ℂ M, pad_u_smul, neg_one_smul]

/-- ★★★★★★ **THE `Z`-AXIS EIGENPROJECTOR IS THE COMPUTATIONAL-BASIS PROJECTOR.**  Both outcomes,
and it PINS THE SIGN CONVENTION against the shipped definition — `false` is `|0⟩`. -/
theorem proj_padZ_eq (dim q : Nat) (h : q < dim) (b : Bool) :
    (padZ dim q h).proj b = BaseUCom.proj q dim b := by
  cases b
  · show (1 / 2 : ℂ) • ((1 : Square dim) + pad_u dim q σz)
        = pad_u dim q (BaseUCom.bool_to_matrix false)
    rw [BaseUCom.bool_to_matrix_false, proj0_eq, pad_u_smul, pad_u_add, pad_u_id h]
  · show (1 / 2 : ℂ) • ((1 : Square dim) + -pad_u dim q σz)
        = pad_u dim q (BaseUCom.bool_to_matrix true)
    rw [BaseUCom.bool_to_matrix_true, proj1_eq, pad_u_smul, pad_u_add, pad_u_id h, pad_u_neg']


/-! ## §6 ★★★★ **CONJUGATION — MOVING AN AXIS BY A UNITARY**

★★ THIS IS WHAT STEP (c) NEEDS.  A quarter-rotation chain conjugates its axis at each step, and a
Pauli-product measurement is USUALLY IMPLEMENTED by conjugating the axis to a single-wire `Z` and
measuring there — which is exactly what `toCircFresh` does with its CNOT-to-ancilla.  Both are this
one law: **conjugating the axis conjugates the projector, with the outcome label untouched.**

⚠ THE OUTCOME LABEL MUST NOT MOVE.  `U Π_b Uᴴ = Π'_b` — same `b`.  A version that flipped `b`
would still typecheck and would silently invert every measurement record downstream. -/

namespace SAInv

variable {dim : Nat}

/-- The conjugated axis `U P Uᴴ`.  ⚠ BOTH unitarity equations are needed: `UᴴU = 1` collapses the
inner pair and `UUᴴ = 1` the outer one. -/
noncomputable def conj (P : SAInv dim) (U : Square dim)
    (hL : U.conjTranspose * U = 1) (hR : U * U.conjTranspose = 1) : SAInv dim where
  op := U * P.op * U.conjTranspose
  herm := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        P.herm, Matrix.mul_assoc]
  invol := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.conjTranspose U, hL, Matrix.one_mul,
        ← Matrix.mul_assoc P.op P.op, P.invol, Matrix.one_mul, hR]

/-- ★★★★ **CONJUGATING THE AXIS CONJUGATES THE PROJECTOR** — same outcome label. -/
theorem proj_conj (P : SAInv dim) (U : Square dim)
    (hL : U.conjTranspose * U = 1) (hR : U * U.conjTranspose = 1) (b : Bool) :
    U * P.proj b * U.conjTranspose = (P.conj U hL hR).proj b := by
  cases b
  · show U * ((1 / 2 : ℂ) • ((1 : Square dim) + P.op)) * U.conjTranspose
        = (1 / 2 : ℂ) • ((1 : Square dim) + U * P.op * U.conjTranspose)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hR]
  · show U * ((1 / 2 : ℂ) • ((1 : Square dim) + -P.op)) * U.conjTranspose
        = (1 / 2 : ℂ) • ((1 : Square dim) + -(U * P.op * U.conjTranspose))
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hR,
        Matrix.mul_neg, Matrix.neg_mul]

end SAInv

#print axioms SAInv.proj_conj


/-- `σx σz σx = -σz` — the 2×2 fact behind §6's anti-vacuity. -/
theorem σx_σz_σx : (σx * σz * σx : Matrix (Fin 2) (Fin 2) ℂ) = -σz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, σz, Matrix.mul_apply, Fin.sum_univ_two]

/-- ⚠⚠ **ANTI-VACUITY FOR §6, AS AN EQUATION RATHER THAN AN INEQUALITY.**  Conjugating the `Z`
axis by `X` NEGATES it.  That is sharper than "≠": it says the OPERATOR flips sign while
`proj_conj` keeps the outcome LABEL fixed — so the two really are independent, and a version of
`proj_conj` that also flipped `b` would be wrong rather than merely redundant. -/
theorem conj_padZ_by_X (dim q : Nat) (h : q < dim)
    (hL : (pad_u dim q σx).conjTranspose * pad_u dim q σx = 1)
    (hR : pad_u dim q σx * (pad_u dim q σx).conjTranspose = 1) :
    ((padZ dim q h).conj (pad_u dim q σx) hL hR).op = -(padZ dim q h).op := by
  have hx : (σx : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = σx := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  show pad_u dim q σx * pad_u dim q σz * (pad_u dim q σx).conjTranspose = -pad_u dim q σz
  rw [pad_u_conjTranspose, hx, pad_u_mul_pad_u, pad_u_mul_pad_u, σx_σz_σx, pad_u_neg']


/-! ## §7 ★★★★★★ **THE KEYSTONE: A CX MOVES THE `Z` AXIS ONTO THE CONTROL AS WELL**

★★ THIS IS WHAT GENERALISES THE MEASUREMENT BRIDGE FROM ONE FACTOR TO A PRODUCT, AND IT AVOIDS
THE `Fin 4` ROUTE ENTIRELY.  Measured in `ToCirc.measPCircAtWire`: a Pauli-product measurement does
NOT lower to a four-branch `quarterRot` at the `Com` level — it lowers to

    CX qᵢ -> measAnc   (a ladder, one per factor)
    measure measAnc -> dst
    CX qᵢ -> measAnc   (reversed, restoring measAnc to |0⟩)

which is exactly `MeasBridge` §2's shape with MORE RUNGS.  So the general bridge is a ladder
induction over this one conjugation, not a lift of the 4×4 branch theorems.

★ `CNOT(Q→A) · Z_A · CNOT(Q→A) = Z_Q · Z_A`.  Conjugation moves `Z` on the TARGET onto the
control as well — which is precisely "the ancilla now carries the parity".  Composed along a
ladder, the ancilla's `Z` becomes the product `Z_A · ∏ Z_qᵢ`, and `SAInv.proj_conj` (§6) turns that
into the statement about PROJECTORS with the outcome label fixed. -/

theorem σz_eq_sub : (σz : Matrix (Fin 2) (Fin 2) ℂ) = proj0 - proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, proj0, proj1]

/-- ★★★★★★ **THE CONJUGATION.**  Same `padQA_mul` normal form as `cnot_conj_projA`; the only new
2×2 input is `σx σz σx = -σz`, which §6 already needed. -/
theorem cnot_conj_padZ (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) :
    ueval_cnot dim Q A * pad_u dim A σz * ueval_cnot dim Q A
      = pad_u dim Q σz * pad_u dim A σz := by
  have hI : pad_u dim A σi = 1 := pad_u_sigma_i dim A hA
  have hIQ : pad_u dim Q σi = 1 := pad_u_sigma_i dim Q hQ
  have hU : ueval_cnot dim Q A
      = pad_u dim Q proj0 * pad_u dim A σi + pad_u dim Q proj1 * pad_u dim A σx := by
    simp [ueval_cnot, pad_ctrl, hI]
  have hM : pad_u dim A σz = pad_u dim Q σi * pad_u dim A σz := by rw [hIQ, Matrix.one_mul]
  rw [hU, hM]
  simp only [Matrix.add_mul, Matrix.mul_add, padQA_mul dim Q A hQ hA hQA]
  simp only [σi_eq_one, Matrix.mul_one, Matrix.one_mul,
             proj0_mul_proj0, proj1_mul_proj0, proj0_mul_proj1, proj1_mul_proj1,
             pad_u_zero, Matrix.zero_mul, add_zero, zero_add, σx_σz_σx]
  -- ⚠ `σz_eq_sub` MUST NOT be rewritten globally — it would split the ANCILLA's `σz` too.
  --   `hQz` confines it to the control wire, whose statement mentions no other `σz`.
  have hQ1 : pad_u dim Q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← σi_eq_one]; exact hIQ
  have hQz : pad_u dim Q σz = pad_u dim Q proj0 - pad_u dim Q proj1 := by
    rw [σz_eq_sub, pad_u_sub]
  rw [pad_u_neg', Matrix.mul_neg, hQ1, Matrix.one_mul, hQz, Matrix.sub_mul]
  abel

#print axioms cnot_conj_padZ


/-! ## §8 ★★★★ **THE LADDER'S INDUCTIVE STEP — A CX COMMUTES WITH `Z` OFF ITS TARGET**

★ §7 conjugates ONE rung.  A ladder needs the accumulated axis to survive the NEXT rung, and it
does: `CNOT(Q→A)` commutes with `Z_w` for every `w ≠ A`.  ⚠ Note `w = Q` IS allowed — `Z` on the
CONTROL commutes with the gate, which is why the accumulated product keeps growing instead of
interfering. -/

theorem cnot_comm_padZ (dim Q A W : Nat) (hQ : Q < dim) (hA : A < dim) (hW : W < dim)
    (hQA : Q ≠ A) (hWA : W ≠ A) :
    ueval_cnot dim Q A * pad_u dim W σz = pad_u dim W σz * ueval_cnot dim Q A := by
  by_cases hWQ : W = Q
  · subst hWQ
    -- ★ `Z` on the CONTROL: commutes with both summands — with the projectors because they are
    --   diagonal on the same wire, with `X_A` because the wires are disjoint.
    unfold ueval_cnot pad_ctrl
    rw [Matrix.add_mul, Matrix.mul_add, pad_u_mul_pad_u, pad_u_mul_pad_u,
        show proj0 * σz = σz * proj0 from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, σz, Matrix.mul_apply,
            Fin.sum_univ_two],
        Matrix.mul_assoc, pad_u_disjoint_comm dim A W σx σz hA hW (Ne.symm hWA),
        ← Matrix.mul_assoc, pad_u_mul_pad_u,
        show proj1 * σz = σz * proj1 from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, σz, Matrix.mul_apply,
            Fin.sum_univ_two],
        ← pad_u_mul_pad_u, ← pad_u_mul_pad_u, Matrix.mul_assoc]
  · -- ★ a third wire: disjoint from both summands
    unfold ueval_cnot pad_ctrl
    rw [Matrix.add_mul, Matrix.mul_add,
        pad_u_disjoint_comm dim Q W proj0 σz hQ hW (Ne.symm hWQ),
        Matrix.mul_assoc, pad_u_disjoint_comm dim A W σx σz hA hW (Ne.symm hWA),
        ← Matrix.mul_assoc, pad_u_disjoint_comm dim Q W proj1 σz hQ hW (Ne.symm hWQ),
        Matrix.mul_assoc]

#print axioms cnot_comm_padZ

/-! ## §9 ★★★★★★ **THE TWO-RUNG LADDER — what `quarterRot`'s joint measurement actually lowers to**

★★ `measPCircAtWire` emits ONE CX PER PAULI FACTOR onto `measAnc`, then measures `measAnc`.  A
`quarterRot`'s first measurement is the TWO-factor axis `Z_Q·Z_A`, so its ladder has two rungs, and
what it does to the measured axis is §7 applied twice with §8 in between:

    (U₂U₁) Z_M (U₂U₁)ᴴ = U₂ (Z_Q Z_M) U₂ = Z_Q (U₂ Z_M U₂) = Z_Q Z_A Z_M

★ SO THE LADDER MEASURES THE THREE-WIRE PRODUCT, and on a CLEAN `measAnc` (`Z_M = +1`) that is
exactly the two-wire axis the gadget names.  ⚠ The `Z_M` factor is not noise — it is why the
measurement ancilla has to start clean, the same `CleanAt` precondition `MeasBridge` §5 carries. -/

/-- ★ THE UNLATCH IS THE REVERSED LADDER, AND THAT IS WHAT MAKES THIS A CONJUGATION.
`measPCircAtWire` emits `unl := ws.reverse.foldl …`, and since each rung is self-adjoint
`(U₂U₁)ᴴ = U₁U₂` — so the compiler's reversal IS the adjoint.  ⚠ Writing both halves in the same
order would need the two rungs to COMMUTE (true, but a separate lemma) and would not match
the emitted circuit. -/
theorem ladder2_conj_padZ (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQM : Q ≠ M) (hAM : A ≠ M) (hQA : Q ≠ A) :
    (ueval_cnot dim A M * ueval_cnot dim Q M) * pad_u dim M σz
        * (ueval_cnot dim Q M * ueval_cnot dim A M)
      = pad_u dim Q σz * (pad_u dim A σz * pad_u dim M σz) := by
  have h1 := cnot_conj_padZ dim Q M hQ hM hQM
  have h2 := cnot_conj_padZ dim A M hA hM hAM
  -- ⚠ `cnot_comm_padZ dim Q A W` is CNOT(Q→A) vs `Z_W`; here the gate is CNOT(A→M) and the
  --   spectator is `Z_Q`, so the arguments are (A, M, Q) — not (Q, A, M).
  have hc := cnot_comm_padZ dim A M Q hA hM hQ hAM hQM
  calc (ueval_cnot dim A M * ueval_cnot dim Q M) * pad_u dim M σz
          * (ueval_cnot dim Q M * ueval_cnot dim A M)
      = ueval_cnot dim A M
          * (ueval_cnot dim Q M * pad_u dim M σz * ueval_cnot dim Q M)
          * ueval_cnot dim A M := by
        simp only [Matrix.mul_assoc]
    _ = ueval_cnot dim A M * (pad_u dim Q σz * pad_u dim M σz) * ueval_cnot dim A M := by
        rw [h1]
    _ = pad_u dim Q σz
          * (ueval_cnot dim A M * pad_u dim M σz * ueval_cnot dim A M) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]
        simp only [Matrix.mul_assoc]
    _ = pad_u dim Q σz * (pad_u dim A σz * pad_u dim M σz) := by rw [h2]

/-- ★★★ **AND THE PRODUCT IS AN `SAInv`** — so §6's `proj_conj` turns §9 into a statement about
the PROJECTORS, with the outcome label fixed. -/
noncomputable def padZZZ (dim a b c : Nat) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : SAInv dim :=
  SAInv.mulComm (padZ dim a ha) (padZZ dim b c hb hc hbc)
    (by
      show pad_u dim a σz * (pad_u dim b σz * pad_u dim c σz)
          = pad_u dim b σz * pad_u dim c σz * pad_u dim a σz
      rw [← Matrix.mul_assoc, pad_u_disjoint_comm dim a b σz σz ha hb hab,
          Matrix.mul_assoc, pad_u_disjoint_comm dim a c σz σz ha hc hac,
          ← Matrix.mul_assoc])

#print axioms ladder2_conj_padZ


/-! ## §10 ★★★★★★ **THE COLLAPSE — a fixed factor drops out of a product axis**

★★ §9 leaves the ladder measuring `Z_Q·Z_A·Z_M`, one factor more than the gadget names.  §10 is why
that is harmless: on a state the extra factor FIXES, the product projector acts as the projector
WITHOUT it.  ★ Stated for arbitrary `SAInv`s, so it serves any ladder length, not just two rungs. -/

/-- ★★★ **A `+1`-EIGENSTATE OF ONE FACTOR SEES ONLY THE OTHERS.** -/
theorem proj_collapse_of_fixed {dim : Nat} (P R : SAInv dim)
    (hc : P.op * R.op = R.op * P.op) (ρ : DensityMat dim) (h : R.op * ρ = ρ) (b : Bool) :
    (SAInv.mulComm P R hc).proj b * ρ = P.proj b * ρ := by
  cases b <;>
    (show ((1 / 2 : ℂ) • (1 + _)) * ρ = ((1 / 2 : ℂ) • (1 + _)) * ρ
     simp only [SAInv.mulComm, SAInv.signed_false, SAInv.signed_true, Matrix.smul_mul,
                Matrix.add_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, h])

/-- ★★★ **`CleanAt` IS THE `Z = +1` CONDITION.**  `MeasBridge` states the precondition with the
computational projector; §10 needs it as "the `Z` factor fixes the state", and `proj_padZ_eq` (§5)
is what makes those the same sentence. -/
theorem padZ_fixes_of_cleanAt (dim M : Nat) (hM : M < dim) (ρ : DensityMat dim)
    (h : MeasBridge.CleanAt dim M ρ) : pad_u dim M σz * ρ = ρ := by
  have h0 : (padZ dim M hM).proj false * ρ = ρ := by
    rw [proj_padZ_eq dim M hM false]; exact h.1
  have hexp : (padZ dim M hM).proj false * ρ
      = (1 / 2 : ℂ) • (ρ + pad_u dim M σz * ρ) := by
    show ((1 / 2 : ℂ) • (1 + _)) * ρ = _
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
    rfl
  rw [hexp] at h0
  have h2 : ρ + pad_u dim M σz * ρ = (2 : ℂ) • ρ := by
    have := congrArg (fun X => (2 : ℂ) • X) h0
    simpa [smul_smul] using this
  have := h2
  rw [two_smul] at this
  exact (add_left_cancel this)

#print axioms proj_collapse_of_fixed
#print axioms padZ_fixes_of_cleanAt


/-! ## §11 ★★★★★★ **THE LADDER'S BRANCH PROJECTOR — conjugation and collapse, in one step**

⚠ THIS IS THE `Com`-LAYER LANE.  `QParamPPM/QuarterRotGeneralAxis.lean` (another session) proves
the PARITY RULE at an abstract axis over `[Ring A] [Algebra ℂ A]` — zero references to `c_eval`,
`Com` or `toCircFresh`.  §11 is the complementary half: what the EMITTED LADDER does to the
measured PROJECTOR, at `Fin (2^dim)`.  The two meet at the gadget, not before. -/

/-- Two `SAInv`s with the same operator have the same projectors — `proj` reads only `op`. -/
theorem proj_congr {dim : Nat} (P R : SAInv dim) (h : P.op = R.op) (b : Bool) :
    P.proj b = R.proj b := by
  simp only [SAInv.proj, SAInv.signed, h]

/-- ★★★★★★ **THE LADDER CONJUGATES `measAnc`'s PROJECTOR ONTO THE GADGET'S AXIS.**

Conjugation (§6) sends `P^M_b` to the projector of `Z_Q·Z_A·Z_M` (§9); the collapse (§10) then drops
the `Z_M` factor on a clean `measAnc`.  What is left is exactly the two-wire axis the gadget names. -/
theorem ladder2_branch_proj (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQM : Q ≠ M) (hAM : A ≠ M) (hQA : Q ≠ A) (b : Bool)
    (ρ : DensityMat dim) (hρ : MeasBridge.CleanAt dim M ρ)
    (hL : (ueval_cnot dim Q M * ueval_cnot dim A M)
            * (ueval_cnot dim A M * ueval_cnot dim Q M) = 1)
    (hR : (ueval_cnot dim A M * ueval_cnot dim Q M)
            * (ueval_cnot dim Q M * ueval_cnot dim A M) = 1)
    (hH : (ueval_cnot dim A M * ueval_cnot dim Q M).conjTranspose
            = ueval_cnot dim Q M * ueval_cnot dim A M) :
    ((ueval_cnot dim A M * ueval_cnot dim Q M) * BaseUCom.proj M dim b
        * (ueval_cnot dim Q M * ueval_cnot dim A M)) * ρ
      = (padZZ dim Q A hQ hA hQA).proj b * ρ := by
  set U := ueval_cnot dim A M * ueval_cnot dim Q M with hU
  have hconj : U * (padZ dim M hM).proj b * U.conjTranspose
      = ((padZ dim M hM).conj U (by rw [hH]; exact hL) (by rw [hH]; exact hR)).proj b :=
    SAInv.proj_conj _ _ _ _ b
  have hop : ((padZ dim M hM).conj U (by rw [hH]; exact hL) (by rw [hH]; exact hR)).op
      = (SAInv.mulComm (padZZ dim Q A hQ hA hQA) (padZ dim M hM)
          (by
            show (pad_u dim Q σz * pad_u dim A σz) * pad_u dim M σz
                = pad_u dim M σz * (pad_u dim Q σz * pad_u dim A σz)
            rw [Matrix.mul_assoc, pad_u_disjoint_comm dim A M σz σz hA hM hAM,
                ← Matrix.mul_assoc, pad_u_disjoint_comm dim Q M σz σz hQ hM hQM,
                Matrix.mul_assoc])).op := by
    show U * pad_u dim M σz * U.conjTranspose = _
    rw [hU, hH, ladder2_conj_padZ dim Q A M hQ hA hM hQM hAM hQA]
    show _ = pad_u dim Q σz * pad_u dim A σz * pad_u dim M σz
    simp only [Matrix.mul_assoc]
  rw [← proj_padZ_eq dim M hM b, ← hH, hconj, proj_congr _ _ hop b]
  exact proj_collapse_of_fixed _ _ _ ρ (padZ_fixes_of_cleanAt dim M hM ρ hρ) b

#print axioms ladder2_branch_proj


/-! ## §12 ★★★★★★ **THE TWO-SIDED BRANCH — conjugation, not just left action**

⚠ §11 collapses the projector on the LEFT.  `c_eval`'s measurement arm is a CONJUGATION, so the
right factor needs the mirror — and `CleanAt` carries it: its second component is `ρ · P₀ = ρ`,
which is exactly the `Z_M` fact on the right.  ★ That is why `MeasBridge.CleanAt` was defined
TWO-SIDED; §12 is where the second half is spent. -/

theorem padZ_fixes_of_cleanAt_right (dim M : Nat) (hM : M < dim) (ρ : DensityMat dim)
    (h : MeasBridge.CleanAt dim M ρ) : ρ * pad_u dim M σz = ρ := by
  have h0 : ρ * (padZ dim M hM).proj false = ρ := by
    rw [proj_padZ_eq dim M hM false]; exact h.2
  have hexp : ρ * (padZ dim M hM).proj false = (1 / 2 : ℂ) • (ρ + ρ * pad_u dim M σz) := by
    show ρ * ((1 / 2 : ℂ) • (1 + _)) = _
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
    rfl
  rw [hexp] at h0
  have h2 : ρ + ρ * pad_u dim M σz = (2 : ℂ) • ρ := by
    have := congrArg (fun X => (2 : ℂ) • X) h0
    simpa [smul_smul] using this
  rw [two_smul] at h2
  exact (add_left_cancel h2)

theorem proj_collapse_of_fixed_right {dim : Nat} (P R : SAInv dim)
    (hc : P.op * R.op = R.op * P.op) (ρ : DensityMat dim) (h : ρ * R.op = ρ) (b : Bool) :
    ρ * (SAInv.mulComm P R hc).proj b = ρ * P.proj b := by
  -- ⚠ THE RIGHT VERSION NEEDS `hc`, THE LEFT ONE DOES NOT.  On the left,
  --   `(P·R)ρ = P(Rρ) = Pρ` is pure associativity; on the right `ρ(P·R)` has `R` on the FAR
  --   side and must be commuted past `P` before `h` applies.
  have key : ρ * (P.op * R.op) = ρ * P.op := by
    rw [hc, ← Matrix.mul_assoc, h]
  cases b
  · show ρ * ((1 / 2 : ℂ) • (1 + P.op * R.op)) = ρ * ((1 / 2 : ℂ) • (1 + P.op))
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, key]
  · show ρ * ((1 / 2 : ℂ) • (1 + -(P.op * R.op))) = ρ * ((1 / 2 : ℂ) • (1 + -P.op))
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_neg, Matrix.mul_neg, key]

/-- ★★★★★★ **THE BRANCH, CONJUGATED.**  Both sides of the sandwich collapse, so the emitted
ladder's branch acts exactly as the gadget's own axis does. -/
theorem ladder2_branch_conj (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQM : Q ≠ M) (hAM : A ≠ M) (hQA : Q ≠ A) (b : Bool)
    (ρ : DensityMat dim) (hρ : MeasBridge.CleanAt dim M ρ)
    (hL : (ueval_cnot dim Q M * ueval_cnot dim A M)
            * (ueval_cnot dim A M * ueval_cnot dim Q M) = 1)
    (hR : (ueval_cnot dim A M * ueval_cnot dim Q M)
            * (ueval_cnot dim Q M * ueval_cnot dim A M) = 1)
    (hH : (ueval_cnot dim A M * ueval_cnot dim Q M).conjTranspose
            = ueval_cnot dim Q M * ueval_cnot dim A M) :
    ((ueval_cnot dim A M * ueval_cnot dim Q M) * BaseUCom.proj M dim b
        * (ueval_cnot dim Q M * ueval_cnot dim A M)) * ρ
      * ((ueval_cnot dim A M * ueval_cnot dim Q M) * BaseUCom.proj M dim b
        * (ueval_cnot dim Q M * ueval_cnot dim A M))
      = (padZZ dim Q A hQ hA hQA).proj b * ρ * (padZZ dim Q A hQ hA hQA).proj b := by
  rw [ladder2_branch_proj dim Q A M hQ hA hM hQM hAM hQA b ρ hρ hL hR hH]
  -- the right factor: same conjugation, collapsed on the other side
  have hconj : (ueval_cnot dim A M * ueval_cnot dim Q M) * BaseUCom.proj M dim b
        * (ueval_cnot dim Q M * ueval_cnot dim A M)
      = (SAInv.mulComm (padZZ dim Q A hQ hA hQA) (padZ dim M hM)
          (by
            show (pad_u dim Q σz * pad_u dim A σz) * pad_u dim M σz
                = pad_u dim M σz * (pad_u dim Q σz * pad_u dim A σz)
            rw [Matrix.mul_assoc, pad_u_disjoint_comm dim A M σz σz hA hM hAM,
                ← Matrix.mul_assoc, pad_u_disjoint_comm dim Q M σz σz hQ hM hQM,
                Matrix.mul_assoc])).proj b := by
    have hc := SAInv.proj_conj (padZ dim M hM) (ueval_cnot dim A M * ueval_cnot dim Q M)
      (by rw [hH]; exact hL) (by rw [hH]; exact hR) b
    rw [← proj_padZ_eq dim M hM b, ← hH, hc]
    refine proj_congr _ _ ?_ b
    show (ueval_cnot dim A M * ueval_cnot dim Q M) * pad_u dim M σz
        * (ueval_cnot dim A M * ueval_cnot dim Q M).conjTranspose = _
    rw [hH, ladder2_conj_padZ dim Q A M hQ hA hM hQM hAM hQA]
    show _ = pad_u dim Q σz * pad_u dim A σz * pad_u dim M σz
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hconj,
      proj_collapse_of_fixed_right _ _ _ ρ (padZ_fixes_of_cleanAt_right dim M hM ρ hρ) b,
      ← Matrix.mul_assoc]

#print axioms ladder2_branch_conj

#print axioms SAInv.proj_idem
#print axioms SAInv.proj_resolution
#print axioms proj_padZ_eq
#print axioms conj_padZ_by_X

end FormalRV.PPM.Proofs.PauliProjectors
