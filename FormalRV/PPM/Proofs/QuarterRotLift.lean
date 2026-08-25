/-
  FormalRV.PPM.Proofs.QuarterRotLift
  ──────────────────────────────────
  **THE CONCRETE `Fin 4` PROJECTORS OF `QuarterRotChannel` *ARE* THE GENERAL ONES — step (b).**

  `QuarterRotChannel` states its four-branch identities against hand-written 4×4 matrices
  (`projZZ0`, `projIX0`, `Zhigh`, …).  `PauliProjectors` builds the general `SAInv` calculus at
  `Fin (2^dim)`.  Until the two are connected they are separate developments and the concrete
  theorems cannot be generalised.  **This file is the connection**, at `dim = 2`.

  ## WHY THIS IS THE RIGHT NEXT STEP AND NOT A DETOUR

  The concrete matrices are the ONLY place the four branch identities are proved.  Restating them
  from scratch in the general calculus would mean redoing the amplitude computations — including the
  `±i` branches that `QuarterRotChannel`'s header records as cross-checked numerically against exact
  projectors.  Rewriting those is how a sign gets silently lost.  Proving the matrices EQUAL the
  general projectors keeps every one of those verified computations and moves it wholesale.

  ## ⚠ THE WIRE ORDERING IS A CLAIM, AND IT IS CHECKED HERE

  `QuarterRotChannel`'s docstrings say "(high = data, low = ancilla)".  That is a statement about
  how `Fin 4` indices decompose, and NOTHING in that file checks it against `pad_u`'s convention.
  If the repo's padding put wire `0` at the low bit instead, `Zhigh` would be `Z` on the ANCILLA and
  every branch theorem would be about a different gadget.  `Zhigh_eq` below is that check.
-/
import FormalRV.PPM.Proofs.PauliProjectors
import FormalRV.QParamPPM.QuarterRotChannel
import FormalRV.PPM.Proofs.JunkChannel
import FormalRV.Shor.ShiftBaseCom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.QuarterRotLift

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.QParamPPM.QuarterRotChannel
open FormalRV.Shor.ShiftBaseCom (pad_u_apply bitAt)

/-! ## §1 THE TWO WIRES

At `dim = 2` the register is `Fin (2^2) = Fin 4`.  Wire `0` is the DATA qubit, wire `1` the
ancilla — the claim `Zhigh_eq` checks. -/

theorem hq0 : (0 : Nat) < 2 := by norm_num
theorem hq1 : (1 : Nat) < 2 := by norm_num
theorem hq01 : (0 : Nat) ≠ 1 := by norm_num

/-- The joint `Z⊗Z` axis of the first measurement. -/
noncomputable def ZZ : SAInv 2 := padZZ 2 0 1 hq0 hq1 hq01

/-- The `X`-on-the-ancilla axis of the second measurement. -/
noncomputable def XA : SAInv 2 := padX 2 1 hq1

/-! ## §2 ★★★★★★ **THE FIVE EQUATIONS** -/

/-- ⚠⚠ **THE ORDERING CHECK.**  `Z` at wire `0` is `diag(1,1,−1,−1)` — it flips sign on indices
`2,3`, i.e. on the HIGH bit.  So `pad_u`'s wire `0` IS `QuarterRotChannel`'s "high = data", and the
branch theorems are about the gadget their docstrings claim. -/
theorem Zhigh_eq : Zhigh = pad_u 2 0 σz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Zhigh, pad_u_apply hq0, bitAt, σz] <;> norm_num

theorem projZZ0_eq : projZZ0 = ZZ.proj false := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projZZ0, ZZ, padZZ, padZ, SAInv.mulComm, SAInv.proj, SAInv.signed,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
          pad_u_apply hq0, pad_u_apply hq1, bitAt, σz] <;>
    norm_num

theorem projZZ1_eq : projZZ1 = ZZ.proj true := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projZZ1, ZZ, padZZ, padZ, SAInv.mulComm, SAInv.proj, SAInv.signed,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply,
          pad_u_apply hq0, pad_u_apply hq1, bitAt, σz] <;>
    norm_num

theorem projIX0_eq : projIX0 = XA.proj false := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projIX0, XA, padX, SAInv.proj, SAInv.signed, Matrix.smul_apply, Matrix.one_apply,
          pad_u_apply hq1, bitAt, σx] <;>
    norm_num

theorem projIX1_eq : projIX1 = XA.proj true := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projIX1, XA, padX, SAInv.proj, SAInv.signed, Matrix.smul_apply, Matrix.one_apply,
          pad_u_apply hq1, bitAt, σx] <;>
    norm_num

/-! ## §3 ★★★★★★ **THE FOUR BRANCHES, IN THE GENERAL CALCULUS**

★ Each is the corresponding `QuarterRotChannel` theorem with §2 substituted — so every amplitude
(including the `±i` branches cross-checked numerically there) is carried over, not re-derived. -/

theorem quarterRot_00_gen (ψ : StateVec 1) :
    XA.proj false * (ZZ.proj false * (ψ ⊗ᵥ yKet)) = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet) := by
  rw [← projIX0_eq, ← projZZ0_eq]; exact quarterRot_00 ψ

theorem quarterRot_01_gen (ψ : StateVec 1) :
    pad_u 2 0 σz * (XA.proj true * (ZZ.proj false * (ψ ⊗ᵥ yKet)))
      = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ minusKet) := by
  rw [← projIX1_eq, ← projZZ0_eq, ← Zhigh_eq]; exact quarterRot_01 ψ

theorem quarterRot_10_gen (ψ : StateVec 1) :
    pad_u 2 0 σz * (XA.proj false * (ZZ.proj true * (ψ ⊗ᵥ yKet)))
      = (I/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet) := by
  rw [← projIX0_eq, ← projZZ1_eq, ← Zhigh_eq]; exact quarterRot_10 ψ

theorem quarterRot_11_gen (ψ : StateVec 1) :
    XA.proj true * (ZZ.proj true * (ψ ⊗ᵥ yKet)) = (-(I/2) : ℂ) • (Sdata ψ ⊗ᵥ minusKet) := by
  rw [← projIX1_eq, ← projZZ1_eq]; exact quarterRot_11 ψ

/-! ## §4 ⚠ WHAT §2 BUYS, AND WHAT IT DOES NOT

★ IT BUYS: the four branch identities are now statements about `SAInv.proj`, so the PVM laws
(`proj_idem`/`proj_orth`/`proj_resolution`) and `proj_conj` apply to them, and the axes are built by
`mulComm` — the same constructor that builds `Z⊗X` for `CX`.

⚠ IT DOES NOT BUY the general-`dim` statement.  These are still at `dim = 2` with the data at wire
`0` and the ancilla at wire `1`.

## ⚠⚠ A CORRECTION TO THE PLAN, MEASURED 2026-08-25

An earlier reading of this file's §4 said the remaining work was "restate `ψ ⊗ᵥ yKet` as *the
ancilla wire carries `|Y+⟩`, the rest arbitrary*".  That is necessary but it is NOT the whole gap,
and the reason is a fact about `Com`:

★★ **`Com.meas` TAKES ONE WIRE INDEX** (`Core/QuantumGate.lean:241`).  There is NO product
measurement in `Com` at all.  So a Pauli-product measurement has no direct `Com` form, and the
`MeasBridge` pattern — *compiled channel = source channel, both measurements* — does not apply to
these gadgets.  `mz` fitted that pattern only because its `.prog` side is ALSO a measurement
(`Circ.mzInto`).

⚠ AND THE `.prog` SIDE OF THE ROTATION GADGETS IS A UNITARY.  `01_primer.prog` writes
`gadget nparH: for 0 ≤ i < n: H(base+i)`.  So the obligation for `nparH` is

    a chain of MEASUREMENTS and corrections  ≡  a UNITARY channel

which is `quarterRot_realises_S`'s content, not a channel-to-channel bridge.  ◻ WHAT IS THEREFORE
OWED: convert §3's four VECTOR identities into a statement about `c_eval` (a density channel), then
lift the wires.  `PauliProjectors` §7–§8 (`cnot_conj_padZ`, `cnot_comm_padZ`) do the wire-lifting
half; the vector→channel half does not exist and is not implied by anything here. -/


/-! ## §5 ★★★★★★ **VECTOR → CHANNEL — THE HALF THAT DID NOT EXIST**

§4 records that lifting the wires is only half the gap: the four identities are about VECTORS,
while an obligation is about `c_eval`, a density channel.  This section closes that half at
`dim = 2`.

★ THE WHOLE CONVERSION IS ONE OBSERVATION: a projector acting on a RANK-ONE state keeps it
rank-one, `P (v vᴴ) Pᴴ = (Pv)(Pv)ᴴ`, so a branch's density is the outer product of its branch
VECTOR — which is exactly what §3 computes.  Summing the four gives the channel.

★★ AND THE ANSWER IS NOT A PURE STATE.  The four branches leave the ancilla in `|+⟩` twice and
`|−⟩` twice, each with weight `1/4`, so the output is `Sψ ⊗ (mixed ancilla)`.  That is the honest
shape of a measurement-based rotation and it is why the meta theorem needs a JUNK channel
(`CompilerCorrect.ResourceLocal`) rather than plain channel equality — the `1/2`s below are that
junk, made explicit. -/

/-- `(c • v)(c • v)ᴴ = ‖c‖² • (v vᴴ)` — a scalar on a branch vector becomes its Born weight. -/
theorem smul_outer {n : Nat} (c : ℂ) (v : Matrix (Fin n) (Fin 1) ℂ) :
    (c • v) * (c • v).conjTranspose = (c * (starRingEnd ℂ) c) • (v * v.conjTranspose) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

/-- ★★★★★★ **THE FOUR BRANCHES AS ONE DENSITY.**  Every amplitude has modulus `1/2`, so each
branch contributes weight `1/4` and the two ancilla outcomes pair up into `1/2` each.

⚠ THE `±i` BRANCHES ARE WHY THIS IS NOT OBVIOUS: branches `10` and `11` carry `i/2` and `−i/2`,
and an "up to phase" reading would have smeared them.  Their Born weights are equal to the real
branches' — `Complex.normSq` of each is `1/4` — which is what makes the pairing exact. -/
theorem quarterRot_density (ψ : StateVec 1) :
    (XA.proj false * (ZZ.proj false * (ψ ⊗ᵥ yKet)))
        * (XA.proj false * (ZZ.proj false * (ψ ⊗ᵥ yKet))).conjTranspose
      + (pad_u 2 0 σz * (XA.proj true * (ZZ.proj false * (ψ ⊗ᵥ yKet))))
        * (pad_u 2 0 σz * (XA.proj true * (ZZ.proj false * (ψ ⊗ᵥ yKet)))).conjTranspose
      + (pad_u 2 0 σz * (XA.proj false * (ZZ.proj true * (ψ ⊗ᵥ yKet))))
        * (pad_u 2 0 σz * (XA.proj false * (ZZ.proj true * (ψ ⊗ᵥ yKet)))).conjTranspose
      + (XA.proj true * (ZZ.proj true * (ψ ⊗ᵥ yKet)))
        * (XA.proj true * (ZZ.proj true * (ψ ⊗ᵥ yKet))).conjTranspose
      = (1/2 : ℂ) • ((Sdata ψ ⊗ᵥ plusKet) * (Sdata ψ ⊗ᵥ plusKet).conjTranspose)
        + (1/2 : ℂ) • ((Sdata ψ ⊗ᵥ minusKet) * (Sdata ψ ⊗ᵥ minusKet).conjTranspose) := by
  rw [quarterRot_00_gen, quarterRot_01_gen, quarterRot_10_gen, quarterRot_11_gen,
      smul_outer, smul_outer, smul_outer, smul_outer]
  have e1 : ((1/2 : ℂ) * (starRingEnd ℂ) (1/2 : ℂ)) = (1/4 : ℂ) := by
    simp [Complex.ext_iff]; norm_num
  have e2 : ((I/2 : ℂ) * (starRingEnd ℂ) (I/2 : ℂ)) = (1/4 : ℂ) := by
    simp [Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq]; norm_num
  have e3 : ((-(I/2) : ℂ) * (starRingEnd ℂ) (-(I/2) : ℂ)) = (1/4 : ℂ) := by
    simp [Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq]; norm_num
  -- ⚠ ONE `e1` ONLY: `rw` rewrites EVERY occurrence, so a second use finds nothing and errors.
  rw [e1, e2, e3]
  module

#print axioms smul_outer
#print axioms quarterRot_density


/-! ## §6 ★★★★★★ **THE `Z,X,Z` COMPOSITION IS `H`** — step (c)

★ `hRotsSym` emits `Z, X, Z`, and the three quarter-rotations compose to a Hadamard.  On the DATA
qubit that is a 2×2 identity between the three rotation ACTIONS §3 already establishes:

    Sdata (SXdataU (Sdata ψ))
      = Sdata (SXdataU (ψ₀, iψ₁))
      = Sdata (ψ₀ + ψ₁, -iψ₀ + iψ₁)
      = (ψ₀ + ψ₁, ψ₀ - ψ₁)
      = √2 · Hψ

⚠ THE `√2` IS NOT SLOP — it is `SXdataU`'s, which `QuarterRotChannel` states UNNORMALISED on
purpose (its header: a normalised target would put a second `1/√2` against `yKet`'s and `√2·√2 = 2`
is not something `ring` knows).  Carrying it explicitly keeps every amplitude rational. -/

theorem sqrt2_mul_self : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
  have h : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact_mod_cast h

theorem sqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by rw [sq]; exact sqrt2_mul_self

/-- ★★★★★★ **THREE QUARTER-ROTATIONS ARE THE (UNNORMALISED) HADAMARD ACTION.**

★ STATED ENTRYWISE ON PURPOSE.  Writing the target as `hMatrix * ψ` forces the goal through
`vecMul`, which does not expand under the obvious simp set; the explicit form is the same content
and the proof is `I² = -1` and nothing else. §6b then connects it to `hMatrix`. -/
theorem ZXZ_explicit (ψ : StateVec 1) :
    Sdata (SXdataU (Sdata ψ)) = !![ψ 0 0 + ψ 1 0; ψ 0 0 - ψ 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sdata, SXdataU] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### §6b THE HADAMARD, ENTRYWISE — where the `√2` is spent -/

theorem H_smul_explicit (ψ : StateVec 1) :
    (Real.sqrt 2 : ℂ) • (hMatrix * ψ) = !![ψ 0 0 + ψ 1 0; ψ 0 0 - ψ 1 0] := by
  have hs := sqrt2_sq
  ext i j
  -- ⚠ `rw` BEFORE `simp`: left to itself `simp` turns `hMatrix * ψ` into a `vecMul`, which
  --   does not expand again and strands the goal.
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [hMatrix] <;> ring_nf <;> (try rw [hs]) <;> ring

/-- ★★★★★★ **`Z,X,Z` IS `H`.**  Step (c), at the level of the DATA qubit's action. -/
theorem ZXZ_is_H (ψ : StateVec 1) :
    Sdata (SXdataU (Sdata ψ)) = (Real.sqrt 2 : ℂ) • (hMatrix * ψ) := by
  rw [ZXZ_explicit, H_smul_explicit]

#print axioms ZXZ_explicit
#print axioms ZXZ_is_H


/-! ## §7 ★★★★★★ **THE `yState` PREP REALLY PRODUCES `|Y+⟩`**

★★ EVERY `quarterRot` GADGET STARTS HERE AND NOTHING PROVED IT.  `ToCirc.prepCirc` lowers
`prepMagic .yState a` to `H ; S` from `|0⟩`, and §3's four branch identities all take the ancilla
to BE `yKet`.  Those are two different objects until this theorem connects them: without it every
branch identity is about a state the compiler might not actually prepare.

⚠ AND IT IS WHY "MAGIC-STATE INJECTION" IS NOT A BLOCKER FOR `ex_DJ`.  `S·H|0⟩` is a CLIFFORD
preparation of a STABILISER state — `yKet`'s own docstring says so — and `ex_DJ` uses `yState`
exclusively (0 `tState`, 0 `ppmRot`, measured).  The `.tState` arm is `H ; T`, also concrete; only
`.cczState` is refused, and no corpus artifact prepares one. -/

/-- `S` as a 2×2 matrix — the second half of the `yState` preparation. -/
noncomputable def sMatrix2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]

/-- `|0⟩`. -/
noncomputable def zeroKet : StateVec 1 := !![1; 0]

/-- `√2 / 2 = 1 / √2` — the two spellings the corpus uses for the same amplitude.  `hMatrix`
writes `√2/2`; `yKet` writes `1/√2`. -/
theorem sqrt2_half_eq : ((Real.sqrt 2 : ℂ)) / 2 = 1 / (Real.sqrt 2 : ℂ) := by
  have hne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast ne_of_gt this
  field_simp
  linear_combination sqrt2_mul_self

/-- ★★★★★★ **`S·H|0⟩ = |Y+⟩`.** -/
theorem prep_yState_is_yKet : sMatrix2 * (hMatrix * zeroKet) = yKet := by
  have h := sqrt2_half_eq
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [sMatrix2, hMatrix, zeroKet, yKet, Matrix.mul_apply, Fin.sum_univ_two] <;>
    rw [h] <;> ring

#print axioms prep_yState_is_yKet


/-! ## §8 ★★★★ **THE ANCILLA'S TWO OUTCOMES RESOLVE THE IDENTITY — THE JUNK, AS ALGEBRA**

★ §5 leaves the output as `½·(Sψ⊗|+⟩)(⋯)ᴴ + ½·(Sψ⊗|−⟩)(⋯)ᴴ`.  The reason that is "S on the
data and JUNK on the ancilla" — rather than an entangled mess — is exactly this: `|+⟩⟨+| + |−⟩⟨−|`
is the IDENTITY, so the ancilla factor carries no dependence on `ψ` at all.

⚠ THIS IS THE FACT A `ResourceLocal` JUNK CHANNEL NEEDS, and it is worth isolating: the full
statement "output = Sψ ⊗ (I/2)" additionally needs a `kron` reindex between `Fin 2 × Fin 2` and
`Fin 4`, which is bookkeeping this theorem does not depend on.  ◻ That reindex is the remaining
step to the tensor form. -/

theorem plus_minus_resolve :
    plusKet * plusKet.conjTranspose + minusKet * minusKet.conjTranspose
      = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast ne_of_gt this
  have hhalf : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, sqrt2_sq]
    norm_num
  ext i j
  -- ⚠ `rw` BEFORE `simp`, for the third time in this file: simp turns an outer product into
  --   a `vecMul` that will not expand again.
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;>
    simp [plusKet, minusKet, Matrix.one_apply, Matrix.conjTranspose_apply,
          Complex.conj_ofReal] <;>
    field_simp <;> rw [sqrt2_sq] <;> norm_num

#print axioms plus_minus_resolve


/-! ## §9 ★★★★★★ **THE PER-GADGET JUNK DISCHARGE — `compiled = mixOn ∘ source`**

★★ THIS IS THE TEMPLATE `JunkChannel` OPENED, FILLED IN FOR A REAL GADGET.  The SOURCE channel
applies `S` to the data and leaves the ancilla in `|0⟩`; the COMPILED one leaves it maximally
mixed.  `mixOn` is exactly the difference, and §9 proves it — so
`ppmSpecSat_of_resourceLocal`'s per-gadget obligation is discharged for this shape.

★ THE TWO MIXTURES ARE THE SAME ONE.  `½(|+⟩⟨+| + |−⟩⟨−|)` and `½(|0⟩⟨0| + |1⟩⟨1|)` are both
`1/2`, so the compiled output and `mixOn` of the source output agree even though they are written
over different ancilla bases. -/

/-- `|1⟩`. -/
noncomputable def oneKet : StateVec 1 := !![0; 1]

/-- `X` on the LOW (ancilla) wire flips `|0⟩` to `|1⟩` and leaves the data factor alone. -/
theorem padX_low_zero (a : StateVec 1) :
    pad_u 2 1 σx * (a ⊗ᵥ zeroKet) = a ⊗ᵥ oneKet := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroKet, oneKet, σx, Matrix.mul_apply, Fin.sum_univ_four,
          FormalRV.Shor.ShiftBaseCom.pad_u_apply (by norm_num : (1:Nat) < 2),
          FormalRV.Shor.ShiftBaseCom.bitAt, kron_vec_apply, kron_vec_high, kron_vec_low]

/-- ★★★★★★ **THE DISCHARGE.** -/
theorem quarterRot_is_mixOn_of_S (ψ : StateVec 1) :
    (1/2 : ℂ) • ((Sdata ψ ⊗ᵥ plusKet) * (Sdata ψ ⊗ᵥ plusKet).conjTranspose)
      + (1/2 : ℂ) • ((Sdata ψ ⊗ᵥ minusKet) * (Sdata ψ ⊗ᵥ minusKet).conjTranspose)
      = JunkChannel.mixOn 2 1
          ((Sdata ψ ⊗ᵥ zeroKet) * (Sdata ψ ⊗ᵥ zeroKet).conjTranspose) := by
  have hne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast ne_of_gt this
  show _ = (1 / 2 : ℂ) • (_ + pad_u 2 1 σx * _ * pad_u 2 1 σx)
  rw [show pad_u 2 1 σx * ((Sdata ψ ⊗ᵥ zeroKet) * (Sdata ψ ⊗ᵥ zeroKet).conjTranspose)
            * pad_u 2 1 σx
          = (pad_u 2 1 σx * (Sdata ψ ⊗ᵥ zeroKet))
            * (pad_u 2 1 σx * (Sdata ψ ⊗ᵥ zeroKet)).conjTranspose from by
        rw [Matrix.conjTranspose_mul]
        rw [show (pad_u 2 1 σx).conjTranspose = pad_u 2 1 σx from by
              rw [pad_u_conjTranspose]
              congr 1
              ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]]
        simp only [Matrix.mul_assoc],
      padX_low_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusKet, minusKet, zeroKet, oneKet, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
          kron_vec_apply, kron_vec_high, kron_vec_low, Complex.conj_ofReal] <;>
    field_simp <;> rw [sqrt2_sq] <;> ring

#print axioms quarterRot_is_mixOn_of_S


/-! ## §10 ★★★★★★ **THE PREP ESTABLISHES A `Y`-AXIS INVARIANT — AND IT LIFTS TO ANY WIRE**

★★ THIS IS THE GENERAL-`dim` INGREDIENT, AND IT IS A ONE-WIRE FACT.  §9's discharge is stated at
`dim = 2` because it is written with `⊗ᵥ`.  The way OFF that is to stop describing the ancilla by a
VECTOR and describe it by an INVARIANT: after `prepMagic .yState`, wire `A` satisfies `Y_A = +1`.
That is an operator identity on ONE wire, so `pad_u` lifts it to arbitrary `A` at arbitrary `dim`
with no two-wire padding abstraction — which is what made the general lift look hard.

⚠ `σy · (S·H) ≠ S·H` — the identity is only valid ON THE `|0⟩` COLUMN, which is why `proj0`
appears.  That is exactly `prepCirc`'s own stated `PrepFromZero` precondition, in operator form. -/

/-- ★★★ **`|Y+⟩` IS `Y`'s `+1` EIGENVECTOR** — the fact the whole `quarterRot` gadget rests on,
and it was proved nowhere. -/
theorem sigmaY_yKet : σy * yKet = yKet := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [σy, yKet] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★★★★★★ **THE PREP, AS AN OPERATOR IDENTITY ON ONE WIRE.**  `σy` fixes `S·H` restricted to the
`|0⟩` column — i.e. preparing from `|0⟩` lands in the `Y = +1` eigenspace. -/
theorem sigmaY_fixes_prep : σy * (sMatrix2 * hMatrix) * proj0 = (sMatrix2 * hMatrix) * proj0 := by
  have h := sqrt2_half_eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σy, sMatrix2, hMatrix, proj0, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★★★★★★ **AND IT LIFTS TO ANY WIRE AT ANY `dim`** — by `pad_u`, because it is a one-wire
identity.  This is the statement a general-`dim` quarterRot proof consumes in place of
"the ancilla is `yKet`". -/
theorem padY_fixes_prep (dim A : Nat) (hA : A < dim) :
    pad_u dim A σy * pad_u dim A (sMatrix2 * hMatrix) * BaseUCom.proj A dim false
      = pad_u dim A (sMatrix2 * hMatrix) * BaseUCom.proj A dim false := by
  show _ * _ * pad_u dim A (BaseUCom.bool_to_matrix false) = _ * pad_u dim A _
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u, pad_u_mul_pad_u]
  congr 1
  simpa using sigmaY_fixes_prep

#print axioms sigmaY_yKet
#print axioms padY_fixes_prep


/-! ## §11 ★★★★ **`S` IN THE PAULI BASIS — the DATA-side matching ingredient**

★★ WHY THIS IS THE NEXT PIECE.  The joint measurement's projector is
`P^{ZZ}_b = ½(1 ± Z_Q·Z_A)`, so conjugating by it splits every branch into an `I_Q` part and a
`Z_Q` part.  Matching that against the DATA action therefore needs `S` written over `{I, Z}` —
which it is, exactly:

    S = diag(1, i) = ((1+i)/2)·1 + ((1−i)/2)·Z

★ THE ANCILLA SIDE IS RANK ONE, WHICH IS WHAT MAKES THE SPLIT CLOSE.  `Π^Y_+` projects onto the
single vector `|Y+⟩` (§10), so `P^X_b · Π^Y_+` and `P^X_b · Z_A · Π^Y_+` are both scalar multiples of
ONE rank-one operator, and the two scalars are what pair with the `I_Q`/`Z_Q` coefficients above.
◻ Those two scalars are the remaining computation. -/

theorem sMatrix2_pauli :
    sMatrix2 = ((1 + I) / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 - I) / 2 : ℂ) • σz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sMatrix2, σz, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply] <;> ring

/-- ★★★ **AND IT LIFTS** — `S` on any wire is that combination of `1` and `Z` on that wire, so the
data side of a branch identity is expressible with the same one-wire pads as everything else. -/
theorem padS_pauli (dim Q : Nat) (hQ : Q < dim) :
    pad_u dim Q sMatrix2
      = ((1 + I) / 2 : ℂ) • (1 : Square dim) + ((1 - I) / 2 : ℂ) • pad_u dim Q σz := by
  rw [sMatrix2_pauli, pad_u_add, pad_u_smul, pad_u_smul, ← σi_eq_one, pad_u_id hQ]

#print axioms sMatrix2_pauli
#print axioms padS_pauli


/-! ## §12 ★★★★★★ **THE TWO ANCILLA SCALARS — the last computation of the assembly**

★★ §11 left exactly this.  Conjugating by `P^{ZZ}_b = ½(1 ± Z_Q Z_A)` splits a branch into an
`I_Q` part and a `Z_Q` part; on the ancilla those parts are `P^X_b · Π^Y_+` and
`P^X_b · Z_A · Π^Y_+`.  Because `Π^Y_+` is RANK ONE, the second is a SCALAR multiple of the
first, and §12 computes the scalar: `∓i`.

★ THAT SCALAR IS WHY THE GADGET IMPLEMENTS `S`.  Pairing `1` and `∓i` against the `I_Q`/`Z_Q`
coefficients gives `1 ∓ i·Z = (1 ∓ i)·S` — the data action, up to a branch phase.  ⚠ The two
branches carry DIFFERENT scalars (`−i` and `+i`); a proof that computed only one would be sound
exactly on half the outcomes, which is the `±i` trap `QuarterRotChannel`'s header already warns
about in the amplitude form. -/

/-- `Π^Y_+` — the `+1` eigenprojector of `Y`, at one wire. -/
noncomputable def projYplus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + σy)

/-- `P^X_b` — the `X` eigenprojectors, at one wire. -/
noncomputable def projXb (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (if b then -σx else σx))

/-- ★★★★★★ **THE SCALAR.**  `P^X_b · Z · Π^Y_+ = ∓i · (P^X_b · Π^Y_+)`. -/
theorem projX_z_projY (b : Bool) :
    projXb b * σz * projYplus = (if b then I else -I) • (projXb b * projYplus) := by
  cases b <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       simp [projXb, projYplus, σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two,
             Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] <;>
       ring_nf <;> simp [Complex.I_sq] <;> ring)

/-- ★★★★★★ **AND THE PAIRING GIVES `S`** — the `b = false` branch, scalar `−i`. -/
theorem pair_neg_I_is_S :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-I) • σz = ((1 - I) : ℂ) • sMatrix2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, sMatrix2, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★★★ **AND THE OTHER BRANCH GIVES `Sᴴ`**, scalar `+i`.  ⚠ THE TWO BRANCHES DO NOT AGREE — one
implements `S`, the other its adjoint, and the outcome-dependent CORRECTION is what reconciles
them.  A development that proved only one branch would be sound on exactly half the outcomes. -/
theorem pair_pos_I_is_Sdag :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • σz = ((1 + I) : ℂ) • sMatrix2.conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, sMatrix2, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.conjTranspose_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

#print axioms projX_z_projY
#print axioms pair_neg_I_is_S
#print axioms pair_pos_I_is_Sdag


/-! ## §13 ★★★★★★ **THE BRANCH IDENTITY AT GENERAL WIRES — the assembly, done**

★★ EVERY INGREDIENT LIFTS, SO THE IDENTITY DOES.  The joint axis is `Z_Q·Z_A`, a product of two
ONE-wire pads; the ancilla operators are one-wire; `§12`'s scalar is a one-wire fact.  So the
two-wire statement is `pad_u_disjoint_comm` (to move `Z_Q` out) plus `pad_u_mul_pad_u` (to fuse the
ancilla factors) plus §12 lifted by `pad_u` — and NOTHING is stated at `dim = 2`.

★ THIS IS WHAT `⊗ᵥ` WAS COSTING.  §9's discharge is pinned to `dim = 2` purely because it names the
state as a tensor.  Describing the ancilla by its INVARIANT instead (§10) removes the pin, and §13
is the same content with the wire indices as PARAMETERS. -/

theorem padX_z_padY (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b : Bool) :
    pad_u dim A (projXb b) * (pad_u dim Q σz * pad_u dim A σz) * pad_u dim A projYplus
      = (if b then I else -I) • (pad_u dim Q σz * pad_u dim A (projXb b * projYplus)) := by
  have hcomm : pad_u dim A (projXb b) * pad_u dim Q σz
      = pad_u dim Q σz * pad_u dim A (projXb b) :=
    pad_u_disjoint_comm dim A Q _ σz hA hQ (Ne.symm hQA)
  calc pad_u dim A (projXb b) * (pad_u dim Q σz * pad_u dim A σz) * pad_u dim A projYplus
      = (pad_u dim A (projXb b) * pad_u dim Q σz)
          * (pad_u dim A σz * pad_u dim A projYplus) := by
        simp only [Matrix.mul_assoc]
    _ = pad_u dim Q σz
          * (pad_u dim A (projXb b) * (pad_u dim A σz * pad_u dim A projYplus)) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = pad_u dim Q σz * pad_u dim A (projXb b * σz * projYplus) := by
        rw [pad_u_mul_pad_u, pad_u_mul_pad_u, Matrix.mul_assoc]
    _ = pad_u dim Q σz * pad_u dim A ((if b then I else -I) • (projXb b * projYplus)) := by
        rw [projX_z_projY]
    _ = (if b then I else -I) • (pad_u dim Q σz * pad_u dim A (projXb b * projYplus)) := by
        rw [pad_u_smul, Matrix.mul_smul]

/-- ⚠⚠ **ANTI-VACUITY FOR §13: the scalar is NOT `1`, and the two branches DIFFER.**  Without this
§13 could be read as "the `Z_A` factor does nothing", which is the reading that would lose the
`±i` distinction §12's header warns about. -/
theorem branch_scalars_differ : (I : ℂ) ≠ -I := by
  intro h
  have : (2 : ℂ) * I = 0 := by linear_combination h
  simp [Complex.ext_iff] at this

#print axioms padX_z_padY
#print axioms branch_scalars_differ

/-- ⚠⚠ **ANTI-VACUITY: the two axes are DIFFERENT operators.**  Without this, §2 could be four
equations about one projector wearing two names, and §3 would collapse.  `Z⊗Z` and `I⊗X` disagree
already at entry `(0,1)`: the first is diagonal, the second is not. -/
theorem axes_differ : ZZ.op ≠ XA.op := by
  intro h
  have h01 := congrArg (fun M => M ⟨0, by norm_num⟩ ⟨1, by norm_num⟩) h
  simp [ZZ, XA, padZZ, padZ, padX, SAInv.mulComm, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply, pad_u_apply hq0, pad_u_apply hq1, bitAt, σz, σx] at h01

#print axioms projZZ0_eq
#print axioms Zhigh_eq
#print axioms quarterRot_00_gen
#print axioms axes_differ

end FormalRV.PPM.Proofs.QuarterRotLift
