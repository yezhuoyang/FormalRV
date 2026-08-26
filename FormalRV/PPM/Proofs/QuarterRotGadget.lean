/-
  FormalRV.PPM.Proofs.QuarterRotGadget
  ────────────────────────────────────
  **THE FOUR-BRANCH IDENTITY AT GENERAL WIRES — "the gadget implements `S`", finally uniform.**

  `MeasPChannel` identifies the two MEASUREMENTS of a `quarterRot` with ideal projective ones.
  What it does not say is what the gadget COMPUTES.  That is this file:

      corr(b₀,b₁) · Π^{X_A}_{b₁} · Π^{Z_Q·Z_A}_{b₀} · Π^{Y_A}_+
        =  c(b₀,b₁) • ( S_Q · Π^{X_A}_{b₁} · Π^{Y_A}_+ )

  — **on every one of the four outcome branches, with the SAME data action `S_Q`**, at arbitrary
  `dim` and arbitrary distinct wires.  The correction the `.qppm` writes (`when m[0]: frame Z q`,
  `when m[1]: frame Z q`) is exactly what makes the four agree.

  ## ⚠⚠ WHY THIS IS NOT A RESTATEMENT OF `QuarterRotChannel`

  That file proves the four branches on hand-written `Fin 4` matrices, with the ancilla NAMED as the
  vector `yKet` — so every statement is pinned to `dim = 2`, data at wire `0`, ancilla at wire `1`.
  `QuarterRotLift` §10 found the way off that pin: **stop describing the ancilla by a VECTOR and
  describe it by an INVARIANT** (`Y_A = +1`), which is a ONE-WIRE operator fact and therefore lifts
  by `pad_u` to any wire at any `dim`.  §13 there did the `Z_A` commutation half.  This file spends
  both and closes the case analysis.

  ## ⚠ THE `±i` TRAP, PAID

  The two ancilla outcomes carry DIFFERENT scalars (`−i` and `+i`, `QuarterRotLift` §12).  Pairing
  them against the `Z_Q` coefficient gives `S` on two branches and `S†` on the other two; it is the
  outcome-dependent correction that reconciles them.  A development that computed one branch and
  asserted the rest would be sound on exactly half the outcomes — and would still look green,
  because the two halves have EQUAL Born weight.  §3's `branchScalar` keeps the distinction visible.

  ## ⚠ WHAT THIS IS NOT

  It is an OPERATOR identity, not yet a channel one: `c_eval` of the whole gadget additionally needs
  the preparation (`QuarterRotLift.padY_fixes_prep`), the two record writes, and the sum over
  branches.  ◻ Owed.  ★ The global phase the compiler's `Z` carries (`Rz q 0` is `i·Z`, not `Z`) is
  deliberately NOT chased here: it is invisible under conjugation, so it belongs to the channel step.
-/
import FormalRV.PPM.Proofs.QuarterRotLift
import FormalRV.PPM.Proofs.MeasPChannel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.QuarterRotGadget

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.QuarterRotLift
open FormalRV.PPM.Proofs.MeasBridge
-- ★ §10 runs the emitted opening as a CHANNEL, so it needs the density semantics by name.
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE PROJECTOR DICTIONARY

`QuarterRotLift` §12 works with the hand-rolled 2×2 projectors `projXb` / `projYplus`;
`PauliProjectors` works with `SAInv.proj`.  §1 is the two-line bridge, so §2 can quote §13 and
land in the general calculus. -/

theorem padXb_eq (dim A : Nat) (hA : A < dim) (b : Bool) :
    pad_u dim A (projXb b) = (padX dim A hA).proj b := by
  cases b
  · show pad_u dim A ((1 / 2 : ℂ) • (1 + σx)) = (1 / 2 : ℂ) • ((1 : Square dim) + pad_u dim A σx)
    rw [pad_u_smul, pad_u_add, pad_u_one hA]
  · show pad_u dim A ((1 / 2 : ℂ) • (1 + -σx))
        = (1 / 2 : ℂ) • ((1 : Square dim) + -pad_u dim A σx)
    rw [pad_u_smul, pad_u_add, pad_u_neg', pad_u_one hA]

theorem padY0_eq (dim A : Nat) (hA : A < dim) :
    pad_u dim A projYplus = (padY dim A hA).proj false := by
  show pad_u dim A ((1 / 2 : ℂ) • (1 + σy)) = (1 / 2 : ℂ) • ((1 : Square dim) + pad_u dim A σy)
  rw [pad_u_smul, pad_u_add, pad_u_one hA]

/-! ## §2 THE TWO PAIRINGS, PADDED

★ `1 ∓ i·Z` IS `S` UP TO A SCALAR, AND `Z·(1 + i·Z)` IS TOO.  Working through `Z·(1+iZ)` rather
than through `S†` is what keeps the two correction branches in the same shape. -/

/-- `Z · (1 + i·Z) = (1 + i)·S` — the 2×2 half of the CORRECTED branch. -/
theorem pair_Z_pos_I :
    σz * ((1 : Matrix (Fin 2) (Fin 2) ℂ) + I • σz) = ((1 + I) : ℂ) • sMatrix2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σz, sMatrix2, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The UNCORRECTED branch, at an arbitrary wire. -/
theorem padded_pair_neg (dim Q : Nat) (hQ : Q < dim) :
    (1 : Square dim) + (-I : ℂ) • pad_u dim Q σz = ((1 - I) : ℂ) • pad_u dim Q sMatrix2 := by
  rw [← pad_u_one hQ, ← pad_u_smul, ← pad_u_smul, ← pad_u_add]
  congr 1
  exact pair_neg_I_is_S

/-- The CORRECTED branch, at an arbitrary wire. -/
theorem padded_pair_Z_pos (dim Q : Nat) (hQ : Q < dim) :
    pad_u dim Q σz * ((1 : Square dim) + (I : ℂ) • pad_u dim Q σz)
      = ((1 + I) : ℂ) • pad_u dim Q sMatrix2 := by
  rw [← pad_u_one hQ, ← pad_u_smul, ← pad_u_smul, ← pad_u_add, pad_u_mul_pad_u]
  congr 1
  exact pair_Z_pos_I

/-! ## §3 THE BRANCH DATA -/

/-- The sign the `Z_Q·Z_A` outcome puts on the axis. -/
noncomputable def zzSign (b : Bool) : ℂ := if b then -1 else 1

/-- The scalar `QuarterRotLift` §12 extracts from the ancilla: `∓i`, and the two DIFFER. -/
noncomputable def ancScalar (b : Bool) : ℂ := if b then I else -I

/-- The correction the artifact writes: `when m[0]: frame Z q` **and** `when m[1]: frame Z q`, so
`Z` is applied once per outcome that reads `1` — i.e. `Z^{b₀ ⊕ b₁}`. -/
noncomputable def corrZ (dim Q : Nat) (b0 b1 : Bool) : Square dim :=
  if xor b0 b1 then pad_u dim Q σz else 1

/-- The branch amplitude.  ⚠ NOT constant across the branches — the `xor` is the `±i` distinction. -/
noncomputable def branchScalar (b0 b1 : Bool) : ℂ :=
  if xor b0 b1 then (1 + I) / 2 else (1 - I) / 2

/-! ## §4 ★★★★★★ **THE BRANCH, BEFORE THE CORRECTION** -/

theorem quarterRot_branch_pre (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) :
    (padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0 * (padY dim A hA).proj false
      = (1 / 2 : ℂ) • (((1 : Square dim) + (zzSign b0 * ancScalar b1) • pad_u dim Q σz)
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
  -- the `Z_Q·Z_A` projector, expanded
  have hzz : (padZZ dim Q A hQ hA hQA).proj b0
      = (1 / 2 : ℂ) • ((1 : Square dim)
          + zzSign b0 • (pad_u dim Q σz * pad_u dim A σz)) := by
    cases b0
    · show (1 / 2 : ℂ) • ((1 : Square dim) + pad_u dim Q σz * pad_u dim A σz) = _
      rw [zzSign, if_neg (by decide), one_smul]
    · show (1 / 2 : ℂ) • ((1 : Square dim) + -(pad_u dim Q σz * pad_u dim A σz)) = _
      rw [zzSign, if_pos (by decide), neg_one_smul]
  -- §13, in the general calculus
  have hkey : (padX dim A hA).proj b1 * (pad_u dim Q σz * pad_u dim A σz)
        * (padY dim A hA).proj false
      = ancScalar b1 • (pad_u dim Q σz
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
    have h := padX_z_padY dim Q A hQ hA hQA b1
    rw [← pad_u_mul_pad_u] at h
    rw [padXb_eq dim A hA b1, padY0_eq dim A hA] at h
    rw [ancScalar]
    exact h
  rw [hzz]
  calc (padX dim A hA).proj b1
          * ((1 / 2 : ℂ) • ((1 : Square dim)
              + zzSign b0 • (pad_u dim Q σz * pad_u dim A σz)))
          * (padY dim A hA).proj false
      = (1 / 2 : ℂ) • ((padX dim A hA).proj b1 * (padY dim A hA).proj false
          + zzSign b0 • ((padX dim A hA).proj b1 * (pad_u dim Q σz * pad_u dim A σz)
              * (padY dim A hA).proj false)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = (1 / 2 : ℂ) • ((padX dim A hA).proj b1 * (padY dim A hA).proj false
          + (zzSign b0 * ancScalar b1) • (pad_u dim Q σz
              * ((padX dim A hA).proj b1 * (padY dim A hA).proj false))) := by
        rw [hkey, smul_smul]
    _ = _ := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

/-! ## §5 ★★★★★★ **THE FOUR BRANCHES AGREE — `S_Q` ON EVERY ONE** -/

theorem quarterRot_branch_op (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) :
    corrZ dim Q b0 b1 * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0
        * (padY dim A hA).proj false)
      = branchScalar b0 b1 • (pad_u dim Q sMatrix2
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false)) := by
  rw [quarterRot_branch_pre dim Q A hQ hA hQA b0 b1]
  -- ⚠⚠ THE FOUR CASES ARE WRITTEN OUT WITH `show`, NOT REDUCED BY `simp only`.  `zzSign`/`corrZ`
  --   are `if`s on a `Bool`, which elaborate to `if _ = true then …`; `simp only` with an explicit
  --   lemma list does NOT discharge those, and it re-associates the matrix products differently in
  --   each branch, so the four `rw` chains stop matching.  `show` reduces them by DEFEQ and leaves
  --   every branch in the SAME shape.  ★ `(F,F)`/`(T,T)` are the UNCORRECTED branch, `(F,T)`/`(T,F)`
  --   the corrected one — and the two groups carry DIFFERENT scalars.
  cases b0 <;> cases b1
  · -- (false, false): `s₀·t = (+1)(−i) = −i`, NO correction
    show (1 : Square dim)
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((1 : ℂ) * (-I : ℂ)) • pad_u dim Q σz)
            * ((padX dim A hA).proj false * (padY dim A hA).proj false)))
      = ((1 - I) / 2 : ℂ) • (pad_u dim Q sMatrix2
            * ((padX dim A hA).proj false * (padY dim A hA).proj false))
    rw [Matrix.one_mul, show ((1 : ℂ) * (-I : ℂ)) = (-I : ℂ) from by ring,
        padded_pair_neg dim Q hQ, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · -- (false, true): `s₀·t = (+1)(+i) = +i`, correction `Z`
    show pad_u dim Q σz
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((1 : ℂ) * (I : ℂ)) • pad_u dim Q σz)
            * ((padX dim A hA).proj true * (padY dim A hA).proj false)))
      = ((1 + I) / 2 : ℂ) • (pad_u dim Q sMatrix2
            * ((padX dim A hA).proj true * (padY dim A hA).proj false))
    rw [show ((1 : ℂ) * (I : ℂ)) = (I : ℂ) from by ring, Matrix.mul_smul, ← Matrix.mul_assoc,
        padded_pair_Z_pos dim Q hQ, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · -- (true, false): `s₀·t = (−1)(−i) = +i` — the two minus signs cancel — correction `Z`
    show pad_u dim Q σz
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((-1 : ℂ) * (-I : ℂ)) • pad_u dim Q σz)
            * ((padX dim A hA).proj false * (padY dim A hA).proj false)))
      = ((1 + I) / 2 : ℂ) • (pad_u dim Q sMatrix2
            * ((padX dim A hA).proj false * (padY dim A hA).proj false))
    rw [show ((-1 : ℂ) * (-I : ℂ)) = (I : ℂ) from by ring, Matrix.mul_smul, ← Matrix.mul_assoc,
        padded_pair_Z_pos dim Q hQ, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · -- (true, true): `s₀·t = (−1)(+i) = −i`, NO correction (`Z` applied twice)
    show (1 : Square dim)
        * ((1 / 2 : ℂ) • (((1 : Square dim) + ((-1 : ℂ) * (I : ℂ)) • pad_u dim Q σz)
            * ((padX dim A hA).proj true * (padY dim A hA).proj false)))
      = ((1 - I) / 2 : ℂ) • (pad_u dim Q sMatrix2
            * ((padX dim A hA).proj true * (padY dim A hA).proj false))
    rw [Matrix.one_mul, show ((-1 : ℂ) * (I : ℂ)) = (-I : ℂ) from by ring,
        padded_pair_neg dim Q hQ, Matrix.smul_mul, smul_smul]
    congr 1
    ring

#print axioms quarterRot_branch_pre
#print axioms quarterRot_branch_op

/-! ## §6 ⚠⚠ THE ANTI-VACUITY END

Two readings §5 must not admit: "the correction does nothing" and "the four branches are one
theorem stated four times".  Both are refuted. -/

/-- ★★ **`Z` ON A WIRE IS NOT THE IDENTITY** — by ANTICOMMUTATION, so it is uniform in `Q` and `dim`
and needs no entry indexing.  If `Z_Q = 1` then `X_Q = −X_Q`, hence `X_Q = 0`, hence `1 = X_Q² = 0`. -/
theorem padZ_ne_one (dim Q : Nat) (hQ : Q < dim) : pad_u dim Q σz ≠ 1 := by
  intro h
  have hanti : pad_u dim Q σz * pad_u dim Q σx = -(pad_u dim Q σx * pad_u dim Q σz) := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, ← pad_u_neg']
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [σz, σx, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, Matrix.one_mul, Matrix.mul_one] at hanti
  have h3 : pad_u dim Q σx + pad_u dim Q σx = 0 := eq_neg_iff_add_eq_zero.mp hanti
  have h4 : (2 : ℂ) • pad_u dim Q σx = 0 := by rw [two_smul]; exact h3
  have hx : pad_u dim Q σx = 0 := by
    rcases smul_eq_zero.mp h4 with hc | hm
    · exact absurd hc (by norm_num)
    · exact hm
  have hsq := pad_u_mul_pad_u dim Q σx σx
  rw [hx, Matrix.zero_mul, σx_mul_σx, pad_u_id hQ] at hsq
  have hone := congrArg (fun M => M ⟨0, by positivity⟩ ⟨0, by positivity⟩) hsq
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at hone
  exact absurd hone (by norm_num)

/-- ⚠ **THE CORRECTION IS NOT THE IDENTITY** on the branches that use it — so §5 cannot be read as
"the `when m[k]: frame Z q` lines do nothing". -/
theorem corrZ_is_not_trivial (dim Q : Nat) (hQ : Q < dim) :
    corrZ dim Q false true ≠ (1 : Square dim) := by
  show pad_u dim Q σz ≠ 1
  exact padZ_ne_one dim Q hQ

/-- ⚠⚠ **THE TWO BRANCH SCALARS DIFFER** — so `branchScalar` carries real information and the `±i`
distinction survives into §5.  A development that computed one branch and asserted the rest would be
sound on exactly half the outcomes, and the two halves have EQUAL Born weight. -/
theorem branchScalar_differs : branchScalar false false ≠ branchScalar false true := by
  show ((1 - I) / 2 : ℂ) ≠ ((1 + I) / 2 : ℂ)
  intro h
  exact Complex.I_ne_zero (by linear_combination (-1 : ℂ) * h)

#print axioms padZ_ne_one
#print axioms branchScalar_differs


/-! ## §7 ★★★★★★ **WHERE `Π^{Y_A}₊` COMES FROM — THE PREPARATION, DISCHARGED**

§5 takes the `Y`-projector as given.  A theorem whose hypothesis is never discharged proves nothing
about the artifact, and this one is discharged by the compiler's OWN preparation: `prepMagic .yState`
lowers to `H ; S` from `|0⟩`, and `QuarterRotLift` §10 states that as a ONE-WIRE operator identity —
which is exactly what lets it hold at any wire and any `dim`.

⚠ THE `|0⟩` PRECONDITION IS NOT DECORATION.  `σy · (S·H) ≠ S·H`; the identity holds only on the
`|0⟩` COLUMN, which is `prepCirc`'s own stated `PrepFromZero` contract.  On a dirty ancilla the
gadget computes something else entirely.

★ WHERE THE PRECONDITION COMES FROM, FOR FREE: `MeasBridge` §4 — `Ket.toVec` gives every wire the
`assumes` does not name the ambient `|0⟩`, and no gadget's `assumes` names its own resource ancilla. -/

/-- The preparation matrix, as `QuarterRotLift` §7 identifies it: `S·H`, whose `|0⟩` column is
`|Y+⟩`. -/
noncomputable def prepY : Matrix (Fin 2) (Fin 2) ℂ := sMatrix2 * hMatrix

/-- ★★★★★ **PREPARING FROM `|0⟩` LANDS IN THE `Y = +1` EIGENSPACE**, as a density statement at an
arbitrary wire.  ⚠ `hρ.1` is spent TWICE — once to insert the `|0⟩` projector `padY_fixes_prep`
needs, once to remove it again. -/
theorem prep_fixes_sigmaY (dim A : Nat) (hA : A < dim) (ρ : DensityMat dim)
    (hρ : CleanAt dim A ρ) :
    pad_u dim A σy * (pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ)
      = pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ := by
  -- ⚠ THE TYPE ASCRIPTION IS LOAD-BEARING.  `padY_fixes_prep` is stated with `sMatrix2 * hMatrix`
  --   spelled out; the goal carries `prepY`.  They are DEFEQ, so the `have` re-types it for free —
  --   but `rw` matches SYNTACTICALLY and would fail against the unfolded form.
  have hfix : pad_u dim A σy * pad_u dim A prepY * BaseUCom.proj A dim false
      = pad_u dim A prepY * BaseUCom.proj A dim false := padY_fixes_prep dim A hA
  have h1 : pad_u dim A σy * (pad_u dim A prepY * ρ) = pad_u dim A prepY * ρ := by
    conv_lhs => rw [← hρ.1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hfix, Matrix.mul_assoc, hρ.1]
  calc pad_u dim A σy * (pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ)
      = (pad_u dim A σy * (pad_u dim A prepY * ρ)) * (pad_u dim A prepY)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1]

/-- ★★★★ **AND THE `Y`-INVARIANT IS THE `Y`-PROJECTOR FIXING THE STATE** — the form §5 consumes. -/
theorem Yproj_of_sigmaY (dim A : Nat) (hA : A < dim) (σ : DensityMat dim)
    (h : pad_u dim A σy * σ = σ) : (padY dim A hA).proj false * σ = σ := by
  show ((1 / 2 : ℂ) • ((1 : Square dim) + pad_u dim A σy)) * σ = σ
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h,
      show σ + σ = (2 : ℂ) • σ from by rw [two_smul], smul_smul]
  norm_num

/-- ★★★★★★ **THE TWO COMPOSED: the compiler's own preparation supplies §5's hypothesis.** -/
theorem prep_gives_Yproj (dim A : Nat) (hA : A < dim) (ρ : DensityMat dim)
    (hρ : CleanAt dim A ρ) :
    (padY dim A hA).proj false * (pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ)
      = pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ :=
  Yproj_of_sigmaY dim A hA _ (prep_fixes_sigmaY dim A hA ρ hρ)

/-- ⚠⚠ **ANTI-VACUITY: THE `|0⟩` PRECONDITION IS REAL.**  `σy · prepY ≠ prepY` as MATRICES, so §7
cannot be read as "the preparation lands in the `Y` eigenspace unconditionally".

⚠⚠ **AND THE OBVIOUS ENTRY TO CHECK IS THE WRONG ONE.**  At `(0,0)` — the `|0⟩` COLUMN — the two
agree (`√2/2` both), because that is exactly the column the identity holds on.  Reading the
refutation off entry `(0,0)` would therefore "fail to find a difference" and invite the conclusion
that the precondition is redundant.  The `|1⟩` column is where they differ: `−√2/2` against `√2/2`. -/
theorem prepY_unitary : prepY * prepYᴴ = 1 := by
  have hSSd : sMatrix2 * sMatrix2ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sMatrix2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
            Matrix.one_apply]
  show (sMatrix2 * hMatrix) * (sMatrix2 * hMatrix)ᴴ = 1
  rw [Matrix.conjTranspose_mul, MeasPChannel.hMatrix_conjTranspose]
  calc sMatrix2 * hMatrix * (hMatrix * sMatrix2ᴴ)
      = sMatrix2 * (hMatrix * hMatrix) * sMatrix2ᴴ := by simp only [Matrix.mul_assoc]
    _ = sMatrix2 * sMatrix2ᴴ := by
        rw [hMatrix_mul_hMatrix, σi_eq_one, Matrix.mul_one]
    _ = 1 := hSSd

theorem sigmaY_ne_one : (σy : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [σy, Matrix.one_apply] at h00

/-- ⚠ THE ARGUMENT IS UNITARITY, NOT AN ENTRY COMPARISON.  `prepY` is `S·H`, a product of
unitaries, so cancelling it on the right of `σy · prepY = prepY` would force `σy = 1`.  ★ That
avoids `√2` entirely — the entrywise route has to evaluate `!![…] i j` under a simp set that
`simp only` does not supply, and the one entry a reader would naturally pick is `(0,0)`, where the
two matrices AGREE. -/
theorem prep_is_not_unconditionally_fixed : σy * prepY ≠ prepY := by
  intro h
  apply sigmaY_ne_one
  calc (σy : Matrix (Fin 2) (Fin 2) ℂ)
      = σy * (prepY * prepYᴴ) := by rw [prepY_unitary, Matrix.mul_one]
    _ = (σy * prepY) * prepYᴴ := by rw [Matrix.mul_assoc]
    _ = prepY * prepYᴴ := by rw [h]
    _ = 1 := prepY_unitary

#print axioms prep_fixes_sigmaY
#print axioms prep_gives_Yproj


/-! ## §8 ★★★★★★ **THE GATES THE COMPILER ACTUALLY EMITS *ARE* `S·H`**

⚠⚠⚠ **WITHOUT THIS, §7 IS A THEOREM ABOUT A LOOK-ALIKE.**  §7 is stated about the MATRIX
`prepY = sMatrix2 * hMatrix`; `prepCirc .yState` emits `H ; Rz(−π/2⁰) ; Rz(−π/2¹)`.  Nothing
connected the two, which is exactly the failure `DJTransport`'s header names — a spec transported
onto a look-alike is a theorem about nothing.

★★ AND THE ANSWER IS EXACT, NOT "UP TO GLOBAL PHASE".  `ToCirc` §2's docstring says `Rz q 0` is
`i·Z` and that these gates are right only up to a phase — that is true of the SYMMETRIC convention
`Rz θ = diag(e^{−iθ/2}, e^{iθ/2})`, but this repo's `U_Rz lam = R 0 0 lam` gives
`rotation 0 0 lam = diag(1, e^{i·lam})`.  So `Rz(−π) = diag(1,−1) = σz` and
`Rz(−π/2) = diag(1,−i) = S†` **on the nose**, and `S†·σz = diag(1,i) = S`.  No phase is spent, and
none has to be chased through the conjugation. -/

/-- ★ `rotation 0 0 lam` is the PHASE gate `diag(1, e^{i·lam})` — `θ = 0` kills the off-diagonal.
Isolating this is what keeps the two gate identities from fighting `simp`'s cast normalisation. -/
theorem rotation_phase (lam : ℝ) :
    rotation 0 0 lam = !![1, 0; 0, Complex.exp ((lam : ℂ) * Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

theorem exp_neg_pi_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  rw [show (((-Real.pi : ℝ) : ℂ) * Complex.I) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem exp_neg_pi_half_I :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- `Rz(−π/2⁰)` is `σz` exactly. -/
theorem rot_zGate : rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) = σz := by
  rw [show (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) = (-Real.pi : ℝ) by norm_num,
      rotation_phase, exp_neg_pi_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz]

/-- `Rz(−π/2¹)` is `S†` exactly. -/
theorem rot_sdgGate :
    rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) = sMatrix2ᴴ := by
  rw [show (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) = (-(Real.pi / 2) : ℝ) by norm_num,
      rotation_phase, exp_neg_pi_half_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sMatrix2, Matrix.conjTranspose_apply]

/-- ★★★★★ **`S† · σz = S`** — the two emitted phase gates compose to the preparation's `S`. -/
theorem sdag_mul_z : sMatrix2ᴴ * σz = sMatrix2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sMatrix2, σz, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- ★★★★★★ **THE EMITTED PREP GATES COMPOSE TO `prepY`, EXACTLY.**  Order matters and is the
circuit's: `H` runs first, then `Rz(−π)`, then `Rz(−π/2)`, so the MATRIX product is the reverse. -/
theorem prep_gates_are_prepY (dim A : Nat) :
    pad_u dim A (rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (1 : Nat))))
        * (pad_u dim A (rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (0 : Nat))))
            * pad_u dim A hMatrix)
      = pad_u dim A prepY := by
  rw [rot_zGate, rot_sdgGate, pad_u_mul_pad_u, pad_u_mul_pad_u]
  congr 1
  rw [← Matrix.mul_assoc, sdag_mul_z]
  rfl

#print axioms rot_zGate
#print axioms rot_sdgGate
#print axioms prep_gates_are_prepY


/-! ## §9 ★★★★★★ **THE BRANCH COLLAPSE — the gadget's action ON A STATE, not on projectors**

§5 is an identity between OPERATORS, with `Π^{Y_A}₊` written out on both sides.  A channel applies
those operators to a STATE, and the state carries the `Y`-invariant instead (§7: the preparation
puts it there).  §9 is the bridge: on a `Y`-invariant state the whole corrected branch is `S_Q`
times a scalar, with the ancilla projector left over as the only residue.

★ THE `Y`-PROJECTOR IS SPENT TWICE AND THAT IS THE WHOLE TRICK — inserted on the left to reach §5's
shape, then absorbed again on the right.  Neither step is available without the preparation
theorem, which is why §7 had to come first. -/

theorem quarterRot_branch_kraus (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) (σ : DensityMat dim)
    (hY : (padY dim A hA).proj false * σ = σ) :
    corrZ dim Q b0 b1
        * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0 * σ)
      = branchScalar b0 b1 • (pad_u dim Q sMatrix2 * ((padX dim A hA).proj b1 * σ)) := by
  calc corrZ dim Q b0 b1
          * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0 * σ)
      = corrZ dim Q b0 b1
          * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0
              * ((padY dim A hA).proj false * σ)) := by
        conv_lhs => rw [← hY]
    _ = (corrZ dim Q b0 b1
          * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0
              * (padY dim A hA).proj false)) * σ := by
        simp only [Matrix.mul_assoc]
    _ = (branchScalar b0 b1 • (pad_u dim Q sMatrix2
          * ((padX dim A hA).proj b1 * (padY dim A hA).proj false))) * σ := by
        rw [quarterRot_branch_op dim Q A hQ hA hQA b0 b1]
    _ = branchScalar b0 b1 • (pad_u dim Q sMatrix2
          * ((padX dim A hA).proj b1 * ((padY dim A hA).proj false * σ))) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = branchScalar b0 b1 • (pad_u dim Q sMatrix2 * ((padX dim A hA).proj b1 * σ)) := by
        rw [hY]

/-- ★★★ **AND THE PREPARATION SUPPLIES THE HYPOTHESIS** — so a caller of §9 needs only that the
resource ancilla started clean, which the emitted RESET guarantees
(`MeasPChannel.reset_gives_cleanAt`). -/
theorem quarterRot_branch_kraus_of_clean (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim)
    (hQA : Q ≠ A) (b0 b1 : Bool) (ρ : DensityMat dim) (hρ : CleanAt dim A ρ) :
    corrZ dim Q b0 b1
        * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0
            * (pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ))
      = branchScalar b0 b1 • (pad_u dim Q sMatrix2
          * ((padX dim A hA).proj b1 * (pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ))) :=
  quarterRot_branch_kraus dim Q A hQ hA hQA b0 b1 _ (prep_gives_Yproj dim A hA ρ hρ)

#print axioms quarterRot_branch_kraus
#print axioms quarterRot_branch_kraus_of_clean


/-! ## §10 ★★★★★★ **THE GADGET'S OPENING, AS A CHANNEL — reset then prepare, from the real gates**

★★ EVERY PIECE SO FAR HAS BEEN ABOUT AN OPERATOR OR A HYPOTHESIS.  §10 is the first that runs the
compiler's OWN emitted opening as a channel and shows it establishes what the branches need:

    c_eval (reset ; prepare)  ⟹  the `Y = +1` invariant on the resource ancilla

with no assumption about what the wire held beforehand.  That is the composite of three separately
proved facts — the reset cleans (`MeasPChannel.reset_gives_cleanAt`), the preparation lands in the
`Y` eigenspace from a clean wire (§7), and the emitted gates really are `S·H` (§8). -/

/-- `uc_eval` of the `Rz` the lowering emits.  ⚠ NOT `rfl`: `BaseUCom.Rz lam` is
`UCom.app1 (U_Rz lam)` with `U_Rz lam = R 0 0 lam`. -/
theorem uc_eval_Rz_pad (dim A : Nat) (lam : ℝ) :
    uc_eval (BaseUCom.Rz lam A : BaseUCom dim) = pad_u dim A (rotation 0 0 lam) := by
  show ueval_r dim A (BaseUCom.U_Rz lam) = _
  simp only [BaseUCom.U_Rz, ueval_r]

/-- The `Com` the compiler emits for `prepMagic .yState` — `H ; Rz(−π/2⁰) ; Rz(−π/2¹)`. -/
noncomputable def prepCom (dim A : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) A))
              (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) A)))

/-- ★★★★★ **THE EMITTED PREPARATION IS CONJUGATION BY `S·H`.**  ⚠ The three gates are NOT each
Hermitian — `Rz(−π/2)` is `S†` — so this is a genuine `U ρ Uᴴ` with `U` the reversed product, not a
symmetric sandwich. -/
theorem prepCom_channel (dim A : Nat) (ρ : DensityMat dim) :
    c_eval (prepCom dim A) ρ = pad_u dim A prepY * ρ * (pad_u dim A prepY)ᴴ := by
  show uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) A : BaseUCom dim)
        * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) A : BaseUCom dim)
            * (uc_eval (BaseUCom.H A : BaseUCom dim) * ρ
                * (uc_eval (BaseUCom.H A : BaseUCom dim))ᴴ)
            * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) A : BaseUCom dim))ᴴ)
        * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) A : BaseUCom dim))ᴴ = _
  rw [MeasPChannel.uc_eval_H_pad, uc_eval_Rz_pad, uc_eval_Rz_pad]
  rw [← prep_gates_are_prepY dim A]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- ★★★★★★ **THE OPENING ESTABLISHES THE INVARIANT — from the emitted gates, with no assumption on
the ancilla.**  This is the composite the chain rests on: rotation `k+1`'s branches get their
`Y = +1` hypothesis from rotation `k`'s reset, through the compiler's own opening. -/
theorem opening_gives_Yproj (dim A R : Nat) (hA : A < dim) (hR : R < dim) (hAR : A ≠ R)
    (ρ : DensityMat dim) (hRc : CleanAt dim R ρ) :
    (padY dim A hA).proj false
        * c_eval (prepCom dim A) (c_eval (MeasPChannel.resetCom dim A R) ρ)
      = c_eval (prepCom dim A) (c_eval (MeasPChannel.resetCom dim A R) ρ) := by
  rw [prepCom_channel]
  exact prep_gives_Yproj dim A hA _
    (MeasPChannel.reset_gives_cleanAt dim A R hA hR hAR ρ hRc)

#print axioms prepCom_channel
#print axioms opening_gives_Yproj


/-! ## §11 ★★★★★★ **BRANCH ELIMINATION — the LAST theorem in the stack that mentions an outcome**

★★★ THIS IS THE ENCAPSULATION BOUNDARY.  Everything above reasons about a SINGLE outcome branch
`(b₀, b₁)`.  §11 sums the four and states the result with **no `b₀`, no `b₁`, no `branchScalar`, no
`corrZ`** — so every consumer downstream (the three-rotation product, the loop over `n`, the whole
`nparH` row) cites one equation and NEVER re-opens the gadget.

⚠⚠ WHY THIS ORDER IS FORCED, NOT STYLISTIC.  A development that carried the branch structure upward
would face `4` branches per rotation, `3` rotations per wire, `n` wires — `4^{3n}` terms, and no
induction can be stated over a term count that depends on the loop bound.  Collapsing HERE makes the
loop's per-trip obligation a single channel equality, which is what `foldl_useq_CEqOn_range` wants.

★★ WHAT THE GADGET ACTUALLY LEAVES BEHIND, AND WHY THE RESET IS NOT OPTIONAL.  The four branches do
NOT collapse to `S ρ S†`.  They collapse to `S · (dephaseX σ) · S†` — the data wire gets `S`, and the
RESOURCE ANCILLA IS DEPHASED IN THE `X` BASIS.  Its `Y = +1` invariant is destroyed by the gadget's
own second measurement.  So a following rotation CANNOT reuse the wire: the ancilla it would inherit
is maximally mixed, not `|Y+⟩`.  §12 records that as a theorem rather than a remark.  This is the
same defect the compiler had (`anc` never freshened) arriving from the mathematics instead of from a
numerical probe — the emitted RESET is exactly what repairs it. -/

/-- One outcome branch's Kraus map, in the shape the four-term measurement sum produces it:
`K ρ Kᴴ` with `K = corr(b₀,b₁) · Π^{X_A}_{b₁} · Π^{Z_Q Z_A}_{b₀}`. -/
noncomputable def branchTerm (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) (σ : DensityMat dim) : DensityMat dim :=
  (corrZ dim Q b0 b1 * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0))
    * σ
    * (corrZ dim Q b0 b1 * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0))ᴴ

/-- The residue the gadget leaves on the RESOURCE ancilla: dephasing in the `X_A` basis. -/
noncomputable def dephaseX (dim A : Nat) (hA : A < dim) (σ : DensityMat dim) : DensityMat dim :=
  (padX dim A hA).proj false * σ * (padX dim A hA).proj false
    + (padX dim A hA).proj true * σ * (padX dim A hA).proj true

/-- ⚠ THE FOUR BRANCH AMPLITUDES DIFFER (`(1±i)/2`) BUT ALL FOUR HAVE THE SAME WEIGHT `1/2`.
That is what lets the sum be uniform even though §3 keeps the scalars distinct. -/
theorem branchScalar_normSq (b0 b1 : Bool) :
    branchScalar b0 b1 * star (branchScalar b0 b1) = (1 / 2 : ℂ) := by
  have hval : branchScalar b0 b1 = (1 + I) / 2 ∨ branchScalar b0 b1 = (1 - I) / 2 := by
    unfold branchScalar
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hns : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
    intro z
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj]
  rcases hval with h | h <;> rw [h, hns] <;> norm_num [Complex.normSq_apply]

/-- ★★★★ **ONE BRANCH, AS A COMPLETE KRAUS MAP** — the `±i` distinction cancels against its own
conjugate, so all four branches land on the SAME weight and the SAME data action. -/
theorem quarterRot_branch_term (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) (σ : DensityMat dim)
    (hY : (padY dim A hA).proj false * σ = σ) (hσ : σᴴ = σ) :
    branchTerm dim Q A hQ hA hQA b0 b1 σ
      = (1 / 2 : ℂ) • (pad_u dim Q sMatrix2
          * ((padX dim A hA).proj b1 * σ * (padX dim A hA).proj b1)
          * (pad_u dim Q sMatrix2)ᴴ) := by
  set K := corrZ dim Q b0 b1
      * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0) with hKdef
  set S := pad_u dim Q sMatrix2 with hSdef
  set P := (padX dim A hA).proj b1 with hPdef
  -- ★ the ONE fact from §9, in the associativity the calc needs
  have hL : K * σ = branchScalar b0 b1 • (S * (P * σ)) := by
    rw [hKdef, Matrix.mul_assoc]
    exact quarterRot_branch_kraus dim Q A hQ hA hQA b0 b1 σ hY
  -- ★ `σ` Hermitian turns the RIGHT Kraus factor into the adjoint of the LEFT one
  have hadj : (K * σ)ᴴ = σ * Kᴴ := by rw [Matrix.conjTranspose_mul, hσ]
  have hPh : Pᴴ = P := by rw [hPdef]; exact SAInv.proj_herm _ _
  calc branchTerm dim Q A hQ hA hQA b0 b1 σ
      = K * (σ * Kᴴ) := by rw [branchTerm, ← hKdef, Matrix.mul_assoc]
    _ = K * ((K * σ)ᴴ) := by rw [hadj]
    _ = K * ((branchScalar b0 b1 • (S * (P * σ)))ᴴ) := by rw [hL]
    _ = star (branchScalar b0 b1) • (K * (σ * P * Sᴴ)) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            hσ, hPh, Matrix.mul_smul]
    _ = star (branchScalar b0 b1) • ((K * σ) * P * Sᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = star (branchScalar b0 b1) • ((branchScalar b0 b1 • (S * (P * σ))) * P * Sᴴ) := by
        rw [hL]
    _ = (branchScalar b0 b1 * star (branchScalar b0 b1)) • (S * (P * σ * P) * Sᴴ) := by
        simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm]
    _ = (1 / 2 : ℂ) • (S * (P * σ * P) * Sᴴ) := by rw [branchScalar_normSq]

/-- ★★★★★★ **THE GADGET, WITH THE OUTCOMES GONE.**

    Σ_{b₀,b₁} branchTerm b₀ b₁ σ  =  S_Q · dephaseX_A σ · S_Q†

The left side is the whole four-way outcome sum the measurement semantics produces; the right side
names no outcome.  ★ This is the statement every later layer cites. -/
theorem quarterRot_four_branch_sum (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (σ : DensityMat dim)
    (hY : (padY dim A hA).proj false * σ = σ) (hσ : σᴴ = σ) :
    (branchTerm dim Q A hQ hA hQA false false σ + branchTerm dim Q A hQ hA hQA true false σ)
      + (branchTerm dim Q A hQ hA hQA false true σ + branchTerm dim Q A hQ hA hQA true true σ)
      = pad_u dim Q sMatrix2 * dephaseX dim A hA σ * (pad_u dim Q sMatrix2)ᴴ := by
  rw [quarterRot_branch_term dim Q A hQ hA hQA false false σ hY hσ,
      quarterRot_branch_term dim Q A hQ hA hQA true  false σ hY hσ,
      quarterRot_branch_term dim Q A hQ hA hQA false true  σ hY hσ,
      quarterRot_branch_term dim Q A hQ hA hQA true  true  σ hY hσ,
      dephaseX]
  rw [Matrix.mul_add, Matrix.add_mul]
  module

/-! ## §12 ★★★★★ **THE RESOURCE ANCILLA IS SPENT — the reset, derived instead of observed**

★★ The compiler bug (`anc` reused without clearing) was found by a NUMERICAL probe: reusing the wire
drove a data qubit to `4.98e-01` from its target, i.e. maximally mixed.  §12 is the same fact as a
theorem.  `dephaseX` retains NO coherence between the two `X_A` eigenspaces — so whatever `|Y+⟩` the
gadget was handed, what it returns is diagonal in `X`, and a following rotation that skipped the
reset would be preparing its branches on a state that has no `Y = +1` invariant to spend.

⚠ THIS IS AN ANTI-VACUITY CHECK, NOT A FLOURISH.  If `dephaseX` happened to be the identity, §11
would read `S ρ S†` and every downstream layer would compose trivially — and be WRONG about the
artifact, which resets.  The residue is real, and it is exactly what the emitted reset consumes. -/

theorem dephaseX_kills_coherence (dim A : Nat) (hA : A < dim) (σ : DensityMat dim) :
    (padX dim A hA).proj false * dephaseX dim A hA σ * (padX dim A hA).proj true = 0 := by
  have h0 : (padX dim A hA).proj false * (padX dim A hA).proj true = 0 :=
    SAInv.proj_orth' (padX dim A hA)
  rw [dephaseX, Matrix.mul_add, Matrix.add_mul]
  have t1 : (padX dim A hA).proj false
        * ((padX dim A hA).proj false * σ * (padX dim A hA).proj false)
        * (padX dim A hA).proj true = 0 := by
    calc (padX dim A hA).proj false
            * ((padX dim A hA).proj false * σ * (padX dim A hA).proj false)
            * (padX dim A hA).proj true
        = (padX dim A hA).proj false * ((padX dim A hA).proj false
            * (σ * ((padX dim A hA).proj false * (padX dim A hA).proj true))) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  have t2 : (padX dim A hA).proj false
        * ((padX dim A hA).proj true * σ * (padX dim A hA).proj true)
        * (padX dim A hA).proj true = 0 := by
    calc (padX dim A hA).proj false
            * ((padX dim A hA).proj true * σ * (padX dim A hA).proj true)
            * (padX dim A hA).proj true
        = ((padX dim A hA).proj false * (padX dim A hA).proj true)
            * (σ * (padX dim A hA).proj true * (padX dim A hA).proj true) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  rw [t1, t2, add_zero]

#print axioms dephaseX_kills_coherence

#print axioms branchScalar_normSq
#print axioms quarterRot_branch_term
#print axioms quarterRot_four_branch_sum


/-! ## §13 ★★★★★★ **ONE `H` GATE — the three-rotation product, branch-free**

★★★ THIS SECTION NEVER MENTIONS AN OUTCOME.  It is the first layer ABOVE the encapsulation boundary
and it consumes §11's statement, not §11's proof.  `nparH`'s body is

    quarterRot(Z) ; quarterRot(X) ; quarterRot(Z)

so its data action is `S · (H S H) · S`, and §13 says that product IS a Hadamard up to a global
phase.  ⚠ The phase is `e^{iπ/4}`, NOT `1` — it is invisible under conjugation, which is why the
CHANNEL corollary is the reusable form and the matrix identity is not.

★ WHY THE MIDDLE ROTATION COSTS ALMOST NOTHING.  `ToCirc.fromZBasis .x = H w`: the lowering
realises an `X`-factor measurement as the `H`-conjugate of the `Z`-factor one.  With
`SAInv.proj_conj` (conjugating the axis conjugates the projector) the middle rotation is the outer
one conjugated by `H` — no second copy of the ladder argument. -/

/-- `(√2 : ℂ) · (√2 : ℂ) = 2`.  ⚠ `GateMatricesAndPadding`'s copy is `private`. -/
private theorem sqrt2_mul_sqrt2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
  have h : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast h
  linear_combination h2

/-- The `X`-axis quarter rotation: the `Z`-axis one conjugated by `H`, exactly as the lowering
emits it. -/
noncomputable def sxMatrix2 : Matrix (Fin 2) (Fin 2) ℂ := hMatrix * sMatrix2 * hMatrix

/-- ★★★★★★ **THE EULER IDENTITY** — `Z`-rot, then `X`-rot, then `Z`-rot is a Hadamard, up to the
global phase `(1+i)/√2 = e^{iπ/4}`. -/
theorem euler_ZXZ :
    sMatrix2 * sxMatrix2 * sMatrix2 = (((1 + I) * (Real.sqrt 2 : ℂ) / 2)) • hMatrix := by
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    have h : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast h
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sxMatrix2, hMatrix, sMatrix2, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply] <;>
    ring_nf <;>
    simp only [hs2, hI2, hI3] <;>
    ring

/-- ⚠ THE PHASE IS UNIT, WHICH IS THE ONLY REASON THE CHANNEL FORGETS IT. -/
theorem euler_scalar_unit :
    star (((1 + I) * (Real.sqrt 2 : ℂ) / 2)) * (((1 + I) * (Real.sqrt 2 : ℂ) / 2)) = 1 := by
  have hs : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := sqrt2_mul_sqrt2
  have hc2 : (starRingEnd ℂ) 2 = 2 := by
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hstar : star (((1 + I) * (Real.sqrt 2 : ℂ) / 2)) = ((1 - I) * (Real.sqrt 2 : ℂ) / 2) := by
    show (starRingEnd ℂ) (((1 + I) * (Real.sqrt 2 : ℂ) / 2)) = _
    rw [map_div₀, map_mul, map_add, map_one, Complex.conj_I, Complex.conj_ofReal, hc2]
    ring
  rw [hstar]
  have hexp : ((1 - I) * (Real.sqrt 2 : ℂ) / 2) * ((1 + I) * (Real.sqrt 2 : ℂ) / 2)
      = ((1 - I * I) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) / 4 := by ring
  rw [hexp, hs, Complex.I_mul_I]
  norm_num

/-- ★★★★★★ **ONE `H` GATE, AS A CHANNEL, AT AN ARBITRARY WIRE OF AN ARBITRARY REGISTER.**

The three quarter-rotations the `.qppm` writes act on the data wire exactly as a Hadamard does.
★ THIS IS THE REUSABLE ABSTRACTION: `nparH`'s loop cites this one equation per trip and never
reopens a gadget, a branch, or a projector. -/
theorem hGate_channel (dim Q : Nat) (hQ : Q < dim) (ρ : DensityMat dim) :
    pad_u dim Q (sMatrix2 * sxMatrix2 * sMatrix2) * ρ
        * (pad_u dim Q (sMatrix2 * sxMatrix2 * sMatrix2))ᴴ
      = pad_u dim Q hMatrix * ρ * (pad_u dim Q hMatrix)ᴴ := by
  rw [euler_ZXZ, pad_u_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, euler_scalar_unit, one_smul]

#print axioms euler_ZXZ
#print axioms euler_scalar_unit
#print axioms hGate_channel

end FormalRV.PPM.Proofs.QuarterRotGadget
