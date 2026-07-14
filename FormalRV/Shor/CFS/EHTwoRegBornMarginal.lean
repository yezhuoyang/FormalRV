/-
  FormalRV.Shor.CFS.EHTwoRegBornMarginal — the RAW two-register `(j,k)` Born marginal of the welded
  Ekerå–Håstad period-finding circuit `ehPeriodFindingCircuitBR`.

  Building on `EHPeriodFinding.ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum` (the exact welded
  output state), this file delivers the honest measurement layer: the Born probability of reading the two
  exponent windows (MSB-first, via the standard `rawExpVal` decoder) as a frequency PAIR `(j₀,k₀)`.

  The engine is the generic `CoherentMaskedMeasure.decoderMarginalProb_basis_sum` (phase-preserving fibre
  sum, interference retained).  To feed it, each per-branch post-IQFT term
  `matReindex … (|oracle⟩_gid ⊗ (|j⟩ ⊗ |k⟩) ⊗ |data⟩)` is reassembled into a single basis state
  `f_to_vec … (ehOverwriteTwo …)` — the oracle output with the two exponent windows OVERWRITTEN to `j,k`
  (the two-window analogue of `MidRegisterIQFT.kron_expWindow_reassemble`).  The two window read-backs
  `ehOverwriteTwo_x_value` / `_y_value` (reusing `overwriteWindow_window_value`'s `nat_to_funbool` inverse)
  give exactly `j,k`.

  NO Born-probability shortcut, NO masked/exact fibre identification, NO Assumption-2, NO EkeraSuccess —
  this is only the raw joint `(j,k)` marginal on the actual welded state.  No `sorry`/`admit`/
  `native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.Shor.CFS.CoherentMaskedMeasure
import FormalRV.Shor.CFS.CoherentMaskedQPESuccess

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework (kron_vec basis_vector f_to_vec funbool_to_nat funbool_to_nat_lt
  nat_to_funbool f_to_vec_kron_split basis_vector_eq_f_to_vec_nat funbool_to_nat_nat_to_funbool
  funbool_to_nat_congr)
open FormalRV.SQIRPort (f_to_vec_congr IQFT_matrix)
open scoped BigOperators

/-- The `(x,y,s,j,k)` branch label of the welded two-register post-IQFT state: exponent inputs `x,y`, mask
    seed `s`, and Fourier outcomes `j,k`. -/
abbrev EHBranch (nx ny : Nat) : Type :=
  Fin (2 ^ nx) × Fin (2 ^ ny) × Nat × Fin (2 ^ nx) × Fin (2 ^ ny)

/-- The finite branch index set: all `(x,y,j,k)` and mask seeds `s < W`. -/
def ehBranchSet (nx ny W : Nat) : Finset (EHBranch nx ny) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.range W ×ˢ Finset.univ ×ˢ Finset.univ

/-! ## §1. The two-window overwrite and its `f_to_vec` reassembly. -/

/-- Overwrite the two adjacent windows `[gid, gid+nx)` and `[gid+nx, gid+nx+ny)` of a funbool `f` with the
    MSB-first bits (`nat_to_funbool`) of `j` and `k`, leaving everything else (`< gid` and
    `≥ gid+nx+ny`) unchanged.  The post-IQFT basis states differ from the pre-IQFT oracle output exactly by
    this two-window overwrite (exponent registers ↦ Fourier outcomes `j,k`). -/
def ehOverwriteTwo (gid nx ny : Nat) (f : Nat → Bool) (j k : Nat) : Nat → Bool :=
  fun p => if p < gid then f p
           else if p < gid + nx then nat_to_funbool nx j (p - gid)
           else if p < gid + nx + ny then nat_to_funbool ny k (p - (gid + nx))
           else f p

/-- **★★ Two-window tensor reassembly.**  The grouped tensor `|f⟩_gid ⊗ (|j⟩ ⊗ |k⟩) ⊗ |data⟩` (data the
    high `nx+ny` scratch bits of the SAME `f`) is a single basis state whose two exponent windows hold
    `j,k`: `f_to_vec (gid+((nx+ny)+(nx+ny))) (ehOverwriteTwo gid nx ny f j k)`.  Two-window analogue of
    `kron_expWindow_reassemble`; pure `f_to_vec_kron_split` + `f_to_vec_congr`. -/
theorem ehKron_expWindows_reassemble (gid nx ny : Nat) (f : Nat → Bool) (j k : Nat)
    (hj : j < 2 ^ nx) (hk : k < 2 ^ ny) :
    kron_vec (f_to_vec gid f)
        (kron_vec (kron_vec (basis_vector (2 ^ nx) j) (basis_vector (2 ^ ny) k))
          (f_to_vec (nx + ny) (fun i => f (gid + (nx + (ny + i))))))
      = f_to_vec (gid + ((nx + ny) + (nx + ny))) (ehOverwriteTwo gid nx ny f j k) := by
  rw [basis_vector_eq_f_to_vec_nat nx j hj, basis_vector_eq_f_to_vec_nat ny k hk,
      f_to_vec_kron_split gid ((nx + ny) + (nx + ny)) (ehOverwriteTwo gid nx ny f j k),
      f_to_vec_kron_split (nx + ny) (nx + ny)
        (fun i => ehOverwriteTwo gid nx ny f j k (gid + i)),
      f_to_vec_kron_split nx ny (fun i => ehOverwriteTwo gid nx ny f j k (gid + i))]
  congr 1
  · exact f_to_vec_congr gid f (ehOverwriteTwo gid nx ny f j k)
      (fun p hp => by simp only [ehOverwriteTwo, if_pos hp])
  · congr 1
    · congr 1
      · exact f_to_vec_congr nx (nat_to_funbool nx j)
          (fun i => ehOverwriteTwo gid nx ny f j k (gid + i))
          (fun i hi => by
            simp only [ehOverwriteTwo]
            rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left])
      · exact f_to_vec_congr ny (nat_to_funbool ny k)
          (fun i => ehOverwriteTwo gid nx ny f j k (gid + (nx + i)))
          (fun i hi => by
            simp only [ehOverwriteTwo]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            congr 1; omega)
    · exact f_to_vec_congr (nx + ny) (fun i => f (gid + (nx + (ny + i))))
        (fun i => ehOverwriteTwo gid nx ny f j k (gid + ((nx + ny) + i)))
        (fun i _ => by
          simp only [ehOverwriteTwo]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; omega)

/-! ## §2. The two window read-backs: the raw decoder reads exactly `j` and `k`. -/

/-- Reading the `x`-window `[gid, gid+nx)` (raw/MSB-first `rawExpVal`) of the two-window-overwritten
    funbool returns exactly `j`. -/
theorem ehOverwriteTwo_x_value (gid nx ny sel : Nat) (f : Nat → Bool) (j k : Nat) (hj : j < 2 ^ nx)
    (hsel : ∀ i, i < nx → gid + i < sel) :
    rawExpVal sel gid nx (funbool_to_nat sel (ehOverwriteTwo gid nx ny f j k)) = j := by
  rw [rawExpVal_funbool sel gid (ehOverwriteTwo gid nx ny f j k) nx hsel,
      funbool_to_nat_congr nx (fun i => ehOverwriteTwo gid nx ny f j k (gid + i))
        (nat_to_funbool nx j)
        (fun i hi => by
          simp only [ehOverwriteTwo]
          rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]),
      funbool_to_nat_nat_to_funbool nx j hj]

/-- Reading the `y`-window `[gid+nx, gid+nx+ny)` (raw/MSB-first `rawExpVal`) of the two-window-overwritten
    funbool returns exactly `k`. -/
theorem ehOverwriteTwo_y_value (gid nx ny sel : Nat) (f : Nat → Bool) (j k : Nat) (hk : k < 2 ^ ny)
    (hsel : ∀ i, i < ny → (gid + nx) + i < sel) :
    rawExpVal sel (gid + nx) ny (funbool_to_nat sel (ehOverwriteTwo gid nx ny f j k)) = k := by
  rw [rawExpVal_funbool sel (gid + nx) (ehOverwriteTwo gid nx ny f j k) ny hsel,
      funbool_to_nat_congr ny (fun i => ehOverwriteTwo gid nx ny f j k ((gid + nx) + i))
        (nat_to_funbool ny k)
        (fun i hi => by
          simp only [ehOverwriteTwo]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1; omega),
      funbool_to_nat_nat_to_funbool ny k hk]

/-! ## §3. Each post-IQFT branch term is a single basis state. -/

/-- **★ Per-branch basis identification.**  The grouped, `matReindex`-recast tensor produced by
    `ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum` for a single `(x,y,s,j,k)` branch is exactly the
    computational basis state `|ehOverwriteTwo … j k⟩` at the circuit dimension `selectModexpDim`.  Reuses
    `ehKron_expWindows_reassemble` + `fToVec_matReindex`; the final step is `f_to_vec = basis_vector` by
    definition. -/
theorem ehMatReindexKron_eq_basis (accBits w bits numWin numP nx ny : Nat) (f : Nat → Bool) (j k : Nat)
    (hj : j < 2 ^ nx) (hk : k < 2 ^ ny) :
    matReindex (show (2:Nat) ^ (gidney25Dim accBits w bits numWin numP + ((nx + ny) + (nx + ny)))
        = 2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny))
        by rw [ehSelectModexpDim_grouped])
      (kron_vec (f_to_vec (gidney25Dim accBits w bits numWin numP) f)
        (kron_vec (kron_vec (basis_vector (2 ^ nx) j) (basis_vector (2 ^ ny) k))
          (f_to_vec (nx + ny)
            (fun i => f (gidney25Dim accBits w bits numWin numP + (nx + (ny + i)))))))
      = basis_vector (2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny)))
          (funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
            (ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny f j k)) := by
  rw [ehKron_expWindows_reassemble (gidney25Dim accBits w bits numWin numP) nx ny f j k hj hk,
      ← fToVec_matReindex (ehSelectModexpDim_grouped accBits w bits numWin numP nx ny)
        (ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny f j k)]
  rfl

/-! ## §4. The welded uniform state as a branch basis superposition. -/

/-- Per-branch amplitude of the welded two-register post-IQFT state (input amplitude `amp` × uniform
    `1/√W` × the product IQFT kernel `IQFT_matrix nx j x · IQFT_matrix ny k y`). -/
noncomputable def ehBranchCoeff (nx ny : Nat) (amp : Nat → ℂ) (W : Nat) (a : EHBranch nx ny) : ℂ :=
  (amp (a.1.val + 2 ^ nx * a.2.1.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
    * (IQFT_matrix nx a.2.2.2.1 a.1 * IQFT_matrix ny a.2.2.2.2 a.2.1)

/-- Per-branch basis index: the oracle output on seed `(x,y,s)` with the two exponent windows overwritten
    to the Fourier outcomes `(j,k)`. -/
noncomputable def ehBranchIdx (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (a : EHBranch nx ny) : Nat :=
  funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
    (ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny
      (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
          (a.1.val + 2 ^ nx * a.2.1.val) a.2.2.1))
      a.2.2.2.1.val a.2.2.2.2.val)

/-- **★★★ THE WELDED UNIFORM STATE AS A BRANCH BASIS SUPERPOSITION.**  Applying `uc_eval` of the ACTUAL
    welded circuit to the uniform two-register exponent superposition yields a single sum over the
    `(x,y,s,j,k)` branches of `ehBranchCoeff • |ehBranchIdx⟩` — every branch a computational basis state.
    (Branch indices are NOT asserted distinct; collisions across branches ADD coherently, which is exactly
    what the phase-preserving `decoderMarginalProb_basis_sum` fibre sum handles.)  Reuses
    `ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum` (no re-derived state) + `Finset.sum_product`
    flattening + `ehMatReindexKron_eq_basis`.  This is the form the Born marginal engine consumes. -/
theorem ehPeriodFindingCircuitBR_uniform_branchSum (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) :
    uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
            (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                    (x.val + 2 ^ nx * y.val) s))
      = ∑ a ∈ ehBranchSet nx ny W,
          ehBranchCoeff nx ny amp W a
            • basis_vector (2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny)))
                (ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t a) := by
  rw [ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum P ainvssOf numP w bits numWin g N nx ny d M
        accBits t hnumP hw hbits haccBits h2t hnx hny amp W]
  unfold ehBranchSet
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [smul_smul,
      ehMatReindexKron_eq_basis accBits w bits numWin numP nx ny
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x.val + 2 ^ nx * y.val) s))
        j.val k.val j.isLt k.isLt]
  rfl

/-! ## §5. The raw two-register `(j,k)` Born marginal. -/

/-- **Joint raw two-register decoder.**  Reads the `x`-window (`nx` bits) and `y`-window (`ny` bits)
    MSB-first (`rawExpVal`) and combines them as `j + 2^nx · k` — a bijection with frequency pairs
    `(j,k)`, `j < 2^nx`, `k < 2^ny`, so a joint measurement outcome is one `Nat`. -/
def ehRawPairVal (dim gid nx ny i : Nat) : Nat :=
  rawExpVal dim gid nx i + 2 ^ nx * rawExpVal dim (gid + nx) ny i

/-- **Born marginal weight of jointly measuring the two exponent windows as the frequency pair `(j₀,k₀)`.**
    The two-register instance of `decoderMarginalProb` at the joint decoder `ehRawPairVal` — the Born-rule
    functional `∑_i [decoder(i)=…]·‖ψ_i‖²`.  It is a genuine PROBABILITY only when `ψ` is a unit vector
    (`∑_i ‖ψ_i‖² = 1`, e.g. under `0 < W` + a normalized `amp`, cf. the normalization theorems below); for
    a general `amp`/unnormalized `ψ` it is the corresponding weight. -/
noncomputable def ehTwoRegMarginalProb (dim gid nx ny : Nat)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (j0 k0 : Nat) : ℝ :=
  decoderMarginalProb dim (fun i => ehRawPairVal dim gid nx ny i) ψ (j0 + 2 ^ nx * k0)

/-- **★★★ RAW TWO-REGISTER `(j,k)` BORN MARGINAL ON THE WELDED CIRCUIT.**  The Born marginal weight of
    jointly reading the two exponent registers as the frequency pair `(j₀,k₀)` after the ACTUAL welded
    circuit `ehPeriodFindingCircuitBR` (on the uniform two-register exponent superposition) is the
    PHASE-PRESERVING
    fibre sum: for each basis index `i` in the `(j₀,k₀)` fibre, the squared modulus of the COHERENT sum of
    the `(x,y,s,j,k)`-branch amplitudes `ehBranchCoeff` landing on `i`.  On the SAME welded circuit whose
    gates are counted; measured raw/MSB-first (`rawExpVal`) — interference retained (NOT `∑‖coeff‖²`).
    Consumes `ehPeriodFindingCircuitBR_uniform_branchSum` (no re-derived state) + the reusable generic
    `decoderMarginalProb_basis_sum`.  NO masked/exact fibre identification, NO Assumption-2, NO
    `EkeraSuccess`. -/
theorem ehPeriodFindingCircuitBR_rawTwoReg_marginal (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) (j0 k0 : Nat) :
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny
        (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                    (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                      (x.val + 2 ^ nx * y.val) s))) j0 k0
      = ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)),
          if ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
              (gidney25Dim accBits w bits numWin numP) nx ny i.val = j0 + 2 ^ nx * k0 then
            Complex.normSq (∑ a ∈ (ehBranchSet nx ny W).filter
                (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t a = i.val),
              ehBranchCoeff nx ny amp W a)
          else 0 := by
  unfold ehTwoRegMarginalProb
  rw [ehPeriodFindingCircuitBR_uniform_branchSum P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hnx hny amp W,
      decoderMarginalProb_basis_sum (selectModexpDim accBits w bits numWin numP (nx + ny))
        (fun i => ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
          (gidney25Dim accBits w bits numWin numP) nx ny i)
        (ehBranchSet nx ny W) (ehBranchCoeff nx ny amp W)
        (ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t) (j0 + 2 ^ nx * k0)]

/-- The joint decoder value `j₀ + 2^nx·k₀` is hit at index `i` exactly by the frequency PAIR
    `(rawExpVal_x i = j₀ ∧ rawExpVal_y i = k₀)` — base-`2^nx` uniqueness (`rawExpVal < 2^nx`). -/
theorem ehRawPairVal_eq_iff (dim gid nx ny i j0 k0 : Nat) (hj0 : j0 < 2 ^ nx) :
    ehRawPairVal dim gid nx ny i = j0 + 2 ^ nx * k0
      ↔ (rawExpVal dim gid nx i = j0 ∧ rawExpVal dim (gid + nx) ny i = k0) := by
  have ha : rawExpVal dim gid nx i < 2 ^ nx := by unfold rawExpVal; exact funbool_to_nat_lt nx _
  unfold ehRawPairVal
  constructor
  · intro h
    have hx : rawExpVal dim gid nx i = j0 := by
      have h1 : (rawExpVal dim gid nx i + 2 ^ nx * rawExpVal dim (gid + nx) ny i) % 2 ^ nx
          = rawExpVal dim gid nx i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj0] at h1
      exact h1.symm
    refine ⟨hx, ?_⟩
    have hmul : 2 ^ nx * rawExpVal dim (gid + nx) ny i = 2 ^ nx * k0 := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos nx) hmul
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- **★★★ RAW TWO-REGISTER BORN MARGINAL, PAIR FORM.**  The same Born probability with the fibre condition
    written as the explicit frequency PAIR `(rawExpVal_x i = j₀ ∧ rawExpVal_y i = k₀)` — the form the
    Ekerå–Håstad post-processing (PLUS fibre) consumes.  Reuses the combined-decoder marginal +
    `ehRawPairVal_eq_iff`.  `j₀ < 2^nx` (an in-range `x`-frequency outcome). -/
theorem ehPeriodFindingCircuitBR_rawTwoReg_marginal_pair (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) (j0 k0 : Nat)
    (hj0 : j0 < 2 ^ nx) :
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny
        (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                    (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                      (x.val + 2 ^ nx * y.val) s))) j0 k0
      = ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)),
          if rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
                (gidney25Dim accBits w bits numWin numP) nx i.val = j0
              ∧ rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
                (gidney25Dim accBits w bits numWin numP + nx) ny i.val = k0 then
            Complex.normSq (∑ a ∈ (ehBranchSet nx ny W).filter
                (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t a = i.val),
              ehBranchCoeff nx ny amp W a)
          else 0 := by
  rw [ehPeriodFindingCircuitBR_rawTwoReg_marginal P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hnx hny amp W j0 k0]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx i.val = j0
      ∧ rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP + nx) ny i.val = k0
  · rw [if_pos ((ehRawPairVal_eq_iff _ _ _ _ _ _ _ hj0).mpr h), if_pos h]
  · rw [if_neg (fun hc => h ((ehRawPairVal_eq_iff _ _ _ _ _ _ _ hj0).mp hc)), if_neg h]

/-! ## §6. Decoder sanity: the branch index reads back its own Fourier outcomes. -/

/-- The `x`-window of the branch index `ehBranchIdx a` reads back the branch's own `x`-Fourier outcome. -/
theorem ehBranchIdx_rawExpVal_x (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (a : EHBranch nx ny) :
    rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx
        (ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t a) = a.2.2.2.1.val := by
  unfold ehBranchIdx
  exact ehOverwriteTwo_x_value (gidney25Dim accBits w bits numWin numP) nx ny
    (selectModexpDim accBits w bits numWin numP (nx + ny)) _ a.2.2.2.1.val a.2.2.2.2.val
    a.2.2.2.1.isLt (fun i _ => by simp only [selectModexpDim]; omega)

/-- The `y`-window of the branch index `ehBranchIdx a` reads back the branch's own `y`-Fourier outcome. -/
theorem ehBranchIdx_rawExpVal_y (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (a : EHBranch nx ny) :
    rawExpVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP + nx) ny
        (ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t a) = a.2.2.2.2.val := by
  unfold ehBranchIdx
  exact ehOverwriteTwo_y_value (gidney25Dim accBits w bits numWin numP) nx ny
    (selectModexpDim accBits w bits numWin numP (nx + ny)) _ a.2.2.2.1.val a.2.2.2.2.val
    a.2.2.2.2.isLt (fun i _ => by simp only [selectModexpDim]; omega)

/-- The joint decoder reads the branch index `ehBranchIdx a` as the branch's own Fourier pair. -/
theorem ehBranchIdx_ehRawPairVal (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (a : EHBranch nx ny) :
    ehRawPairVal (selectModexpDim accBits w bits numWin numP (nx + ny))
        (gidney25Dim accBits w bits numWin numP) nx ny
        (ehBranchIdx P ainvssOf numP w bits numWin g N nx ny d M accBits t a)
      = a.2.2.2.1.val + 2 ^ nx * a.2.2.2.2.val := by
  unfold ehRawPairVal
  rw [ehBranchIdx_rawExpVal_x P ainvssOf numP w bits numWin g N nx ny d M accBits t a,
      ehBranchIdx_rawExpVal_y P ainvssOf numP w bits numWin g N nx ny d M accBits t a]

/-! ## §7. Total probability: the marginal is a complete measurement / conserves the input norm. -/

/-- **★ THE JOINT `(j,k)` MARGINAL IS A COMPLETE MEASUREMENT (structural).**  Summing the two-register Born
    marginal weight over ALL frequency pairs `(j,k)` recovers the total squared norm `∑_i ‖ψ_i‖²` — every
    basis index `i` lands in exactly one `(rawExpVal_x i, rawExpVal_y i)` fibre (both `< 2^nx` / `< 2^ny`).
    Reusable for ANY `ψ`; the two-register analogue of `expMarginalProb_total_eq_normSq`. -/
theorem ehTwoRegMarginalProb_total_eq_normSq (dim gid nx ny : Nat)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    ∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny), ehTwoRegMarginalProb dim gid nx ny ψ j.val k.val
      = ∑ i : Fin (2 ^ dim), Complex.normSq (ψ i 0) := by
  unfold ehTwoRegMarginalProb decoderMarginalProb
  rw [← Finset.sum_product', Finset.sum_comm, Finset.univ_product_univ]
  apply Finset.sum_congr rfl; intro i _
  have hx : rawExpVal dim gid nx i.val < 2 ^ nx := by unfold rawExpVal; exact funbool_to_nat_lt nx _
  have hy : rawExpVal dim (gid + nx) ny i.val < 2 ^ ny := by
    unfold rawExpVal; exact funbool_to_nat_lt ny _
  rw [Finset.sum_eq_single
        (⟨⟨rawExpVal dim gid nx i.val, hx⟩, ⟨rawExpVal dim (gid + nx) ny i.val, hy⟩⟩
          : Fin (2 ^ nx) × Fin (2 ^ ny))
      (fun b _ hb => by
        rw [if_neg]
        intro hc
        exact hb (Prod.ext
          (Fin.ext ((ehRawPairVal_eq_iff dim gid nx ny i.val b.1.val b.2.val b.1.isLt).mp hc).1.symm)
          (Fin.ext ((ehRawPairVal_eq_iff dim gid nx ny i.val b.1.val b.2.val b.1.isLt).mp hc).2.symm)))
      (fun hmem => absurd (Finset.mem_univ _) hmem)]
  exact if_pos rfl

/-- **★★ THE JOINT `(j,k)` MARGINAL CONSERVES TOTAL PROBABILITY.**  Summing the raw two-register Born
    marginal over all frequency pairs, on the welded circuit applied to any input, equals the total squared
    norm of that INPUT: the welded circuit is unitary (`sum_normSq_uc_eval_preserved` via
    `ehPeriodFindingCircuitBR_wellTyped` — genuine unitarity, covers the inverse-QFT), so measurement
    conserves total probability.  (Under `0 < W` + a normalized `amp` the RHS is `1`; that final step needs
    the input-state normalization — seed distinctness — and is not asserted here.)  Combines
    `ehTwoRegMarginalProb_total_eq_normSq` + norm preservation. -/
theorem ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_input_normSq (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) :
    ∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny),
        ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP (nx + ny))
          (gidney25Dim accBits w bits numWin numP) nx ny
          (uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
                (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                      (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                        (x.val + 2 ^ nx * y.val) s))) j.val k.val
      = ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)),
          Complex.normSq
            ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
                (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                  • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                      (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                        (x.val + 2 ^ nx * y.val) s)) i 0) := by
  refine Eq.trans (ehTwoRegMarginalProb_total_eq_normSq _ _ nx ny _) ?_
  exact sum_normSq_uc_eval_preserved
    (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
    (ehPeriodFindingCircuitBR_wellTyped P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t hnx hny) _

#verify_clean ehKron_expWindows_reassemble
#verify_clean ehOverwriteTwo_x_value
#verify_clean ehOverwriteTwo_y_value
#verify_clean ehMatReindexKron_eq_basis
#verify_clean ehPeriodFindingCircuitBR_uniform_branchSum
#verify_clean ehRawPairVal_eq_iff
#verify_clean ehPeriodFindingCircuitBR_rawTwoReg_marginal
#verify_clean ehPeriodFindingCircuitBR_rawTwoReg_marginal_pair
#verify_clean ehBranchIdx_rawExpVal_x
#verify_clean ehBranchIdx_rawExpVal_y
#verify_clean ehBranchIdx_ehRawPairVal
#verify_clean ehTwoRegMarginalProb_total_eq_normSq
#verify_clean ehPeriodFindingCircuitBR_rawTwoReg_marginal_total_eq_input_normSq

end FormalRV.CFS
