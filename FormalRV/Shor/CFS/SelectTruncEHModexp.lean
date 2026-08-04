/-
  FormalRV.Shor.CFS.SelectTruncEHModexp — a TRUE welded TWO-REGISTER masked/truncated Ekerå–Håstad
  modexp circuit, on ONE syntactic `Gate`.

  The two coherent input registers are the low `nx = ℓ+m` bits (the `x` register) and the high `ny = ℓ`
  bits (the `y` register) of a single contiguous `(nx+ny)`-bit exponent register.  Gidney's DIRECT
  convention `h = g^(N-1) mod N`, `g^x h^y`, gives the COMBINED exponent `E = x + d·y` (`d = N-1`), so
  the branch `(x,y)` runs the SAME single-base masked modexp used by `selectTruncModexpOf`, at exponent
  `E`.  This lets the welded object reuse the whole single-register value chain verbatim:

    • `selectTruncEHModexpOf_wellTyped`      — well-typedness of the single gate `C`.
    • `selectTruncEHModexpOf_uc_eval`        — `uc_eval (toUCom dim C)` basis semantics.
    • `selectTruncEHModexpOf_tcount`         — exact (exponential) T-count of `C`.
    • `selectTruncEHModexpOf_seed_readout`   — `Gate.applyNat C` reads out `s + truncCleanReadout … E`
      (the combined-exponent masked readout) on the seed input encoding `(x,y)`.
    • `selectTruncEHModexpOf_seed_deviation` — the readout, shifted back, deviates from the EH target
      `ehCfsTarget g h N x y` by `≤ A·Δ_N(∏P) + A·2^t` (`A = numP·bits`), via the single-register
      capstone `gidney25TruncModexp_gexpN_deviation_of_modulus_dev` at exponent `E` and the identity
      `g^E mod N = ehCfsTarget` (`ehCfsTarget_eq_gpow_direct`).

  HONEST scope, matching the single-register CFS caveat: this is the `2^(nx+ny)`-branch brute-force
  SELECT (exponential resource; per-branch precomputed inverse tables `ainvssOf`), NOT the paper's
  in-circuit per-`|e⟩`-bit reconstruction.  The readout is the modexp of the COMBINED exponent
  `E = x + d·y` (the genuine circuit output via the residue fold), which approximates
  `ehCfsTarget g h N x y = g^(x+d·y) mod N`.  Assumption 1 (`Δ_N(∏P)` small) is carried in the
  deviation, never asserted.  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.CoherentAllE
import FormalRV.Shor.CFS.EHCfsTarget
import FormalRV.Shor.CFS.Gidney25DeviationBridge

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.CFS.EHCfsTarget
open scoped BigOperators

/-! ## §1. The combined exponent and the welded two-register gate. -/

/-- The DIRECT (Gidney) combined exponent of a concatenated register value `e = x + 2^nx·y`:
    `E = x + d·y` where `x = e % 2^nx` (low `nx` bits) and `y = e / 2^nx` (high bits). -/
def combinedExp (nx d e : Nat) : Nat := e % 2 ^ nx + d * (e / 2 ^ nx)

/-- On the encoding `e = x + 2^nx·y` (`x < 2^nx`), the combined exponent is exactly `x + d·y`. -/
theorem combinedExp_encode (nx d x y : Nat) (hx : x < 2 ^ nx) :
    combinedExp nx d (x + 2 ^ nx * y) = x + d * y := by
  unfold combinedExp
  have h1 : (x + 2 ^ nx * y) % 2 ^ nx = x := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hx
  have h2 : (x + 2 ^ nx * y) / 2 ^ nx = y := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [h1, h2]

/-- **GLOBAL combined-exponent bound (from EH parameter widths).**  With `x < 2^nx`, `y < 2^ny`,
    `d < 2^dbits`, and modexp width `M` strictly above both `nx` and `dbits+ny`, the combined exponent
    `x + d·y < 2^M`.  This is the modexp-width fit derived ONCE from the EH register widths, replacing
    the per-branch `hE` hypothesis. -/
theorem combinedExp_lt (nx ny dbits M x y d : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (hd : d < 2 ^ dbits) (hnx : nx < M) (hdny : dbits + ny < M) : x + d * y < 2 ^ M := by
  have h1 : x < 2 ^ (M - 1) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : d * y < 2 ^ (M - 1) := by
    calc d * y < 2 ^ dbits * 2 ^ ny := mul_lt_mul'' hd hy (Nat.zero_le _) (Nat.zero_le _)
      _ = 2 ^ (dbits + ny) := (pow_add 2 dbits ny).symm
      _ ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : 2 ^ (M - 1) + 2 ^ (M - 1) = 2 ^ M := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  omega

/-- **The welded TWO-REGISTER masked/truncated EH modexp gate.**  One `selectGate` over the
    concatenated `(nx+ny)`-bit exponent register; the branch value `e` (encoding `(x,y)`) runs the
    single-base masked modexp at the combined exponent `E = combinedExp nx d e = x + d·y`, modexp width
    `M`. -/
noncomputable def selectTruncEHModexpOf (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) : Gate :=
  selectGate (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
    (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))

/-! ## §2. Same-object theorems: well-typedness, `uc_eval` semantics, T-count. -/

theorem selectTruncEHModexpOf_wellTyped (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) :
    Gate.WellTyped (selectModexpDim accBits w bits numWin numP (nx + ny))
      (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  unfold selectTruncEHModexpOf
  refine selectGate_wellTyped (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
    (selectModexpDim accBits w bits numWin numP (nx + ny))
    (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
    (by simp only [selectModexpDim]; have := gidney25Dim_pos accBits w bits numWin numP; omega)
    (fun e _ => ?_)
  exact guardOn_wellTyped (gidney25Dim accBits w bits numWin numP) e
    (gidney25Dim accBits w bits numWin numP + (nx + ny))
    (selectModexpDim accBits w bits numWin numP (nx + ny))
    (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
    (wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt (combinedExp nx d e)))
    (fun k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e)))
    (fun k => wellTyped_avoids _ _ (by omega) _ (hwt (combinedExp nx d e)))
    (nx + ny) (le_refl _) (by simp only [selectModexpDim]; omega)

theorem selectTruncEHModexpOf_uc_eval (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (f : Nat → Bool) :
    uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP (nx + ny))
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t))
        * f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny)) f
      = f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t) f) :=
  uc_eval_toUCom_acts_on_basis _ _
    (selectTruncEHModexpOf_wellTyped P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t) f

theorem selectTruncEHModexpOf_tcount (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) :
    Gate.tcount (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
      = ((List.range (2 ^ (nx + ny))).map (fun e =>
          guardTcount (gidney25Dim accBits w bits numWin numP) e
            (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
            (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e)))).sum := by
  unfold selectTruncEHModexpOf
  exact selectGate_tcount (gidney25Dim accBits w bits numWin numP)
    (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
    (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))

/-! ## §3. Collapse to the branch, seeded read-out, and seed→shifted read-out. -/

/-- Collapse the two-register multiplexer to the branch `combinedExp nx d e₀` and frame to the clean
    seeded Gidney input.  Mirror of `selectTruncModexpOf_target_eq` with `m → nx+ny` and branch
    exponent `combinedExp nx d e₀`. -/
theorem selectTruncEHModexpOf_target_eq (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (acc0 : Nat) (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin acc0 p)
    (hsc : ∀ k, k < nx + ny →
      f (gidney25Dim accBits w bits numWin numP + (nx + ny) + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ (nx + ny))
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny) f = e₀) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t) f)
      = gidney_target_val (accBits + 1)
        (Gate.applyNat
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e₀))
          (gidney25Input accBits w bits numWin acc0)) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat
        (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t) f
      = Gate.applyNat
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e₀)) f := by
    unfold selectTruncEHModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
      (selectModexpDim accBits w bits numWin numP (nx + ny))
      (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
      (fun e => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt (combinedExp nx d e)))
      (fun e k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e)))
      (fun e k => wellTyped_avoids _ _ (by omega) _ (hwt (combinedExp nx d e)))
      (le_refl _) (by simp only [selectModexpDim]; omega) f hsc e₀ he₀ hdec
  rw [hbranch]
  refine gidney_target_val_congr (accBits + 1) _ _ (fun i hi => ?_)
  have hti : target_idx i < gidney25Dim accBits w bits numWin numP := by
    have hsp : accSpan accBits = 3 * accBits + 7 := by
      simp only [accSpan, loBase, adder_n_qubits]; omega
    have hge : accSpan accBits ≤ gidney25Dim accBits w bits numWin numP := by
      simp only [gidney25Dim]; exact Nat.le_add_right _ _
    have ht : target_idx i = 3 * i + 1 := rfl
    omega
  exact applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ (hwt (combinedExp nx d e₀)) _ _
    hagree (target_idx i) hti

/-- Seeded truncated read-out of the branch `E = combinedExp nx d e₀`.  Mirror of
    `selectTruncModexpOf_readout_seeded`. -/
theorem selectTruncEHModexpOf_readout_seeded (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (acc0 : Nat) (hacc0 : acc0 < N / 2 ^ t)
    (f : Nat → Bool)
    (hagree : ∀ p, p < gidney25Dim accBits w bits numWin numP →
      f p = gidney25Input accBits w bits numWin acc0 p)
    (hsc : ∀ k, k < nx + ny →
      f (gidney25Dim accBits w bits numWin numP + (nx + ny) + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ (nx + ny))
    (hdec : decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny) f = e₀)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (combinedExp nx d e₀) j k < P j ∧
        residueConst g N (P j) (combinedExp nx d e₀) k * ainvssOf (combinedExp nx d e₀) j k % (P j) = 1) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t) f)
      = maskedDotVal (fun j k => (modexpProd g N M (combinedExp nx d e₀) % P j).testBit k)
          (N / 2 ^ t) acc0 (truncSteps P numP N bits t) := by
  rw [selectTruncEHModexpOf_target_eq P ainvssOf numP w bits numWin g N nx ny d M accBits t hnumP hw
        hbits haccBits h2t acc0 f hagree hsc e₀ he₀ hdec]
  exact gidney25TruncModexp_readout_seeded P (ainvssOf (combinedExp nx d e₀)) numP w bits numWin g N
    (combinedExp nx d e₀) M accBits t acc0 hw hbits haccBits h2t hQfit hacc0 hP

/-- **★ READ-OUT ON THE `(x,y)` SEED INPUT ★** (Gidney direct convention).  On the seed input encoding
    register value `e = x + 2^nx·y` and Gidney seed `s`, the welded gate's output register reads out
    `s + truncCleanReadout … (x + d·y)` — the combined-exponent masked readout, under no-wrap `hnw` and
    `s < W`.  (`d = N-1` for Gidney's `h = g^(N-1)`.) -/
theorem selectTruncEHModexpOf_seed_readout (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (W s : Nat) (hs : s < W)
    (hnw : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))
      = s + truncCleanReadout P numP g N M bits t (x + d * y) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hEeq : combinedExp nx d (x + 2 ^ nx * y) = x + d * y := combinedExp_encode nx d x y hx
  have he0 : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
    have hy1 : 1 + y ≤ 2 ^ ny := by omega
    calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
      _ = 2 ^ nx * (1 + y) := by ring
      _ ≤ 2 ^ nx * 2 ^ ny := by gcongr
      _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
  have hsQ : s < N / 2 ^ t := by
    have : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t := hnw
    omega
  rw [selectTruncEHModexpOf_readout_seeded P ainvssOf numP w bits numWin g N nx ny d M accBits t hnumP
        hw hbits haccBits h2t hQfit s hsQ (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
          (x + 2 ^ nx * y) s)
        (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
        (selectTruncSeedInput_scratch accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
        (x + 2 ^ nx * y) he0
        (selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s he0)
        (by rw [hEeq]; exact hP)]
  rw [hEeq]
  exact maskedDotVal_seed_shift (fun j k => (modexpProd g N M (x + d * y) % P j).testBit k)
    (N / 2 ^ t) hQpos (truncSteps P numP N bits t) s (by
      have : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t := hnw
      simp only [truncCleanReadout] at this ⊢; omega)

/-! ## §4. Deviation of the read-out from the EH target `ehCfsTarget g h N x y`. -/

/-- **★ DEVIATION FROM THE EH TARGET ★.**  On the clean-seed `(x,y)` input, the welded two-register
    read-out, shifted back by `t`, deviates from `ehCfsTarget g h N x y = g^(x+d·y) mod N` by at most
    `A·Δ_N(∏P) + A·2^t` (`A = numP·bits`) — the paper's eq:deviated-sum-2 bound.  Reuses the
    single-register capstone `gidney25TruncModexp_gexpN_deviation_of_modulus_dev` at the combined
    exponent `E = x + d·y`, and `ehCfsTarget_eq_gpow_direct` (`h ≡ g^d`, Gidney's `h = g^(N-1)`) to
    identify `g^E mod N` with the EH target.  Assumption 1 (`Δ_N(∏P)` small) is carried, not asserted. -/
theorem selectTruncEHModexpOf_seed_deviation (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hM : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val)
    (h_pow : h ≡ g ^ d [MOD N])
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hE : x + d * y < 2 ^ M)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1) :
    modDev N (ehCfsTarget g h N x y)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0)) * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t := by
  have hEeq : combinedExp nx d (x + 2 ^ nx * y) = x + d * y := combinedExp_encode nx d x y hx
  have he0 : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
    have hy1 : 1 + y ≤ 2 ^ ny := by omega
    calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
      _ = 2 ^ nx * (1 + y) := by ring
      _ ≤ 2 ^ nx * 2 ^ ny := by gcongr
      _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
  have htarget : ehCfsTarget g h N x y = g ^ (x + d * y) % N :=
    ehCfsTarget_eq_gpow_direct g h N d x y h_pow
  rw [htarget,
      selectTruncEHModexpOf_target_eq P ainvssOf numP w bits numWin g N nx ny d M accBits t hnumP hw
        hbits haccBits h2t 0
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0)
        (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0)
        (selectTruncSeedInput_scratch accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0)
        (x + 2 ^ nx * y) he0
        (selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0 he0),
      hEeq]
  exact gidney25TruncModexp_gexpN_deviation_of_modulus_dev P (ainvssOf (x + d * y)) numP w bits numWin
    g N (x + d * y) M accBits t hw hbits haccBits h2t hQfit hNge hM hE hco hL hP

/-- **★ DEVIATION FROM THE EH TARGET, GLOBAL-WIDTH form ★.**  Same as `selectTruncEHModexpOf_seed_
    deviation`, but the modexp-width fit `x + d·y < 2^M` is derived ONCE from the EH register widths
    (`x < 2^nx`, `y < 2^ny`, `d < 2^dbits`, `nx < M`, `dbits+ny < M`) via `combinedExp_lt`, so the
    deviation pipeline no longer carries a per-branch `hE`. -/
theorem selectTruncEHModexpOf_seed_deviation_global (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g h N nx ny dbits d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hM : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val)
    (h_pow : h ≡ g ^ d [MOD N])
    (x y : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hd : d < 2 ^ dbits)
    (hnx : nx < M) (hdny : dbits + ny < M)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1) :
    modDev N (ehCfsTarget g h N x y)
        (gidney_target_val (accBits + 1)
            (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) 0)) * 2 ^ t)
      ≤ (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t :=
  selectTruncEHModexpOf_seed_deviation P ainvssOf numP w bits numWin g h N nx ny d M accBits t
    hnumP hw hbits haccBits h2t hQfit hNge hM hco hL h_pow x y hx hy
    (combinedExp_lt nx ny dbits M x y d hx hy hd hnx hdny) hP

/-- **Combined exponent register PRESERVED.**  The branch bodies avoid the `(nx+ny)`-bit exponent
    register, so the concatenated `(x,y)` register value `e` survives the gate — the input-register
    coherence a two-register IQFT will act on.  Mirror of `selectTruncModexpOf_exp_preserved`. -/
theorem selectTruncEHModexpOf_exp_preserved (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e s : Nat) (he : e < 2 ^ (nx + ny)) :
    decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)) = e := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat
        (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
    unfold selectTruncEHModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
      (selectModexpDim accBits w bits numWin numP (nx + ny))
      (fun e' => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e'))
      (fun e' => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt (combinedExp nx d e')))
      (fun e' k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e')))
      (fun e' k => wellTyped_avoids _ _ (by omega) _ (hwt (combinedExp nx d e')))
      (le_refl _) (by simp only [selectModexpDim]; omega)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      (selectTruncSeedInput_scratch accBits w bits numWin numP (nx + ny) e s) e he
      (selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) e s he)
  rw [hbranch, decodeExp_congr (gidney25Dim accBits w bits numWin numP)
        (Gate.applyNat (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t
          (combinedExp nx d e)) (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) (nx + ny)
        (fun k _ => applyNat_avoids (gidney25Dim accBits w bits numWin numP + k)
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
          (wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e))))]
  exact selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) e s he

#verify_clean combinedExp_encode
#verify_clean combinedExp_lt
#verify_clean selectTruncEHModexpOf_wellTyped
#verify_clean selectTruncEHModexpOf_uc_eval
#verify_clean selectTruncEHModexpOf_tcount
#verify_clean selectTruncEHModexpOf_seed_readout
#verify_clean selectTruncEHModexpOf_seed_deviation
#verify_clean selectTruncEHModexpOf_seed_deviation_global
#verify_clean selectTruncEHModexpOf_exp_preserved

end FormalRV.CFS

#verify_clean FormalRV.CFS.selectTruncEHModexpOf_target_eq
#verify_clean FormalRV.CFS.selectTruncEHModexpOf_readout_seeded
