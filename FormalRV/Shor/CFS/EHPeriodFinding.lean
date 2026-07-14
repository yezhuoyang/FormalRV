/-
  FormalRV.Shor.CFS.EHPeriodFinding — the ACTUAL welded TWO-REGISTER masked Ekerå–Håstad
  period-finding circuit, on the SAME syntactic oracle `selectTruncEHModexpOf`.

  Gidney 2025 (main.tex l.822–856) uses EH two-register period finding: compute (and mask/discard)
  `g^x h^y mod N`, then frequency-measure BOTH exponent registers.  The welded circuit is

      ehPeriodFindingCircuitBR
        := (toUCom selectTruncEHModexpOf) ; bitReverse_x ; bitReverse_y ; twoRegQFT-mid

  where the two per-subregister bit reversals fix the little-endian (`decodeExp`) ↔ MSB-first
  (`funbool_to_nat`) mismatch — MANDATORY, exactly as the one-register `maskedPeriodFindingCircuitOfBR`
  taught (1702.00249 l.407–446, 456–530: the two-register QFT distribution).  The `x` register is the
  low `nx = ℓ+m` bits, the `y` register the high `ny = ℓ` bits, of the window
  `[gidney25Dim, gidney25Dim + nx+ny)`; `twoRegQFT nx ny` applies `IQFT nx ⊗ IQFT ny`.

  This file delivers the circuit OBJECT and its structural theorems on that exact object:
    • `ehPeriodFindingCircuitBR` — the welded `BaseUCom`.
    • `ehExpBitReverseX_wellTyped` / `ehExpBitReverseY_wellTyped` / `ehTwoRegIQFTmid_wellTyped` — the
      three post-oracle stages are well-typed on the full register.
    • `ehPeriodFindingCircuitBR_wellTyped` — the whole circuit is a well-typed `BaseUCom`.
    • `ehPostOracle_xWindow_eq_bitReverse` / `_yWindow_eq_bitReverse` — the per-subregister endianness
      bridge: the oracle output's `x` (resp. `y`) window reads (MSB-first) as `bitReverseVal nx x`
      (resp. `bitReverseVal ny y`).
    • `ehPostBitReverse_state` — the two bit-reversal stages rewrite the exponent windows to RAW `|x⟩⊗|y⟩`.
    • `ehPeriodFindingCircuitBR_postIQFT_basis_state_sum` — on the `(x,y)`-seed basis input, the full
      welded circuit yields the two-register Fourier double sum `∑_{j,k} (IQFT_matrix nx j⟨x⟩ ·
      IQFT_matrix ny k⟨y⟩) • (post-oracle data, exponent windows overwritten to j,k)`.
    • `ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum` — the same, on the uniform `(x,y,s)` exponent
      superposition (by linearity from the basis theorem).

  Reuses `selectTruncEHModexpOf_{wellTyped,x_preserved,y_preserved}`, `twoRegQFT`, the shift/id-embed
  well-typedness lemmas, and the one-register endianness machinery (`matchesExpB`, `expBit_eq_testBit`).
  The raw two-register `(j,k)` Born marginal of this state lives in `EHTwoRegBornMarginal.lean`.  No
  `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.SelectTruncEHModexpSplit
import FormalRV.Shor.CFS.EHTwoRegIQFT
import FormalRV.Shor.CFS.CoherentMaskedQPEFixed
import FormalRV.Shor.PostQFT.PostQFTCompletion

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (bitReverseVal bitReverseVal_lt funbool_to_nat funbool_to_nat_lt basis_vector
  kron_vec)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps bit_reversal_swaps_well_typed
  wellTyped_map_qubits_shift QState QState.cast kron_vec_assoc IQFT_matrix)
open FormalRV.QFT.TwoRegisterQFT (twoRegQFT twoRegQFT_wellTyped wellTyped_map_qubits_id_embed
  uc_eval_map_qubits_shift_kron_vec)
open FormalRV.QFT.BitReverseAdapter (bit_reversal_adapter_two_block_contig)
open scoped BigOperators

/-! ## §1. The three post-oracle stages: two bit reversals and the two-register IQFT. -/

/-- Bit-reversal on the `x` subregister `[gidney25Dim, gidney25Dim+nx)`. -/
noncomputable def ehExpBitReverseX (accBits w bits numWin numP nx ny : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)) :=
  map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx)

/-- Bit-reversal on the `y` subregister `[gidney25Dim+nx, gidney25Dim+nx+ny)`. -/
noncomputable def ehExpBitReverseY (accBits w bits numWin numP nx ny : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)) :=
  map_qubits (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q) (bit_reversal_swaps ny)

/-- The two-register inverse-QFT `IQFT nx ⊗ IQFT ny` on the window `[gidney25Dim, gidney25Dim+nx+ny)`. -/
noncomputable def ehTwoRegIQFTmid (accBits w bits numWin numP nx ny : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)) :=
  map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny)

/-- **★ The welded two-register masked EH period-finding circuit.**  Oracle (exactly
    `Gate.toUCom (selectTruncEHModexpOf …)`) ; `x`-bit-reversal ; `y`-bit-reversal ; two-register IQFT. -/
noncomputable def ehPeriodFindingCircuitBR (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)) :=
  UCom.seq
    (UCom.seq
      (UCom.seq
        (Gate.toUCom (selectModexpDim accBits w bits numWin numP (nx + ny))
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t))
        (ehExpBitReverseX accBits w bits numWin numP nx ny))
      (ehExpBitReverseY accBits w bits numWin numP nx ny))
    (ehTwoRegIQFTmid accBits w bits numWin numP nx ny)

/-! ## §2. Well-typedness of the stages and the whole circuit. -/

theorem ehExpBitReverseX_wellTyped (accBits w bits numWin numP nx ny : Nat) (hnx : 0 < nx) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP (nx + ny))
      (ehExpBitReverseX accBits w bits numWin numP nx ny) := by
  unfold ehExpBitReverseX
  have h1 : UCom.WellTyped (gidney25Dim accBits w bits numWin numP + nx)
      (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx)) :=
    wellTyped_map_qubits_shift (bit_reversal_swaps nx) (bit_reversal_swaps_well_typed nx hnx)
  rw [show (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx)
          : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)))
        = map_qubits (fun q => q)
            (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx))
      from (map_qubits_comp (fun q => q)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx)).symm]
  exact wellTyped_map_qubits_id_embed (by simp only [selectModexpDim]; omega) _ h1

theorem ehExpBitReverseY_wellTyped (accBits w bits numWin numP nx ny : Nat) (hny : 0 < ny) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP (nx + ny))
      (ehExpBitReverseY accBits w bits numWin numP nx ny) := by
  unfold ehExpBitReverseY
  have h1 : UCom.WellTyped ((gidney25Dim accBits w bits numWin numP + nx) + ny)
      (map_qubits (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q)
        (bit_reversal_swaps ny)) :=
    wellTyped_map_qubits_shift (bit_reversal_swaps ny) (bit_reversal_swaps_well_typed ny hny)
  rw [show (map_qubits (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q)
            (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)))
        = map_qubits (fun q => q)
            (map_qubits (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q)
              (bit_reversal_swaps ny))
      from (map_qubits_comp (fun q => q)
        (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q) (bit_reversal_swaps ny)).symm]
  exact wellTyped_map_qubits_id_embed (by simp only [selectModexpDim]; omega) _ h1

theorem ehTwoRegIQFTmid_wellTyped (accBits w bits numWin numP nx ny : Nat) (hnx : 0 < nx)
    (hny : 0 < ny) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP (nx + ny))
      (ehTwoRegIQFTmid accBits w bits numWin numP nx ny) := by
  unfold ehTwoRegIQFTmid
  have h1 : UCom.WellTyped (gidney25Dim accBits w bits numWin numP + (nx + ny))
      (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny)) :=
    wellTyped_map_qubits_shift (twoRegQFT nx ny) (twoRegQFT_wellTyped nx ny hnx hny)
  rw [show (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny)
          : FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)))
        = map_qubits (fun q => q)
            (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny))
      from (map_qubits_comp (fun q => q)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny)).symm]
  exact wellTyped_map_qubits_id_embed (by simp only [selectModexpDim]; omega) _ h1

/-- **★ The welded two-register period-finding circuit is a well-typed `BaseUCom`.** -/
theorem ehPeriodFindingCircuitBR_wellTyped (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP (nx + ny))
      (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t) := by
  unfold ehPeriodFindingCircuitBR
  refine UCom.WellTyped.seq (UCom.WellTyped.seq (UCom.WellTyped.seq ?_ ?_) ?_) ?_
  · exact wellTyped_toUCom_of_Gate_WellTyped _ _
      (selectTruncEHModexpOf_wellTyped P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t)
  · exact ehExpBitReverseX_wellTyped accBits w bits numWin numP nx ny hnx
  · exact ehExpBitReverseY_wellTyped accBits w bits numWin numP nx ny hny
  · exact ehTwoRegIQFTmid_wellTyped accBits w bits numWin numP nx ny hnx hny

/-! ## §3. Per-subregister endianness bridge (post-oracle window values). -/

/-- **★ `x`-WINDOW ENDIANNESS.**  The oracle output's `x` subregister — as the inverse-QFT reads it
    (`funbool_to_nat nx`, MSB-first) — holds `bitReverseVal nx x` (the little-endian arithmetic value
    `x = decodeExp`, bit-reversed).  Mirror of `postOracle_window_eq_bitReverse` with `_x_preserved`. -/
theorem ehPostOracle_xWindow_eq_bitReverse (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    funbool_to_nat nx (fun j =>
        Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
          (gidney25Dim accBits w bits numWin numP + j))
      = bitReverseVal nx x := by
  have hdec := selectTruncEHModexpOf_x_preserved P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t x y s hx hy
  have hmatch : matchesExpB (gidney25Dim accBits w bits numWin numP) x
      (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)) nx = true :=
    (matchesExpB_iff_decode (gidney25Dim accBits w bits numWin numP) _ nx x).mpr
      (by rw [hdec, Nat.mod_eq_of_lt hx])
  have hbit := matchesExpB_bit (gidney25Dim accBits w bits numWin numP) x _ nx hmatch
  unfold bitReverseVal
  apply funbool_to_nat_congr
  intro j hj
  rw [hbit j hj, expBit_eq_testBit]

/-- **★ `y`-WINDOW ENDIANNESS.**  The oracle output's `y` subregister (window base `gidney25Dim+nx`,
    read MSB-first) holds `bitReverseVal ny y`.  Mirror with `_y_preserved`. -/
theorem ehPostOracle_yWindow_eq_bitReverse (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    funbool_to_nat ny (fun j =>
        Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
          ((gidney25Dim accBits w bits numWin numP + nx) + j))
      = bitReverseVal ny y := by
  have hdec := selectTruncEHModexpOf_y_preserved P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t x y s hx hy
  have hmatch : matchesExpB (gidney25Dim accBits w bits numWin numP + nx) y
      (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)) ny = true :=
    (matchesExpB_iff_decode (gidney25Dim accBits w bits numWin numP + nx) _ ny y).mpr
      (by rw [hdec, Nat.mod_eq_of_lt hy])
  have hbit := matchesExpB_bit (gidney25Dim accBits w bits numWin numP + nx) y _ ny hmatch
  unfold bitReverseVal
  apply funbool_to_nat_congr
  intro j hj
  rw [hbit j hj, expBit_eq_testBit]

/-! ## §4. The two-block bit-reversal action (raw-value recovery on the middle x/y window). -/

/-- **★★ TWO-BLOCK BIT-REVERSAL ACTION.**  Applying the `x`-reversal then the `y`-reversal (shifted past
    a `data`-prefix `left` of width `pre`, scratch `data`(`dw`)) to a state whose two adjacent windows
    hold `|bitReverseVal nx x⟩ ⊗ |bitReverseVal ny y⟩` recovers the RAW values `|x⟩ ⊗ |y⟩`, leaving the
    prefix and scratch untouched.  Reuses `bit_reversal_adapter_two_block_contig` (the leading two-block
    adapter), shifted over `left` via `uc_eval_map_qubits_shift_kron_vec` (twice). -/
theorem ehBitReverse_two_block_action (pre nx ny dw x y : Nat)
    (hnx : 0 < nx) (hny : 0 < ny) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (left : Matrix (Fin (2 ^ pre)) (Fin 1) ℂ) (data : Matrix (Fin (2 ^ dw)) (Fin 1) ℂ) :
    uc_eval (map_qubits (fun q => (pre + nx) + q) (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom (pre + (nx + (ny + dw))))
        * (uc_eval (map_qubits (fun q => pre + q) (bit_reversal_swaps nx)
              : FormalRV.Framework.BaseUCom (pre + (nx + (ny + dw))))
            * kron_vec left (kron_vec (basis_vector (2 ^ nx) (bitReverseVal nx x))
                (kron_vec (basis_vector (2 ^ ny) (bitReverseVal ny y)) data)))
      = kron_vec left (kron_vec (basis_vector (2 ^ nx) x)
          (kron_vec (basis_vector (2 ^ ny) y) data)) := by
  have hXwt : UCom.WellTyped (nx + (ny + dw))
      (map_qubits (fun q => q) (bit_reversal_swaps nx)
        : FormalRV.Framework.BaseUCom (nx + (ny + dw))) :=
    @wellTyped_map_qubits_id_embed nx (nx + (ny + dw)) (by omega) (bit_reversal_swaps nx)
      (bit_reversal_swaps_well_typed nx hnx)
  have hYwt : UCom.WellTyped (nx + (ny + dw))
      (map_qubits (fun q => nx + q)
        (map_qubits (fun q => q) (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom (ny + dw))
        : FormalRV.Framework.BaseUCom (nx + (ny + dw))) :=
    wellTyped_map_qubits_shift
      (map_qubits (fun q => q) (bit_reversal_swaps ny)
        : FormalRV.Framework.BaseUCom (ny + dw))
      (@wellTyped_map_qubits_id_embed ny (ny + dw) (by omega) (bit_reversal_swaps ny)
        (bit_reversal_swaps_well_typed ny hny))
  have hX : (map_qubits (fun q => pre + q) (bit_reversal_swaps nx)
          : FormalRV.Framework.BaseUCom (pre + (nx + (ny + dw))))
      = map_qubits (fun q => pre + q)
          (map_qubits (fun q => q) (bit_reversal_swaps nx)
            : FormalRV.Framework.BaseUCom (nx + (ny + dw))) :=
    (map_qubits_comp (fun q => pre + q) (fun q => q) (bit_reversal_swaps nx)).symm
  have hY : (map_qubits (fun q => (pre + nx) + q) (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom (pre + (nx + (ny + dw))))
      = map_qubits (fun q => pre + q)
          (map_qubits (fun q => nx + q)
            (map_qubits (fun q => q) (bit_reversal_swaps ny)
              : FormalRV.Framework.BaseUCom (ny + dw))
            : FormalRV.Framework.BaseUCom (nx + (ny + dw))) := by
    rw [map_qubits_comp (fun q => pre + q) (fun q => nx + q)
          (map_qubits (fun q => q) (bit_reversal_swaps ny)
            : FormalRV.Framework.BaseUCom (ny + dw)),
        map_qubits_comp (fun q => pre + (nx + q)) (fun q => q) (bit_reversal_swaps ny)]
    congr 1
    funext q; omega
  rw [hX, hY,
      uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => q) (bit_reversal_swaps nx)
          : FormalRV.Framework.BaseUCom (nx + (ny + dw)))
        hXwt left (kron_vec (basis_vector (2 ^ nx) (bitReverseVal nx x))
          (kron_vec (basis_vector (2 ^ ny) (bitReverseVal ny y)) data)),
      uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => nx + q)
          (map_qubits (fun q => q) (bit_reversal_swaps ny)
            : FormalRV.Framework.BaseUCom (ny + dw))
          : FormalRV.Framework.BaseUCom (nx + (ny + dw)))
        hYwt left _]
  congr 1
  exact bit_reversal_adapter_two_block_contig nx ny dw x y hnx hny hx hy data

/-! ## §5. The actual post-oracle split into the bit-reversal tensor shape. -/

/-- Structural 4-way `f_to_vec` split of a `pre ; nx ; ny ; dw` layout. -/
theorem fToVec_split4 (pre nx ny dw : Nat) (f : Nat → Bool) :
    f_to_vec (pre + (nx + (ny + dw))) f
      = kron_vec (f_to_vec pre f)
          (kron_vec (f_to_vec nx (fun j => f (pre + j)))
            (kron_vec (f_to_vec ny (fun j => f (pre + (nx + j))))
              (f_to_vec dw (fun j => f (pre + (nx + (ny + j))))))) := by
  rw [f_to_vec_kron_split pre (nx + (ny + dw)) f,
      f_to_vec_kron_split nx (ny + dw) (fun j => f (pre + j)),
      f_to_vec_kron_split ny dw (fun j => f (pre + (nx + j)))]

/-- **★★ ACTUAL POST-ORACLE SPLIT.**  The concrete oracle output `f_to_vec (selectTruncEHModexpOf …
    seedInput)`, at the `data(gidney25Dim) ; x(nx) ; y(ny) ; scratch(nx+ny)` layout, splits as the
    tensor whose two exponent windows hold `|bitReverseVal nx x⟩` and `|bitReverseVal ny y⟩` — exactly
    the input `ehBitReverse_two_block_action` consumes.  Consumes `fToVec_split4` (`= f_to_vec_kron_split`
    ×3) and the two endianness observations `ehPostOracle_{x,y}Window_eq_bitReverse`. -/
theorem ehPostOracle_split (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    f_to_vec (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny))))
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))
      = kron_vec
          (f_to_vec (gidney25Dim accBits w bits numWin numP)
            (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)))
          (kron_vec (basis_vector (2 ^ nx) (bitReverseVal nx x))
            (kron_vec (basis_vector (2 ^ ny) (bitReverseVal ny y))
              (f_to_vec (nx + ny) (fun j =>
                Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
                  (gidney25Dim accBits w bits numWin numP + (nx + (ny + j))))))) := by
  set out := Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s) with hout
  rw [fToVec_split4 (gidney25Dim accBits w bits numWin numP) nx ny (nx + ny) out]
  have hxb : f_to_vec nx (fun j => out (gidney25Dim accBits w bits numWin numP + j))
      = basis_vector (2 ^ nx) (bitReverseVal nx x) := by
    show basis_vector (2 ^ nx)
        (funbool_to_nat nx (fun j => out (gidney25Dim accBits w bits numWin numP + j))) = _
    rw [hout, ehPostOracle_xWindow_eq_bitReverse P ainvssOf numP w bits numWin g N nx ny d M accBits t
          hnumP hw hbits haccBits h2t x y s hx hy]
  have hyb : f_to_vec ny (fun j => out (gidney25Dim accBits w bits numWin numP + (nx + j)))
      = basis_vector (2 ^ ny) (bitReverseVal ny y) := by
    show basis_vector (2 ^ ny)
        (funbool_to_nat ny (fun j => out (gidney25Dim accBits w bits numWin numP + (nx + j)))) = _
    rw [show (fun j => out (gidney25Dim accBits w bits numWin numP + (nx + j)))
          = (fun j => out ((gidney25Dim accBits w bits numWin numP + nx) + j)) from by
        funext j; rw [Nat.add_assoc],
      hout, ehPostOracle_yWindow_eq_bitReverse P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x y s hx hy]
  rw [hxb, hyb]

#verify_clean ehExpBitReverseX_wellTyped
#verify_clean ehExpBitReverseY_wellTyped
#verify_clean ehTwoRegIQFTmid_wellTyped
#verify_clean ehPeriodFindingCircuitBR_wellTyped
#verify_clean ehPostOracle_xWindow_eq_bitReverse
#verify_clean ehPostOracle_yWindow_eq_bitReverse
/-- **★★★ POST-BIT-REVERSAL BASIS.**  Applying the two circuit bit-reversal stages (`x`- then
    `y`-reversal, the unfolded `ehExpBitReverseX`/`ehExpBitReverseY` at the split dimension) to the
    ACTUAL oracle output rewrites the two exponent windows from `|bitReverseVal nx x⟩ ⊗ |bitReverseVal
    ny y⟩` to the RAW `|x⟩ ⊗ |y⟩`, leaving the Gidney data and guard scratch untouched.  Composes the
    real post-oracle split (`ehPostOracle_split`, consuming the endianness observations) with
    `ehBitReverse_two_block_action`.  This is the "IQFT input values are raw x,y" theorem. -/
theorem ehPostBitReverse_state (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    uc_eval (map_qubits (fun q => (gidney25Dim accBits w bits numWin numP + nx) + q)
          (bit_reversal_swaps ny)
          : FormalRV.Framework.BaseUCom
              (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny)))))
        * (uc_eval (map_qubits (fun q => gidney25Dim accBits w bits numWin numP + q)
              (bit_reversal_swaps nx)
              : FormalRV.Framework.BaseUCom
                  (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny)))))
            * f_to_vec (gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny))))
                (Gate.applyNat
                  (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)))
      = kron_vec
          (f_to_vec (gidney25Dim accBits w bits numWin numP)
            (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
              (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)))
          (kron_vec (basis_vector (2 ^ nx) x)
            (kron_vec (basis_vector (2 ^ ny) y)
              (f_to_vec (nx + ny) (fun j =>
                Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
                  (gidney25Dim accBits w bits numWin numP + (nx + (ny + j))))))) := by
  rw [ehPostOracle_split P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x y s hx hy]
  exact ehBitReverse_two_block_action (gidney25Dim accBits w bits numWin numP) nx ny (nx + ny) x y
    hnx hny hx hy _ _

/-! ## §6. Dimension/association bridges for composing onto `uc_eval (ehPeriodFindingCircuitBR …)`. -/

/-- The circuit dimension `selectModexpDim … (nx+ny) = gidney25Dim + 2·(nx+ny)` in the GROUPED
    association `gidney25Dim + ((nx+ny) + (nx+ny))` that `EHTwoRegIQFT.ehTwoRegIQFT_expand` uses
    (`pre = gidney25Dim`, `anc = nx+ny`).  Purely `Nat`; `omega`. -/
theorem ehSelectModexpDim_grouped (accBits w bits numWin numP nx ny : Nat) :
    selectModexpDim accBits w bits numWin numP (nx + ny)
      = gidney25Dim accBits w bits numWin numP + ((nx + ny) + (nx + ny)) := by
  simp only [selectModexpDim]; omega

/-- The same circuit dimension in the SPLIT-4 association `gidney25Dim + (nx + (ny + (nx+ny)))` that
    `ehPostOracle_split` / `ehPostBitReverse_state` produce.  Purely `Nat`; `omega`. -/
theorem ehSelectModexpDim_split (accBits w bits numWin numP nx ny : Nat) :
    selectModexpDim accBits w bits numWin numP (nx + ny)
      = gidney25Dim accBits w bits numWin numP + (nx + (ny + (nx + ny))) := by
  simp only [selectModexpDim]; omega

#verify_clean ehBitReverse_two_block_action
#verify_clean fToVec_split4
#verify_clean ehPostOracle_split
#verify_clean ehPostBitReverse_state
/-- **`kron_vec` commutes with `QState.cast` on the right factor.**  Since `2^a = 2^b ⟹ a = b`
    (`Nat.pow_right_injective`), the cast is between equal dimensions and the commutation is definitional
    after substitution.  Small, distinct from `kron_vec_assoc` (which is reused, not reproved). -/
theorem kron_vec_cast_right {pre a b : Nat} (h : (2 : Nat) ^ a = 2 ^ b)
    (left : Matrix (Fin (2 ^ pre)) (Fin 1) ℂ) (w : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) :
    kron_vec left (QState.cast h w)
      = QState.cast (show (2 : Nat) ^ (pre + a) = 2 ^ (pre + b)
          by rw [Nat.pow_right_injective (le_refl 2) h]) (kron_vec left w) := by
  have hab : a = b := Nat.pow_right_injective (le_refl 2) h
  subst hab
  rfl

/-- **★ ASSOCIATIVITY/CAST BRIDGE.**  The right-nested post-bit-reversal tensor
    `left ⊗ (u ⊗ (v ⊗ data))` equals the grouped input `left ⊗ ((u ⊗ v) ⊗ data)` reindexed by
    `QState.cast` — exactly what `ehTwoRegIQFT_expand` consumes.  Reuses `kron_vec_assoc`
    (`PostQFTCompletion`, imported) + `kron_vec_cast_right`; no re-proof of the index arithmetic. -/
theorem ehKron_regroup {pre a b c : Nat}
    (left : Matrix (Fin (2 ^ pre)) (Fin 1) ℂ) (u : Matrix (Fin (2 ^ a)) (Fin 1) ℂ)
    (v : Matrix (Fin (2 ^ b)) (Fin 1) ℂ) (data : Matrix (Fin (2 ^ c)) (Fin 1) ℂ) :
    kron_vec left (kron_vec u (kron_vec v data))
      = QState.cast (show (2 : Nat) ^ (pre + ((a + b) + c)) = 2 ^ (pre + (a + (b + c)))
          by rw [Nat.add_assoc])
          (kron_vec left (kron_vec (kron_vec u v) data)) := by
  rw [← kron_vec_assoc u v data, kron_vec_cast_right]

/-- A `Matrix`-level dimension reindex, definitionally equal to `QState.cast` but with the concrete
    `Matrix` type so `SMul`/`AddCommMonoid`/`HMul` instances resolve (the `QState` `def` is opaque to
    instance synthesis).  Used to thread the `ehKron_regroup` cast through `•`/`∑`/`uc_eval`. -/
def matReindex {a b : Nat} (h : a = b) (v : Matrix (Fin a) (Fin 1) ℂ) : Matrix (Fin b) (Fin 1) ℂ :=
  fun i _ => v (Fin.cast h.symm i) 0

theorem qstate_cast_eq_matReindex {a b : Nat} (h : a = b) (v : Matrix (Fin a) (Fin 1) ℂ) :
    QState.cast h v = matReindex h v := rfl

theorem matReindex_smul {a b : Nat} (h : a = b) (c : ℂ) (v : Matrix (Fin a) (Fin 1) ℂ) :
    matReindex h (c • v) = c • matReindex h v := by
  subst h; rfl

theorem matReindex_sum {a b : Nat} (h : a = b) {ι : Type} [Fintype ι]
    (f : ι → Matrix (Fin a) (Fin 1) ℂ) :
    matReindex h (∑ i, f i) = ∑ i, matReindex h (f i) := by
  subst h; funext i col; simp only [matReindex, Matrix.sum_apply]

theorem uc_eval_matReindex {d1 d2 : Nat} (hd : d1 = d2) (c : BaseUCom d2)
    (v : Matrix (Fin (2 ^ d2)) (Fin 1) ℂ) :
    uc_eval (hd ▸ c) * matReindex (show (2:Nat) ^ d2 = 2 ^ d1 by rw [hd]) v
      = matReindex (show (2:Nat) ^ d2 = 2 ^ d1 by rw [hd]) (uc_eval c * v) := by
  subst hd; rfl

/-- `f_to_vec` at two equal-but-distinct dimension expressions, bridged by `matReindex`. -/
theorem fToVec_matReindex {d1 d2 : Nat} (hd : d1 = d2) (f : Nat → Bool) :
    f_to_vec d1 f
      = matReindex (show (2:Nat) ^ d2 = 2 ^ d1 by rw [hd]) (f_to_vec d2 f) := by
  subst hd; rfl

/-- `uc_eval` of a shifted `map_qubits` circuit commutes with a `matReindex` dimension recast.  Because
    `map_qubits`' output dim is a free type-level annotation (the AST is dim-independent), the SAME
    syntactic `map_qubits g c` term serves at both `d1` and `d2`, so no transport (`▸`) is needed on the
    circuit — only the surrounding vector/dimension is recast.  This is the reusable version of
    `uc_eval_matReindex` that keeps the `map_qubits` form on both sides so `rw` matches the actual
    circuit stages. -/
theorem ucShift_matReindex {dimIn d1 d2 : Nat} (hd : d1 = d2) (g : Nat → Nat)
    (c : FormalRV.Framework.BaseUCom dimIn) (v : Matrix (Fin (2 ^ d2)) (Fin 1) ℂ) :
    uc_eval (map_qubits g c : FormalRV.Framework.BaseUCom d1)
        * matReindex (show (2:Nat) ^ d2 = 2 ^ d1 by rw [hd]) v
      = matReindex (show (2:Nat) ^ d2 = 2 ^ d1 by rw [hd])
          (uc_eval (map_qubits g c : FormalRV.Framework.BaseUCom d2) * v) := by
  subst hd; rfl

/-- Two nested `matReindex` recasts compose into one. -/
theorem matReindex_matReindex {a b c : Nat} (h1 : a = b) (h2 : b = c)
    (v : Matrix (Fin a) (Fin 1) ℂ) :
    matReindex h2 (matReindex h1 v) = matReindex (h1.trans h2) v := by
  subst h1; subst h2; rfl

/-- **★★★ POST-IQFT BASIS STATE-SUM ON THE WELDED CIRCUIT.**  `uc_eval` of the ACTUAL welded circuit
    `ehPeriodFindingCircuitBR` on the `(x,y)`-seed basis input is the double Fourier superposition with
    the PRODUCT kernel `IQFT_matrix nx j⟨x⟩ · IQFT_matrix ny k⟨y⟩`, over outcomes `(j,k)`, on the actual
    post-oracle data with the two exponent windows set to `j,k`.  Composes `selectTruncEHModexpOf_uc_eval`
    (oracle), `ehPostBitReverse_state` (bit-reversals → raw x,y), `ehKron_regroup` (right-nested→grouped),
    `ehTwoRegIQFT_expand` (two-register IQFT), threaded across the three dimension associations with the
    `matReindex` cast lemmas.  LHS is literally `uc_eval (ehPeriodFindingCircuitBR …) * input`. -/
theorem ehPeriodFindingCircuitBR_postIQFT_basis_state_sum (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) :
    uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        * f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
      = ∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny),
          (IQFT_matrix nx j ⟨x, hx⟩ * IQFT_matrix ny k ⟨y, hy⟩) •
            matReindex (show (2:Nat) ^ (gidney25Dim accBits w bits numWin numP + ((nx + ny) + (nx + ny)))
                = 2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny))
                by rw [ehSelectModexpDim_grouped])
              (kron_vec (f_to_vec (gidney25Dim accBits w bits numWin numP)
                  (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)))
                (kron_vec (kron_vec (basis_vector (2 ^ nx) j.val) (basis_vector (2 ^ ny) k.val))
                  (f_to_vec (nx + ny) (fun i =>
                    Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
                      (gidney25Dim accBits w bits numWin numP + (nx + (ny + i))))))) := by
  unfold ehPeriodFindingCircuitBR ehExpBitReverseX ehExpBitReverseY ehTwoRegIQFTmid
  simp only [uc_eval_seq, Matrix.mul_assoc,
    selectTruncEHModexpOf_uc_eval P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t]
  rw [fToVec_matReindex (ehSelectModexpDim_split accBits w bits numWin numP nx ny)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))]
  rw [ucShift_matReindex (ehSelectModexpDim_split accBits w bits numWin numP nx ny)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (bit_reversal_swaps nx)]
  rw [ucShift_matReindex (ehSelectModexpDim_split accBits w bits numWin numP nx ny)
        (fun q => gidney25Dim accBits w bits numWin numP + nx + q) (bit_reversal_swaps ny)]
  rw [ehPostBitReverse_state P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hnx hny x y s hx hy]
  rw [ehKron_regroup (f_to_vec (gidney25Dim accBits w bits numWin numP)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)))
        (basis_vector (2 ^ nx) x) (basis_vector (2 ^ ny) y)
        (f_to_vec (nx + ny) (fun j =>
          Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
            (gidney25Dim accBits w bits numWin numP + (nx + (ny + j))))),
      qstate_cast_eq_matReindex, matReindex_matReindex]
  rw [ucShift_matReindex (ehSelectModexpDim_grouped accBits w bits numWin numP nx ny)
        (fun q => gidney25Dim accBits w bits numWin numP + q) (twoRegQFT nx ny)]
  rw [ehTwoRegIQFT_expand (gidney25Dim accBits w bits numWin numP) nx ny (nx + ny) x y
        hnx hny hx hy]
  simp only [matReindex_sum, matReindex_smul]

/-- **★★★ UNIFORM `(x,y,s)` POST-IQFT STATE-SUM ON THE WELDED CIRCUIT.**  By linearity of `uc_eval …`
    (matrix–vector multiplication distributes over `∑` and `•`), the full welded circuit applied to the
    two-register exponent superposition — general per-exponent amplitude `amp (x + 2^nx·y)`, uniform
    `1/√W` mask-seed superposition over `s < W` — equals the `x,y,s`-sum of the per-basis two-register
    Fourier double sums delivered by `ehPeriodFindingCircuitBR_postIQFT_basis_state_sum`.  Pure
    `Matrix.mul_sum` / `Matrix.mul_smul` linearity + the basis theorem, the
    `selectTruncModexpOf_allE_state_sum` template lifted to two exponent registers.  LHS is literally
    `uc_eval (ehPeriodFindingCircuitBR …) * (superposition)`; the `x`/`y` registers range over
    `Fin (2^nx)` / `Fin (2^ny)` so the product IQFT kernel `IQFT_matrix nx j x · IQFT_matrix ny k y`
    reads its `Fin` frequencies directly.  NO Born probability, NO fibre identification, NO masking. -/
theorem ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum (P : Nat → Nat)
    (ainvssOf : Nat → Nat → Nat → Nat) (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hnx : 0 < nx) (hny : 0 < ny) (amp : Nat → ℂ) (W : Nat) :
    uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
            (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                    (x.val + 2 ^ nx * y.val) s))
      = ∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
          (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
            • (∑ j : Fin (2 ^ nx), ∑ k : Fin (2 ^ ny),
                (IQFT_matrix nx j x * IQFT_matrix ny k y) •
                  matReindex (show (2:Nat) ^ (gidney25Dim accBits w bits numWin numP + ((nx + ny) + (nx + ny)))
                      = 2 ^ (selectModexpDim accBits w bits numWin numP (nx + ny))
                      by rw [ehSelectModexpDim_grouped])
                    (kron_vec (f_to_vec (gidney25Dim accBits w bits numWin numP)
                        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                          (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                            (x.val + 2 ^ nx * y.val) s)))
                      (kron_vec (kron_vec (basis_vector (2 ^ nx) j.val) (basis_vector (2 ^ ny) k.val))
                        (f_to_vec (nx + ny) (fun i =>
                          Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                            (selectTruncSeedInput accBits w bits numWin numP (nx + ny)
                              (x.val + 2 ^ nx * y.val) s)
                            (gidney25Dim accBits w bits numWin numP + (nx + (ny + i)))))))) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul,
      ehPeriodFindingCircuitBR_postIQFT_basis_state_sum P ainvssOf numP w bits numWin g N nx ny d M
        accBits t hnumP hw hbits haccBits h2t hnx hny x.val y.val s x.isLt y.isLt]

#verify_clean ehSelectModexpDim_grouped
#verify_clean ehSelectModexpDim_split
#verify_clean kron_vec_cast_right
#verify_clean ehKron_regroup
#verify_clean qstate_cast_eq_matReindex
#verify_clean matReindex_smul
#verify_clean matReindex_sum
#verify_clean uc_eval_matReindex
#verify_clean fToVec_matReindex
#verify_clean ucShift_matReindex
#verify_clean matReindex_matReindex
#verify_clean ehPeriodFindingCircuitBR_postIQFT_basis_state_sum
#verify_clean ehPeriodFindingCircuitBR_postIQFT_uniform_state_sum

end FormalRV.CFS
