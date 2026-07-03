/-
  FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced — the combined-address REDUCED lookup-add pass:
  the paper-faithful GE2021 table layer (mod-N-canonicalized offsets, NO divider).

  GE2021 performs windowed modular multiplication as LOOKUP ADDITIONS whose classically precomputed
  table entries are canonicalized into `[0, N)` (main.tex l.667-670), with the exponent qubits as
  lookup ADDRESS bits (l.581-582, l.1015) and the accumulator in the coset representation (l.540) —
  approximate lookup-add arithmetic, NOT exact `%N` via a divider.  This file supplies that table layer
  on the ACTUAL combined-address syntactic pass:

  ★ `expTableModN` — the mod-N-REDUCED two-level table (`expTable … % N`, every offset `< N`).
  ★ `ehWindowPassReduced` — the ACTUAL syntactic gate: `expWindowPassOf` (the same combined-address
    pass whose steps CX-copy the multiplicand window into the LOW lookup-address wires and the EXPONENT
    window FROM THE REGISTER into the HIGH address wires) instantiated with `expTableModN` — and NO
    `divModNAt`.  Canonical offsets, dividerless: the paper's lookup-add layer.
  ★ Row/branch equivalence to the FIXED-BRANCH reduced lookup circuit: at the branch address
    `window wM y j + 2^wM · window wE e k`, the reduced row equals the fixed-branch table constant
    `tableValue (g_k^(window wE e k) % N) N wM j (window wM y j)` (`expTableModN_row`,
    `expTableModN_branch_row`), so the pass's total branch addend equals EXACTLY
    `runningSum (cosetWindowConst (g_k^(window wE e k) % N) N wM y) numWin`
    (`expTableModN_branch_sum`) — the PRECISE accumulated-sum object of the fixed-branch reduced
    circuit (`ReducedLookupCosetShift.reducedWindowedMul_cosetInput`) and of the coset off-bad engines
    (`CosetFoldWindowed.cosetState_windowedMul_embed_off`,
    `SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState`), with the branch residue
    `≡ (g_k^(window wE e k) % N)·y (mod N)` (`expTableModN_branch_sum_residue`).

  ★ GATE-ACTION THEOREMS (via the generic-ROW fold `expStepInvRow_step`/`expStepInvRow_fold_acc` —
    the `expStepInvT_step` machinery of WindowedExpInPlaceQ generalized IN PLACE to arbitrary row
    values, no replayed fold proof): `ehWindowPassReduced_decode_branch_sum` — `Gate.applyNat` of the
    actual gate on the clean windowed input leaves the accumulator decoding EXACTLY to the branch sum
    (no `% 2^bits`, sizing `numWin·N ≤ 2^bits`); and `ehWindowPassReduced_decode_branch_sum_acc` —
    from accumulator value `acc₀`, decode = `acc₀ + S`: on band values the gate REALIZES the
    window-SHIFT map `acc₀ ↦ acc₀ + S`, the exact map the coset off-bad engines consume.

  ★ STATE-LEVEL one-pass coset off-bad — LANDED (`ehWindowPassReduced_roundTrip` +
    `ehWindowPassReduced_onePass_coset_offBad`): the genuine `uc_eval (Gate.toUCom … (ehWindowPassReduced
    …))` on the coset-band input agrees off an explicit bad set with `cosetState … ((1+S)%N)`, mass
    `≤ numWin/2^cm` on both sides (Born algebra transported from `accMapState_shift_offBad_cosetState`
    through the injective `bandEmbed`; the wrap bad set is intact — the sizing budget only holds the
    shifted window).

  ★ CONTROL-INDEPENDENT bad set — LANDED (`ehWindowPassReduced_onePass_coset_offBad_univ`): the off-bad
    theorem now uses the NAMED, S-independent universal set
    `(accTopWrapBad bits N cm numWin).image bandEmbed` (from
    `SelectedCosetAccumulatorBridge.accMapState_shift_offBad_cosetState_univ`), the shape a post-QFT
    `DataRelabelAgreeOff` requires (one bad set for all branch shifts).

  ★ CONTROLLED ACTION BY LINEARITY — LANDED (`ehWindowPassReduced_on_expSuper`): the gate does NOT take
    `e` (it is uniformly quantified — `e` enters ONLY the input's exponent register, which the gate reads
    coherently).  So `uc_eval (Gate.toUCom …)` on the EXPONENT SUPERPOSITION
    `∑_e c_e·|cosetBand(e)⟩` distributes over `e` by pure `Matrix.mul_sum` — the controlled read with NO
    new gate.  ENABLER (`expMulInputAccOf_e_indep_below`): the data factor is `e`-independent below
    `eBase`, so the exponent factors as a clean kron factor.

  ★ FACTORIZATION + SWAP + REINDEX BRIDGE — LANDED (Deliverable A, all `#verify_clean`):
    · `cosetBandState_eq_kron` — cosetBandState `= kron_vec (dataBand) (|e⟩)` (via `f_to_vec_footprint_kron`
      at `eBase` + `kron_sum_left`): the exponent register IS a clean kron factor.
    · `cosetBandSwap` — the kron-SWAP `Equiv.Perm` (digit swap `d·2^ctrlBits + x ↦ x·2^eBase + d`,
      involutive via `digitSwapFun_involutive`) bringing the exponent from the LOW/right factor to the
      HIGH/control slot.
    · `permState_cosetBandSwap_kron_apply` — the reindex bridge: `permState cosetBandSwap (kron_vec A B)`
      reads at the `jointIdx`-style index `x·2^eBase + d` as `A(d)·B(x)` (control `x` HIGH, data `d` LOW —
      the `DataRelabelAgreeOff` convention).

  ⚠ HONEST SCOPE / the remaining steps to assemble the literal `DataRelabelAgreeOff` (concrete, enumerated):
    (i) the EXPONENT COLLAPSE — `|e⟩(x) = 1` iff `x = bitReverseVal ctrlBits e`, so
        `∑_e c_e·|e⟩(x)·A_e(y)` collapses (`Finset.sum_eq_single` + `bitReverseVal_involutive`) to
        `c_{bitRev x}·A_{bitRev x}(y)`;
    (ii) the DATA-LEVEL off-bad `A_e(y) = idealA_e(y)` off `dataBadY` — a further accumulator kron-split of
        `dataBand` relating `dataBadY := dataEnc(accTopWrapBad)` to the full-footprint `bandEmbed` image of
        `ehWindowPassReduced_onePass_coset_offBad_univ`;
    (iii) the `jointIdx` `full/m = 2^expTopIdx / 2^ctrlBits = 2^eBase` cast (`Nat.pow_div`).
    Then the fold over exponent windows `k`.  No shadow states, no selected representative, no
    `IsCosetRep`-as-state-equality anywhere.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Arithmetic.Windowed.WindowedExpWellTyped
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Proof.CosetFoldWindowed
import FormalRV.Shor.SelectedCosetAccumulatorBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expWindowPassOf expTable expTable_row expMulInputOf
  expMulInputOf_low expStepInv_init expStepInvRow_fold_acc decodeAccOf ExpStepInv
  expMulInputAccOf expStepInv_init_acc cuccaroAdder_augendIdx_inj writeReg_frame writeReg_at
  expTopIdx expWindowPassOf_cuccaro_wellTyped decodeReg_testBit expMulInputOf_ctrl
  expMulInputOf_e expMulInputOf_y eBaseDefault)
open FormalRV.Shor.WindowedArith (tableValue window window_lt address_concat)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum idealAcc)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst idealAcc_cosetWindowConst
  cosetWindowConst_lt)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (idealAcc_modEq_runningSum runningSum_lt)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState permState)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.SelectedCosetAccumulatorBridge (accMapState accMapState_shift_offBad_cosetState
  accTopWrapBad accMapState_shift_offBad_cosetState_univ)

/-- **The mod-N-REDUCED combined-address two-level table**: the raw Gidney table row, canonicalized
    into `[0, N)` (paper l.667-670).  High address bits = exponent window, low = multiplicand window. -/
def expTableModN (g_k N wM : Nat) (j addr : Nat) : Nat :=
  (g_k ^ (addr / 2 ^ wM) * (2 ^ wM) ^ j * (addr % 2 ^ wM)) % N

/-- The reduced table is the raw table mod N (definitional). -/
theorem expTableModN_eq_expTable_mod (g_k N wM j addr : Nat) :
    expTableModN g_k N wM j addr = expTable g_k wM j addr % N := rfl

/-- **Canonical offsets**: every reduced table entry is `< N` — the paper's l.667-670 invariant,
    the coset-representation precondition. -/
theorem expTableModN_lt (g_k N wM j addr : Nat) (hN : 0 < N) :
    expTableModN g_k N wM j addr < N :=
  Nat.mod_lt _ hN

/-- **Row decode at a concatenated branch address** (`address_concat` under the hood via
    `expTable_row`): the reduced row at `v + 2^wM·ek` equals the FIXED-BRANCH mod-N table constant
    `tableValue (g_k^ek % N) N wM j v`. -/
theorem expTableModN_row (g_k N wM j v ek : Nat) (hv : v < 2 ^ wM) :
    expTableModN g_k N wM j (v + 2 ^ wM * ek) = tableValue (g_k ^ ek % N) N wM j v := by
  show expTable g_k wM j (v + 2 ^ wM * ek) % N = _
  rw [expTable_row g_k wM j v ek hv]
  show (g_k ^ ek * (2 ^ wM) ^ j * v) % N = (g_k ^ ek % N * (2 ^ wM) ^ j * v) % N
  rw [mul_assoc, mul_assoc, Nat.mul_mod (g_k ^ ek) ((2 ^ wM) ^ j * v) N,
      Nat.mul_mod (g_k ^ ek % N) ((2 ^ wM) ^ j * v) N,
      Nat.mod_mod_of_dvd (g_k ^ ek) dvd_rfl]

/-- **Per-row equivalence to the fixed-branch reduced lookup circuit**: at the address the pass
    actually produces on branch `(e, y)` at mul-window `j`, the reduced row IS the fixed-branch
    circuit's window table constant `cosetWindowConst (g_k^(window wE e k) % N) N wM y j`. -/
theorem expTableModN_branch_row (g_k N wM wE j y e k : Nat) :
    expTableModN g_k N wM j (window wM y j + 2 ^ wM * window wE e k)
      = cosetWindowConst (g_k ^ window wE e k % N) N wM y j := by
  rw [expTableModN_row g_k N wM j (window wM y j) (window wE e k) (window_lt wM y j)]
  rfl

/-- **★ The actual syntactic combined-address REDUCED lookup-add pass** (dividerless): the SAME
    exponent-addressed pass `expWindowPassOf` (multiplicand window → low address wires, EXPONENT window
    from the register → high address wires) at the EH layout, with the mod-N-canonicalized table family
    `expTableModN` and NO `divModNAt`.  This is the paper's lookup-add layer as ONE fixed gate,
    independent of `e`. -/
noncomputable def ehWindowPassReduced (wE wM bits g_k N numWin k : Nat) : Gate :=
  expWindowPassOf cuccaroAdder wE wM (expTableModN g_k N wM) bits (1 + 2 * (wE + wM))
    (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin

/-- **★★ Branch-sum equivalence to the fixed-branch reduced circuit.**  The total addend the reduced
    pass deposits on branch `(e, y)` — the sum of its rows at the actually-produced branch addresses —
    is EXACTLY `runningSum (cosetWindowConst (g_k^(window wE e k) % N) N wM y) numWin`: the accumulated
    sum of the FIXED-BRANCH reduced lookup circuit (`reducedWindowedMul_cosetInput`'s endpoint) and the
    precise input object of the coset off-bad engines (`cosetState_windowedMul_embed_off`,
    `accMapState_shift_offBad_cosetState`). -/
theorem expTableModN_branch_sum (g_k N wM wE numWin y e k : Nat) :
    (∑ j ∈ Finset.range numWin,
        expTableModN g_k N wM j (window wM y j + 2 ^ wM * window wE e k))
      = runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ, ih,
          show runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) (n + 1)
              = runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) n
                + cosetWindowConst (g_k ^ window wE e k % N) N wM y n from rfl,
          expTableModN_branch_row g_k N wM wE n y e k]

/-- **Branch-sum residue**: the reduced pass's total branch addend is `≡ (g_k^(window wE e k) % N)·y
    (mod N)` — the branch target residue (`idealAcc_modEq_runningSum` + `idealAcc_cosetWindowConst`). -/
theorem expTableModN_branch_sum_residue (g_k N wM wE numWin y e k : Nat)
    (hN : 0 < N) (hy : y < (2 ^ wM) ^ numWin) :
    (∑ j ∈ Finset.range numWin,
        expTableModN g_k N wM j (window wM y j + 2 ^ wM * window wE e k)) % N
      = g_k ^ window wE e k % N * y % N := by
  rw [expTableModN_branch_sum,
      ← idealAcc_modEq_runningSum N (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin,
      idealAcc_cosetWindowConst (g_k ^ window wE e k % N) N wM numWin y hN hy]
  exact Nat.mod_mod_of_dvd _ dvd_rfl

/-- **★★ HEADLINE — the reduced pass DEPOSITS the branch sum (the gate-action theorem).**  The ACTUAL
    syntactic gate `ehWindowPassReduced` (combined-address, mod-N-canonicalized tables, NO divider), via
    `Gate.applyNat` on the clean windowed input `expMulInputOf … y e`, leaves the accumulator decoding to
    EXACTLY the reduced branch sum
    `runningSum (cosetWindowConst (g_k^(window wE e k) % N) N wM y) numWin` — the fixed-branch reduced
    circuit's accumulated-sum object, with the multiplier constant SELECTED BY THE EXPONENT WINDOW read
    from the register as quantum address bits.  No `% 2^bits` residue: each canonical row is `< N`
    (`expTableModN_lt`), so `hsize : numWin·N ≤ 2^bits` keeps the sum in range (`runningSum_lt`).
    Via the generic-ROW fold `expStepInvRow_fold_acc` (WindowedExpInPlaceQ) — no replayed fold proof.
    Combined with `cosetState_windowedMul_embed_off` / `accMapState_shift_offBad_cosetState`, this is the
    branch-value input to the one-pass coset off-bad theorem, which is DONE
    (`ehWindowPassReduced_onePass_coset_offBad` / `_univ`). -/
theorem ehWindowPassReduced_decode_branch_sum
    (wE wM bits g_k N numWin numExpWin y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hN : 0 < N) (hnw : 0 < numWin)
    (hsize : numWin * N ≤ 2 ^ bits) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (ehWindowPassReduced wE wM bits g_k N numWin k)
          (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
        (1 + 2 * (wE + wM)) bits
      = runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hclean : cuccaroAdder.ancClean
      (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e) bits (1 + 2 * (wE + wM)) := by
    show expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e (1 + 2 * (wE + wM)) = false
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  have hg0 := expStepInv_init cuccaroAdder wE wM bits numWin numExpWin y e hclean
  have hfold := expStepInvRow_fold_acc cuccaroAdder wE wM bits numWin numExpWin y e k 0
    (expTableModN g_k N wM) hwM hk _ hg0 numWin le_rfl
  have hV := hfold.2.2.2
  have hrs := runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
    (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  have hsum_lt : (∑ l ∈ Finset.range numWin,
      expTableModN g_k N wM l (window wM y l + 2 ^ wM * window wE e k)) < 2 ^ bits := by
    rw [expTableModN_branch_sum]
    omega
  have hda : decodeAccOf cuccaroAdder
      (Gate.applyNat (ehWindowPassReduced wE wM bits g_k N numWin k)
        (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e))
      (1 + 2 * (wE + wM)) bits
    = decodeReg (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits
        (Gate.applyNat (expWindowPassOf cuccaroAdder wE wM (expTableModN g_k N wM) bits
            (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
          (expMulInputOf cuccaroAdder wE wM bits numWin numExpWin y e)) := rfl
  rw [hda, hV, Nat.zero_add, Nat.mod_eq_of_lt hsum_lt, expTableModN_branch_sum]

/-- **★★ The SHIFT MAP realized by the actual gate (`acc₀`-generalized).**  From the nonzero-accumulator
    input `expMulInputAccOf … acc₀ y e`, the reduced pass leaves the accumulator decoding to
    `acc₀ + runningSum (cosetWindowConst (g_k^(window wE e k) % N) N wM y) numWin` — i.e. on band
    values the gate realizes EXACTLY the window-shift map `acc₀ ↦ acc₀ + S` with the branch shift
    `S ≡ (g_k^(window wE e k) % N)·y (mod N)`, `S < numWin·N` — the map the coset off-bad engines
    consume (`accMapState_shift_offBad_cosetState`: coset window rep `acc₀ = 1 + jN ↦ 1 + jN + S`,
    off-bad `cosetState ((1+S) % N)`, mass ≤ numAdds/2^cm; `cosetState_windowedMul_embed_off`).
    The STATE-level one-pass coset off-bad theorem is DONE (`ehWindowPassReduced_onePass_coset_offBad`
    / `_univ`); this value theorem is the arithmetic core it rides on. -/
theorem ehWindowPassReduced_decode_branch_sum_acc
    (wE wM bits g_k N numWin numExpWin acc₀ y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hN : 0 < N) (hnw : 0 < numWin)
    (hfit : acc₀ + numWin * N ≤ 2 ^ bits) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (ehWindowPassReduced wE wM bits g_k N numWin k)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e))
        (1 + 2 * (wE + wM)) bits
      = acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  have hclean : cuccaroAdder.ancClean
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      bits (1 + 2 * (wE + wM)) := by
    show expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e
        (1 + 2 * (wE + wM)) = false
    unfold expMulInputAccOf
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ _
          (fun l hl => by
            have hidx : cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) l
                = 1 + 2 * (wE + wM) + 2 * l + 1 := rfl
            rw [hidx]
            omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  have hg0 := expStepInv_init_acc cuccaroAdder wE wM bits numWin numExpWin acc₀ y e hinj hclean
  have hfold := expStepInvRow_fold_acc cuccaroAdder wE wM bits numWin numExpWin y e k acc₀
    (expTableModN g_k N wM) hwM hk _ hg0 numWin le_rfl
  have hV := hfold.2.2.2
  have hrs := runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
    (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  have hsum_lt : acc₀ + (∑ l ∈ Finset.range numWin,
      expTableModN g_k N wM l (window wM y l + 2 ^ wM * window wE e k)) < 2 ^ bits := by
    rw [expTableModN_branch_sum]
    omega
  have hda : decodeAccOf cuccaroAdder
      (Gate.applyNat (ehWindowPassReduced wE wM bits g_k N numWin k)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e))
      (1 + 2 * (wE + wM)) bits
    = decodeReg (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits
        (Gate.applyNat (expWindowPassOf cuccaroAdder wE wM (expTableModN g_k N wM) bits
            (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)) := rfl
  rw [hda, hV, Nat.mod_eq_of_lt hsum_lt, expTableModN_branch_sum]

/-! ### Deliverable A — the FULL basis-branch round-trip (ALL wires, honest mod-2^bits wrap) -/

/-- **★★ FULL basis-branch ROUND-TRIP.**  `Gate.applyNat` of the actual reduced pass maps the
    `acc₀`-accumulator input to the SAME input shape at accumulator value `(acc₀ + S) % 2^bits`
    (`S` = the reduced branch sum): FULL function equality on ALL wires — off the adder block by the
    invariant frame (control, addresses, AND ancillas, multiplicand and EXPONENT registers all
    preserved), augend wires by the value field per-bit, addend wires and the carry ancilla clean.
    NO fit hypothesis: the mod-2^bits wrap is kept honest — the wrap-error story lives downstream in
    the coset-window drift (the off-bad bad set), never erased here. -/
theorem ehWindowPassReduced_roundTrip
    (wE wM bits g_k N numWin numExpWin acc₀ y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) :
    Gate.applyNat (ehWindowPassReduced wE wM bits g_k N numWin k)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          ((acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
            % 2 ^ bits) y e := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
      = 1 + 2 * (wE + wM) + 2 * i + 1 := fun _ => rfl
  have haidx : ∀ i, cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) i
      = 1 + 2 * (wE + wM) + 2 * i + 2 := fun _ => rfl
  have hclean : cuccaroAdder.ancClean
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      bits (1 + 2 * (wE + wM)) := by
    show expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e
        (1 + 2 * (wE + wM)) = false
    unfold expMulInputAccOf
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ _
          (fun l hl => by rw [hidx l]; omega)]
    exact expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
      (by unfold ulookup_ctrl_idx; omega) (by omega)
  have hg0 := expStepInv_init_acc cuccaroAdder wE wM bits numWin numExpWin acc₀ y e hinj hclean
  have hfold := expStepInvRow_fold_acc cuccaroAdder wE wM bits numWin numExpWin y e k acc₀
    (expTableModN g_k N wM) hwM hk _ hg0 numWin le_rfl
  rw [expTableModN_branch_sum g_k N wM wE numWin y e k] at hfold
  obtain ⟨hF, hD, hC, hV⟩ := hfold
  funext p
  simp only [ehWindowPassReduced]
  set G := Gate.applyNat (expWindowPassOf cuccaroAdder wE wM (expTableModN g_k N wM)
      bits (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
    (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e) with hG
  by_cases hblk : inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits) p
  · -- inside the adder block: carry anc / augend bit / addend bit
    unfold inBlock at hblk
    obtain ⟨d, rfl⟩ : ∃ d, p = 1 + 2 * (wE + wM) + d := ⟨p - (1 + 2 * (wE + wM)), by omega⟩
    have hd : d < 2 * bits + 1 := by omega
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · by_cases ht0 : t = 0
      · -- carry ancilla
        have hd0 : d = 0 := by omega
        subst hd0
        rw [Nat.add_zero]
        have hCq : G (1 + 2 * (wE + wM)) = false := hC
        rw [hCq]
        unfold expMulInputAccOf
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ _
              (fun l hl => by rw [hidx l]; omega)]
        exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)).symm
      · -- addend bit i := t - 1
        obtain ⟨i, hdi, hib⟩ : ∃ i, d = 2 * i + 2 ∧ i < bits := ⟨t - 1, by omega⟩
        have hpa : 1 + 2 * (wE + wM) + d = cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) i := by
          rw [haidx i]; omega
        rw [hpa, hD i hib]
        unfold expMulInputAccOf
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ _
              (fun l hl => by rw [hidx l, haidx i]; omega)]
        exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
          (by rw [haidx i]; unfold ulookup_ctrl_idx; omega)
          (by rw [haidx i]; omega)).symm
    · -- augend bit t
      have htb : t < bits := by omega
      have hpa : 1 + 2 * (wE + wM) + d = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) t := by
        rw [hidx t]; omega
      rw [hpa, ← decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits G t htb,
          hV]
      unfold expMulInputAccOf
      rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ hinj t htb]
  · -- off the adder block: invariant frame vs the accumulator-write frame
    rw [hF p hblk]
    unfold expMulInputAccOf
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ _
          (fun l hl => by
            rw [hidx l]
            unfold inBlock at hblk
            omega)]

/-! ### Deliverable B — the ONE-PASS STATE-LEVEL coset off-bad theorem on the actual gate

  The physical input is the coset-window superposition of residue 1 carried on the ACCUMULATOR BAND of
  the actual footprint (`cosetBandInput`); the ideal is the same footprint shape at the REDUCED target
  window (`cosetBandIdeal`).  The gate action is the genuine
  `uc_eval (Gate.toUCom … (ehWindowPassReduced …))` (via `uc_eval_toUCom_acts_on_basis` +
  `expWindowPassOf_cuccaro_wellTyped` + the round-trip).  The off-bad content is TRANSPORTED from the
  accumulator-level engine `accMapState_shift_offBad_cosetState` through the injective footprint
  embedding `bandEmbed` — no new Born algebra.  The register-sizing hypothesis `hbudget`
  (`1 + (2^cm−1)·N + numWin·N ≤ 2^bits`) only makes the padded register hold the shifted window
  (the paper's cm-padding budget, cf. `hfitAll` in `CosetFoldWindowed`); the wrap-error BAD SET — the
  top coset-window representatives drifting out of the ideal window — remains fully intact. -/

/-- The physical coset-band input: coset-window superposition of residue `r` on the accumulator band
    of the actual footprint. -/
noncomputable def cosetBandState (wE wM bits numWin numExpWin N cm r y e : Nat) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ v ∈ cosetWindow (2 ^ bits) N cm r,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (expTopIdx wE wM bits numWin numExpWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (v : Nat) y e)

/-- The injective embedding of accumulator values into footprint basis indices. -/
noncomputable def bandEmbed (wE wM bits numWin numExpWin y e : Nat) (z : Fin (2 ^ bits)) :
    Fin (2 ^ expTopIdx wE wM bits numWin numExpWin) :=
  ⟨funbool_to_nat (expTopIdx wE wM bits numWin numExpWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z : Nat) y e),
   funbool_to_nat_lt _ _⟩

theorem bandEmbed_injective (wE wM bits numWin numExpWin y e : Nat) :
    Function.Injective (bandEmbed wE wM bits numWin numExpWin y e) := by
  intro z z' hzz
  have htop : expTopIdx wE wM bits numWin numExpWin
      = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE := rfl
  have hidx : ∀ i, cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
      = 1 + 2 * (wE + wM) + 2 * i + 1 := fun _ => rfl
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  have hval := congrArg Fin.val hzz
  have hFG : ∀ p, p < expTopIdx wE wM bits numWin numExpWin →
      expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z : Nat) y e p
        = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z' : Nat) y e p := by
    intro p hp
    have h1 := FormalRV.Framework.funbool_to_nat_testBit
      (expTopIdx wE wM bits numWin numExpWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z : Nat) y e)
      (expTopIdx wE wM bits numWin numExpWin - 1 - p) (by omega)
    have h2 := FormalRV.Framework.funbool_to_nat_testBit
      (expTopIdx wE wM bits numWin numExpWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z' : Nat) y e)
      (expTopIdx wE wM bits numWin numExpWin - 1 - p) (by omega)
    have harg : expTopIdx wE wM bits numWin numExpWin - 1
        - (expTopIdx wE wM bits numWin numExpWin - 1 - p) = p := by omega
    rw [harg] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun q => q.testBit (expTopIdx wE wM bits numWin numExpWin - 1 - p)) hval
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < bits
  · have hp : cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        < expTopIdx wE wM bits numWin numExpWin := by rw [hidx i]; omega
    have h := hFG _ hp
    unfold expMulInputAccOf at h
    rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ hinj i hi,
        writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ hinj i hi] at h
    exact h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt
          (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le z'.isLt
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Evaluating a band superposition at an embedded index recovers the accumulator-level
    `accMapState` amplitude (the transport that lets the engine do all Born algebra). -/
theorem cosetBand_sum_apply_embed (wE wM bits numWin numExpWin N cm r y e : Nat)
    (vy : ℕ → ℕ) (hvy : ∀ v ∈ cosetWindow (2 ^ bits) N cm r, vy (v : Nat) < 2 ^ bits)
    (w : Fin (2 ^ bits)) :
    (∑ v ∈ cosetWindow (2 ^ bits) N cm r,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdx wE wM bits numWin numExpWin)
            (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (vy (v : Nat)) y e))
        (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = accMapState bits N cm r vy w 0 := by
  unfold accMapState
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  congr 1
  unfold f_to_vec
  rw [FormalRV.Framework.basis_vector_apply, FormalRV.Framework.basis_vector_apply]
  congr 1
  apply propext
  constructor
  · intro h
    have hfin : bandEmbed wE wM bits numWin numExpWin y e w
        = bandEmbed wE wM bits numWin numExpWin y e ⟨vy (v : Nat), hvy v hv⟩ := Fin.ext h
    exact congrArg Fin.val (bandEmbed_injective wE wM bits numWin numExpWin y e hfin)
  · intro h
    show (bandEmbed wE wM bits numWin numExpWin y e w).val = _
    rw [show w = (⟨vy (v : Nat), hvy v hv⟩ : Fin (2 ^ bits)) from Fin.ext h]
    rfl

/-- A band superposition vanishes at every NON-embedded index. -/
theorem cosetBand_sum_apply_offEmbed (wE wM bits numWin numExpWin N cm r y e : Nat)
    (vy : ℕ → ℕ) (hvy : ∀ v ∈ cosetWindow (2 ^ bits) N cm r, vy (v : Nat) < 2 ^ bits)
    (i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin))
    (hi : ∀ w : Fin (2 ^ bits), i ≠ bandEmbed wE wM bits numWin numExpWin y e w) :
    (∑ v ∈ cosetWindow (2 ^ bits) N cm r,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdx wE wM bits numWin numExpWin)
            (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (vy (v : Nat)) y e))
        i 0 = 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v hv
  rw [show f_to_vec (expTopIdx wE wM bits numWin numExpWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (vy (v : Nat)) y e) i 0 = 0 from
      FormalRV.Framework.basis_vector_apply_ne _ _ i 0
        (fun habs => hi ⟨vy (v : Nat), hvy v hv⟩ (Fin.ext habs)), mul_zero]

/-- `accMapState` at the identity map IS the coset state (the ideal-side identification). -/
theorem accMapState_id_eq_cosetState (bits N cm t : Nat) (_hN : 0 < N) :
    accMapState bits N cm t (fun v => v) = cosetState (2 ^ bits) N cm t := by
  funext w u
  have hu : u = 0 := Subsingleton.elim _ _
  subst hu
  unfold accMapState FormalRV.Shor.GidneyInPlace.ApproxOp.cosetState
  simp only [Matrix.sum_apply, Matrix.smul_apply, FormalRV.Framework.basis_vector_apply,
    smul_eq_mul]
  by_cases hw : w ∈ cosetWindow (2 ^ bits) N cm t
  · rw [if_pos hw, Finset.sum_eq_single w]
    · rw [if_pos rfl, mul_one]
    · intro v hv hvw
      rw [if_neg (fun habs => hvw (Fin.ext habs.symm)), mul_zero]
    · intro habs
      exact absurd hw habs
  · rw [if_neg hw]
    apply Finset.sum_eq_zero
    intro v hv
    rw [if_neg (fun habs => hw (by rw [show w = v from Fin.ext habs]; exact hv)), mul_zero]

/-- **The gate action on the physical coset-band input** (genuine `uc_eval` of the actual gate; each
    branch via the round-trip; the register-sizing budget removes the mod-2^bits without touching the
    coset-window drift). -/
theorem ehWindowPassReduced_on_cosetBandState
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandState wE wM bits numWin numExpWin N cm 1 y e
    = ∑ v ∈ cosetWindow (2 ^ bits) N cm 1,
        ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
          f_to_vec (expTopIdx wE wM bits numWin numExpWin)
            (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
              ((v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              y e) := by
  have hwt : Gate.WellTyped (expTopIdx wE wM bits numWin numExpWin)
      (ehWindowPassReduced wE wM bits g_k N numWin k) :=
    expWindowPassOf_cuccaro_wellTyped wE wM bits numWin numExpWin (expTableModN g_k N wM) k _
      hwEM hb1 hk (le_refl _)
  have hrs := runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
    (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  unfold cosetBandState
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Matrix.mul_smul,
      FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis _ _ hwt _,
      ehWindowPassReduced_roundTrip wE wM bits g_k N numWin numExpWin (v : Nat) y e k hwM hk]
  obtain ⟨j, hj, hvval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN v).mp hv
  have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
  rw [Nat.mod_eq_of_lt (by omega :
        (v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin
          < 2 ^ bits)]

/-- **★ The data factor is EXPONENT-INDEPENDENT below the exponent register.**  On every wire
    `p < eBase = 1 + 2(wE+wM) + span + numWin·wM` (control, lookup addresses, adder block / accumulator
    band, y-register), the footprint `expMulInputAccOf … acc₀ y e` does NOT depend on `e` — `e` enters
    `expMulInputOf` only at the exponent register `[eBase, expTopIdx)`.  This is the concrete fact that
    lets the EXPONENT REGISTER factor out as a clean kron factor: `cosetBandState … y e =
    kron_vec (dataBand_y) (expEncode_e)` with `dataBand_y` INDEPENDENT of `e` — the structure a
    control⊗data `DataRelabelAgreeOff` needs (data-register bad set independent of the control `e`).
    The remaining step to the literal `DataRelabelAgreeOff` is the kron-SWAP reindex bringing the
    exponent (currently the LOW/right kron factor, since it sits at the HIGH wire positions and
    `funbool_to_nat` is MSB-first) to the control (HIGH/left) position, then `jointIdx`. -/
theorem expMulInputAccOf_e_indep_below (wE wM bits numWin numExpWin acc₀ y e e' p : Nat)
    (hp : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) :
    expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e p
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e' p := by
  unfold expMulInputAccOf
  by_cases haug : ∃ i, i < bits ∧ p = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
  · obtain ⟨i, hib, rfl⟩ := haug
    have hinj : ∀ a b, a < bits → b < bits →
        cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) a
          = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) b → a = b :=
      fun a b _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) a b h
    rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ hinj i hib,
        writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ hinj i hib]
  · simp only [not_exists, not_and] at haug
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ _ haug,
        writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ _ haug]
    -- off the augend, both are `expMulInputOf … y e/e'` which on p < eBase is the y-encoding (no e)
    unfold expMulInputOf
    have hc0 : ulookup_ctrl_idx = 0 := rfl
    by_cases hc : p = ulookup_ctrl_idx
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, if_pos hp, if_pos hp]

/-! ### The exponent-register kron factorization (Deliverable A) -/

/-- The exponent-register basis factor `|e⟩` on `Fin (2^(numExpWin·wE))` (the funbool encoding of `e`). -/
noncomputable def expBasis (ctrlBits e : Nat) : Matrix (Fin (2 ^ ctrlBits)) (Fin 1) ℂ :=
  f_to_vec ctrlBits (fun j => e.testBit j)

/-- The DATA-band state on `Fin (2^eBase)` (accumulator/y/scratch below the exponent register); the
    accumulator carries the coset window of residue `r` at accumulator VALUE `av v` per representative. -/
noncomputable def dataBandState (wE wM bits numWin numExpWin N cm r y e : Nat) (av : ℕ → ℕ) :
    Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ :=
  ∑ v ∈ cosetWindow (2 ^ bits) N cm r,
    ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      f_to_vec (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (av (v : Nat)) y e)

/-- `kron_vec` distributes over a `Finset` sum in the LEFT (high) factor. -/
theorem kron_sum_left {a b : Nat} {ι : Type*} (S : Finset ι)
    (g : ι → Matrix (Fin (2 ^ a)) (Fin 1) ℂ) (B : Matrix (Fin (2 ^ b)) (Fin 1) ℂ) :
    kron_vec (∑ v ∈ S, g v) B = ∑ v ∈ S, kron_vec (g v) B := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty, kron_vec_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kron_vec_add_left, ih]

/-- **The per-representative exponent kron split.**  `f_to_vec` of the full footprint splits at `eBase`
    into the data factor `⊗` the exponent basis `|e⟩` (the exponent register `[eBase, expTopIdx)` holds
    `e.testBit`, `v`-independent).  `f_to_vec_kron_split eBase ctrlBits`; the right factor identified via
    `expMulInputOf_e` + `writeReg_frame` (augend positions are below `eBase`). -/
theorem f_to_vec_footprint_kron (wE wM bits numWin numExpWin acc₀ y e : Nat) :
    f_to_vec (expTopIdx wE wM bits numWin numExpWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = kron_vec
          (f_to_vec (eBaseDefault wE wM bits numWin)
            (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e))
          (expBasis (numExpWin * wE) e) := by
  have hsplit := FormalRV.Framework.f_to_vec_kron_split (eBaseDefault wE wM bits numWin)
    (numExpWin * wE) (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  -- eBaseDefault + numExpWin*wE = expTopIdx (defeq via span = 2*bits+1)
  refine hsplit.trans ?_
  congr 1
  unfold expBasis f_to_vec
  congr 1
  refine funbool_to_nat_congr (numExpWin * wE) _ _ (fun j hj => ?_)
  -- exponent register wire: expMulInputAccOf reads e.testBit j
  have haug : ∀ i, i < bits → eBaseDefault wE wM bits numWin + j
      ≠ cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i := by
    intro i hi
    have hidx : cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i = 1 + 2 * (wE + wM) + 2 * i + 1 := rfl
    rw [hidx]; omega
  show expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e
      (eBaseDefault wE wM bits numWin + j) = e.testBit j
  unfold expMulInputAccOf
  rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ _ haug,
      expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e _ (by omega)]
  unfold FormalRV.Shor.WindowedCircuit.encodeReg
  rw [if_pos (by omega)]
  congr 1
  omega

/-- **★★ THE EXPONENT-REGISTER KRON FACTORIZATION (Deliverable A).**  The coset-band state factors as
    `kron_vec (dataBand) (|e⟩)`: the DATA band (accumulator/y/scratch below `eBase`, e-independent) tensored
    with the exponent basis `|e⟩`.  Pulls `f_to_vec_footprint_kron` through the coset-window sum
    (`kron_sum_left` + `kron_vec_smul_left`). -/
theorem cosetBandState_eq_kron (wE wM bits numWin numExpWin N cm r y e : Nat) :
    cosetBandState wE wM bits numWin numExpWin N cm r y e
      = kron_vec (dataBandState wE wM bits numWin numExpWin N cm r y e (fun v => v))
          (expBasis (numExpWin * wE) e) := by
  unfold cosetBandState dataBandState
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [kron_vec_smul_left]
  congr 1
  exact f_to_vec_footprint_kron wE wM bits numWin numExpWin (v : Nat) y e

/-- The value-level digit swap `v = m·2^cB + q ↦ q·2^eB + m` (bringing the LOW `cB`-block to the HIGH). -/
def digitSwapFun (eB cB v : Nat) : Nat := (v % 2 ^ eB) * 2 ^ cB + v / 2 ^ eB

theorem digitSwapFun_lt (eB cB v : Nat) (hv : v < 2 ^ (eB + cB)) :
    digitSwapFun eB cB v < 2 ^ (eB + cB) := by
  have h1 : v % 2 ^ eB < 2 ^ eB := Nat.mod_lt _ (Nat.two_pow_pos eB)
  have h2 : v / 2 ^ eB < 2 ^ cB := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos eB), ← pow_add, Nat.add_comm cB eB]; exact hv
  unfold digitSwapFun
  calc (v % 2 ^ eB) * 2 ^ cB + v / 2 ^ eB
      < (v % 2 ^ eB) * 2 ^ cB + 2 ^ cB := Nat.add_lt_add_left h2 _
    _ = (v % 2 ^ eB + 1) * 2 ^ cB := by ring
    _ ≤ 2 ^ eB * 2 ^ cB := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (eB + cB) := by rw [← pow_add]

theorem digitSwapFun_involutive (eB cB v : Nat) (hv : v < 2 ^ (eB + cB)) :
    digitSwapFun cB eB (digitSwapFun eB cB v) = v := by
  have h2 : v / 2 ^ eB < 2 ^ cB := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos eB), ← pow_add, Nat.add_comm cB eB]; exact hv
  unfold digitSwapFun
  have hmod : ((v % 2 ^ eB) * 2 ^ cB + v / 2 ^ eB) % 2 ^ cB = v / 2 ^ eB := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  have hdiv : ((v % 2 ^ eB) * 2 ^ cB + v / 2 ^ eB) / 2 ^ cB = v % 2 ^ eB := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos cB), Nat.div_eq_of_lt h2,
        Nat.zero_add]
  rw [hmod, hdiv]
  exact Nat.div_add_mod' v (2 ^ eB)

/-- **The kron-SWAP basis permutation** on `Fin (2^expTopIdx)`: swaps the LOW exponent block up to the
    HIGH (control) position.  `expTopIdx = eBase + ctrlBits` (defeq); the swap sends the data-high /
    exponent-low index `d·2^ctrlBits + x` ↦ `x·2^eBase + d` and back. -/
noncomputable def cosetBandSwap (wE wM bits numWin numExpWin : Nat) :
    Equiv.Perm (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) where
  toFun := fun i => ⟨digitSwapFun (eBaseDefault wE wM bits numWin) (numExpWin * wE) i.val,
    digitSwapFun_lt _ _ _ i.isLt⟩
  invFun := fun j => ⟨digitSwapFun (numExpWin * wE) (eBaseDefault wE wM bits numWin) j.val,
    by
      have hj : (j : Nat) < 2 ^ (numExpWin * wE + eBaseDefault wE wM bits numWin) := by
        rw [Nat.add_comm]; exact j.isLt
      have := digitSwapFun_lt (numExpWin * wE) (eBaseDefault wE wM bits numWin) j.val hj
      rw [Nat.add_comm] at this; exact this⟩
  left_inv := fun i => by
    apply Fin.ext
    exact digitSwapFun_involutive (eBaseDefault wE wM bits numWin) (numExpWin * wE) i.val i.isLt
  right_inv := fun j => by
    apply Fin.ext
    have hj : (j : Nat) < 2 ^ (numExpWin * wE + eBaseDefault wE wM bits numWin) := by
      rw [Nat.add_comm]; exact j.isLt
    exact digitSwapFun_involutive (numExpWin * wE) (eBaseDefault wE wM bits numWin) j.val hj

/-- **★★ THE REINDEX BRIDGE (swap ∘ kron ∘ jointIdx entry).**  After the kron-swap, the factorized state
    `kron_vec A B` (data `A` high, exponent `B` low) reads at the jointIdx-style index `x·2^eBase + d`
    (control/exponent `x` HIGH, data `d` LOW — the `DataRelabelAgreeOff` convention) as `A(d)·B(x)`: the
    swap has moved the exponent to the control slot.  This is the concrete reindex that turns the
    exponent-low factorization into the control-high `jointIdx` form. -/
theorem permState_cosetBandSwap_kron_apply (wE wM bits numWin numExpWin : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ)
    (B : Matrix (Fin (2 ^ (numExpWin * wE))) (Fin 1) ℂ)
    (x d : Nat) (hx : x < 2 ^ (numExpWin * wE)) (hd : d < 2 ^ eBaseDefault wE wM bits numWin)
    (i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin))
    (hi : (i : Nat) = x * 2 ^ eBaseDefault wE wM bits numWin + d) :
    permState (cosetBandSwap wE wM bits numWin numExpWin) (kron_vec A B) i 0
      = A ⟨d, hd⟩ 0 * B ⟨x, hx⟩ 0 := by
  show kron_vec A B (cosetBandSwap wE wM bits numWin numExpWin i) 0 = _
  have hσ : (cosetBandSwap wE wM bits numWin numExpWin i : Nat)
      = d * 2 ^ (numExpWin * wE) + x := by
    show digitSwapFun (eBaseDefault wE wM bits numWin) (numExpWin * wE) (i : Nat) = _
    rw [hi]
    unfold digitSwapFun
    rw [Nat.add_comm (x * 2 ^ eBaseDefault wE wM bits numWin) d,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos (eBaseDefault wE wM bits numWin)),
        Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [kron_vec_apply]
  congr 1
  · congr 1
    apply Fin.ext
    show (cosetBandSwap wE wM bits numWin numExpWin i : Nat) / 2 ^ (numExpWin * wE) = d
    rw [hσ, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hx, Nat.zero_add]
  · congr 1
    apply Fin.ext
    show (cosetBandSwap wE wM bits numWin numExpWin i : Nat) % 2 ^ (numExpWin * wE) = x
    rw [hσ, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- **The exponent superposition input** (arbitrary coefficients `c : ℕ → ℂ` over exponent values). -/
noncomputable def cosetBandExpSuper (wE wM bits numWin numExpWin N cm r y : Nat) (c : ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e • cosetBandState wE wM bits numWin numExpWin N cm r y e

/-- **★★ CONTROLLED one-pass gate action by LINEARITY (Deliverable B core).**  The gate
    `ehWindowPassReduced` does NOT take `e` as a parameter — `e` enters ONLY through the input state's
    EXPONENT REGISTER, which the gate reads coherently (`expWindowStepOf` copies the exponent window from
    the register into the lookup address).  So applying the genuine `uc_eval (Gate.toUCom … )` to the
    EXPONENT SUPERPOSITION `∑_e c_e·|cosetBand(e)⟩` distributes over `e` by linearity: it equals the
    superposition of the per-branch outputs, each the coset-band state SHIFTED by the branch sum
    `S_e = runningSum (cosetWindowConst (g_k^(window wE e k) % N) N wM y) numWin`.  This is the controlled
    action WITHOUT a new gate — pure `Matrix.mul_sum` + `Matrix.mul_smul` over
    `ehWindowPassReduced_on_cosetBandState`. -/
theorem ehWindowPassReduced_on_expSuper
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c
    = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
        ∑ v ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            f_to_vec (expTopIdx wE wM bits numWin numExpWin)
              (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
                ((v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
                y e) := by
  unfold cosetBandExpSuper
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Matrix.mul_smul,
      ehWindowPassReduced_on_cosetBandState wE wM bits g_k N numWin numExpWin cm y e k
        hwM hk hwEM hb1 hN hnw hbudget]

/-- **★★ Deliverable B HEADLINE — the ONE-PASS STATE-LEVEL coset off-bad theorem on the ACTUAL gate.**
    The genuine `uc_eval (Gate.toUCom … (ehWindowPassReduced …))` applied to the physical coset-band
    input agrees, OFF the explicit bad set `B` (the image of the accumulator-level wrap/drift bad set —
    the top coset-window representatives, NOT erased by any hypothesis), with the ideal coset-band state
    at the REDUCED target residue `(1 + S) % N` (`S ≡ (g_k^(window wE e k) % N)·y (mod N)` — the branch
    target selected by the exponent window as quantum address bits), with Born mass ≤ `numWin/2^cm` on
    BOTH sides.  All Born algebra is transported from `accMapState_shift_offBad_cosetState` through the
    injective `bandEmbed`; no selected representative, no `IsCosetRep`-as-state-equality, no divider. -/
theorem ehWindowPassReduced_onePass_coset_offBad
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    ∃ B : Finset (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)),
      (∀ i, i ∉ B →
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
              (ehWindowPassReduced wE wM bits g_k N numWin k))
            * cosetBandState wE wM bits numWin numExpWin N cm 1 y e) i 0
          = cosetBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
              y e i 0)
      ∧ bornWeightOn
          (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
              (ehWindowPassReduced wE wM bits g_k N numWin k))
            * cosetBandState wE wM bits numWin numExpWin N cm 1 y e) B
          ≤ (numWin : ℝ) / 2 ^ cm
      ∧ bornWeightOn
          (cosetBandState wE wM bits numWin numExpWin N cm
            ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
            y e) B
          ≤ (numWin : ℝ) / 2 ^ cm := by
  classical
  have hrs := runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
    (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  obtain ⟨B₀, hag, hm1, hm2⟩ := accMapState_shift_offBad_cosetState bits N cm
    (runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) numWin hN hrs
  -- shorthand facts
  have hvyP : ∀ v ∈ cosetWindow (2 ^ bits) N cm 1,
      (v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin
        < 2 ^ bits := by
    intro v hv
    obtain ⟨j, hj, hvval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN v).mp hv
    have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
    omega
  have hvyI : ∀ v ∈ cosetWindow (2 ^ bits) N cm
      ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N),
      (v : Nat) < 2 ^ bits := fun v _ => v.isLt
  -- the post-state, identified with the shifted band sum
  have hpost := ehWindowPassReduced_on_cosetBandState wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget
  -- pointwise identifications at embedded indices
  have hphys : ∀ w : Fin (2 ^ bits),
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandState wE wM bits numWin numExpWin N cm 1 y e)
        (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = accMapState bits N cm 1
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
          w 0 := by
    intro w
    rw [hpost]
    exact cosetBand_sum_apply_embed wE wM bits numWin numExpWin N cm 1 y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
      hvyP w
  have hideal : ∀ w : Fin (2 ^ bits),
      cosetBandState wE wM bits numWin numExpWin N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
          y e (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = cosetState (2 ^ bits) N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
          w 0 := by
    intro w
    rw [← accMapState_id_eq_cosetState bits N cm _ hN]
    exact cosetBand_sum_apply_embed wE wM bits numWin numExpWin N cm _ y e (fun v => v) hvyI w
  refine ⟨B₀.image (bandEmbed wE wM bits numWin numExpWin y e), ?_, ?_, ?_⟩
  · -- agreement off the embedded bad set
    intro i hiB
    by_cases hex : ∃ w : Fin (2 ^ bits), i = bandEmbed wE wM bits numWin numExpWin y e w
    · obtain ⟨w, rfl⟩ := hex
      have hw0 : w ∉ B₀ := fun hw =>
        hiB (Finset.mem_image_of_mem (bandEmbed wE wM bits numWin numExpWin y e) hw)
      rw [hphys w, hideal w]
      exact hag w hw0
    · simp only [not_exists] at hex
      have hL := cosetBand_sum_apply_offEmbed wE wM bits numWin numExpWin N cm 1 y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) hvyP i hex
      have hR := cosetBand_sum_apply_offEmbed wE wM bits numWin numExpWin N cm
        ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
        (fun v => v) hvyI i hex
      rw [hpost, hL]
      exact hR.symm
  · -- physical mass
    show (∑ i ∈ B₀.image (bandEmbed wE wM bits numWin numExpWin y e), Complex.normSq _) ≤ _
    rw [Finset.sum_image
          (fun w _ w' _ h => bandEmbed_injective wE wM bits numWin numExpWin y e h)]
    calc (∑ w ∈ B₀, Complex.normSq
            ((uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowPassReduced wE wM bits g_k N numWin k))
                * cosetBandState wE wM bits numWin numExpWin N cm 1 y e)
              (bandEmbed wE wM bits numWin numExpWin y e w) 0))
        = ∑ w ∈ B₀, Complex.normSq (accMapState bits N cm 1
            (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
            w 0) := Finset.sum_congr rfl (fun w _ => by rw [hphys w])
      _ ≤ (numWin : ℝ) / 2 ^ cm := hm1
  · -- ideal mass
    show (∑ i ∈ B₀.image (bandEmbed wE wM bits numWin numExpWin y e), Complex.normSq _) ≤ _
    rw [Finset.sum_image
          (fun w _ w' _ h => bandEmbed_injective wE wM bits numWin numExpWin y e h)]
    calc (∑ w ∈ B₀, Complex.normSq
            (cosetBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
              y e (bandEmbed wE wM bits numWin numExpWin y e w) 0))
        = ∑ w ∈ B₀, Complex.normSq (cosetState (2 ^ bits) N cm
            ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
            w 0) := Finset.sum_congr rfl (fun w _ => by rw [hideal w])
      _ ≤ (numWin : ℝ) / 2 ^ cm := hm2

/-- **★★ ONE-PASS coset off-bad with the CONTROL-INDEPENDENT bad set** (Deliverable A, gate level).  Same
    as `ehWindowPassReduced_onePass_coset_offBad`, but the data bad set is the NAMED, S-independent
    `(accTopWrapBad bits N cm numWin).image bandEmbed` — the image of the universal top-wrap band — rather
    than an existential per-branch set.  This is the shape a post-QFT `DataRelabelAgreeOff` needs: ONE bad
    set that survives the exponent/control separation (it depends only on `bits, N, cm, numWin`, not on the
    branch shift `S`).  Born mass ≤ numWin/2^cm on both sides, agreement off the set. -/
theorem ehWindowPassReduced_onePass_coset_offBad_univ
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    (∀ i, i ∉ (accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e) →
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
              (ehWindowPassReduced wE wM bits g_k N numWin k))
            * cosetBandState wE wM bits numWin numExpWin N cm 1 y e) i 0
          = cosetBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
              y e i 0)
    ∧ bornWeightOn
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandState wE wM bits numWin numExpWin N cm 1 y e)
        ((accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e))
        ≤ (numWin : ℝ) / 2 ^ cm
    ∧ bornWeightOn
        (cosetBandState wE wM bits numWin numExpWin N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
          y e)
        ((accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e))
        ≤ (numWin : ℝ) / 2 ^ cm := by
  classical
  have hrs := runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
    (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  obtain ⟨hag, hm1, hm2⟩ := accMapState_shift_offBad_cosetState_univ bits N cm
    (runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) numWin hN hrs
  have hvyP : ∀ v ∈ cosetWindow (2 ^ bits) N cm 1,
      (v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin
        < 2 ^ bits := by
    intro v hv
    obtain ⟨j, hj, hvval⟩ := (mem_cosetWindow (2 ^ bits) N cm 1 hN v).mp hv
    have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
    omega
  have hvyI : ∀ v ∈ cosetWindow (2 ^ bits) N cm
      ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N),
      (v : Nat) < 2 ^ bits := fun v _ => v.isLt
  have hpost := ehWindowPassReduced_on_cosetBandState wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget
  have hphys : ∀ w : Fin (2 ^ bits),
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandState wE wM bits numWin numExpWin N cm 1 y e)
        (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = accMapState bits N cm 1
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
          w 0 := by
    intro w
    rw [hpost]
    exact cosetBand_sum_apply_embed wE wM bits numWin numExpWin N cm 1 y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
      hvyP w
  have hideal : ∀ w : Fin (2 ^ bits),
      cosetBandState wE wM bits numWin numExpWin N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
          y e (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = cosetState (2 ^ bits) N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
          w 0 := by
    intro w
    rw [← accMapState_id_eq_cosetState bits N cm _ hN]
    exact cosetBand_sum_apply_embed wE wM bits numWin numExpWin N cm _ y e (fun v => v) hvyI w
  refine ⟨?_, ?_, ?_⟩
  · intro i hiB
    by_cases hex : ∃ w : Fin (2 ^ bits), i = bandEmbed wE wM bits numWin numExpWin y e w
    · obtain ⟨w, rfl⟩ := hex
      have hw0 : w ∉ accTopWrapBad bits N cm numWin := fun hw =>
        hiB (Finset.mem_image_of_mem (bandEmbed wE wM bits numWin numExpWin y e) hw)
      rw [hphys w, hideal w]
      exact hag w hw0
    · simp only [not_exists] at hex
      have hL := cosetBand_sum_apply_offEmbed wE wM bits numWin numExpWin N cm 1 y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) hvyP i hex
      have hR := cosetBand_sum_apply_offEmbed wE wM bits numWin numExpWin N cm
        ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
        (fun v => v) hvyI i hex
      rw [hpost, hL]
      exact hR.symm
  · show (∑ i ∈ (accTopWrapBad bits N cm numWin).image
        (bandEmbed wE wM bits numWin numExpWin y e), Complex.normSq _) ≤ _
    rw [Finset.sum_image
          (fun w _ w' _ h => bandEmbed_injective wE wM bits numWin numExpWin y e h)]
    calc (∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq
            ((uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowPassReduced wE wM bits g_k N numWin k))
                * cosetBandState wE wM bits numWin numExpWin N cm 1 y e)
              (bandEmbed wE wM bits numWin numExpWin y e w) 0))
        = ∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq (accMapState bits N cm 1
            (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
            w 0) := Finset.sum_congr rfl (fun w _ => by rw [hphys w])
      _ ≤ (numWin : ℝ) / 2 ^ cm := hm1
  · show (∑ i ∈ (accTopWrapBad bits N cm numWin).image
        (bandEmbed wE wM bits numWin numExpWin y e), Complex.normSq _) ≤ _
    rw [Finset.sum_image
          (fun w _ w' _ h => bandEmbed_injective wE wM bits numWin numExpWin y e h)]
    calc (∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq
            (cosetBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
              y e (bandEmbed wE wM bits numWin numExpWin y e w) 0))
        = ∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq (cosetState (2 ^ bits) N cm
            ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
            w 0) := Finset.sum_congr rfl (fun w _ => by rw [hideal w])
      _ ≤ (numWin : ℝ) / 2 ^ cm := hm2

#verify_clean FormalRV.Shor.WindowedCircuit.expStepInvRow_step
#verify_clean FormalRV.Shor.WindowedCircuit.expStepInvRow_fold_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_on_expSuper
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expMulInputAccOf_e_indep_below
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.f_to_vec_footprint_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandState_eq_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.digitSwapFun_involutive
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.permState_cosetBandSwap_kron_apply
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.bandEmbed_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBand_sum_apply_embed
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.accMapState_id_eq_cosetState
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_on_cosetBandState
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_row
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_row
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_sum_residue

end FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
