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

  ★ LITERAL PRE-QFT `DataRelabelAgreeOff` — LANDED (`ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff`,
    `#verify_clean`): the genuine `permState cosetBandSwap (uc_eval (Gate.toUCom … (ehWindowPassReduced …)) ·
    cosetBandExpSuper c)` agrees, OFF the DATA-register bad set `dataBadY`, with the ideal control
    superposition of reduced coset targets `∑_e c_e·|cosetBand((1+S_e)%N)⟩` (also kron-swapped), under the
    IDENTITY data relabel `σ = 1`.  The literal `DataRelabelAgreeOff` predicate the control-QFT composition
    (`EHSelectedRepOffBad.control_qft_summed_good_transfer`) consumes.  Assembly (Deliverables A–E):
    · (A) `dataBandState_e_indep` / `cosetBandState_eq_kron0` — the data factor is `e`-free.
    · (B) `permState_cosetBandSwap_kron_jointIdx` — the kron-swap reindex to the consumer `jointIdx`.
    · (C) `expBasis_sum_collapse` — `|e⟩(x)=1` iff `x = bitReverseVal ctrlBits e` (exponent collapse).
    · (D) `dataBand_offBad` — the DATA-LEVEL off-bad `A_e(D)=idealA_e(D)` for `D ∉ dataBadY`, extracted
        from `ehWindowPassReduced_onePass_coset_offBad_univ` at the combine index `combIdx` (`bandEmbed_val`
        = `dataEnc·2^ctrlBits + bitReverseVal`; the exponent factor `|e⟩(bitRev e)=1` peels off).
    · (E) linearity (`uc_eval_cosetBandExpSuper_eq_kronSum`) + the kron-swap control marginal
        (`permState_swap_kronSum_marginal`) reduce both sides to `∑_e c_e·(dataFactor_e(y')·|e⟩(x))`,
        equal branch-by-branch off `dataBadY`.
    No new gate, no selected representative, no divider, no `IsCosetRep`-as-state-equality, no shadow state.

  ⚠ HONEST SCOPE / remaining above this theorem: the control-QFT composition and the fold over exponent
    windows `k` (both already have their interfaces: `DataRelabelAgreeOff` + TOTAL bad-mass in
    `EHSelectedRepOffBad`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Arithmetic.Windowed.WindowedExpWellTyped
import FormalRV.Arithmetic.Correctness
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Proof.CosetFoldWindowed
import FormalRV.Shor.SelectedCosetAccumulatorBridge
import FormalRV.Shor.GidneyInPlace.Primitives.Def.PhaseMarginalLift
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
  accTopWrapBad accMapState_shift_offBad_cosetState_univ accMapState_shift_offBad_cosetState_univ_base)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff)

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
    kron_vec (dataBand_y) (expEncode_e)` (`cosetBandState_eq_kron`) with `dataBand_y` INDEPENDENT of `e`
    (`dataBandState_e_indep`) — the structure a control⊗data `DataRelabelAgreeOff` needs (data-register
    bad set independent of the control `e`).  The kron-SWAP reindex (`cosetBandSwap`) and the `jointIdx`
    bridge (`permState_cosetBandSwap_kron_jointIdx`) are LANDED. -/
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

/-- **★ Deliverable A — the data factor is EXPONENT-INDEPENDENT (state level).**  `dataBandState` does not
    depend on the exponent `e` (only positions `< eBase` are read, all `e`-free by
    `expMulInputAccOf_e_indep_below`). -/
theorem dataBandState_e_indep (wE wM bits numWin numExpWin N cm r y e e' : Nat) (av : ℕ → ℕ) :
    dataBandState wE wM bits numWin numExpWin N cm r y e av
      = dataBandState wE wM bits numWin numExpWin N cm r y e' av := by
  unfold dataBandState
  refine Finset.sum_congr rfl (fun v hv => ?_)
  congr 1
  unfold f_to_vec
  congr 1
  refine funbool_to_nat_congr (eBaseDefault wE wM bits numWin) _ _ (fun p hp => ?_)
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  exact expMulInputAccOf_e_indep_below wE wM bits numWin numExpWin (av (v : Nat)) y e e' p (by omega)

/-- The e-FREE canonical data-band state (Deliverable A): `dataBandState` at exponent `0`. -/
noncomputable def dataBandState0 (wE wM bits numWin numExpWin N cm r y : Nat) (av : ℕ → ℕ) :
    Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ :=
  dataBandState wE wM bits numWin numExpWin N cm r y 0 av

/-- **★ Deliverable A, e-free factorization.**  The control/data factorization with NO exponent dependence
    left in the data factor: `cosetBandState … y e = kron_vec (dataBandState0 … y id) (|e⟩)`. -/
theorem cosetBandState_eq_kron0 (wE wM bits numWin numExpWin N cm r y e : Nat) :
    cosetBandState wE wM bits numWin numExpWin N cm r y e
      = kron_vec (dataBandState0 wE wM bits numWin numExpWin N cm r y (fun v => v))
          (expBasis (numExpWin * wE) e) := by
  rw [cosetBandState_eq_kron, dataBandState0,
      dataBandState_e_indep wE wM bits numWin numExpWin N cm r y e 0 (fun v => v)]

/-- The `full/m = 2^expTopIdx / 2^ctrlBits = 2^eBase` division fact for the `jointIdx` data register. -/
theorem cosetBand_quot_eq (wE wM bits numWin numExpWin : Nat) :
    2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE)
      = 2 ^ eBaseDefault wE wM bits numWin := by
  have hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin := by
    have hd : expTopIdx wE wM bits numWin numExpWin
        = eBaseDefault wE wM bits numWin + numExpWin * wE := rfl
    omega
  rw [Nat.pow_div hle (by norm_num)]
  congr 1
  have hd : expTopIdx wE wM bits numWin numExpWin
      = eBaseDefault wE wM bits numWin + numExpWin * wE := rfl
  omega

/-- **★ Deliverable B — the reindex bridge specialized to the actual consumer `ApproxTransfer.jointIdx`.**
    After the kron-swap, the factorized state reads at `jointIdx (pow_dvd_pow 2 …) x y` (control/exponent
    `x` HIGH, data `y` LOW) as `A(y)·B(x)`.  No downstream re-fight of `2^expTopIdx / 2^ctrlBits = 2^eBase`. -/
theorem permState_cosetBandSwap_kron_jointIdx (wE wM bits numWin numExpWin : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ)
    (B : Matrix (Fin (2 ^ (numExpWin * wE))) (Fin 1) ℂ)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin) (kron_vec A B)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y) 0
      = A (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y) 0 * B x 0 := by
  have hyb : (y : Nat) < 2 ^ eBaseDefault wE wM bits numWin := by
    rw [← cosetBand_quot_eq wE wM bits numWin numExpWin]; exact y.isLt
  have hi : (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y : Nat)
      = (x : Nat) * 2 ^ eBaseDefault wE wM bits numWin + (y : Nat) := by
    simp only [FormalRV.SQIRPort.ApproxTransfer.jointIdx, Fin.val_cast,
      cosetBand_quot_eq wE wM bits numWin numExpWin]
  rw [permState_cosetBandSwap_kron_apply wE wM bits numWin numExpWin A B (x : Nat) (y : Nat)
      x.isLt hyb _ hi]
  rfl

/-- **★ Deliverable C — the exponent collapse.**  Because `expBasis ctrlBits e x = 1` exactly when
    `x = bitReverseVal ctrlBits e`, a coefficient sum over exponent values collapses to the single
    bit-reversed control value `bitReverseVal ctrlBits x` (`Finset.sum_eq_single` + `bitReverseVal_involutive`).
    Note the bit-reversal — the control index `x` reads the exponent in `funbool` (MSB-first) order. -/
theorem expBasis_sum_collapse (ctrlBits : Nat) (c : ℕ → ℂ) (A : ℕ → ℂ) (x : Fin (2 ^ ctrlBits)) :
    (∑ e ∈ Finset.range (2 ^ ctrlBits), c e * (expBasis ctrlBits e x 0) * A e)
      = c (bitReverseVal ctrlBits (x : Nat)) * A (bitReverseVal ctrlBits (x : Nat)) := by
  have hbrx : bitReverseVal ctrlBits (bitReverseVal ctrlBits (x : Nat)) = (x : Nat) :=
    bitReverseVal_involutive ctrlBits (x : Nat) x.isLt
  rw [Finset.sum_eq_single (bitReverseVal ctrlBits (x : Nat))]
  · have hone : expBasis ctrlBits (bitReverseVal ctrlBits (x : Nat)) x 0 = 1 := by
      unfold expBasis
      rw [f_to_vec_lsb_testBit_eq_basis_bitReverse, basis_vector_apply, if_pos hbrx.symm]
    rw [hone, mul_one]
  · intro e he hne
    have hzero : expBasis ctrlBits e x 0 = 0 := by
      unfold expBasis
      rw [f_to_vec_lsb_testBit_eq_basis_bitReverse, basis_vector_apply, if_neg]
      intro habs
      exact hne (by rw [habs, bitReverseVal_involutive ctrlBits e (Finset.mem_range.mp he)])
    rw [hzero, mul_zero, zero_mul]
  · intro hnotmem
    exact absurd (Finset.mem_range.mpr (bitReverseVal_lt ctrlBits (x : Nat))) hnotmem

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

/-! ### Deliverable D — the DATA-REGISTER bad set and the data-level off-bad agreement.

    The footprint bad set `(accTopWrapBad).image bandEmbed` is `e`-dependent (its exponent-register
    bits differ per branch), but after the exponent/data kron split it lands at the SAME data-register
    indices for every `e`: `bandEmbed y e w = combine (dataEnc y w) (bitReverseVal ctrlBits e)`
    (`bandEmbed_val`), with the `e`-free data index `dataEnc y w`.  So the DATA bad set `dataBadY` is a
    single `Finset (Fin (2^eBase))` shared across all branches — exactly the `DataRelabelAgreeOff`
    convention.  Evaluating the LANDED footprint off-bad (`ehWindowPassReduced_onePass_coset_offBad_univ`)
    at the combine index `combine D (bitRev e)` for `D ∉ dataBadY` extracts the data-level agreement
    `dataFactorP_e(D) = dataFactorI_e(D)` (`dataBand_offBad`) — no replayed Born algebra. -/

/-- The exponent register reads `e.testBit j` at wire `eBase + j` (the exponent factor of the footprint,
    `j < ctrlBits`); the augend/y/scratch positions below `eBase` are framed away. -/
theorem expMulInputAccOf_expReg (wE wM bits numWin numExpWin acc₀ y e j : Nat)
    (hj : j < numExpWin * wE) :
    expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e
        (eBaseDefault wE wM bits numWin + j) = e.testBit j := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  have haug : ∀ i, i < bits → eBaseDefault wE wM bits numWin + j
      ≠ cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i := by
    intro i hi
    have hidx : cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i = 1 + 2 * (wE + wM) + 2 * i + 1 := rfl
    rw [hidx]; omega
  unfold expMulInputAccOf
  rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits acc₀ _ _ haug,
      expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin y e _ (by omega)]
  unfold FormalRV.Shor.WindowedCircuit.encodeReg
  rw [if_pos (by omega)]
  congr 1
  omega

/-- The `e`-free DATA-register index for a coset representative `w`: `funbool_to_nat` over the DATA band
    `[0, eBase)` of the footprint (exponent register excluded, so `e = 0` is canonical). -/
noncomputable def dataEnc (wE wM bits numWin numExpWin y w : Nat) :
    Fin (2 ^ eBaseDefault wE wM bits numWin) :=
  ⟨funbool_to_nat (eBaseDefault wE wM bits numWin)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin w y 0),
   funbool_to_nat_lt _ _⟩

/-- **★ Deliverable D — the block split of the footprint embedding.**  `bandEmbed y e w` factors as the
    `kron_vec_combine` of the `e`-free data index `dataEnc y w` (high) and the bit-reversed exponent
    `bitReverseVal ctrlBits e` (low): `bandEmbed y e w = dataEnc y w · 2^ctrlBits + bitReverseVal ctrlBits e`
    (`funbool_to_nat_block_split` at `eBase`; the data part is `e`-free by `expMulInputAccOf_e_indep_below`,
    the exponent part is `e.testBit` read MSB-first = `bitReverseVal`). -/
theorem bandEmbed_val (wE wM bits numWin numExpWin y e : Nat) (z : Fin (2 ^ bits)) :
    (bandEmbed wE wM bits numWin numExpWin y e z : Nat)
      = (dataEnc wE wM bits numWin numExpWin y (z : Nat)).val * 2 ^ (numExpWin * wE)
        + bitReverseVal (numExpWin * wE) e := by
  show funbool_to_nat (eBaseDefault wE wM bits numWin + numExpWin * wE)
      (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z : Nat) y e) = _
  rw [funbool_to_nat_block_split (eBaseDefault wE wM bits numWin) (numExpWin * wE)]
  congr 1
  · congr 1
    show funbool_to_nat (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z : Nat) y e)
      = funbool_to_nat (eBaseDefault wE wM bits numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin (z : Nat) y 0)
    refine funbool_to_nat_congr (eBaseDefault wE wM bits numWin) _ _ (fun p hp => ?_)
    have hed : eBaseDefault wE wM bits numWin
        = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
    exact expMulInputAccOf_e_indep_below wE wM bits numWin numExpWin (z : Nat) y e 0 p (by omega)
  · unfold bitReverseVal
    refine funbool_to_nat_congr (numExpWin * wE) _ _ (fun j hj => ?_)
    exact expMulInputAccOf_expReg wE wM bits numWin numExpWin (z : Nat) y e j hj

/-- **The DATA-register bad set** (Deliverable D): the `e`-INDEPENDENT image of the universal top-wrap
    set under the data encoding `dataEnc`.  One `Finset (Fin (2^eBase))` shared across all exponent
    branches — the shape `DataRelabelAgreeOff` consumes. -/
noncomputable def dataBadY (wE wM bits numWin numExpWin N cm y : Nat) :
    Finset (Fin (2 ^ eBaseDefault wE wM bits numWin)) :=
  (accTopWrapBad bits N cm numWin).image
    (fun w : Fin (2 ^ bits) => dataEnc wE wM bits numWin numExpWin y w.val)

/-- The footprint index for `(data D, exponent e)`: `D · 2^ctrlBits + bitReverseVal ctrlBits e`, built
    directly in `Fin (2^expTopIdx)` (so `∈`/`Finset.image` and `kron_vec_apply` resolve the standard
    instances — no `2^expTopIdx` vs `2^(eBase+ctrlBits)` defeq friction). -/
noncomputable def combIdx (wE wM bits numWin numExpWin e : Nat)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin)) :
    Fin (2 ^ expTopIdx wE wM bits numWin numExpWin) :=
  ⟨D.val * 2 ^ (numExpWin * wE) + bitReverseVal (numExpWin * wE) e, by
    have hlt : bitReverseVal (numExpWin * wE) e < 2 ^ (numExpWin * wE) := bitReverseVal_lt _ _
    have hexp : expTopIdx wE wM bits numWin numExpWin
        = eBaseDefault wE wM bits numWin + numExpWin * wE := rfl
    rw [hexp, pow_add]
    calc D.val * 2 ^ (numExpWin * wE) + bitReverseVal (numExpWin * wE) e
        < D.val * 2 ^ (numExpWin * wE) + 2 ^ (numExpWin * wE) := by omega
      _ = (D.val + 1) * 2 ^ (numExpWin * wE) := by ring
      _ ≤ 2 ^ eBaseDefault wE wM bits numWin * 2 ^ (numExpWin * wE) :=
          Nat.mul_le_mul_right _ D.isLt⟩

/-- Evaluate `kron_vec A B` (data `A` high, exponent `B` low) at any `Fin (2^expTopIdx)` index whose value
    splits as `D · 2^ctrlBits + k`: gives `A D · B k` (`kron_vec_apply` + high/low arithmetic, factors kept
    at their natural dimension). -/
theorem kron_vec_apply_at (wE wM bits numWin numExpWin : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ)
    (B : Matrix (Fin (2 ^ (numExpWin * wE))) (Fin 1) ℂ)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin)) (k : Fin (2 ^ (numExpWin * wE)))
    (i : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin))
    (hi : (i : Nat) = D.val * 2 ^ (numExpWin * wE) + k.val) :
    kron_vec A B i 0 = A D 0 * B k 0 := by
  rw [kron_vec_apply]
  congr 1
  · congr 1
    apply Fin.ext
    show (i : Nat) / 2 ^ (numExpWin * wE) = D.val
    rw [hi, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  · congr 1
    apply Fin.ext
    show (i : Nat) % 2 ^ (numExpWin * wE) = k.val
    rw [hi, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]

/-- Off the DATA bad set, the footprint index `combIdx` avoids the footprint bad set
    `(accTopWrapBad).image bandEmbed` (via `bandEmbed_val` + cancelling the shared exponent tail). -/
theorem combIdx_notMem_bandEmbed (wE wM bits numWin numExpWin N cm y e : Nat)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin))
    (hD : D ∉ dataBadY wE wM bits numWin numExpWin N cm y) :
    combIdx wE wM bits numWin numExpWin e D
      ∉ (accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e) := by
  classical
  intro hcontra
  rw [Finset.mem_image] at hcontra
  obtain ⟨w, hw, hwe⟩ := hcontra
  apply hD
  have hval : (bandEmbed wE wM bits numWin numExpWin y e w : Nat)
      = (combIdx wE wM bits numWin numExpWin e D).val := congrArg Fin.val hwe
  rw [bandEmbed_val wE wM bits numWin numExpWin y e w] at hval
  have hcomb : (combIdx wE wM bits numWin numExpWin e D).val
      = D.val * 2 ^ (numExpWin * wE) + bitReverseVal (numExpWin * wE) e := rfl
  rw [hcomb] at hval
  have hcancel : (dataEnc wE wM bits numWin numExpWin y (w : Nat)).val * 2 ^ (numExpWin * wE)
      = D.val * 2 ^ (numExpWin * wE) := Nat.add_right_cancel hval
  have hDenc : (dataEnc wE wM bits numWin numExpWin y (w : Nat)).val = D.val :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hcancel
  rw [show D = dataEnc wE wM bits numWin numExpWin y (w : Nat) from Fin.ext hDenc.symm]
  exact Finset.mem_image_of_mem _ hw

/-- The physical post-state factors as `kron_vec (dataBand shifted by `S`) (|e⟩)` (via
    `ehWindowPassReduced_on_cosetBandState` + the per-representative `f_to_vec_footprint_kron`). -/
theorem physPost_eq_kron
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandState wE wM bits numWin numExpWin N cm 1 y e
    = kron_vec (dataBandState wE wM bits numWin numExpWin N cm 1 y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
        (expBasis (numExpWin * wE) e) := by
  rw [ehWindowPassReduced_on_cosetBandState wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget]
  unfold dataBandState
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [kron_vec_smul_left]
  congr 1
  exact f_to_vec_footprint_kron wE wM bits numWin numExpWin
    ((v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) y e

/-- The exponent basis `|e⟩` evaluated at its own bit-reversed index is `1`. -/
theorem expBasis_at_bitRev (ctrlBits e : Nat) :
    expBasis ctrlBits e ⟨bitReverseVal ctrlBits e, bitReverseVal_lt ctrlBits e⟩ 0 = 1 := by
  unfold expBasis
  rw [f_to_vec_lsb_testBit_eq_basis_bitReverse, basis_vector_apply, if_pos rfl]

/-- **★★ Deliverable D HEADLINE — the DATA-LEVEL off-bad agreement.**  On every DATA-register index
    `D ∉ dataBadY`, the physical data factor (`dataBand` shifted by the branch sum `S_e`) equals the
    ideal data factor (`dataBand` at reduced residue `(1+S_e)%N`).  Extracted from the LANDED footprint
    off-bad (`ehWindowPassReduced_onePass_coset_offBad_univ`) by evaluating at the combine index
    `combine D (bitRev e)` — the exponent factor `|e⟩(bitRev e) = 1` peels off, leaving the data
    equality.  No new Born algebra, no selected representative. -/
theorem dataBand_offBad
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin))
    (hD : D ∉ dataBadY wE wM bits numWin numExpWin N cm y) :
    dataBandState wE wM bits numWin numExpWin N cm 1 y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) D 0
      = dataBandState wE wM bits numWin numExpWin N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
          (fun v => v) D 0 := by
  classical
  have hkron_phys := physPost_eq_kron wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget
  obtain ⟨hoff, _, _⟩ := ehWindowPassReduced_onePass_coset_offBad_univ wE wM bits g_k N numWin
    numExpWin cm y e k hwM hk hwEM hb1 hN hnw hbudget
  have hoffi := hoff (combIdx wE wM bits numWin numExpWin e D)
    (combIdx_notMem_bandEmbed wE wM bits numWin numExpWin N cm y e D hD)
  rw [hkron_phys, cosetBandState_eq_kron,
      kron_vec_apply_at wE wM bits numWin numExpWin _ _ D
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (combIdx wE wM bits numWin numExpWin e D) rfl,
      kron_vec_apply_at wE wM bits numWin numExpWin _ _ D
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (combIdx wE wM bits numWin numExpWin e D) rfl,
      expBasis_at_bitRev, mul_one, mul_one] at hoffi
  exact hoffi

/-! ### Deliverable E — the literal pre-QFT `DataRelabelAgreeOff` on the actual reduced gate. -/

/-- The genuine gate action on the EXPONENT SUPERPOSITION, factored per branch as
    `∑_e c_e · kron_vec (dataBand shifted by S_e) (|e⟩)` (linearity + `physPost_eq_kron`). -/
theorem uc_eval_cosetBandExpSuper_eq_kronSum
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c
    = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
        kron_vec (dataBandState wE wM bits numWin numExpWin N cm 1 y e
            (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
          (expBasis (numExpWin * wE) e) := by
  unfold cosetBandExpSuper
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Matrix.mul_smul]
  congr 1
  exact physPost_eq_kron wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget

/-- **The kron-swap control marginal.**  After `cosetBandSwap`, a control-superposition of factored
    states `∑_e c_e · kron_vec (Adata e) (|e⟩)` reads at the consumer index `jointIdx h x y'` as
    `∑_e c_e · (Adata e (cast y') · |e⟩(x))` — permState linearity + the LANDED `jointIdx` bridge
    `permState_cosetBandSwap_kron_jointIdx`, per branch. -/
theorem permState_swap_kronSum_marginal (wE wM bits numWin numExpWin : Nat)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (c : ℕ → ℂ) (Adata : ℕ → Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ)
    (S : Finset ℕ) (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        ((∑ e ∈ S, c e • kron_vec (Adata e) (expBasis (numExpWin * wE) e)
          : Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ))
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ S, c e * (Adata e (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
          * expBasis (numExpWin * wE) e x 0) := by
  show (∑ e ∈ S, c e • kron_vec (Adata e) (expBasis (numExpWin * wE) e)
        : Matrix (Fin (2 ^ (eBaseDefault wE wM bits numWin + numExpWin * wE))) (Fin 1) ℂ)
      (cosetBandSwap wE wM bits numWin numExpWin
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y')) 0 = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  exact permState_cosetBandSwap_kron_jointIdx wE wM bits numWin numExpWin (Adata e)
    (expBasis (numExpWin * wE) e) hle x y'

/-- **The IDEAL exponent-control superposition** — per branch the reduced coset target `(1+S_e)%N`
    (`S_e ≡ (g_k^(window wE e k) % N)·y`).  Kept at the explicit `Matrix` type (not `QState`) so the
    `Finset.sum` synthesizes its `AddCommMonoid` cleanly before entering `permState`. -/
noncomputable def cosetBandIdealSuper (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
    cosetBandState wE wM bits numWin numExpWin N cm
      ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e

/-- The ideal superposition factored per branch as `∑_e c_e · kron_vec (dataBand at (1+S_e)%N) (|e⟩)`. -/
theorem cosetBandIdealSuper_eq_kronSum (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ) :
    cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
          kron_vec (dataBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v))
            (expBasis (numExpWin * wE) e) := by
  unfold cosetBandIdealSuper
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  exact cosetBandState_eq_kron wE wM bits numWin numExpWin N cm _ y e

/-- **★★★ Deliverable E HEADLINE — the literal pre-QFT `DataRelabelAgreeOff` on the ACTUAL reduced gate.**

    The genuine physical state `permState cosetBandSwap (uc_eval (Gate.toUCom … (ehWindowPassReduced …))
    · cosetBandExpSuper c)` (kron-swap of the actual gate on the exponent-control coset superposition)
    agrees, OFF the DATA-register bad set `dataBadY`, with the ideal control superposition of the reduced
    coset targets `∑_e c_e·|cosetBand((1+S_e)%N)⟩` (also kron-swapped), under the IDENTITY data relabel
    `σ = 1` — no data permutation is forced because the data encoding is control-independent
    (`dataBandState_e_indep`).  This is the literal `DataRelabelAgreeOff` predicate the control-QFT
    composition (`control_qft_summed_good_transfer`) consumes.

    Assembly (NO new gate, NO selected representative, NO divider): the gate reads the exponent register
    coherently, so `uc_eval` distributes over the control superposition by linearity
    (`uc_eval_cosetBandExpSuper_eq_kronSum`); the kron-swap control marginal
    (`permState_swap_kronSum_marginal`) reduces each side to a per-branch sum `∑_e c_e·(dataFactor_e(y')·
    |e⟩(x))`; and off `dataBadY` the physical and ideal data factors coincide branch-by-branch
    (`dataBand_offBad`). -/
theorem ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    DataRelabelAgreeOff (pow_dvd_pow 2 hle)
      (permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c))
      (permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c))
      1
      ((dataBadY wE wM bits numWin numExpWin N cm y).image
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm)) := by
  classical
  intro x y' hy'
  -- the data index `cast y'` lies off the DATA bad set (Fin.cast is a bijection)
  have hD : Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y'
      ∉ dataBadY wE wM bits numWin numExpWin N cm y := by
    intro hmem
    apply hy'
    have hround : Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') = y' := by
      apply Fin.ext; rfl
    rw [← hround]
    exact Finset.mem_image_of_mem _ hmem
  -- the physical control marginal
  have hLHS : permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm 1 y e
              (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
    rw [uc_eval_cosetBandExpSuper_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k c
      hwM hk hwEM hb1 hN hnw hbudget]
    exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
      (fun e => dataBandState wE wM bits numWin numExpWin N cm 1 y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
      (Finset.range ((2 ^ wE) ^ numExpWin)) x y'
  -- the ideal control marginal
  have hRHS : permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
    rw [cosetBandIdealSuper_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k c]
    exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
      (fun e => dataBandState wE wM bits numWin numExpWin N cm
        ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
        (fun v => v))
      (Finset.range ((2 ^ wE) ^ numExpWin)) x y'
  -- σ = 1 collapses `1 y'` to `y'`; then reduce both marginals and compare branch-by-branch
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [dataBand_offBad wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget
    (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') hD]

/-! ### ★★ Deliverable A — TOTAL bad-mass bounds for the round-24 states.

    `control_qft_summed_good_transfer` (EHSelectedRepOffBad) consumes, over ALL control outcomes `x`, the
    total bad masses `∑_x ∑_{y'∈badY} ‖ψ (jointIdx h x y')‖²`.  We bound both the physical and ideal
    round-24 states by `(∑_e ‖c e‖²)·numWin/2^cm`: the exponent basis collapses each marginal to a single
    branch `e = bitReverseVal ctrlBits x` (`expBasis_sum_collapse`), so `‖ψ_phys(jointIdx x y')‖² =
    ‖c(bitRev x)‖²·‖dataFactor_{bitRev x}(y')‖²`; the per-branch data mass over `dataBadY` equals the
    footprint Born mass over `accTopWrapBad.image bandEmbed` (`≤ numWin/2^cm`, the round-24 one-pass bound);
    and `∑_x ‖c(bitRev x)‖² = ∑_e ‖c e‖²` (bit-reversal is a bijection). -/

/-- The physical control marginal (round-24 `hLHS`, extracted): `permState`-swap of the actual gate on the
    exponent superposition reads at `jointIdx x y'` as `∑_e c_e·(dataFactor_e(y')·|e⟩(x))`. -/
theorem ehWindowPassReduced_physMarginal
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm 1 y e
              (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
  rw [uc_eval_cosetBandExpSuper_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k c
    hwM hk hwEM hb1 hN hnw hbudget]
  exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm 1 y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
    (Finset.range ((2 ^ wE) ^ numExpWin)) x y'

/-- The physical marginal COLLAPSED (`expBasis_sum_collapse`): a single branch `e = bitReverseVal ctrlBits x`
    survives, `‖ψ_phys(jointIdx x y')‖`-amplitude `= c(bitRev x)·dataFactor_{bitRev x}(y')`. -/
theorem ehWindowPassReduced_physMarginal_collapse
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal (numExpWin * wE) x.val)
        * dataBandState wE wM bits numWin numExpWin N cm 1 y (bitReverseVal (numExpWin * wE) x.val)
            (fun v => v + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin)
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0 := by
  rw [ehWindowPassReduced_physMarginal wE wM bits g_k N numWin numExpWin cm y k c
    hwM hk hwEM hb1 hN hnw hbudget hle x y',
    show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
  rw [show (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (dataBandState wE wM bits numWin numExpWin N cm 1 y e
              (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0))
        = ∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (expBasis (numExpWin * wE) e x 0)
            * (dataBandState wE wM bits numWin numExpWin N cm 1 y e
                (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
                (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse (numExpWin * wE) c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm 1 y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) x

/-- `dataEnc` is injective on the accumulator register (from `bandEmbed_injective` via `bandEmbed_val`
    at `e = 0`, where `bitReverseVal … 0 = 0`). -/
theorem dataEnc_injective (wE wM bits numWin numExpWin y : Nat) :
    Function.Injective (fun w : Fin (2 ^ bits) => dataEnc wE wM bits numWin numExpWin y w.val) := by
  intro w w' hww
  have hval : (bandEmbed wE wM bits numWin numExpWin y 0 w : Nat)
      = (bandEmbed wE wM bits numWin numExpWin y 0 w' : Nat) := by
    rw [bandEmbed_val wE wM bits numWin numExpWin y 0 w,
        bandEmbed_val wE wM bits numWin numExpWin y 0 w', congrArg Fin.val hww]
  exact bandEmbed_injective wE wM bits numWin numExpWin y 0 (Fin.ext hval)

/-- **The footprint Born mass over `accTopWrapBad.image bandEmbed` IS the data mass over `dataBadY`.**
    For any data factor `A`, `bornWeightOn (kron_vec A |e⟩) (accTopWrapBad.image bandEmbed) = ∑_{D∈dataBadY}
    ‖A D‖²` (reindex both images; `bandEmbed w = combIdx (dataEnc w) e` so `kron_vec_apply_at` peels the
    exponent factor `|e⟩(bitRev e) = 1`). -/
theorem kron_expBasis_bornWeight_eq_dataMass (wE wM bits numWin numExpWin N cm y e : Nat)
    (A : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ) :
    bornWeightOn (kron_vec A (expBasis (numExpWin * wE) e))
        ((accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e))
      = ∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y, Complex.normSq (A D 0) := by
  classical
  have h1 : bornWeightOn (kron_vec A (expBasis (numExpWin * wE) e))
        ((accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e))
      = ∑ w ∈ accTopWrapBad bits N cm numWin,
          Complex.normSq (kron_vec A (expBasis (numExpWin * wE) e)
            (bandEmbed wE wM bits numWin numExpWin y e w) 0) := by
    unfold bornWeightOn
    exact Finset.sum_image (fun w _ w' _ h => bandEmbed_injective wE wM bits numWin numExpWin y e h)
  have h2 : (∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y, Complex.normSq (A D 0))
      = ∑ w ∈ accTopWrapBad bits N cm numWin,
          Complex.normSq (A (dataEnc wE wM bits numWin numExpWin y w.val) 0) := by
    unfold dataBadY
    exact Finset.sum_image (fun w _ w' _ h => dataEnc_injective wE wM bits numWin numExpWin y h)
  rw [h1, h2]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [kron_vec_apply_at wE wM bits numWin numExpWin A (expBasis (numExpWin * wE) e)
        (dataEnc wE wM bits numWin numExpWin y (w : Nat))
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (bandEmbed wE wM bits numWin numExpWin y e w)
        (bandEmbed_val wE wM bits numWin numExpWin y e w),
      expBasis_at_bitRev, mul_one]

/-- The physical per-branch data mass over `dataBadY` is `≤ numWin/2^cm` (the round-24 one-pass physical
    bound, transported via `physPost_eq_kron` + `kron_expBasis_bornWeight_eq_dataMass`). -/
theorem dataFactorP_dataBadY_mass_le
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    (∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y,
        Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm 1 y e
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) D 0))
      ≤ (numWin : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass wE wM bits numWin numExpWin N cm y e
        (dataBandState wE wM bits numWin numExpWin N cm 1 y e
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)),
      ← physPost_eq_kron wE wM bits g_k N numWin numExpWin cm y e k
        hwM hk hwEM hb1 hN hnw hbudget]
  exact (ehWindowPassReduced_onePass_coset_offBad_univ wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget).2.1

/-- The ideal per-branch data mass over `dataBadY` is `≤ numWin/2^cm` (the round-24 one-pass ideal bound,
    transported via `cosetBandState_eq_kron` + `kron_expBasis_bornWeight_eq_dataMass`). -/
theorem dataFactorI_dataBadY_mass_le
    (wE wM bits g_k N numWin numExpWin cm y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    (∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y,
        Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
          (fun v => v) D 0))
      ≤ (numWin : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass wE wM bits numWin numExpWin N cm y e
        (dataBandState wE wM bits numWin numExpWin N cm
          ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
          (fun v => v)),
      ← cosetBandState_eq_kron wE wM bits numWin numExpWin N cm
        ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e]
  exact (ehWindowPassReduced_onePass_coset_offBad_univ wE wM bits g_k N numWin numExpWin cm y e k
    hwM hk hwEM hb1 hN hnw hbudget).2.2

/-- Reindex a sum over `badY = dataBadY.image (Fin.cast …)` (data indices in `Fin (full/m)`) back to a
    sum over `dataBadY` (data indices in `Fin (2^eBase)`) — `Fin.cast` is a bijection. -/
theorem sum_cast_badY_eq_dataBadY (wE wM bits numWin numExpWin N cm y : Nat)
    (F : Fin (2 ^ eBaseDefault wE wM bits numWin) → ℝ) :
    (∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
          (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        F (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y'))
      = ∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y, F D := by
  classical
  rw [Finset.sum_image (fun a _ b _ hab => by
    have := congrArg Fin.val hab; exact Fin.ext (by simpa using this))]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  rfl

/-- `∑_{x:Fin 2^ctrlBits} ‖c(bitReverseVal ctrlBits x)‖² = ∑_{e<2^ctrlBits} ‖c e‖²` — bit-reversal is an
    involutive bijection on `[0,2^ctrlBits)`. -/
theorem sum_normSq_bitReverse (ctrlBits : Nat) (c : ℕ → ℂ) :
    (∑ x : Fin (2 ^ ctrlBits), Complex.normSq (c (bitReverseVal ctrlBits x.val)))
      = ∑ e ∈ Finset.range (2 ^ ctrlBits), Complex.normSq (c e) := by
  rw [← Fin.sum_univ_eq_sum_range (fun e => Complex.normSq (c e)) (2 ^ ctrlBits)]
  have hσ : Function.Involutive
      (fun x : Fin (2 ^ ctrlBits) => (⟨bitReverseVal ctrlBits x.val, bitReverseVal_lt _ _⟩
        : Fin (2 ^ ctrlBits))) :=
    fun x => Fin.ext (bitReverseVal_involutive ctrlBits x.val x.isLt)
  exact Equiv.sum_comp hσ.toPerm (fun x => Complex.normSq (c (x : Nat)))

/-- **★★ Deliverable A (physical) — the TOTAL physical bad mass bound.**  Summed over ALL control
    outcomes `x` and the data bad set `badY = dataBadY.image (Fin.cast …)`, the round-24 physical state's
    Born mass on `badY` is `≤ (∑_e ‖c e‖²)·numWin/2^cm` — exactly the `hm1` shape
    `control_qft_summed_good_transfer` consumes. -/
theorem ehWindowPassReduced_onePass_pre_qft_phys_badMass
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowPassReduced wE wM bits g_k N numWin k))
                * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
  classical
  have hstep : ∀ (x : Fin (2 ^ (numExpWin * wE)))
      (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))),
      Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowPassReduced wE wM bits g_k N numWin k))
                * cosetBandExpSuper wE wM bits numWin numExpWin N cm 1 y c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
          * Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm 1 y
              (bitReverseVal (numExpWin * wE) x.val)
              (fun v => v + runningSum
                (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) := by
    intro x y'
    rw [ehWindowPassReduced_physMarginal_collapse wE wM bits g_k N numWin numExpWin cm y k c
      hwM hk hwEM hb1 hN hnw hbudget hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq _)
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
            * (∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
                Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm 1 y
                  (bitReverseVal (numExpWin * wE) x.val)
                  (fun v => v + runningSum
                    (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                    numWin)
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val)) * ((numWin : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_badY_eq_dataBadY wE wM bits numWin numExpWin N cm y
          (fun D => Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm 1 y
            (bitReverseVal (numExpWin * wE) x.val)
            (fun v => v + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin) D 0))]
        exact dataFactorP_dataBadY_mass_le wE wM bits g_k N numWin numExpWin cm y
          (bitReverseVal (numExpWin * wE) x.val) k hwM hk hwEM hb1 hN hnw hbudget
    _ = (∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))) * ((numWin : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)), Complex.normSq (c e)) * ((numWin : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]
    _ = (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
        rw [show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
        rw [mul_div_assoc]

/-- The ideal control marginal (round-24 `hRHS`, extracted). -/
theorem ehWindowPassReduced_idealMarginal
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
  rw [cosetBandIdealSuper_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k c]
  exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm
      ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e (fun v => v))
    (Finset.range ((2 ^ wE) ^ numExpWin)) x y'

/-- The ideal marginal COLLAPSED to the single surviving branch `e = bitReverseVal ctrlBits x`. -/
theorem ehWindowPassReduced_idealMarginal_collapse
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal (numExpWin * wE) x.val)
        * dataBandState wE wM bits numWin numExpWin N cm
            ((1 + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0 := by
  rw [ehWindowPassReduced_idealMarginal wE wM bits g_k N numWin numExpWin cm y k c hle x y',
    show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
  rw [show (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (dataBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0))
        = ∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (expBasis (numExpWin * wE) e x 0)
            * (dataBandState wE wM bits numWin numExpWin N cm
                ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
                (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse (numExpWin * wE) c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm
      ((1 + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
      (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) x

/-- **★★ Deliverable A (ideal) — the TOTAL ideal bad mass bound.**  Since `σ = 1`, `σ y' = y'`, so this is
    the `hm2` shape (`∑_x ∑_{y'∈badY} ‖ψ_ideal(jointIdx x y')‖² ≤ (∑_e ‖c e‖²)·numWin/2^cm`). -/
theorem ehWindowPassReduced_onePass_pre_qft_ideal_badMass
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : 1 + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
  classical
  have hstep : ∀ (x : Fin (2 ^ (numExpWin * wE)))
      (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))),
      Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (cosetBandIdealSuper wE wM bits g_k N numWin numExpWin cm y k c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
          * Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
              ((1 + runningSum
                (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) := by
    intro x y'
    rw [ehWindowPassReduced_idealMarginal_collapse wE wM bits g_k N numWin numExpWin cm y k c
      hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq _)
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
            * (∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
                Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
                  ((1 + runningSum
                    (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                    numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val)) * ((numWin : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_badY_eq_dataBadY wE wM bits numWin numExpWin N cm y
          (fun D => Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
            ((1 + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v) D 0))]
        exact dataFactorI_dataBadY_mass_le wE wM bits g_k N numWin numExpWin cm y
          (bitReverseVal (numExpWin * wE) x.val) k hwM hk hwEM hb1 hN hnw hbudget
    _ = (∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))) * ((numWin : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)), Complex.normSq (c e)) * ((numWin : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]
    _ = (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
        rw [show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
        rw [mul_div_assoc]

/-! ### ★★ Deliverable C — the ARBITRARY-BASE branch-residue generalization (`R e` instead of `1`).

    The fold over exponent windows chains passes: pass `k+1` consumes pass `k`'s reduced residue.  So the
    one-pass pre-QFT `DataRelabelAgreeOff` must start from a PER-BRANCH input residue `R e` (`< N`) and land
    at `(R e + S_e) % N`.  Every round-24 lemma below is re-proved with `r` (or `R e`) replacing the
    hardcoded `1`; `σ = 1` and the SAME control-independent `dataBadY` are kept (the data bad set is
    residue-independent).  Requires the base-`r` accumulator bridge
    `accMapState_shift_offBad_cosetState_univ_base` and `r < N`. -/

/-- Gate action on the coset-band input at ARBITRARY base residue `r` (base-`r` `on_cosetBandState`). -/
theorem ehWindowPassReduced_on_cosetBandState_R
    (wE wM bits g_k N numWin numExpWin cm y e k r : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : r + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandState wE wM bits numWin numExpWin N cm r y e
    = ∑ v ∈ cosetWindow (2 ^ bits) N cm r,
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
  obtain ⟨j, hj, hvval⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN v).mp hv
  have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
  rw [Nat.mod_eq_of_lt (by omega :
        (v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin
          < 2 ^ bits)]

/-- Base-`r` `physPost_eq_kron`. -/
theorem physPost_eq_kron_R
    (wE wM bits g_k N numWin numExpWin cm y e k r : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin)
    (hbudget : r + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandState wE wM bits numWin numExpWin N cm r y e
    = kron_vec (dataBandState wE wM bits numWin numExpWin N cm r y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
        (expBasis (numExpWin * wE) e) := by
  rw [ehWindowPassReduced_on_cosetBandState_R wE wM bits g_k N numWin numExpWin cm y e k r
    hwM hk hwEM hb1 hN hnw hbudget]
  unfold dataBandState
  rw [kron_sum_left]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [kron_vec_smul_left]
  congr 1
  exact f_to_vec_footprint_kron wE wM bits numWin numExpWin
    ((v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) y e

/-- Base-`r` control-independent one-pass off-bad (`accMapState_shift_offBad_cosetState_univ_base`). -/
theorem ehWindowPassReduced_onePass_coset_offBad_univ_R
    (wE wM bits g_k N numWin numExpWin cm y e k r : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hr : r < N)
    (hbudget : r + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    (∀ i, i ∉ (accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e) →
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
              (ehWindowPassReduced wE wM bits g_k N numWin k))
            * cosetBandState wE wM bits numWin numExpWin N cm r y e) i 0
          = cosetBandState wE wM bits numWin numExpWin N cm
              ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
              y e i 0)
    ∧ bornWeightOn
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandState wE wM bits numWin numExpWin N cm r y e)
        ((accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e))
        ≤ (numWin : ℝ) / 2 ^ cm
    ∧ bornWeightOn
        (cosetBandState wE wM bits numWin numExpWin N cm
          ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e)
        ((accTopWrapBad bits N cm numWin).image (bandEmbed wE wM bits numWin numExpWin y e))
        ≤ (numWin : ℝ) / 2 ^ cm := by
  classical
  have hrs := runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
    (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  obtain ⟨hag, hm1, hm2⟩ := accMapState_shift_offBad_cosetState_univ_base bits N cm r
    (runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) numWin hN hr hrs
  have hvyP : ∀ v ∈ cosetWindow (2 ^ bits) N cm r,
      (v : Nat) + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin
        < 2 ^ bits := by
    intro v hv
    obtain ⟨j, hj, hvval⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN v).mp hv
    have hjN : j * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
    omega
  have hvyI : ∀ v ∈ cosetWindow (2 ^ bits) N cm
      ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N),
      (v : Nat) < 2 ^ bits := fun v _ => v.isLt
  have hpost := ehWindowPassReduced_on_cosetBandState_R wE wM bits g_k N numWin numExpWin cm y e k r
    hwM hk hwEM hb1 hN hnw hbudget
  have hphys : ∀ w : Fin (2 ^ bits),
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandState wE wM bits numWin numExpWin N cm r y e)
        (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = accMapState bits N cm r
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
          w 0 := by
    intro w
    rw [hpost]
    exact cosetBand_sum_apply_embed wE wM bits numWin numExpWin N cm r y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
      hvyP w
  have hideal : ∀ w : Fin (2 ^ bits),
      cosetBandState wE wM bits numWin numExpWin N cm
          ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
          y e (bandEmbed wE wM bits numWin numExpWin y e w) 0
      = cosetState (2 ^ bits) N cm
          ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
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
      have hL := cosetBand_sum_apply_offEmbed wE wM bits numWin numExpWin N cm r y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) hvyP i hex
      have hR := cosetBand_sum_apply_offEmbed wE wM bits numWin numExpWin N cm
        ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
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
                * cosetBandState wE wM bits numWin numExpWin N cm r y e)
              (bandEmbed wE wM bits numWin numExpWin y e w) 0))
        = ∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq (accMapState bits N cm r
            (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
            w 0) := Finset.sum_congr rfl (fun w _ => by rw [hphys w])
      _ ≤ (numWin : ℝ) / 2 ^ cm := hm1
  · show (∑ i ∈ (accTopWrapBad bits N cm numWin).image
        (bandEmbed wE wM bits numWin numExpWin y e), Complex.normSq _) ≤ _
    rw [Finset.sum_image
          (fun w _ w' _ h => bandEmbed_injective wE wM bits numWin numExpWin y e h)]
    calc (∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq
            (cosetBandState wE wM bits numWin numExpWin N cm
              ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
              y e (bandEmbed wE wM bits numWin numExpWin y e w) 0))
        = ∑ w ∈ accTopWrapBad bits N cm numWin, Complex.normSq (cosetState (2 ^ bits) N cm
            ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N)
            w 0) := Finset.sum_congr rfl (fun w _ => by rw [hideal w])
      _ ≤ (numWin : ℝ) / 2 ^ cm := hm2

/-- Base-`r` data-level off-bad. -/
theorem dataBand_offBad_R
    (wE wM bits g_k N numWin numExpWin cm y e k r : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hr : r < N)
    (hbudget : r + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (D : Fin (2 ^ eBaseDefault wE wM bits numWin))
    (hD : D ∉ dataBadY wE wM bits numWin numExpWin N cm y) :
    dataBandState wE wM bits numWin numExpWin N cm r y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) D 0
      = dataBandState wE wM bits numWin numExpWin N cm
          ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
          (fun v => v) D 0 := by
  classical
  have hkron_phys := physPost_eq_kron_R wE wM bits g_k N numWin numExpWin cm y e k r
    hwM hk hwEM hb1 hN hnw hbudget
  obtain ⟨hoff, _, _⟩ := ehWindowPassReduced_onePass_coset_offBad_univ_R wE wM bits g_k N numWin
    numExpWin cm y e k r hwM hk hwEM hb1 hN hnw hr hbudget
  have hoffi := hoff (combIdx wE wM bits numWin numExpWin e D)
    (combIdx_notMem_bandEmbed wE wM bits numWin numExpWin N cm y e D hD)
  rw [hkron_phys, cosetBandState_eq_kron,
      kron_vec_apply_at wE wM bits numWin numExpWin _ _ D
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (combIdx wE wM bits numWin numExpWin e D) rfl,
      kron_vec_apply_at wE wM bits numWin numExpWin _ _ D
        ⟨bitReverseVal (numExpWin * wE) e, bitReverseVal_lt _ _⟩
        (combIdx wE wM bits numWin numExpWin e D) rfl,
      expBasis_at_bitRev, mul_one, mul_one] at hoffi
  exact hoffi

/-- **The PER-BRANCH-RESIDUE exponent superposition input** (branch `e` starts at reduced residue `R e`). -/
noncomputable def cosetBandExpSuperR (wE wM bits numWin numExpWin N cm y : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
    cosetBandState wE wM bits numWin numExpWin N cm (R e) y e

/-- **The per-branch-residue IDEAL superposition** (branch `e` lands at `(R e + S_e) % N`). -/
noncomputable def cosetBandIdealSuperR (wE wM bits g_k N numWin numExpWin cm y k : Nat)
    (R : ℕ → ℕ) (c : ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
    cosetBandState wE wM bits numWin numExpWin N cm
      ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e

/-- Base-`R` linearised gate action (per-branch `physPost_eq_kron_R` under a uniform budget `N + …`). -/
theorem uc_eval_cosetBandExpSuperR_eq_kronSum
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (ehWindowPassReduced wE wM bits g_k N numWin k))
      * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c
    = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
        kron_vec (dataBandState wE wM bits numWin numExpWin N cm (R e) y e
            (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
          (expBasis (numExpWin * wE) e) := by
  unfold cosetBandExpSuperR
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Matrix.mul_smul]
  congr 1
  exact physPost_eq_kron_R wE wM bits g_k N numWin numExpWin cm y e k (R e)
    hwM hk hwEM hb1 hN hnw (by have := hR e; omega)

/-- The per-branch-residue ideal superposition factored (`cosetBandState_eq_kron` per branch). -/
theorem cosetBandIdealSuperR_eq_kronSum
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ) :
    cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e •
          kron_vec (dataBandState wE wM bits numWin numExpWin N cm
              ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v))
            (expBasis (numExpWin * wE) e) := by
  unfold cosetBandIdealSuperR
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr 1
  exact cosetBandState_eq_kron wE wM bits numWin numExpWin N cm _ y e

/-! ### ★★ Deliverable A_R — arbitrary-base TOTAL bad-mass bounds (for `cosetBandExpSuperR`/`…IdealSuperR`).

    The `_R` mirror of the round-25 total-mass bounds: over a per-branch input residue `R e < N` (the fold's
    carried residue), the physical/ideal round-`R` states' total Born mass on `badY = dataBadY.image cast`
    is `≤ (∑_e ‖c e‖²)·numWin/2^cm` — the `hm1/hm2` shape needed for a compositional multiply-chain
    transfer.  Same collapse + per-branch data-mass chain, now at residue `R e` via the `_R` one-pass
    off-bad and `physPost_eq_kron_R`. -/

/-- The physical `_R` control marginal (branch-residue `R e`). -/
theorem ehWindowPassReduced_physMarginal_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm (R e) y e
              (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
  rw [uc_eval_cosetBandExpSuperR_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k R c
    hwM hk hwEM hb1 hN hnw hR hbudget]
  exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm (R e) y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
    (Finset.range ((2 ^ wE) ^ numExpWin)) x y'

/-- The physical `_R` marginal COLLAPSED (`expBasis_sum_collapse`). -/
theorem ehWindowPassReduced_physMarginal_collapse_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal (numExpWin * wE) x.val)
        * dataBandState wE wM bits numWin numExpWin N cm (R (bitReverseVal (numExpWin * wE) x.val)) y
            (bitReverseVal (numExpWin * wE) x.val)
            (fun v => v + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin)
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0 := by
  rw [ehWindowPassReduced_physMarginal_R wE wM bits g_k N numWin numExpWin cm y k R c
    hwM hk hwEM hb1 hN hnw hR hbudget hle x y',
    show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
  rw [show (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (dataBandState wE wM bits numWin numExpWin N cm (R e) y e
              (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0))
        = ∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (expBasis (numExpWin * wE) e x 0)
            * (dataBandState wE wM bits numWin numExpWin N cm (R e) y e
                (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
                (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse (numExpWin * wE) c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm (R e) y e
      (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) x

/-- The ideal `_R` marginal COLLAPSED. -/
theorem ehWindowPassReduced_idealMarginal_collapse_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (x : Fin (2 ^ (numExpWin * wE)))
    (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))) :
    permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = c (bitReverseVal (numExpWin * wE) x.val)
        * dataBandState wE wM bits numWin numExpWin N cm
            ((R (bitReverseVal (numExpWin * wE) x.val) + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0 := by
  rw [show permState (cosetBandSwap wE wM bits numWin numExpWin)
          (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c)
          (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
        = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
            c e * (dataBandState wE wM bits numWin numExpWin N cm
                ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
                (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
              * expBasis (numExpWin * wE) e x 0)
      from by
        rw [cosetBandIdealSuperR_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k R c]
        exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
          (fun e => dataBandState wE wM bits numWin numExpWin N cm
            ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
            (fun v => v))
          (Finset.range ((2 ^ wE) ^ numExpWin)) x y',
    show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
  rw [show (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (dataBandState wE wM bits numWin numExpWin N cm
              ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0))
        = ∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
          c e * (expBasis (numExpWin * wE) e x 0)
            * (dataBandState wE wM bits numWin numExpWin N cm
                ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
                (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)
        from Finset.sum_congr rfl (fun e _ => by ring)]
  exact expBasis_sum_collapse (numExpWin * wE) c
    (fun e => dataBandState wE wM bits numWin numExpWin N cm
      ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
      (fun v => v) (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) x

/-- The physical per-branch data mass at residue `r < N` (`_R` of `dataFactorP_dataBadY_mass_le`). -/
theorem dataFactorP_dataBadY_mass_le_R
    (wE wM bits g_k N numWin numExpWin cm y e k r : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hr : r < N)
    (hbudget : r + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    (∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y,
        Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm r y e
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) D 0))
      ≤ (numWin : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass wE wM bits numWin numExpWin N cm y e
        (dataBandState wE wM bits numWin numExpWin N cm r y e
          (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)),
      ← physPost_eq_kron_R wE wM bits g_k N numWin numExpWin cm y e k r
        hwM hk hwEM hb1 hN hnw hbudget]
  exact (ehWindowPassReduced_onePass_coset_offBad_univ_R wE wM bits g_k N numWin numExpWin cm y e k r
    hwM hk hwEM hb1 hN hnw hr hbudget).2.1

/-- The ideal per-branch data mass at residue `(r+S)%N` (`_R` of `dataFactorI_dataBadY_mass_le`). -/
theorem dataFactorI_dataBadY_mass_le_R
    (wE wM bits g_k N numWin numExpWin cm y e k r : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hr : r < N)
    (hbudget : r + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits) :
    (∑ D ∈ dataBadY wE wM bits numWin numExpWin N cm y,
        Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
          ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
          (fun v => v) D 0))
      ≤ (numWin : ℝ) / 2 ^ cm := by
  rw [← kron_expBasis_bornWeight_eq_dataMass wE wM bits numWin numExpWin N cm y e
        (dataBandState wE wM bits numWin numExpWin N cm
          ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
          (fun v => v)),
      ← cosetBandState_eq_kron wE wM bits numWin numExpWin N cm
        ((r + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e]
  exact (ehWindowPassReduced_onePass_coset_offBad_univ_R wE wM bits g_k N numWin numExpWin cm y e k r
    hwM hk hwEM hb1 hN hnw hr hbudget).2.2

/-- **★★ Deliverable A_R (physical) — the TOTAL physical `_R` bad mass bound** (`hm1` shape at residue `R`). -/
theorem ehWindowPassReduced_onePass_pre_qft_phys_badMass_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowPassReduced wE wM bits g_k N numWin k))
                * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
  classical
  have hstep : ∀ (x : Fin (2 ^ (numExpWin * wE)))
      (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))),
      Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
                  (ehWindowPassReduced wE wM bits g_k N numWin k))
                * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
          * Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
              (R (bitReverseVal (numExpWin * wE) x.val)) y (bitReverseVal (numExpWin * wE) x.val)
              (fun v => v + runningSum
                (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) := by
    intro x y'
    rw [ehWindowPassReduced_physMarginal_collapse_R wE wM bits g_k N numWin numExpWin cm y k R c
      hwM hk hwEM hb1 hN hnw hR hbudget hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq _)
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
            * (∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
                Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
                  (R (bitReverseVal (numExpWin * wE) x.val)) y (bitReverseVal (numExpWin * wE) x.val)
                  (fun v => v + runningSum
                    (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                    numWin)
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val)) * ((numWin : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_badY_eq_dataBadY wE wM bits numWin numExpWin N cm y
          (fun D => Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
            (R (bitReverseVal (numExpWin * wE) x.val)) y (bitReverseVal (numExpWin * wE) x.val)
            (fun v => v + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin) D 0))]
        exact dataFactorP_dataBadY_mass_le_R wE wM bits g_k N numWin numExpWin cm y
          (bitReverseVal (numExpWin * wE) x.val) k (R (bitReverseVal (numExpWin * wE) x.val))
          hwM hk hwEM hb1 hN hnw (hR _) (by have := hR (bitReverseVal (numExpWin * wE) x.val); omega)
    _ = (∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))) * ((numWin : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)), Complex.normSq (c e)) * ((numWin : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]
    _ = (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
        rw [show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
        rw [mul_div_assoc]

/-- **★★ Deliverable A_R (ideal) — the TOTAL ideal `_R` bad mass bound** (`hm2` shape at residue `R`; σ=1). -/
theorem ehWindowPassReduced_onePass_pre_qft_ideal_badMass_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
  classical
  have hstep : ∀ (x : Fin (2 ^ (numExpWin * wE)))
      (y' : Fin (2 ^ expTopIdx wE wM bits numWin numExpWin / 2 ^ (numExpWin * wE))),
      Complex.normSq
          (permState (cosetBandSwap wE wM bits numWin numExpWin)
              (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c)
            (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0)
        = Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
          * Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
              ((R (bitReverseVal (numExpWin * wE) x.val) + runningSum
                (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0) := by
    intro x y'
    rw [ehWindowPassReduced_idealMarginal_collapse_R wE wM bits g_k N numWin numExpWin cm y k R c
      hle x y', Complex.normSq_mul]
  calc (∑ x : Fin (2 ^ (numExpWin * wE)),
        ∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
            (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
        Complex.normSq _)
      = ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))
            * (∑ y' ∈ (dataBadY wE wM bits numWin numExpWin N cm y).image
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm),
                Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
                  ((R (bitReverseVal (numExpWin * wE) x.val) + runningSum
                    (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
                    numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v)
                  (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0)) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y' _ => hstep x y'))
    _ ≤ ∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val)) * ((numWin : ℝ) / 2 ^ cm) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
        rw [sum_cast_badY_eq_dataBadY wE wM bits numWin numExpWin N cm y
          (fun D => Complex.normSq (dataBandState wE wM bits numWin numExpWin N cm
            ((R (bitReverseVal (numExpWin * wE) x.val) + runningSum
              (cosetWindowConst (g_k ^ window wE (bitReverseVal (numExpWin * wE) x.val) k % N) N wM y)
              numWin) % N) y (bitReverseVal (numExpWin * wE) x.val) (fun v => v) D 0))]
        exact dataFactorI_dataBadY_mass_le_R wE wM bits g_k N numWin numExpWin cm y
          (bitReverseVal (numExpWin * wE) x.val) k (R (bitReverseVal (numExpWin * wE) x.val))
          hwM hk hwEM hb1 hN hnw (hR _) (by have := hR (bitReverseVal (numExpWin * wE) x.val); omega)
    _ = (∑ x : Fin (2 ^ (numExpWin * wE)),
          Complex.normSq (c (bitReverseVal (numExpWin * wE) x.val))) * ((numWin : ℝ) / 2 ^ cm) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)), Complex.normSq (c e)) * ((numWin : ℝ) / 2 ^ cm) := by
        rw [sum_normSq_bitReverse]
    _ = (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (numWin : ℝ) / 2 ^ cm := by
        rw [show (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) from by rw [← pow_mul, Nat.mul_comm]]
        rw [mul_div_assoc]

/-- **★★★ Deliverable C HEADLINE — the branch-residue pre-QFT `DataRelabelAgreeOff_R`.**  Starting from a
    PER-BRANCH input residue `R e < N` (the fold's carried reduced residue), the actual reduced gate agrees,
    off the SAME control-independent `dataBadY`, with the ideal control superposition at reduced residues
    `(R e + S_e) % N`, under the IDENTITY relabel `σ = 1`.  This is the composable step the fold consumes:
    pass `k+1` feeds pass `k`'s output residue `R'` back in as `R`. -/
theorem ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff_R
    (wE wM bits g_k N numWin numExpWin cm y k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    DataRelabelAgreeOff (pow_dvd_pow 2 hle)
      (permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c))
      (permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c))
      1
      ((dataBadY wE wM bits numWin numExpWin N cm y).image
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm)) := by
  classical
  intro x y' hy'
  have hD : Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y'
      ∉ dataBadY wE wM bits numWin numExpWin N cm y := by
    intro hmem
    apply hy'
    have hround : Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm
        (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') = y' := by
      apply Fin.ext; rfl
    rw [← hround]
    exact Finset.mem_image_of_mem _ hmem
  have hLHS : permState (cosetBandSwap wE wM bits numWin numExpWin)
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowPassReduced wE wM bits g_k N numWin k))
          * cosetBandExpSuperR wE wM bits numWin numExpWin N cm y R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm (R e) y e
              (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
    rw [uc_eval_cosetBandExpSuperR_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k R c
      hwM hk hwEM hb1 hN hnw hR hbudget]
    exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
      (fun e => dataBandState wE wM bits numWin numExpWin N cm (R e) y e
        (fun v => v + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin))
      (Finset.range ((2 ^ wE) ^ numExpWin)) x y'
  have hRHS : permState (cosetBandSwap wE wM bits numWin numExpWin)
        (cosetBandIdealSuperR wE wM bits g_k N numWin numExpWin cm y k R c)
        (FormalRV.SQIRPort.ApproxTransfer.jointIdx (pow_dvd_pow 2 hle) x y') 0
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          c e * (dataBandState wE wM bits numWin numExpWin N cm
              ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
              (fun v => v)
              (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') 0
            * expBasis (numExpWin * wE) e x 0) := by
    rw [cosetBandIdealSuperR_eq_kronSum wE wM bits g_k N numWin numExpWin cm y k R c]
    exact permState_swap_kronSum_marginal wE wM bits numWin numExpWin hle c
      (fun e => dataBandState wE wM bits numWin numExpWin N cm
        ((R e + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % N) y e
        (fun v => v))
      (Finset.range ((2 ^ wE) ^ numExpWin)) x y'
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [dataBand_offBad_R wE wM bits g_k N numWin numExpWin cm y e k (R e)
    hwM hk hwEM hb1 hN hnw (hR e) (by have := hR e; omega)
    (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin) y') hD]

#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_on_cosetBandState_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.physPost_eq_kron_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_coset_offBad_univ_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataBand_offBad_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.uc_eval_cosetBandExpSuperR_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandIdealSuperR_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_physMarginal_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_physMarginal_collapse_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_idealMarginal_collapse_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataFactorP_dataBadY_mass_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataFactorI_dataBadY_mass_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_phys_badMass_R
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_ideal_badMass_R

#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_physMarginal
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_physMarginal_collapse
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataEnc_injective
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.kron_expBasis_bornWeight_eq_dataMass
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataFactorP_dataBadY_mass_le
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataFactorI_dataBadY_mass_le
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.sum_cast_badY_eq_dataBadY
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.sum_normSq_bitReverse
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_phys_badMass
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_idealMarginal
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_idealMarginal_collapse
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_ideal_badMass

/-! ### ★★ Deliverable D — the FOLDED reduced exponent-window oracle (a real `Gate.seq`/`List.range` fold).

    `foldedExpPass … t` sequences the actual reduced gate `ehWindowPassReduced` over exponent windows
    `k = 0 … t-1`.  Its CLASSICAL action (`foldedExpPass_roundTrip`) and its genuine `uc_eval` on a basis
    footprint (`foldedExpPass_uc_eval_on_basis`) are the ADDITIVE accumulation `foldAccMod` of the per-window
    shifts — proved by induction (`foldedExpPass_succ` + `Gate.applyNat_seq` + per-pass
    `ehWindowPassReduced_roundTrip`), i.e. the actual folded gate realises the recursive residue `foldResidue`
    (Deliverable E connects the arithmetic).  NB: this is the ADD fold (each pass reads the FIXED multiplicand
    register), so it accumulates `1 + ∑_k S_k`, NOT the modexp product — see Deliverable E. -/

/-- The folded reduced exponent-window oracle: `ehWindowPassReduced` sequenced over `k = 0 … t-1` via
    `Gate.seq` (a genuine `List.range` fold, the same shape as `expWindowPassOf`). -/
noncomputable def foldedExpPass (wE wM bits : Nat) (gSchedule : ℕ → ℕ) (N numWin t : Nat) : Gate :=
  (List.range t).foldl
    (fun g k => Gate.seq g (ehWindowPassReduced wE wM bits (gSchedule k) N numWin k)) Gate.I

theorem foldedExpPass_succ (wE wM bits : Nat) (gSchedule : ℕ → ℕ) (N numWin t : Nat) :
    foldedExpPass wE wM bits gSchedule N numWin (t + 1)
      = Gate.seq (foldedExpPass wE wM bits gSchedule N numWin t)
          (ehWindowPassReduced wE wM bits (gSchedule t) N numWin t) := by
  unfold foldedExpPass
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The classical (mod `2^bits`) accumulator recursion the folded gate realises. -/
def foldAccMod (bits : Nat) (S : ℕ → ℕ) (base : Nat) : Nat → Nat
  | 0 => base
  | t + 1 => (foldAccMod bits S base t + S t) % 2 ^ bits

/-- **The recursive IDEAL residue** (Deliverable D; ADDITIVE, mod `N`): `R 0 = 1`,
    `R (t+1) = (R t + S_t) % N` with the per-window shift `S_t = runningSum (cosetWindowConst
    ((gSchedule t)^(window wE e t) % N) N wM y) numWin`. -/
def foldResidue (wE wM : Nat) (gSchedule : ℕ → ℕ) (N numWin y e : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => (foldResidue wE wM gSchedule N numWin y e t
      + runningSum (cosetWindowConst ((gSchedule t) ^ window wE e t % N) N wM y) numWin) % N

/-- **★★ Deliverable D — the folded gate's CLASSICAL action (the additive accumulation).** -/
theorem foldedExpPass_roundTrip (wE wM bits : Nat) (gSchedule : ℕ → ℕ)
    (N numWin numExpWin acc₀ y e : Nat) (hwM : 0 < wM) (t : Nat) (ht : t ≤ numExpWin) :
    Gate.applyNat (foldedExpPass wE wM bits gSchedule N numWin t)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          (foldAccMod bits
            (fun k => runningSum (cosetWindowConst ((gSchedule k) ^ window wE e k % N) N wM y) numWin)
            acc₀ t) y e := by
  induction t with
  | zero => simp only [foldedExpPass, List.range_zero, List.foldl_nil, Gate.applyNat_I, foldAccMod]
  | succ t ih =>
    rw [foldedExpPass_succ, Gate.applyNat_seq, ih (by omega),
        ehWindowPassReduced_roundTrip wE wM bits (gSchedule t) N numWin numExpWin
          (foldAccMod bits (fun k => runningSum (cosetWindowConst ((gSchedule k) ^ window wE e k % N)
            N wM y) numWin) acc₀ t) y e t hwM (by omega)]
    rfl

/-- The folded gate is well-typed at the footprint dimension (`Gate.WellTyped` is `∧`-closed over `seq`). -/
theorem foldedExpPass_wellTyped (wE wM bits : Nat) (gSchedule : ℕ → ℕ) (N numWin numExpWin t : Nat)
    (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (ht : t ≤ numExpWin) :
    Gate.WellTyped (expTopIdx wE wM bits numWin numExpWin)
      (foldedExpPass wE wM bits gSchedule N numWin t) := by
  induction t with
  | zero =>
    simp only [foldedExpPass, List.range_zero, List.foldl_nil]
    show 0 < expTopIdx wE wM bits numWin numExpWin
    have hd : expTopIdx wE wM bits numWin numExpWin
        = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM + numExpWin * wE := rfl
    omega
  | succ t ih =>
    rw [foldedExpPass_succ]
    exact ⟨ih (by omega), expWindowPassOf_cuccaro_wellTyped wE wM bits numWin numExpWin
      (expTableModN (gSchedule t) N wM) t _ hwEM hb1 (by omega) (le_refl _)⟩

/-- **★★ Deliverable D — the folded gate's genuine `uc_eval` on a basis footprint** = the additive
    accumulation basis state (`uc_eval_toUCom_acts_on_basis` + `foldedExpPass_roundTrip`). -/
theorem foldedExpPass_uc_eval_on_basis (wE wM bits : Nat) (gSchedule : ℕ → ℕ)
    (N numWin numExpWin acc₀ y e : Nat) (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (t : Nat) (ht : t ≤ numExpWin) :
    uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
        (foldedExpPass wE wM bits gSchedule N numWin t))
      * f_to_vec (expTopIdx wE wM bits numWin numExpWin)
          (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
    = f_to_vec (expTopIdx wE wM bits numWin numExpWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          (foldAccMod bits
            (fun k => runningSum (cosetWindowConst ((gSchedule k) ^ window wE e k % N) N wM y) numWin)
            acc₀ t) y e) := by
  rw [FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis _ _
        (foldedExpPass_wellTyped wE wM bits gSchedule N numWin numExpWin t hwEM hb1 ht) _,
      foldedExpPass_roundTrip wE wM bits gSchedule N numWin numExpWin acc₀ y e hwM t ht]

/-! ### ★ Deliverable E — the arithmetic target bridge (HONEST ISOLATION of the additive/multiplicative gap).

    The plain `Gate.seq` fold ADDS `S_k ≡ a_k·y (mod N)` (`foldShift_modEq_mul`, `a_k =
    (gSchedule k)^(window wE e k) % N`) to a shared accumulator each pass — every pass reads the SAME fixed
    multiplicand register `y`.  So its residue is the ADDITIVE `foldResidue numExpWin e =
    (1 + ∑_{k} S_k) % N ≡ (1 + y·∑_k a_k) (mod N)` (`foldResidue_succ_eq_sum_mod`).  The paper group target
    is the MULTIPLICATIVE `(g^e·y) % N = (y·∏_k a_k) % N` (with `gSchedule k = g^(2^(k·wE))`,
    `∏_k a_k = g^e`).  Additive ≠ multiplicative: `additive_ne_multiplicative_witness` exhibits `(1+∑) ≠ ∏`
    already for two windows.  So a plain `Gate.seq` fold of `ehWindowPassReduced` does NOT compute modexp;
    that requires the MULTIPLY chain (swap+uncompute between passes, feeding pass `k`'s output back as pass
    `k+1`'s multiplicand — the `gidneyInPlaceWithSwap` structure), which is a DIFFERENT composition.  For EH
    the target is `(g^e₁·y_inv^e₂) % N` (`EkeraHastadFaithfulOracleWeld.ehModexpGroupTarget`), i.e. TWO
    multiply chains with the second base `y_inv`, entering the same way. -/

/-- The additive collapse: `foldResidue (t+1) = (1 + ∑_{k≤t} S_k) % N` (nested mod-`N` collapse). -/
theorem foldResidue_succ_eq_sum_mod (wE wM : Nat) (gSchedule : ℕ → ℕ) (N numWin y e : Nat)
    (t : Nat) :
    foldResidue wE wM gSchedule N numWin y e (t + 1)
      = (1 + ∑ k ∈ Finset.range (t + 1),
          runningSum (cosetWindowConst ((gSchedule k) ^ window wE e k % N) N wM y) numWin) % N := by
  induction t with
  | zero => simp [foldResidue, Finset.sum_range_one]
  | succ t ih =>
    have hrec : foldResidue wE wM gSchedule N numWin y e (t + 1 + 1)
        = (foldResidue wE wM gSchedule N numWin y e (t + 1)
          + runningSum (cosetWindowConst ((gSchedule (t + 1)) ^ window wE e (t + 1) % N) N wM y)
              numWin) % N := rfl
    rw [hrec, ih]
    conv_rhs => rw [Finset.sum_range_succ, ← add_assoc]
    exact (Nat.mod_modEq _ N).add_right _

/-- The per-window shift is (mod `N`) the modular multiply `a·y` (via `idealAcc_cosetWindowConst`
    + `idealAcc_modEq_runningSum`); `a = (gSchedule k)^(window wE e k) % N`. -/
theorem foldShift_modEq_mul (a N wM numWin y : Nat) (hN : 0 < N) (hy : y < (2 ^ wM) ^ numWin) :
    runningSum (cosetWindowConst (a % N) N wM y) numWin % N = (a % N * y) % N := by
  rw [← idealAcc_modEq_runningSum N (cosetWindowConst (a % N) N wM y) numWin,
      idealAcc_cosetWindowConst (a % N) N wM numWin y hN hy, Nat.mod_mod]

/-- **★ Deliverable E — the NON-VACUOUS isolation.**  The additive fold value `(1 + ∑_k a_k) % N` differs
    from the modexp product `(∏_k a_k) % N` already for two equal windows (`a ≡ 2`, `N = 7`: `5 ≠ 4`).  This
    is the precise blocker: `foldResidue` (Deliverable D's actual folded-gate residue) is ADDITIVE, whereas
    the paper target `(g^e·y) % N` is MULTIPLICATIVE — the plain `Gate.seq` fold cannot bridge the two. -/
theorem additive_ne_multiplicative_witness :
    ∃ (a : ℕ → ℕ) (N : ℕ), 0 < N
      ∧ (1 + ∑ k ∈ Finset.range 2, a k) % N ≠ (∏ k ∈ Finset.range 2, a k) % N := by
  refine ⟨fun _ => 2, 7, by norm_num, ?_⟩
  decide

#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldedExpPass_uc_eval_on_basis
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldResidue_succ_eq_sum_mod
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.foldShift_modEq_mul
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.additive_ne_multiplicative_witness

/-! ### ★★ Deliverable E (this round) — the MULTIPLICATIVE recurrence arithmetic target `g^e % N`.

    The additive `foldResidue` is the wrong recurrence (guardrail, round 25).  The MODEXP oracle carries a
    MULTIPLICATIVE residue: `mulResidue 0 = 1`, `mulResidue (k+1) = (mulResidue k · a_k) % N` with
    `a_k = (gSchedule k)^(window wE e k)`.  With `gSchedule k = g^(2^(wE·k))` this computes `g^e % N` — the
    paper group target — via `WindowedArith.windowed_exp_modProduct` (the multiplicative windowed-exp
    identity `∏_i g^(window·2^) ≡ g^e (mod N)`).  This is the arithmetic a real multiplicative in-place /
    swap chain must realise (Deliverable C/D); here it is proved as pure `Nat` arithmetic. -/

/-- The MULTIPLICATIVE per-window residue recurrence (mod `N`): `R 0 = 1`, `R (k+1) = (R k · a_k) % N`. -/
def mulResidue (wE : Nat) (gSchedule : ℕ → ℕ) (N e : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (mulResidue wE gSchedule N e k * (gSchedule k) ^ window wE e k) % N

/-- The nested-mod multiplicative residue equals the reduced product `(∏_{k<t} a_k) % N`. -/
theorem mulResidue_eq_prod_mod (wE : Nat) (gSchedule : ℕ → ℕ) (N e : Nat) (t : Nat) :
    mulResidue wE gSchedule N e t % N
      = (∏ k ∈ Finset.range t, (gSchedule k) ^ window wE e k) % N := by
  induction t with
  | zero => simp [mulResidue]
  | succ t ih =>
    show (mulResidue wE gSchedule N e t * (gSchedule t) ^ window wE e t % N) % N = _
    rw [Nat.mod_mod, Finset.prod_range_succ, Nat.mul_mod, ih, ← Nat.mul_mod]

/-- **★★ Deliverable E — the multiplicative recurrence computes `g^e % N`.**  With the per-window base
    schedule `gSchedule k = g^(2^(wE·k)) = g^((2^wE)^k)`, `mulResidue numExpWin e = g^e % N` for
    `numExpWin > 0` and `e < (2^wE)^numExpWin` — the paper group target.  (For the EH two-register oracle the
    target is `(g^e₁ · y_inv^e₂) % N`: a SECOND multiplicative chain with base schedule `y_inv^(2^(wE·k))`
    over the second exponent register, composed the same way — `(A·B) % N` where `A = g^e₁ % N`,
    `B = y_inv^e₂ % N`.) -/
theorem mulResidue_eq_modpow (wE g N e numExpWin : Nat) (hN : 0 < N)
    (hnum : 0 < numExpWin) (he : e < (2 ^ wE) ^ numExpWin) :
    mulResidue wE (fun k => g ^ ((2 ^ wE) ^ k)) N e numExpWin = g ^ e % N := by
  obtain ⟨t, rfl⟩ : ∃ t, numExpWin = t + 1 := ⟨numExpWin - 1, by omega⟩
  have hlt : mulResidue wE (fun k => g ^ ((2 ^ wE) ^ k)) N e (t + 1) < N := by
    show (mulResidue wE (fun k => g ^ ((2 ^ wE) ^ k)) N e t
        * (g ^ ((2 ^ wE) ^ t)) ^ window wE e t) % N < N
    exact Nat.mod_lt _ hN
  have key := mulResidue_eq_prod_mod wE (fun k => g ^ ((2 ^ wE) ^ k)) N e (t + 1)
  rw [Nat.mod_eq_of_lt hlt] at key
  rw [key, show (∏ k ∈ Finset.range (t + 1), (g ^ ((2 ^ wE) ^ k)) ^ window wE e k)
        = ∏ k ∈ Finset.range (t + 1), g ^ (window wE e k * (2 ^ wE) ^ k)
      from Finset.prod_congr rfl (fun k _ => by rw [← pow_mul]; exact congrArg (g ^ ·) (Nat.mul_comm _ _)),
    Finset.prod_nat_mod, FormalRV.Shor.WindowedArith.windowed_exp_modProduct wE (t + 1) g N e he]

#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.mulResidue_eq_prod_mod
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.mulResidue_eq_modpow

#verify_clean FormalRV.Shor.WindowedCircuit.expStepInvRow_step
#verify_clean FormalRV.Shor.WindowedCircuit.expStepInvRow_fold_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_on_expSuper
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expMulInputAccOf_e_indep_below
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.f_to_vec_footprint_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandState_eq_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.digitSwapFun_involutive
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.permState_cosetBandSwap_kron_apply
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataBandState_e_indep
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandState_eq_kron0
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.permState_cosetBandSwap_kron_jointIdx
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expBasis_sum_collapse
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expMulInputAccOf_expReg
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.bandEmbed_val
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.kron_vec_apply_at
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.combIdx_notMem_bandEmbed
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.physPost_eq_kron
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expBasis_at_bitRev
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.dataBand_offBad
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.uc_eval_cosetBandExpSuper_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.permState_swap_kronSum_marginal
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.cosetBandIdealSuper_eq_kronSum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_onePass_pre_qft_DataRelabelAgreeOff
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
