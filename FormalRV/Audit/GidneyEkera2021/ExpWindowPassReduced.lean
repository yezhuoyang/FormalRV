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

  ⚠ HONEST SCOPE / the PRECISE remaining step toward the STATE-level one-pass coset off-bad theorem:
  the coset-band SUPERPOSITION input at this layout — the full-footprint round-trip (all wires, not
  just the decoded band) and the footprint↔(band ⊗ rest) kron factorization, which then feed
  `accMapState_shift_offBad_cosetState` / `cosetState_windowedMul_embed_off` (target `cosetState`,
  mass `≤ numWin/2^cm`).  Value arithmetic is DONE; what remains is state plumbing.  No shadow
  states, no selected representative, no `IsCosetRep`-as-state-equality anywhere.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Arithmetic.Windowed.WindowedExpStep
import FormalRV.Arithmetic.Windowed.WindowedExpInPlaceQ
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Proof.CosetFoldWindowed
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expWindowPassOf expTable expTable_row expMulInputOf
  expMulInputOf_low expStepInv_init expStepInvRow_fold_acc decodeAccOf ExpStepInv
  expMulInputAccOf expStepInv_init_acc cuccaroAdder_augendIdx_inj writeReg_frame)
open FormalRV.Shor.WindowedArith (tableValue window window_lt address_concat)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum idealAcc)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst idealAcc_cosetWindowConst
  cosetWindowConst_lt)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (idealAcc_modEq_runningSum runningSum_lt)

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
    branch-value input to the one-pass coset off-bad theorem (the remaining step there is the
    coset-band-superposition input at THIS layout, i.e. the `acc₀`-generalized round-trip). -/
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
    The remaining step toward the STATE-level one-pass coset off-bad theorem is the coset-band
    superposition input at this layout (the full-footprint round-trip + kron factorization), not any
    further value arithmetic. -/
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

#verify_clean FormalRV.Shor.WindowedCircuit.expStepInvRow_step
#verify_clean FormalRV.Shor.WindowedCircuit.expStepInvRow_fold_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum_acc
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.ehWindowPassReduced_decode_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_row
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_row
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced.expTableModN_branch_sum_residue

end FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
