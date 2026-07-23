/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced — Deliverable A (this round): the PAPER-FAITHFUL
  combined-address IN-PLACE modular multiply with REDUCED (canonical `< N`) tables.

  ★ ARCHITECTURE (per the reviewer + GE2021 main.tex l.581-582, l.1012-1015).  The modexp oracle's
  one-window step multiplies the accumulator IN PLACE by the exponent-window-selected constant
  `g_k^{window e k}`, with the EXPONENT WINDOW BITS INCLUDED IN THE LOOKUP ADDRESSES inside the
  multiplication (NOT a separate "load the whole multiplier then controlled-multiply" QROM).  The
  paper-faithful template is `WindowedCircuit.expWindowInPlaceOf` (§7 of WindowedExpInPlaceQ):

      expWindowInPlaceOf = pass(forward table) ; accYSwap ; pass(inverse table)

  and `expWindowInPlace_correct` proves it maps an `ExpReady` state with y-value `y`, exponent `e`, to the
  `ExpReady` state with `y ← (g_k^{window e k} · y) % 2^bits`, EXPONENT PRESERVED, scratch/accumulator CLEAN
  — the actual exponent-addressed in-place multiply, on ONE fixed gate independent of `e`.  It is
  mod-`2^bits` (RAW tables).  This file builds the REDUCED mod-`N` (coset/canonical) analogue, whose forward
  leg is EXACTLY the round-24 `ExpWindowPassReduced.ehWindowPassReduced` (`= expWindowPassOf … expTableModN`).

  ★ Landed here (Deliverables A–D, all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
    • [A] the reduced canonical inverse table `expTableInvModN` (`< N`, row decode), the fixed
      exponent-addressed reduced in-place gate `ehWindowInPlaceReduced`, `ehWindowInPlaceReduced_wellTyped`,
      and the PURE-LAYOUT swap leg `accYSwap_expMulInputAccOf` (`accYSwap` swaps acc↔y, EXPONENT preserved).
    • [B] the TABLE-GENERIC reduced-pass round-trip `expWindowPassOf_expMulInputAccOf_roundTrip` (via the
      generic-ROW fold, no replayed induction), and the reduced-INVERSE pass concrete action
      `ehWindowInvPassReduced_roundTrip` (branch-sum `expTableInvModN_branch_sum`, negated-inverse coset sum).
    • [C] the reduced in-place gate's FULL PER-TERM action `ehWindowInPlaceReduced_per_term` — on the ACTUAL
      `Gate.applyNat (ehWindowInPlaceReduced …)`, `expMulInputAccOf acc₀ y e ↦ expMulInputAccOf cleared V e`,
      both transformed values LITERAL `% 2^bits`, EXPONENT `e` PRESERVED.  This is REAL semantic action on
      the fixed exponent-addressed gate, not a structural decomposition.
    • [D] the clearing residue `ehWindowInPlaceReduced_clearing_residue` — the pass-2 accumulator numerator is
      `≡ 0 (mod N)` given the mod-`N` inverse pairing `g_k^{ek}·g_kinv^{ek} ≡ 1` and the pass-1 coset rep
      `V ≡ (g_k^{ek}·y) % N`; so off the reverse-wrap bad set the accumulator returns to residue-0 (runway)
      while the RESULT register carries `(g_k^{window e k}·y) % N` — the exponent-addressed modular multiply
      in the coset representation.  (EH analogues of `InPlaceCosetClearing.{accYSwap_mulInputAccOf,
      inplaceCosetGate_per_term, cosetMul_clearing_residue}`.)

  ⚠ REMAINING (Deliverable E — the STATE-LEVEL coset off-bad lift).  Deliverables A–D are the LITERAL
  `% 2^bits` per-term footprint + the mod-`N` residue analysis (the un-`% 2^bits` numerator clears to
  coset-0).  What is NOT yet lifted: the `uc_eval (Gate.toUCom … (ehWindowInPlaceReduced …))` STATE-level
  one-pass coset off-bad theorem — classifying the mod-`2^bits` reverse-wrap into a universal bad set with
  a mass bound (≈ `2·numWin / 2^cm`, forward + reverse wrap) and agreeing with `cosetState` off-bad — which
  would feed the two-register QFT summed transfer (`control_qft_summed_good_transfer`).  Its arithmetic core
  is now in hand (per-term + clearing residue); the remaining work is the finite-window `cosetState`
  agreement lift by linearity, mirroring `ehWindowPassReduced_onePass_coset_offBad`.  D also assumes a
  coset-0 input (`V ≡ a·y`, i.e. `acc₀ ≡ 0 (mod N)`), the standard in-place-multiply precondition.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowPass.ExpWindowPassReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expWindowPassOf accYSwap expTopIdx
  expWindowPassOf_cuccaro_wellTyped expMulInputAccOf expMulInputOf expMulInputOf_y expMulInputOf_e
  expMulInputOf_low expMulInputOf_ctrl writeReg_at writeReg_frame cuccaroAdder_augendIdx_inj
  accYSwap_apply encodeReg_at expStepInvRow_fold_acc expStepInv_init_acc decodeReg_testBit
  ExpStepInv decodeAccOf)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped)
open FormalRV.Shor.WindowedArith (window window_lt tableValue address_concat)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst cosetWindowConst_lt
  idealAcc_cosetWindowConst)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (runningSum_lt idealAcc_modEq_runningSum)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expTableModN ehWindowPassReduced
  ehWindowPassReduced_roundTrip foldShift_modEq_mul)

/-- **The REDUCED canonical inverse table** (`< N`): the mod-`N` analogue of `WindowedCircuit.expTableInv`,
    with the negated inverse `N − g_kinv^{ek} % N` and the combined-address `(addr/2^wM, addr%2^wM)` decode,
    every entry canonicalised into `[0, N)`. -/
def expTableInvModN (g_kinv N wM : Nat) (j addr : Nat) : Nat :=
  ((N - g_kinv ^ (addr / 2 ^ wM) % N) * (2 ^ wM) ^ j * (addr % 2 ^ wM)) % N

/-- Canonical offsets: every reduced inverse-table entry is `< N`. -/
theorem expTableInvModN_lt (g_kinv N wM j addr : Nat) (hN : 0 < N) :
    expTableInvModN g_kinv N wM j addr < N :=
  Nat.mod_lt _ hN

/-- Reduced inverse-table row decode at a concatenated address (exponent window `ek` HIGH, mul window `v`
    LOW): `= ((N − g_kinv^{ek} % N)·(2^wM)^j·v) % N`. -/
theorem expTableInvModN_row (g_kinv N wM j v ek : Nat) (hv : v < 2 ^ wM) :
    expTableInvModN g_kinv N wM j (v + 2 ^ wM * ek)
      = ((N - g_kinv ^ ek % N) * (2 ^ wM) ^ j * v) % N := by
  have hdm := address_concat wM ek v hv
  rw [show ek * 2 ^ wM + v = v + 2 ^ wM * ek by ring] at hdm
  unfold expTableInvModN
  rw [hdm.1, hdm.2]

/-- **★★ Deliverable A — the REDUCED combined-address IN-PLACE modular multiply gate.**  The paper-faithful
    `expWindowInPlaceOf` pattern with REDUCED (canonical `< N`) tables: the forward leg is EXACTLY the
    round-24 `ehWindowPassReduced` (reduced lookup-add reading the exponent window `k` as address bits),
    then the `accYSwap` acc↔y transposition, then the reduced-inverse pass.  ONE fixed `Gate`, independent
    of the basis exponent `e`; the multiplier `g_k^{window e k}` and its inverse are SELECTED by the
    exponent register living in the lookup addresses. -/
noncomputable def ehWindowInPlaceReduced (wE wM bits g_k g_kinv N numWin k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (ehWindowPassReduced wE wM bits g_k N numWin k)
      (accYSwap cuccaroAdder (wE + wM) bits))
    (expWindowPassOf cuccaroAdder wE wM (expTableInvModN g_kinv N wM) bits
      (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)

/-- **★★ Deliverable A — the reduced in-place gate is WELL-TYPED** (mirrors
    `expWindowInPlaceOf_cuccaro_wellTyped`: both reduced passes via `expWindowPassOf_cuccaro_wellTyped`,
    the swap via `accYSwap_cuccaro_wellTyped`). -/
theorem ehWindowInPlaceReduced_wellTyped
    (wE wM bits g_k g_kinv N numWin numExpWin k dim : Nat)
    (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) (hk : k < numExpWin)
    (hdim : expTopIdx wE wM bits numWin numExpWin ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact expWindowPassOf_cuccaro_wellTyped wE wM bits numWin numExpWin (expTableModN g_k N wM)
      k dim hwEM hb1 hk hdim
  · exact accYSwap_cuccaro_wellTyped (wE + wM) bits dim (by unfold expTopIdx at hdim; omega)
  · exact expWindowPassOf_cuccaro_wellTyped wE wM bits numWin numExpWin (expTableInvModN g_kinv N wM)
      k dim hwEM hb1 hk hdim

/-- **★ Deliverable B/D — the reduced in-place gate's `Gate.applyNat` STRUCTURE**, on the ACTUAL gate: its
    action is the reduced-inverse pass applied after `accYSwap` applied after the PROVEN reduced forward
    pass `ehWindowPassReduced` (whose reduced-lookup coset action — `ehWindowPassReduced_decode_branch_sum`
    / `_on_cosetBandState[_R]` — computes `(g_k^{window e k}·y) % N` in the coset).  This exposes that the
    forward leg is the exponent-addressed reduced multiply; the remaining coset swap+uncompute correctness
    is the precise blocker documented in the file header. -/
theorem ehWindowInPlaceReduced_applyNat_decomp (wE wM bits g_k g_kinv N numWin k : Nat) (f : Nat → Bool) :
    Gate.applyNat (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k) f
      = Gate.applyNat
          (expWindowPassOf cuccaroAdder wE wM (expTableInvModN g_kinv N wM) bits
            (1 + 2 * (wE + wM))
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
            (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
          (Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits)
            (Gate.applyNat (ehWindowPassReduced wE wM bits g_k N numWin k) f)) :=
  rfl

/-- **★★ Deliverable A — the EH layout SWAP leg (PURE register layout, no arithmetic).**  The actual
    `accYSwap cuccaroAdder (wE+wM) bits` exchanges the accumulator (augend) and multiplicand (y-register)
    fields bit-for-bit, so it maps the exponent-addressed nonzero-accumulator input
    `expMulInputAccOf … acc₀ y e` (accumulator `acc₀`, multiplicand `y`, EXPONENT `e`) to
    `expMulInputAccOf … y acc₀ e` (accumulator `y`, multiplicand `acc₀`, EXPONENT `e` PRESERVED).  Depends
    ONLY on register layout / bit extraction (`accYSwap_apply` + the `expMulInputOf` position lemmas) — NO
    correctness of any multiplier, NO modular arithmetic; the exponent register and every off-block frame
    bit are untouched.  The EH analogue of `InPlaceCosetClearing.accYSwap_mulInputAccOf`. -/
theorem accYSwap_expMulInputAccOf (wE wM bits numWin numExpWin acc₀ y e : Nat)
    (hbits : numWin * wM = bits) :
    Gate.applyNat (accYSwap cuccaroAdder (wE + wM) bits)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin y acc₀ e := by
  have hinj : ∀ i j, i < bits → j < bits →
      cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
        = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) j → i = j :=
    fun i j _ _ h => cuccaroAdder_augendIdx_inj (1 + 2 * (wE + wM)) i j h
  obtain ⟨hsw_acc, hsw_y, hsw_fr⟩ := accYSwap_apply cuccaroAdder (wE + wM) bits
    (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e) hinj
  -- The accumulator (augend) bit of `expMulInputAccOf z v e` is `z.testBit i`.
  have hacc : ∀ (z v : Nat) i, i < bits →
      expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin z v e
          (cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i) = z.testBit i := by
    intro z v i hi
    exact writeReg_at _ bits z _ hinj i hi
  -- The y-register bit of `expMulInputAccOf z v e` is `v.testBit i` (off the augend).
  have hyreg : ∀ (z v : Nat) i, i < bits →
      expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin z v e
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + i) = v.testBit i := by
    intro z v i hi
    unfold expMulInputAccOf
    rw [writeReg_frame _ _ _ _ _ (fun k _ heq => by
          have : cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) k = 1 + 2 * (wE + wM) + 2 * k + 1 := rfl
          have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
          omega),
        expMulInputOf_y cuccaroAdder wE wM bits numWin numExpWin v e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)]
    exact encodeReg_at (1 + 2 * (wE + wM) + cuccaroAdder.span bits) (numWin * wM) v i (by omega)
  -- `expMulInputOf … · e` is multiplicand-INDEPENDENT off the y-register (the crux of "pure layout"):
  -- both the exponent register (reads `e`, same) and the low/ctrl block are y-value-agnostic.
  have hindep : ∀ (u v p : Nat),
      (∀ i, i < bits → p ≠ 1 + 2 * (wE + wM) + cuccaroAdder.span bits + i) →
      expMulInputOf cuccaroAdder wE wM bits numWin numExpWin u e p
        = expMulInputOf cuccaroAdder wE wM bits numWin numExpWin v e p := by
    intro u v p hp
    have hsp : cuccaroAdder.span bits = 2 * bits + 1 := rfl
    by_cases hc : p = ulookup_ctrl_idx
    · rw [hc, expMulInputOf_ctrl, expMulInputOf_ctrl]
    · by_cases hlow : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits
      · rw [expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin u e p hc hlow,
            expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin v e p hc hlow]
      · have hhigh : 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM ≤ p := by
          by_contra hcon
          exact hp (p - (1 + 2 * (wE + wM) + cuccaroAdder.span bits)) (by omega) (by omega)
        rw [expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin u e p hhigh,
            expMulInputOf_e cuccaroAdder wE wM bits numWin numExpWin v e p hhigh]
  funext p
  by_cases hA : ∃ i, i < bits ∧ p = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) i
  · obtain ⟨i, hi, rfl⟩ := hA
    rw [hsw_acc i hi, hyreg acc₀ y i hi, hacc y acc₀ i hi]
  · by_cases hY : ∃ i, i < bits ∧ p = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + i
    · obtain ⟨i, hi, rfl⟩ := hY
      rw [hsw_y i hi, hacc acc₀ y i hi, hyreg y acc₀ i hi]
    · simp only [not_exists, not_and] at hA hY
      rw [hsw_fr p (fun i hi => ⟨hA i hi, hY i hi⟩)]
      show expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e p
        = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin y acc₀ e p
      unfold expMulInputAccOf
      rw [writeReg_frame _ _ _ _ _ (fun i hi h => hA i hi h),
          writeReg_frame _ _ _ _ _ (fun i hi h => hA i hi h)]
      exact hindep y acc₀ p hY

/-- **★ Deliverable B — the TABLE-GENERIC reduced-pass round-trip.**  For ANY table family `Tfam`, the
    actual syntactic `expWindowPassOf … Tfam …` pass at the EH layout maps the `acc₀`-accumulator input
    `expMulInputAccOf … acc₀ y e` to the SAME input shape at accumulator value
    `(acc₀ + ∑_l Tfam l (windowₗ(y) + 2^wM·window_k(e))) % 2^bits` — FULL function equality on ALL wires
    (off-block frame preserved incl. multiplicand AND EXPONENT registers; augend value field per-bit;
    addend + carry ancilla clean).  Via the generic-ROW fold `expStepInvRow_fold_acc` — NO replayed fold
    induction.  The forward-leg `ehWindowPassReduced_roundTrip` is this at `Tfam := expTableModN g_k N wM`;
    the inverse leg below is this at `Tfam := expTableInvModN g_kinv N wM`. -/
theorem expWindowPassOf_expMulInputAccOf_roundTrip
    (wE wM bits numWin numExpWin acc₀ y e k : Nat) (Tfam : Nat → Nat → Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) :
    Gate.applyNat
        (expWindowPassOf cuccaroAdder wE wM Tfam bits (1 + 2 * (wE + wM))
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          ((acc₀ + ∑ l ∈ Finset.range numWin,
              Tfam l (window wM y l + 2 ^ wM * window wE e k)) % 2 ^ bits) y e := by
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
    Tfam hwM hk _ hg0 numWin le_rfl
  obtain ⟨hF, hD, hC, hV⟩ := hfold
  funext p
  set G := Gate.applyNat (expWindowPassOf cuccaroAdder wE wM Tfam
      bits (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
      (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
    (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e) with hG
  by_cases hblk : inBlock (1 + 2 * (wE + wM)) (cuccaroAdder.span bits) p
  · unfold inBlock at hblk
    obtain ⟨d, rfl⟩ : ∃ d, p = 1 + 2 * (wE + wM) + d := ⟨p - (1 + 2 * (wE + wM)), by omega⟩
    have hd : d < 2 * bits + 1 := by omega
    rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
    · by_cases ht0 : t = 0
      · have hd0 : d = 0 := by omega
        subst hd0
        rw [Nat.add_zero]
        have hCq : G (1 + 2 * (wE + wM)) = false := hC
        rw [hCq]
        unfold expMulInputAccOf
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ _
              (fun l hl => by rw [hidx l]; omega)]
        exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
          (by unfold ulookup_ctrl_idx; omega) (by omega)).symm
      · obtain ⟨i, hdi, hib⟩ : ∃ i, d = 2 * i + 2 ∧ i < bits := ⟨t - 1, by omega⟩
        have hpa : 1 + 2 * (wE + wM) + d = cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) i := by
          rw [haidx i]; omega
        rw [hpa, hD i hib]
        unfold expMulInputAccOf
        rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ _
              (fun l hl => by rw [hidx l, haidx i]; omega)]
        exact (expMulInputOf_low cuccaroAdder wE wM bits numWin numExpWin y e _
          (by rw [haidx i]; unfold ulookup_ctrl_idx; omega)
          (by rw [haidx i]; omega)).symm
    · have htb : t < bits := by omega
      have hpa : 1 + 2 * (wE + wM) + d = cuccaroAdder.augendIdx (1 + 2 * (wE + wM)) t := by
        rw [hidx t]; omega
      rw [hpa, ← decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits G t htb, hV]
      unfold expMulInputAccOf
      rw [writeReg_at (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ hinj t htb]
  · rw [hF p hblk]
    unfold expMulInputAccOf
    rw [writeReg_frame (cuccaroAdder.augendIdx (1 + 2 * (wE + wM))) bits _ _ _
          (fun l hl => by rw [hidx l]; unfold inBlock at hblk; omega)]

/-- Reduced INVERSE-table branch row at a produced branch address decodes to the fixed-branch coset
    constant with negated-inverse multiplier `N − g_kinv^{window e k} % N` (mirror of
    `ExpWindowPassReduced.expTableModN_branch_row`). -/
theorem expTableInvModN_branch_row (g_kinv N wM wE j y e k : Nat) :
    expTableInvModN g_kinv N wM j (window wM y j + 2 ^ wM * window wE e k)
      = cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM y j := by
  rw [expTableInvModN_row g_kinv N wM j (window wM y j) (window wE e k) (window_lt wM y j)]
  rfl

/-- **★ Deliverable B — the reduced INVERSE pass's total branch addend** is
    `runningSum (cosetWindowConst (N − g_kinv^{window e k} % N) N wM y) numWin` — the accumulated sum of
    the fixed-branch reduced INVERSE lookup circuit (mirror of `expTableModN_branch_sum`). -/
theorem expTableInvModN_branch_sum (g_kinv N wM wE numWin y e k : Nat) :
    (∑ j ∈ Finset.range numWin,
        expTableInvModN g_kinv N wM j (window wM y j + 2 ^ wM * window wE e k))
      = runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM y) numWin := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ, ih,
          show runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM y) (n + 1)
              = runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM y) n
                + cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM y n from rfl,
          expTableInvModN_branch_row g_kinv N wM wE n y e k]

/-- **★★ Deliverable B — the reduced INVERSE pass concrete action, on the ACTUAL syntactic inverse pass.**
    `Gate.applyNat` of the third leg of `ehWindowInPlaceReduced` (`expWindowPassOf … expTableInvModN …`)
    maps `expMulInputAccOf … acc₀ y e` to the SAME shape at accumulator value
    `(acc₀ + runningSum (cosetWindowConst (N − g_kinv^{window e k} % N) N wM y) numWin) % 2^bits` — the
    negated-inverse coset-sum ride-along that CLEARS the accumulator (residue analysis is Deliverable D).
    Exponent register and multiplicand `y` PRESERVED.  A `rw` of the table-generic round-trip at the
    inverse table + `expTableInvModN_branch_sum`, reusing `expStepInvRow_fold_acc`. -/
theorem ehWindowInvPassReduced_roundTrip
    (wE wM bits g_kinv N numWin numExpWin acc₀ y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) :
    Gate.applyNat
        (expWindowPassOf cuccaroAdder wE wM (expTableInvModN g_kinv N wM) bits
          (1 + 2 * (wE + wM)) (1 + 2 * (wE + wM) + cuccaroAdder.span bits)
          (1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) k numWin)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          ((acc₀ + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM y) numWin)
            % 2 ^ bits) y e := by
  rw [expWindowPassOf_expMulInputAccOf_roundTrip wE wM bits numWin numExpWin acc₀ y e k
        (expTableInvModN g_kinv N wM) hwM hk,
      expTableInvModN_branch_sum g_kinv N wM wE numWin y e k]

/-- **★★★ Deliverable C — the reduced in-place gate's FULL PER-TERM action, on the ACTUAL syntactic gate.**
    `Gate.applyNat (ehWindowInPlaceReduced …)` on the nonzero-accumulator input `expMulInputAccOf … acc₀ y e`
    produces `expMulInputAccOf … cleared V e`, with BOTH transformed register values exposed as LITERAL
    `% 2^bits` integers (NOT collapsed to `0` or to `% N`) and the EXPONENT register `e` PRESERVED:

      V       = (acc₀ + runningSum (cosetWindowConst (g_k^{window e k} % N)          N wM y) numWin) % 2^bits
                  -- RESULT register  (forward reduced pass 1)
      cleared = (y    + runningSum (cosetWindowConst (N − g_kinv^{window e k} % N) N wM V) numWin) % 2^bits
                  -- ACCUMULATOR      (reduced-INVERSE pass 2, at multiplicand V)

    The EH analogue of `InPlaceCosetClearing.inplaceCosetGate_per_term`: `Gate.applyNat_seq` threads the
    three legs; Deliverable B forward round-trip (`ehWindowPassReduced_roundTrip`, `c := g_k`), Deliverable
    A swap (`accYSwap_expMulInputAccOf`), Deliverable B inverse round-trip (`ehWindowInvPassReduced_roundTrip`,
    `c := N − g_kinv`, accumulator `y`, multiplicand `V`).  Pure register arithmetic on the actual gate —
    the coset-residue form of `cleared` (that it lands `≡ 0 (mod N)` off the reverse-wrap bad set) is
    Deliverable D, proven separately; it is deliberately NOT reduced here. -/
theorem ehWindowInPlaceReduced_per_term
    (wE wM bits g_k g_kinv N numWin numExpWin acc₀ y e k : Nat)
    (hwM : 0 < wM) (hk : k < numExpWin) (hbits : numWin * wM = bits) :
    Gate.applyNat (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k)
        (expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin acc₀ y e)
      = expMulInputAccOf cuccaroAdder wE wM bits numWin numExpWin
          ((y + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM
              ((acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin)
                % 2 ^ bits)) numWin) % 2 ^ bits)
          ((acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % 2 ^ bits)
          e := by
  simp only [ehWindowInPlaceReduced, Gate.applyNat_seq]
  rw [ehWindowPassReduced_roundTrip wE wM bits g_k N numWin numExpWin acc₀ y e k hwM hk,
      accYSwap_expMulInputAccOf wE wM bits numWin numExpWin _ y e hbits,
      ehWindowInvPassReduced_roundTrip wE wM bits g_kinv N numWin numExpWin y _ e k hwM hk]

/-- **★★★ Deliverable D — the REDUCED-INVERSE clearing residue, on the per-term accumulator numerator.**
    The pass-2 accumulator NUMERATOR `y + runningSum (cosetWindowConst (N − g_kinv^{window e k} % N) N wM V)`
    (the un-`% 2^bits` `cleared` value of `ehWindowInPlaceReduced_per_term`, at multiplicand `V`) is
    `≡ 0 (mod N)` — the coset-0 (runway) clearing — GIVEN the mod-`N` inverse pairing
    `(g_k^{window e k} % N)·(g_kinv^{window e k} % N) ≡ 1 (mod N)` and the forward-branch residue
    `V ≡ (g_k^{window e k} % N)·y (mod N)` (the pass-1 coset representative).  Hence, off the mod-`2^bits`
    reverse-wrap bad set, the accumulator returns to the residue-0 coset while the RESULT register carries
    `V ≡ (g_k^{window e k}·y) % N` — the exponent-addressed modular multiply, in the coset representation.
    The EH analogue of `InPlaceCosetClearing.cosetMul_clearing_residue`: `idealAcc_modEq_runningSum` +
    `idealAcc_cosetWindowConst` give the inverse sum's residue `((N − g_kinv^{ek})·V) % N`; the `V ≡ a·y`
    ride-along + `mod_inv_cancel_identity` close it to `0`. -/
theorem ehWindowInPlaceReduced_clearing_residue
    (wE wM N g_k g_kinv numWin y V e k : Nat)
    (hN : 0 < N) (hV_lt : V < (2 ^ wM) ^ numWin)
    (hVmod : V % N = g_k ^ window wE e k % N * y % N)
    (hy : y < N) (hainv : g_kinv ^ window wE e k % N < N)
    (hinv : g_k ^ window wE e k % N * (g_kinv ^ window wE e k % N) % N = 1) :
    (y + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin) % N = 0 := by
  set a := g_k ^ window wE e k % N with ha
  set aInv := g_kinv ^ window wE e k % N with haInv
  have hsum : runningSum (cosetWindowConst (N - aInv) N wM V) numWin % N = ((N - aInv) * V) % N := by
    rw [← idealAcc_modEq_runningSum N (cosetWindowConst (N - aInv) N wM V) numWin,
        idealAcc_cosetWindowConst (N - aInv) N wM numWin V hN hV_lt, Nat.mod_mod]
  have hVe : V ≡ a * y [MOD N] := hVmod
  have hchain : (y + runningSum (cosetWindowConst (N - aInv) N wM V) numWin)
      ≡ (y + (N - aInv) * (a * y % N)) [MOD N] :=
    Nat.ModEq.add_left y
      (hsum.trans ((Nat.ModEq.mul_left _ hVe).trans
        (Nat.ModEq.mul_left _ (Nat.mod_modEq (a * y) N).symm)))
  have hEq : (y + runningSum (cosetWindowConst (N - aInv) N wM V) numWin) % N
      = (y + (N - aInv) * (a * y % N)) % N := hchain
  rw [hEq]
  exact mod_inv_cancel_identity a aInv N y hN hy hainv hinv

/-- **★★ Deliverable A (Round 29) — the clearing residue for an ARBITRARY (coset-represented) `y`.**  The
    base `ehWindowInPlaceReduced_clearing_residue` assumes `y < N`, which is too weak for a `y` carried as a
    coset representative (`y = r + j·N`, `y` up to `2^bits`).  This drops that hypothesis entirely: the
    pass-2 accumulator numerator still clears to `≡ 0 (mod N)`, because the clearing depends only on `y % N`.
    Also derives `g_kinv^{ek} % N < N` from `0 < N` (no separate hypothesis).  This is the version the
    two-coset (both-registers-coset) lift needs, since the y-register there ranges over `cosetWindow`. -/
theorem ehWindowInPlaceReduced_clearing_residue_modY
    (wE wM N g_k g_kinv numWin y V e k : Nat)
    (hN : 0 < N) (hV_lt : V < (2 ^ wM) ^ numWin)
    (hVmod : V % N = g_k ^ window wE e k % N * y % N)
    (hinv : g_k ^ window wE e k % N * (g_kinv ^ window wE e k % N) % N = 1) :
    (y + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin) % N = 0 := by
  have hy' : y % N < N := Nat.mod_lt _ hN
  have hainv : g_kinv ^ window wE e k % N < N := Nat.mod_lt _ hN
  have hVmod' : V % N = g_k ^ window wE e k % N * (y % N) % N :=
    hVmod.trans (Nat.ModEq.mul_left _ (Nat.mod_modEq y N).symm)
  have hbase := ehWindowInPlaceReduced_clearing_residue wE wM N g_k g_kinv numWin (y % N) V e k
    hN hV_lt hVmod' hy' hainv hinv
  have hcong : (y + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin) % N
      = (y % N + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin) % N :=
    Nat.ModEq.add_right _ (Nat.mod_modEq y N).symm
  rw [hcong]; exact hbase

/-- **★ Deliverable C (Round 29) — the per-window inverse pairing, discharged from the base schedule.**  The
    clearing hypothesis `hinv : (g_k^{ek} % N)·(g_kinv^{ek} % N) ≡ 1 (mod N)` is NOT abstract: it follows
    from the SINGLE base-inverse fact `g_k·g_kinv ≡ 1 (mod N)` by raising to the exponent-window power
    (`(g_k·g_kinv)^{ek} ≡ 1^{ek} = 1`, via `Nat.mul_mod`/`mul_pow`/`Nat.pow_mod`).  So the whole clearing
    chain is grounded in the paper's `g·g^{-1} ≡ 1` schedule constraint alone. -/
theorem pow_inv_pairing (g_k g_kinv N ek : Nat) (hgg : g_k * g_kinv % N = 1) :
    g_k ^ ek % N * (g_kinv ^ ek % N) % N = 1 := by
  have h1 : g_k ^ ek % N * (g_kinv ^ ek % N) % N = (g_k * g_kinv) ^ ek % N := by
    rw [← Nat.mul_mod, ← mul_pow]
  rw [h1]
  calc (g_k * g_kinv) ^ ek % N
      = (g_k * g_kinv % N) ^ ek % N := by rw [Nat.pow_mod]
    _ = 1 ^ ek % N := by rw [hgg]
    _ = 1 % N := by rw [one_pow]
    _ = 1 := by
        rcases Nat.eq_zero_or_pos N with rfl | hpos
        · rfl
        · have hlt : g_k * g_kinv % N < N := Nat.mod_lt _ hpos
          exact Nat.mod_eq_of_lt (by omega)

/-- **★ Deliverable C (Round 29) — the forward output's residue.**  The forward leg of
    `ehWindowInPlaceReduced_per_term` leaves the RESULT register at `V = (acc₀ + Sfwd) % 2^bits` with
    `Sfwd = runningSum (cosetWindowConst (g_k^{ek} % N) N wM y) numWin`.  Given a coset-0 accumulator input
    (`acc₀ ≡ 0 (mod N)`) and the forward fit budget (`acc₀ + numWin·N ≤ 2^bits`, so no `% 2^bits` wrap),
    `V ≡ (g_k^{window e k} % N)·y (mod N)` — exactly the `hVmod` the clearing lemma
    `ehWindowInPlaceReduced_clearing_residue_modY` consumes for the pass-2 accumulator.  Forward residue via
    `foldShift_modEq_mul`; no-wrap via `runningSum_lt`. -/
theorem ehWindowInPlaceReduced_forward_value_residue
    (wE wM bits g_k N numWin acc₀ y e k : Nat)
    (hN : 0 < N) (hnw : 0 < numWin) (hy : y < (2 ^ wM) ^ numWin)
    (hbudget : acc₀ + numWin * N ≤ 2 ^ bits) (hacc0 : acc₀ % N = 0) :
    ((acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % 2 ^ bits) % N
      = g_k ^ window wE e k % N * y % N := by
  have hrs : runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin < numWin * N :=
    runningSum_lt (cosetWindowConst (g_k ^ window wE e k % N) N wM y) N
      (fun i => cosetWindowConst_lt _ N wM y hN i) numWin hnw
  have hfit : acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin < 2 ^ bits := by
    omega
  rw [Nat.mod_eq_of_lt hfit, Nat.add_mod, hacc0, Nat.zero_add, Nat.mod_mod]
  exact foldShift_modEq_mul (g_k ^ window wE e k) N wM numWin y hN hy

/-- **★★★ Deliverable C (Round 29) — the per-term RESIDUES on the actual gate output.**  Combining the
    forward residue + arbitrary-`y` clearing + inverse pairing, the `ehWindowInPlaceReduced_per_term` output
    `expMulInputAccOf cleared V e` satisfies BOTH:
      • RESULT register `V ≡ (g_k^{window e k} % N)·y (mod N)`  (the exponent-addressed modular multiply), and
      • CLEARED accumulator `≡ 0 (mod N)`  (returns to the residue-0 / runway coset).
    given a coset-0 accumulator input (`acc₀ ≡ 0 (mod N)`), the base schedule inverse (`g_k·g_kinv ≡ 1`), and
    the forward/inverse fit budgets (`acc₀ + numWin·N ≤ 2^bits`, `y + numWin·N ≤ 2^bits`; y ranges over the
    coset window so `y < 2^bits`).  This is the VALUE-LEVEL heart of the two-coset off-bad theorem: the ideal
    two-coset target is exactly (accumulator residue 0, y-register residue `(g_k^{window e k}·y) % N`). -/
theorem ehWindowInPlaceReduced_per_term_residues
    (wE wM bits g_k g_kinv N numWin numExpWin acc₀ y e k : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin)
    (hbudgetF : acc₀ + numWin * N ≤ 2 ^ bits) (hacc0 : acc₀ % N = 0)
    (hbudgetI : y + numWin * N ≤ 2 ^ bits) (hgg : g_k * g_kinv % N = 1) :
    ((acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % 2 ^ bits) % N
        = g_k ^ window wE e k % N * y % N
    ∧ ((y + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM
          ((acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % 2 ^ bits))
          numWin) % 2 ^ bits) % N = 0 := by
  have h2bits : (2 ^ wM) ^ numWin = 2 ^ bits := by
    rw [← pow_mul, Nat.mul_comm wM numWin, hbits]
  have hnN : 1 ≤ numWin * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hy : y < (2 ^ wM) ^ numWin := by rw [h2bits]; omega
  have hVres := ehWindowInPlaceReduced_forward_value_residue wE wM bits g_k N numWin acc₀ y e k
    hN hnw hy hbudgetF hacc0
  refine ⟨hVres, ?_⟩
  set V := (acc₀ + runningSum (cosetWindowConst (g_k ^ window wE e k % N) N wM y) numWin) % 2 ^ bits
    with hVdef
  have hV_lt : V < (2 ^ wM) ^ numWin := by rw [h2bits, hVdef]; exact Nat.mod_lt _ (by positivity)
  have hinv : g_k ^ window wE e k % N * (g_kinv ^ window wE e k % N) % N = 1 :=
    pow_inv_pairing g_k g_kinv N (window wE e k) hgg
  have hclear := ehWindowInPlaceReduced_clearing_residue_modY wE wM N g_k g_kinv numWin y V e k
    hN hV_lt hVres hinv
  have hsinv_lt :
      runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin < numWin * N :=
    runningSum_lt _ N (fun i => cosetWindowConst_lt _ N wM V hN i) numWin hnw
  have hifit :
      y + runningSum (cosetWindowConst (N - g_kinv ^ window wE e k % N) N wM V) numWin < 2 ^ bits := by
    omega
  rw [Nat.mod_eq_of_lt hifit]
  exact hclear

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expTableInvModN_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expTableInvModN_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_applyNat_decomp
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.accYSwap_expMulInputAccOf
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expWindowPassOf_expMulInputAccOf_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expTableInvModN_branch_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expTableInvModN_branch_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInvPassReduced_roundTrip
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_clearing_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_clearing_residue_modY
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.pow_inv_pairing
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_forward_value_residue
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_per_term_residues

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced
