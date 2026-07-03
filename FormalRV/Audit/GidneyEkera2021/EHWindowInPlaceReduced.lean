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

  ★ Landed here (Deliverable A, all `#verify_clean`): the reduced canonical inverse table `expTableInvModN`
  (`< N`, row decode), the fixed exponent-addressed reduced in-place gate `ehWindowInPlaceReduced`, its
  well-typedness `ehWindowInPlaceReduced_wellTyped`, and the structural `Gate.applyNat` decomposition
  exposing its forward leg as the PROVEN reduced forward pass.

  ⚠ REMAINING (the precise theorem-shaped blocker, Deliverable B/D — the mod-`N` in-place CORRECTNESS).
  Unlike the mod-`2^bits` case (`expWindowInPlace_correct`, where the negated-inverse pass cancels the
  accumulator to BITWISE clean), the reduced tables keep every offset `< N`, so pass 1 lands the accumulator
  at a COSET REPRESENTATIVE (`runningSum`, a runway rep of `(g_k^{window e k}·y) % N`), not the canonical
  value, and the pass-2 cancellation returns a COSET-0 (runway), not bitwise clean.  So the reduced in-place
  correctness is inherently a COSET off-bad statement (`cosetBandState`-level, à la `DataRelabelAgreeOff_R`),
  NOT a clean `ExpReady` equality.  The exact missing reusable lemma: the coset swap+uncompute clearing —
  that `pass(expTableInvModN g_kinv) ∘ accYSwap ∘ pass(expTableModN g_k)` sends the y-coset of residue `r`
  to the y-coset of `(g_k^{window e k}·r) % N` off the universal bad set, given `g_k·g_kinv ≡ 1 (mod N)`.
  Its two legs are each the reduced-pass coset action already proven (`ehWindowPassReduced_on_cosetBandState`
  / `_R`); what is new is threading them through `accYSwap` in the coset representation.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit (expWindowPassOf accYSwap expTopIdx
  expWindowPassOf_cuccaro_wellTyped)
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped)
open FormalRV.Shor.WindowedArith (window address_concat)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (expTableModN ehWindowPassReduced)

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

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expTableInvModN_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.expTableInvModN_row
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced.ehWindowInPlaceReduced_applyNat_decomp

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced
