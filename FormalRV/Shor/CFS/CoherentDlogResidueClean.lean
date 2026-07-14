/-
  FormalRV.Shor.CFS.CoherentDlogResidueClean -- GAP-2 Milestone 5c STEP 1 (Gidney 2025, 2505.15917):
  the BENNETT S-CLEAN dlog block.

  ## The problem (why M4.5 is not enough)

  The M4.5 weld `coherentDlogResidue` (CoherentDlogResidue.lean:496) computes the residue
  `gp^S mod pj` in the residue register, BUT it leaves the windowed discrete-log sum
  `S = sum_k D_k e_k` DIRTY in the SHIFTED exponent slot `[dfp+eBase, dfp+eBase+Md)` (route deposits
  it there; the residue engine READS but PRESERVES it; there is no uncompute).  `S` is entangled with
  the input `|e>` and would CORRUPT the downstream QPE if swapped into the coherent bridge.

  ## The fix (genuine Bennett compute-and-uncompute)

  `coherentDlogResidueClean := coherentDlogResidue ; reverse(route) ; reverse(dlogLoop1)`.

    * `reverse(route)` moves `S` from the shifted exponent slot BACK to the accumulator (route is a
      product of disjoint transpositions, hence self-inverse: `applyNat (reverse route) = applyNat
      route`, proved from `routeAccToExp_involution` + `applyNat_reverse_cancel`).
    * `reverse(dlogLoop1)` then UNCOMPUTES the dlog loop: on dlogLoop1's footprint `[0, dfp)` the state
      equals dlogLoop1's own output on `|e>` (accumulator = S, its scratch clean), so
      `applyNat_reverse_cancel` restores the CLEAN accumulator (S = 0) AND recovers `|e>`
      (input-locality via `Arithmetic.applyNat_congr_lt`).  `reverse(dlogLoop1)` is well-typed at
      `dfp`, so it AVOIDS every wire `>= dfp` -- the residue register and the (now-cleared) shifted
      exponent slot are PRESERVED.

  ## Deliverables (all PROVEN, none assumed)

    * `coherentDlogResidueClean` -- a real `Gate.seq` with the two reverses.
    * `coherentDlogResidueClean_S_clean` -- THE missed third leg: accumulator AND shifted exponent slot
      are back to `false` after the block.
    * `coherentDlogResidueClean_residue` / `coherentDlogResidueClean_value` -- the residue register
      RE-TRANSPORTED unchanged past the uncompute (reverse(route)/reverse(dlogLoop1) AVOID it).
    * `coherentDlogResidueClean_e_preserved` -- `|e>` recovered past the uncompute.
    * `tcount_coherentDlogResidueClean` -- Bennett overhead HONEST: the dlogLoop1 accumulation is
      DOUBLED (compute + uncompute), route is T-free both ways.

  ## Bennett overhead (HONEST, flagged for M5d)

    tcount(clean) = tcount(coherentDlogResidue) + tcount(reverse route) + tcount(reverse dlogLoop1)
                  = tcount(coherentDlogResidue) + 0                     + tcount(dlogLoop1).
  The +tcount(dlogLoop1) is the genuine uncompute cost -- the dlog accumulation runs TWICE.  The route
  uncompute is FREE (all-CNOT SWAPs).  No free uncompute is claimed.

  This file is ASCII-only (no Unicode anywhere).  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.CoherentDlogResidue
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.WindowedCircuit
open FormalRV.Arithmetic (shiftGate)
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse applyNat_reverse_cancel)
open FormalRV.Shor.GidneyInPlace.GatePerm (reverse_wellTyped)

/-! ## Section 0. Reverse of `routeAccToExp` acts identically (the adapter is an involution). -/

/-- **`reverse(route)` acts exactly like `route`.**  `routeAccToExp` is a product of `Md` disjoint
    transpositions, hence an involution (`routeAccToExp_involution`); combined with the generic
    `applyNat_reverse_cancel` (its `reverse` is a left-inverse), the two coincide as functions.  This
    lets the S-clean/value chain REUSE all of `routeAccToExp_at_exp/_at_acc/_outside` on the reverse
    leg without re-deriving swap semantics. -/
theorem applyNat_reverse_routeAccToExp (w1 Md eBase dim : Nat)
    (hbelow : forall k, k < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) k < eBase)
    (hdim : eBase + Md <= dim) (h0 : 0 < dim) (f : Nat -> Bool) :
    Gate.applyNat (Gate.reverse (routeAccToExp w1 Md eBase)) f
      = Gate.applyNat (routeAccToExp w1 Md eBase) f := by
  -- f = applyNat route (applyNat route f) by the involution; then reverse cancels the outer route.
  conv_lhs => rw [(routeAccToExp_involution w1 Md eBase hbelow f).symm]
  rw [applyNat_reverse_cancel (routeAccToExp w1 Md eBase) dim
    (routeAccToExp_wellTyped w1 Md eBase dim hbelow hdim h0)
    (Gate.applyNat (routeAccToExp w1 Md eBase) f)]

/-! ## Section 1. The Bennett S-clean block. -/

/-- **** THE BENNETT S-CLEAN DLOG BLOCK **.**  `coherentDlogResidue ; reverse(route) ; reverse(dlogLoop1)`.
    Computes `gp^S mod pj` in the residue register (as M4.5 does), then UNCOMPUTES the dlog sum `S`:
    the accumulator AND the shifted exponent slot come back to `0`, and `|e>` is recovered -- while the
    residue register is preserved.  Genuine compute-and-uncompute (Bennett); no free uncompute. -/
def coherentDlogResidueClean (D : Nat -> Nat)
    (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc : Nat) (ainv : Nat -> Nat) : Gate :=
  Gate.seq
    (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
    (Gate.seq
      (Gate.reverse (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase)))
      (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)))

/-! ## Section 2. The content of `coherentDlogResidue`'s output at the accumulator + shifted exponent.

  Two building blocks, both PROVEN from the M4.5 reconstruction:
    * `W_acc_clean`:  the accumulator slot `augendIdx k` reads `false` after M4.5 (route cleared it, the
      shifted residue engine + init leave `[0,dfp)` untouched).
    * `W_exp_S`:  the shifted exponent slot `dfp+eBase+k` reads `S.testBit k` after M4.5 (route
      deposited it, `coherentResidueSeq` PRESERVES every wire `>= modNMulFootprint <= eBase`). -/

/-- Abbreviation for the M4.5 output on the encoded `|e>` input. -/
private def welded (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc : Nat) (ainv : Nat -> Nat) (e : Nat) : Nat -> Bool :=
  Gate.applyNat (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
    (mulInputOf cuccaroAdder w1 Md numWin_dlog e)

/-- The M4.5 weld, restricted to the SHIFTED frame `[dfp, ..)`, IS the residue engine's fold on the
    canonical initial state.  (Peels the outer `shiftGate` and substitutes the reconstruction.) -/
theorem welded_shifted (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat) (hw1 : 0 < w1)
    (hlen : 0 < numWin * w)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) = S)
    (i : Nat) :
    welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e
        (i + dlogFootprint w1 Md numWin_dlog)
      = Gate.applyNat (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv)
          (residueInitState w bits numWin eBase Md S) i := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hrec := coherentDlogResidue_reconstruction D w1 Md numWin_dlog w bits numWin eBase e S
    hw1 hlen heBase hS
  -- Peel the outer shiftGate: the weld's first three seqs = preResidueState.
  have hweld : welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e
      = Gate.applyNat (shiftGate dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv))
          (Gate.applyNat (initResidueBlock w bits dfp)
            (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
              (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
                (mulInputOf cuccaroAdder w1 Md numWin_dlog e)))) := by
    unfold welded coherentDlogResidue
    rw [Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hweld, FormalRV.Arithmetic.applyNat_shiftGate_at dfp
      (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv) _ i]
  -- (fun j => preResidueState (j+dfp)) = residueInitState ... S, from the reconstruction.
  have : (fun j => Gate.applyNat (initResidueBlock w bits dfp)
        (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
          (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
            (mulInputOf cuccaroAdder w1 Md numWin_dlog e))) (j + dfp))
      = residueInitState w bits numWin eBase Md S := hrec
  rw [this]

/-- **The M4.5 weld leaves the SHIFTED exponent slot `dfp+eBase+k` holding `S.testBit k`.**  Route
    deposited `S` there; the residue engine PRESERVES every wire `>= modNMulFootprint <= eBase`
    (`coherentResidueSeq_correct`'s frame). -/
theorem welded_exp_S (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)) = S)
    (k : Nat) (hk : k < Md) :
    welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e
        (dlogFootprint w1 Md numWin_dlog + eBase + k) = S.testBit k := by
  have hbitpos : 0 < bits := by
    have h4 : (2 : Nat) ^ bits > 1 := by omega
    exact Nat.pos_of_ne_zero (by intro h; rw [h] at h4; simp at h4)
  have hlen : 0 < numWin * w := by rw [hbits]; exact hbitpos
  rw [show dlogFootprint w1 Md numWin_dlog + eBase + k
      = (eBase + k) + dlogFootprint w1 Md numWin_dlog by omega,
    welded_shifted D w1 Md numWin_dlog w bits pj numWin gp eBase anc e S ainv hw1 hlen heBase hS
      (eBase + k)]
  -- residue engine PRESERVES the exp slot (>= footprint), init encodes S there.
  rw [(coherentResidueSeq_correct w bits pj numWin gp pj Md eBase anc S ainv hw hbits hpj hpj2
      heBase hanc hinv).2 (eBase + k) (by omega)]
  exact residueInitState_exp w bits numWin eBase Md S k heBase hk

/-- **The M4.5 weld leaves the accumulator slot `augendIdx k` CLEAN (`false`).**  The residue engine
    (shifted to `>= dfp`) and `initResidueBlock` (at `>= dfp`) leave `[0,dfp)` untouched; route
    swapped the (clean) shifted-exp value into the accumulator, clearing the dlog sum out of it. -/
theorem welded_acc_clean (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat) (hw1 : 0 < w1)
    (k : Nat) (hk : k < Md) :
    welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e
        (cuccaroAdder.augendIdx (1 + 2 * w1) k) = false := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hacc_lt : cuccaroAdder.augendIdx (1 + 2 * w1) k < dfp := by
    show (1 + 2 * w1) + 2 * k + 1 < dfp
    rw [hdfp]; unfold dlogFootprint; omega
  -- shift(residueSeq) fixes < dfp (shiftGate_frame).
  have hweld : welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e
      = Gate.applyNat (shiftGate dfp (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv))
          (Gate.applyNat (initResidueBlock w bits dfp)
            (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
              (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
                (mulInputOf cuccaroAdder w1 Md numWin_dlog e)))) := by
    unfold welded coherentDlogResidue
    rw [Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hweld, FormalRV.Arithmetic.shiftGate_frame dfp _ _ _ hacc_lt]
  -- init AVOIDS augendIdx (init writes at dfp+ctrl=dfp and dfp+..., both >= dfp > augendIdx).
  have hinit_avoid : Gate.applyNat (initResidueBlock w bits dfp)
        (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
          (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
            (mulInputOf cuccaroAdder w1 Md numWin_dlog e)))
        (cuccaroAdder.augendIdx (1 + 2 * w1) k)
      = Gate.applyNat (routeAccToExp w1 Md (dfp + eBase))
          (Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
            (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
          (cuccaroAdder.augendIdx (1 + 2 * w1) k) := by
    unfold initResidueBlock
    rw [Gate.applyNat_seq, Gate.applyNat_X, Gate.applyNat_X,
        update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by unfold ulookup_ctrl_idx; omega)]
  rw [hinit_avoid]
  -- route deposits the OLD shifted-exp value into the accumulator slot (routeAccToExp_at_acc).
  rw [routeAccToExp_at_acc w1 Md (dfp + eBase)
      (fun j hj => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase j hj) _ k hk]
  -- the shifted-exp slot is CLEAN in dlogLoop1's output on |e> (dlogLoop1 fixes >= dfp, input false).
  rw [dlogLoop1_fixes_above D w1 Md numWin_dlog (dfp + eBase + k) hw1 (by omega) _,
      dlogInput_false_above w1 Md numWin_dlog e (dfp + eBase + k) (by omega)]

/-! ## Section 3. The reverse legs.

  Let `d1 := applyNat dlogLoop1 finit` and `V := applyNat (reverse route) W`.  On dlogLoop1's footprint
  `[0, dfp)`, `V` AGREES with `d1` (the residue register above the footprint is where they may differ,
  but that region is disjoint from `route`'s swap support -- route only touches accumulator slots
  `< dfp` and shifted-exp slots `dfp+eBase+k`).  This is the exact hypothesis `applyNat_congr_lt`
  consumes to conclude `reverse(dlogLoop1)` restores the clean accumulator and recovers `|e>`. -/

/-- Abbreviation for dlogLoop1's own output on the encoded `|e>` input. -/
private def d1 (D : Nat -> Nat) (w1 Md numWin_dlog e : Nat) : Nat -> Bool :=
  Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
    (mulInputOf cuccaroAdder w1 Md numWin_dlog e)

/-- **`V := applyNat (reverse route) W` AGREES with `d1` on `[0, dfp)`.**  Wire-by-wire: on the
    accumulator slots `V` reads the shifted-exp value of `W = S` = `d1`'s accumulator bit
    (`decodeReg_testBit`); on the other `[0,dfp)` wires route fixes them and the M4.5 head (route ;
    init ; shift-residue) leaves `[0,dfp)` = `d1`. -/
theorem reverseRoute_welded_eq_d1_below (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (d1 D w1 Md numWin_dlog e) = S)
    (q : Nat) (hq : q < dlogFootprint w1 Md numWin_dlog) :
    Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase)))
        (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e) q
      = d1 D w1 Md numWin_dlog e q := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  set W := welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e with hW
  have hbelow : forall j, j < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) j < dfp + eBase :=
    fun j hj => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase j hj
  -- reverse(route) acts like route.
  rw [applyNat_reverse_routeAccToExp w1 Md (dfp + eBase) (dfp + eBase + Md) hbelow (by omega)
      (by omega) W]
  -- Case: q is an accumulator slot augendIdx k (k < Md), or not.
  by_cases hacc : exists k, And (k < Md) (q = cuccaroAdder.augendIdx (1 + 2 * w1) k)
  . refine Exists.elim hacc (fun k hk => ?_)
    have hkM := hk.1
    have hqeq := hk.2
    -- route at augendIdx k reads W at the shifted-exp slot (routeAccToExp_at_acc), = S.testBit k.
    rw [hqeq, routeAccToExp_at_acc w1 Md (dfp + eBase) hbelow W k hkM, hW, hdfp,
      welded_exp_S D w1 Md numWin_dlog w bits pj numWin gp eBase anc e S ainv hw hbits hw1 hpj hpj2
      heBase hanc hinv hS k hkM]
    -- d1 at augendIdx k = S.testBit k (decodeReg_testBit + hS).
    rw [<- decodeReg_testBit (cuccaroAdder.augendIdx (1 + 2 * w1)) Md (d1 D w1 Md numWin_dlog e) k hkM,
      hS]
  . -- q < dfp is NOT an accumulator slot: route fixes it, and the M4.5 head equals d1 there.
    have hnacc : forall k, k < Md -> Ne q (cuccaroAdder.augendIdx (1 + 2 * w1) k) := by
      intro k hkM hcon; exact hacc (Exists.intro k (And.intro hkM hcon))
    have hnexp : forall k, k < Md -> Ne q ((dfp + eBase) + k) := by
      intro k _ hcon
      -- q < dfp <= dfp + eBase + k, contradiction.
      omega
    rw [routeAccToExp_outside w1 Md (dfp + eBase) hbelow W q
      (fun k hk => And.intro (hnacc k hk) (hnexp k hk))]
    -- W q = d1 q for q < dfp: shift(residue) & init leave [0,dfp) untouched; route fixes q there too.
    have hweld : W = Gate.applyNat (shiftGate dfp
          (coherentResidueSeq w bits pj numWin gp pj Md eBase anc ainv))
          (Gate.applyNat (initResidueBlock w bits dfp)
            (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase)) (d1 D w1 Md numWin_dlog e))) := by
      rw [hW]; unfold welded coherentDlogResidue d1
      rw [Gate.applyNat_seq, Gate.applyNat_seq, Gate.applyNat_seq]
    rw [hweld, FormalRV.Arithmetic.shiftGate_frame dfp _ _ _ hq]
    -- init AVOIDS q (< dfp; init writes at dfp+ctrl=dfp and dfp+... >= dfp).
    have hinit_avoid : Gate.applyNat (initResidueBlock w bits dfp)
          (Gate.applyNat (routeAccToExp w1 Md (dfp + eBase)) (d1 D w1 Md numWin_dlog e)) q
        = Gate.applyNat (routeAccToExp w1 Md (dfp + eBase)) (d1 D w1 Md numWin_dlog e) q := by
      unfold initResidueBlock
      rw [Gate.applyNat_seq, Gate.applyNat_X, Gate.applyNat_X,
          update_neq _ _ _ _ (by omega), update_neq _ _ _ _ (by unfold ulookup_ctrl_idx; omega)]
    rw [hinit_avoid]
    -- route fixes q (< dfp, not acc, not exp).
    exact routeAccToExp_outside w1 Md (dfp + eBase) hbelow (d1 D w1 Md numWin_dlog e) q
      (fun k hk => And.intro (hnacc k hk) (hnexp k hk))

/-- `reverse(dlogLoop1)` is well-typed at `dfp` -- so it AVOIDS every wire `>= dfp` and is an
    input-local permutation of `[0, dfp)`.  (reverse preserves well-typedness.) -/
theorem reverse_dlogLoop1_wellTyped (D : Nat -> Nat) (w1 Md numWin_dlog : Nat) (hw : 0 < w1) :
    Gate.WellTyped (dlogFootprint w1 Md numWin_dlog)
      (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)) :=
  reverse_wellTyped (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) (dlogFootprint w1 Md numWin_dlog)
    (dlogLoop1_wellTyped D w1 Md numWin_dlog (dlogFootprint w1 Md numWin_dlog) hw (le_refl _))

/-! ## Section 4. THE S-CLEAN THEOREM (the missed third leg). -/

/-- **** S-CLEAN (accumulator) **.**  After the Bennett block, the accumulator slot `augendIdx k`
    (`k < Md`) is back to `false`: the dlog sum `S` has been UNCOMPUTED out of the adder register.
    `reverse(dlogLoop1)` restores dlogLoop1's clean input accumulator via `applyNat_congr_lt` (its
    output on `[0,dfp)` depends only on the input on `[0,dfp)`, and there `V = d1`) +
    `applyNat_reverse_cancel`. -/
theorem coherentDlogResidueClean_acc_clean (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (d1 D w1 Md numWin_dlog e) = S)
    (k : Nat) (hk : k < Md) :
    Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
        (cuccaroAdder.augendIdx (1 + 2 * w1) k) = false := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hacc_lt : cuccaroAdder.augendIdx (1 + 2 * w1) k < dfp := by
    show (1 + 2 * w1) + 2 * k + 1 < dfp
    rw [hdfp]; unfold dlogFootprint; omega
  -- Unfold the block: clean = applyNat (reverse dlogLoop1) V.
  have hblk : Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
      = Gate.applyNat (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog))
          (Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dfp + eBase)))
            (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e)) := by
    unfold coherentDlogResidueClean welded
    rw [Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hblk]
  -- V agrees with d1 on [0,dfp), and reverse(dlogLoop1) is input-local there.
  rw [FormalRV.Arithmetic.applyNat_congr_lt dfp
      (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog))
      (reverse_dlogLoop1_wellTyped D w1 Md numWin_dlog hw1)
      (Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dfp + eBase)))
        (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e))
      (d1 D w1 Md numWin_dlog e)
      (fun q hq => reverseRoute_welded_eq_d1_below D w1 Md numWin_dlog w bits pj numWin gp eBase anc
        e S ainv hw hbits hw1 hpj hpj2 heBase hanc hinv hS q hq)
      (cuccaroAdder.augendIdx (1 + 2 * w1) k) hacc_lt]
  -- applyNat (reverse dlogLoop1) d1 = mulInputOf ... (reverse cancels the loop), = false at augend.
  rw [show d1 D w1 Md numWin_dlog e
      = Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e) from rfl,
    applyNat_reverse_cancel (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) dfp
      (dlogLoop1_wellTyped D w1 Md numWin_dlog dfp hw1 (le_refl _))
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)]
  -- mulInputOf reads false at the accumulator slot augendIdx k (below the y-register, not ctrl).
  exact mulInputOf_low cuccaroAdder w1 Md numWin_dlog e (cuccaroAdder.augendIdx (1 + 2 * w1) k)
    (by show Ne ((1 + 2 * w1) + 2 * k + 1) ulookup_ctrl_idx; unfold ulookup_ctrl_idx; omega)
    (by show (1 + 2 * w1) + 2 * k + 1 < 1 + 2 * w1 + cuccaroAdder.span Md
        show (1 + 2 * w1) + 2 * k + 1 < 1 + 2 * w1 + (2 * Md + 1); omega)

/-- **** S-CLEAN (shifted exponent slot) **.**  After the Bennett block, the shifted exponent slot
    `dfp+eBase+k` (`k < Md`) -- where M4.5 left `S` -- is back to `false`.  `reverse(dlogLoop1)`
    AVOIDS it (`>= dfp`); `reverse(route)` moved the (M4.5-clean) accumulator content into it, and the
    accumulator was clean after M4.5 (`welded_acc_clean`). -/
theorem coherentDlogResidueClean_exp_clean (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat)
    (hw1 : 0 < w1)
    (k : Nat) (hk : k < Md) :
    Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
        (dlogFootprint w1 Md numWin_dlog + eBase + k) = false := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hbelow : forall j, j < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) j < dfp + eBase :=
    fun j hj => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase j hj
  -- Unfold the block: clean = applyNat (reverse dlogLoop1) V.
  have hblk : Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
      = Gate.applyNat (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog))
          (Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dfp + eBase)))
            (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e)) := by
    unfold coherentDlogResidueClean welded
    rw [Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hblk]
  -- reverse(dlogLoop1) AVOIDS the shifted-exp slot (>= dfp).
  rw [applyNat_avoids (dfp + eBase + k) (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)) _
    (wellTyped_avoids dfp (dfp + eBase + k) (by omega) _
      (reverse_dlogLoop1_wellTyped D w1 Md numWin_dlog hw1))]
  -- reverse(route) acts like route; route at exp slot reads the accumulator slot of W.
  rw [applyNat_reverse_routeAccToExp w1 Md (dfp + eBase) (dfp + eBase + Md) hbelow (by omega)
      (by omega) (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e),
    routeAccToExp_at_exp w1 Md (dfp + eBase) hbelow
      (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e) k hk]
  -- W is clean at the accumulator slot (welded_acc_clean).
  exact welded_acc_clean D w1 Md numWin_dlog w bits pj numWin gp eBase anc e ainv hw1 k hk

/-- **** S-CLEAN (both legs) **.**  THE missed third leg, stated once: after the Bennett block, the
    accumulator slot AND the shifted exponent slot are both `false` (`S = 0` everywhere it lived). -/
theorem coherentDlogResidueClean_S_clean (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (d1 D w1 Md numWin_dlog e) = S)
    (k : Nat) (hk : k < Md) :
    And (Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
          (cuccaroAdder.augendIdx (1 + 2 * w1) k) = false)
        (Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
          (dlogFootprint w1 Md numWin_dlog + eBase + k) = false) :=
  And.intro
    (coherentDlogResidueClean_acc_clean D w1 Md numWin_dlog w bits pj numWin gp eBase anc e S ainv
      hw hbits hw1 hpj hpj2 heBase hanc hinv hS k hk)
    (coherentDlogResidueClean_exp_clean D w1 Md numWin_dlog w bits pj numWin gp eBase anc e ainv
      hw1 k hk)

/-! ## Section 5. The residue register + `|e>` RE-TRANSPORTED past the uncompute. -/

/-- **The residue register is PRESERVED past both reverses.**  A wire `dfp + p` with
    `p < modNMulFootprint` (`<= eBase`) is `>= dfp` (so `reverse(dlogLoop1)` avoids it) and neither an
    accumulator slot (`>= dfp`) nor a shifted-exp slot (`< dfp+eBase`) (so `reverse(route)` = route
    fixes it): the Bennett block reads it exactly as the M4.5 weld does. -/
theorem coherentDlogResidueClean_preserves_residueBlock (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat) (hw1 : 0 < w1)
    (heBase : modNMulFootprint w bits numWin <= eBase)
    (p : Nat) (hp : p < modNMulFootprint w bits numWin) :
    Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
        (dlogFootprint w1 Md numWin_dlog + p)
      = welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e
          (dlogFootprint w1 Md numWin_dlog + p) := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hbelow : forall j, j < Md -> cuccaroAdder.augendIdx (1 + 2 * w1) j < dfp + eBase :=
    fun j hj => augendIdx_lt_shifted_eBase w1 Md numWin_dlog eBase j hj
  have hblk : Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
      = Gate.applyNat (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog))
          (Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dfp + eBase)))
            (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e)) := by
    unfold coherentDlogResidueClean welded
    rw [Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hblk]
  -- reverse(dlogLoop1) AVOIDS dfp+p (>= dfp).
  rw [applyNat_avoids (dfp + p) (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)) _
    (wellTyped_avoids dfp (dfp + p) (by omega) _
      (reverse_dlogLoop1_wellTyped D w1 Md numWin_dlog hw1))]
  -- reverse(route) = route fixes dfp+p (not acc slot < dfp, not exp slot: dfp+p < dfp+eBase).
  rw [applyNat_reverse_routeAccToExp w1 Md (dfp + eBase) (dfp + eBase + Md) hbelow (by omega)
      (by omega) (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e)]
  exact routeAccToExp_outside w1 Md (dfp + eBase) hbelow
    (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e) (dfp + p)
    (fun j hj => And.intro
      (by have := hbelow j hj
          show Ne (dfp + p) ((1 + 2 * w1) + 2 * j + 1)
          have hlt : (1 + 2 * w1) + 2 * j + 1 < dfp := by rw [hdfp]; unfold dlogFootprint; omega
          omega)
      (by show Ne (dfp + p) ((dfp + eBase) + j); omega))

/-- **The residue register read of the Bennett block EQUALS the M4.5 weld's residue read.**  Every
    residue-register decode position `dfp + (1+2w+(2bits+1)+i)` (`i < bits`) sits inside the residue
    block `[dfp, dfp+modNMulFootprint)`, which `coherentDlogResidueClean_preserves_residueBlock`
    shows is untouched by the uncompute. -/
theorem coherentDlogResidueClean_residue_eq_welded (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat) (hw1 : 0 < w1)
    (hbits : numWin * w = bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) :
    decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
        (Gate.applyNat
          (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
          (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e) := by
  refine decodeReg_congr _ _ bits _ _ (fun i hi => ?_)
  -- position dfp + (1+2w+(2bits+1)+i) with (1+2w+(2bits+1)+i) < modNMulFootprint.
  have hplt : 1 + 2 * w + (2 * bits + 1) + i < modNMulFootprint w bits numWin := by
    unfold modNMulFootprint; rw [hbits]; omega
  exact coherentDlogResidueClean_preserves_residueBlock D w1 Md numWin_dlog w bits pj numWin gp
    eBase anc e ainv hw1 heBase (1 + 2 * w + (2 * bits + 1) + i) hplt

/-- **** RESIDUE READ-OUT -- RE-TRANSPORTED **.**  The residue register of the Bennett S-clean block
    STILL decodes to the per-prime pseudo-residue `modexpProd gp pj Md S % pj` -- the residue SURVIVED
    the uncompute (the register is disjoint from both reverses' support).  Re-proven from M4.5's
    `coherentDlogResidue_residue`, NOT assumed. -/
theorem coherentDlogResidueClean_residue (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (S : Nat)
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (d1 D w1 Md numWin_dlog e) = S) :
    decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
        (Gate.applyNat
          (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = modexpProd gp pj Md S % pj := by
  rw [coherentDlogResidueClean_residue_eq_welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc e
    ainv hw1 hbits heBase]
  exact coherentDlogResidue_residue D w1 Md numWin_dlog w bits pj numWin gp eBase anc e ainv
    hw hbits hw1 hpj hpj2 heBase hanc hinv S hS

/-- **** PSEUDO-RESIDUE VALUE -- RE-TRANSPORTED, UNCONDITIONAL **.**  Fusing the residue read-out with
    the Milestone-2 value chain on the SAME Bennett block: the residue register STILL decodes to the
    pseudo-residue `modexpProd g N (numWin_dlog*w1) e % pj`, `S` DERIVED from `dlogLoop1_value` (no
    hrecon).  Re-transported from M4.5's `coherentDlogResidue_value`. -/
theorem coherentDlogResidueClean_value (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e : Nat) (ainv : Nat -> Nat)
    (g N : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1)
    (hpj : Nat.Prime pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hgp : Nat.Coprime gp pj)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hD : forall k, k < numWin_dlog * w1 -> gp ^ (D k) % pj = Mconst g N k % pj)
    (hclean : cuccaroAdder.ancClean (mulInputOf cuccaroAdder w1 Md numWin_dlog e) Md (1 + 2 * w1))
    (hSfit : (Finset.sum (Finset.range numWin_dlog)
        (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) < 2 ^ Md) :
    decodeReg (fun i => dlogFootprint w1 Md numWin_dlog + (1 + 2 * w + (2 * bits + 1) + i)) bits
        (Gate.applyNat
          (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = modexpProd g N (numWin_dlog * w1) e % pj := by
  rw [coherentDlogResidueClean_residue_eq_welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc e
    ainv hw1 hbits heBase]
  exact coherentDlogResidue_value D w1 Md numWin_dlog w bits pj numWin gp eBase anc e ainv g N
    hw hbits hw1 hpj hpj2 heBase hanc hgp hinv hD hclean hSfit

/-! ## Section 6. `|e>` RE-TRANSPORTED past the uncompute. -/

/-- **The whole dlogLoop1 footprint `[0, dfp)` is RESTORED to the encoded input** by the Bennett
    block: `reverse(route)` agrees the state with `d1` on `[0,dfp)`, then `reverse(dlogLoop1)` cancels
    the loop (`applyNat_reverse_cancel`) and `applyNat_congr_lt` restores `mulInputOf ... e` there.
    Subsumes S-clean (accumulator) and, in particular, PRESERVES `|e>` (the `|e>` register lives at
    `[1+2w1+(2Md+1), dfp)`). -/
theorem coherentDlogResidueClean_below_eq_input (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (d1 D w1 Md numWin_dlog e) = S)
    (q : Nat) (hq : q < dlogFootprint w1 Md numWin_dlog) :
    Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
        (mulInputOf cuccaroAdder w1 Md numWin_dlog e) q
      = mulInputOf cuccaroAdder w1 Md numWin_dlog e q := by
  set dfp := dlogFootprint w1 Md numWin_dlog with hdfp
  have hblk : Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)
      = Gate.applyNat (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog))
          (Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dfp + eBase)))
            (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e)) := by
    unfold coherentDlogResidueClean welded
    rw [Gate.applyNat_seq, Gate.applyNat_seq]
  rw [hblk]
  rw [FormalRV.Arithmetic.applyNat_congr_lt dfp
      (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog))
      (reverse_dlogLoop1_wellTyped D w1 Md numWin_dlog hw1)
      (Gate.applyNat (Gate.reverse (routeAccToExp w1 Md (dfp + eBase)))
        (welded D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv e))
      (d1 D w1 Md numWin_dlog e)
      (fun q' hq' => reverseRoute_welded_eq_d1_below D w1 Md numWin_dlog w bits pj numWin gp eBase anc
        e S ainv hw hbits hw1 hpj hpj2 heBase hanc hinv hS q' hq')
      q hq]
  rw [show d1 D w1 Md numWin_dlog e
      = Gate.applyNat (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e) from rfl,
    applyNat_reverse_cancel (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) dfp
      (dlogLoop1_wellTyped D w1 Md numWin_dlog dfp hw1 (le_refl _))
      (mulInputOf cuccaroAdder w1 Md numWin_dlog e)]

/-- **** e PRESERVED -- RE-TRANSPORTED **.**  The `|e>` register (base `1+2w1+(2Md+1)`, width
    `numWin_dlog*w1`) reads exactly the encoded input `e` after the Bennett block:
    `reverse(dlogLoop1)` recovers `|e>` (it lives entirely inside `[0, dfp)`). -/
theorem coherentDlogResidueClean_e_preserved (D : Nat -> Nat) (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc e S : Nat) (ainv : Nat -> Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (hw1 : 0 < w1) (hpj : 1 < pj) (hpj2 : 2 * pj <= 2 ^ bits)
    (heBase : modNMulFootprint w bits numWin <= eBase) (hanc : eBase + Md <= anc)
    (hinv : forall k, k < Md -> And (ainv k < pj) ((Mconst gp pj k % pj) * ainv k % pj = 1))
    (hS : decodeReg (cuccaroAdder.augendIdx (1 + 2 * w1)) Md
        (d1 D w1 Md numWin_dlog e) = S) :
    decodeReg (fun i => 1 + 2 * w1 + (2 * Md + 1) + i) (numWin_dlog * w1)
        (Gate.applyNat (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e))
      = decodeReg (fun i => 1 + 2 * w1 + (2 * Md + 1) + i) (numWin_dlog * w1)
          (mulInputOf cuccaroAdder w1 Md numWin_dlog e) := by
  refine decodeReg_congr _ _ (numWin_dlog * w1) _ _ (fun i hi => ?_)
  -- the |e> wire 1+2w1+(2Md+1)+i is < dfp (i < numWin_dlog*w1).
  have hlt : 1 + 2 * w1 + (2 * Md + 1) + i < dlogFootprint w1 Md numWin_dlog := by
    unfold dlogFootprint; omega
  exact coherentDlogResidueClean_below_eq_input D w1 Md numWin_dlog w bits pj numWin gp eBase anc e S
    ainv hw hbits hw1 hpj hpj2 heBase hanc hinv hS (1 + 2 * w1 + (2 * Md + 1) + i) hlt

/-! ## Section 7. RESOURCE on the SAME object: the HONEST Bennett overhead.

  `tcount(clean) = tcount(coherentDlogResidue) + tcount(reverse route) + tcount(reverse dlogLoop1)`.
  `reverse` preserves the T-count (generators fixed; `seq` reorders), and route is T-free both ways,
  so this is `tcount(coherentDlogResidue) + 0 + tcount(dlogLoop1)`: the dlog accumulation runs TWICE
  (compute + uncompute).  No free uncompute -- flagged for M5d. -/

/-- `Gate.reverse` preserves the T-count (generators fixed; `seq` reorders). -/
theorem tcount_reverse (g : Gate) : Gate.tcount (Gate.reverse g) = Gate.tcount g := by
  induction g with
  | I => rfl
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | seq g1 g2 ih1 ih2 =>
      show Gate.tcount (Gate.reverse g2) + Gate.tcount (Gate.reverse g1)
          = Gate.tcount g1 + Gate.tcount g2
      rw [ih1, ih2]; omega

/-- **** RESOURCE HEADLINE -- the HONEST Bennett overhead **.**  On the SAME `coherentDlogResidueClean`
    gate whose S-clean + value chain are closed above:
      tcount(clean) = tcount(coherentDlogResidue)  +  0 (reverse route, all-CNOT SWAPs)
                      +  tcount(dlogLoop1) (the UNCOMPUTE -- dlog accumulation runs a SECOND time).
    So the block roughly DOUBLES the dlogLoop1 accumulation cost (compute S + uncompute S).  This is
    the genuine Bennett price; NO free uncompute is claimed.  Flag for M5d resource accounting. -/
theorem tcount_coherentDlogResidueClean (D : Nat -> Nat)
    (w1 Md numWin_dlog : Nat)
    (w bits pj numWin gp eBase anc : Nat) (ainv : Nat -> Nat) :
    Gate.tcount (coherentDlogResidueClean D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      = Gate.tcount (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
        + Gate.tcount (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog) := by
  show Gate.tcount (coherentDlogResidue D w1 Md numWin_dlog w bits pj numWin gp eBase anc ainv)
      + (Gate.tcount (Gate.reverse (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase)))
        + Gate.tcount (Gate.reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog)))
    = _
  rw [tcount_reverse (routeAccToExp w1 Md (dlogFootprint w1 Md numWin_dlog + eBase)),
      tcount_reverse (dlogLoop1 cuccaroAdder D w1 Md numWin_dlog),
      tcount_routeAccToExp]
  omega

/-! ## Section 8. Axiom audit: every headline is #verify_clean. -/

#verify_clean applyNat_reverse_routeAccToExp
#verify_clean welded_shifted
#verify_clean welded_exp_S
#verify_clean welded_acc_clean
#verify_clean reverseRoute_welded_eq_d1_below
#verify_clean reverse_dlogLoop1_wellTyped
#verify_clean coherentDlogResidueClean_acc_clean
#verify_clean coherentDlogResidueClean_exp_clean
#verify_clean coherentDlogResidueClean_S_clean
#verify_clean coherentDlogResidueClean_preserves_residueBlock
#verify_clean coherentDlogResidueClean_residue_eq_welded
#verify_clean coherentDlogResidueClean_residue
#verify_clean coherentDlogResidueClean_value
#verify_clean coherentDlogResidueClean_below_eq_input
#verify_clean coherentDlogResidueClean_e_preserved
#verify_clean tcount_reverse
#verify_clean tcount_coherentDlogResidueClean

/-! ## Section 9. Committed non-vacuity witness (re-checked every build).

  A FULLY concrete instance where BOTH the S-clean legs AND the residue re-transport are checked with
  every side-condition discharged (no assumed hypothesis).  Dlog side (SAME as the M4.5 / Milestone-2
  witness): `g = 3`, `N = 5`, `pj = 7`, `w1 = 2`, `numWin_dlog = 2`, `e = 3`, table
  `D = [1, 4, 0, ...]` -- so the windowed dlog sum is `5` and `S = 5 % 2^4 = 5`.  Residue side:
  `Md = 4` exp bits, `gp = 3`, `w = 2`, `bits = 4`, `numWin = 2`, `eBase = 19` (= footprint), `anc = 23`,
  per-bit inverses `ainv = [5, 4, 2, 4]` (`3*5 = 2*4 = 4*2 = 1 mod 7`).  The pseudo-residue is
  `modexpProd 3 5 4 3 % 7 = 5`, and the accumulator/exponent slots are `false` -- both PROVEN on the
  literal Bennett gate. -/

/-- The committed dlog table. -/
private def Dwit : Nat -> Nat := fun j => if j = 0 then 1 else if j = 1 then 4 else 0

/-- The committed per-bit modular inverse table. -/
private def ainvWit : Nat -> Nat := fun k => [5, 4, 2, 4].getD k 0

/-- `S = 5` for the committed instance, DERIVED from `dlogLoop1_value` (the accumulator decodes to the
    windowed dlog sum mod `2^Md`). -/
private theorem hS_wit :
    decodeReg (cuccaroAdder.augendIdx (1 + 2 * 2)) 4 (d1 Dwit 2 4 2 3) = 5 := by
  have hval := dlogLoop1_value cuccaroAdder Dwit 2 4 2 3 (by decide)
    (by show mulInputOf cuccaroAdder 2 4 2 3 (1 + 2 * 2) = false
        exact mulInputOf_low cuccaroAdder 2 4 2 3 (1 + 2 * 2) (by decide) (by decide))
  show decodeAccOf cuccaroAdder (Gate.applyNat (dlogLoop1 cuccaroAdder Dwit 2 4 2) _) (1 + 2 * 2) 4 = 5
  rw [hval]; decide

/-- **Committed: the accumulator slot `augendIdx 2` is `false` after the Bennett block** (S = 5
    uncomputed out of the adder). -/
example :
    Gate.applyNat (coherentDlogResidueClean Dwit 2 4 2 2 4 7 2 3 19 23 ainvWit)
        (mulInputOf cuccaroAdder 2 4 2 3)
        (cuccaroAdder.augendIdx (1 + 2 * 2) 2) = false :=
  coherentDlogResidueClean_acc_clean Dwit 2 4 2 2 4 7 2 3 19 23 3 5 ainvWit
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro k hk; interval_cases k <;> exact by decide)
    hS_wit 2 (by decide)

/-- **Committed: the shifted exponent slot `dfp+eBase+2` is `false` after the Bennett block** (where
    M4.5 left `S`; now cleared). -/
example :
    Gate.applyNat (coherentDlogResidueClean Dwit 2 4 2 2 4 7 2 3 19 23 ainvWit)
        (mulInputOf cuccaroAdder 2 4 2 3)
        (dlogFootprint 2 4 2 + 19 + 2) = false :=
  coherentDlogResidueClean_exp_clean Dwit 2 4 2 2 4 7 2 3 19 23 3 ainvWit (by decide) 2 (by decide)

/-- **Committed: the residue register STILL decodes to the pseudo-residue `5`** past the uncompute
    (`modexpProd 3 5 4 3 % 7 = 5`) -- the residue survived, the dlog sum is gone. -/
example :
    decodeReg (fun i => dlogFootprint 2 4 2 + (1 + 2 * 2 + (2 * 4 + 1) + i)) 4
        (Gate.applyNat (coherentDlogResidueClean Dwit 2 4 2 2 4 7 2 3 19 23 ainvWit)
          (mulInputOf cuccaroAdder 2 4 2 3))
      = 5 := by
  rw [coherentDlogResidueClean_value Dwit 2 4 2 2 4 7 2 3 19 23 3 ainvWit 3 5
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by decide)
    (by intro k hk; interval_cases k <;> exact by decide)
    (by intro k hk; interval_cases k <;> exact by decide)
    (by show mulInputOf cuccaroAdder 2 4 2 3 (1 + 2 * 2) = false
        exact mulInputOf_low cuccaroAdder 2 4 2 3 (1 + 2 * 2) (by decide) (by decide))
    (by decide)]
  decide

/-- **Committed: the HONEST Bennett overhead** -- the block's T-count is the M4.5 weld's PLUS a second
    full `dlogLoop1` accumulation (the uncompute).  Stated on the concrete instance. -/
example :
    Gate.tcount (coherentDlogResidueClean Dwit 2 4 2 2 4 7 2 3 19 23 ainvWit)
      = Gate.tcount (coherentDlogResidue Dwit 2 4 2 2 4 7 2 3 19 23 ainvWit)
        + Gate.tcount (dlogLoop1 cuccaroAdder Dwit 2 4 2) :=
  tcount_coherentDlogResidueClean Dwit 2 4 2 2 4 7 2 3 19 23 ainvWit

end FormalRV.CFS
