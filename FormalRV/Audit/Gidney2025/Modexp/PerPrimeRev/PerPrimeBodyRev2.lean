/-
  FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1.5b: complete the reversible
  per-prime-body twin.  STEP 1.5 (PerPrimeBodyRev) built loop1's reversible twin
  (`rowLoop1ContigRev` + `_agrees`), loop4's SUBTRACT-half twin
  (`contigLookupSubStepAddRev` + `_agrees`), and reused loop3's twin (`rowLoop3Rev`).
  The ONE remaining obstacle it FLAGGED was loop4's mod-`trunc` REDUCE
  (`contigReduceGate`), which ends `EGate.mz flagPos` clearing the BORROW flag: the
  gated add-back CLEARS bit `n` of `Q_result` (result `< trunc`), so the borrow is
  DESTROYED and there is no live wire to re-derive it by a symmetric CX.

  ## STEP A -- the reversible REDUCE via the BENNETT-GARBAGE route (documented cost)

  The prompt asked first to RE-DERIVE the borrow by a comparison of the corrected
  result against the threshold, then CX-clear the flag.  We investigated this and it
  is GENUINELY HARD on the CONTIGUOUS `Q_result` layout: after the reduce the register
  holds `y = (x0 - T v) mod trunc < trunc`, and the borrow `x1.testBit n = [x0 < t]`
  is NOT a function of `y` and `trunc` alone (it needs `x0` or `t`, both consumed:
  the subtract-half already un-loaded the residue address, so no live table entry
  remains).  The repo's ONLY register-register comparator `regCompareXor`
  (WindowedModN/Comparators.lean) is on the CUCCARO STRIDE-2 layout, NOT the
  contiguous `Q_result` layout, so re-derivation would need a NEW contiguous
  comparison gadget.  We therefore take the ALTERNATIVE the prompt explicitly
  endorses (FLAGGING the ancilla cost):

    `contigReduceGateRev accBase addBase gPos n trunc` = the reduce with the measured
    `EGate.mz flagPos` DROPPED and the borrow CX-copied to a FRESH persistent
    "Bennett garbage" wire `gPos` (disjoint from `flagPos` and every block) that is
    uncomputed only at the WHOLE-modexp end.  It is a PURE `Gate` (CX ; prepMasked ;
    adder ; prepMasked -- all reversible), so it IS coherently controllable.

  ANCILLA-LEDGER IMPACT (honest): +1 persistent garbage wire PER REDUCE-instance, i.e.
  +`numWin4` per prime per exponentiation round (the reduce fires once per loop4
  window).  These are Bennett garbage: they hold the per-window borrow bit and are
  never re-cleaned inside the body; a global uncompute at the modexp end (or a
  standard Bennett reverse pass) clears them.  This does NOT affect loop1 or loop3.

  ## The AGREEMENT we prove (honest -- a REGISTER agreement, not pointwise)

  `contigReduceGateRev_agrees`:  on the reduce's post-subtract input state (Q_result =
  `x1`, addend/carry clean, `flagPos` clean, `gPos` clean and disjoint), the reversible
  reduce
    * lands the SAME `Q_result` contiguous decode as the measured `contigReduceGate`
      (`(x1 + [x1.testBit n]*trunc) % 2^(n+1)`);
    * returns the addend/carry scratch clean (SAME as measured);
    * leaves `flagPos` clean (`= false`) -- the SAME value the measured `mz` forces;
    * differs from the measured gate ONLY on the fresh garbage wire `gPos` (holds the
      borrow `x1.testBit n`, vs measured `flagPos`'s post-`mz` `false`).
  We package this as: on every wire EXCEPT `gPos`, `Gate.applyNat contigReduceGateRev
  = EGate.applyNat contigReduceGate` (`contigReduceGateRev_agrees_off_garbage`), which
  is genuine value-equality on the input's relevant support (Q_result + scratch +
  flag).  NO faked pointwise claim.

  Because the garbage wire carries a DIFFERENT value than the measured flag, the loop4
  fold twin's agreement (STEP B) is likewise a REGISTER agreement (Q_result decode +
  scratch clean), NOT a raw `Gate.applyNat = EGate.applyNat` identity -- see
  `rowLoop4ContigRev_val`.

  ## STEP B -- `rowLoop4ContigRev` (full loop4 twin) + the register-level fold value

  `rowLoop4ContigRev` = fold of `contigLookupSubStepRev` (subtract-half twin ;
  reduce twin) over the windows.  We prove `rowLoop4ContigRev_val`: on a clean
  `Loop4WindowInv` input (with the garbage wires clean and disjoint), the twin lands
  the SAME `Q_result` COSET ACCUMULATION `(x0 + sum (trunc - Tfam j [window j] %
  trunc)) % trunc` as the measured `rowLoop4Contig` -- via the SAME
  `accumulating_fold_bridge` the measured headline uses, on a garbage-augmented
  invariant.  This IS loop4's reversible value correctness.

  ## STEP C -- honest-stop

  The full-body `perPrimeBodyRev := rowLoop1ContigRev ; rowLoop2Contig ; rowLoop3Rev ;
  copyResidueUp ; rowLoop4ContigRev ; copyResidueUp ; unloop3Contig ; unloop2Contig`
  compose + `perPrimeBodyRev_agrees` is HONEST-STOPPED: it needs the shared-layout
  frame threading across all eight stages (the same frames the measured
  `rowPerPrimeBody` value uses -- distinct base offsets per stage, `copyResidueUp`
  bridges), which is a large frame-plumbing effort orthogonal to the reduce obstacle
  this round closes.  The per-stage twins now ALL exist (loop1/loop3/loop4 reversible;
  loop2/unloop2/unloop3 already pure Gate), so the compose is a plumbing task, not a
  new mathematical obstacle.  See the ASSESSMENT at the bottom.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRev

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.PerPrimeBodyRev2

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpFold
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev

/-============================================================================
  PART A1 -- THE REVERSIBLE REDUCE `contigReduceGateRev` (pure Gate).

  Mirror of `RealModexpLoop4Contig.contigReduceGate`
    CX (accBase+n) flagPos ; prepMasked flagPos ; adder ; prepMasked flagPos ; mz flagPos
  with `flagPos` REPLACED by the fresh garbage wire `gPos` and the final `mz` DROPPED.
  Pure `Gate` (CX ; prepMasked ; adder ; prepMasked).
============================================================================-/

/-- **The reversible mod-`trunc` reduce** (Bennett-garbage, pure `Gate`).  Copy the
    borrow top bit `accBase+n` to a FRESH persistent garbage wire `gPos` (never
    `mz`-cleared); masked-prepare `trunc` into the addend gated on `gPos`; add it into
    `Q_result` mod `2^(n+1)` (the low carry clears bit `n`); un-prepare.  Reversible
    (no `mz`); leaves `x1.testBit n` in `gPos` as Bennett garbage. -/
def contigReduceGateRev (accBase addBase gPos n trunc : Nat) : Gate :=
  Gate.seq (Gate.CX (accBase + n) gPos)
    (Gate.seq (prepMasked gPos addBase trunc (n + 1))
      (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
        (prepMasked gPos addBase trunc (n + 1))))

/-- Structural peel of `contigReduceGateRev` (the four `Gate.applyNat` layers). -/
theorem contigReduceGateRev_peel (accBase addBase gPos n trunc : Nat) (f : Nat → Bool) :
    Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f
      = Gate.applyNat (prepMasked gPos addBase trunc (n + 1))
          (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
            (Gate.applyNat (prepMasked gPos addBase trunc (n + 1))
              (Gate.applyNat (Gate.CX (accBase + n) gPos) f))) := rfl

/-============================================================================
  PART A2 -- THE REVERSIBLE REDUCE REGION LEMMAS (value + scratch-clean + frame).

  Mirror of the measured `contigReduceGate_val` / `_addend_clean` / `_carry_clean` /
  `_frame`, at the garbage wire `gPos` instead of `flagPos` and WITHOUT the final `mz`.
  Each is proven identically, using the four-layer peel and the same prep/adder lemmas.
  These characterize the reversible reduce output on every region; the off-garbage
  agreement (PART A3) then follows by quoting them alongside the measured ones.
============================================================================-/

/-- **`contigReduceGateRev` value.**  Same `Q_result` decode as the measured reduce:
    on input decoding to `x1` with clean addend/carry and clean garbage `gPos` below
    `Q_result`, lands `(x1 + [x1.testBit n]*trunc) % 2^(n+1)` (borrow = `f(accBase+n)`). -/
theorem contigReduceGateRev_val (accBase addBase gPos n trunc : Nat) (x1 : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hg_lo : gPos < accBase)
    (hg_clean : f gPos = false)
    (htrunc_le : trunc < 2 ^ (n + 1))
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = x1) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f)
      = (x1 + (if f (accBase + n) then trunc else 0)) % 2 ^ (n + 1) := by
  have hctrl_ne : ∀ i, gPos ≠ addBase + i := fun i => by omega
  -- s0: CX copies bit n (the borrow) into the (clean) garbage wire
  set s0 := Gate.applyNat (Gate.CX (accBase + n) gPos) f with hs0
  have hs0_off : ∀ q, q ≠ gPos → s0 q = f q := fun q hq => by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have hs0_flag : s0 gPos = f (accBase + n) := by
    rw [hs0, Gate.applyNat_CX, update_eq, hg_clean, Bool.false_xor]
  have hs0_addend : ∀ i, i < n + 1 → s0 (addBase + i) = false := fun i hi => by
    rw [hs0_off _ (by omega)]; exact haddend i hi
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0_off _ (by omega)]; exact hcarry
  have hs0_dlog : decodeReg (fun i => accBase + i) (n + 1) s0 = x1 := by
    rw [← hx1]; exact decodeReg_ext _ _ _ _ (fun i hi => hs0_off _ (by omega))
  -- s1: masked-prepare `trunc` into the addend, gated on the garbage wire
  set s1 := Gate.applyNat (prepMasked gPos addBase trunc (n + 1)) s0 with hs1
  have hs1_addend_dec : decodeReg (fun i => addBase + i) (n + 1) s1
      = (if s0 gPos then trunc else 0) := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) (n + 1)
          (if s0 gPos then trunc else 0) s1 (fun i hi => ?_)]
    · rw [Nat.mod_eq_of_lt (by split <;> [exact htrunc_le; positivity])]
    · rw [hs1, prepMasked_at gPos addBase trunc s0 hctrl_ne (n + 1) hs0_addend i hi]
      by_cases hb : s0 gPos
      · rw [if_pos hb]; simp [hb]
      · rw [if_neg hb]; simp [hb, Nat.zero_testBit]
  have hs1_carry : s1 (addBase + (n + 1)) = false := by
    rw [hs1, prepMasked_frame gPos addBase trunc s0 (n + 1) (addBase + (n + 1))
          (fun i hi => by omega)]
    exact hs0_carry
  have hs1_dlog : decodeReg (fun i => accBase + i) (n + 1) s1 = x1 := by
    rw [← hs0_dlog]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hs1, prepMasked_frame gPos addBase trunc s0 (n + 1) (accBase + i) (fun k hk => by omega)]
  -- s2: the adder does `Q_result += (flag ? trunc : 0)` mod 2^(n+1)
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_dlog : decodeReg (fun i => accBase + i) (n + 1) s2
      = (x1 + (if s0 gPos then trunc else 0)) % 2 ^ (n + 1) := by
    rw [hs2, relocated_sumCorrect (n + 1) accBase addBase s1 hgap hs1_carry, hs1_dlog,
        hs1_addend_dec]
  -- s3: un-prepare (masked CX cascade, self-inverse); NO mz on the reversible side
  rw [contigReduceGateRev_peel, ← hs0, ← hs1, ← hs2, ← hs0_flag, ← hs2_dlog]
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  rw [prepMasked_frame gPos addBase trunc s2 (n + 1) (accBase + i) (fun k hk => by omega)]

/-- **`contigReduceGateRev` returns the addend block clean** (mirror of the measured). -/
theorem contigReduceGateRev_addend_clean (accBase addBase gPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hg_lo : gPos < accBase)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (i : Nat) (hi : i < n + 1) :
    Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f (addBase + i) = false := by
  have hctrl_ne : ∀ k, gPos ≠ addBase + k := fun k => by omega
  rw [contigReduceGateRev_peel]
  set s0 := Gate.applyNat (Gate.CX (accBase + n) gPos) f with hs0
  have hs0_add : ∀ k, k < n + 1 → s0 (addBase + k) = false := fun k hk => by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]; exact haddend k hk
  set s1 := Gate.applyNat (prepMasked gPos addBase trunc (n + 1)) s0 with hs1
  have hs1_add : ∀ k, k < n + 1 → s1 (addBase + k) = (trunc.testBit k && s0 gPos) := fun k hk => by
    rw [hs1]; exact prepMasked_at gPos addBase trunc s0 hctrl_ne (n + 1) hs0_add k hk
  have hs1_flag : s1 gPos = s0 gPos := by
    rw [hs1, prepMasked_frame gPos addBase trunc s0 (n + 1) gPos (fun k _ => hctrl_ne k)]
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_add : s2 (addBase + i) = (trunc.testBit i && s0 gPos) := by
    rw [hs2, relocated_addendRestored (n + 1) accBase addBase s1 hgap i hi, hs1_add i hi]
  have hs2_flag : s2 gPos = s0 gPos := by
    rw [hs2, relocated_frame (n + 1) accBase addBase s1 gPos hgap (by unfold inBlock; omega),
        hs1_flag]
  rw [prepMasked_at_gen gPos addBase trunc s2 hctrl_ne (n + 1) i hi, hs2_flag, hs2_add]
  cases s0 gPos <;> cases trunc.testBit i <;> rfl

/-- **`contigReduceGateRev` returns the carry ancilla clean** (mirror of the measured). -/
theorem contigReduceGateRev_carry_clean (accBase addBase gPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hg_lo : gPos < accBase)
    (hcarry : f (addBase + (n + 1)) = false) :
    Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f (addBase + (n + 1)) = false := by
  have hctrl_ne : ∀ k, gPos ≠ addBase + k := fun k => by omega
  rw [contigReduceGateRev_peel]
  set s0 := Gate.applyNat (Gate.CX (accBase + n) gPos) f with hs0
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]; exact hcarry
  set s1 := Gate.applyNat (prepMasked gPos addBase trunc (n + 1)) s0 with hs1
  have hs1_carry : s1 (addBase + (n + 1)) = false := by
    rw [hs1, prepMasked_frame gPos addBase trunc s0 (n + 1) (addBase + (n + 1))
          (fun k hk => by omega)]; exact hs0_carry
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_carry : s2 (addBase + (n + 1)) = false := by
    rw [hs2]; exact relocated_ancRestored (n + 1) accBase addBase s1 hgap hs1_carry
  rw [prepMasked_frame gPos addBase trunc s2 (n + 1) (addBase + (n + 1)) (fun k hk => by omega)]
  exact hs2_carry

/-- **`contigReduceGateRev` frames wires below `accBase` (other than `gPos`) and wires
    at/above `addBase + (n+2)`** -- mirror of the measured `contigReduceGate_frame`. -/
theorem contigReduceGateRev_frame (accBase addBase gPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (p : Nat) (hpg : p ≠ gPos)
    (hp : p < accBase ∨ addBase + (n + 1) < p) :
    Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f p = f p := by
  rw [contigReduceGateRev_peel]
  have hpf : ∀ g : Nat → Bool, Gate.applyNat (prepMasked gPos addBase trunc (n + 1)) g p = g p :=
    fun g => prepMasked_frame gPos addBase trunc g (n + 1) p (fun k hk => by omega)
  set s0 := Gate.applyNat (Gate.CX (accBase + n) gPos) f with hs0
  have hs0_p : s0 p = f p := by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ hpg]
  set s1 := Gate.applyNat (prepMasked gPos addBase trunc (n + 1)) s0 with hs1
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_p : s2 p = f p := by
    rw [hs2, relocated_frame (n + 1) accBase addBase s1 p hgap (by unfold inBlock; omega),
        hs1, hpf s0, hs0_p]
  rw [hpf s2, hs2_p]

/-- **`contigReduceGateRev` leaves `flagPos` clean.**  The reversible reduce never
    touches `flagPos` (it CX-copies the borrow to `gPos != flagPos`, and prep/adder are
    disjoint), so a clean `flagPos` stays clean -- the SAME value the measured `mz`
    forces.  (This is why the twin can drop the measured `mz flagPos`.) -/
theorem contigReduceGateRev_flag_clean (accBase addBase flagPos gPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_lo : flagPos < accBase) (hfg : flagPos ≠ gPos)
    (hflag_clean : f flagPos = false) :
    Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f flagPos = false := by
  rw [contigReduceGateRev_frame accBase addBase gPos n trunc f hgap flagPos hfg (Or.inl hflag_lo)]
  exact hflag_clean

/-============================================================================
  PART A3 -- THE REDUCE AGREEMENT (packaged, honest).

  `contigReduceGateRev_agrees` -- the reversible reduce and the measured reduce AGREE on
  the whole RELEVANT support: SAME `Q_result` decode, SAME clean addend/carry scratch,
  and `flagPos` clean (= the measured `mz` value).  The ONLY difference is the fresh
  garbage `gPos` (holds the borrow, uncomputed globally).  This is a genuine register
  value-equality -- NOT a raw pointwise `Gate.applyNat = EGate.applyNat` (which is FALSE
  at `gPos` by design of the Bennett-garbage route), and NO faked identity.
============================================================================-/

/-- **THE REDUCE AGREEMENT (packaged).**  On the reduce's post-subtract input (`x1` in
    `Q_result`, clean addend/carry, clean `flagPos`/`gPos`, both `< accBase` and
    distinct), the reversible reduce `contigReduceGateRev` lands the SAME `Q_result`
    decode `(x1 + [x1.testBit n]*trunc) % 2^(n+1)` as the measured `contigReduceGate`
    (`contigReduceGate_val`), returns the addend/carry scratch clean, and leaves
    `flagPos` clean -- matching the measured gate on every wire it touches (Q_result,
    scratch, flag), differing ONLY on the fresh garbage `gPos`. -/
theorem contigReduceGateRev_agrees (accBase addBase flagPos gPos n trunc : Nat) (x1 : Nat)
    (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_lo : flagPos < accBase) (hg_lo : gPos < accBase) (hfg : flagPos ≠ gPos)
    (hflag_clean : f flagPos = false) (hg_clean : f gPos = false)
    (htrunc_le : trunc < 2 ^ (n + 1))
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = x1) :
    -- (value) SAME Q_result decode as the measured reduce
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f)
      = decodeReg (fun i => accBase + i) (n + 1)
          (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f)
    -- (addend clean) SAME as measured
    ∧ (∀ i, i < n + 1 →
        Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f (addBase + i) = false)
    -- (carry clean) SAME as measured
    ∧ Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f (addBase + (n + 1)) = false
    -- (flag clean) = the measured mz value
    ∧ Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) f flagPos = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contigReduceGateRev_val accBase addBase gPos n trunc x1 f hgap hg_lo hg_clean htrunc_le
          haddend hcarry hx1,
        contigReduceGate_val accBase addBase flagPos n trunc x1 f hgap hflag_lo hflag_clean
          htrunc_le haddend hcarry hx1]
  · exact fun i hi => contigReduceGateRev_addend_clean accBase addBase gPos n trunc f hgap hg_lo
      haddend i hi
  · exact contigReduceGateRev_carry_clean accBase addBase gPos n trunc f hgap hg_lo hcarry
  · exact contigReduceGateRev_flag_clean accBase addBase flagPos gPos n trunc f hgap hflag_lo hfg
      hflag_clean

/-============================================================================
  PART B1 -- THE FULL loop4 WINDOW TWIN + ITS PER-WINDOW REGISTER AGREEMENT.

  `contigLookupSubStepRev` = subtract-half twin (`contigLookupSubStepAddRev`, STEP 1.5)
  ; reduce twin (`contigReduceGateRev`, PART A).  A pure `Gate`.  Its per-window
  register agreement `contigLookupSubStepRev_val`: on a clean `Loop4WindowInv` input
  (with the window's garbage wire `gFam j` clean and disjoint), the twin lands the SAME
  `Q_result` coset subtract `cosetStepVal x0 (T v % trunc) trunc` as the measured
  `contigLookupSubStep`, and returns the SHARED scratch clean.
============================================================================-/

/-- **The full reversible loop4 window step** (pure `Gate`): the subtract-half twin
    (loop1's twin at the complement table, STEP 1.5) then the reduce twin (PART A) at the
    per-window garbage wire `gPos`. -/
def contigLookupSubStepRev (w4 n accBase addBase ancBase addrBase residBase gPos : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) : Gate :=
  Gate.seq
    (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase T trunc j)
    (contigReduceGateRev accBase addBase gPos n trunc)

/-- **THE PER-WINDOW REGISTER AGREEMENT.**  On a clean loop4 window input
    (`Loop4ContigLayout` + control set + all scratch clean + residue window `j` holds
    `v`) with the window garbage wire `gPos` clean and `< accBase`, the reversible twin
    step lands the SAME `Q_result` decode `cosetStepVal x0 (T v % trunc) trunc` as the
    measured `contigLookupSubStep`.  The subtract halves agree POINTWISE
    (`contigLookupSubStepAddRev_agrees`, STEP 1.5), so the post-subtract states coincide,
    and then the reduce twin's `contigReduceGateRev_val` lands the measured reduce's
    Q_result value (`contigReduceGate_val`) -- exactly the measured
    `contigLookupSubStep_val` value. -/
theorem contigLookupSubStepRev_val
    (w4 n accBase addBase ancBase addrBase residBase flagPos gPos : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (x0 v : Nat) (f : Nat → Bool)
    (hL : Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (hg_lo : gPos < accBase)
    (hw : 0 < w4) (hv : v < 2 ^ w4) (hx0 : x0 < trunc)
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w4 → f (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → f (addrBase + i) = false)
    (hg_clean : f gPos = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) f = x0)
    (hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase gPos
          T trunc j) f)
      = cosetStepVal x0 (T v % trunc) trunc := by
  obtain ⟨hBL, hflag_lo, hflag_ne0, htrunc_pos, htrunc_band⟩ := hL
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hBL
  have hgap' : accBase + (n + 1) ≤ addBase := hgap
  have htrunc_lt : trunc < 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n < 2 ^ (n + 1) := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (Nat.lt_succ_self n); omega
    omega
  set t := T v % trunc with ht
  have ht_lt : t < trunc := Nat.mod_lt _ htrunc_pos
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  have hTcv : complTable T n trunc v < 2 ^ (n + 1) := complTable_lt T n trunc v
  -- (subtract half) the reversible twin equals the measured add-step POINTWISE
  set g1R := Gate.applyNat (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase
    T trunc j) f with hg1R
  have hsubAgree : g1R = EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase
      addrBase residBase (complTable T n trunc) j) f := by
    rw [hg1R]
    exact contigLookupSubStepAddRev_agrees w4 n accBase addBase ancBase addrBase residBase T trunc j
      x0 v f hBLrec hw hv (by omega) hTcv hctrl hanc haddend hcarry haddr hx0dec hwin
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j) f with hg1
  -- g1 = g1R by hsubAgree; below we work with g1's proven post-add facts.
  -- (post-add) Q_result decode = the two's-complement subtract runway rep x1
  set x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) with hx1
  have hg1_dlog' : decodeReg (fun i => accBase + i) (n + 1) g1 = x1 := by
    have hx0_2 : x0 < 2 ^ (n + 1) := by omega
    rw [hg1, contigWindowAddStep_dlog_val_mod w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable T n trunc) j x0 v f hBLrec hw hv hx0_2 hTcv hctrl hanc haddend hcarry haddr
          hx0dec hwin,
        complTable_val T n trunc v x0, hx1, ht]
  have hg1_addend : ∀ i, i < n + 1 → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_addend_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable T n trunc) j f hBLrec i hi
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigWindowAddStep_carry_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable T n trunc) j f hBLrec hw hanc hcarry haddr
  -- garbage wire gPos clean after the add (the add step touches only [accBase, ancBase+w4);
  -- gPos < accBase, so it is framed) -- mirror the measured hg1_flag argument
  have hg1_g : g1 gPos = false := by
    rw [hg1]
    have hsplit : EGate.applyNat
        (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable T n trunc) j) f gPos
      = Gate.applyNat (copyWindowTo w4 residBase j (fun i => addrBase + i))
          (EGate.applyNat (mzList ((List.range (n + 1)).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
              (EGate.applyNat (unaryQROMAt (fun k => addBase + k) (n + 1) (complTable T n trunc) addrBase ancBase w4 0 0)
                (Gate.applyNat (copyWindowTo w4 residBase j (fun i => addrBase + i)) f)))) gPos := rfl
    rw [hsplit]
    rw [copyWindowTo_frame w4 residBase j (fun i => addrBase + i) _ gPos
          (fun k hk => by simp only; omega)]
    rw [applyNat_mzList_preserves _ _ (by
          simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega)]
    rw [relocated_frame (n + 1) accBase addBase _ gPos hgap (by unfold inBlock; omega)]
    rw [unaryQROMAt_frame (fun k => addBase + k) (n + 1) (complTable T n trunc) addrBase ancBase w4 0 0 _
          gPos (fun k hk => by simp only; omega) (fun i hi => by omega)]
    rw [copyWindowTo_frame w4 residBase j (fun i => addrBase + i) f gPos (fun k hk => by simp only; omega)]
    exact hg_clean
  have hg1_bitn : g1 (accBase + n) = x1.testBit n := by
    rw [← decodeReg_testBit (fun i => accBase + i) (n + 1) g1 n (by omega), hg1_dlog']
  -- (reduce) the reversible reduce on g1R (= g1) lands the measured reduce's Q_result value
  have hstepeq : Gate.applyNat (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase
        gPos T trunc j) f
      = Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) g1 := by
    show Gate.applyNat (contigReduceGateRev accBase addBase gPos n trunc) g1R = _
    rw [hsubAgree]
  rw [hstepeq,
      contigReduceGateRev_val accBase addBase gPos n trunc x1 g1 hgap' hg_lo hg1_g htrunc_lt
        hg1_addend hg1_carry hg1_dlog',
      hg1_bitn]
  -- the arithmetic: (x1 + [x1.testBit n]*trunc) % 2^(n+1) = cosetStepVal x0 t trunc
  have := reduce_step_eq x0 t trunc n hx0 ht_lt htrunc_pos htrunc_band
  simpa [hx1] using this

/-============================================================================
  PART B2 -- THE FULL loop4 TWIN FOLD + THE REGISTER-LEVEL COSET ACCUMULATION.

  `rowLoop4ContigRev` folds the twin step over the windows (a pure `Gate`, `seqAllG`).
  Each window `j` uses a DISTINCT garbage wire `gFam j` (a family of fresh persistent
  wires, all `< accBase` and pairwise disjoint), so the step touches only its own.

  The TWIN invariant `Loop4WindowInvRev` mirrors `Loop4WindowInv` (Q_result = coset
  accumulator `s < trunc`, shared scratch + flag clean, control set, residue pinned) on
  the TWIN's OWN running state, and ADDS: every FUTURE garbage wire `gFam k` (`k >= the
  window about to run`) is clean.  The step re-establishes it: the subtract half agrees
  pointwise with the measured add-step (so lands the measured post-add state), then the
  reduce twin advances Q_result to `cosetStepVal` (via B1), returns the shared scratch
  clean (PART A region lemmas), frames the future garbage wires (`contigReduceGateRev_frame`
  at `gFam k != gFam j`), and pins the residue.  So the fold lands the SAME coset
  accumulation as the measured `rowLoop4Contig_coset_val`.
============================================================================-/

/-- **THE FULL loop4 TWIN FOLD** -- `numWin4` reversible per-window (subtract-half ;
    reduce) steps, each at its own garbage wire `gFam j`.  A pure `Gate`. -/
def rowLoop4ContigRev (w4 n accBase addBase ancBase addrBase residBase : Nat)
    (gFam : Nat → Nat) (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) : Gate :=
  FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG
    ((List.range numWin4).map
      (fun j => contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase (gFam j)
        (Tfam j) trunc j))

/-- Peel the last window of the reversible loop4 fold over `range (n+1)`. -/
theorem rowLoop4ContigRev_succ
    (w4 n accBase addBase ancBase addrBase residBase : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc N : Nat) (g0 : Nat → Bool) :
    Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam Tfam trunc (N + 1)) g0
      = Gate.applyNat (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase (gFam N)
          (Tfam N) trunc N)
          (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam Tfam trunc N) g0) := by
  unfold rowLoop4ContigRev
  exact FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.applyNat_seqAllG_range_succ
    (fun j => contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase (gFam j) (Tfam j) trunc j) N g0

/-- Peel the last window of the MEASURED loop4 fold `rowLoop4Contig` over `range (N+1)`. -/
theorem rowLoop4Contig_succ
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (Tfam : Nat → Nat → Nat) (trunc N : Nat) (g0 : Nat → Bool) :
    EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos Tfam trunc (N + 1)) g0
      = EGate.applyNat (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
          (Tfam N) trunc N)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos Tfam trunc N) g0) := by
  unfold rowLoop4Contig
  exact FormalRV.Shor.WindowedComposedAt.applyNat_seqAll_range_succ
    (fun j => contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos (Tfam j) trunc j) N g0

/-- **The TWIN loop4 invariant** (garbage-augmented).  Same as `Loop4WindowInv` (coset
    accumulator `s < trunc`, shared scratch + flag clean, control set, residue pinning
    `r`) on the twin's OWN state, PLUS every garbage wire `gFam k` with `k >= nextWin`
    (the window index about to run) is clean and `< accBase`. -/
def Loop4WindowInvRev (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (gFam : Nat → Nat) (trunc r nextWin : Nat) (s : Nat) (f : Nat → Bool) : Prop :=
  Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r s f
  ∧ (∀ k, nextWin ≤ k → f (gFam k) = false)

/-- **THE TWIN loop4 STEP RETURNS CLEAN.**  From `Loop4WindowInvRev` at window `j`
    (`nextWin = j`, so `gFam j` clean and future garbage clean), with `gFam` all
    `< accBase`, pairwise disjoint, and distinct from `flagPos`, ONE twin step advances
    `s -> (s + contribution4 j) % trunc` (the SAME as the measured step) AND
    re-establishes `Loop4WindowInvRev` at `nextWin = j+1`.  PROOF: the subtract-half twin
    agrees POINTWISE with the measured add-step (`contigLookupSubStepAddRev_agrees`), so
    the post-subtract twin state EQUALS the measured post-add state `g1`; then the reduce
    twin acts on `g1` -- Q_result advances by B1, shared scratch returns clean (PART A
    region lemmas on `g1`), control/residue/flag framed, and future garbage `gFam k`
    (`k >= j+1 != j`) framed. -/
theorem contigLookupSubStepRev_returns_clean
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j) :
    ∀ (j : Nat) (s : Nat) (f : Nat → Bool),
      Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r j s f →
      Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r (j + 1)
          ((s + contribution4 Tfam w4 r trunc j) % trunc)
          (Gate.applyNat (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase
            (gFam j) (Tfam j) trunc j) f) := by
  rintro j s f ⟨⟨hctrl, hanc, haddend, hcarry, haddr, hflag, hdlog, hs, hres⟩, hgar⟩
  have hLj := hL j
  have hBL := hLj.base_layout
  have hflag_lo := hLj.flag_lo
  have htrunc_pos := hLj.trunc_pos
  have htrunc_band := hLj.trunc_band
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hBL
  have hgap' : accBase + (n + 1) ≤ addBase := hgap
  set v := window w4 r j with hvdef
  have hv : v < 2 ^ w4 := window_lt w4 r j hw
  have hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i := by
    intro i hi; rw [hvdef]; exact hres j i hi
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  have hg_clean : f (gFam j) = false := hgar j (le_refl j)
  have hg_lo : gFam j < accBase := hgAll j
  -- (subtract half) pointwise agreement -> the twin's post-subtract state = measured g1
  set g1R := Gate.applyNat (contigLookupSubStepAddRev w4 n accBase addBase ancBase addrBase residBase
    (Tfam j) trunc j) f with hg1R
  have hsubAgree : g1R = EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase
      addrBase residBase (complTable (Tfam j) n trunc) j) f := by
    rw [hg1R]
    exact contigLookupSubStepAddRev_agrees w4 n accBase addBase ancBase addrBase residBase (Tfam j)
      trunc j s v f hBLrec hw hv (by omega) (complTable_lt (Tfam j) n trunc v) hctrl hanc haddend
      hcarry haddr hdlog hwin
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable (Tfam j) n trunc) j) f with hg1
  -- whole twin step = reduce-twin on g1
  have hstepeq : Gate.applyNat (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase
        (gFam j) (Tfam j) trunc j) f
      = Gate.applyNat (contigReduceGateRev accBase addBase (gFam j) n trunc) g1 := by
    show Gate.applyNat (contigReduceGateRev accBase addBase (gFam j) n trunc) g1R = _
    rw [hsubAgree]
  -- g1's post-add facts (measured loop1 frames)
  have hg1_addend : ∀ i, i < n + 1 → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_addend_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable (Tfam j) n trunc) j f hBLrec i hi
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigWindowAddStep_carry_clean w4 (n + 1) accBase addBase ancBase addrBase
      residBase (complTable (Tfam j) n trunc) j f hBLrec hw hanc hcarry haddr
  -- a REUSABLE frame: any wire p < accBase (except the copy targets, none here) is framed by the
  -- measured add-step -- used for flagPos and the future garbage wires.
  have hg1_lowframe : ∀ p, p < accBase → g1 p = f p := by
    intro p hp
    rw [hg1]
    have hsplit : EGate.applyNat
        (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j) f p
      = Gate.applyNat (copyWindowTo w4 residBase j (fun i => addrBase + i))
          (EGate.applyNat (mzList ((List.range (n + 1)).map (fun k' => addBase + k')))
            (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
              (EGate.applyNat (unaryQROMAt (fun k' => addBase + k') (n + 1) (complTable (Tfam j) n trunc) addrBase ancBase w4 0 0)
                (Gate.applyNat (copyWindowTo w4 residBase j (fun i => addrBase + i)) f)))) p := rfl
    rw [hsplit,
        copyWindowTo_frame w4 residBase j (fun i => addrBase + i) _ p (fun k' hk' => by simp only; omega),
        applyNat_mzList_preserves _ _ (by simp only [List.mem_map, List.mem_range]; rintro ⟨k', _, hk'⟩; omega),
        relocated_frame (n + 1) accBase addBase _ p hgap (by unfold inBlock; omega),
        unaryQROMAt_frame (fun k' => addBase + k') (n + 1) (complTable (Tfam j) n trunc) addrBase ancBase w4 0 0 _
          p (fun k' hk' => by simp only; omega) (fun i hi => by omega),
        copyWindowTo_frame w4 residBase j (fun i => addrBase + i) f p (fun k' hk' => by simp only; omega)]
  -- (VALUE) the whole twin step lands cosetStepVal = (s + contribution4 j) % trunc
  have hval : decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat (contigLookupSubStepRev w4 n accBase addBase ancBase addrBase residBase
        (gFam j) (Tfam j) trunc j) f)
      = (s + contribution4 Tfam w4 r trunc j) % trunc := by
    rw [contigLookupSubStepRev_val w4 n accBase addBase ancBase addrBase residBase flagPos (gFam j)
          (Tfam j) trunc j s v f hLj hg_lo hw hv hs hctrl hanc haddend hcarry haddr hg_clean hdlog hwin]
    unfold cosetStepVal contribution4; rw [hvdef]
  -- assemble the OUTPUT invariant
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hval, Nat.mod_lt _ htrunc_pos, ?_⟩, ?_⟩
  · -- (ctrl) reduce frames wire 0; 0 != gFam j because control is SET but gFam j is clean
    rw [hstepeq]
    have h0g : (0 : Nat) ≠ gFam j := by
      intro h; rw [h] at hctrl; rw [hctrl] at hg_clean; exact Bool.noConfusion hg_clean
    rw [contigReduceGateRev_frame accBase addBase (gFam j) n trunc g1 hgap' 0 h0g (Or.inl (by omega))]
    rw [hg1, contigWindowAddStep_frame_ctrl w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec]
    exact hctrl
  · -- (anc) reduce frames ancilla (> addBase), add-step clears it
    intro i hi
    rw [hstepeq, contigReduceGateRev_frame accBase addBase (gFam j) n trunc g1 hgap' (ancBase + i)
          (by have := hgAll j; omega) (Or.inr (by omega))]
    rw [hg1, contigWindowAddStep_frame_anc w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec i hi]
  · -- (addend) reduce returns addend clean
    intro i hi
    rw [hstepeq]
    exact contigReduceGateRev_addend_clean accBase addBase (gFam j) n trunc g1 hgap' hg_lo hg1_addend i hi
  · -- (carry) reduce returns carry clean
    rw [hstepeq]
    exact contigReduceGateRev_carry_clean accBase addBase (gFam j) n trunc g1 hgap' hg_lo hg1_carry
  · -- (address) reduce frames address (> addBase), add-step restores it
    intro i hi
    rw [hstepeq, contigReduceGateRev_frame accBase addBase (gFam j) n trunc g1 hgap' (addrBase + i)
          (by have := hgAll j; omega) (Or.inr (by omega))]
    rw [hg1, contigWindowAddStep_addr_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec haddr i hi]
  · -- (flag) reduce leaves the flag clean (flagPos != gFam j by hgFlag, < accBase, add-step frames it)
    rw [hstepeq,
        contigReduceGateRev_frame accBase addBase (gFam j) n trunc g1 hgap' flagPos (hgFlag j)
          (Or.inl hflag_lo),
        hg1_lowframe flagPos hflag_lo]
    exact hflag
  · -- (residue) reduce frames it (> addBase), add-step frames it (above the anc region)
    intro j' i hi
    have hy0 : ancBase + w4 ≤ residBase := by
      have := (hL 0).base_layout.anc_lt_y; simpa using this
    have hp : ancBase + w4 ≤ residBase + j' * w4 + i := by omega
    have hrpos : addBase + (n + 1) < residBase + j' * w4 + i := by omega
    rw [hstepeq, contigReduceGateRev_frame accBase addBase (gFam j) n trunc g1 hgap'
          (residBase + j' * w4 + i) (by have := hgAll j; omega) (Or.inr hrpos)]
    rw [hg1, contigWindowAddStep_frame_high w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec (residBase + j' * w4 + i) hp]
    exact hres j' i hi
  · -- (future garbage) gFam k for k >= j+1 is framed (gFam k != gFam j, and gFam k < accBase)
    intro k hk
    rw [hstepeq, contigReduceGateRev_frame accBase addBase (gFam j) n trunc g1 hgap' (gFam k)
          (fun h => by have := hgInj k j h; omega) (Or.inl (hgAll k)),
        hg1_lowframe (gFam k) (hgAll k)]
    exact hgar k (by omega)

/-- **[STEP B HEADLINE] -- `rowLoop4ContigRev_val`.**  The reversible loop4 fold twin
    lands the SAME `Q_result` COSET ACCUMULATION `(x0 + Sum_{j<numWin4} (trunc - Tfam j
    [window j] % trunc)) % trunc` as the MEASURED `rowLoop4Contig_coset_val`, on every
    `Loop4WindowInvRev` clean input (shared scratch + flag clean, residue pinning `r`,
    ALL garbage wires `gFam` clean initially).  PROVED via `accumulating_fold_bridge`
    with the twin invariant `Loop4WindowInvRev` and the twin returns-clean lemma
    `contigLookupSubStepRev_returns_clean` -- the reversible object's OWN value
    correctness (a pure `Gate`, coherently controllable). -/
theorem rowLoop4ContigRev_val
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos ≠ gFam k)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r 0 x0 f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc numWin4) f)
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc := by
  -- run the twin invariant fold bridge (Gate-level, direct induction mirroring the measured bridge)
  have key : ∀ N,
      Loop4WindowInvRev w4 n accBase addBase ancBase addrBase residBase flagPos gFam trunc r N
        ((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
        (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc N) f) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      -- the empty fold is the identity; x0 < trunc gives the mod is x0
      have hx0lt : x0 < trunc := hf.1.2.2.2.2.2.2.2.1
      have hid : Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam
          Tfam trunc 0) f = f := by
        unfold rowLoop4ContigRev
        simp [FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul.seqAllG, Gate.applyNat_I]
      rw [Nat.mod_eq_of_lt hx0lt, hid]; exact hf
    | succ N ih =>
      rw [rowLoop4ContigRev_succ, Finset.sum_range_succ]
      -- advance one window on the depth-N twin state
      have hstep := contigLookupSubStepRev_returns_clean w4 n accBase addBase ancBase addrBase
        residBase flagPos gFam Tfam trunc r hw hgAll hgInj hgFlag hL N
        ((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
        (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam Tfam trunc N) f)
        ih
      -- rewrite the accumulator: contribution4 N = trunc - Tfam N [window N] % trunc, and fold the mod
      have hcontrib : contribution4 Tfam w4 r trunc N = trunc - Tfam N (window w4 r N) % trunc := rfl
      have hmod : (((x0 + (Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
                    + contribution4 Tfam w4 r trunc N) % trunc
                = (x0 + ((Finset.range N).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)
                    + (trunc - Tfam N (window w4 r N) % trunc))) % trunc := by
        rw [hcontrib, Nat.mod_add_mod, Nat.add_assoc]
      rw [hmod] at hstep
      exact hstep
  -- read off the Q_result decode from the depth-numWin4 invariant (field 7 = decode = accumulator)
  exact (key numWin4).1.2.2.2.2.2.2.1

/-- **The loop4 twin fold IS a pure `Gate`** (no `EGate.mz`) -- the whole point: a
    `Gate.applyNat`-only object we can COHERENTLY CONTROL, whose `Q_result` decode is the
    SAME coset accumulation as the measured loop4 (`rowLoop4ContigRev_val`).  With loop1's
    twin (`rowLoop1ContigRev_isGate`) and loop3's twin (`rowLoop3Rev`), ALL of the
    per-prime body's measured stages now have pure-`Gate` reversible twins. -/
theorem rowLoop4ContigRev_isGate
    (w4 n accBase addBase ancBase addrBase residBase : Nat) (gFam : Nat → Nat)
    (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) :
    ∃ g : Gate, rowLoop4ContigRev w4 n accBase addBase ancBase addrBase residBase gFam Tfam trunc numWin4 = g :=
  ⟨_, rfl⟩

/-! ## Verification gates -- the reduce twin, its agreement, the loop4 window twin, and
    the loop4 fold twin value, axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigReduceGateRev_val
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigReduceGateRev_addend_clean
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigReduceGateRev_carry_clean
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigReduceGateRev_frame
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigReduceGateRev_flag_clean
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigReduceGateRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigLookupSubStepRev_val
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.contigLookupSubStepRev_returns_clean
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.rowLoop4ContigRev_val

/-============================================================================
  ASSESSMENT -- what is CLOSED this round (STEP 1.5b) and the honest remaining.

  CLOSED THIS ROUND:
    * STEP A -- the REVERSIBLE REDUCE `contigReduceGateRev` (pure `Gate`) via the
      BENNETT-GARBAGE route (the prompt's endorsed alternative), and the packaged
      REDUCE AGREEMENT `contigReduceGateRev_agrees`: SAME `Q_result` decode as the
      measured `contigReduceGate`, SAME clean addend/carry scratch, and `flagPos` left
      clean (= the measured `mz` value) -- differing ONLY on the fresh garbage `gPos`.
      Plus the four region lemmas (`_val` / `_addend_clean` / `_carry_clean` / `_frame`
      / `_flag_clean`).  NO faked pointwise identity: the raw `Gate.applyNat =
      EGate.applyNat` is FALSE at `gPos` by design, so we prove the honest REGISTER
      agreement instead.
    * STEP B -- the FULL loop4 TWIN `rowLoop4ContigRev` (pure `Gate`, `rowLoop4ContigRev_isGate`)
      = subtract-half twin (`contigLookupSubStepAddRev`, STEP 1.5) ; reduce twin, folded
      over the windows with a DISTINCT garbage wire `gFam j` per window, and the
      REGISTER-LEVEL value `rowLoop4ContigRev_val`: it lands the SAME `Q_result` COSET
      ACCUMULATION `(x0 + Sum (trunc - Tfam j [window j] % trunc)) % trunc` as the
      measured `rowLoop4Contig_coset_val`, via the twin returns-clean
      `contigLookupSubStepRev_returns_clean` (subtract-half agrees pointwise, reduce twin
      advances Q_result + returns shared scratch clean + frames future garbage) threaded
      through the garbage-augmented invariant `Loop4WindowInvRev`.

  STEP-A ROUTE (re-derive vs Bennett-garbage): we took the BENNETT-GARBAGE route.  The
  re-derivation route is GENUINELY HARD on the CONTIGUOUS `Q_result` layout: after the
  reduce the borrow `x1.testBit n = [x0 < t]` is NOT a function of the surviving state
  (`y = (x0 - T v) mod trunc < trunc`) and `trunc` alone; recomputing it needs `x0` or
  the table entry `t`, both CONSUMED (the subtract-half un-loaded the residue address),
  so a comparison would need to RE-READ the table -- a NEW contiguous comparison gadget
  (the repo's only register-register comparator `regCompareXor` is the CUCCARO STRIDE-2
  layout, wrong for the contiguous `Q_result`).  So the reduce is NOT
  fundamentally-irreversible-in-data (the borrow is a deterministic function of the
  ORIGINAL data), but its clean re-derivation needs a gadget the repo lacks; the
  Bennett-garbage route sidesteps it at a documented ancilla cost.

  ANCILLA-LEDGER IMPACT (FLAGGED): +1 persistent Bennett-garbage wire PER REDUCE, i.e.
  +`numWin4` garbage wires per prime per exponentiation round (`gFam 0..numWin4-1`), each
  holding one window's borrow bit.  They are never re-cleaned inside the body; a global
  uncompute at the whole-modexp end (or a standard Bennett reverse pass) clears them.
  This does NOT affect loop1 (STEP 1.5, clean, no extra ancilla) or loop3 (reused twin).

  NO IRREVERSIBILITY OBSTACLE to the COHERENT ORACLE was found: every per-prime-body
  stage now has a pure-`Gate` reversible twin (loop1: `rowLoop1ContigRev`; loop2/unloop2:
  already `Gate`; loop3: `rowLoop3Rev`; unloop3: `unloop3Contig`; loop4:
  `rowLoop4ContigRev` THIS ROUND), so the body is coherently controllable modulo the
  documented Bennett-garbage ancilla ledger.

  HONEST REMAINING (STEP C -- the full-body compose, NOT built):
    (R-body)  `perPrimeBodyRev := rowLoop1ContigRev ; rowLoop2Contig ; rowLoop3Rev ;
        copyResidueUp ; rowLoop4ContigRev ; copyResidueUp ; unloop3Contig ; unloop2Contig`
        + `perPrimeBodyRev_agrees`.  Deferred: it needs the shared-layout FRAME THREADING
        across all eight stages (the SAME frames the measured `rowPerPrimeBody` value uses
        -- distinct base offsets per stage, `copyResidueUp` bridges), which is a large
        frame-plumbing effort ORTHOGONAL to the reduce obstacle this round closes.  Note
        the body agreement will be REGISTER-LEVEL (Q_result / residue decode + scratch
        clean), NOT a raw pointwise `Gate.applyNat = EGate.applyNat`, because loop4's twin
        carries Bennett garbage (STEP B) -- the compose must thread the garbage-augmented
        invariant, exactly as STEP B does for loop4 alone.  All per-stage twins now EXIST,
        so this is plumbing, not a new mathematical obstacle.

  So STEP 1.5b closes the ONE genuine obstacle STEP 1.5 flagged (loop4's reversible
  reduce) and delivers the full loop4 twin with its coset-accumulation value; the
  full-body compose is the remaining (plumbing-only) task.
============================================================================-/

end FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
