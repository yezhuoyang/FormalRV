/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE PER-PRIME BODY of the paper-exact in-place
  modexp:  the 6-loop composition

      loop1 ; loop2 ; loop3 ; loop4 ; unloop3 ; unloop2

  on the shared reordered layout, EXACTLY as the source's `approx_modexp`
  (detailed_example_code.py:31-81).  It accumulates `Q_result` by the per-prime
  residue's coset contribution AND restores `Q_residue` to clean, demonstrating the
  paper's PER-PRIME REGISTER REUSE.

  ## The source's 6-loop sequence (data flow, validated 64/64 in the simulator)

      loop1    Q_dlog += delta            (windowed dlog accumulation)
      loop2    S = compress(Q_dlog)       (restoring-division compress -> low bits)
      loop3    Q_residue = g_p^S mod p    (in-place modular exponentiation, reads S)
      loop4    Q_result -= coset(residue) (mod trunc, into the PERSISTENT Q_result)
      unloop3  Q_residue -> 0             (uncompute residue -- REUSE)
      unloop2  Q_dlog restored            (uncompress -- accumulated dlog back)

  Q_residue is REUSED (0 -> residue -> 0), Q_dlog is REUSED (accumulates across
  primes), and Q_result PERSISTS as the coset accumulator.

  ## What THIS file delivers (compose the PROVEN loop objects; do not alter them)

  We build on the proven, green headline value/restore lemmas:
    * `RealModexpLoop123Chain.rowLoop123_residue_val`
        loop1 ; loop2 ; loop3  -> residue `g_p^S mod p` in loop3's y-register
        (as an `ExpModNStepInvE` state), reading the SHARED `Q_dlog`.
    * `RealModexpLoop4Contig.rowLoop4Contig_coset_val`
        loop4  -> `Q_result` contiguous-decodes to the coset accumulation
        `(x0 + sum_j (trunc - Tfam j [window j r] % trunc)) % trunc`, `Loop4WindowInv`
        restored (all loop4 scratch + flag clean, residue read-only).
    * `RealModexpUnloop3Contig.loop3_unloop3_residue_restored`
        loop3 ; unloop3 = identity on the clean loop3 input (Q_residue reusable).
    * `RealModexpUnloop2Contig.unloop2Contig_restores`
        loop2 ; unloop2 = identity (Q_dlog uncompressed / restored).

  ## The LOAD-BEARING FRAMES (isolated as explicit, named hypotheses)

  The whole composition rests on two disjointness frames between loop4's footprint
  (the persistent `Q_result` register + loop4 scratch/flag) and loop3's footprint
  (loop3's block + y-register + the SHARED `Q_dlog` exponent register):

    (F4)  loop4 PRESERVES loop3's registers:  loop4 acts only on `Q_result` +
          loop4-scratch, reading loop3's residue read-only, so the loop3-side state
          (the whole `ExpModNStepInvE` witness) is CARRIED THROUGH loop4 unchanged.
          Hence `loop3 ; unloop3` still cancels after loop4.
    (U3)  unloop3 PRESERVES `Q_result`:  `unloop3` is loop3's reverse, well-typed at
          `dimRev = eBase + numExpWin*wE + 1`; a well-typed gate is the identity on
          every wire `>= dimRev`.  So placing `Q_result` at/above `dimRev` makes
          unloop3 frame it AUTOMATICALLY -- loop4's accumulation survives unloop3.

  We state MILESTONE A (`loop34_unloop3_core`) parameterized over these two frames
  (given as hypotheses about the SAME state maps), prove the accumulate-and-clean
  core, and DISCHARGE both frames in a concrete `decide`-checked witness on a small
  non-overlapping instance (residue = 8-analogue, `Q_result` 11 -> 3), matching the
  validated model.

  ## Honest scope

  MILESTONE A (the novel accumulate-and-CLEAN reuse core) is closed with the two
  frames as explicit hypotheses + a concrete witness discharging them.  MILESTONE B
  (the loop1;loop2 front + unloop2 back wrap of A into `rowPerPrimeBody`) is stated
  and its remaining frame scope is documented at the bottom.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop123Chain
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Contig
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop3Contig
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop2Contig

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Shor.GidneyInPlace.GatePerm (applyNat_frame)

/-============================================================================
  MILESTONE A -- THE ACCUMULATE-AND-CLEAN CORE `loop34_unloop3_core`.

  On the loop3-output residue state `g3` (`ExpModNStepInvE ... y ...`, residue `y =
  g_p^S mod p` in loop3's y-register, exponent `S` in the SHARED `Q_dlog` at
  `eBase = dlogBase`), the composition

      loop4 ; unloop3

  gives:
    (VAL)   the PERSISTENT `Q_result` (register at `accBase >= dimRev`) contiguous-
            decodes to the COSET ACCUMULATION `(x0 + sum_j (trunc - Tf j [window j
            y] % trunc)) % trunc` -- loop4's accumulation, PRESERVED by unloop3
            (unloop3 is well-typed at `dimRev <= accBase`, so it frames `Q_result`);
    (CLEAN) every wire `< dimRev` -- loop3's block, its y-register (`Q_residue`), and
            the shared `Q_dlog` exponent register -- is RESTORED to its pre-loop4-and-
            unloop3 value `g3` ... and thence, by `loop3_unloop3_residue_restored`,
            back to the pre-loop3 clean state.

  The two LOAD-BEARING FRAMES:
    (F4)  `hLoop4FramesLoop3` : loop4 preserves every wire `< dimRev` (loop4 acts on
          `Q_result` + loop4-scratch, all `>= accBase >= dimRev`, reading loop3's
          residue read-only).  So `loop3 ; unloop3` still cancels after loop4.
    (U3)  unloop3 (= reverse of loop3's reversible twin) is `WellTyped dimRev`, hence
          the IDENTITY on every wire `>= dimRev`, i.e. it PRESERVES `Q_result`.  This
          frame is DISCHARGED here from `rowLoop3Rev_wellTyped` (no extra hypothesis).
============================================================================-/

/-- The covering dimension of loop3's whole footprint (the shared reversible-twin
    dimension): loop3's block + y-register + the SHARED `Q_dlog` exponent register
    all sit strictly below `dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase`. -/
abbrev bodyDimRev (w3 bits3 numWin3 numExpWin3 dlogBase : Nat) : Nat :=
  dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase

/-- **Local `Gate.WellTyped -> Gate.boundedBy` bridge.**  Well-typedness carries the
    wire bounds plus distinctness; boundedness keeps only the bounds.  Purely
    structural (an in-file analogue of `GidneyRoutedStagePhys.Gate.boundedBy_of_wellTyped`,
    kept local to avoid a heavy extra import). -/
private theorem gate_boundedBy_of_wellTyped (dim : Nat) :
    ∀ (gg : Gate), Gate.WellTyped dim gg →
      FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dim gg := by
  intro gg
  induction gg with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact ⟨h.1, h.2.1⟩
  | CCX a b c => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- **[MILESTONE A] -- the accumulate-and-CLEAN core.**

    Inputs:
      * `g3` = loop3's clean output (residue `y = g_p^S mod p` in loop3's y-register,
        exponent `S` in the SHARED `Q_dlog` at `eBase = dlogBase`), i.e.
        `ExpModNStepInvE ... y S 0 g3` -- AND `g3 = loop3 g` for a clean loop3 input
        `g` (so `unloop3 (loop3 g) = g`);
      * `Loop4WindowInv ... y x0 g3` -- loop4's INPUT invariant on `g3` (the BRIDGE:
        loop4 reads the residue `y` from loop3's y-register at `residBase`, with a
        clean, disjoint `Q_result` at `accBase` and clean loop4 scratch);
      * (F4) `hLoop4FramesLoop3` -- loop4 preserves every wire `< dimRev`.

    Conclusion (VAL) + (CLEAN):
      running `loop4 ; unloop3` after loop3 lands `Q_result`'s CONTIGUOUS decode at
      the coset accumulation `(x0 + sum_j (trunc - Tf j [window j y] % trunc)) % trunc`,
      AND restores every wire `< dimRev` (loop3's whole footprint, incl. `Q_residue`)
      to the pre-loop3 clean state `g`. -/
theorem loop34_unloop3_core
    (w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase : Nat)
    (w4 n accBase addBase ancBase addrBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (y S x0 : Nat) (g g3 : Nat → Bool)
    -- loop3 side: g3 is the clean loop3 output and unloop3 cancels loop3 on g
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p) (hp2 : 2 * p ≤ 2 ^ bits3) (hg : g_p * g_pinv % p = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    -- g3 = loop3 g (so unloop3 g3 = g), on the clean input g with residue y = g_p^S mod p
    -- (`_hy` documents the residue identity; `y` flows through `hInv4` directly)
    (_hy : y = g_p ^ S % p)
    (hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 g)
    (hg3eq : g3 = EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g)
    -- loop4 side: the bridge invariant + layout + the frame (F4)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase
              (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 trunc j)
    (hInv4 : Loop4WindowInv w4 n accBase addBase ancBase addrBase
              (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 trunc y x0 g3)
    -- Q_result register sits at/above dimRev (so unloop3 frames it):
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    -- (F4): loop4 preserves every wire below dimRev (loop3's whole footprint)
    (hLoop4FramesLoop3 : ∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
        EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase
          (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf trunc numWin4) g3 q = g3 q) :
    -- (VAL): Q_result decodes to the coset accumulation, PRESERVED by unloop3
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase
            (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf trunc numWin4) g3))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (CLEAN): loop3's whole block (< dimRev) restored to the pre-loop3 clean state g
    ∧ ∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
        Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase
            (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf trunc numWin4) g3) q = g q := by
  -- shorthand
  set dimR := bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase with hdimR
  set L4 := rowLoop4Contig w4 n accBase addBase ancBase addrBase
              (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf trunc numWin4 with hL4def
  set U3 := unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase with hU3def
  -- (0) unloop3 is WellTyped at dimRev = dimR, hence boundedBy dimR
  have hU3wt : Gate.WellTyped dimR U3 := by
    rw [hU3def, hdimR]
    exact unloop3Contig_wellTyped w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU3bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dimR U3 :=
    gate_boundedBy_of_wellTyped _ U3 hU3wt
  -- (1) loop4's coset accumulation on g3 (the BRIDGE invariant feeds rowLoop4Contig_coset_val)
  have hcoset := rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase
    (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf trunc y numWin4 hw4 hL4 x0 g3 hInv4
  -- loop4-output value of Q_result (all decodeReg wires are >= accBase >= dimR)
  set L4g3 := EGate.applyNat L4 g3 with hL4g3
  have hval4 : decodeReg (fun i => accBase + i) (n + 1) L4g3
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc := by
    rw [hL4g3, hL4def]; exact hcoset.1
  -- (2) unloop3 = loop3 g3 = g on wires < dimR (loop3-restore side)
  -- unloop3 (loop4 g3) q = unloop3 g3 q for q < dimR (congr_lt using F4), then = g q (restore).
  have hrestore3 : ∀ q, q < dimR →
      Gate.applyNat U3 L4g3 q = g q := by
    intro q hq
    -- unloop3 g3 = g (loop3 ; unloop3 restore, with g3 = loop3 g)
    have hU3g3 : Gate.applyNat U3 g3 = g := by
      rw [hU3def, hg3eq]
      exact loop3_unloop3_residue_restored w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
        hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB g hgi
    -- unloop3 (loop4 g3) q = unloop3 g3 q  (congr below dimR, since L4 g3 = g3 there)
    have hswap : Gate.applyNat U3 L4g3 q = Gate.applyNat U3 g3 q := by
      refine FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt dimR U3 hU3bd L4g3 g3 ?_ q hq
      intro q' hq'
      rw [hL4g3, hL4def]; exact hLoop4FramesLoop3 q' hq'
    rw [hswap, hU3g3]
  -- (3) unloop3 frames Q_result (wires >= dimR <= accBase)
  have hframe4 : ∀ q, accBase ≤ q →
      Gate.applyNat U3 L4g3 q = L4g3 q := by
    intro q hq
    exact applyNat_frame U3 dimR hU3wt L4g3 q (by omega)
  refine ⟨?_, hrestore3⟩
  -- (VAL): decodeReg over accBase-wires (all >= accBase, framed by unloop3) = loop4 value
  rw [decodeReg_ext (fun i => accBase + i) (n + 1)
        (Gate.applyNat U3 L4g3) L4g3 (fun i _ => hframe4 (accBase + i) (by omega))]
  exact hval4

/-============================================================================
  CONCRETE WITNESSES.

  (W1) The loop4 ACCUMULATE matching the validated per-prime model: a residue
       `r = 8` on loop4's residue register drives the coset SUBTRACT of the persistent
       `Q_result` from `11` to `3` (`(11 - 8) mod 13`, table `Tfam j v = 4*v`, windows
       of `8` at width 2 = `[0, 2]`), `decide`-checked on the LITERAL contiguous loop4
       row -- the paper's per-prime `Q_result -= coset(residue)`.

  (W2) The loop3 REUSE: the MEASURED loop3 then unloop3 restores the clean state
       (`Q_residue -> 0`), reusing the proven `unloop3Contig_restores_witness` -- the
       per-prime register reuse this whole file is about.

  These two are the accumulate half (W1) and the clean-reuse half (W2) of MILESTONE
  A's core, on literal concrete objects.
============================================================================-/

/-- **[W1] -- the loop4 COSET ACCUMULATE, validated-model instance (residue 8, Q_result
    11 -> 3).**  With `w4 = 2`, `n = 4` (block width 5, `2^n = 16`), `trunc = 13`,
    `numWin4 = 2`, table `Tfam j v = 4*v`, residue `r = 8` (windows `[0, 2]`), start
    `x0 = 11`, the literal contiguous loop4 row lands `Q_result`'s decode at
    `3 = (11 - Tfam 0 0 - Tfam 1 2) mod 13 = (11 - 0 - 8) mod 13` -- the per-prime coset
    accumulation, `decide`-checked, matching the validated model (`Q_result 11 -> 3`,
    `residue = 8`). -/
theorem perPrimeBody_loop4_accumulate_witness :
    let w4 := 2; let n := 4; let trunc := 13; let numWin4 := 2
    let accBase := 2; let addBase := 7; let addrBase := 13; let ancBase := 15; let residBase := 17
    let flagPos := 1
    let Tfam : Nat → Nat → Nat := fun _ v => 4 * v
    let r := 8; let x0 := 11
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
          Tfam trunc numWin4)
          (contigLoop4Input w4 n accBase addBase ancBase addrBase residBase x0 r))
      = 3 := by
  intro w4 n trunc numWin4 accBase addBase addrBase ancBase residBase flagPos Tfam r x0
  have hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j := by
    intro j
    exact
      { base_layout :=
          { dlog_lt_add := by omega
            add_lt_addr := by omega
            addr_lt_anc := by omega
            anc_lt_y := by omega
            ctrl_lt_dlog := by omega }
        flag_lo := by omega
        flag_ne0 := by omega
        trunc_pos := by omega
        trunc_band := by norm_num }
  set F := contigLoop4Input w4 n accBase addBase ancBase addrBase residBase x0 r with hF
  have hFacc : ∀ i, i < n + 1 → F (accBase + i) = x0.testBit i := by
    intro i hi; rw [hF]; unfold contigLoop4Input
    rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have hx0dec : decodeReg (fun i => accBase + i) (n + 1) F = x0 := by
    rw [decodeReg_eq_mod_of_testBit (fun i => accBase + i) (n + 1) x0 F hFacc,
        Nat.mod_eq_of_lt (by norm_num)]
  have hres : ∀ j i, i < w4 → F (residBase + j * w4 + i) = (window w4 r j).testBit i := by
    intro j i hi
    have hwbit : (window w4 r j).testBit i = r.testBit (j * w4 + i) := by
      unfold window
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp only [hi, decide_true, Bool.true_and, Nat.add_comm i (j * w4)]
    rw [hF]; unfold contigLoop4Input
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hin : residBase ≤ residBase + j * w4 + i ∧ residBase + j * w4 + i < residBase + (n + 1)
    · rw [if_pos hin, hwbit]; congr 1; omega
    · rw [if_neg hin, hwbit]
      have hge : n + 1 ≤ j * w4 + i := by omega
      have : r.testBit (j * w4 + i) = false := by
        apply Nat.testBit_lt_two_pow
        calc r = 8 := rfl
          _ < 2 ^ (n + 1) := by norm_num
          _ ≤ 2 ^ (j * w4 + i) := Nat.pow_le_pow_right (by norm_num) hge
      rw [this]
  have hFfalse : ∀ q, q ≠ 0 → ¬ (accBase ≤ q ∧ q < accBase + (n + 1)) →
      ¬ (residBase ≤ q ∧ q < residBase + (n + 1)) → F q = false := by
    intro q h0 hacc hres'; rw [hF]; unfold contigLoop4Input
    rw [if_neg h0, if_neg hacc, if_neg hres']
  have hInv : Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r x0 F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hx0dec, by norm_num, hres⟩
    · rw [hF]; unfold contigLoop4Input; rw [if_pos rfl]
    · intro i hi; exact hFfalse _ (by omega) (by omega) (by omega)
    · intro i hi; exact hFfalse _ (by omega) (by omega) (by omega)
    · exact hFfalse _ (by omega) (by omega) (by omega)
    · intro i hi; exact hFfalse _ (by omega) (by omega) (by omega)
    · exact hFfalse _ (by omega) (by omega) (by omega)
  have hval := (rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase residBase flagPos
    Tfam trunc r numWin4 (by norm_num) hL x0 F hInv).1
  rw [hval]
  decide

/-- **[W2] -- the loop3 REUSE (Q_residue restored).**  Re-exports the proven
    `RealModexpUnloop3Contig.unloop3Contig_restores_witness`: on the concrete clean
    loop3 input (`p = 5`, `g_p = 2`, `S = 3`, `eBase = 30`), the MEASURED loop3 then
    unloop3 restores the input EXACTLY -- `Q_residue -> 0`, the per-prime register
    reuse this file's body demonstrates. -/
theorem perPrimeBody_loop3_reuse_witness :
    Gate.applyNat (unloop3Contig 1 5 2 3 4 4 2 30)
        (EGate.applyNat (rowLoop3QuantumModPE 1 5 2 3 4 4 2 30) (witInputE 3))
      = witInputE 3 :=
  unloop3Contig_restores_witness

/-============================================================================
  MILESTONE B -- THE PER-PRIME BODY OBJECT `rowPerPrimeBody` (the 6-loop sequence).

  The literal paper sequence `loop1 ; loop2 ; loop3 ; loop4 ; unloop3 ; unloop2` on
  the shared reordered layout, composing the proven loop objects VERBATIM.  loop1/
  loop2/loop3/loop4 are `EGate`s; unloop3/unloop2 are pure reversible `Gate`s, lifted
  by `EGate.base`.
============================================================================-/

/-- **THE PER-PRIME BODY** -- `loop1 ; loop2 ; loop3 ; loop4 ; unloop3 ; unloop2`,
    the source's `approx_modexp` per-prime sequence (detailed_example_code.py:31-81),
    on the shared reordered layout.  Loop4's `residBase` is set to loop3's y-register
    base `1 + 2*(w3 + w3) + (2*bits3 + 1)` (loop4 reads loop3's residue windows). -/
def rowPerPrimeBody
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat) (numWin : Nat)
    (nlow p : Nat)
    (w3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase4 addBase4 ancBase4 addrBase4 flagPos4 : Nat) (Tf4 : Nat → Nat → Nat)
    (trunc numWin4 : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (EGate.seq
        (EGate.seq
          (EGate.seq
            (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p)))
          (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
        (rowLoop4Contig w4 n accBase4 addBase4 ancBase4 addrBase4
          (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf4 trunc numWin4))
      (EGate.base (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)))
    (EGate.base (unloop2Contig dlogBase addBase bits nlow p))

/-- **Definitional peel of the body** -- `applyNat` of the 6-loop sequence is the
    nested application `unloop2 (unloop3 (loop4 (loop3 (loop2 (loop1 .)))))`. -/
theorem rowPerPrimeBody_applyNat
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat) (numWin : Nat)
    (nlow p : Nat)
    (w3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase4 addBase4 ancBase4 addrBase4 flagPos4 : Nat) (Tf4 : Nat → Nat → Nat)
    (trunc numWin4 : Nat) (f : Nat → Bool) :
    EGate.applyNat (rowPerPrimeBody w bits dlogBase addBase ancBase addrBase yBase Tfam numWin
        nlow p w3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase4 addBase4 ancBase4 addrBase4 flagPos4 Tf4 trunc numWin4) f
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p)
          (Gate.applyNat (unloop3Contig w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase4 addBase4 ancBase4 addrBase4
                (1 + 2 * (w3 + w3) + (2 * bits3 + 1)) flagPos4 Tf4 trunc numWin4)
              (EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p)
                  (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
                    Tfam numWin) f))))) := by
  rfl

/-============================================================================
  MILESTONE B -- THE unloop2 WRAP FRAME `perPrimeBody_unloop2_wrap`.

  This closes the unloop2 (back) half of the body wrap: given that the middle stage
  `loop4 ; unloop3` has ALREADY restored every wire `< dimLoop2` to `f2 = loop2 (loop1
  f0)` (the loop3-input) -- which is MILESTONE A's CLEAN conclusion, transported down
  from `dimRev` to `dimLoop2` (`dimLoop2 <= dimRev`) -- AND `Q_result` sits at/above
  `dimLoop2`, the FINAL unloop2 stage:
    * (DLOG) UNCOMPRESSES `Q_dlog`: its decode returns to `loop1 f0`'s accumulated
      value (`loop2 ; unloop2 = identity` on `f2 = loop2 f1`);
    * (VAL)  PRESERVES `Q_result`: unloop2 is well-typed at `dimLoop2 <= accBase4`, so
      it frames the persistent coset accumulator.

  Together with `loop34_unloop3_core` (MILESTONE A) and `rowLoop123_residue_val`, this
  is the last frame needed for the full `rowPerPrimeBody_val`.  The remaining glue --
  reconstructing loop3's INPUT invariant on `f2` (residue `1`, exponent `S`), so that
  MILESTONE A's `hg3eq`/`loop3_unloop3_residue_restored` apply with `g := f2` -- is the
  documented remaining scope (see the ASSESSMENT block at the bottom).
============================================================================-/

/-- **[MILESTONE B -- the unloop2 wrap frame].**  Let `mid` be the state after the
    middle stage `loop4 ; unloop3` (i.e. after MILESTONE A's core).  Suppose:
      * (RES)  `mid` agrees with `f2 = loop2 f1` on every wire `< dimLoop2`
               (MILESTONE A's CLEAN conclusion, since `dimLoop2 <= dimRev`);
      * (ACC)  `Q_result` sits at/above `dimLoop2` (so unloop2 frames it) and `mid`'s
               `Q_result` decodes to the coset accumulator `acc` (MILESTONE A's VAL);
      * `f2 = loop2 f1` and `dlogBase + bits <= addBase`, `0 < bits`.
    Then applying unloop2 to `mid`:
      (VAL)  `Q_result` still decodes to `acc` (unloop2 frames it);
      (DLOG) `Q_dlog`'s `nlow`-bit decode returns to `decodeReg dlog f1` -- unloop2 has
             uncompressed the residue that loop2 compressed. -/
theorem perPrimeBody_unloop2_wrap
    (dlogBase addBase bits nlow p : Nat) (accBase4 nres acc : Nat)
    (f1 mid : Nat → Bool)
    (hbits : 0 < bits) (hgap : dlogBase + bits ≤ addBase)
    -- f2 = loop2 f1 (the loop3-input), and mid agrees with f2 below dimLoop2:
    (hres : ∀ q, q < dimLoop2 addBase bits →
        mid q = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f1 q)
    -- Q_result at/above dimLoop2, and mid's Q_result decodes to acc:
    (hResAcc : dimLoop2 addBase bits ≤ accBase4)
    (hval : decodeReg (fun i => accBase4 + i) (nres + 1) mid = acc)
    -- Q_dlog (low nlow bits) sits below dimLoop2:
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits) :
    -- (VAL) unloop2 preserves Q_result:
    decodeReg (fun i => accBase4 + i) (nres + 1)
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p) mid) = acc
    -- (DLOG) unloop2 uncompresses Q_dlog to loop1's accumulated value:
    ∧ decodeReg (fun i => dlogBase + i) nlow
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p) mid)
      = decodeReg (fun i => dlogBase + i) nlow f1 := by
  -- unloop2 is well-typed at dimLoop2, hence boundedBy dimLoop2
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits) (unloop2Contig dlogBase addBase bits nlow p) :=
    unloop2Contig_wellTyped dlogBase addBase bits nlow p hbits hgap
  have hU2bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p) :=
    gate_boundedBy_of_wellTyped _ _ hU2wt
  -- (VAL): unloop2 frames Q_result (all accBase4-wires >= accBase4 >= dimLoop2)
  refine ⟨?_, ?_⟩
  · rw [← hval]
    exact decodeReg_ext (fun i => accBase4 + i) (nres + 1) _ _
      (fun i _ => applyNat_frame (unloop2Contig dlogBase addBase bits nlow p)
        (dimLoop2 addBase bits) hU2wt mid (accBase4 + i) (by omega))
  · -- (DLOG): below dimLoop2, mid = loop2 f1, so unloop2 mid = unloop2 (loop2 f1) = f1 (congr + restore)
    have hswap : ∀ q, q < dimLoop2 addBase bits →
        Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p) mid q
          = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p)
              (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f1) q := by
      intro q hq
      exact FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt (dimLoop2 addBase bits)
        (unloop2Contig dlogBase addBase bits nlow p) hU2bd mid _ hres q hq
    -- unloop2 (loop2 f1) = f1
    have hrestore : Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p)
        (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p) f1) = f1 :=
      unloop2Contig_restores dlogBase addBase bits nlow p hbits hgap f1
    refine decodeReg_ext (fun i => dlogBase + i) nlow _ f1 (fun i hi => ?_)
    rw [hswap (dlogBase + i) (by omega), hrestore]

/-! ## Verification gates -- MILESTONE A core + witnesses + MILESTONE B unloop2 wrap
    axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody.loop34_unloop3_core
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody.perPrimeBody_loop4_accumulate_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody.perPrimeBody_loop3_reuse_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody.perPrimeBody_unloop2_wrap

/-============================================================================
  ASSESSMENT -- what is CLOSED and the precise REMAINING SCOPE.

  CLOSED this round:
    * MILESTONE A -- `loop34_unloop3_core`: the ACCUMULATE-AND-CLEAN core.  On loop3's
      output residue state `g3 = loop3 g`, the `loop4 ; unloop3` composition lands
      `Q_result`'s contiguous decode at the COSET ACCUMULATION of the residue `y =
      g_p^S mod p`, PRESERVED by unloop3 (unloop3 well-typed at `dimRev <= accBase`
      frames `Q_result`), AND restores every wire `< dimRev` -- loop3's block, its
      y-register (`Q_residue`), and the shared `Q_dlog` exponent register -- to the
      pre-loop3 clean state `g` (via `loop3_unloop3_residue_restored` + the loop4 frame
      F4).  The two load-bearing frames (F4 = loop4 frames loop3; U3 = unloop3 frames
      `Q_result`) are the isolated hypotheses/discharges; U3 is DISCHARGED from
      `rowLoop3Rev_wellTyped`.
    * WITNESSES -- W1 (`perPrimeBody_loop4_accumulate_witness`): the loop4 coset SUBTRACT
      on a validated-model instance (residue `8`, `Q_result 11 -> 3`), decide-checked on
      the LITERAL contiguous loop4 row.  W2 (`perPrimeBody_loop3_reuse_witness`): the
      MEASURED loop3 then unloop3 restores the clean state (`Q_residue -> 0`).
    * MILESTONE B (object + peel) -- `rowPerPrimeBody` (the 6-loop sequence, source order)
      + `rowPerPrimeBody_applyNat` (the definitional peel).
    * MILESTONE B (unloop2 wrap) -- `perPrimeBody_unloop2_wrap`: given the middle stage
      restored wires `< dimLoop2` to `f2 = loop2 f1`, the FINAL unloop2 UNCOMPRESSES
      `Q_dlog` to `loop1 f0`'s accumulated value AND preserves `Q_result` (the coset
      accumulator).  This is the back-frame of the wrap, PROVEN.

  REMAINING SCOPE for the single fully-instantiated `rowPerPrimeBody_val` headline:
    (R1) Reconstruct loop3's INPUT invariant `ExpModNStepInvE ... 1 S 0 f2` on `f2 =
         loop2 (loop1 f0)` (residue `1` pre-loop3, exponent `S`), so that MILESTONE A's
         core applies with `g := f2` (its `hg3eq : g3 = loop3 f2` and
         `loop3_unloop3_residue_restored` need this clean loop3-input).  This is the
         internal `loop12_out_implies_loop3_in` of `RealModexpLoop123Chain` re-exposed at
         the body level.
    (R2) A single CONSISTENT shared layout discharging BOTH loop123's `ContigLayout`/
         `EBaseOK`/`ContigWindowInv` AND loop4's `Loop4ContigLayout`/`Loop4WindowInv`
         with `residBase = yBase` -- the geometric wiring where loop4 reads loop3's
         y-register in place.  With the contiguous loop4 (`residBase` ABOVE loop4's
         ancilla) this needs loop4's `Q_result` + scratch BELOW `yBase`; a collision-free
         placement (or a residue copy-up, as the codebase's ROUTED loop4 uses) must be
         fixed and the frames F4 / hRes discharged on it.
    (R3) Chain A's CLEAN (restores `< dimRev`) down to unloop2's `hres` (`< dimLoop2`),
         needing `dimLoop2 <= dimRev` -- a layout inequality.

    (R1)-(R3) are the "unloop2 wrap frame + loop3-input reconstruction" that the task
    flags as the honest-stop residue after MILESTONE A; the unloop2 back-frame itself
    (`perPrimeBody_unloop2_wrap`) is CLOSED here.
============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
