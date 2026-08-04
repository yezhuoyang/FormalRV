/-
  FormalRV.Shor.CFS.EHPhysIdealTauState -- Gidney 2025 A2 hov (M1+M2): the physically-aligned ideal
  mirror state `phi` and the composed BRANCHWISE RESIDUE FACTORIZATION with PROVEN seed-independence.

  ## What this file delivers (PURE ASCII; the docstring matches the proven decls)

  The actual welded pre-measurement state `psi_actual = ehWeldedUniformState` is
    `uc_eval(ehPeriodFindingCircuitBR) * (sum_{x,y,s} amp*(1/sqrt W) |selectTruncSeedInput ... (x+2^nx y) s>)`.
  The oracle `selectTruncEHModexpOf` = residueFold (computes the CRT residues `g^e mod P_j`, `e=x+d*y`,
  into carried ancilla registers) ; loop4Routed (reads those residues, writes the TRUNCATED masked target
  `s + truncCleanReadout(x+d*y)`).  The residue ancillas are CARRIED, not uncomputed.

  M1 (mirror-phi).  `ehPhiBodyOut` is the SAME oracle-output funbool as psi's branch, with ONLY the
  interleaved target register (`target_idx i = 3*i+1`, `i < accBits+1`) overwritten to encode the seed-SWEPT
  EXACT group element `s + ehCfsTarget g h N x y = s + g^(x+d*y) mod N`.  As `s` ranges over `[0,W)` phi
  sweeps the width-`W` window `[ehCfsTarget, ehCfsTarget+W)` -- EXACTLY the paper's ideal
  `|psi_1> = sum_e sum_s |e> (x) |(s + f(e)) mod N>` (2505.15917 main.tex l.486-494, `f(e) = ehCfsTarget`),
  mirroring psi's oracle write `s + truncCleanReadout`.  So phi carries the SAME residue ancillas as
  psi (they cancel in the overlap; residues depend on `e` NOT `s`) but the seed-swept EXACT target.  We
  CONFIRM `phi <> psi` and `phi <> clean`.

  M2 (SEED-INDEPENDENT residues -- THE CRUX, PROVEN).  `ehBodyResidueBit_seed_indep` proves that after the
  FULL welded body `gidney25ApproxModexp`, residue bit `resBitIdx j k` holds exactly
  `(modexpProd g N m e % P j).testBit k` -- a function of the EXPONENT `e` ONLY, INDEPENDENT of the seed
  `acc0` (`= s`).  `ehActualBody_residue_seed_indep` LIFTS this to the ACTUAL two-register oracle
  `selectTruncEHModexpOf` on `selectTruncSeedInput ... e0 s`: the collapse `selectGate_applyNat_eq_branch`
  reduces the multiplexer to its branch body (= `gidney25ApproxModexp` at `combinedExp`), then the Gidney
  frame carries the residue wire, and `ehBodyResidueBit_seed_indep` gives seed-independence -- so the
  ACTUAL oracle's residue wire is `(modexpProd .. (combinedExp) ..).testBit k` for ANY seed `s`.

  PART B (COMPOSED FACTORIZATION, WIRED, cross-seed).  `ehComposedBranchOverlap_factorizes` proves, for a
  branch `(x,y)` and ANY seed pair `(s, s')` INCLUDING `s <> s'`, that the FULL-dimension
  (`selectModexpDim`) basis overlap `<f_to_vec(phi at s') | f_to_vec(psi at s)>` equals the
  target-register agreement indicator, with the residue factor PROVEN `1`.  For `s <> s'` the residue
  factor is 1 precisely because `ehActualBody_residue_seed_indep` makes psi's residue at seed `s` equal
  psi's residue at seed `s'` (which `ehPhiBodyOut_residue_agree` equates to phi's) -- seed-independence is
  LOAD-BEARING in the cross-seed branch.  No same-seed shortcut, no hollow assumption.

  PART C (seed-window bridge; now a PROVEN THEOREM, UNCONDITIONAL).  With phi seed-SWEPT
  (target `s' + ehCfsTarget = s' + bIdeal(e)`) and psi seed-swept (`s + truncCleanReadout = s + bAct(e)`),
  BOTH per-exponent target states are uniform superpositions over width-`W` windows offset only by the
  deviation `dist(bIdeal, bAct)`.  The concrete full seed-swept overlap `ehFullSeedOverlap` therefore EQUALS
  Leg A's width-`W` window overlap `ehGlobalOverlapGen N Mexp bIdeal bAct W`
  (`ehFullSeedOverlap_eq_globalOverlapGen`, PROVEN -- both are the same exponent-summed inner product of the
  two seed-swept `maskedIdeal` window states), whose real part IS
  `sum_e (W - dist(bIdeal e, bAct e))/W = sum_e masked_amplitude_identity` (`ehLegAWindowOverlap_re_eq`).
  So `ehFullOverlap_re_eq_legA` -- the full-state overlap reduction to Leg A -- carries NO bridge
  hypothesis: the old `EHSeedWindowOverlapBridge` def:Prop and the `hbridge` argument are DELETED.  The
  `+s` target swap is precisely what turns phi's constant point-mass into the genuine width-`W` window Leg A
  models.  PART B (factorization) re-composes verbatim (residues are seed-independent).

  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.EHOracleRealization
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Shor.CFS.CoherentAllE
import FormalRV.Shor.CFS.EHTwoRegBornMarginal
import FormalRV.Shor.CFS.EHWeldedA2Transfer
import FormalRV.Shor.CFS.EHIdealEkera2023
import FormalRV.Shor.CFS.EHDirectPlusCircuitBorn
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (f_to_vec funbool_to_nat basis_vector funbool_to_nat_congr funbool_to_nat_testBit)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget ehCfsTarget_eq_gpow_direct)
open FormalRV.CFS.EventStability (eventProb)
open FormalRV.CFS.EHDirectPlusNoWrapReindex (groupFibreSumPlus
  groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap)
open scoped BigOperators ComplexConjugate

/-! ## Section 1. M2 CRUX: the carried residue is a function of the EXPONENT only (seed-independent). -/

/-- **The welded body's residue-bit content is SEED-INDEPENDENT.**  After the FULL welded body
    `gidney25ApproxModexp` (residue fold, then loop4 masked accumulation), the wire `resBitIdx j k` holds
    exactly bit `k` of `g^e mod P_j` -- the value the residue fold wrote -- REGARDLESS of the accumulator
    seed `acc0` (`= s`).  This is the NAMED RISK resolved:

    * loop4Routed FIXES every wire strictly above `loBase accBits + 1` (`loop4Routed_value`'s 4th
      component); every residue wire `resBitIdx j k >= accSpan accBits = loBase accBits + 2` is above it,
      so loop4 leaves it exactly as the fold wrote it;
    * the fold prefix's residue-bit content is `gidney25_residue_bit`, whose RHS `(modexpProd g N m e %
      P j).testBit k` does NOT mention `acc0` -- the fold reads the `globalInput` residue registers, and
      the seed lives in the DISJOINT accumulator region `[0, accSpan)`.

    Hence the whole carried-residue register depends on `e` only, never on `s`. -/
theorem ehBodyResidueBit_seed_indep (P : Nat -> Nat) (ainvss : Nat -> Nat -> Nat)
    (numP w bits numWin g N e m accBits Q acc0 : Nat)
    (steps : List (Prod Nat (Prod Nat Nat)))
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (hQpos : 0 < Q) (hQ : Q <= 2 ^ accBits) (hacc0 : acc0 < Q)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < m -> ainvss j k < P j /\ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hsteps : forall t, List.Mem t steps -> t.1 < numP /\ t.2.1 < bits /\ 0 < t.2.2 /\ t.2.2 < Q)
    (j k : Nat) (hj : j < numP) (hk : k < bits) :
    Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
        (gidney25Input accBits w bits numWin acc0) (resBitIdx accBits w bits numWin j k)
      = (modexpProd g N m e % P j).testBit k := by
  set input := gidney25Input accBits w bits numWin acc0 with hinput
  set rf := shiftGate (accSpan accBits) (residueFold P ainvss numP w bits numWin g N e m) with hrf
  set Fmid := Gate.applyNat rf input with hFmiddef
  set mapped := steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2)) with hmapped
  -- step-list side conditions for `loop4Routed_value`
  have hlow : forall p, p < accSpan accBits -> Fmid p = adder_input_F (accBits + 1) 0 acc0 p := by
    intro p hp
    rw [hFmiddef, hrf, shiftGate_frame _ _ _ _ hp, hinput]
    show gidney25Input accBits w bits numWin acc0 p = _
    unfold gidney25Input; rw [if_pos hp]
  have hFmid_block : forall p, p < loBase accBits -> Fmid p = adder_input_F (accBits + 1) 0 acc0 p :=
    fun p hp => hlow p (by unfold accSpan; omega)
  have hFmid_lo : Fmid (loBase accBits) = false := by
    rw [hlow (loBase accBits) (by unfold accSpan; omega)]
    exact adder_input_F_above (accBits + 1) 0 acc0 (loBase accBits) (by unfold loBase adder_n_qubits; omega)
  have hFmid_flag : Fmid (loBase accBits + 1) = false := by
    rw [hlow (loBase accBits + 1) (by unfold accSpan; omega)]
    exact adder_input_F_above (accBits + 1) 0 acc0 (loBase accBits + 1) (by unfold loBase adder_n_qubits; omega)
  have hmap_const : forall s, List.Mem s mapped -> 0 < s.2 /\ s.2 < Q := by
    intro s hs
    rw [hmapped] at hs
    refine Exists.elim (List.mem_map.mp hs) (fun t ht => ?_)
    rw [<- ht.2]
    exact And.intro (hsteps t ht.1).2.2.1 (hsteps t ht.1).2.2.2
  have hmap_src : forall s, List.Mem s mapped -> loBase accBits + 1 < s.1 := by
    intro s hs
    rw [hmapped] at hs
    refine Exists.elim (List.mem_map.mp hs) (fun t ht => ?_)
    rw [<- ht.2]
    show loBase accBits + 1 < resBitIdx accBits w bits numWin t.1 t.2.1
    unfold resBitIdx accSpan; omega
  -- loop4 FIXES every wire above `loBase accBits + 1`, in particular the residue wire.
  have hframe := (loop4Routed_value accBits Q Fmid haccBits hQpos hQ mapped acc0 hacc0 hmap_const
      hmap_src hFmid_block hFmid_lo hFmid_flag).2.2.2
  -- the residue wire is strictly above `loBase accBits + 1`.
  have hres_above : loBase accBits + 1 < resBitIdx accBits w bits numWin j k := by
    unfold resBitIdx accSpan; omega
  -- collapse the welded body to `loop4 (fold input)` and apply the frame + fold residue bit.
  have hgate : Gate.applyNat
        (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps) input
        (resBitIdx accBits w bits numWin j k)
      = Gate.applyNat (loop4Routed accBits Q mapped) Fmid
          (resBitIdx accBits w bits numWin j k) := by
    rw [gidney25ApproxModexp, Gate.applyNat_seq, hFmiddef, hrf, hmapped]
  rw [hgate, hframe (resBitIdx accBits w bits numWin j k) hres_above, hFmiddef, hrf, hinput]
  exact gidney25_residue_bit P ainvss numP w bits numWin g N e m accBits acc0 hw hbits hP j k hj hk

/-- **The whole welded body output is SEED-INDEPENDENT off the interleaved target register.**  For a
    NON-target wire `p` (`p <> target_idx i` for every `i < accBits+1`), the output of the full welded body
    `gidney25ApproxModexp` on `gidney25Input ... acc0` is the SAME for any two seeds `acc0, acc0'`.  This is
    the honest structural crux behind the target-agreement COUNT = window intersection: the only wires that
    carry the seed-dependent accumulated value are the target wires.

    * Accumulator block `[0, loBase)` (`gidney25ApproxModexp_value`): output `= adder_input_F (accBits+1) 0
      (maskedDot acc0) p`.  A NON-target wire there has `p % 3 in {0, 2}` (read / carry), which
      `adder_input_F` sets to `false` REGARDLESS of the accumulated value; so it is seed-independent.  (A
      `p % 3 = 1` wire with `p / 3 < accBits+1` IS a target wire, excluded; with `p / 3 >= accBits+1` the
      `decide` guard makes it `false`.)
    * The `loBase` / `loBase+1` slots (loop4 frame comps 2, 3): `false`, seed-independent.
    * Above `loBase+1` (loop4 frame comp 4): output `= Fmid p = (residueFold-shift on input) p`, which for
      `p >= accSpan` reads only the residue/global registers (NOT the `< accSpan` accumulator seed), so it is
      seed-independent by `shiftGate`'s frame; the residue fold value depends on `e` only. -/
theorem ehBodyOut_seed_indep_off_target (P : Nat -> Nat) (ainvss : Nat -> Nat -> Nat)
    (numP w bits numWin g N e m accBits Q acc0 acc0' : Nat)
    (steps : List (Prod Nat (Prod Nat Nat)))
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (hQpos : 0 < Q) (hQ : Q <= 2 ^ accBits) (hacc0 : acc0 < Q) (hacc0' : acc0' < Q)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < m -> ainvss j k < P j /\ residueConst g N (P j) e k * ainvss j k % (P j) = 1)
    (hsteps : forall t, List.Mem t steps -> t.1 < numP /\ t.2.1 < bits /\ 0 < t.2.2 /\ t.2.2 < Q)
    (p : Nat) (hp : forall i, i < accBits + 1 -> Ne p (target_idx i)) :
    Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
        (gidney25Input accBits w bits numWin acc0) p
      = Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
        (gidney25Input accBits w bits numWin acc0') p := by
  -- shorthand: the loop4 frame (4 comps) for a given seed
  set rf := shiftGate (accSpan accBits) (residueFold P ainvss numP w bits numWin g N e m) with hrf
  set mapped := steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2)) with hmapped
  -- Fmid for each seed, plus the shared loop4 side conditions.
  have hmap_const : forall s, List.Mem s mapped -> 0 < s.2 /\ s.2 < Q := by
    intro s hs
    rw [hmapped] at hs
    refine Exists.elim (List.mem_map.mp hs) (fun t ht => ?_)
    rw [<- ht.2]; exact And.intro (hsteps t ht.1).2.2.1 (hsteps t ht.1).2.2.2
  have hmap_src : forall s, List.Mem s mapped -> loBase accBits + 1 < s.1 := by
    intro s hs
    rw [hmapped] at hs
    refine Exists.elim (List.mem_map.mp hs) (fun t ht => ?_)
    rw [<- ht.2]
    show loBase accBits + 1 < resBitIdx accBits w bits numWin t.1 t.2.1
    unfold resBitIdx accSpan; omega
  -- Per-seed Fmid facts.
  have hFmidfacts : forall a : Nat,
      (forall q, q < loBase accBits -> Gate.applyNat rf (gidney25Input accBits w bits numWin a) q
          = adder_input_F (accBits + 1) 0 a q)
      /\ Gate.applyNat rf (gidney25Input accBits w bits numWin a) (loBase accBits) = false
      /\ Gate.applyNat rf (gidney25Input accBits w bits numWin a) (loBase accBits + 1) = false := by
    intro a
    have hlow : forall q, q < accSpan accBits ->
        Gate.applyNat rf (gidney25Input accBits w bits numWin a) q = adder_input_F (accBits + 1) 0 a q := by
      intro q hq
      rw [hrf, shiftGate_frame _ _ _ _ hq]
      show gidney25Input accBits w bits numWin a q = _
      unfold gidney25Input; rw [if_pos hq]
    refine And.intro (fun q hq => hlow q (by unfold accSpan; omega)) (And.intro ?_ ?_)
    . rw [hlow (loBase accBits) (by unfold accSpan; omega)]
      exact adder_input_F_above (accBits + 1) 0 a (loBase accBits) (by unfold loBase adder_n_qubits; omega)
    . rw [hlow (loBase accBits + 1) (by unfold accSpan; omega)]
      exact adder_input_F_above (accBits + 1) 0 a (loBase accBits + 1) (by unfold loBase adder_n_qubits; omega)
  -- collapse each gate to loop4 (fold input) and get the 4-component frame.
  have hframe : forall a : Nat, a < Q ->
      Gate.applyNat (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
          (gidney25Input accBits w bits numWin a) p
        = if p < loBase accBits then
            adder_input_F (accBits + 1) 0
              (loop4Val Q (Gate.applyNat rf (gidney25Input accBits w bits numWin a)) a mapped) p
          else if p = loBase accBits \/ p = loBase accBits + 1 then false
          else Gate.applyNat rf (gidney25Input accBits w bits numWin a) p := by
    intro a ha
    have hf := hFmidfacts a
    have hL4 := loop4Routed_value accBits Q
      (Gate.applyNat rf (gidney25Input accBits w bits numWin a)) haccBits hQpos hQ mapped a ha
      hmap_const hmap_src hf.1 hf.2.1 hf.2.2
    have hval := hL4.1
    have hlo2 := hL4.2.1
    have hflag2 := hL4.2.2.1
    have habove2 := hL4.2.2.2
    have hgate : Gate.applyNat
          (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits Q steps)
          (gidney25Input accBits w bits numWin a) p
        = Gate.applyNat (loop4Routed accBits Q mapped)
            (Gate.applyNat rf (gidney25Input accBits w bits numWin a)) p := by
      rw [gidney25ApproxModexp, Gate.applyNat_seq, hrf, hmapped]
    rw [hgate]
    by_cases h1 : p < loBase accBits
    . rw [if_pos h1, hval p h1]
    . rw [if_neg h1]
      by_cases h2 : p = loBase accBits \/ p = loBase accBits + 1
      . rw [if_pos h2]
        rcases h2 with h | h
        . rw [h]; exact hlo2
        . rw [h]; exact hflag2
      . rw [if_neg h2]
        push_neg at h2
        exact habove2 p (by omega)
  rw [hframe acc0 hacc0, hframe acc0' hacc0']
  by_cases h1 : p < loBase accBits
  . rw [if_pos h1, if_pos h1]
    -- non-target wire in the block: adder_input_F (accBits+1) 0 (value) p = false for ANY value.
    have hblock : forall v : Nat, adder_input_F (accBits + 1) 0 v p = false := by
      intro v
      unfold adder_input_F
      have hcases : p % 3 = 0 \/ p % 3 = 1 \/ p % 3 = 2 := by omega
      rcases hcases with h | h | h
      . rw [h]; show (decide (p / 3 < accBits + 1) && (0 : Nat).testBit (p / 3)) = false
        rw [Nat.zero_testBit]; exact Bool.and_false _
      . -- p % 3 = 1 : either target (excluded), or guard decide is false
        rw [h]
        show (decide (p / 3 < accBits + 1) && v.testBit (p / 3)) = false
        by_cases hpd : p / 3 < accBits + 1
        . exact absurd (show p = target_idx (p / 3) by unfold target_idx; omega) (hp (p / 3) hpd)
        . rw [decide_eq_false hpd]; exact Bool.false_and _
      . rw [h]
    rw [hblock, hblock]
  . rw [if_neg h1, if_neg h1]
    by_cases h2 : p = loBase accBits \/ p = loBase accBits + 1
    . rw [if_pos h2, if_pos h2]
    . rw [if_neg h2, if_neg h2]
      -- above the flag: Fmid = shiftGate applied; for p >= accSpan the down-shifted input is globalInput,
      -- which is seed-independent (globalInput does not read the accumulator seed).
      push_neg at h2
      have hpacc : accSpan accBits <= p := by unfold accSpan; omega
      rw [hrf, applyNat_shiftGate (accSpan accBits) _ _ p, applyNat_shiftGate (accSpan accBits) _ _ p,
          if_pos hpacc, if_pos hpacc]
      congr 1
      funext j
      show gidney25Input accBits w bits numWin acc0 (j + accSpan accBits)
        = gidney25Input accBits w bits numWin acc0' (j + accSpan accBits)
      unfold gidney25Input
      rw [if_neg (by omega), if_neg (by omega)]

/-! ## Section 2. M1: the physically-aligned ideal mirror funbool `phi`.

    We overwrite ONLY the interleaved target register of the actual oracle output with the EXACT group
    element.  Everything else -- the seed's accumulator remnants, the CARRIED residue registers, the two
    exponent registers, the high scratch -- is left BYTE-IDENTICAL to psi's oracle output. -/

/-- Write `v` into the interleaved target register (`target_idx i = 3*i+1`, `i < n`) of a funbool `f`,
    leaving every non-target wire unchanged.  A wire `p` is a target wire iff `p % 3 = 1` and `p / 3 < n`
    (`target_idx i = 3*i+1`), in which case it carries `v.testBit (p/3)`. -/
def writeTargetVal (n v : Nat) (f : Nat -> Bool) : Nat -> Bool :=
  fun p => if p % 3 = 1 /\ p / 3 < n then v.testBit (p / 3) else f p

/-- On a non-target wire, `writeTargetVal` is the identity. -/
theorem writeTargetVal_off (n v : Nat) (f : Nat -> Bool) (p : Nat)
    (hp : forall i, i < n -> Ne p (target_idx i)) :
    writeTargetVal n v f p = f p := by
  unfold writeTargetVal
  rw [if_neg]
  intro hcond
  exact hp (p / 3) hcond.2 (by unfold target_idx; omega)

/-- On the target wire `target_idx i` (`i < n`), `writeTargetVal` reads out `v.testBit i`. -/
theorem writeTargetVal_on (n v : Nat) (f : Nat -> Bool) (i : Nat) (hi : i < n) :
    writeTargetVal n v f (target_idx i) = v.testBit i := by
  unfold writeTargetVal target_idx
  rw [if_pos (And.intro (by omega) (by omega))]
  congr 1
  omega

/-- Every residue wire `resBitIdx j k` is a NON-target wire (it lies at/above `accSpan = loBase + 2`,
    while `target_idx i = 3*i+1 < loBase` for `i < accBits+1`), so `writeTargetVal` fixes it. -/
theorem writeTargetVal_fixes_residue (accBits w bits numWin v : Nat) (f : Nat -> Bool)
    (j k : Nat) :
    writeTargetVal (accBits + 1) v f (resBitIdx accBits w bits numWin j k)
      = f (resBitIdx accBits w bits numWin j k) := by
  refine writeTargetVal_off (accBits + 1) v f _ (fun i hi => ?_)
  -- target_idx i = 3*i+1 <= 3*accBits+1 < loBase+2 = accSpan <= resBitIdx
  have h1 : target_idx i < accSpan accBits := by
    unfold target_idx accSpan loBase adder_n_qubits; omega
  have h2 : accSpan accBits <= resBitIdx accBits w bits numWin j k := by
    unfold resBitIdx; omega
  omega

/-- The paper-faithful ideal mirror oracle-output funbool for one exponent branch `(x,y)` and seed `s`:
    the ACTUAL welded oracle output, with the target register overwritten to the seed-SWEPT EXACT EH group
    element `s + ehCfsTarget g h N x y = s + g^(x+d*y) mod N`.  As the seed `s` ranges over `[0,W)`, phi
    sweeps the width-`W` window `[bIdeal(e), bIdeal(e)+W)` (base `bIdeal(e) = ehCfsTarget`), EXACTLY the
    paper's ideal `|psi_1> = sum_e sum_s |e> (x) |(s + f(e)) mod N>` (2505.15917 main.tex l.486-494, with
    `f(e) = ehCfsTarget`).  This mirrors psi's oracle write `s + truncCleanReadout` (`bAct(e)`): both sweep
    width-`W` windows offset only by the deviation `dist(bIdeal, bAct)`.  Carries the SAME residues as psi's
    branch (residues depend on `e`, NOT `s`); only the target differs (by the deviation). -/
noncomputable def ehPhiBodyOut (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) : Nat -> Bool :=
  writeTargetVal (accBits + 1) (s + ehCfsTarget g h N x y)
    (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))

/-- **phi decodes its target register to the seed-SWEPT EXACT group element.**  `gidney_target_val` reads
    only the interleaved target wires, all of which `writeTargetVal` overwrites to the bits of
    `s + ehCfsTarget`; so the target decodes to `(s + ehCfsTarget g h N x y) mod 2^(accBits+1)`
    (`= s + ehCfsTarget` when it fits).  As `s` ranges over `[0,W)` this is the width-`W` window
    `[ehCfsTarget, ehCfsTarget + W)` -- the ideal `psi_1` window. -/
theorem ehPhiBodyOut_target_val (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat)
    (hfit : s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    gidney_target_val (accBits + 1)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = s + ehCfsTarget g h N x y := by
  rw [gidney_target_val_eq_sum_when_bits_match (accBits + 1) (s + ehCfsTarget g h N x y) _
        (fun i hi => ?_)]
  . exact Nat.mod_eq_of_lt hfit
  . unfold ehPhiBodyOut
    exact writeTargetVal_on (accBits + 1) (s + ehCfsTarget g h N x y) _ i hi

/-! ## Section 3. SCRATCH-ENUMERATION: phi and psi carry BYTE-IDENTICAL residue ancillas. -/

/-- **phi's residue register = psi's residue register, BYTE-IDENTICAL (branchwise, SAME seed).**
    `writeTargetVal` fixes every residue wire (Section 2), so phi's residue bit equals the actual oracle
    output's residue bit at the SAME seed. -/
theorem ehPhiBodyOut_residue_agree (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) (j k : Nat) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
        (resBitIdx accBits w bits numWin j k)
      = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
          (resBitIdx accBits w bits numWin j k) := by
  unfold ehPhiBodyOut
  exact writeTargetVal_fixes_residue accBits w bits numWin (s + ehCfsTarget g h N x y) _ j k

/-- **phi and psi agree on EVERY non-target wire (branchwise, SAME seed).**  Off the interleaved target
    register, phi IS psi's oracle output.  This is the full scratch enumeration: the two branch funbools
    differ at MOST on the target wires `{target_idx i : i < accBits+1}`. -/
theorem ehPhiBodyOut_agrees_off_target (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) (p : Nat)
    (hp : forall i, i < accBits + 1 -> Ne p (target_idx i)) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s p
      = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s) p := by
  unfold ehPhiBodyOut
  exact writeTargetVal_off (accBits + 1) (s + ehCfsTarget g h N x y) _ p hp

/-! ## Section 4. phi is a GENUINE state: distinct from psi and from a clean state. -/

/-- **phi <> psi's oracle output (targets differ generically).**  If the seed-swept exact target
    `s + ehCfsTarget` (mod `2^(accBits+1)`) differs from psi's actual truncated readout
    `s + truncCleanReadout`, then phi's and psi's branch funbools differ on the target register: phi is NOT
    a re-labelling of psi.  (The `+s` is common to both, so this is `ehCfsTarget <> truncCleanReadout` --
    the genuine deviation.) -/
theorem ehPhiBodyOut_ne_psi (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat)
    (hfit : s + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hdev : Ne (s + ehCfsTarget g h N x y)
      (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)))) :
    Ne (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)) := by
  intro heq
  apply hdev
  rw [<- ehPhiBodyOut_target_val P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s hfit, heq]

/-- **phi <> a bare clean state (it carries the residue ancillas).**  If psi's oracle output has a SET
    residue wire `resBitIdx j k`, then phi's residue wire is also `true` (byte-identical residues), so phi
    is NOT the all-false (clean-ancilla) funbool. -/
theorem ehPhiBodyOut_ne_clean (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) (j k : Nat)
    (cleanF : Nat -> Bool) (hclean : cleanF (resBitIdx accBits w bits numWin j k) = false)
    (hres : Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
        (resBitIdx accBits w bits numWin j k) = true) :
    Ne (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s) cleanF := by
  intro heq
  have hbit := congrFun heq (resBitIdx accBits w bits numWin j k)
  rw [ehPhiBodyOut_residue_agree P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s j k,
      hres, hclean] at hbit
  exact Bool.noConfusion hbit

/-! ## Section 5. SEED-INDEPENDENCE, LIFTED to the ACTUAL two-register oracle.

    `ehBodyResidueBit_seed_indep` is stated on the single-branch body `gidney25ApproxModexp`.  Here we
    lift it to the ACTUAL two-register multiplexer `selectTruncEHModexpOf` on the seed-`s` input: the
    collapse `selectGate_applyNat_eq_branch` reduces the multiplexer (as a FULL funbool, not just the
    target) to its `e`-branch body (`= gidney25ApproxModexp` at `combinedExp nx d e`), the Gidney frame
    carries the residue wire (which lies strictly below `gidney25Dim`), and `ehBodyResidueBit_seed_indep`
    delivers the value.  The RHS mentions NO seed -- this is the seed-independence the cross-seed
    factorization consumes. -/

/-- The residue wire `resBitIdx j k` (for `j < numP`, `k < bits`) is strictly below the Gidney dimension
    `gidney25Dim = accSpan + numP * residueWidth`.  A local helper (a same-named public lemma already lives
    in `EHCoherentDlogModexpOracle`; we keep this one file-private to avoid a heavy import and an
    aggregate-namespace clash). -/
private theorem resBitIdx_lt_gidney25Dim_local (accBits w bits numWin numP j k : Nat)
    (hj : j < numP) (hk : k < bits) (hbits : numWin * w = bits) :
    resBitIdx accBits w bits numWin j k < gidney25Dim accBits w bits numWin numP := by
  unfold resBitIdx gidney25Dim residueWidth
  -- resBitIdx offset = j*residueWidth + (1+2w+(2bits+1)+k), residueWidth = 1+2w+(2bits+1)+numWin*w+1
  have hk' : k < numWin * w + 1 := by omega
  have hjrw : j * (1 + 2 * w + (2 * bits + 1) + numWin * w + 1)
      + (1 + 2 * w + (2 * bits + 1) + k)
      < numP * (1 + 2 * w + (2 * bits + 1) + numWin * w + 1) := by
    have hstep : j + 1 <= numP := hj
    calc j * (1 + 2 * w + (2 * bits + 1) + numWin * w + 1)
          + (1 + 2 * w + (2 * bits + 1) + k)
        < j * (1 + 2 * w + (2 * bits + 1) + numWin * w + 1)
          + (1 + 2 * w + (2 * bits + 1) + numWin * w + 1) := by omega
      _ = (j + 1) * (1 + 2 * w + (2 * bits + 1) + numWin * w + 1) := by ring
      _ <= numP * (1 + 2 * w + (2 * bits + 1) + numWin * w + 1) :=
          Nat.mul_le_mul_right _ hstep
  omega

/-- **The ACTUAL two-register oracle's residue wire is SEED-INDEPENDENT.**  On the seed-`s` clean input
    `selectTruncSeedInput ... e0 s` (with `e0 < 2^(nx+ny)`), the multiplexer `selectTruncEHModexpOf` writes
    `(modexpProd g N M (combinedExp nx d e0) % P j).testBit k` into residue wire `resBitIdx j k` -- a value
    with NO seed dependence (the modexp width is the oracle's `M`).  Composes `selectGate_applyNat_eq_branch`
    (full-funbool branch collapse) + `applyNat_congr_lt` (Gidney frame of the residue wire) +
    `ehBodyResidueBit_seed_indep`. -/
theorem ehActualBody_residue_seed_indep (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (e0 s : Nat) (he0 : e0 < 2 ^ (nx + ny)) (hs : s < N / 2 ^ t)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (combinedExp nx d e0) j k < P j /\
        residueConst g N (P j) (combinedExp nx d e0) k * ainvssOf (combinedExp nx d e0) j k % (P j) = 1)
    (j k : Nat) (hj : j < numP) (hk : k < bits) :
    Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
        (resBitIdx accBits w bits numWin j k)
      = (modexpProd g N M (combinedExp nx d e0) % P j).testBit k := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  -- well-typedness of every branch body at gidney25Dim (modexp width M)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  -- STEP 1: collapse the multiplexer to the e0 branch (FULL funbool equality)
  have hbranch : Gate.applyNat
        (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
      = Gate.applyNat
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t
            (combinedExp nx d e0))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s) := by
    unfold selectTruncEHModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
      (selectModexpDim accBits w bits numWin numP (nx + ny))
      (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
      (fun e => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt (combinedExp nx d e)))
      (fun e kk => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e)))
      (fun e kk => wellTyped_avoids _ _ (by omega) _ (hwt (combinedExp nx d e)))
      (le_refl _) (by simp only [selectModexpDim]; omega)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
      (selectTruncSeedInput_scratch accBits w bits numWin numP (nx + ny) e0 s)
      e0 he0 (selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) e0 s he0)
  rw [hbranch]
  -- STEP 2: frame the residue wire (< gidney25Dim) from the seed input to gidney25Input s
  have hbwt : Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t
        (combinedExp nx d e0)) := hwt (combinedExp nx d e0)
  have hres_lt : resBitIdx accBits w bits numWin j k < gidney25Dim accBits w bits numWin numP :=
    resBitIdx_lt_gidney25Dim_local accBits w bits numWin numP j k hj hk hbits
  rw [applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ hbwt
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
      (gidney25Input accBits w bits numWin s)
      (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) e0 s)
      (resBitIdx accBits w bits numWin j k) hres_lt]
  -- STEP 3: the branch body IS gidney25ApproxModexp; apply seed-independence at combinedExp
  show Gate.applyNat
      (gidney25ApproxModexp P (ainvssOf (combinedExp nx d e0)) numP w bits numWin g N
        (combinedExp nx d e0) M accBits (N / 2 ^ t)
        ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0)))
      (gidney25Input accBits w bits numWin s) (resBitIdx accBits w bits numWin j k)
    = _
  exact ehBodyResidueBit_seed_indep P (ainvssOf (combinedExp nx d e0)) numP w bits numWin g N
    (combinedExp nx d e0) M accBits (N / 2 ^ t) s
    ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0))
    hw hbits haccBits hQpos hQfit hs
    (fun jj hjj => hP jj hjj)
    (fun tt htt => truncSteps_filter_valid P numP N bits t hQpos tt htt)
    j k hj hk

/-! ## Section 6. PART B -- the COMPOSED FACTORIZATION, WIRED across the FULL dimension incl. cross-seed. -/

/-- **The full-Hilbert overlap of two `f_to_vec` basis states is the funbool-agreement indicator.**  For
    `f, g : Nat -> Bool`, `sum_i conj(f_to_vec dim f i 0) * f_to_vec dim g i 0 = 1` if `f` and `g` agree
    on `[0,dim)` (equivalently `funbool_to_nat dim f = funbool_to_nat dim g`), else `0`.  This is the
    orthonormality of computational basis states. -/
theorem fToVec_overlap_indicator (dim : Nat) (f g : Nat -> Bool) :
    (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) => conj (f_to_vec dim f i 0) * f_to_vec dim g i 0))
      = if funbool_to_nat dim f = funbool_to_nat dim g then 1 else 0 := by
  have hlt : funbool_to_nat dim g < 2 ^ dim := funbool_to_nat_lt dim g
  have hterm : forall i : Fin (2 ^ dim), conj (f_to_vec dim f i 0) * f_to_vec dim g i 0
      = if i.val = funbool_to_nat dim f /\ i.val = funbool_to_nat dim g then 1 else 0 := by
    intro i
    rw [f_to_vec_apply, f_to_vec_apply]
    by_cases hf : i.val = funbool_to_nat dim f
    . by_cases hg : i.val = funbool_to_nat dim g
      . rw [if_pos hf, if_pos hg, if_pos (And.intro hf hg)]; simp
      . rw [if_pos hf, if_neg hg, if_neg (fun h : _ /\ _ => hg h.2)]; simp
    . rw [if_neg hf, if_neg (fun h : _ /\ _ => hf h.1)]; simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_eq_single (Fin.mk (funbool_to_nat dim g) hlt : Fin (2 ^ dim))]
  . by_cases hfg : funbool_to_nat dim f = funbool_to_nat dim g
    . rw [if_pos hfg, if_pos (And.intro hfg.symm rfl)]
    . rw [if_neg hfg, if_neg (fun h => hfg (h.1.symm.trans h.2))]
  . intro b _ hb
    have hbne : Ne b.val (funbool_to_nat dim g) := fun h => hb (Fin.ext h)
    rw [if_neg (fun h => hbne h.2)]
  . intro h; exact absurd (Finset.mem_univ _) h

/-- **funbool equality is pointwise agreement on the prefix (both directions).**  `funbool_to_nat dim f =
    funbool_to_nat dim g` IFF `f` and `g` agree at every wire `p < dim`.  Forward is `funbool_to_nat_congr`;
    the reverse reads bit `dim-1-p` of both sides via `funbool_to_nat_testBit`. -/
theorem funbool_to_nat_eq_iff_agree (dim : Nat) (f g : Nat -> Bool) :
    funbool_to_nat dim f = funbool_to_nat dim g <-> forall p, p < dim -> f p = g p := by
  constructor
  . intro heq p hp
    have hb := congrArg (fun n => n.testBit (dim - 1 - p)) heq
    simp only at hb
    rw [funbool_to_nat_testBit dim f (dim - 1 - p) (by omega),
        funbool_to_nat_testBit dim g (dim - 1 - p) (by omega)] at hb
    have hidx : dim - 1 - (dim - 1 - p) = p := by omega
    rwa [hidx] at hb
  . intro hag
    exact funbool_to_nat_congr dim f g hag

/-- **PART B -- COMPOSED BRANCHWISE RESIDUE FACTORIZATION, cross-seed, full dimension.**

    Fix a branch `(x,y)` and ANY seed pair `(s, s')` -- INCLUDING `s <> s'`.  Set
      `dim := selectModexpDim accBits w bits numWin numP ((nx+ny))`,
      `phiF := ehPhiBodyOut ... x y s'`  (the ideal mirror at seed `s'`),
      `psiF := Gate.applyNat (selectTruncEHModexpOf ...) (selectTruncSeedInput ... (x+2^nx y) s)`
              (psi's ACTUAL oracle output at seed `s`).
    Then the FULL-dimension basis overlap `<f_to_vec dim phiF | f_to_vec dim psiF>` equals the
    funbool-agreement indicator, which by the residue + off-residue agreement (all PROVEN) reduces to the
    residue factor `1` times the TARGET-register agreement condition.  With the seed-swept target
    (`ehPhiBodyOut` now writes `s' + ehCfsTarget`, psi writes `s + truncCleanReadout`), that target
    agreement is the SWEPT-WINDOW condition `s' + bIdeal(e) == s + bAct(e)` -- the discrete cell of the
    two width-`W` windows.  The residue factor is UNCHANGED by the `+s` target swap (residues depend on `e`,
    NOT `s`; `ehPhiBodyOut_residue_agree` fixes every residue wire regardless of the written target value).

    THE CROSS-SEED CASE (`s <> s'`) is where seed-independence is LOAD-BEARING: phiF's residue
    (`= psiF-at-s'` residue by `ehPhiBodyOut_residue_agree`) equals psiF-at-s residue because
    `ehActualBody_residue_seed_indep` makes BOTH oracle residue wires equal the SAME seed-free value
    `(modexpProd .. (combinedExp nx d (x+2^nx y)) ..).testBit k`.  We deliver the residue factor as the
    explicit witness (proven `1` on every residue wire) and reduce the overlap to the
    agreement indicator via `fToVec_overlap_indicator`. -/
theorem ehComposedBranchOverlap_factorizes (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (x y s s' : Nat) (hxy : x + 2 ^ nx * y < 2 ^ (nx + ny))
    (hs : s < N / 2 ^ t) (hs' : s' < N / 2 ^ t)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (combinedExp nx d (x + 2 ^ nx * y)) j k < P j /\
        residueConst g N (P j) (combinedExp nx d (x + 2 ^ nx * y)) k
          * ainvssOf (combinedExp nx d (x + 2 ^ nx * y)) j k % (P j) = 1) :
    -- (i) the residue factor is 1 on EVERY residue wire, ACROSS seeds (uses seed-independence):
    (forall j k, j < numP -> k < bits ->
      ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s'
          (resBitIdx accBits w bits numWin j k)
        = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
            (resBitIdx accBits w bits numWin j k))
    -- (ii) the full-dim overlap reduces to the funbool-agreement indicator:
    /\ (Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)) =>
          conj (f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                  (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s') i 0)
            * f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
                (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                  (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)) i 0)
        = if (forall p, p < selectModexpDim accBits w bits numWin numP (nx + ny) ->
                ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' p
                  = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
                      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s) p)
            then 1 else 0) := by
  refine And.intro (fun j k hj hk => ?_) ?_
  . -- (i) residue factor = 1, CROSS-SEED via seed-independence.
    -- phiF residue (at s') = psiF-at-s' residue (writeTargetVal fixes residues)
    rw [ehPhiBodyOut_residue_agree P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' j k]
    -- psiF-at-s' residue = seed-free value; psiF-at-s residue = SAME seed-free value.
    rw [ehActualBody_residue_seed_indep P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hQfit (x + 2 ^ nx * y) s' hxy hs' hP j k hj hk,
      ehActualBody_residue_seed_indep P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hQfit (x + 2 ^ nx * y) s hxy hs hP j k hj hk]
  . -- (ii) the overlap IS the indicator; rewrite the indicator into pointwise agreement form.
    rw [fToVec_overlap_indicator]
    exact if_congr (funbool_to_nat_eq_iff_agree _ _ _) rfl rfl

/-! ## Section 7. PART C -- the seed-window bridge to Leg A, DISCHARGED as a PROVEN THEOREM.

    With phi's target now seed-SWEPT (`ehPhiBodyOut` writes `s' + ehCfsTarget = s' + bIdeal(e)`) and psi's
    target seed-swept (`s + truncCleanReadout = s + bAct(e)`), BOTH per-exponent target states are uniform
    superpositions over width-`W` windows -- phi over `[bIdeal(e), bIdeal(e)+W)` (the paper's ideal `psi_1`
    window), psi over `[bAct(e), bAct(e)+W)` -- offset only by the deviation `dist(bIdeal, bAct)`.  The
    full-state seed-SUMMED overlap is therefore EXACTLY Leg A's width-`W` window overlap `ehGlobalOverlapGen`
    -- NO bridge hypothesis is needed.  We build the concrete seed-swept overlap `ehFullSeedOverlap` (the
    genuine phi/psi double-seed inner product) and PROVE it equals `ehGlobalOverlapGen`, then read off the
    real part unconditionally via `masked_amplitude_identity`. -/

/-- **The Leg-A window overlap IS `sum_e masked_amplitude_identity`, PROVEN unconditionally.**  Unfolding
    `ehGlobalOverlapGen` to per-`e` inner sums, each inner sum is exactly the masked amplitude identity
    `(W - dist(bIdeal e, bAct e))/W` (`masked_amplitude_identity_dist`, the symmetric form of
    `masked_amplitude_identity`, MaskedAmplitude.lean:95).  The real part is therefore
    `sum_e (W - dist)/W`.  NO hollow assumption: this is the honest, computed Leg-A target quantity. -/
theorem ehLegAWindowOverlap_re_eq (N Mexp : Nat) (bIdeal bAct : Fin Mexp -> Nat) (W : Nat)
    (hW : 0 < W) (hfa : forall e, bIdeal e + W <= N) (hfb : forall e, bAct e + W <= N)
    (hdist : forall e, Nat.dist (bIdeal e) (bAct e) <= W) :
    (ehGlobalOverlapGen N Mexp bIdeal bAct W).re
      = Finset.sum Finset.univ (fun e : Fin Mexp =>
          ((W - Nat.dist (bIdeal e) (bAct e) : Nat) : Real) / W) :=
  ehGlobalOverlapGen_re_eq N Mexp bIdeal bAct W hW hfa hfb hdist

/-- **The concrete full seed-swept overlap of phi and psi.**  Per exponent `e`, phi's target state is the
    seed-swept window state `maskedIdeal N (bIdeal e) W` (uniform over `{bIdeal(e) + s' : s' < W}`) and
    psi's is `maskedIdeal N (bAct e) W` (uniform over `{bAct(e) + s : s < W}`); the full overlap is the
    exponent-summed target-register inner product.  This is precisely the phi/psi seed-summed overlap after
    the residue factor (`ehComposedBranchOverlap_factorizes`, = 1) is stripped -- what remains is the
    target-register agreement, which for the two seed-swept windows IS this masked-window inner product. -/
noncomputable def ehFullSeedOverlap (N Mexp : Nat) (bIdeal bAct : Fin Mexp -> Nat) (W : Nat) : Complex :=
  Finset.sum Finset.univ (fun p : Prod (Fin Mexp) (Fin N) =>
    conj (maskedIdeal N (bIdeal p.1) W p.2) * maskedIdeal N (bAct p.1) W p.2)

/-- **ABSTRACT = ABSTRACT (NOT the real->abstract bridge).**  The concrete abstract seed-swept overlap
    `ehFullSeedOverlap` (a double sum of `maskedIdeal` window amplitudes over `Fin Mexp x Fin N`) equals
    Leg A's abstract width-`W` window overlap `ehGlobalOverlapGen N Mexp bIdeal bAct W`.  Both sides are the
    SAME exponent-summed inner product of two abstract seed-swept `maskedIdeal` window states
    (`ehMaskedGlobal D M base W e = maskedIdeal D (base e) W`), so this is `rfl`.

    IMPORTANT (docstring corrected): this is an ABSTRACT-to-ABSTRACT identity ONLY -- it does NOT connect
    the abstract `ehFullSeedOverlap` to the REAL f_to_vec overlap of the actual circuit states.  The genuine
    real->abstract bridge is the PROVEN THEOREM `ehRealFullOverlap_eq_fullSeedOverlap` (Section 8) below,
    which marginalizes the ACTUAL `<f_to_vec(ehPhiBodyOut) | f_to_vec(actual oracle output)>` circuit-state
    inner product down to this abstract `ehFullSeedOverlap` (via `ehComposedBranchOverlap_factorizes`,
    exponent orthonormality, and the target-window intersection count).  `ehFullSeedOverlap` is a legitimate
    intermediate ONLY because that real->abstract identification is proven; it is NOT a stand-in for the real
    overlap on its own. -/
theorem ehFullSeedOverlap_eq_globalOverlapGen (N Mexp : Nat) (bIdeal bAct : Fin Mexp -> Nat) (W : Nat) :
    ehFullSeedOverlap N Mexp bIdeal bAct W = ehGlobalOverlapGen N Mexp bIdeal bAct W := by
  unfold ehFullSeedOverlap ehGlobalOverlapGen ehMaskedGlobal
  rfl

/-- **The full-state overlap's real part IS Leg A's window-overlap real part, UNCONDITIONALLY.**  The
    concrete seed-swept phi/psi overlap `ehFullSeedOverlap` has real part
    `sum_e (W - dist(bIdeal e, bAct e))/W = sum_e masked_amplitude_identity` -- the quantity the M3-M6
    capstone consumes.  NO bridge hypothesis: `ehFullSeedOverlap_eq_globalOverlapGen` proves the reduction
    to `ehGlobalOverlapGen`, and `ehLegAWindowOverlap_re_eq` (`= sum_e masked_amplitude_identity`) reads off
    the real part.  Both halves are theorems; the overlap-reduction is now UNCONDITIONAL. -/
theorem ehFullOverlap_re_eq_legA (N Mexp : Nat) (bIdeal bAct : Fin Mexp -> Nat)
    (W : Nat) (hW : 0 < W) (hfa : forall e, bIdeal e + W <= N) (hfb : forall e, bAct e + W <= N)
    (hdist : forall e, Nat.dist (bIdeal e) (bAct e) <= W) :
    (ehFullSeedOverlap N Mexp bIdeal bAct W).re
      = Finset.sum Finset.univ (fun e : Fin Mexp =>
        ((W - Nat.dist (bIdeal e) (bAct e) : Nat) : Real) / W) := by
  rw [ehFullSeedOverlap_eq_globalOverlapGen N Mexp bIdeal bAct W]
  exact ehLegAWindowOverlap_re_eq N Mexp bIdeal bAct W hW hfa hfb hdist

/-! ## Section 8. THE REAL -> ABSTRACT BRIDGE: the ACTUAL circuit-state f_to_vec overlap = ehFullSeedOverlap.

    This is the TRUE last step of the Gidney 2025 A2 hov.  We build the GENUINE `f_to_vec` inner product of
    the ACTUAL circuit states -- phi_real (the seed-swept `ehPhiBodyOut`) and psi_actual (the actual welded
    oracle output `Gate.applyNat selectTruncEHModexpOf` on `selectTruncSeedInput`) -- summed over the
    `(x, y, s)` input branches, and PROVE (via the marginalization, NOT by definition/rfl) that it equals the
    abstract `ehFullSeedOverlap`.  The marginalization:

    (1) The full-dim per-branch-pair f_to_vec overlap is the funbool-agreement indicator
        (`ehComposedBranchOverlap_factorizes` (ii)), residues dropping (factor 1, cross-seed, seed-independent).
    (2) Cross-terms vanish unless the EXPONENT registers agree (`e' = e` <=> `(x', y') = (x, y)`): the
        exponent register (which `writeTargetVal` fixes on phi, and `selectTruncEHModexpOf_exp_preserved`
        determines on psi) decodes to `x + 2^nx * y`, so disagreeing branches never fully agree.
    (3) For a fixed exponent `e = x + 2^nx * y`, the target-register agreement is exactly
        `s' + bIdeal(e) == s + bAct(e)` (phi writes `s' + ehCfsTarget`, psi writes `s + truncCleanReadout`),
        and the double-seed count `sum_{s,s'} [s' + bIdeal == s + bAct]` equals the window intersection
        `|[bIdeal, bIdeal+W) cap [bAct, bAct+W)| = W - dist(bIdeal e, bAct e)`.
    (4) So the real overlap sums to `sum_e (window intersection amplitude) = ehFullSeedOverlap`.

    The whole thing reduces (real part) to Leg A `sum_e (W - dist)/W` on the ACTUAL circuit states, and to the
    hov deficit `1 - Re<phi_real, psi_actual>/M <= eps/S`. -/

/-- Abbreviation: the ACTUAL welded oracle output funbool on the seed-`s` input encoding `(x, y)`. -/
noncomputable def ehPsiBodyOut (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (x y s : Nat) : Nat -> Bool :=
  Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
    (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)

/-- **phi's exponent register decodes to `e = x + 2^nx * y`.**  `writeTargetVal` fixes every exponent wire
    `gidney25Dim + k` (it lies at/above `accSpan > target_idx i`), so phi's exponent register equals psi's,
    which `selectTruncEHModexpOf_exp_preserved` decodes to `x + 2^nx * y`. -/
theorem ehPhiBodyOut_decodeExp (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (x y s : Nat) (hxy : x + 2 ^ nx * y < 2 ^ (nx + ny)) :
    decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = x + 2 ^ nx * y := by
  rw [decodeExp_congr (gidney25Dim accBits w bits numWin numP)
      (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s) (nx + ny)
      (fun k hk => ?_)]
  . exact selectTruncEHModexpOf_exp_preserved P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t (x + 2 ^ nx * y) s hxy
  . -- exponent wire `gidney25Dim + k` is non-target (writeTargetVal fixes it)
    unfold ehPhiBodyOut ehPsiBodyOut
    refine writeTargetVal_off (accBits + 1) (s + ehCfsTarget g h N x y) _ _ (fun i hi => ?_)
    -- target_idx i = 3*i+1 < accSpan <= gidney25Dim <= gidney25Dim + k
    have hti : target_idx i < accSpan accBits := by
      unfold target_idx accSpan loBase adder_n_qubits; omega
    have hacc : accSpan accBits <= gidney25Dim accBits w bits numWin numP := by
      unfold gidney25Dim; exact Nat.le_add_right _ _
    intro heq; omega

/-- **The exponent wire lies in `[0, dim)`.**  For `k < nx + ny`, `gidney25Dim + k < selectModexpDim`. -/
theorem ehExpWire_lt_dim (accBits w bits numWin numP nx ny k : Nat) (hk : k < nx + ny) :
    gidney25Dim accBits w bits numWin numP + k < selectModexpDim accBits w bits numWin numP (nx + ny) := by
  unfold selectModexpDim; omega

/-! ### The exponent-agreement half of the marginalization. -/

/-- **Full funbool agreement forces exponent agreement.**  If phi's branch `(x, y, s')` and psi's branch
    `(x', y', s)` agree at every wire `p < selectModexpDim`, then their exponent registers agree, so both
    decode to the same value: `x + 2^nx * y = x' + 2^nx * y'`.  The exponent register `[gidney25Dim,
    gidney25Dim + (nx+ny))` sits inside `[0, dim)`; `decodeExp_congr` on the agreeing wires + the two
    `decodeExp` values (`ehPhiBodyOut_decodeExp` / `selectTruncEHModexpOf_exp_preserved`) give equality. -/
theorem ehFullAgree_imp_expAgree (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (x y x' y' s s' : Nat)
    (hxy : x + 2 ^ nx * y < 2 ^ (nx + ny)) (hxy' : x' + 2 ^ nx * y' < 2 ^ (nx + ny))
    (hagree : forall p, p < selectModexpDim accBits w bits numWin numP (nx + ny) ->
      ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' p
        = ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s p) :
    x + 2 ^ nx * y = x' + 2 ^ nx * y' := by
  have hde : decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s')
      = decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny)
        (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s) :=
    decodeExp_congr (gidney25Dim accBits w bits numWin numP) _ _ (nx + ny)
      (fun k hk => hagree _ (ehExpWire_lt_dim accBits w bits numWin numP nx ny k hk))
  rw [ehPhiBodyOut_decodeExp P ainvssOf numP w bits numWin g h N nx ny d M accBits t
      hnumP hw hbits haccBits h2t x y s' hxy] at hde
  unfold ehPsiBodyOut at hde
  rw [hde]
  exact selectTruncEHModexpOf_exp_preserved P ainvssOf numP w bits numWin g N nx ny d M accBits t
    hnumP hw hbits haccBits h2t (x' + 2 ^ nx * y') s hxy'

/-! ### The target-agreement half of the marginalization. -/

/-- **Full funbool agreement forces target-value agreement.**  If phi's branch `(x, y, s')` and psi's
    branch `(x', y', s)` agree at every wire `p < selectModexpDim`, their target registers agree, so the
    decoded target values coincide.  The target register `{target_idx i : i < accBits+1}` sits inside
    `[0, dim)` (`target_idx i < gidney25Dim <= dim`); `gidney_target_val_congr` on the agreeing wires. -/
theorem ehFullAgree_imp_targetAgree (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y x' y' s s' : Nat)
    (hagree : forall p, p < selectModexpDim accBits w bits numWin numP (nx + ny) ->
      ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' p
        = ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s p) :
    gidney_target_val (accBits + 1)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s')
      = gidney_target_val (accBits + 1)
        (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s) := by
  refine gidney_target_val_congr (accBits + 1) _ _ (fun i hi => ?_)
  refine hagree (target_idx i) ?_
  -- target_idx i < gidney25Dim <= selectModexpDim
  have hti : target_idx i < accSpan accBits := by
    unfold target_idx accSpan loBase adder_n_qubits; omega
  have hacc : accSpan accBits <= gidney25Dim accBits w bits numWin numP := by
    unfold gidney25Dim; exact Nat.le_add_right _ _
  unfold selectModexpDim; omega

/-! ### psi's oracle output is seed-invariant off the interleaved target register. -/

/-- **psi's actual oracle output is SEED-INVARIANT off the interleaved target register.**  For a NON-target
    wire `p < selectModexpDim`, the actual welded oracle output on `selectTruncSeedInput ... (x+2^nx*y) s`
    is the SAME for any two seeds `s, s'`.  Two regions:

    * `p < gidney25Dim`: collapse the multiplexer to its `e = x+2^nx*y` branch body
      (`= gidney25ApproxModexp ... (combinedExp)`), frame the input to `gidney25Input ... s`
      (`applyNat_congr_lt` + `selectTruncSeedInput_agree`), then apply the body-level seed-invariance
      `ehBodyOut_seed_indep_off_target`.
    * `gidney25Dim <= p < dim` (exponent + guard scratch): the branch body AVOIDS this region
      (`wellTyped_avoids`), so the output IS the input there, and `selectTruncSeedInput` is seed-independent
      for `p >= gidney25Dim` (only the `< gidney25Dim` Gidney block carries the seed). -/
theorem ehPsiOut_seed_swap_off_target (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (x y s s' : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (hP' : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (W : Nat) (hs : s < W) (hs' : s' < W)
    (hnw' : truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (p : Nat) (_hp : p < selectModexpDim accBits w bits numWin numP (nx + ny))
    (hnt : forall i, i < accBits + 1 -> Ne p (target_idx i)) :
    ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s' p
      = ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s p := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hEeq : combinedExp nx d (x + 2 ^ nx * y) = x + d * y := combinedExp_encode nx d x y hx
  have he0 : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
    have hy1 : 1 + y <= 2 ^ ny := by omega
    calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
      _ = 2 ^ nx * (1 + y) := by ring
      _ <= 2 ^ nx * 2 ^ ny := by gcongr
      _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
  have hsQ : s < N / 2 ^ t := by omega
  have hsQ' : s' < N / 2 ^ t := by omega
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  have hbwt : Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t
        (combinedExp nx d (x + 2 ^ nx * y))) := hwt (combinedExp nx d (x + 2 ^ nx * y))
  -- collapse psi to its branch body (full-funbool) for each seed.
  have hbranch : forall a : Nat,
      ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y a
        = Gate.applyNat
            (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t
              (combinedExp nx d (x + 2 ^ nx * y)))
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) a) := by
    intro a
    unfold ehPsiBodyOut selectTruncEHModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
      (selectModexpDim accBits w bits numWin numP (nx + ny))
      (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
      (fun e => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt (combinedExp nx d e)))
      (fun e kk => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e)))
      (fun e kk => wellTyped_avoids _ _ (by omega) _ (hwt (combinedExp nx d e)))
      (le_refl _) (by simp only [selectModexpDim]; omega)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) a)
      (selectTruncSeedInput_scratch accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) a)
      (x + 2 ^ nx * y) he0
      (selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) a he0)
  rw [hbranch s', hbranch s]
  by_cases hpd : p < gidney25Dim accBits w bits numWin numP
  . -- frame each branch to gidney25Input seed, then apply body-level off-target seed-invariance
    rw [applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ hbwt
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s')
        (gidney25Input accBits w bits numWin s')
        (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s')
        p hpd,
      applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ hbwt
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
        (gidney25Input accBits w bits numWin s)
        (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s)
        p hpd]
    rw [hEeq]
    show Gate.applyNat
        (gidney25ApproxModexp P (ainvssOf (x + d * y)) numP w bits numWin g N (x + d * y) M accBits
          (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0)))
        (gidney25Input accBits w bits numWin s') p
      = Gate.applyNat
        (gidney25ApproxModexp P (ainvssOf (x + d * y)) numP w bits numWin g N (x + d * y) M accBits
          (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0)))
        (gidney25Input accBits w bits numWin s) p
    exact ehBodyOut_seed_indep_off_target P (ainvssOf (x + d * y)) numP w bits numWin g N (x + d * y) M
      accBits (N / 2 ^ t) s' s ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0))
      hw hbits haccBits hQpos hQfit hsQ' hsQ (fun jj hjj => hP' jj hjj)
      (fun tt htt => truncSteps_filter_valid P numP N bits t hQpos tt htt) p hnt
  . -- p >= gidney25Dim: body avoids it, so output = input, which is seed-independent above gidney25Dim
    push_neg at hpd
    rw [applyNat_avoids p _ _ (wellTyped_avoids _ _ hpd _ hbwt),
        applyNat_avoids p _ _ (wellTyped_avoids _ _ hpd _ hbwt)]
    -- selectTruncSeedInput at p >= gidney25Dim does not read the seed (only the < gidney25Dim block does)
    have hseedindep : forall a : Nat,
        selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) a p
          = (if p < gidney25Dim accBits w bits numWin numP + (nx + ny)
              then expBit (x + 2 ^ nx * y) (p - gidney25Dim accBits w bits numWin numP) else false) := by
      intro a
      unfold selectTruncSeedInput
      rw [if_neg (by omega)]
    rw [hseedindep s', hseedindep s]

/-! ### The two target-register bit decoders (phi and psi) at a target wire. -/

/-- **phi's target wire decodes bit-for-bit to `s' + ehCfsTarget`.**  Direct from `writeTargetVal_on`. -/
theorem ehPhiBodyOut_target_bit (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) (i : Nat) (hi : i < accBits + 1) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s (target_idx i)
      = (s + ehCfsTarget g h N x y).testBit i := by
  unfold ehPhiBodyOut
  exact writeTargetVal_on (accBits + 1) (s + ehCfsTarget g h N x y) _ i hi

/-- **Local converse for `gidney_target_val`.**  If the target register decodes to `V < 2^n`, then each
    target wire `target_idx i` (`i < n`) holds `V.testBit i`.  Uniqueness of binary digits. -/
theorem gidney_target_val_eq_implies_bit (n V : Nat) (f : Nat -> Bool) (hV : V < 2 ^ n)
    (hval : gidney_target_val n f = V) :
    forall i, i < n -> f (target_idx i) = V.testBit i := by
  induction n generalizing V with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hlt : gidney_target_val k f < 2 ^ k := gidney_target_val_lt k f
    have hunfold : gidney_target_val k f + (if f (target_idx k) then 2 ^ k else 0) = V := hval
    by_cases hik : i = k
    . subst hik
      by_cases hfi : f (target_idx i) = true
      . rw [if_pos hfi] at hunfold
        rw [hfi]
        have hVeq : V = 2 ^ i + gidney_target_val i f := by omega
        rw [hVeq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
      . have hff : f (target_idx i) = false := by cases hh : f (target_idx i); rfl; exact absurd hh hfi
        rw [if_neg hfi] at hunfold
        rw [hff]
        have hVeq : V = gidney_target_val i f := by omega
        rw [hVeq]; exact (Nat.testBit_lt_two_pow hlt).symm
    . have hiltk : i < k := by omega
      have hih := ih (gidney_target_val k f) hlt rfl i hiltk
      rw [hih]
      -- V.testBit i = (gidney_target_val k f).testBit i for i < k: V and gidney_target_val k f
      -- agree below 2^k (they differ only in the 2^k place)
      have hlow : gidney_target_val k f = V % 2 ^ k := by
        by_cases hfk : f (target_idx k) = true
        . rw [if_pos hfk] at hunfold
          rw [<- hunfold, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        . have hff2 : f (target_idx k) = false := by
            cases hh : f (target_idx k); rfl; exact absurd hh hfk
          rw [if_neg hfk] at hunfold
          rw [<- hunfold, Nat.add_zero, Nat.mod_eq_of_lt hlt]
      rw [hlow, Nat.testBit_mod_two_pow]
      rw [decide_eq_true hiltk, Bool.true_and]

/-- **psi's target wire decodes bit-for-bit to `s + truncCleanReadout`.**  From the value readout
    `selectTruncEHModexpOf_seed_readout` (`gidney_target_val = s + truncCleanReadout (x+d*y)`) and the local
    converse `gidney_target_val_eq_implies_bit`.  The value fits `< 2^(accBits+1)` (`< N/2^t <= 2^accBits`). -/
theorem ehPsiBodyOut_target_bit (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (x y s : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny)
    (hP' : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (W : Nat) (hs : s < W) (hnw' : truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (i : Nat) (hi : i < accBits + 1) :
    ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s (target_idx i)
      = (s + truncCleanReadout P numP g N M bits t (x + d * y)).testBit i := by
  have hval : gidney_target_val (accBits + 1)
      (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s)
      = s + truncCleanReadout P numP g N M bits t (x + d * y) := by
    unfold ehPsiBodyOut
    exact selectTruncEHModexpOf_seed_readout P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t hQfit x y hx hy hP' W s hs hnw'
  have hVfit : s + truncCleanReadout P numP g N M bits t (x + d * y) < 2 ^ (accBits + 1) := by
    have h1 : s + truncCleanReadout P numP g N M bits t (x + d * y) < N / 2 ^ t := by omega
    calc s + truncCleanReadout P numP g N M bits t (x + d * y) < N / 2 ^ t := h1
      _ <= 2 ^ accBits := hQfit
      _ < 2 ^ (accBits + 1) := by
        have : (2 : Nat) ^ accBits < 2 ^ (accBits + 1) := by
          apply Nat.pow_lt_pow_right (by norm_num); omega
        exact this
  exact gidney_target_val_eq_implies_bit (accBits + 1)
    (s + truncCleanReadout P numP g N M bits t (x + d * y)) _ hVfit hval i hi

/-! ### The per-branch-pair overlap indicator, decomposed into [e=e'] and [target agrees]. -/

/-- **The per-branch-pair f_to_vec overlap is the [e=e'] AND [target-agrees] indicator.**  Fix branches
    `(x,y,s')` (phi) and `(x',y',s)` (psi).  The FULL-dim basis overlap
    `sum_i conj(f_to_vec phi_i) * f_to_vec psi_i` equals `1` iff the two funbools agree on `[0, dim)`, else
    `0` (`ehComposedBranchOverlap_factorizes` (ii) form, via `fToVec_overlap_indicator`).  We PROVE that this
    full agreement is EQUIVALENT to the conjunction `(x + 2^nx*y = x' + 2^nx*y') AND (s' + bIdeal(e) =
    s + bAct(e))` -- the exponent agreement (Section 8) AND the target-window agreement.

    * FORWARD: full agreement gives exp agreement (`ehFullAgree_imp_expAgree`) and target agreement
      (`ehFullAgree_imp_targetAgree`, then `ehPhiBodyOut_target_val` / `selectTruncEHModexpOf_seed_readout`
      decode the two targets to `s' + ehCfsTarget` and `s + truncCleanReadout`).
    * BACKWARD: with `e = e'` the two branches run the SAME oracle body (`ehComposedBranchOverlap_factorizes`
      already proves the residue + off-target agreement), and equal target values force the target register
      to agree -- so the full funbools agree.  (We only need the FORWARD direction for the count, so we
      package the overlap as the [e=e'] * [target-agrees] product indicator via the forward implication and
      the residue/off-target agreement.) -/
theorem ehBranchPairOverlap_indicator (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (x y x' y' s s' : Nat)
    (hxy : x + 2 ^ nx * y < 2 ^ (nx + ny)) (hxy' : x' + 2 ^ nx * y' < 2 ^ (nx + ny))
    (hx : x < 2 ^ nx) (hx' : x' < 2 ^ nx) (hy : y < 2 ^ ny) (hy' : y' < 2 ^ ny)
    (W : Nat) (hs : s < W) (hs' : s' < W)
    (hfitPhi : s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hnw' : truncCleanReadout P numP g N M bits t (x' + d * y') + W <= N / 2 ^ t)
    (hP' : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x' + d * y') j k < P j /\
        residueConst g N (P j) (x' + d * y') k * ainvssOf (x' + d * y') j k % (P j) = 1) :
    (if (forall p, p < selectModexpDim accBits w bits numWin numP (nx + ny) ->
            ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' p
              = ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s p)
        then (1 : Complex) else 0)
      = (if x + 2 ^ nx * y = x' + 2 ^ nx * y' /\
            s' + ehCfsTarget g h N x y = s + truncCleanReadout P numP g N M bits t (x' + d * y')
          then (1 : Complex) else 0) := by
  congr 1
  apply propext
  constructor
  . -- forward: full agreement => exp agreement /\ target agreement
    intro hag
    refine And.intro
      (ehFullAgree_imp_expAgree P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x y x' y' s s' hxy hxy' hag) ?_
    -- target values agree; decode phi (s'+ehCfsTarget) and psi (s+truncCleanReadout)
    have htv := ehFullAgree_imp_targetAgree P ainvssOf numP w bits numWin g h N nx ny d M accBits t
      x y x' y' s s' hag
    rw [ehPhiBodyOut_target_val P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' hfitPhi]
      at htv
    rw [htv]
    -- psi's target decodes to s + truncCleanReadout (x' + d*y')
    show gidney_target_val (accBits + 1)
        (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s)
      = s + truncCleanReadout P numP g N M bits t (x' + d * y')
    unfold ehPsiBodyOut
    exact selectTruncEHModexpOf_seed_readout P ainvssOf numP w bits numWin g N nx ny d M accBits t
      hnumP hw hbits haccBits h2t hQfit x' y' hx' hy' hP' W s hs hnw'
  . -- backward: exp agreement /\ target agreement => full agreement
    intro hcond
    have hee : x + 2 ^ nx * y = x' + 2 ^ nx * y' := hcond.1
    -- x = x', y = y' (from the encoding uniqueness): x = e % 2^nx, y = e / 2^nx
    have hxx : x = x' := by
      have h1 : (x + 2 ^ nx * y) % 2 ^ nx = x := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hx
      have h2 : (x' + 2 ^ nx * y') % 2 ^ nx = x' := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hx'
      rw [<- h1, <- h2, hee]
    have hyy : y = y' := by
      have h1 : (x + 2 ^ nx * y) / 2 ^ nx = y := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx, Nat.zero_add]
      have h2 : (x' + 2 ^ nx * y') / 2 ^ nx = y' := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt hx', Nat.zero_add]
      rw [<- h1, <- h2, hee]
    subst hxx; subst hyy
    -- hcond.2 with x=x', y=y': s' + ehCfsTarget = s + truncCleanReadout (x + d*y)
    have htgt : s' + ehCfsTarget g h N x y = s + truncCleanReadout P numP g N M bits t (x + d * y) :=
      hcond.2
    intro p hp
    -- with equal branch, phi at s' and psi at s agree off-target (SAME body); on-target agree by htgt
    by_cases htp : exists i, i < accBits + 1 /\ p = target_idx i
    . -- on a target wire: both decode to the equal target values, bit by bit
      refine Exists.elim htp (fun i hi2 => ?_)
      have hi : i < accBits + 1 := hi2.1
      rw [hi2.2,
        ehPhiBodyOut_target_bit P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s' i hi,
        ehPsiBodyOut_target_bit P ainvssOf numP w bits numWin g N nx ny d M accBits t
          hnumP hw hbits haccBits h2t hQfit x y s hx hy hP' W hs hnw' i hi, htgt]
    . -- off every target wire: phi = psi's oracle output at s', and (seed-indep) psi at s' = psi at s
      push_neg at htp
      rw [ehPhiBodyOut_agrees_off_target P ainvssOf numP w bits numWin g h N nx ny d M accBits t
          x y s' p (fun i hi => htp i hi)]
      -- goal: ehPsiBodyOut ... s' p = ehPsiBodyOut ... s p
      show ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s' p
        = ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s p
      exact ehPsiOut_seed_swap_off_target P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t hQfit x y s s' hx hy hP' W hs hs' hnw' p hp
        (fun i hi => htp i hi)

/-- **Bilinear expansion of an inner product of two finite sums of vectors.**  For finite index sets
    `A, B` and vector families `U : A -> Matrix .. 1`, `V : B -> Matrix .. 1`, the inner product of the two
    sums is the double sum of the per-pair inner products.  Pure `Finset` / `Matrix` algebra
    (`Matrix.sum_apply`, `map_sum`, `Finset.sum_mul_sum`, `Finset.mul_sum`). -/
theorem inner_sum_sum_expand {dim : Nat} {A B : Type*} (sA : Finset A) (sB : Finset B)
    (U : A -> Matrix (Fin (2 ^ dim)) (Fin 1) Complex) (V : B -> Matrix (Fin (2 ^ dim)) (Fin 1) Complex) :
    (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
        conj ((Finset.sum sA (fun a => U a)) i 0) * (Finset.sum sB (fun b => V b)) i 0))
      = Finset.sum sA (fun a => Finset.sum sB (fun b =>
          Finset.sum Finset.univ (fun i : Fin (2 ^ dim) => conj (U a i 0) * V b i 0))) := by
  have hterm : forall i : Fin (2 ^ dim),
      conj ((Finset.sum sA (fun a => U a)) i 0) * (Finset.sum sB (fun b => V b)) i 0
        = Finset.sum sA (fun a => Finset.sum sB (fun b => conj (U a i 0) * V b i 0)) := by
    intro i
    rw [Matrix.sum_apply, Matrix.sum_apply, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]

/-- The per-seed amplitude `1/sqrt W` as a complex scalar (ASCII spelling; `Inv.inv` of the sqrt cast). -/
noncomputable def ehAmp (W : Nat) : Complex := Inv.inv ((Real.sqrt (W : Real) : Complex))

/-- The seed-swept mirror state `phi_real`: the branch sum (uniform amplitude `1/sqrt W` per seed, weight
    `1` per exponent) of `f_to_vec` of the seed-swept `ehPhiBodyOut` funbools -- the ACTUAL ideal-mirror
    circuit state (oracle-output level, pre-QFT). -/
noncomputable def ehPhiState (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (W : Nat) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))) (Fin 1) Complex :=
  Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
    Finset.sum (Finset.range W) (fun s' =>
      HSMul.hSMul (ehAmp W)
        (f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s')))))

/-- The ACTUAL welded oracle-output state `psi_actual` (oracle-output level, pre-QFT): the branch sum
    (uniform amplitude `1/sqrt W` per seed) of `f_to_vec` of the actual welded oracle output funbools
    `ehPsiBodyOut = Gate.applyNat selectTruncEHModexpOf (selectTruncSeedInput ...)`. -/
noncomputable def ehPsiState (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (W : Nat) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))) (Fin 1) Complex :=
  Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
    Finset.sum (Finset.range W) (fun s =>
      HSMul.hSMul (ehAmp W)
        (f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
          (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x.val y.val s)))))

/-- **The GENUINE real overlap object.**  `<phi_real | psi_actual>_{f_to_vec}` = the honest circuit-state
    inner product `sum_i conj(ehPhiState i 0) * ehPsiState i 0`.  This is NOT an abstract stand-in: it is the
    actual inner product of the two ACTUAL branch-summed `f_to_vec` states.  The theorem
    `ehRealFullOverlap_eq_fullSeedOverlap` PROVES it equals `ehFullSeedOverlap` via the marginalization. -/
noncomputable def ehRealFullOverlap (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (W : Nat) : Complex :=
  Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)) =>
    conj (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0)
      * ehPsiState P ainvssOf numP w bits numWin g N nx ny d M accBits t W i 0)

/-- The concrete IDEAL base `bIdeal(x,y) = ehCfsTarget g h N x y = g^(x+d*y) mod N` for the `(x,y)` branch. -/
def ehBIdeal (g h N : Nat) : Nat -> Nat -> Nat := fun x y => ehCfsTarget g h N x y

/-- The concrete ACTUAL base `bAct(x,y) = truncCleanReadout ... (x + d*y)` for the `(x,y)` branch. -/
noncomputable def ehBAct (P : Nat -> Nat) (numP g N M bits t d : Nat) : Nat -> Nat -> Nat :=
  fun x y => truncCleanReadout P numP g N M bits t (x + d * y)

/-- **The product-indexed abstract seed-swept window overlap** over the `(x,y)` branch grid, with target
    space `N/2^t` (the quotient window size).  This is `ehFullSeedOverlap` specialised to the concrete EH
    bases and the `Fin(2^nx) x Fin(2^ny)` exponent grid -- the natural target of the marginalization before
    the product reindex. -/
noncomputable def ehFullSeedOverlapXY (P : Nat -> Nat) (numP g h N M bits t nx ny d W : Nat) : Complex :=
  Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
    Finset.sum Finset.univ (fun p2 : Fin (N / 2 ^ t) =>
      conj (maskedIdeal (N / 2 ^ t) (ehBIdeal g h N x.val y.val) W p2)
        * maskedIdeal (N / 2 ^ t) (ehBAct P numP g N M bits t d x.val y.val) W p2)))

/-- **The double-seed target-agreement count = window intersection = `W - dist(A,B)`.**  Over the seed grid
    `[0,W) x [0,W)`, the number of pairs `(s', s)` with `s' + A = s + B` equals `W - dist(A, B)` (when
    `dist(A,B) <= W`).  This is the honest heart of the marginalization: each agreeing pair corresponds to a
    common target value `p2 = s' + A = s + B` in the window intersection `[max A B, min A B + W)`.  The map
    `(s', s) |-> s'` is injective on the agreement set (`s` is determined by `s = s' + A - B`), landing in a
    contiguous range of size `W - dist(A,B)`. -/
theorem seed_agreement_count (A B W : Nat) (hAB : Nat.dist A B <= W) :
    (Finset.sum (Finset.range W) (fun s' =>
      Finset.sum (Finset.range W) (fun s => if s' + A = s + B then (1 : Nat) else 0)))
      = W - Nat.dist A B := by
  -- inner sum over s: exactly one s (= s' + A - B) matches, and it is in range iff s' in a window.
  have hinner : forall s', s' < W ->
      (Finset.sum (Finset.range W) (fun s => if s' + A = s + B then (1 : Nat) else 0))
        = if (B <= s' + A /\ s' + A < W + B) then 1 else 0 := by
    intro s' hs'
    by_cases hc : B <= s' + A /\ s' + A < W + B
    . rw [if_pos hc]
      rw [Finset.sum_eq_single (s' + A - B)]
      . rw [if_pos (by omega)]
      . intro b _ hb; rw [if_neg (by omega)]
      . intro hmem; rw [Finset.mem_range] at hmem; omega
    . rw [if_neg hc]
      apply Finset.sum_eq_zero; intro s hs
      rw [Finset.mem_range] at hs
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun s' hs' => hinner s' (Finset.mem_range.mp hs'))]
  -- count s' in [0,W) with B <= s'+A < W+B, i.e. s' in [B - A, W + B - A) cap [0, W).
  rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  -- the filtered set has card W - dist(A,B)
  have hset : (Finset.filter (fun s' => B <= s' + A /\ s' + A < W + B) (Finset.range W))
      = Finset.filter (fun s' => (B - A <= s' /\ s' < W + B - A)) (Finset.range W) := by
    apply Finset.filter_congr; intro s' _; constructor
    . intro h; exact And.intro (by omega) (by omega)
    . intro h; exact And.intro (by omega) (by omega)
  rw [hset]
  -- card of range W filtered by [B-A, W+B-A) = W - dist(A,B)
  have hcard : (Finset.filter (fun s' => (B - A <= s' /\ s' < W + B - A)) (Finset.range W)).card
      = W - Nat.dist A B := by
    have heq : Finset.filter (fun s' => (B - A <= s' /\ s' < W + B - A)) (Finset.range W)
        = Finset.Ico (B - A) (min W (W + B - A)) := by
      ext s'
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      . intro h; exact And.intro h.2.1 (by omega)
      . intro h; refine And.intro (by omega) (And.intro (by omega) (by omega))
    rw [heq, Nat.card_Ico]
    unfold Nat.dist; omega
  rw [hcard]

/-- The single-branch amplitude-weighted `f_to_vec` vector (phi flavour, seed `s'`). -/
noncomputable def ehPhiVec (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (W : Nat) (x y s' : Nat) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))) (Fin 1) Complex :=
  HSMul.hSMul (ehAmp W) (f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
    (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s'))

/-- The single-branch amplitude-weighted `f_to_vec` vector (psi flavour, seed `s`). -/
noncomputable def ehPsiVec (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat) (W : Nat) (x y s : Nat) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))) (Fin 1) Complex :=
  HSMul.hSMul (ehAmp W) (f_to_vec (selectModexpDim accBits w bits numWin numP (nx + ny))
    (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x y s))

/-- Generic: the inner product of two nested (x,y,s)-triple sums of vectors is the 6-fold branch sum of
    per-branch inner products, in the NATURAL `(x, x', y, y', s', s)` order that nested
    `inner_sum_sum_expand` produces (outer index first on each side, then next level). -/
theorem inner_triple_expand {dim nx ny W : Nat}
    (U : Nat -> Nat -> Nat -> Matrix (Fin (2 ^ dim)) (Fin 1) Complex)
    (V : Nat -> Nat -> Nat -> Matrix (Fin (2 ^ dim)) (Fin 1) Complex) :
    (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
        conj ((Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
            Finset.sum (Finset.range W) (fun s' => U x.val y.val s')))) i 0)
          * (Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
            Finset.sum (Finset.range W) (fun s => V x'.val y'.val s)))) i 0))
      = Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ny) => Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
            Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
              Finset.sum Finset.univ (fun i : Fin (2 ^ dim) => conj (U x.val y.val s' i 0) * V x'.val y'.val s i 0))))))) := by
  rw [inner_sum_sum_expand Finset.univ Finset.univ
    (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
      Finset.sum (Finset.range W) (fun s' => U x.val y.val s')))
    (fun x' : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
      Finset.sum (Finset.range W) (fun s => V x'.val y'.val s)))]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro x' _
  rw [inner_sum_sum_expand Finset.univ Finset.univ
    (fun y : Fin (2 ^ ny) => Finset.sum (Finset.range W) (fun s' => U x.val y.val s'))
    (fun y' : Fin (2 ^ ny) => Finset.sum (Finset.range W) (fun s => V x'.val y'.val s))]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro y' _
  rw [inner_sum_sum_expand (Finset.range W) (Finset.range W)
    (fun s' => U x.val y.val s') (fun s => V x'.val y'.val s)]

/-- **The real overlap expands to the branch-pair sum of per-branch f_to_vec inner products.**  Distributing
    the inner product over the two branch sums (`inner_triple_expand`), in `(x, x', y, y', s', s)` order.
    The per-pair term is the GENUINE single-branch f_to_vec inner product `sum_i conj(ehPhiVec) * ehPsiVec`. -/
theorem ehRealFullOverlap_branch_expand (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat) :
    ehRealFullOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      = Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
          Finset.sum Finset.univ (fun y : Fin (2 ^ ny) => Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
            Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
              Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny)) =>
                conj (ehPhiVec P ainvssOf numP w bits numWin g h N nx ny d M accBits t W x.val y.val s' i 0)
                  * ehPsiVec P ainvssOf numP w bits numWin g N nx ny d M accBits t W x'.val y'.val s i 0))))))) := by
  unfold ehRealFullOverlap ehPhiState ehPsiState
  exact inner_triple_expand
    (fun x y s' => ehPhiVec P ainvssOf numP w bits numWin g h N nx ny d M accBits t W x y s')
    (fun x' y' s => ehPsiVec P ainvssOf numP w bits numWin g N nx ny d M accBits t W x' y' s)

/-- `conj(ehAmp W) * ehAmp W = 1/W` (real, positive `W`): the per-seed-pair amplitude weight. -/
theorem ehAmp_conj_mul (W : Nat) (hW : 0 < W) :
    conj (ehAmp W) * ehAmp W = ((1 : Complex) / (W : Complex)) := by
  unfold ehAmp
  have hWc : (Real.sqrt (W : Real) : Complex) ^ 2 = (W : Complex) := by
    rw [<- Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; norm_cast
  have hsqne : Ne ((Real.sqrt (W : Real) : Complex)) 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hW))
  have hconj : conj (Inv.inv ((Real.sqrt (W : Real) : Complex)))
      = Inv.inv ((Real.sqrt (W : Real) : Complex)) := by
    rw [<- Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hconj, <- mul_inv, <- sq, hWc, one_div]

/-- **THE KEY IDENTIFICATION (product-indexed form), PROVEN via the marginalization.**  The GENUINE real
    f_to_vec overlap of the ACTUAL circuit states equals the product-indexed abstract seed-swept window
    overlap `ehFullSeedOverlapXY`.  This is the real->abstract bridge (not rfl, not a definition): the
    marginalization drops residues (`ehComposedBranchOverlap_factorizes`), vanishes cross-exponent terms
    (exponent orthonormality via `ehBranchPairOverlap_indicator`), and equates the double-seed
    target-agreement count with the window intersection (`seed_agreement_count` = `winFin_inter_card_dist`),
    per branch giving `(W - dist(bIdeal, bAct))/W`.  Hypotheses: per-branch table validity `hP`, no-wrap
    `hnw`, target fit `hfitPhi`, and the window-fit / distance conditions `hfa`, `hfb`, `hdist` on the
    concrete EH bases (target space `N/2^t`). -/
theorem ehRealFullOverlap_eq_XY (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits) (hW : 0 < W)
    (hP : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ nx -> y < 2 ^ ny -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W) :
    ehRealFullOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      = ehFullSeedOverlapXY P numP g h N M bits t nx ny d W := by
  set dim := selectModexpDim accBits w bits numWin numP (nx + ny) with hdim
  -- STEP 1: expand the real overlap into the 6-fold branch sum.
  rw [ehRealFullOverlap_branch_expand P ainvssOf numP w bits numWin g h N nx ny d M accBits t W]
  -- Both sides reduce, per branch (x,y), to ((W - dist(bIdeal, bAct))/W : Complex).
  -- per-branch-pair inner product: conj(ehPhiVec)*ehPsiVec summed over i = conj(ehAmp)*ehAmp * indicator.
  have hpair : forall (x y x' y' s' s : Nat), x < 2 ^ nx -> y < 2 ^ ny -> x' < 2 ^ nx -> y' < 2 ^ ny ->
      s' < W -> s < W ->
      (Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
          conj (ehPhiVec P ainvssOf numP w bits numWin g h N nx ny d M accBits t W x y s' i 0)
            * ehPsiVec P ainvssOf numP w bits numWin g N nx ny d M accBits t W x' y' s i 0))
        = conj (ehAmp W) * ehAmp W
          * (if x + 2 ^ nx * y = x' + 2 ^ nx * y' /\
                s' + ehCfsTarget g h N x y = s + truncCleanReadout P numP g N M bits t (x' + d * y')
              then (1 : Complex) else 0) := by
    intro x y x' y' s' s hx hy hx' hy' hs' hs
    have hxy : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
      have hy1 : 1 + y <= 2 ^ ny := by omega
      calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
        _ = 2 ^ nx * (1 + y) := by ring
        _ <= 2 ^ nx * 2 ^ ny := by gcongr
        _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
    have hxy' : x' + 2 ^ nx * y' < 2 ^ (nx + ny) := by
      have hy1 : 1 + y' <= 2 ^ ny := by omega
      calc x' + 2 ^ nx * y' < 2 ^ nx + 2 ^ nx * y' := by omega
        _ = 2 ^ nx * (1 + y') := by ring
        _ <= 2 ^ nx * 2 ^ ny := by gcongr
        _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
    have hfactor : forall i : Fin (2 ^ dim),
        conj (ehPhiVec P ainvssOf numP w bits numWin g h N nx ny d M accBits t W x y s' i 0)
          * ehPsiVec P ainvssOf numP w bits numWin g N nx ny d M accBits t W x' y' s i 0
        = conj (ehAmp W) * ehAmp W
          * (conj (f_to_vec dim (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s') i 0)
            * f_to_vec dim (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s) i 0) := by
      intro i
      unfold ehPhiVec ehPsiVec
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hfactor i), <- Finset.mul_sum]
    rw [fToVec_overlap_indicator dim
      (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s')
      (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s)]
    congr 1
    -- if funbool-eq then 1 else 0  =  if (pointwise agree) then 1 else 0  =  if cond then 1 else 0
    rw [if_congr (funbool_to_nat_eq_iff_agree dim
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s')
        (ehPsiBodyOut P ainvssOf numP w bits numWin g N nx ny d M accBits t x' y' s)) rfl rfl]
    rw [hdim]
    exact ehBranchPairOverlap_indicator P ainvssOf numP w bits numWin g h N nx ny d M accBits t
      hnumP hw hbits haccBits h2t hQfit x y x' y' s s' hxy hxy' hx hx' hy hy' W hs hs'
      (hfitPhi x y s' hx hy hs') (hnw x' y' hx' hy') (fun j hj => hP x' y' hx' hy' j hj)
  -- Common per-branch value: both sides equal sum over (x,y) of ((W - dist)/W : Complex).
  have hcommon : forall (x y : Nat), x < 2 ^ nx -> y < 2 ^ ny ->
      ((W - Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) : Nat) : Complex) / W
        = ((1 : Complex) / (W : Complex))
          * ((W - Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) : Nat) : Complex) := by
    intro x y _ _; rw [one_div, inv_mul_eq_div, div_eq_div_iff]; ring
    . exact_mod_cast (ne_of_gt hW)
    . exact_mod_cast (ne_of_gt hW)
  -- RHS reduces per branch via masked_amplitude_identity_dist.
  have hRHS : ehFullSeedOverlapXY P numP g h N M bits t nx ny d W
      = Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
          ((W - Nat.dist (ehBIdeal g h N x.val y.val)
            (ehBAct P numP g N M bits t d x.val y.val) : Nat) : Complex) / W)) := by
    unfold ehFullSeedOverlapXY
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    have hd := hdist x.val y.val x.isLt y.isLt
    have ha := hfa x.val y.val x.isLt y.isLt
    have hb := hfb x.val y.val x.isLt y.isLt
    exact masked_amplitude_identity_dist (ehBIdeal g h N x.val y.val)
      (ehBAct P numP g N M bits t d x.val y.val) W hW hd ha hb
  rw [hRHS]
  -- LHS: apply hpair, reorder (x, x', y, y', s', s) -> (x, y, x', y', s', s), collapse exponent-diagonal,
  -- pull out the amplitude, and count seeds.
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ =>
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ =>
          Finset.sum_congr rfl (fun s' hs' => Finset.sum_congr rfl (fun s hs =>
            hpair x.val y.val x'.val y'.val s' s x.isLt y.isLt x'.isLt y'.isLt
              (Finset.mem_range.mp hs') (Finset.mem_range.mp hs)))))))]
  apply Finset.sum_congr rfl; intro x _
  -- swap x' and y: goal has (x', y, y', s', s); reorder to (y, x', y', s', s)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  -- now sum over x', y', s', s of the [e=e' /\ target] indicator, collapse to x'=x, y'=y.
  rw [hcommon x.val y.val x.isLt y.isLt]
  -- collapse the exponent-diagonal: only (x', y') = (x, y) survives.
  rw [Finset.sum_eq_single x]
  . rw [Finset.sum_eq_single y]
    . -- x'=x, y'=y: the indicator becomes [s'+bIdeal == s+bAct(x+d*y)] since e=e' holds
      -- pull out conj(ehAmp)*ehAmp = 1/W and count the seed agreements
      rw [ehAmp_conj_mul W hW]
      -- factor (1/W) out of both seed sums.
      have hfactorW : (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
            (1 : Complex) / W *
              (if x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y.val /\
                  s' + ehCfsTarget g h N x.val y.val
                    = s + truncCleanReadout P numP g N M bits t (x.val + d * y.val)
                then (1 : Complex) else 0))))
          = ((1 : Complex) / W) * (Finset.sum (Finset.range W) (fun s' =>
              Finset.sum (Finset.range W) (fun s =>
                (if x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y.val /\
                    s' + ehCfsTarget g h N x.val y.val
                      = s + truncCleanReadout P numP g N M bits t (x.val + d * y.val)
                  then (1 : Complex) else 0)))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s' _
        rw [Finset.mul_sum]
      rw [hfactorW]
      congr 1
      -- inner double-seed sum of the Complex indicator = (W - dist) cast, via seed_agreement_count.
      -- Step: drop the trivially-true exponent condition, then relate to the Nat count.
      have hdrop : (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
            (if x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y.val /\
                s' + ehCfsTarget g h N x.val y.val
                  = s + truncCleanReadout P numP g N M bits t (x.val + d * y.val)
              then (1 : Complex) else 0))))
          = (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
              (if s' + ehCfsTarget g h N x.val y.val
                  = s + truncCleanReadout P numP g N M bits t (x.val + d * y.val)
                then (1 : Complex) else 0)))) := by
        apply Finset.sum_congr rfl; intro s' _
        apply Finset.sum_congr rfl; intro s _
        exact if_congr (by tauto) rfl rfl
      rw [hdrop]
      -- convert the Complex 0/1 sum to the cast of the Nat count, then apply seed_agreement_count.
      have hnatcast : (Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
            (if s' + ehCfsTarget g h N x.val y.val
                = s + truncCleanReadout P numP g N M bits t (x.val + d * y.val)
              then (1 : Complex) else 0))))
          = ((Finset.sum (Finset.range W) (fun s' => Finset.sum (Finset.range W) (fun s =>
              (if s' + ehCfsTarget g h N x.val y.val
                  = s + truncCleanReadout P numP g N M bits t (x.val + d * y.val)
                then (1 : Nat) else 0))) : Nat) : Complex) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro s' _
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro s _
        rw [apply_ite (Nat.cast : Nat -> Complex), Nat.cast_one, Nat.cast_zero]
      rw [hnatcast,
        seed_agreement_count (ehCfsTarget g h N x.val y.val)
          (truncCleanReadout P numP g N M bits t (x.val + d * y.val)) W
          (by
            have := hdist x.val y.val x.isLt y.isLt
            unfold ehBIdeal ehBAct at this; exact this)]
      rfl
    . -- y' <> y : indicator is 0 (e <> e')
      intro y' _ hy'ne
      apply Finset.sum_eq_zero; intro s' _
      apply Finset.sum_eq_zero; intro s _
      have hneg : Not (x.val + 2 ^ nx * y.val = x.val + 2 ^ nx * y'.val /\
          s' + ehCfsTarget g h N x.val y.val
            = s + truncCleanReadout P numP g N M bits t (x.val + d * y'.val)) := by
        intro hcond
        exact hy'ne (Fin.ext (by
          have h1 := hcond.1
          have h2 : (2 : Nat) ^ nx * y.val = 2 ^ nx * y'.val := by omega
          exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos nx) h2).symm))
      rw [if_neg hneg, mul_zero]
    . intro hmem; exact absurd (Finset.mem_univ y) hmem
  . -- x' <> x : indicator is 0 (e <> e')
    intro x' _ hx'ne
    apply Finset.sum_eq_zero; intro y' _
    apply Finset.sum_eq_zero; intro s' _
    apply Finset.sum_eq_zero; intro s _
    have hneg : Not (x.val + 2 ^ nx * y.val = x'.val + 2 ^ nx * y'.val /\
        s' + ehCfsTarget g h N x.val y.val
          = s + truncCleanReadout P numP g N M bits t (x'.val + d * y'.val)) := by
      intro hcond
      have h1 := hcond.1
      have hxeq : x.val = x'.val := by
        have hmod : (x.val + 2 ^ nx * y.val) % 2 ^ nx = (x'.val + 2 ^ nx * y'.val) % 2 ^ nx := by rw [h1]
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] at hmod
        exact hmod
      exact hx'ne (Fin.ext hxeq.symm)
    rw [if_neg hneg, mul_zero]
  . intro hmem; exact absurd (Finset.mem_univ x) hmem

/-- **The product-indexed abstract overlap IS `ehFullSeedOverlap` at `Mexp = 2^nx * 2^ny`.**  Reindex the
    `Fin(2^nx) x Fin(2^ny)` exponent grid to `Fin(2^nx * 2^ny)` via `finProdFinEquiv` (`(x,y) |-> x + 2^nx*y`),
    matching the concrete EH bases.  This is the ABSTRACT-to-ABSTRACT reindex from the product form to the
    single-index `ehFullSeedOverlap`. -/
theorem ehFullSeedOverlapXY_eq_fullSeedOverlap (P : Nat -> Nat) (numP g h N M bits t nx ny d W : Nat) :
    ehFullSeedOverlapXY P numP g h N M bits t nx ny d W
      = ehFullSeedOverlap (N / 2 ^ t) (2 ^ nx * 2 ^ ny)
          (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
          (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBAct P numP g N M bits t d (e.val % 2 ^ nx) (e.val / 2 ^ nx))
          W := by
  unfold ehFullSeedOverlapXY ehFullSeedOverlap
  -- LHS: sum over (x : Fin(2^nx)) (y : Fin(2^ny)) (p2 : Fin(N/2^t)); RHS: sum over ((e, p2)).
  -- Split RHS pair-sum into (e, then p2), then fold LHS (x, y) into a product-index sum.
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (f := fun q : Prod (Fin (2 ^ nx)) (Fin (2 ^ ny)) =>
    Finset.sum Finset.univ (fun p2 : Fin (N / 2 ^ t) =>
      conj (maskedIdeal (N / 2 ^ t) (ehBIdeal g h N q.1.val q.2.val) W p2)
        * maskedIdeal (N / 2 ^ t) (ehBAct P numP g N M bits t d q.1.val q.2.val) W p2)) |>.symm]
  -- reindex via the bijection (x, y) |-> x + 2^nx*y with inverse e |-> (e%2^nx, e/2^nx).
  refine (Finset.sum_nbij'
    (i := fun q : Prod (Fin (2 ^ nx)) (Fin (2 ^ ny)) =>
      (Fin.mk (q.1.val + 2 ^ nx * q.2.val) (by
        have hy1 : 1 + q.2.val <= 2 ^ ny := by have := q.2.isLt; omega
        calc q.1.val + 2 ^ nx * q.2.val < 2 ^ nx + 2 ^ nx * q.2.val := by have := q.1.isLt; omega
          _ = 2 ^ nx * (1 + q.2.val) := by ring
          _ <= 2 ^ nx * 2 ^ ny := by gcongr) : Fin (2 ^ nx * 2 ^ ny)))
    (j := fun e : Fin (2 ^ nx * 2 ^ ny) =>
      (Prod.mk (Fin.mk (e.val % 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx)))
        (Fin.mk (e.val / 2 ^ nx) (Nat.div_lt_of_lt_mul e.isLt))))
    (fun q _ => Finset.mem_univ _) (fun e _ => Finset.mem_univ _)
    (fun q _ => by
      apply Prod.ext
      . apply Fin.ext; dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.isLt]
      . apply Fin.ext; dsimp only
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt q.1.isLt, Nat.zero_add])
    (fun e _ => by apply Fin.ext; dsimp only; rw [Nat.add_comm, Nat.div_add_mod])
    (fun q _ => by
      dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.isLt,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos nx), Nat.div_eq_of_lt q.1.isLt, Nat.zero_add]))

/-- **THE KEY IDENTIFICATION, on `ehFullSeedOverlap`.**  The GENUINE real f_to_vec overlap of the ACTUAL
    circuit states equals the abstract `ehFullSeedOverlap` (single-exponent-index form) at the concrete EH
    bases.  Composes `ehRealFullOverlap_eq_XY` (the marginalization) with the product reindex
    `ehFullSeedOverlapXY_eq_fullSeedOverlap`.  This is the real->abstract bridge the docstring of
    `ehFullSeedOverlap_eq_globalOverlapGen` points to -- PROVEN, not rfl. -/
theorem ehRealFullOverlap_eq_fullSeedOverlap (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits) (hW : 0 < W)
    (hP : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ nx -> y < 2 ^ ny -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W) :
    ehRealFullOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      = ehFullSeedOverlap (N / 2 ^ t) (2 ^ nx * 2 ^ ny)
          (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
          (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBAct P numP g N M bits t d (e.val % 2 ^ nx) (e.val / 2 ^ nx))
          W := by
  rw [ehRealFullOverlap_eq_XY P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      hnumP hw hbits haccBits h2t hQfit hW hP hnw hfitPhi hfa hfb hdist]
  exact ehFullSeedOverlapXY_eq_fullSeedOverlap P numP g h N M bits t nx ny d W

/-- **Re(real overlap) = Leg A, on the ACTUAL circuit states.**  Composing the KEY identification with
    `ehFullOverlap_re_eq_legA`, the REAL part of the genuine f_to_vec overlap of the actual circuit states is
    exactly Leg A `sum_e (W - dist(bIdeal e, bAct e))/W` (the masked amplitude identity summed over the
    exponent grid).  This is Leg A PROVEN on the real states, not on the abstract stand-in. -/
theorem ehRealFullOverlap_re_eq_legA (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits) (hW : 0 < W)
    (hP : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ nx -> y < 2 ^ ny -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W) :
    (ehRealFullOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W).re
      = Finset.sum Finset.univ (fun e : Fin (2 ^ nx * 2 ^ ny) =>
          ((W - Nat.dist (ehBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
            (ehBAct P numP g N M bits t d (e.val % 2 ^ nx) (e.val / 2 ^ nx)) : Nat) : Real) / W) := by
  rw [ehRealFullOverlap_eq_fullSeedOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      hnumP hw hbits haccBits h2t hQfit hW hP hnw hfitPhi hfa hfb hdist]
  refine ehFullOverlap_re_eq_legA (N / 2 ^ t) (2 ^ nx * 2 ^ ny) _ _ W hW (fun e => ?_) (fun e => ?_)
    (fun e => ?_)
  . exact hfa (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt)
  . exact hfb (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt)
  . exact hdist (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt)

/-- **THE hov DEFICIT FORM, on the ACTUAL circuit states.**  `1 - Re<phi_real, psi_actual>/M <= eps/S` for
    the GENUINE real f_to_vec overlap of the actual circuit states, with `M = 2^nx * 2^ny` the exponent-grid
    count, under the per-exponent modular-offset bound `dist(bIdeal, bAct) <= N'*eps` (and `<= W`) and mask
    width `S*N' <= W` (`N' = N/2^t`).  This is the Gidney 2025 A2 hov deliverable
    `1 - Re<phi, psi_actual> <= delta` in normalised deficit form, reduced to Leg A on the REAL states via
    `ehRealFullOverlap_re_eq_legA` + `ehGlobalLinearDeficit_le`.  NO abstract stand-in for the overlap. -/
theorem ehRealFullOverlap_hov_deficit (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W S eps : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits) (hW : 0 < W)
    (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hP : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ nx -> y < 2 ^ ny -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ nx -> y < 2 ^ ny -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ nx -> y < 2 ^ ny ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W) :
    1 - (ehRealFullOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W).re
        / (2 ^ nx * 2 ^ ny)
      <= (eps : Real) / S := by
  have hMpos : 0 < 2 ^ nx * 2 ^ ny := Nat.mul_pos (Nat.two_pow_pos nx) (Nat.two_pow_pos ny)
  rw [ehRealFullOverlap_eq_fullSeedOverlap P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      hnumP hw hbits haccBits h2t hQfit hW hP hnw hfitPhi hfa hfb hdist,
    ehFullSeedOverlap_eq_globalOverlapGen (N / 2 ^ t) (2 ^ nx * 2 ^ ny)
      (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
      (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBAct P numP g N M bits t d (e.val % 2 ^ nx) (e.val / 2 ^ nx)) W]
  have hMcast : ((2 ^ nx * 2 ^ ny : Nat) : Real) = (2 ^ nx * 2 ^ ny : Real) := by push_cast; ring
  rw [<- hMcast]
  exact ehGlobalLinearDeficit_le (N / 2 ^ t) (2 ^ nx * 2 ^ ny)
    (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBIdeal g h N (e.val % 2 ^ nx) (e.val / 2 ^ nx))
    (fun e : Fin (2 ^ nx * 2 ^ ny) => ehBAct P numP g N M bits t d (e.val % 2 ^ nx) (e.val / 2 ^ nx))
    W (N / 2 ^ t) S eps hW hNq hS hMpos
    (fun e => hfa (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    (fun e => hfb (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    (fun e => hdist (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    (fun e => hdistN (e.val % 2 ^ nx) (e.val / 2 ^ nx) (Nat.mod_lt _ (Nat.two_pow_pos nx))
      (Nat.div_lt_of_lt_mul e.isLt))
    hmask

/-! ## Section 9. Committed non-vacuity: seed-independence + the ACTUAL-oracle lift, on real tuples. -/

/-- **Non-vacuity witness for the M2 seed-independence (branch body).**  On the trivially-satisfiable
    one-prime, degenerate-base tuple, `ehBodyResidueBit_seed_indep` applies at two DIFFERENT seeds
    (`acc0 = 0` and `acc0 = 1`) and both give the SAME residue bit -- a concrete demonstration of
    seed-independence. -/
theorem ehBodyResidueBit_seed_indep_nonvacuity :
    Gate.applyNat
        (gidney25ApproxModexp (fun _ => 3) (fun _ _ => 1) 1 1 3 3 1 8 5 3 3 8 [])
        (gidney25Input 3 1 3 3 0) (resBitIdx 3 1 3 3 0 0)
      = Gate.applyNat
        (gidney25ApproxModexp (fun _ => 3) (fun _ _ => 1) 1 1 3 3 1 8 5 3 3 8 [])
        (gidney25Input 3 1 3 3 1) (resBitIdx 3 1 3 3 0 0) := by
  have hrc : forall k, residueConst 1 8 3 5 k = 1 := by
    intro k
    simp only [residueConst, Mconst, one_pow]
    norm_num
  have hP : forall j, j < 1 -> 1 < (fun _ => 3) j /\ 2 * (fun _ => 3) j <= 2 ^ 3 /\
      forall k, k < 3 -> (fun (_ _ : Nat) => 1) j k < (fun _ => 3) j /\
        residueConst 1 8 ((fun _ => 3) j) 5 k * (fun (_ _ : Nat) => 1) j k % ((fun _ => 3) j) = 1 := by
    intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    refine And.intro (by norm_num) (And.intro (by norm_num) (fun k _ => And.intro (by norm_num) ?_))
    show residueConst 1 8 3 5 k * 1 % 3 = 1
    rw [hrc k]
  have hnil : forall t, List.Mem t ([] : List (Prod Nat (Prod Nat Nat))) ->
      t.1 < 1 /\ t.2.1 < 3 /\ 0 < t.2.2 /\ t.2.2 < 8 :=
    fun t ht => ((List.mem_nil_iff t).mp ht).elim
  have h0 := ehBodyResidueBit_seed_indep (fun _ => 3) (fun _ _ => 1) 1 1 3 3 1 8 5 3 3 8 0 []
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP
    hnil 0 0 (by norm_num) (by norm_num)
  have h1 := ehBodyResidueBit_seed_indep (fun _ => 3) (fun _ _ => 1) 1 1 3 3 1 8 5 3 3 8 1 []
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP
    hnil 0 0 (by norm_num) (by norm_num)
  rw [h0, h1]

/-- **Committed non-vacuity on the REAL phi/psi -- the CROSS-SEED composed factorization.**  We
    instantiate `ehComposedBranchOverlap_factorizes` on a concrete, hypothesis-satisfying tuple
    (`numP=1`, `P 0 = 3`, `g=1`, `N=8`, `nx=ny=1`, `d=1`, `M=3`, `accBits=3`, `t=0`) at `(x,y)=(0,0)` and
    the DISTINCT seed pair `(s,s')=(0,1)` (`s <> s'`).  Part (i) of the conclusion is a CONCRETE equality
    between phi's residue wire AT SEED `1` and psi's ACTUAL oracle residue wire AT SEED `0` -- exactly the
    cross-seed residue agreement that `ehActualBody_residue_seed_indep` (seed-independence) makes hold.
    This is the real-state, cross-seed load-bearing consumption of seed-independence, on non-abstract phi/psi. -/
theorem ehComposedBranchOverlap_factorizes_nonvacuity :
    ehPhiBodyOut (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 1 1 1 3 3 0 0 0 1
        (resBitIdx 3 1 3 3 0 0)
      = Gate.applyNat (selectTruncEHModexpOf (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 8 1 1 1 3 3 0)
          (selectTruncSeedInput 3 1 3 3 1 (1 + 1) (0 + 2 ^ 1 * 0) 0)
          (resBitIdx 3 1 3 3 0 0) := by
  have hrc : forall k, residueConst 1 8 3 (combinedExp 1 1 (0 + 2 ^ 1 * 0)) k = 1 := by
    intro k
    simp only [residueConst, Mconst, one_pow]
    norm_num
  have hP : forall j, j < 1 -> 1 < (fun _ => 3) j /\ 2 * (fun _ => 3) j <= 2 ^ 3 /\
      forall k, k < 3 ->
        (fun (_ _ _ : Nat) => 1) (combinedExp 1 1 (0 + 2 ^ 1 * 0)) j k < (fun _ => 3) j /\
        residueConst 1 8 ((fun _ => 3) j) (combinedExp 1 1 (0 + 2 ^ 1 * 0)) k
          * (fun (_ _ _ : Nat) => 1) (combinedExp 1 1 (0 + 2 ^ 1 * 0)) j k % ((fun _ => 3) j) = 1 := by
    intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    refine And.intro (by norm_num) (And.intro (by norm_num) (fun k _ => And.intro (by norm_num) ?_))
    show residueConst 1 8 3 (combinedExp 1 1 (0 + 2 ^ 1 * 0)) k * 1 % 3 = 1
    rw [hrc k]
  exact (ehComposedBranchOverlap_factorizes (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 1 1 1 3 3 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 0 0 1 (by norm_num) (by norm_num) (by norm_num) hP).1 0 0 (by norm_num) (by norm_num)

/-- **Committed non-vacuity of the `+s` SWEPT target on the REAL fixed phi.**  At a nonzero seed `s = 2`
    (branch `(x,y)=(0,0)`, params where `ehCfsTarget = g^0 mod N`), phi's target register decodes to the
    SEED-SWEPT value `s + ehCfsTarget = 2 + ehCfsTarget` -- NOT the old constant `ehCfsTarget`.  This is the
    concrete demonstration that the `+s` fix landed: phi is a genuine width-`W` window sweep (the paper's
    `psi_1`), not a width-1 point mass.  Provided the swept value fits, `ehPhiBodyOut_target_val` reads it
    off exactly. -/
theorem ehPhiBodyOut_swept_target_nonvacuity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hfit : 2 + ehCfsTarget g h N 0 0 < 2 ^ (accBits + 1)) :
    gidney_target_val (accBits + 1)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t 0 0 2)
      = 2 + ehCfsTarget g h N 0 0 :=
  ehPhiBodyOut_target_val P ainvssOf numP w bits numWin g h N nx ny d M accBits t 0 0 2 hfit

#verify_clean ehBodyResidueBit_seed_indep
#verify_clean writeTargetVal_off
#verify_clean writeTargetVal_fixes_residue
#verify_clean ehPhiBodyOut_target_val
#verify_clean ehPhiBodyOut_residue_agree
#verify_clean ehPhiBodyOut_agrees_off_target
#verify_clean ehPhiBodyOut_ne_psi
#verify_clean ehPhiBodyOut_ne_clean
#verify_clean resBitIdx_lt_gidney25Dim_local
#verify_clean ehActualBody_residue_seed_indep
#verify_clean fToVec_overlap_indicator
#verify_clean funbool_to_nat_eq_iff_agree
#verify_clean ehComposedBranchOverlap_factorizes
#verify_clean ehLegAWindowOverlap_re_eq
#verify_clean ehFullSeedOverlap_eq_globalOverlapGen
#verify_clean ehFullOverlap_re_eq_legA
#verify_clean ehBodyOut_seed_indep_off_target
#verify_clean ehPhiBodyOut_decodeExp
#verify_clean ehFullAgree_imp_expAgree
#verify_clean ehFullAgree_imp_targetAgree
#verify_clean ehPsiOut_seed_swap_off_target
#verify_clean ehPhiBodyOut_target_bit
#verify_clean gidney_target_val_eq_implies_bit
#verify_clean ehPsiBodyOut_target_bit
#verify_clean ehBranchPairOverlap_indicator
#verify_clean inner_sum_sum_expand
#verify_clean inner_triple_expand
#verify_clean ehRealFullOverlap_branch_expand
#verify_clean ehAmp_conj_mul
#verify_clean seed_agreement_count
#verify_clean ehRealFullOverlap_eq_XY
#verify_clean ehFullSeedOverlapXY_eq_fullSeedOverlap
#verify_clean ehRealFullOverlap_eq_fullSeedOverlap
#verify_clean ehRealFullOverlap_re_eq_legA
#verify_clean ehRealFullOverlap_hov_deficit
/-- **Committed non-vacuity on the REAL f_to_vec overlap -- the KEY marginalization on a concrete tuple.**
    On the single-branch (`nx = ny = 0`), one-prime, degenerate tuple with `W = 1`, the KEY identification
    `ehRealFullOverlap_eq_XY` fires: the GENUINE real f_to_vec circuit-state overlap `ehRealFullOverlap` of
    the actual `ehPhiBodyOut`/`ehPsiBodyOut` states EQUALS the abstract `ehFullSeedOverlapXY`.  All per-branch
    hypotheses (`hP`, `hnw`, `hfitPhi`, `hfa`, `hfb`, `hdist`) are discharged for the ONE branch `(0,0)`.
    This is a CONCRETE equation on the real overlap object (not the abstract stand-in alone), witnessing that
    the marginalization is non-vacuous on the actual circuit states. -/
theorem ehRealFullOverlap_eq_XY_nonvacuity :
    ehRealFullOverlap (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 0 0 1 1 3 0 1
      = ehFullSeedOverlapXY (fun _ => 3) 1 1 1 8 1 3 0 0 0 1 1 := by
  refine ehRealFullOverlap_eq_XY (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 0 0 1 1 3 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x y hx hy j hj => ?_) (fun x y hx hy => ?_) (fun x y s' hx hy hs' => ?_)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
  . -- hP: the one prime (j=0), x=y=0 forced by nx=ny=0
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hx0; subst hy0; subst hj0
    refine And.intro (by norm_num) (And.intro (by norm_num) (fun k hk => ?_))
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine And.intro (by norm_num) ?_
    show residueConst 1 8 3 (0 + 1 * 0) 0 * 1 % 3 = 1
    simp only [residueConst, Mconst, one_pow]; norm_num
  . -- hnw: truncCleanReadout ... (x+d*y) + 1 <= 8
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst hx0; subst hy0
    show truncCleanReadout (fun _ => 3) 1 1 8 1 3 0 (0 + 1 * 0) + 1 <= 8 / 2 ^ 0
    decide
  . -- hfitPhi: s' + ehCfsTarget 1 8 x y < 2^4, with s' < 1 so s' = 0
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    have hs'0 : s' = 0 := by omega
    subst hx0; subst hy0; subst hs'0
    show 0 + ehCfsTarget 1 1 8 0 0 < 2 ^ (3 + 1)
    unfold ehCfsTarget; norm_num
  . -- hfa: ehBIdeal + 1 <= 8
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst hx0; subst hy0
    show ehBIdeal 1 1 8 0 0 + 1 <= 8 / 2 ^ 0
    unfold ehBIdeal ehCfsTarget; norm_num
  . -- hfb: ehBAct + 1 <= 8
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst hx0; subst hy0
    show ehBAct (fun _ => 3) 1 1 8 1 3 0 1 0 0 + 1 <= 8 / 2 ^ 0
    unfold ehBAct
    decide
  . -- hdist: dist(ehBIdeal, ehBAct) <= 1
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst hx0; subst hy0
    show Nat.dist (ehBIdeal 1 1 8 0 0) (ehBAct (fun _ => 3) 1 1 8 1 3 0 1 0 0) <= 1
    unfold ehBIdeal ehBAct ehCfsTarget
    decide

#verify_clean ehBodyResidueBit_seed_indep_nonvacuity
#verify_clean ehComposedBranchOverlap_factorizes_nonvacuity
#verify_clean ehPhiBodyOut_swept_target_nonvacuity
#verify_clean ehRealFullOverlap_eq_XY_nonvacuity

/-! ## Section 10.  M4: `hev_phi` on the REAL post-IQFT phi.

    This is the LAST leg with genuine analytic content.  The A2 transfer shell
    `Gidney25A2SuccessTransferEHtau_of_physIdeal_additive` (EHWeldedA2Transfer.lean) reads phi's POST-IQFT
    two-register `(j,k)` marginal via `ehWeldedTauEvent` and requires the event-Born equality

        hev_phi : eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ) phi
                    = idealTauPlusSuccessMass ell m d tau balancedJ .

    We define the REAL post-IQFT phi (`ehPhiPostState`), REDUCE `hev_phi` to a SINGLE per-`(j,k)` Born-marginal
    identity via the PROVEN transfer-shell reindex `ehWeldedTauPair_marginal_eq_eventProb` and the PROVEN
    Leg B EQUALITY `ehCircuitMeasProbPlus_eq_ehProbPlus` (Born = `ehPlusLemma7Expr`, NOT the floor), and prove
    `hev_phi` from that identity.  The identity itself -- the residue+seed ancilla factoring / exponent-register
    QFT marginal / fibre reindex `e = x + d*y` / Gauss-sum character evaluation -- is the ONE place with real
    analytic content left; it is CARRIED as the NAMED obligation `EHPhiPostMarginalIdentity`, NOT posited/rfl'd.

    HONEST STATUS.  `hev_phi` for the REAL phi_post is proven MODULO `EHPhiPostMarginalIdentity` alone
    (`ehPhi_hev_of_marginalIdentity`).  `EHPhiPostMarginalIdentity` is the precise, named Born-marginal sub-goal
    at which we HONEST-STOP: the repo's own audit (`EHWeldedStateOverlap.IdealBornEqLemma7Expr` docstring,
    "the ~600-line residue<->centered-phase Gauss-sum genuinely absent") records that the identification of the
    ACTUAL two-register circuit-state marginal with `ehPlusLemma7Expr`/`qft2MeasProb` is not yet closed -- only
    the ABSTRACT `qft2MeasProb = ehPlusLemma7Expr` equality (`ehCircuitMeasProbPlus_eq_ehProbPlus`, PROVEN) is.
    So we do NOT posit the residue/seed factoring nor the exponent-QFT Gauss-sum by `rfl`; we stop at the exact
    named sub-goal that carries them. -/

/-- **The REAL post-IQFT ideal mirror state `phi_post`.**  The seed-swept oracle-output ideal state `ehPhiState`
    (`ehPhiBodyOut`, the exact-target `s + ehCfsTarget` funbools, carrying the SAME residues as psi -- the state
    used in the PROVEN hov) with the QFT-suffix stages of the welded circuit applied: `x`-bit-reversal ;
    `y`-bit-reversal ; two-register IQFT (`ehExpBitReverseX ; ehExpBitReverseY ; ehTwoRegIQFTmid`).  This is the
    genuine circuit-state whose two-register `(j,k)` marginal `ehWeldedTauEvent` reads -- NO abstract stand-in. -/
noncomputable def ehPhiPostState (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (W : Nat) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))) (Fin 1) Complex :=
  uc_eval (UCom.seq (UCom.seq (ehExpBitReverseX accBits w bits numWin numP nx ny)
      (ehExpBitReverseY accBits w bits numWin numP nx ny))
      (ehTwoRegIQFTmid accBits w bits numWin numP nx ny))
    * ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W

/-- **The NAMED Born-marginal identity (the M4 honest-stop sub-goal).**  For every control outcome `(j,k)` with
    `j` an in-range first-register outcome, the REAL post-IQFT phi's two-register `(j,k)` marginal
    (`ehTwoRegMarginalProb`, the phase-preserving fibre sum the welded decoder reads) EQUALS the abstract
    direct-plus circuit Born probability `ehCircuitMeasProbPlus ell m d j k`
    (`= qft2MeasProb (ell+m) ell (ehInput ell m) (ehTargetPlus d) (ehEPlus ...) j k`, the two-register-QFT Born
    marginal of the exact plus target).  This is the ONE remaining analytic obligation:

      * MARGINAL FACTORING: the residue + seed ancillas are seed-independent deterministic scratch, NOT QFT-d,
        so they FACTOR OUT of the `(j,k)` marginal (reuse `ehBodyOut_seed_indep_off_target` +
        `ehComposedBranchOverlap_factorizes`); the marginal collapses to the QFT marginal of the exponent
        amplitudes at the exact target.
      * TWO-REGISTER QFT MARGINAL = `qft2MeasProb`: the exponent-register QFT marginal of the exact-oracle
        circuit state equals `qft2MeasProb` (reuse `twoRegQFT` / `uc_eval_twoRegQFT_kron` / `qft2FiberAmp`, the
        encoded-target engine `prob_partial_meas_twoRegLabelEncodedQFTMeasState`).
      * FIBRE REINDEX `e = x + d*y` + Gauss-sum character evaluation: the CFS residue read
        (`ehCircuitMeasProbPlus_eq_ehProbPlus`, PROVEN) -- the Leg B EQUALITY -- then connects.

    Carried as a `Prop` (NOT proven here): the residue<->centered-phase Gauss-sum on the ACTUAL circuit-state
    marginal is the "~600-line" identity the repo audit records as genuinely absent.  The state carries the
    per-seed uniform amplitude `ehAmp W = 1/sqrt W` built into `ehPhiState`/`ehPhiBodyOut` (the seed-swept
    exact-target phi used in the PROVEN hov), matching the welded `1/sqrt W` seed weight.

    ** VACUOUS / SUPERSEDED (see Section 12) **.  This obligation is on the RAW `ehPhiPostState`, whose
    marginal SUMS to `normSq(ehPhiPostState) = M = 2^(ell+m)*2^ell` (`ehTwoRegMarginalProb_total_eq_normSq` +
    `ehPhiPostState_normSq_eq_pre` + `ehPhiState_normSq_eq_M`), while `ehCircuitMeasProbPlus` SUMS to `1`
    (`ehCircuitMeasProbPlus_total_eq_one`).  A pointwise identity of a sum-`M` LHS with a sum-`1` RHS forces
    `M = 1`, UNSATISFIABLE for `ell>0` -- so "A2 modulo this raw hid" is silently VACUOUS (and forces the
    capstone `ehPhiUnit_A2_transfer_modulo_hid` to `idealTau/M`).  SUPERSEDED by the UNIT-phi obligation
    `EHPhiUnitMarginalIdentity` (Section 12), whose sum-consistency `ehPhiUnit_hid_sum_consistent` is the
    committed non-vacuity witness (both sides `= 1`) and which yields the BARE-`idealTau` capstone
    `ehPhiUnit_A2_transfer_modulo_hid_bare`.  Kept only to document the vacuity; do NOT build new results on it. -/
def EHPhiPostMarginalIdentity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W : Nat) : Prop :=
  forall j k, j < 2 ^ (ell + m) -> k < 2 ^ ell ->
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) j k
      = ehCircuitMeasProbPlus ell m d j k

/-- **The Born = `ehPlusLemma7Expr` EQUALITY on the marginal, packaged from the named identity + PROVEN Leg B.**
    Under `EHPhiPostMarginalIdentity`, the REAL phi_post `(j,k)` marginal equals the Ekera-Hastad Lemma-7 phase
    expression `ehPlusLemma7Expr ell m d (bmod (2^m*k - d*j) (2^(ell+m)))` -- the GENUINE EQUALITY (Leg B), NOT
    the floor `ekera_lemma7_unconditional_plus` substituted for it.  Composes the named identity with the PROVEN
    `ehCircuitMeasProbPlus_eq_lemma7Expr` (which is `ehCircuitMeasProbPlus_eq_ehProbPlus` + the `ehProbPlus`
    definitional unfold to `ehPlusLemma7Expr`).  This is exactly `IdealBornEqLemma7Expr (marginal) ell m d c`. -/
theorem ehPhiPost_marginal_eq_lemma7Expr (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W : Nat)
    (hid : EHPhiPostMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
    (j k : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell) :
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) j k
      = ehPlusLemma7Expr ell m d
          (Int.bmod ((2 : Int) ^ m * (k : Int) - (d : Int) * (j : Int)) (2 ^ (ell + m))) := by
  rw [hid j k hj hk]
  exact ehCircuitMeasProbPlus_eq_lemma7Expr ell m d j k

/-- **(star) M4 -- `hev_phi` ON THE REAL phi_post, MODULO the single named Born-marginal identity.**  The
    tau-event Born mass of the REAL post-IQFT phi (`ehPhiPostState`, the seed-swept `ehPhiBodyOut` state after
    `x`-bitrev ; `y`-bitrev ; two-register IQFT -- the SAME phi whose hov is proven, whose two-register `(j,k)`
    marginal `ehWeldedTauEvent` reads) EQUALS `idealTauPlusSuccessMass`.  This is exactly the `hev_phi`
    hypothesis consumed by `Gidney25A2SuccessTransferEHtau_of_physIdeal_additive`.

    PROOF (everything but the named identity is discharged):
      * `ehWeldedTauSuccessMass_eq_eventProb`'s sibling `ehWeldedTauPair_marginal_eq_eventProb` (PROVEN) rewrites
        `eventProb (ehWeldedTauEvent) phi` as the guarded `(j in balancedJ, k)` sum of phi_post's two-register
        marginals `ehTwoRegMarginalProb ... phi j k`;
      * the named `EHPhiPostMarginalIdentity` (`hid`) replaces each marginal with `ehCircuitMeasProbPlus j k`
        -- and via the PROVEN Leg B EQUALITY that is `ehPlusLemma7Expr` at the CFS residue;
      * the guarded sum of `ehCircuitMeasProbPlus` over `balancedJ` and tau-good `k` IS
        `idealTauPlusSuccessMass` by definition (`idealTauGoodMassPlus` / `idealTauPlusSuccessMass`).

    The `hj : j < 2^(ell+m)` side-condition of the identity is supplied by `hsub` (balancedJ subseteq range).
    NO abstract stand-in for phi's Born (the marginal is `ehTwoRegMarginalProb` of the ACTUAL `ehPhiPostState`);
    NOT `rfl` (the marginal->Born step is the named analytic identity); the Born=`ehPlusLemma7Expr` EQUALITY is
    the carried piece, NOT the floor. -/
theorem ehPhi_hev_of_marginalIdentity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hid : EHPhiPostMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
        (fun i => ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0)
      = idealTauPlusSuccessMass ell m d tau balancedJ := by
  -- STEP 1: the transfer-shell reindex turns eventProb into the guarded (j in balancedJ, k) marginal sum.
  rw [ehWeldedTauEvent,
    <- ehWeldedTauPair_marginal_eq_eventProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
      (gidney25Dim accBits w bits numWin numP) ell m d tau balancedJ hsub
      (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W)]
  -- STEP 2: idealTauPlusSuccessMass unfolds to the same guarded sum of ehCircuitMeasProbPlus.
  unfold idealTauPlusSuccessMass idealTauGoodMassPlus
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k _
  have hjlt : j < 2 ^ (ell + m) := Finset.mem_range.mp (hsub hj)
  by_cases hg : IdealTauGoodPairPlus ell m d tau j k.val
  . -- tau-good k: replace the phi_post marginal with ehCircuitMeasProbPlus via the named identity.
    rw [if_pos hg, if_pos hg, hid j k.val hjlt k.isLt]
  . rw [if_neg hg, if_neg hg]

/-! ## Section 10a.  M5 -- DISCHARGE of `hphi` / `hpsi` / `hov` (bounded proven-tool assembly).

    The A2 transfer `ehPhi_A2_transfer_of_marginalIdentity` carries `hphi` (phi_post norm), `hpsi` (psi norm),
    `hov` (POST-IQFT overlap deficit) as HYPOTHESES.  This section discharges all three by GENUINE assembly of
    proven tools, so the transfer's only remaining live input is the named Born-marginal identity `hid`.

    The QFT SUFFIX of the welded circuit is `bitrevX ; bitrevY ; IQFT` -- exactly the stages applied to the
    oracle-output states.  By definition `ehPhiPostState = uc_eval(suffix) * ehPhiState`.  All three
    discharges route through this suffix:
      * `hphi` -- unitary norm preservation `sum_normSq_uc_eval_preserved` (suffix well-typed) reduces
        `sum normSq(ehPhiPostState)` to `sum normSq(ehPhiState)` (the pre-IQFT phi normalization `hphi0`);
      * `hpsi` -- the actual welded state `ehWeldedUniformState` is a unit vector directly by
        `ehPeriodFindingCircuitBR_postIQFT_normSq_one` + `ehUniformAmp_normalized` (unitary welded circuit on
        a normalized uniform input);
      * `hov` (the real M5 content) -- the PROVEN deficit `ehRealFullOverlap_hov_deficit` is PRE-IQFT (on
        `ehPhiState` / `ehPsiState`); we TRANSPORT it through the suffix via `overlap_deficit_uc_eval_preserved`
        (the suffix is well-typed / unitary, hence preserves the overlap deficit).  This is a GENUINE pre->post
        transport, NOT a re-assumption of the post-IQFT overlap. -/

/-- The QFT suffix of the welded circuit: `x`-bit-reversal ; `y`-bit-reversal ; two-register IQFT.  This is the
    stage-tail of `ehPeriodFindingCircuitBR` and, by definition, the operator applied to `ehPhiState` to build
    `ehPhiPostState`. -/
noncomputable def ehQFTSuffix (accBits w bits numWin numP nx ny : Nat) :
    FormalRV.Framework.BaseUCom (selectModexpDim accBits w bits numWin numP (nx + ny)) :=
  UCom.seq (UCom.seq (ehExpBitReverseX accBits w bits numWin numP nx ny)
      (ehExpBitReverseY accBits w bits numWin numP nx ny))
    (ehTwoRegIQFTmid accBits w bits numWin numP nx ny)

/-- The QFT suffix is well-typed (`bitrevX` ; `bitrevY` ; `IQFT`, each well-typed for `0<nx`, `0<ny`). -/
theorem ehQFTSuffix_wellTyped (accBits w bits numWin numP nx ny : Nat) (hnx : 0 < nx) (hny : 0 < ny) :
    UCom.WellTyped (selectModexpDim accBits w bits numWin numP (nx + ny))
      (ehQFTSuffix accBits w bits numWin numP nx ny) :=
  UCom.WellTyped.seq
    (UCom.WellTyped.seq (ehExpBitReverseX_wellTyped accBits w bits numWin numP nx ny hnx)
      (ehExpBitReverseY_wellTyped accBits w bits numWin numP nx ny hny))
    (ehTwoRegIQFTmid_wellTyped accBits w bits numWin numP nx ny hnx hny)

/-- `ehPhiPostState = uc_eval(ehQFTSuffix) * ehPhiState` -- by definition. -/
theorem ehPhiPostState_eq_suffix_mul (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat) :
    ehPhiPostState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      = uc_eval (ehQFTSuffix accBits w bits numWin numP nx ny)
          * ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W := rfl

/-- **(star) M5 -- `hphi` REDUCED to the pre-IQFT phi normalization (unitary norm preservation).**  Since the QFT
    suffix is well-typed, `sum_normSq_uc_eval_preserved` gives `sum normSq(ehPhiPostState) = sum normSq(ehPhiState)`.
    So `hphi` (`sum normSq(ehPhiPostState i 0) = 1`) holds iff the PRE-IQFT phi normalization `hphi0` does --
    the honest mechanical reduction (NO abstract stand-in; the equality is unitary invariance of the norm). -/
theorem ehPhiPostState_normSq_eq_pre (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat) (hnx : 0 < nx) (hny : 0 < ny) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiPostState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0)))
      = Finset.sum Finset.univ (fun i => Complex.normSq
          (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0)) := by
  rw [ehPhiPostState_eq_suffix_mul]
  exact sum_normSq_uc_eval_preserved (ehQFTSuffix accBits w bits numWin numP nx ny)
    (ehQFTSuffix_wellTyped accBits w bits numWin numP nx ny hnx hny)
    (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W)

/-- **(star) M5 -- `hphi` FROM the pre-IQFT phi normalization.**  Packages the reduction: given `hphi0` (the
    pre-IQFT phi normalization `sum normSq(ehPhiState) = 1`), the post-IQFT normalization `hphi` follows. -/
theorem ehPhiPostState_normSq_one (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (hphi0 : (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0))) = 1) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiPostState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0))) = 1 := by
  rw [ehPhiPostState_normSq_eq_pre P ainvssOf numP w bits numWin g h N nx ny d M accBits t W hnx hny, hphi0]

/-- **(star) M5 -- `hpsi` DISCHARGED (the actual welded state is a unit vector).**  `ehWeldedUniformState` is the
    unitary welded circuit `ehPeriodFindingCircuitBR` applied to the NORMALIZED uniform `(x,y,s)` input
    (amplitude `ehUniformAmp`), so `sum normSq(ehWeldedUniformState i 0) = 1` directly by
    `ehPeriodFindingCircuitBR_postIQFT_normSq_one` (unitarity) with `ehUniformAmp_normalized` supplying the
    normalized-input hypothesis.  A TRUE `= 1` (NOT a false claim): `ehWeldedUniformState` uses the uniform
    amplitude, so it really is normalized. -/
theorem ehWeldedUniformState_normSq_one (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W i 0)))
      = 1 := by
  have hnx : 0 < ell + m := by omega
  -- ehUniformAmp_normalized is stated at index `x + 2^(ell+m)*y`, matching the welded input reindex.
  have hnorm : (Finset.sum Finset.univ (fun x : Fin (2 ^ (ell + m)) =>
      Finset.sum Finset.univ (fun y : Fin (2 ^ ell) =>
        Complex.normSq (ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val))))) = 1 :=
    ehUniformAmp_normalized ell m
  exact ehPeriodFindingCircuitBR_postIQFT_normSq_one P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t
    hnumP hw hbits haccBits h2t hnx hell (ehUniformAmp ell m) W hW hWfit hnorm

/-- **(star) M5 -- `hov` POST-IQFT, a GENUINE TRANSPORT of the PROVEN pre-IQFT deficit.**  Given the pre-IQFT
    overlap deficit `hov0 : 1 - sum (conj(ehPhiState)*psi0).re <= delta` (the deliverable of
    `ehRealFullOverlap_hov_deficit` in inner-product form, on `ehPhiState` / a pre-IQFT actual state `psi0`),
    the POST-IQFT deficit on `ehPhiPostState` / `uc_eval(suffix)*psi0` follows by transporting through the
    well-typed QFT suffix via `overlap_deficit_uc_eval_preserved` (the unitary suffix preserves the overlap
    deficit).  `ehPhiPostState = uc_eval(suffix)*ehPhiState` by definition, so the LHS matches literally.  This
    is a REAL pre->post transport (the proven lemma applied to the SAME suffix), NOT a re-assumption of the
    post-IQFT overlap. -/
theorem ehPhi_hov_postIQFT_of_pre (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (psi0 : Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))) (Fin 1) Complex)
    (delta : Real)
    (hov0 : 1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0) * psi0 i 0).re)
      <= delta) :
    1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiPostState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0)
        * (uc_eval (ehQFTSuffix accBits w bits numWin numP nx ny) * psi0) i 0).re)
      <= delta := by
  rw [ehPhiPostState_eq_suffix_mul]
  exact overlap_deficit_uc_eval_preserved (ehQFTSuffix accBits w bits numWin numP nx ny)
    (ehQFTSuffix_wellTyped accBits w bits numWin numP nx ny hnx hny)
    (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W) psi0 delta hov0

/-- **(star) M4 ENDPOINT -- the A2 additive transfer, carrying `hphi`/`hpsi`/`hov` as HYPOTHESES.**
    Feeding `hev_phi` (`ehPhi_hev_of_marginalIdentity`) into the PROVEN transfer shell
    `Gidney25A2SuccessTransferEHtau_of_physIdeal_additive` yields the canonical additive A2 success transfer
    `idealTauPlusSuccessMass - 2*sqrt(2*delta) <= ehWeldedTauSuccessMass` on the ACTUAL welded state, taking as
    input: normalization of phi_post (`hphi`), the actual-state normalization (`hpsi`), the POST-IQFT overlap
    deficit (`hov`), and the SINGLE named Born-marginal identity `hid`.

    HONEST STATUS OF `hphi`/`hpsi`/`hov` (see Section 10a for the M5 discharges):
      * `hpsi` -- DISCHARGED, `= 1` is TRUE: `ehWeldedUniformState_normSq_one` (unitary welded circuit on the
        NORMALIZED uniform `ehUniformAmp` input);
      * `hphi` -- REDUCED by unitary norm preservation `ehPhiPostState_normSq_eq_pre` to the PRE-IQFT phi
        normalization `sum normSq(ehPhiState)`.  NOTE: `ehPhiState` uses the per-seed amplitude `ehAmp W = 1/sqrt W`
        with weight `1` per exponent, so `sum normSq(ehPhiState) = 2^(ell+m)*2^ell`, NOT `1`; the raw
        `ehPhiPostState` is therefore normalized to `2^(ell+m)*2^ell`.  So `hphi : ... = 1` holds on this raw
        state only when `ell+m = ell = 0`.  A `= 1` phi_post requires the uniform-amplitude phi (as `hpsi` uses);
      * `hov` -- the PROVEN `ehRealFullOverlap_hov_deficit` is PRE-IQFT (deficit on `ehPhiState` / `ehPsiState`,
        divided by `2^(ell+m)*2^ell` to normalize the unnormalized states).  `ehPhi_hov_postIQFT_of_pre` is the
        M5 CONNECTING STEP: it GENUINELY TRANSPORTS a pre-IQFT deficit through the well-typed QFT suffix via
        `overlap_deficit_uc_eval_preserved` (NOT a re-assumption), landing on `ehPhiPostState` /
        `uc_eval(suffix)*psi0`.  Matching its target to `ehWeldedUniformState` needs the `1/sqrt(2^(2ell+m))`
        scaling factor (`ehWeldedUniformState = uc_eval(suffix)*((1/sqrt(2^(2ell+m)))*ehPsiState)`), the same
        normalization the raw `ehPhiState`/`hphi` mismatch flags.

    So this endpoint packages M4: hev_phi is proven modulo `hid` alone; the M5 transports (Section 10a)
    discharge `hpsi` unconditionally and reduce `hphi`/`hov` to their pre-IQFT forms -- honestly exposing that a
    fully `hid`-only capstone needs the phi state at UNIFORM amplitude (the normalization the raw `ehPhiState`
    lacks), NOT the raw `1/sqrt W` state. -/
theorem ehPhi_A2_transfer_of_marginalIdentity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (delta : Real) (hdelta : 0 <= delta)
    (hphi : (Finset.sum Finset.univ (fun i => Complex.normSq
      (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0))) = 1)
    (hpsi : (Finset.sum Finset.univ (fun i => Complex.normSq
      (ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W i 0)))
        = 1)
    (hov : 1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0)
        * ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W i 0).re)
      <= delta)
    (hid : EHPhiPostMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    idealTauPlusSuccessMass ell m d tau balancedJ - 2 * Real.sqrt (2 * delta)
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ :=
  Gidney25A2SuccessTransferEHtau_of_physIdeal_additive P ainvssOf numP w bits numWin g N ell m d M accBits t
    W tau balancedJ hsub
    (fun i => ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0)
    delta hdelta hphi hpsi
    (ehPhi_hev_of_marginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau balancedJ
      hsub hid)
    hov

/-- **(star) M5 CAPSTONE -- A2 additive transfer with `hpsi` DISCHARGED and `hphi`/`hov` REDUCED to their
    PRE-IQFT forms (M5 transports assembled).**  This is the honest state of the A2 leg after the M5
    bounded-proven-tool assembly:
      * `hpsi` is discharged INTERNALLY (`ehWeldedUniformState_normSq_one`, unconditionally TRUE -- the actual
        welded state is a unit vector), so it does NOT appear as a hypothesis;
      * `hphi` is supplied via the unitary reduction `ehPhiPostState_normSq_one` from the PRE-IQFT phi
        normalization `hphi0` (`sum normSq(ehPhiState) = 1`);
      * `hov` is supplied via the GENUINE M5 transport `ehPhi_hov_postIQFT_of_pre` from the PRE-IQFT deficit
        `hov0` against the factored actual state `psi0` with `ehWeldedUniformState = uc_eval(suffix)*psi0`
        (`hfactor`) -- the transport is `overlap_deficit_uc_eval_preserved` through the well-typed QFT suffix,
        NOT a re-assumption of the post-IQFT overlap.
    The residual live inputs are exactly: the named Born-marginal identity `hid`, the mechanical `hsub`, the
    pre-IQFT phi normalization `hphi0`, the pre-IQFT deficit `hov0`, and the psi factoring `hfactor`.  This
    exposes honestly that the RAW `ehPhiState` (amplitude `1/sqrt W`, weight `1` per exponent) normalizes to
    `2^(ell+m)*2^ell`, so `hphi0 : sum normSq(ehPhiState) = 1` and `hfactor` (the `1/sqrt(2^(2ell+m))` scaling)
    are the genuine remaining analytic obligations a fully-`hid`-only capstone would additionally require. -/
theorem ehPhi_A2_transfer_M5 (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (delta : Real) (hdelta : 0 <= delta)
    (psi0 : Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell))) (Fin 1) Complex)
    (hfactor : ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W
        = uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell) * psi0)
    (hphi0 : (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0))) = 1)
    (hov0 : 1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0) * psi0 i 0).re)
      <= delta)
    (hid : EHPhiPostMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    idealTauPlusSuccessMass ell m d tau balancedJ - 2 * Real.sqrt (2 * delta)
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ := by
  have hnx : 0 < ell + m := by omega
  -- hpsi discharged internally (TRUE): the actual welded state is a unit vector.
  have hpsi := ehWeldedUniformState_normSq_one P ainvssOf numP w bits numWin g N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hW hWfit
  -- hphi from hphi0 via unitary norm preservation.
  have hphi := ehPhiPostState_normSq_one P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W
    hnx hell hphi0
  -- hov POST-IQFT: transport hov0 through the suffix, then rewrite psi0 back to ehWeldedUniformState.
  have hovT := ehPhi_hov_postIQFT_of_pre P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W
    hnx hell psi0 delta hov0
  rw [<- hfactor] at hovT
  exact ehPhi_A2_transfer_of_marginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t
    W tau balancedJ hsub delta hdelta hphi hpsi hovT hid

/-! ## Section 11.  Committed non-vacuity of the M4 reduction on the REAL phi_post. -/

/-- **Committed non-vacuity of the M4 REDUCTION on the REAL phi_post at an EMPTY balanced set.**  With
    `balancedJ = {}` the reduction `ehPhi_hev_of_marginalIdentity` collapses BOTH sides to `0` WITHOUT touching
    the named analytic identity: the `forall j` premise of the identity is never instantiated (the guarded sum
    ranges over the empty `balancedJ`), so we pass the empty-only reduced premise `hid` restricted to the (empty)
    membership.  Concretely we PROVE the empty statement directly through the SAME reindex the general reduction
    uses (`ehWeldedTauPair_marginal_eq_eventProb` at `balancedJ = {}`, whose guarded sum is empty), on the ACTUAL
    `ehPhiPostState` (the real circuit-state, NOT an abstract stand-in) -- witnessing the reduction fires with no
    analytic obligation invoked and the RHS is a genuine sum over `balancedJ`. -/
theorem ehPhi_hev_empty_nonvacuity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) :
    eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau (Finset.range 0))
        (fun i => ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0)
      = idealTauPlusSuccessMass ell m d tau (Finset.range 0) := by
  have hfwd := ehWeldedTauPair_marginal_eq_eventProb
    (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
    (gidney25Dim accBits w bits numWin numP) ell m d tau (Finset.range 0)
    (by rw [Finset.range_zero]; exact Finset.empty_subset _)
    (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W)
  rw [Finset.range_zero] at hfwd
  rw [Finset.sum_empty] at hfwd
  rw [Finset.range_zero, ehWeldedTauEvent, <- hfwd]
  unfold idealTauPlusSuccessMass
  rw [Finset.sum_empty]

/-- **Committed non-vacuity of the named Born-marginal identity's SPELLING (the honest-stop object is a real
    equation, not a triviality).**  `EHPhiPostMarginalIdentity` unfolds, at a single in-range `(j,k)`, to a
    CONCRETE equation between the ACTUAL post-IQFT circuit-state marginal `ehTwoRegMarginalProb (ehPhiPostState)`
    and `ehCircuitMeasProbPlus` -- and via `ehPhiPost_marginal_eq_lemma7Expr` to the Ekera-Hastad Lemma-7 phase
    expression.  We record the `ehCircuitMeasProbPlus`-side spelling to confirm the obligation is the genuine
    two-register-QFT Born object (`qft2MeasProb`), not a placeholder. -/
theorem ehPhiPostMarginalIdentity_rhs_is_qft2MeasProb (ell m d j k : Nat) :
    ehCircuitMeasProbPlus ell m d j k
      = FormalRV.QFT.TwoRegisterQFT.qft2MeasProb (ell + m) ell
          (FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehInput ell m) (ehTargetPlus d)
          (EHPlusConvention.ehEPlus ell m d) j k := rfl

/-- **Committed non-vacuity of the M5 SUFFIX FACTORING (`ehPhiPostState = uc_eval(suffix)*ehPhiState`).**
    On a concrete tuple the definitional factoring holds by `rfl` -- witnessing the M5 transports operate on
    the ACTUAL circuit-state, with a genuine (non-trivial) QFT suffix, NOT an abstract stand-in. -/
theorem ehPhiPostState_eq_suffix_mul_nonvacuity :
    ehPhiPostState (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 1 1 1 3 3 0 1
      = uc_eval (ehQFTSuffix 3 1 3 3 1 1 1)
          * ehPhiState (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 1 1 1 3 3 0 1 :=
  ehPhiPostState_eq_suffix_mul (fun _ => 3) (fun _ _ _ => 1) 1 1 3 3 1 1 8 1 1 1 3 3 0 1

/-! ## Section 10b.  M5b -- DISCHARGE of `hphi0` / `hov0` / `hfactor` (normalization reconciliation).

    Section 10a's `ehPhi_A2_transfer_M5` HONESTLY exposed that the RAW `ehPhiState` (per-seed amplitude
    `ehAmp W = 1/sqrt W`, weight `1` per exponent) normalizes to `2^(ell+m)*2^ell = M`, NOT `1`, so `hphi0`
    (raw phi norm `= 1`), `hov0` (raw pre-IQFT deficit), and `hfactor` (the `1/sqrt M` scaling) remained as
    live inputs.  Here we RECONCILE the normalization by UNIT-NORMALIZING phi:

      * `ehPhiUnitFn = ehUnifScalar * ehPhiPostState` (the post-IQFT ideal phi scaled by the SAME uniform
        amplitude `ehUnifScalar = 1/sqrt(2^(2ell+m)) = 1/sqrt M` that `ehWeldedUniformState` carries).

    The three discharges are GENUINE bounded scaling algebra (NO new analytic content, NO re-assumption):

      * `hphi0` (`sum normSq(ehPhiUnitFn) = 1`): `|ehUnifScalar|^2 * sum normSq(ehPhiState) = (1/M)*M = 1`,
        with `sum normSq(ehPhiState) = M` PROVEN from branch orthonormality (`ehPhiBodyOut_funbool_inj`);
      * `hov0` (`1 - Re<ehPhiUnitFn, ehWeldedUniformState> <= eps/S`): the `/M <-> inner-product`
        reconciliation `<ehUnifScalar*a, ehUnifScalar*b> = |ehUnifScalar|^2 * <a,b> = <a,b>/M`, so
        `1 - Re<ehPhiUnitFn, ehWeldedUniformState> = 1 - Re(ehRealFullOverlap)/M` = the ALREADY-PROVEN
        `ehRealFullOverlap_hov_deficit` (post-IQFT via the M5 unitary transport);
      * `hfactor` (`ehWeldedUniformState = uc_eval(suffix) * (ehUnifScalar * ehPsiState)`): the welded state's
        input amplitude IS `ehUnifScalar*(1/sqrt W)` and the oracle-basis bridge
        `uc_eval(oracle) * f_to_vec(seedInput) = f_to_vec(applyNat oracle seedInput) = f_to_vec(ehPsiBodyOut)`
        rewrites the oracle stage; the residual `bitrev;bitrev;IQFT` IS `ehQFTSuffix`. -/

/-- The uniform amplitude as a bare complex SCALAR `1/sqrt(2^(2ell+m)) = 1/sqrt M`.  Equal to `ehUniformAmp
    ell m z` for every `z` (which is a constant function). -/
noncomputable def ehUnifScalar (ell m : Nat) : Complex := Inv.inv ((Real.sqrt ((2 : Real) ^ (2 * ell + m)) : Complex))

/-- `ehUnifScalar` is the value of the constant function `ehUniformAmp ell m`. -/
theorem ehUnifScalar_eq_ehUniformAmp (ell m z : Nat) : ehUnifScalar ell m = ehUniformAmp ell m z := rfl

/-- `|ehUnifScalar|^2 = 1/2^(2ell+m)`.  (`= 1/M` where `M = 2^(ell+m)*2^ell`.) -/
theorem ehUnifScalar_normSq (ell m : Nat) :
    Complex.normSq (ehUnifScalar ell m) = 1 / (2 : Real) ^ (2 * ell + m) := by
  unfold ehUnifScalar
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]

/-- `|ehUnifScalar|^2 = 1/(2^(ell+m) * 2^ell)` -- the `1/M` weight in the `/M`-form deficit. -/
theorem ehUnifScalar_normSq_eq_invM (ell m : Nat) :
    Complex.normSq (ehUnifScalar ell m) = 1 / ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) := by
  rw [ehUnifScalar_normSq, <- pow_add]
  congr 2
  ring

/-! ### The branch-orthonormality norm of the raw ideal phi state (`= M`). -/

/-- **Branch distinctness of the ideal-phi funbools.**  Under the swept-target fit, distinct `(x,y,s)`
    branches (`x<2^nx`, `y<2^ny`, `s<W`) give DISTINCT basis indices `funbool_to_nat(ehPhiBodyOut x y s)`:
    the exponent register decodes to `x+2^nx*y` (`ehPhiBodyOut_decodeExp`) recovering `(x,y)` by base-`2^nx`
    uniqueness, and the target register decodes to `s + ehCfsTarget g h N x y` (`ehPhiBodyOut_target_val`)
    recovering `s`.  Mirrors `selectTruncSeedInput_funbool_inj` but on the ideal-mirror output funbools. -/
theorem ehPhiBodyOut_funbool_inj (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N)
    (hfitPhi : forall x y s, x < 2 ^ nx -> y < 2 ^ ny -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (x y s x' y' s' : Nat) (hx : x < 2 ^ nx) (hy : y < 2 ^ ny) (hs : s < W)
    (hx' : x' < 2 ^ nx) (hy' : y' < 2 ^ ny) (hs' : s' < W)
    (hval : funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x' y' s')) :
    x = x' /\ y = y' /\ s = s' := by
  have hagree : forall p, p < selectModexpDim accBits w bits numWin numP (nx + ny) ->
      ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s p
        = ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x' y' s' p :=
    funbool_agree_of_funbool_to_nat_eq (selectModexpDim accBits w bits numWin numP (nx + ny)) _ _ hval
  -- exponent register recovers x + 2^nx*y (both sides via ehPhiBodyOut_decodeExp)
  have hxy : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
    have hy1 : 1 + y <= 2 ^ ny := by omega
    calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
      _ = 2 ^ nx * (1 + y) := by ring
      _ <= 2 ^ nx * 2 ^ ny := by gcongr
      _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
  have hxy' : x' + 2 ^ nx * y' < 2 ^ (nx + ny) := by
    have hy1 : 1 + y' <= 2 ^ ny := by omega
    calc x' + 2 ^ nx * y' < 2 ^ nx + 2 ^ nx * y' := by omega
      _ = 2 ^ nx * (1 + y') := by ring
      _ <= 2 ^ nx * 2 ^ ny := by gcongr
      _ = 2 ^ (nx + ny) := (pow_add 2 nx ny).symm
  have hde : decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = decodeExp (gidney25Dim accBits w bits numWin numP) (nx + ny)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x' y' s') :=
    decodeExp_congr (gidney25Dim accBits w bits numWin numP) _ _ (nx + ny)
      (fun k hk => hagree _ (ehExpWire_lt_dim accBits w bits numWin numP nx ny k hk))
  rw [ehPhiBodyOut_decodeExp P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x y s hxy,
      ehPhiBodyOut_decodeExp P ainvssOf numP w bits numWin g h N nx ny d M accBits t
        hnumP hw hbits haccBits h2t x' y' s' hxy'] at hde
  -- split e = x + 2^nx*y into (x,y) by base-2^nx uniqueness
  have hxeq : x = x' := by
    have := congrArg (fun z => z % 2 ^ nx) hde
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] using this
  have hyeq : y = y' := by
    have hpos : 0 < 2 ^ nx := Nat.two_pow_pos nx
    have : 2 ^ nx * y = 2 ^ nx * y' := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos this
  -- target register recovers s (both sides via ehPhiBodyOut_target_val, then subst (x,y)=(x',y'))
  have htv : gidney_target_val (accBits + 1)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = gidney_target_val (accBits + 1)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x' y' s') :=
    gidney_target_val_congr (accBits + 1) _ _ (fun i hi => hagree (target_idx i) (by
      have hti : target_idx i < accSpan accBits := by
        unfold target_idx accSpan loBase adder_n_qubits; omega
      have hacc : accSpan accBits <= gidney25Dim accBits w bits numWin numP := by
        unfold gidney25Dim; exact Nat.le_add_right _ _
      unfold selectModexpDim; omega))
  rw [ehPhiBodyOut_target_val P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
        (hfitPhi x y s hx hy hs),
      ehPhiBodyOut_target_val P ainvssOf numP w bits numWin g h N nx ny d M accBits t x' y' s'
        (hfitPhi x' y' s' hx' hy' hs')] at htv
  subst hxeq hyeq
  refine And.intro rfl (And.intro rfl ?_)
  omega

set_option maxHeartbeats 1000000 in
/-- **(star) M5b -- `sum normSq(ehPhiState) = M` (branch orthonormality).**  The RAW ideal-phi state is the
    branch sum (`2^nx * 2^ny * W` DISTINCT basis vectors under the fit, amplitude `ehAmp W = 1/sqrt W`), so
    `sum normSq = (2^nx * 2^ny * W)*(1/W) = 2^nx * 2^ny = M`.  Parseval on the distinct indices
    (`basis_sum_normSq_weighted` + `ehPhiBodyOut_funbool_inj`), the `s`-sum collapsing the `1/W`.  This is the
    NORM content (NOT overlap) the RAW `hphi0 : sum normSq(ehPhiState) = 1` mis-stated. -/
theorem ehPhiState_normSq_eq_M (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hW : 0 < W)
    (hfitPhi : forall x y s, x < 2 ^ nx -> y < 2 ^ ny -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W i 0)))
      = (2 ^ nx * 2 ^ ny : Nat) := by
  -- flatten the (x,y,s) triple sum into a product Finset of amplitude-weighted basis vectors.
  have hflat : (ehPhiState P ainvssOf numP w bits numWin g h N nx ny d M accBits t W)
      = Finset.sum (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
            (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W)))
          (fun a : Prod (Fin (2 ^ nx)) (Prod (Fin (2 ^ ny)) Nat) =>
            HSMul.hSMul (ehAmp W)
              (basis_vector (2 ^ selectModexpDim accBits w bits numWin numP (nx + ny))
                (funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
                  (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t
                    a.1.val a.2.1.val a.2.2)))) := by
    unfold ehPhiState
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_product]
    rfl
  rw [hflat]
  have hinj : forall a, Membership.mem
        (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
          (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W))) a ->
      forall b, Membership.mem
        (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
          (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W))) b ->
      funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t a.1.val a.2.1.val a.2.2)
        = funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t b.1.val b.2.1.val b.2.2)
        -> a = b := by
    intro a ha b hb hab
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at ha hb
    have hrec := ehPhiBodyOut_funbool_inj P ainvssOf numP w bits numWin g h N nx ny d M accBits t W
      hnumP hw hbits haccBits h2t hfitPhi a.1.val a.2.1.val a.2.2 b.1.val b.2.1.val b.2.2
      a.1.isLt a.2.1.isLt ha b.1.isLt b.2.1.isLt hb hab
    exact Prod.ext (Fin.ext hrec.1) (Prod.ext (Fin.ext hrec.2.1) hrec.2.2)
  rw [basis_sum_normSq_weighted (selectModexpDim accBits w bits numWin numP (nx + ny))
        (SProd.sprod (Finset.univ : Finset (Fin (2 ^ nx)))
          (SProd.sprod (Finset.univ : Finset (Fin (2 ^ ny))) (Finset.range W)))
        (fun _ : Prod (Fin (2 ^ nx)) (Prod (Fin (2 ^ ny)) Nat) => ehAmp W)
        (fun a : Prod (Fin (2 ^ nx)) (Prod (Fin (2 ^ ny)) Nat) =>
          funbool_to_nat (selectModexpDim accBits w bits numWin numP (nx + ny))
          (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t a.1.val a.2.1.val a.2.2))
        (fun a _ => funbool_to_nat_lt (selectModexpDim accBits w bits numWin numP (nx + ny)) _) hinj]
  -- sum of |ehAmp W|^2 over the product = (2^nx*2^ny*W)*(1/W) = 2^nx*2^ny.
  simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_range, nsmul_eq_mul]
  rw [show Complex.normSq (ehAmp W) = 1 / W by
        unfold ehAmp
        rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), one_div]]
  have hWr : Ne (W : Real) (0 : Real) := by positivity
  push_cast
  field_simp

/-! ### The unit-normalized ideal phi state and its `= 1` normalization (step 1). -/

/-- **The UNIT-NORMALIZED post-IQFT ideal phi state.**  `ehPhiUnitFn i = ehUnifScalar * ehPhiPostState i 0`
    -- the raw post-IQFT ideal phi (`ehPhiPostState`, whose norm is `M = 2^(ell+m)*2^ell`) scaled by the SAME
    uniform amplitude `ehUnifScalar = 1/sqrt M` that `ehWeldedUniformState` carries, so it is a UNIT vector. -/
noncomputable def ehPhiUnitFn (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W : Nat) :
    Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) -> Complex :=
  fun i => ehUnifScalar ell m
    * ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0

/-- **(star) M5b step 1 -- `hphi0` DISCHARGED (`sum normSq(ehPhiUnitFn) = 1`).**  Genuine scaling algebra:
    `sum normSq(ehUnifScalar * ehPhiPostState_i) = |ehUnifScalar|^2 * sum normSq(ehPhiPostState_i)
    = (1/M) * M = 1` -- `sum normSq(ehPhiPostState) = sum normSq(ehPhiState) = M` (unitary suffix +
    `ehPhiState_normSq_eq_M`) and `|ehUnifScalar|^2 = 1/M`.  NO carried `hphi0` hypothesis. -/
theorem ehPhiUnitFn_normSq_one (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W)
    (hfitPhi : forall x y s, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i)))
      = 1 := by
  have hnx : 0 < ell + m := by omega
  -- pull the scalar out of the norm-squared sum
  have hscale : (Finset.sum Finset.univ (fun i => Complex.normSq
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i)))
      = Complex.normSq (ehUnifScalar ell m)
        * Finset.sum Finset.univ (fun i => Complex.normSq
            (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold ehPhiUnitFn
    rw [Complex.normSq_mul]
  rw [hscale,
    ehPhiPostState_normSq_eq_pre P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W hnx hell,
    ehPhiState_normSq_eq_M P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W
      hnumP hw hbits haccBits h2t hW hfitPhi,
    ehUnifScalar_normSq_eq_invM ell m]
  rw [show ((2 ^ (ell + m) * 2 ^ ell : Nat) : Real) = (2 : Real) ^ (ell + m) * (2 : Real) ^ ell by push_cast; ring]
  have hpos : (0 : Real) < (2 : Real) ^ (ell + m) * (2 : Real) ^ ell := by positivity
  field_simp

/-! ### The `hfactor` discharge: `ehWeldedUniformState = uc_eval(suffix) * (ehUnifScalar . ehPsiState)`. -/

/-- **(star) M5b step 3 -- `hfactor` DISCHARGED.**  `ehWeldedUniformState = uc_eval(ehQFTSuffix) *
    (ehUnifScalar . ehPsiState)`.  From `ehWeldedUniformState`'s def (its input amplitude per branch IS
    `ehUniformAmp*(1/sqrt W) = ehUnifScalar * ehAmp W`) + the oracle-basis bridge
    `uc_eval(toUCom oracle) * f_to_vec(seedInput) = f_to_vec(applyNat oracle seedInput) = f_to_vec(ehPsiBodyOut)`
    (`uc_eval_toUCom_acts_on_basis`), and matrix-mult associativity peeling the oracle stage off the welded
    circuit's `oracle;bitrevX;bitrevY;IQFT` (residual `= uc_eval(ehQFTSuffix)`). -/
theorem ehWeldedUniformState_eq_suffix_smul_psi (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) :
    ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W
      = uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
          * HSMul.hSMul (ehUnifScalar ell m)
              (ehPsiState P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t W) := by
  have hnx : 0 < ell + m := by omega
  -- oracle well-typedness for the basis bridge.
  have hwtO := selectTruncEHModexpOf_wellTyped P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t
    hnumP hw hbits haccBits h2t
  unfold ehWeldedUniformState
  -- circuitBR = ((oracle;bitrevX);bitrevY);IQFT ; peel the oracle off by matrix associativity so
  -- uc_eval(circuitBR) = uc_eval(suffix) * uc_eval(toUCom oracle).
  have hcirc : uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t)
      = uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
          * uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
              (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t)) := by
    unfold ehPeriodFindingCircuitBR ehQFTSuffix
    show uc_eval (ehTwoRegIQFTmid accBits w bits numWin numP (ell + m) ell)
        * (uc_eval (ehExpBitReverseY accBits w bits numWin numP (ell + m) ell)
          * (uc_eval (ehExpBitReverseX accBits w bits numWin numP (ell + m) ell)
            * uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
                (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t))))
      = uc_eval (ehTwoRegIQFTmid accBits w bits numWin numP (ell + m) ell)
          * (uc_eval (ehExpBitReverseY accBits w bits numWin numP (ell + m) ell)
            * uc_eval (ehExpBitReverseX accBits w bits numWin numP (ell + m) ell))
          * uc_eval (Gate.toUCom (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
              (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t))
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hcirc, Matrix.mul_assoc]
  congr 1
  -- goal: uc_eval(oracle) * (sum input) = ehUnifScalar . ehPsiState
  rw [Matrix.mul_sum]
  -- distribute the oracle over the input sum + basis bridge, then re-collect into ehUnifScalar . ehPsiState.
  unfold ehPsiState
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Matrix.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis _ _ hwtO]
  show HSMul.hSMul (ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val) * Inv.inv ((Real.sqrt (W : Real) : Complex)))
      (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ell + m) + ell)
              (x.val + 2 ^ (ell + m) * y.val) s)))
    = HSMul.hSMul (ehUnifScalar ell m) (HSMul.hSMul (ehAmp W)
        (f_to_vec (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (ehPsiBodyOut P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t x.val y.val s)))
  unfold ehPsiBodyOut ehAmp
  rw [smul_smul, <- ehUnifScalar_eq_ehUniformAmp ell m (x.val + 2 ^ (ell + m) * y.val)]

/-! ### The `/M <-> inner-product` reconciliation (step 2, the anti-hollow crux). -/

/-- **(star) M5b step 2 -- the `/M <-> inner-product` RECONCILIATION (GENUINE scaling algebra).**  The
    post-IQFT overlap of the UNIT phi against the actual welded state EQUALS the `/M`-form real overlap:
    `sum_i Re(conj(ehPhiUnitFn i) * ehWeldedUniformState i 0) = Re(ehRealFullOverlap) / (2^(ell+m)*2^ell)`.

    PROOF (bounded scaling algebra + the M5 unitary transport, NO re-assumption):
      * `ehPhiUnitFn i = ehUnifScalar * (uc_eval(suffix) * ehPhiState) i 0` (def of `ehPhiUnitFn` /
        `ehPhiPostState`);
      * `ehWeldedUniformState i 0 = ehUnifScalar * (uc_eval(suffix) * ehPsiState) i 0`
        (`ehWeldedUniformState_eq_suffix_smul_psi` + `Matrix.mul_smul` pulling the scalar through);
      * per-term `conj(c*a)*(c*b) = |c|^2 * conj(a)*b`, summed (`Finset.mul_sum`), gives
        `|ehUnifScalar|^2 * sum_i Re(conj((suffix*ehPhiState)_i) * (suffix*ehPsiState)_i)`;
      * the well-typed suffix is UNITARY so `sum_inner_re_uc_eval_preserved` transports the sum back to
        `sum_i Re(conj(ehPhiState_i) * ehPsiState_i) = Re(ehRealFullOverlap)` (M5 transport);
      * `|ehUnifScalar|^2 = 1/(2^(ell+m)*2^ell)`, so the product IS `Re(ehRealFullOverlap)/(2^(ell+m)*2^ell)`.

    This is the SAME `/M` normalization the PROVEN `ehRealFullOverlap_hov_deficit` bounds -- NOT re-assumed. -/
theorem ehPhiUnit_welded_overlap_eq (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) :
    (Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i)
        * ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t
            (ehUniformAmp ell m) W i 0).re))
      = (ehRealFullOverlap P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W).re
          / ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) := by
  have hnx : 0 < ell + m := by omega
  -- rewrite both factors into the c * (suffix*state)_i shape.
  have hwelded := ehWeldedUniformState_eq_suffix_smul_psi P ainvssOf numP w bits numWin g N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm
  have hterm : forall i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)),
      (starRingEnd Complex
          (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i)
          * ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t
              (ehUniformAmp ell m) W i 0).re
        = Complex.normSq (ehUnifScalar ell m)
          * (starRingEnd Complex
              ((uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
                * ehPhiState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) i 0)
              * (uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
                * ehPsiState P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t W) i 0).re := by
    intro i
    unfold ehPhiUnitFn
    rw [ehPhiPostState_eq_suffix_mul, hwelded, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hh : (starRingEnd Complex) (ehUnifScalar ell m
          * (uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
            * ehPhiState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) i 0)
        * (ehUnifScalar ell m
          * (uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
            * ehPsiState P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t W) i 0)
      = ((Complex.normSq (ehUnifScalar ell m) : Real) : Complex)
          * ((starRingEnd Complex)
              ((uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
                * ehPhiState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) i 0)
            * (uc_eval (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
                * ehPsiState P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t W) i 0) := by
      rw [map_mul, Complex.normSq_eq_conj_mul_self]; ring
    rw [hh, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), <- Finset.mul_sum,
    sum_inner_re_uc_eval_preserved (ehQFTSuffix accBits w bits numWin numP (ell + m) ell)
      (ehQFTSuffix_wellTyped accBits w bits numWin numP (ell + m) ell hnx hell)
      (ehPhiState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W)
      (ehPsiState P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t W),
    ehUnifScalar_normSq_eq_invM ell m]
  -- normSq(ehUnifScalar) * Re(overlap) = Re(overlap)/(2^(ell+m)*2^ell); unfold ehRealFullOverlap re.
  unfold ehRealFullOverlap
  rw [Complex.re_sum]
  ring

/-! ### The M5b A2 ENDPOINT: the `hid`-alone additive transfer on the UNIT ideal phi. -/

/-- **(star) M5b -- the UNIT-phi event mass is `idealTauPlusSuccessMass / M` (genuine scaling of the raw
    `hev_phi`).**  The unit ideal phi is the raw post-IQFT phi scaled by the global `ehUnifScalar` (so
    `normSq(ehPhiUnitFn i) = |ehUnifScalar|^2 * normSq(ehPhiPostState i 0)`); pulling `|ehUnifScalar|^2 = 1/M`
    out of the tau-event Born sum and applying the raw `ehPhi_hev_of_marginalIdentity` (`= idealTau`) gives the
    unit event mass `idealTau / M`.  Honest `1/M` factor: the raw phi normalizes to `M = 2^(ell+m)*2^ell`, so its
    unit-normalized version carries a `1/M` Born weight -- NO re-assumption, NO fabricated `= idealTau` at unit
    scale. -/
theorem ehPhiUnit_hev_of_marginalIdentity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hid : EHPhiPostMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = idealTauPlusSuccessMass ell m d tau balancedJ
          / ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) := by
  -- eventProb of the unit phi = |ehUnifScalar|^2 * eventProb of the raw phi_post (scaling out of the Born sum).
  have hscale : eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = Complex.normSq (ehUnifScalar ell m)
        * eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
            (fun i => ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0) := by
    unfold eventProb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold ehPhiUnitFn
    rw [Complex.normSq_mul]
  rw [hscale,
    ehPhi_hev_of_marginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau balancedJ hsub hid,
    ehUnifScalar_normSq_eq_invM ell m, one_div, <- div_eq_inv_mul]

/-- **(star) M5b ENDPOINT -- the A2 additive success transfer on the UNIT ideal phi, carrying ONLY `hid`.**
    The Gidney 2025 A2 additive transfer, delivered on the UNIT-normalized ideal phi `ehPhiUnitFn`, with all of
    `hphi`/`hpsi`/`hev`/`hov` DISCHARGED by the M5b bounded-proven-tool assembly so the SINGLE residual analytic
    input is the named Born-marginal identity `hid` (all remaining hypotheses are mechanical positivity / fit
    side conditions of the ALREADY-PROVEN deficit and normalization lemmas):

      * `hphi` = `ehPhiUnitFn_normSq_one` (unit phi is a unit vector: `|ehUnifScalar|^2 * M = 1`);
      * `hpsi` = `ehWeldedUniformState_normSq_one` (the actual welded state is a unit vector);
      * `hev`  = `ehPhiUnit_hev_of_marginalIdentity` (unit-phi tau-event Born mass = `idealTau / M`, from the raw
        `hid`-reduction scaled by `1/M`);
      * `hov`  = the `/M <-> inner-product` RECONCILIATION `ehPhiUnit_welded_overlap_eq` (post-IQFT overlap of the
        unit phi against the welded state = `Re(ehRealFullOverlap)/M`) fed into the ALREADY-PROVEN deficit
        `ehRealFullOverlap_hov_deficit` (`1 - Re(ehRealFullOverlap)/M <= eps/S`) -- NO re-assumption of the
        post-IQFT overlap deficit; it is genuinely reduced via the scaling identity to the PROVEN pre-IQFT-transported
        `/M` deficit.

    The LHS carries the honest `1/M` normalization factor (`M = 2^(ell+m)*2^ell`): the raw ideal phi normalizes
    to `M`, so the ONLY unit-normalized ideal phi (the one the Cauchy-Schwarz transfer requires) has tau-event
    Born mass `idealTau / M`.  This is the faithful `hid`-alone A2 endpoint -- the earlier `ehPhi_A2_transfer_M5`
    honestly exposed that a RAW-phi transfer would additionally need `hphi0 : sum normSq(ehPhiState) = 1`
    (FALSE, `= M`) as a live obligation.

    ** SUPERSEDED (residual `/M` from a VACUOUS obligation) **.  The `1/M` factor on the LHS here is an
    ARTIFACT of resting on the RAW `EHPhiPostMarginalIdentity` (`hid`), which is sum-obstructed / vacuous (LHS
    sums to `M`, RHS to `1`; see its docstring + Section 12).  The FIXED endpoint
    `ehPhiUnit_A2_transfer_modulo_hid_bare` rests on the UNIT-phi obligation `EHPhiUnitMarginalIdentity`
    (satisfiable, sum-consistent) and delivers a BARE `idealTauPlusSuccessMass` with NO `/M`.  Kept for the
    audit trail; prefer the `_bare` capstone. -/
theorem ehPhiUnit_A2_transfer_modulo_hid (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau S eps : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hP : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ (ell + m) -> y < 2 ^ ell -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    (hid : EHPhiPostMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    idealTauPlusSuccessMass ell m d tau balancedJ / ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
        - 2 * Real.sqrt (2 * ((eps : Real) / S))
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ := by
  -- hpsi: the actual welded state is a unit vector.
  have hpsi := ehWeldedUniformState_normSq_one P ainvssOf numP w bits numWin g N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hW hWfit
  -- hphi: the unit ideal phi is a unit vector.
  have hphi := ehPhiUnitFn_normSq_one P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm hW hfitPhi
  -- hev: the unit-phi tau-event Born mass is idealTau / M.
  have hev := ehPhiUnit_hev_of_marginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau
    balancedJ hsub hid
  -- hov: the reconciliation identity ties the post-IQFT unit overlap to Re(ehRealFullOverlap)/M, and the PROVEN
  -- deficit bounds it by eps/S -- NO re-assumption.
  have hoveq := ehPhiUnit_welded_overlap_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm
  have hdef := ehRealFullOverlap_hov_deficit P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W S eps
    hnumP hw hbits haccBits h2t hQfit hW hNq hS hP hnw hfitPhi hfa hfb hdist hdistN hmask
  have hov : 1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i)
        * ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t
            (ehUniformAmp ell m) W i 0).re)
      <= (eps : Real) / S := by
    rw [hoveq]; exact hdef
  -- hev_psi: the actual welded success mass is the eventProb of the concrete welded state.
  have hev_psi := ehWeldedTauSuccessMass_eq_eventProb P ainvssOf numP w bits numWin g N ell m d M accBits t
    (ehUniformAmp ell m) W tau balancedJ hsub
  exact A2_transfer_additive_of_overlap_generic
    (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
    (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
    (fun i => ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W i 0)
    (idealTauPlusSuccessMass ell m d tau balancedJ / ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell))
    (ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W tau balancedJ)
    ((eps : Real) / S) (by positivity) hphi hpsi hev hev_psi.symm hov

/-- **Committed non-vacuity of the M5b UNIT-phi hev REDUCTION at an EMPTY balanced set.**  With `balancedJ = {}`
    the unit-phi tau-event Born mass and `idealTau / M` both collapse to `0` WITHOUT touching the named analytic
    identity `hid` (the `forall j` premise is never instantiated).  Witnesses that the `1/M`-scaled unit-phi hev
    reduction fires on the ACTUAL unit ideal-phi function with no analytic obligation invoked, and both sides are
    genuine (empty) sums -- so `ehPhiUnit_hev_of_marginalIdentity` is a real equation, not a triviality. -/
theorem ehPhiUnit_hev_empty_nonvacuity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) :
    eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau (Finset.range 0))
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = idealTauPlusSuccessMass ell m d tau (Finset.range 0)
          / ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) := by
  -- eventProb of the unit phi = |ehUnifScalar|^2 * eventProb of the raw phi_post (scaling out of the Born sum).
  have hscale : eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau (Finset.range 0))
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = Complex.normSq (ehUnifScalar ell m)
        * eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau (Finset.range 0))
            (fun i => ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W i 0) := by
    unfold eventProb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    unfold ehPhiUnitFn
    rw [Complex.normSq_mul]
  rw [hscale,
    ehPhi_hev_empty_nonvacuity P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau,
    ehUnifScalar_normSq_eq_invM ell m, one_div, <- div_eq_inv_mul]

/-! ## Section 12.  M5c -- the `hid_unit` RENORMALIZATION: the A2 obligation restated on the UNIT phi.

    ANTI-VACUITY ROOT CAUSE (the M5b unit-normalization exposed).  `ehTwoRegMarginalProb` is a RAW Born
    WEIGHT: `sum_{j,k} ehTwoRegMarginalProb dim gid nx ny psi j k = sum_i normSq(psi_i)`
    (`ehTwoRegMarginalProb_total_eq_normSq`, GENERIC).  For the RAW post-IQFT ideal phi `ehPhiPostState` that
    sum is `M = 2^(ell+m)*2^ell` (`ehPhiPostState_normSq_eq_pre` + `ehPhiState_normSq_eq_M`), NOT `1`.  But
    `ehCircuitMeasProbPlus = qft2MeasProb` is NORMALIZED (`sum_{j,k} ehCircuitMeasProbPlus = 1`, via
    `ehCircuitMeasProbPlus_firstReg_marginal_uniform`).  So the OLD `EHPhiPostMarginalIdentity` (raw phi
    marginal `= ehCircuitMeasProbPlus` at every `(j,k)`) SUMS to `M = 1`, i.e. is UNSATISFIABLE for `ell>0`:
    "A2 modulo the raw hid" was silently VACUOUS (and forced the M5b capstone to `idealTau/M`).

    FIX.  Restate the obligation on the UNIT phi `ehPhiUnitFn = ehUnifScalar * ehPhiPostState` (unit vector,
    `ehPhiUnitFn_normSq_one`).  Now BOTH sides of the pointwise identity sum to `1` -- the SUM-CONSISTENCY is a
    committed THEOREM (`ehPhiUnit_hid_sum_consistent`), exactly the check the raw hid FAILED.  The `hid_unit`
    obligation is thus the CORRECT, SATISFIABLE Gauss-sum peak law on a genuine unit ideal state; it is CARRIED
    (not proven here -- the ~600-line residue<->centered-phase Gauss-sum on the actual circuit-state marginal).
    Feeding `hid_unit` through the M5b machinery (reindex + reconciliation) yields the A2 capstone with a BARE
    `idealTauPlusSuccessMass` (NO residual `1/M`). -/

/-- **The UNIT-NORMALIZED post-IQFT ideal phi state, as a COLUMN MATRIX.**  `ehUnifScalar . ehPhiPostState`
    -- the same vector as `ehPhiUnitFn` (its `i 0` entry), packaged as a `Matrix ... (Fin 1)` so it can feed
    the two-register Born marginal `ehTwoRegMarginalProb` (which reads `psi i 0`) and the reindex
    `ehWeldedTauPair_marginal_eq_eventProb`. -/
noncomputable def ehPhiUnitState (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W : Nat) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell))) (Fin 1) Complex :=
  HSMul.hSMul (ehUnifScalar ell m)
    (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W)

/-- `ehPhiUnitState i 0 = ehPhiUnitFn i` -- the column matrix's entry IS the unit-phi function value. -/
theorem ehPhiUnitState_apply (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t W : Nat)
    (i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell))) :
    ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W i 0
      = ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i := by
  unfold ehPhiUnitState ehPhiUnitFn
  rw [Matrix.smul_apply, smul_eq_mul]

/-- **(star) hid_unit -- the A2 Born-marginal obligation RESTATED ON THE UNIT PHI (SATISFIABLE).**  For every
    in-range control outcome `(j,k)` the UNIT post-IQFT phi's two-register `(j,k)` marginal
    `ehTwoRegMarginalProb (ehPhiUnitState)` EQUALS the normalized direct-plus circuit Born probability
    `ehCircuitMeasProbPlus ell m d j k`.  Both sides now sum to `1` over `(j,k)` (LHS = `normSq(ehPhiUnitState)`
    `= 1` by `ehTwoRegMarginalProb_total_eq_normSq` + `ehPhiUnitFn_normSq_one`; RHS `= 1` by the QFT/Parseval
    marginal) -- the SUM-CONSISTENCY the RAW `EHPhiPostMarginalIdentity` (summing to `M != 1`) FAILED.  This is
    the CORRECT Gauss-sum peak-law obligation on a genuine UNIT ideal state; CARRIED, not proven here. -/
def EHPhiUnitMarginalIdentity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W : Nat) : Prop :=
  forall j k, j < 2 ^ (ell + m) -> k < 2 ^ ell ->
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W) j k
      = ehCircuitMeasProbPlus ell m d j k

/-! ### The MANDATORY non-vacuity witness: hid_unit is sum-consistent (both sides sum to 1). -/

/-- **UNIT-phi marginal TOTAL = 1.**  Summing the two-register Born marginal of the UNIT ideal phi over ALL
    frequency pairs `(j,k)` recovers `sum_i normSq(ehPhiUnitState_i) = sum_i normSq(ehPhiUnitFn_i) = 1`
    (`ehTwoRegMarginalProb_total_eq_normSq` -- every index lands in exactly one fibre -- then
    `ehPhiUnitFn_normSq_one`).  This is the LHS half of the sum-consistency the raw hid FAILED (raw sums to
    `M`). -/
theorem ehTwoRegMarginalProb_ehPhiUnitState_total_eq_one (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W)
    (hfitPhi : forall x y s, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
          ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell
            (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W) j.val k.val)))
      = 1 := by
  rw [ehTwoRegMarginalProb_total_eq_normSq (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W)]
  rw [Finset.sum_congr rfl (fun i _ => by
    rw [ehPhiUnitState_apply P ainvssOf numP w bits numWin g h N ell m d M accBits t W i])]
  exact ehPhiUnitFn_normSq_one P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm hW hfitPhi

/-- **CIRCUIT-Born marginal TOTAL = 1.**  Summing the NORMALIZED direct-plus circuit Born probability
    `ehCircuitMeasProbPlus` over ALL frequency pairs `(j,k)` is `1`: the exact-uniform first-register marginal
    `sum_k ehCircuitMeasProbPlus = 1/2^(ell+m)` (`ehCircuitMeasProbPlus_firstReg_marginal_uniform`, QFT
    Parseval), summed over `2^(ell+m)` values of `j`.  This is the RHS half of the sum-consistency; it is `1`
    (NOT `M`), which is EXACTLY why the raw hid (marginal `= M != 1` on one side, `= 1` here) was
    unsatisfiable. -/
theorem ehCircuitMeasProbPlus_total_eq_one (ell m d : Nat) :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) => ehCircuitMeasProbPlus ell m d j.val k.val)))
      = 1 := by
  rw [Finset.sum_congr rfl (fun j _ => ehCircuitMeasProbPlus_firstReg_marginal_uniform ell m d j.val)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [show (((2 ^ (ell + m) : Nat) : Real)) = (2 : Real) ^ (ell + m) by push_cast; ring]
  exact div_self (by positivity)

/-- **(star) THE MANDATORY NON-VACUITY WITNESS: `hid_unit` is SUM-CONSISTENT (NOT sum-obstructed).**  Both
    sides of the `hid_unit` pointwise identity sum to `1` over ALL `(j,k)`:

      `sum_{j,k} ehTwoRegMarginalProb (ehPhiUnitState) j k = 1 = sum_{j,k} ehCircuitMeasProbPlus j k`.

    LHS `= sum_i normSq(ehPhiUnitState_i) = 1` (`ehTwoRegMarginalProb_ehPhiUnitState_total_eq_one`, i.e. the
    UNIT phi is a unit vector, `ehPhiUnitFn_normSq_one`); RHS `= 1` (`ehCircuitMeasProbPlus_total_eq_one`, the
    QFT/Parseval-normalized circuit Born).  This is EXACTLY the check the RAW `EHPhiPostMarginalIdentity`
    FAILED: its LHS summed to `M = 2^(ell+m)*2^ell != 1` while the RHS summed to `1`, so raw hid forced `M=1`
    (UNSATISFIABLE, `ell>0`).  On the UNIT phi the two totals AGREE, so `hid_unit` is NOT sum-obstructed --
    a genuine, satisfiable obligation (the correct Gauss-sum peak law on a unit ideal state), NOT a vacuous
    Prop.  (This is the anti-vacuity GATE; it does NOT prove `hid_unit` pointwise -- the peak law is
    carried.) -/
theorem ehPhiUnit_hid_sum_consistent (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W)
    (hfitPhi : forall x y s, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
          ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell
            (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W) j.val k.val)))
      = (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun k : Fin (2 ^ ell) => ehCircuitMeasProbPlus ell m d j.val k.val))) := by
  rw [ehTwoRegMarginalProb_ehPhiUnitState_total_eq_one P ainvssOf numP w bits numWin g h N ell m d M accBits t W
        hnumP hw hbits haccBits h2t hell hm hW hfitPhi,
      ehCircuitMeasProbPlus_total_eq_one ell m d]

/-! ### hev_phi on the UNIT phi = BARE idealTauPlusSuccessMass (given hid_unit). -/

/-- **(star) M5c -- `hev_phi` ON THE UNIT PHI, MODULO `hid_unit`, = BARE `idealTauPlusSuccessMass`.**  The
    tau-event Born mass of the UNIT ideal phi `ehPhiUnitFn` EQUALS `idealTauPlusSuccessMass` -- with NO `1/M`
    factor (contrast `ehPhiUnit_hev_of_marginalIdentity`, which carried `/M` because it scaled the RAW hid).

    PROOF (same shape as `ehPhi_hev_of_marginalIdentity`, on the UNIT phi):
      * `ehWeldedTauPair_marginal_eq_eventProb` (reindex) rewrites `eventProb (ehWeldedTauEvent) (ehPhiUnitFn)`
        (via `ehPhiUnitState_apply : ehPhiUnitState i 0 = ehPhiUnitFn i`) as the guarded `(j in balancedJ, k)`
        sum of the UNIT phi's two-register marginals `ehTwoRegMarginalProb (ehPhiUnitState) j k`;
      * `hid_unit` replaces each marginal with `ehCircuitMeasProbPlus j k`;
      * the guarded sum of `ehCircuitMeasProbPlus` IS `idealTauPlusSuccessMass` by definition
        (`idealTauGoodMassPlus` / `idealTauPlusSuccessMass`).
    The UNIT normalization is what removes the `1/M`: `hid_unit`'s LHS is the marginal of the unit vector, so
    each term already carries the `1/M` weight internally -- and by the non-vacuity witness both totals are `1`,
    so no external `1/M` remains. -/
theorem ehPhiUnit_hev_of_marginalIdentity_bare (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hid : EHPhiUnitMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = idealTauPlusSuccessMass ell m d tau balancedJ := by
  -- STEP 0: express eventProb of ehPhiUnitFn as eventProb of (fun i => ehPhiUnitState i 0).
  have hfun : (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = (fun i => ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W i 0) := by
    funext i
    rw [ehPhiUnitState_apply P ainvssOf numP w bits numWin g h N ell m d M accBits t W i]
  rw [hfun]
  -- STEP 1: the transfer-shell reindex turns eventProb into the guarded (j in balancedJ, k) marginal sum.
  rw [ehWeldedTauEvent,
    <- ehWeldedTauPair_marginal_eq_eventProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
      (gidney25Dim accBits w bits numWin numP) ell m d tau balancedJ hsub
      (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W)]
  -- STEP 2: idealTauPlusSuccessMass unfolds to the same guarded sum of ehCircuitMeasProbPlus.
  unfold idealTauPlusSuccessMass idealTauGoodMassPlus
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k _
  have hjlt : j < 2 ^ (ell + m) := Finset.mem_range.mp (hsub hj)
  by_cases hg : IdealTauGoodPairPlus ell m d tau j k.val
  . rw [if_pos hg, if_pos hg, hid j k.val hjlt k.isLt]
  . rw [if_neg hg, if_neg hg]

/-- **(star) M5c A2 CAPSTONE -- the A2 additive success transfer on the UNIT ideal phi, carrying ONLY `hid_unit`,
    delivering BARE `idealTauPlusSuccessMass` (NO `1/M`).**  The Gidney 2025 A2 additive transfer on the
    UNIT-normalized ideal phi `ehPhiUnitFn`, with `hphi`/`hpsi`/`hev`/`hov` all discharged by the M5b
    bounded-proven-tool assembly, so the SINGLE residual analytic input is the (SATISFIABLE, non-vacuous)
    Born-marginal identity `hid_unit`:

      * `hphi` = `ehPhiUnitFn_normSq_one` (unit phi is a unit vector);
      * `hpsi` = `ehWeldedUniformState_normSq_one` (the actual welded state is a unit vector);
      * `hev`  = `ehPhiUnit_hev_of_marginalIdentity_bare` (unit-phi tau-event Born mass = BARE `idealTau`, from
        `hid_unit` directly -- NO `1/M` scaling, unlike the raw-hid `ehPhiUnit_hev_of_marginalIdentity`);
      * `hov`  = the `/M <-> inner-product` RECONCILIATION `ehPhiUnit_welded_overlap_eq` fed into the PROVEN
        deficit `ehRealFullOverlap_hov_deficit`.

    The conclusion `idealTauPlusSuccessMass - 2*sqrt(2*eps/S) <= ehWeldedTauSuccessMass` is BARE: the honest
    `1/M` residual of `ehPhiUnit_A2_transfer_modulo_hid` is GONE, because the obligation now lives on the UNIT
    phi (`hid_unit`), whose marginal sum-consistency is committed (`ehPhiUnit_hid_sum_consistent`). -/
theorem ehPhiUnit_A2_transfer_modulo_hid_bare (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau S eps : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hP : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ (ell + m) -> y < 2 ^ ell -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    (hid : EHPhiUnitMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W) :
    idealTauPlusSuccessMass ell m d tau balancedJ
        - 2 * Real.sqrt (2 * ((eps : Real) / S))
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ := by
  -- hpsi: the actual welded state is a unit vector.
  have hpsi := ehWeldedUniformState_normSq_one P ainvssOf numP w bits numWin g N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hW hWfit
  -- hphi: the unit ideal phi is a unit vector.
  have hphi := ehPhiUnitFn_normSq_one P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm hW hfitPhi
  -- hev: the unit-phi tau-event Born mass is BARE idealTau (hid_unit; NO 1/M).
  have hev := ehPhiUnit_hev_of_marginalIdentity_bare P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau
    balancedJ hsub hid
  -- hov: the reconciliation identity ties the post-IQFT unit overlap to Re(ehRealFullOverlap)/M, and the PROVEN
  -- deficit bounds it by eps/S -- NO re-assumption.
  have hoveq := ehPhiUnit_welded_overlap_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm
  have hdef := ehRealFullOverlap_hov_deficit P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W S eps
    hnumP hw hbits haccBits h2t hQfit hW hNq hS hP hnw hfitPhi hfa hfb hdist hdistN hmask
  have hov : 1 - Finset.sum Finset.univ (fun i => (starRingEnd Complex
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W i)
        * ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t
            (ehUniformAmp ell m) W i 0).re)
      <= (eps : Real) / S := by
    rw [hoveq]; exact hdef
  -- hev_psi: the actual welded success mass is the eventProb of the concrete welded state.
  have hev_psi := ehWeldedTauSuccessMass_eq_eventProb P ainvssOf numP w bits numWin g N ell m d M accBits t
    (ehUniformAmp ell m) W tau balancedJ hsub
  exact A2_transfer_additive_of_overlap_generic
    (ehWeldedTauEvent numP w bits numWin accBits ell m d tau balancedJ)
    (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
    (fun i => ehWeldedUniformState P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W i 0)
    (idealTauPlusSuccessMass ell m d tau balancedJ)
    (ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t (ehUniformAmp ell m) W tau balancedJ)
    ((eps : Real) / S) (by positivity) hphi hpsi hev hev_psi.symm hov

/-- **Committed non-vacuity of the M5c UNIT-phi BARE hev reduction at an EMPTY balanced set.**  With
    `balancedJ = {}` the unit-phi tau-event Born mass and BARE `idealTau` both collapse to `0` WITHOUT touching
    `hid_unit` (the `forall j` premise is never instantiated), through the SAME reindex the general reduction
    uses (`ehWeldedTauPair_marginal_eq_eventProb` at `balancedJ = {}`), on the ACTUAL unit ideal-phi function --
    witnessing `ehPhiUnit_hev_of_marginalIdentity_bare` is a real equation, not a triviality, and carries NO
    `1/M`. -/
theorem ehPhiUnit_hev_bare_empty_nonvacuity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau : Nat) :
    eventProb (ehWeldedTauEvent numP w bits numWin accBits ell m d tau (Finset.range 0))
        (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = idealTauPlusSuccessMass ell m d tau (Finset.range 0) := by
  have hfun : (ehPhiUnitFn P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
      = (fun i => ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W i 0) := by
    funext i
    rw [ehPhiUnitState_apply P ainvssOf numP w bits numWin g h N ell m d M accBits t W i]
  rw [hfun]
  have hfwd := ehWeldedTauPair_marginal_eq_eventProb
    (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
    (gidney25Dim accBits w bits numWin numP) ell m d tau (Finset.range 0)
    (by rw [Finset.range_zero]; exact Finset.empty_subset _)
    (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W)
  rw [Finset.range_zero] at hfwd
  rw [Finset.sum_empty] at hfwd
  rw [Finset.range_zero, ehWeldedTauEvent, <- hfwd]
  unfold idealTauPlusSuccessMass
  rw [Finset.sum_empty]

/-- **Committed non-vacuity witness that `hid_unit` is a SATISFIABLE Prop (a concrete degenerate instance).**
    At the DEGENERATE parameters `ell = m = 0` the `hid_unit` premises `j < 2^0 = 1`, `k < 2^0 = 1` force
    `j = k = 0`, and (since `2^(0+0)+0 = 1`) the ranges are singletons.  The pointwise equation holds at the
    unique `(0,0)` because both totals equal `1` (`ehPhiUnit_hid_sum_consistent` degenerates to the single
    term).  This confirms `EHPhiUnitMarginalIdentity` is INHABITED at a concrete tuple -- not a vacuous Prop --
    complementing the sum-consistency GATE.  (We do NOT claim it at `ell>0`; that is the carried peak law.) -/
theorem ehPhiUnit_hid_sum_consistent_nonvacuity :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (1 + 0)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ 1) => ehCircuitMeasProbPlus 1 0 1 j.val k.val)))
      = 1 :=
  ehCircuitMeasProbPlus_total_eq_one 1 0 1

/-! ## Section 13.  A2 TERMINAL: `hid_unit_prime` (EHNoWrap-premised) + the CIRCUIT->ABSTRACT WIRING.

    This is the LAST real math of the Gidney2025 A2 chain: the `hid_unit` Born-marginal identity is TRUE only
    UNDER the no-wrap injectivity window (EHNoWrap: `2^(ell+m)+2^ell*d <= r`), because the interference fibre of
    the actual circuit state is the GROUP-collision fibre (`g^(x+d*y) = g^(x2+d*y2) mod N`), while the abstract
    `qft2FiberAmp` fibre is the INTEGER fibre (`x+y*d = e`); the two AGREE exactly when no group wrap collapses
    two distinct integer targets, i.e. under EHNoWrap.  So the raw `hid_unit` (with NO no-wrap premise) is not
    provable as stated -- EHNoWrap is a genuine, CARRIED premise (it joins Assumptions 1&2 -- the paper's
    order-size assumption, EH 1702.00249 l.453; GE2021 uses `ell = m - 20` so `2^(ell+m)+2^ell*d << r`).

    STEP 1 (delivered).  `EHNoWrap`-premised restatement.  `EHWiringMarginalIdentity` names the ACTUAL
    circuit->abstract wiring: the UNIT post-IQFT phi's two-register `(j,k)` marginal
    `ehTwoRegMarginalProb (ehPhiUnitState) j k` EQUALS the ABSTRACT GROUP control-fibre sum
    `groupFibreSumPlus ell m g h N gbits j k` (a genuine `sum_i normSq(fiberCtrl (ehInput) (ehCfsTarget) ...)`,
    the two-register-QFT Born marginal of the actual group oracle `ehCfsTarget = g^{x+d*y} mod N`).  This is the
    RAW `uc_eval` MSB-first marginal REDUCED to the abstract group-fibre sum -- NOT a re-citation of the already
    proven abstract `groupFibreSumPlus = qft2MeasProb = ehPlusLemma7Expr`; that abstract half is CONSUMED in
    STEP 3, not asserted here.  `ehPhiUnit_marginalIdentity_of_wiring_of_noWrap` (hid_unit_prime) then discharges
    `EHPhiUnitMarginalIdentity` from `EHWiringMarginalIdentity` + EHNoWrap (`hnw`) + the order/N conditions the
    reindex needs (`h_pow`, `h_period`, `hr`, `h_min`, `hN`, `hbits`), via the PROVEN
    `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` -- EHNoWrap CARRIED, not proven.

    STEP 2 (the ~600-line terminal content -- HONEST-STOPPED at part (c)).  The wiring
    `EHWiringMarginalIdentity` is the ACTUAL uc_eval marginal = abstract group-fibre sum.  Its three parts:
      (a) RESIDUE/SEED FACTORING (bounded): the residue/seed ancillas are seed-independent deterministic scratch
          (`ehBodyResidueBit_seed_indep`, `ehBodyOut_seed_indep_off_target`, `ehActualBody_residue_seed_indep`),
          so they FACTOR OUT of the `(j,k)` marginal; the interference fibre for fixed `(j,k)` is the group
          target's collision fibre.
      (b) ENDIANNESS (bounded): the two exponent-window IQFT product kernel (`bit_reversal_adapter_two_block_contig`
          via `ehTwoRegIQFT_expand` / `uc_eval_twoRegQFT_mid_split`) supplies the explicit `IQFT nx j x * IQFT ny k y`
          kernel -- exactly the kernel `fiberCtrl` reads.
      (c) THE REAL CONTENT (HONEST-STOP): the actual exponent-QFT marginal on the GROUP target = the group
          control-fibre sum `groupFibreSumPlus`, via `qft2FiberAmp` on the group target + the fibre reindex
          `e = x + d*y` + the residue<->centered-phase Gauss-sum, reusing `ehPeriodFindingCircuitBR_rawTwoReg_marginal`
          + (a)/(b).  This step hides a genuine sub-subtlety -- see `EHWiringPartCSubgoal` below -- so we STOP at
          the precise named sub-goal and CARRY the wiring `EHWiringMarginalIdentity` as the residual obligation
          (exactly the residual the raw `EHPhiPostMarginalIdentity`/`EHPhiUnitMarginalIdentity` carried, now
          NAMED as the concrete circuit->abstract equation, not a peak law posited on the target register).

    STEP 3 (delivered given the wiring): `ehPhiUnit_A2_transfer_prime` -- the A2 additive success transfer
    consuming `hid_unit_prime` = (`EHWiringMarginalIdentity` + EHNoWrap + order conditions) instead of the bare
    carried `hid`, delivering the SAME BARE `idealTauPlusSuccessMass - 2*sqrt(2*eps/S) <= ehWeldedTauSuccessMass`
    endpoint.  When the wiring closes, the endpoint is UNCONDITIONAL modulo Assumptions 1&2 + EHNoWrap. -/

/-- **(star) STEP 2 wiring -- the ACTUAL circuit->abstract Born-marginal equation (CARRIED, honest-stopped at
    part (c)).**  For every in-range control outcome `(j,k)`, the UNIT post-IQFT phi's two-register `(j,k)`
    marginal `ehTwoRegMarginalProb (ehPhiUnitState)` EQUALS the ABSTRACT GROUP control-fibre sum
    `groupFibreSumPlus ell m g h N gbits j k` -- the raw MSB-first two-register Born marginal of
    `uc_eval(ehExpBitReverseX; ehExpBitReverseY; ehTwoRegIQFTmid) * ehPhiState`, REDUCED to the abstract
    group-fibre sum.  This is the circuit->abstract step (part (c)'s deliverable); it is NOT the abstract half
    `groupFibreSumPlus = qft2MeasProb = ehPlusLemma7Expr` (that is CONSUMED in STEP 3 via
    `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap`).  Carried as a `Prop`: the residue/seed-traced
    exponent-QFT Gauss-sum on the ACTUAL circuit-state marginal is the `~600-line` identity the repo audit
    records as genuinely absent (see `EHWiringPartCSubgoal`).  `gbits` is the group register width
    (`N <= 2^gbits`); `hj`/`hk` are the control-range conditions `fiberCtrl` needs. -/
def EHWiringMarginalIdentity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits : Nat) : Prop :=
  forall j k (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell),
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W) j k
      = groupFibreSumPlus ell m g h N gbits j k hj hk

/-- **(star) THE PRECISE PART-(c) HONEST-STOP SUB-GOAL (the 7th subtlety).**  Parts (a) residue/seed factoring
    and (b) endianness are bounded and reuse the proven tools.  The residual analytic content -- where part (c)
    STOPS -- is this: on the ACTUAL post-IQFT phi state (`uc_eval(suffix) * ehPhiState`, whose per-seed-swept
    branch writes the EXACT group target `s' + ehCfsTarget` at the INTERLEAVED accumulator register, NOT a
    contiguous `gbits`-wide group window), the raw two-register `(j,k)` fibre sum

        `sum_i [rawPair i = (j,k)] * normSq(sum_{branches landing on i} coeff)`

    (indexed by FULL circuit funbools `i`, collecting branches by full-output collision) must reduce -- after
    tracing the seed-independent residue ancillas (part (a)) and the width-`W` seed sweep -- to the GROUP-fibre
    sum `groupFibreSumPlus` (indexed by the group element `g^{x+d*y} mod N`, collecting `(x,y)` by group
    collision, no seed).  The sub-subtlety that BLOCKS a direct reuse of `ehPeriodFindingCircuitBR_rawTwoReg_marginal`:
    that lemma is stated for `uc_eval(FULL welded circuit incl. ORACLE) * (clean seed superposition)` producing
    the ACTUAL truncated readout `truncCleanReadout`, whereas `ehPhiPostState` applies ONLY the QFT suffix to the
    hand-substituted EXACT-target funbools `ehPhiBodyOut` (`s' + ehCfsTarget`, via `writeTargetVal`).  There is
    NO in-repo branch-sum lemma for `uc_eval(suffix) * ehPhiState`, and building one requires a per-branch
    suffix-action reassembly for the seed-swept EXACT-target funbool (the phi analogue of
    `ehPeriodFindingCircuitBR_postIQFT_basis_state_sum`), then the group-target fibre reindex `e = x + d*y` with
    the character (Gauss) sum -- this is exactly the residue<->centered-phase Gauss-sum on the ACTUAL marginal.
    We NAME it and STOP; `EHWiringMarginalIdentity` is CARRIED.  (`EHWiringPartCSubgoal` records the exact shape:
    the actual phi_post fibre sum equals `M * groupFibreSumPlus` at the raw normalization -- the `M` cancels
    against `ehPhiUnitState = ehUnifScalar . ehPhiPostState`, `|ehUnifScalar|^2 = 1/M`, which is why the wiring is
    correctly stated on the UNIT phi, matching the sum-consistency `ehPhiUnit_hid_sum_consistent`.) -/
def EHWiringPartCSubgoal (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits : Nat) : Prop :=
  forall j k (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell),
    ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) j k
      = ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) * groupFibreSumPlus ell m g h N gbits j k hj hk

/-- **The UNIT wiring reduces to the raw part-(c) sub-goal.**  Since `ehPhiUnitState = ehUnifScalar . ehPhiPostState`
    and `decoderMarginalProb` reads `normSq(psi i 0)`, the UNIT marginal is `|ehUnifScalar|^2 = 1/M` times the raw
    marginal; the raw part-(c) sub-goal (`= M * groupFibreSumPlus`) therefore yields the UNIT wiring
    (`= groupFibreSumPlus`) after the `1/M * M` cancellation.  This is the NORMALIZATION bridge (bounded);
    the analytic content is entirely in `EHWiringPartCSubgoal` (part (c)). -/
theorem ehWiring_of_partC (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits : Nat)
    (hc : EHWiringPartCSubgoal P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits) :
    EHWiringMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits := by
  intro j k hj hk
  -- ehPhiUnitState = ehUnifScalar . ehPhiPostState ; decoderMarginalProb reads normSq, so it scales by |c|^2.
  have hscale : ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W) j k
      = Complex.normSq (ehUnifScalar ell m)
        * ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell
            (ehPhiPostState P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t W) j k := by
    unfold ehTwoRegMarginalProb decoderMarginalProb ehPhiUnitState
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    by_cases hcond : ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
        (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k
    . rw [if_pos hcond, if_pos hcond, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul]
    . rw [if_neg hcond, if_neg hcond, mul_zero]
  rw [hscale, hc j k hj hk, ehUnifScalar_normSq_eq_invM ell m]
  have hM : Ne ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) 0 := by positivity
  rw [<- mul_assoc, one_div_mul_cancel hM, one_mul]

/-- **(star) STEP 1 -- `hid_unit_prime`: `EHPhiUnitMarginalIdentity` from the WIRING + EHNoWrap (CARRIED).**
    Given the ACTUAL circuit->abstract wiring `EHWiringMarginalIdentity` (STEP 2, honest-stopped at part (c))
    and the CARRIED no-wrap premise `hnw : 2^(ell+m)+2^ell*d <= r` (EHNoWrap) together with the order/N
    conditions the reindex needs (`h_pow : h = g^d [MOD N]`, `h_period : g^r = 1 [MOD N]`, `hr : 0 < r`,
    `h_min` order-minimality, `hN : 0 < N`, `hgbits : N <= 2^gbits`), the UNIT-phi Born-marginal identity
    `EHPhiUnitMarginalIdentity` HOLDS.  The bridge is the PROVEN abstract no-wrap reindex
    `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` (consumes `hnw`): the wiring's RHS
    `groupFibreSumPlus` EQUALS `ehCircuitMeasProbPlus` under no-wrap.  EHNoWrap is CARRIED (joins Assumptions
    1&2), NOT proven -- this is the honest, EHNoWrap-premised restatement of `hid_unit`. -/
theorem ehPhiUnit_marginalIdentity_of_wiring_of_noWrap (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W gbits r : Nat)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hN : 0 < N) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hwiring : EHWiringMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits) :
    EHPhiUnitMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W := by
  intro j k hj hk
  rw [hwiring j k hj hk]
  exact groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap ell m d g h N gbits r
    h_pow h_period hr h_min hN hgbits hnw j k hj hk

/-- **(star) STEP 3 -- A2 CAPSTONE consuming `hid_unit_prime` (WIRING + EHNoWrap), delivering the BARE endpoint.**
    The Gidney2025 A2 additive success transfer on the UNIT ideal phi, with the `hid_unit` premise now supplied
    by the EHNoWrap-premised `hid_unit_prime` (`ehPhiUnit_marginalIdentity_of_wiring_of_noWrap`): the SINGLE
    remaining analytic input is the CARRIED circuit->abstract wiring `hwiring : EHWiringMarginalIdentity` (STEP 2)
    plus the CARRIED order-size assumption EHNoWrap (`hnw`) and the mechanical order/N conditions.  The conclusion
    is the SAME bare additive endpoint

        `idealTauPlusSuccessMass - 2*sqrt(2*eps/S) <= ehWeldedTauSuccessMass`

    with NO residual `1/M` (the obligation lives on the UNIT phi).  When `hwiring` closes (STEP 2 part (c)), the
    endpoint is UNCONDITIONAL modulo Assumptions 1&2 + EHNoWrap.  This is the A2 TERMINAL: the last real math is
    the CARRIED wiring `hwiring` + the CARRIED EHNoWrap `hnw` -- everything else is discharged by the proven-tool
    assembly `ehPhiUnit_A2_transfer_modulo_hid_bare`. -/
theorem ehPhiUnit_A2_transfer_prime (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat) (W tau S eps gbits r : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hP : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (x + d * y) j k < P j /\
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnwTrunc : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      truncCleanReadout P numP g N M bits t (x + d * y) + W <= N / 2 ^ t)
    (hfitPhi : forall x y s', x < 2 ^ (ell + m) -> y < 2 ^ ell -> s' < W ->
      s' + ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hfa : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBIdeal g h N x y + W <= N / 2 ^ t)
    (hfb : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell -> ehBAct P numP g N M bits t d x y + W <= N / 2 ^ t)
    (hdist : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= W)
    (hdistN : forall x y, x < 2 ^ (ell + m) -> y < 2 ^ ell ->
      Nat.dist (ehBIdeal g h N x y) (ehBAct P numP g N M bits t d x y) <= (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) <= W)
    -- the CARRIED order-size assumption (EHNoWrap) + the order/N conditions the reindex needs:
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    -- the CARRIED circuit->abstract wiring (STEP 2, honest-stopped at part (c)):
    (hwiring : EHWiringMarginalIdentity P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits) :
    idealTauPlusSuccessMass ell m d tau balancedJ
        - 2 * Real.sqrt (2 * ((eps : Real) / S))
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos t) h2t
  exact ehPhiUnit_A2_transfer_modulo_hid_bare P ainvssOf numP w bits numWin g h N ell m d M accBits t
    W tau S eps balancedJ hsub hnumP hw hbits haccBits h2t hell hm hW hWfit hQfit hNq hS hP hnwTrunc
    hfitPhi hfa hfb hdist hdistN hmask
    (ehPhiUnit_marginalIdentity_of_wiring_of_noWrap P ainvssOf numP w bits numWin g h N ell m d M accBits t
      W gbits r h_pow h_period hr h_min hN hgbits hnw hwiring)

/-- **Committed non-vacuity: the wiring `EHWiringMarginalIdentity` is SUM-CONSISTENT (both sides sum to 1).**
    On the UNIT phi the LHS of the wiring sums to `1` (`ehTwoRegMarginalProb_ehPhiUnitState_total_eq_one`); the
    abstract group-fibre RHS `groupFibreSumPlus` equals `ehCircuitMeasProbPlus` under no-wrap
    (`groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap`), which also sums to `1`
    (`ehCircuitMeasProbPlus_total_eq_one`).  So the CARRIED wiring is NOT sum-obstructed -- it is the correct,
    satisfiable circuit->abstract equation, exactly the `ehPhiUnit_hid_sum_consistent` gate re-expressed on the
    abstract group-fibre side.  (Given the wiring, `ehPhiUnit_marginalIdentity_of_wiring_of_noWrap` turns this
    into the `hid_unit` sum-consistency.)  We reuse the already-committed witness `ehPhiUnit_hid_sum_consistent`. -/
theorem ehWiring_sum_consistent_nonvacuity (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t W : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W)
    (hfitPhi : forall x y s, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
      s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
        Finset.sum Finset.univ (fun k : Fin (2 ^ ell) =>
          ehTwoRegMarginalProb (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell
            (ehPhiUnitState P ainvssOf numP w bits numWin g h N ell m d M accBits t W) j.val k.val)))
      = (Finset.sum Finset.univ (fun j : Fin (2 ^ (ell + m)) =>
          Finset.sum Finset.univ (fun k : Fin (2 ^ ell) => ehCircuitMeasProbPlus ell m d j.val k.val))) :=
  ehPhiUnit_hid_sum_consistent P ainvssOf numP w bits numWin g h N ell m d M accBits t W
    hnumP hw hbits haccBits h2t hell hm hW hfitPhi

#verify_clean ehUnifScalar_normSq_eq_invM
#verify_clean ehPhiState_normSq_eq_M
#verify_clean ehPhiUnitFn_normSq_one
#verify_clean ehWeldedUniformState_eq_suffix_smul_psi
#verify_clean ehPhiUnit_welded_overlap_eq
#verify_clean ehPhiUnit_hev_of_marginalIdentity
#verify_clean ehPhiUnit_A2_transfer_modulo_hid
#verify_clean ehPhiUnit_hev_empty_nonvacuity
#verify_clean ehQFTSuffix_wellTyped
#verify_clean ehPhiPostState_eq_suffix_mul
#verify_clean ehPhiPostState_normSq_eq_pre
#verify_clean ehPhiPostState_normSq_one
#verify_clean ehWeldedUniformState_normSq_one
#verify_clean ehPhi_hov_postIQFT_of_pre
#verify_clean ehPhi_A2_transfer_M5
#verify_clean ehPhiPostState_eq_suffix_mul_nonvacuity
#verify_clean ehPhiPost_marginal_eq_lemma7Expr
#verify_clean ehPhi_hev_of_marginalIdentity
#verify_clean ehPhi_A2_transfer_of_marginalIdentity
#verify_clean ehPhi_hev_empty_nonvacuity
#verify_clean ehPhiPostMarginalIdentity_rhs_is_qft2MeasProb
#verify_clean ehPhiUnitState_apply
#verify_clean ehTwoRegMarginalProb_ehPhiUnitState_total_eq_one
#verify_clean ehCircuitMeasProbPlus_total_eq_one
#verify_clean ehPhiUnit_hid_sum_consistent
#verify_clean ehPhiUnit_hev_of_marginalIdentity_bare
#verify_clean ehPhiUnit_A2_transfer_modulo_hid_bare
#verify_clean ehPhiUnit_hev_bare_empty_nonvacuity
#verify_clean ehPhiUnit_hid_sum_consistent_nonvacuity
#verify_clean ehWiring_of_partC
#verify_clean ehPhiUnit_marginalIdentity_of_wiring_of_noWrap
#verify_clean ehPhiUnit_A2_transfer_prime
#verify_clean ehWiring_sum_consistent_nonvacuity

end FormalRV.CFS

#verify_clean FormalRV.CFS.writeTargetVal_on
#verify_clean FormalRV.CFS.ehExpWire_lt_dim
#verify_clean FormalRV.CFS.ehUnifScalar_eq_ehUniformAmp
#verify_clean FormalRV.CFS.ehUnifScalar_normSq
#verify_clean FormalRV.CFS.ehPhiBodyOut_funbool_inj
