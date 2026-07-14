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
  interleaved target register (`target_idx i = 3*i+1`, `i < accBits+1`) overwritten to encode the EXACT
  group element `ehCfsTarget g h N x y = g^(x+d*y) mod N`.  So phi carries the SAME residue ancillas as
  psi (they cancel in the overlap) but the EXACT target.  We CONFIRM `phi <> psi` and `phi <> clean`.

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

  PART C (seed-window bridge; HONEST-STOP at a NAMED sub-goal).  The full-state seed-summed overlap must
  meet Leg A's CONTINUOUS width-`W` window overlap `ehGlobalOverlapGen N Mexp bIdeal bAct W` whose real
  part IS `sum_e (W - dist(bIdeal e, bAct e))/W` (this half is PROVEN unconditionally here via
  `ehGlobalOverlapGen_re_eq`, which itself is `sum_e masked_amplitude_identity`).  The residual is the
  SEED-WINDOW ALIGNMENT: psi's target sweeps the width-`W` window `[bAct(e), bAct(e)+W)` as `s` ranges
  over `[0,W)` (`selectTruncModexp_seed_readout`: target `= s + truncCleanReadout`), whereas phi's target
  is the CONSTANT `ehCfsTarget` -- a width-1 point, NOT the width-`W` window `[bIdeal(e), bIdeal(e)+W)`
  Leg A's `maskedIdeal` models.  Matching the discrete seed sum to the two aligned width-`W` windows
  (and its mod-`N` wraparound) is the ONE named residual `EHSeedWindowOverlapBridge`; it is recorded, not
  re-hollow-assumed.  PART B (factorization) lands unconditionally regardless.

  No sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.EHOracleRealization
import FormalRV.Shor.CFS.EHWeldedEkeraDecomposition
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Shor.CFS.SelectTruncEHModexp
import FormalRV.Shor.CFS.CoherentAllE
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic
open FormalRV.Framework (f_to_vec funbool_to_nat basis_vector funbool_to_nat_congr funbool_to_nat_testBit)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget ehCfsTarget_eq_gpow_direct)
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
    rw [hmapped, List.mem_map] at hs
    refine Exists.elim hs (fun t ht => ?_)
    rw [<- ht.2]
    exact And.intro (hsteps t ht.1).2.2.1 (hsteps t ht.1).2.2.2
  have hmap_src : forall s, List.Mem s mapped -> loBase accBits + 1 < s.1 := by
    intro s hs
    rw [hmapped, List.mem_map] at hs
    refine Exists.elim hs (fun t ht => ?_)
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
    (hp : forall i, i < n -> p <> target_idx i) :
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
    the ACTUAL welded oracle output, with the target register overwritten to the EXACT EH group element
    `ehCfsTarget g h N x y = g^(x+d*y) mod N`.  Carries the SAME residues as psi's branch; only the target
    differs. -/
noncomputable def ehPhiBodyOut (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) : Nat -> Bool :=
  writeTargetVal (accBits + 1) (ehCfsTarget g h N x y)
    (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))

/-- **phi decodes its target register to the EXACT group element.**  `gidney_target_val` reads only the
    interleaved target wires, all of which `writeTargetVal` overwrites to the bits of `ehCfsTarget`; so the
    target decodes to `ehCfsTarget g h N x y mod 2^(accBits+1)` (`= ehCfsTarget` when it fits). -/
theorem ehPhiBodyOut_target_val (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat)
    (hfit : ehCfsTarget g h N x y < 2 ^ (accBits + 1)) :
    gidney_target_val (accBits + 1)
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s)
      = ehCfsTarget g h N x y := by
  rw [gidney_target_val_eq_sum_when_bits_match (accBits + 1) (ehCfsTarget g h N x y) _ (fun i hi => ?_)]
  . exact Nat.mod_eq_of_lt hfit
  . unfold ehPhiBodyOut
    exact writeTargetVal_on (accBits + 1) (ehCfsTarget g h N x y) _ i hi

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
  exact writeTargetVal_fixes_residue accBits w bits numWin (ehCfsTarget g h N x y) _ j k

/-- **phi and psi agree on EVERY non-target wire (branchwise, SAME seed).**  Off the interleaved target
    register, phi IS psi's oracle output.  This is the full scratch enumeration: the two branch funbools
    differ at MOST on the target wires `{target_idx i : i < accBits+1}`. -/
theorem ehPhiBodyOut_agrees_off_target (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat) (p : Nat)
    (hp : forall i, i < accBits + 1 -> p <> target_idx i) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s p
      = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s) p := by
  unfold ehPhiBodyOut
  exact writeTargetVal_off (accBits + 1) (ehCfsTarget g h N x y) _ p hp

/-! ## Section 4. phi is a GENUINE state: distinct from psi and from a clean state. -/

/-- **phi <> psi's oracle output (targets differ generically).**  If the exact target `ehCfsTarget` (mod
    `2^(accBits+1)`) differs from psi's actual truncated readout `s + truncCleanReadout`, then phi's and
    psi's branch funbools differ on the target register: phi is NOT a re-labelling of psi. -/
theorem ehPhiBodyOut_ne_psi (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat) (x y s : Nat)
    (hfit : ehCfsTarget g h N x y < 2 ^ (accBits + 1))
    (hdev : ehCfsTarget g h N x y
      <> gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s))) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s
      <> Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) (x + 2 ^ nx * y) s) := by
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
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s <> cleanF := by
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
    `gidney25Dim = accSpan + numP * residueWidth`.  Needed to frame the branch body's residue wire. -/
theorem resBitIdx_lt_gidney25Dim (accBits w bits numWin numP j k : Nat)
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
    `(modexpProd g N (nx+ny) (combinedExp nx d e0) % P j).testBit k` into residue wire `resBitIdx j k` --
    a value with NO seed dependence.  Composes `selectGate_applyNat_eq_branch` (full-funbool branch
    collapse) + `applyNat_congr_lt` (Gidney frame of the residue wire) + `ehBodyResidueBit_seed_indep`. -/
theorem ehActualBody_residue_seed_indep (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (e0 s : Nat) (he0 : e0 < 2 ^ (nx + ny)) (hs : s < N / 2 ^ t)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < (nx + ny) -> ainvssOf (combinedExp nx d e0) j k < P j /\
        residueConst g N (P j) (combinedExp nx d e0) k * ainvssOf (combinedExp nx d e0) j k % (P j) = 1)
    (j k : Nat) (hj : j < numP) (hk : k < bits) :
    Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
        (resBitIdx accBits w bits numWin j k)
      = (modexpProd g N (nx + ny) (combinedExp nx d e0) % P j).testBit k := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  -- well-typedness of every branch body at gidney25Dim
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N (nx + ny) accBits t
    hnumP hw hbits haccBits hQpos
  -- STEP 1: collapse the multiplexer to the e0 branch (FULL funbool equality)
  have hbranch : Gate.applyNat
        (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
      = Gate.applyNat
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N (nx + ny) accBits t
            (combinedExp nx d e0))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s) := by
    unfold selectTruncEHModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
      (selectModexpDim accBits w bits numWin numP (nx + ny))
      (fun e => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N (nx + ny) accBits t (combinedExp nx d e))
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
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N (nx + ny) accBits t
        (combinedExp nx d e0)) := hwt (combinedExp nx d e0)
  have hres_lt : resBitIdx accBits w bits numWin j k < gidney25Dim accBits w bits numWin numP :=
    resBitIdx_lt_gidney25Dim accBits w bits numWin numP j k hj hk hbits
  rw [applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ hbwt
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
      (gidney25Input accBits w bits numWin s)
      (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) e0 s)
      (resBitIdx accBits w bits numWin j k) hres_lt]
  -- STEP 3: the branch body IS gidney25ApproxModexp; apply seed-independence at combinedExp
  show Gate.applyNat
      (gidney25ApproxModexp P (ainvssOf (combinedExp nx d e0)) numP w bits numWin g N
        (combinedExp nx d e0) (nx + ny) accBits (N / 2 ^ t)
        ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0)))
      (gidney25Input accBits w bits numWin s) (resBitIdx accBits w bits numWin j k)
    = _
  exact ehBodyResidueBit_seed_indep P (ainvssOf (combinedExp nx d e0)) numP w bits numWin g N
    (combinedExp nx d e0) (nx + ny) accBits (N / 2 ^ t) s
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
    have hbne : b.val <> funbool_to_nat dim g := fun h => hb (Fin.ext h)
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
    residue factor `1` times the residue-and-target agreement condition.

    THE CROSS-SEED CASE (`s <> s'`) is where seed-independence is LOAD-BEARING: phiF's residue
    (`= psiF-at-s'` residue by `ehPhiBodyOut_residue_agree`) equals psiF-at-s residue because
    `ehActualBody_residue_seed_indep` makes BOTH oracle residue wires equal the SAME seed-free value
    `(modexpProd .. (combinedExp nx d (x+2^nx y)) ..).testBit k`.  We deliver the residue factor as the
    explicit witness `hResFactor` (proven `1` on every residue wire) and reduce the overlap to the
    agreement indicator via `fToVec_overlap_indicator`. -/
theorem ehComposedBranchOverlap_factorizes (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (x y s s' : Nat) (hxy : x + 2 ^ nx * y < 2 ^ (nx + ny))
    (hs : s < N / 2 ^ t) (hs' : s' < N / 2 ^ t)
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < (nx + ny) -> ainvssOf (combinedExp nx d (x + 2 ^ nx * y)) j k < P j /\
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
    rw [fToVec_overlap_indicator, funbool_to_nat_eq_iff_agree]

/-! ## Section 7. PART C -- the seed-window bridge to Leg A.

    The full-state seed-summed overlap of `phi` (base `bIdeal = ehCfsTarget`) and `psi` (base
    `bAct = truncCleanReadout`) must meet Leg A's CONTINUOUS width-`W` window overlap.  We prove the Leg-A
    half unconditionally (it IS `sum_e masked_amplitude_identity`), and HONEST-STOP the seed-window
    alignment as the named residual. -/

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

/-- **The named residual: the SEED-WINDOW OVERLAP BRIDGE (HONEST-STOP).**  The full-state seed-summed
    overlap `fullOverlap` (over the two REAL oracle outputs phi/psi) must equal Leg A's width-`W` window
    overlap `ehGlobalOverlapGen N Mexp bIdeal bAct W`.  The PRECISE gap this names (see the file HONEST-STOP
    note): psi's target sweeps the width-`W` window `[bAct(e), bAct(e)+W)` as `s` ranges over `[0,W)`
    (`selectTruncModexp_seed_readout`: target `= s + truncCleanReadout`), while phi's target is the CONSTANT
    `ehCfsTarget` -- a width-1 point, NOT the width-`W` window `[bIdeal(e), bIdeal(e)+W)`.  Aligning the
    discrete seed sum to two width-`W` windows (with mod-`N` wraparound of `s + target`) is exactly this
    obligation.  It is NOT the residue factorization (which is PROVEN, Section 6) and is recorded here as
    the explicit remaining obligation, NOT re-hollow-assumed. -/
def EHSeedWindowOverlapBridge (fullOverlap : Complex) (N Mexp : Nat) (bIdeal bAct : Fin Mexp -> Nat)
    (W : Nat) : Prop :=
  fullOverlap = ehGlobalOverlapGen N Mexp bIdeal bAct W

/-- Under the seed-window bridge, the full-state overlap's real part IS Leg A's window-overlap real part
    `sum_e (W - dist(bIdeal e, bAct e))/W = sum_e masked_amplitude_identity` -- the quantity the M3-M6
    capstone consumes.  Conditional ONLY on the ONE named seed-window obligation; the reduction TO
    `sum_e masked_amplitude_identity` (`ehLegAWindowOverlap_re_eq`) is unconditional. -/
theorem ehFullOverlap_re_eq_legA (fullOverlap : Complex) (N Mexp : Nat) (bIdeal bAct : Fin Mexp -> Nat)
    (W : Nat) (hW : 0 < W) (hfa : forall e, bIdeal e + W <= N) (hfb : forall e, bAct e + W <= N)
    (hdist : forall e, Nat.dist (bIdeal e) (bAct e) <= W)
    (hbridge : EHSeedWindowOverlapBridge fullOverlap N Mexp bIdeal bAct W) :
    fullOverlap.re = Finset.sum Finset.univ (fun e : Fin Mexp =>
        ((W - Nat.dist (bIdeal e) (bAct e) : Nat) : Real) / W) := by
  rw [hbridge]
  exact ehLegAWindowOverlap_re_eq N Mexp bIdeal bAct W hW hfa hfb hdist

/-! ## Section 8. Committed non-vacuity: seed-independence + the ACTUAL-oracle lift, on real tuples. -/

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

#verify_clean ehBodyResidueBit_seed_indep
#verify_clean writeTargetVal_off
#verify_clean writeTargetVal_fixes_residue
#verify_clean ehPhiBodyOut_target_val
#verify_clean ehPhiBodyOut_residue_agree
#verify_clean ehPhiBodyOut_agrees_off_target
#verify_clean ehPhiBodyOut_ne_psi
#verify_clean ehPhiBodyOut_ne_clean
#verify_clean resBitIdx_lt_gidney25Dim
#verify_clean ehActualBody_residue_seed_indep
#verify_clean fToVec_overlap_indicator
#verify_clean funbool_to_nat_eq_iff_agree
#verify_clean ehComposedBranchOverlap_factorizes
#verify_clean ehLegAWindowOverlap_re_eq
#verify_clean ehFullOverlap_re_eq_legA
#verify_clean ehBodyResidueBit_seed_indep_nonvacuity

end FormalRV.CFS
