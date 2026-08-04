/-
  FormalRV.Shor.CFS.EHWiringPhiCharSumClose -- closing the SHARPENED M2 core `EHWiringPhiCharSum`.

  Target: prove `EHWiringPhiCharSum` (EHWiringPeakLaw.lean), the residue/seed/character-sum residual with
  STEP A already discharged.  On the `(j,k)` fibre the physical phi fibre sum (over the seed-swept
  interleaved exact-target funbools) must be repartitioned into the abstract group control-fibre
  `groupFibreSumPlus`.

  DE-RISK-ORDERED.  This leaf file banks the moderate/reuse lemmas (L3 group-reindex injectivity under
  EHNoWrap, L4 seed-sweep single-hit injectivity, L6 seed-sweep normalization) as genuine reusable building
  blocks, and HONEST-STOPS at the deeply-coupled residue<->centered-phase Gauss-sum + seed/residue partial
  trace that constitutes the residual crux (see the final section for the precise sub-goal + verdict).

  No sorry/admit/axiom/native_decide.  Pure ASCII.
-/
import FormalRV.Shor.CFS.EHWiringPeakLaw
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

set_option autoImplicit false

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework (funbool_to_nat nat_to_funbool)
open FormalRV.SQIRPort (IQFT_matrix)
open FormalRV.CFS.EHDirectPlusNoWrapReindex
  (groupFibreSumPlus rhoOfPlus rhoOfPlus_lt rhoOfPlus_cast)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.CFS.EHNoWrapInterval (int_eq_of_modEq_of_window)
open FormalRV.CFS.GroupResidue (gpow_mod_eq_injective_on_residues_of_minimal)

/-! ## L3. Group-reindex injectivity under EHNoWrap (MODERATE, REUSE).

    Under the plus no-wrap window `2^(ell+m) + 2^ell*d <= r`, the map `e |-> g^(e mod r) mod N` is
    injective on the exponent window `[0, 2^(ell+m) + 2^ell*d)`.  DIRECT REUSE of the injectivity block
    inside `groupFibreSumPlus_eq_ehCircuitMeasProbPlus_of_noWrap` (the `grpIdxPlus`-injective-on-`ehEPlus`
    obligation): `gpow_mod_eq_injective_on_residues_of_minimal` on the residues + `int_eq_of_modEq_of_window`
    on the window. -/
theorem eh_group_reindex_injective_under_noWrap
    (ell m d g N r : Nat) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1))
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (a b : Nat) (ha : a < 2 ^ (ell + m) + 2 ^ ell * d) (hb : b < 2 ^ (ell + m) + 2 ^ ell * d)
    (hval : g ^ (a % r) % N = g ^ (b % r) % N) : a = b := by
  -- residues equal via the minimal-order injectivity on residues
  have hamod : a % r < r := Nat.mod_lt _ hr
  have hbmod : b % r < r := Nat.mod_lt _ hr
  have hres : a % r = b % r :=
    gpow_mod_eq_injective_on_residues_of_minimal g r N h_period hr h_min (a % r) (b % r) hamod hbmod hval
  -- a = b via the window (|a - b| < r) + a == b [ZMOD r]
  have hmodZ : Int.ModEq (r : Int) (a : Int) (b : Int) := by
    have hc : ((a % r : Nat) : Int) = ((b % r : Nat) : Int) := by exact_mod_cast hres
    rw [Int.natCast_mod, Int.natCast_mod] at hc
    exact hc
  have haZ : (a : Int) < (2 : Int) ^ (ell + m) + 2 ^ ell * (d : Int) := by exact_mod_cast ha
  have hbZ : (b : Int) < (2 : Int) ^ (ell + m) + 2 ^ ell * (d : Int) := by exact_mod_cast hb
  have hrZ : ((2 : Int) ^ (ell + m) + 2 ^ ell * (d : Int)) <= (r : Int) := by exact_mod_cast hnw
  have ha0 : (0 : Int) <= (a : Int) := Int.natCast_nonneg a
  have hb0 : (0 : Int) <= (b : Int) := Int.natCast_nonneg b
  have hwin : |(a : Int) - (b : Int)| < (r : Int) := by
    rw [abs_lt]; constructor <;> linarith
  have := int_eq_of_modEq_of_window (r : Int) (a : Int) (b : Int) hmodZ hwin
  exact_mod_cast this

#verify_clean eh_group_reindex_injective_under_noWrap

/-! ## L6. Seed-sweep normalization (MODERATE, mechanical).

    The uniform phi seed amplitude `ehAmp W = 1/sqrt W` satisfies `normSq(ehAmp W) * W = 1` (for `0 < W`),
    so summing a SEED-INDEPENDENT coefficient `ehAmp W * A` over the `W` seeds collapses the seed sweep to a
    single `normSq A`.  This is the seed-collapse used to strip the seed register from the physical fibre
    sum (a `Finset.sum_const` after the seed-independence + `Complex.normSq_mul`). -/
theorem eh_ehAmp_normSq_mul_W (W : Nat) (hW : 0 < W) :
    Complex.normSq (ehAmp W) * (W : Real) = 1 := by
  unfold ehAmp
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  field_simp

/-- **Seed-sweep collapse.**  For a SEED-INDEPENDENT complex `A`, summing `normSq(ehAmp W * A)` over the `W`
    seeds `[0,W)` gives `normSq A` (the `1/W` weight cancels the `W`-fold multiplicity).  Mechanical
    (`Complex.normSq_mul` + `Finset.sum_const` + `eh_ehAmp_normSq_mul_W`). -/
theorem eh_seed_sum_gives_normalization (W : Nat) (hW : 0 < W) (A : Complex) :
    (Finset.sum (Finset.range W) (fun _ : Nat => Complex.normSq (ehAmp W * A))) = Complex.normSq A := by
  rw [Finset.sum_const, Finset.card_range, Complex.normSq_mul, nsmul_eq_mul]
  rw [show (W : Real) * (Complex.normSq (ehAmp W) * Complex.normSq A)
        = (Complex.normSq (ehAmp W) * (W : Real)) * Complex.normSq A by ring,
      eh_ehAmp_normSq_mul_W W hW, one_mul]

#verify_clean eh_ehAmp_normSq_mul_W
#verify_clean eh_seed_sum_gives_normalization

/-! ## L4. Seed-sweep index injectivity (MODERATE).

    For a FIXED input `(x,y)` and FIXED Fourier outcome `(j',k')`, the branch-index map
    `s' |-> ehPhiBranchIdx (x,y,s',j',k')` is injective on the fit window: distinct in-range seeds
    `s1, s2 < 2^(accBits+1) - ehCfsTarget` produce distinct target-register values
    `(s' + ehCfsTarget) mod 2^(accBits+1)`, hence distinct funbools, hence distinct indices.  The two
    exponent windows (`j',k'`) and the residue/scratch (function of `e = x+d*y`) are seed-INDEPENDENT, so the
    seed only moves the target register -- exactly the seed-collapse the repartition consumes.  Reuses
    `funbool_to_nat_eq_iff_agree` (funbool injectivity) + `ehPhiBodyOut_target_bit` (target reads
    `(s'+ehCfsTarget).testBit i`) + `gidney_target_val_eq_sum_when_bits_match`. -/
theorem eh_seed_sweep_index_injective (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (x : Fin (2 ^ nx)) (y : Fin (2 ^ ny)) (jf : Prod (Fin (2 ^ nx)) (Fin (2 ^ ny)))
    (s1 s2 : Nat)
    (hs1 : s1 + ehCfsTarget g h N x.val y.val < 2 ^ (accBits + 1))
    (hs2 : s2 + ehCfsTarget g h N x.val y.val < 2 ^ (accBits + 1))
    (heq : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t (x, y, s1, jf)
      = ehPhiBranchIdx P ainvssOf numP w bits numWin g h N nx ny d M accBits t (x, y, s2, jf)) :
    s1 = s2 := by
  -- unfold the branch index: funbool_to_nat sel (ehOverwriteTwo gid nx ny (ehPhiBodyOut ... x y s') j' k')
  unfold ehPhiBranchIdx at heq
  -- funbool agreement at every wire < sel
  have hag := (funbool_to_nat_eq_iff_agree (selectModexpDim accBits w bits numWin numP (nx + ny)) _ _).mp heq
  -- read the target register: for each i < accBits+1, the two funbools agree at target_idx i,
  -- and there ehOverwriteTwo = ehPhiBodyOut (target wire < gid), = (s'+ehCfsTarget).testBit i.
  have htgt : forall i, i < accBits + 1 ->
      (s1 + ehCfsTarget g h N x.val y.val).testBit i = (s2 + ehCfsTarget g h N x.val y.val).testBit i := by
    intro i hi
    have hti : target_idx i < gidney25Dim accBits w bits numWin numP :=
      target_idx_lt_gidney25Dim accBits w bits numWin numP i hi
    have hlt : target_idx i < selectModexpDim accBits w bits numWin numP (nx + ny) := by
      unfold selectModexpDim; omega
    have hp := hag (target_idx i) hlt
    -- ehOverwriteTwo at a wire < gid returns the underlying funbool value.
    rw [show ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny
              (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s1)
              jf.1.val jf.2.val (target_idx i)
            = ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s1
                (target_idx i) from by
          simp only [ehOverwriteTwo]; rw [if_pos hti],
        show ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) nx ny
              (ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s2)
              jf.1.val jf.2.val (target_idx i)
            = ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s2
                (target_idx i) from by
          simp only [ehOverwriteTwo]; rw [if_pos hti]] at hp
    rw [ehPhiBodyOut_target_bit P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s1 i hi,
        ehPhiBodyOut_target_bit P ainvssOf numP w bits numWin g h N nx ny d M accBits t x.val y.val s2 i hi]
      at hp
    exact hp
  -- equal testBits on [0, accBits+1) + both < 2^(accBits+1) give equal target sums, hence s1 = s2.
  have hsum : s1 + ehCfsTarget g h N x.val y.val = s2 + ehCfsTarget g h N x.val y.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < accBits + 1
    . exact htgt i hi
    . rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  omega

#verify_clean eh_seed_sweep_index_injective

/-! ## L-SCR. The DATA/SCRATCH/TARGET slice of `ehPhiBodyOut` is a clean function of `(combinedExp, seed)`.

    This GENERALIZES the residue-slice lemma `ehActualBody_residue_seed_indep` from `resBitIdx` to an
    ARBITRARY interior wire `p < gidney25Dim`, and adds the exterior (high-scratch) region.  The engine is the
    SAME three-step collapse used for the residue slice:
      1. `selectGate_applyNat_eq_branch` -- collapse the multiplexer to the `combinedExp` branch body,
      2. `applyNat_congr_lt` -- frame the interior wire from the seed input to the clean Gidney input,
    after which the branch body is LITERALLY `gidney25ApproxModexp` at `combinedExp nx d e0` applied to
    `gidney25Input ... s` -- a function of `(combinedExp, s)` with NO raw-input `e0 = x + 2^nx*y` dependence.

    STANDING SCRATCH ENUMERATION (accounted for below):
      * `[0, gidney25Dim)` -- data/scratch/target/residue: value = `gidney25ApproxModexp (combinedExp)` on
        `gidney25Input s` (Region 1, this lemma);
      * `[gidney25Dim, gidney25Dim + (nx+ny))` -- the two exponent windows: OVERWRITTEN by `ehOverwriteTwo`
        with `(j,k)`, EXCLUDED here (not read from `ehPhiBodyOut`);
      * `[gidney25Dim + (nx+ny), selectModexpDim)` -- high scratch: input `false`, branch body avoids it
        (well-typed at `gidney25Dim`), output `false` (Region 3, `ehPhiBodyOut_high_false` below). -/

/-- **Region-1 frame: the actual EH oracle output on a wire `< gidney25Dim` is
    `gidney25ApproxModexp (combinedExp nx d e0)` on the clean seeded Gidney input.**  The multiplexer
    collapses to the `e0` branch (`selectGate_applyNat_eq_branch`) whose body is `selectTruncModexpBodyOf ...
    (combinedExp nx d e0) = gidney25ApproxModexp ... (combinedExp nx d e0)`, then the interior wire is framed
    (`applyNat_congr_lt`) from `selectTruncSeedInput ... e0 s` (which AGREES with `gidney25Input ... s` on
    `[0, gidney25Dim)`) to `gidney25Input ... s`.  The RHS carries NO raw `e0`: only `combinedExp nx d e0`
    and the seed `s`.  Needs ONLY well-typedness of the branch bodies (`hnumP,hw,hbits,haccBits,hQpos`); the
    residue-value hypotheses `hP` are NOT required (this is a pure framing identity). -/
theorem ehActualBody_interior_frame (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (hQpos : 0 < N / 2 ^ t)
    (e0 s : Nat) (he0 : e0 < 2 ^ (nx + ny))
    (p : Nat) (hp : p < gidney25Dim accBits w bits numWin numP) :
    Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s) p
      = Gate.applyNat
          (gidney25ApproxModexp P (ainvssOf (combinedExp nx d e0)) numP w bits numWin g N
            (combinedExp nx d e0) M accBits (N / 2 ^ t)
            ((truncSteps P numP N bits t).filter (fun ss => ss.2.2 != 0)))
          (gidney25Input accBits w bits numWin s) p := by
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  -- STEP 1: collapse the multiplexer to the e0 branch (FULL funbool equality).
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
  -- STEP 2: frame the interior wire (< gidney25Dim) from the seed input to gidney25Input s.
  have hbwt : Gate.WellTyped (gidney25Dim accBits w bits numWin numP)
      (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t
        (combinedExp nx d e0)) := hwt (combinedExp nx d e0)
  rw [FormalRV.Arithmetic.applyNat_congr_lt (gidney25Dim accBits w bits numWin numP) _ hbwt
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s)
      (gidney25Input accBits w bits numWin s)
      (selectTruncSeedInput_agree accBits w bits numWin numP (nx + ny) e0 s)
      p hp]
  -- STEP 3: the branch body IS gidney25ApproxModexp at combinedExp.
  rfl

/-- **Region-3 (high scratch): the actual EH oracle output is `false` at every wire
    `>= gidney25Dim + (nx+ny)`.**  The multiplexer collapses to the `e0` branch
    (`selectGate_applyNat_eq_branch`), whose body (`selectTruncModexpBodyOf ... (combinedExp)`) is well-typed
    at `gidney25Dim`, hence AVOIDS every wire `>= gidney25Dim` (`wellTyped_avoids` + `applyNat_avoids`); so the
    output equals the input `selectTruncSeedInput ... e0 s`, which is `false` at every wire
    `>= gidney25Dim + (nx+ny)` (`selectTruncSeedInput` third branch).  The guard's lowering ancillas in
    `[gidney25Dim+(nx+ny), gidney25Dim+2*(nx+ny))` are restored to `false` by the FOLD collapse itself, so this
    region carries NO input/exponent dependence. -/
theorem ehActualBody_high_false (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (hQpos : 0 < N / 2 ^ t)
    (e0 s : Nat) (he0 : e0 < 2 ^ (nx + ny))
    (p : Nat) (hp : gidney25Dim accBits w bits numWin numP + (nx + ny) <= p) :
    Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e0 s) p = false := by
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  -- STEP 1: collapse the multiplexer to the e0 branch (FULL funbool equality).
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
  -- STEP 2: the body avoids `p >= gidney25Dim`, so the output = input = false there.
  rw [applyNat_avoids p _ _
      (wellTyped_avoids (gidney25Dim accBits w bits numWin numP) p (by omega) _
        (hwt (combinedExp nx d e0)))]
  -- STEP 3: the seed input is false at `p >= gidney25Dim + (nx+ny)`.
  simp only [selectTruncSeedInput]
  rw [if_neg (by omega), if_neg (by omega)]

/-! ## L-SCR (the GO). `ehPhiBodyOut` at ANY non-exponent-window wire is a clean function of
    `(combinedExp, seed, ehCfsTarget)` -- NO raw-input `x + 2^nx*y` dependence.

    Two phi branches `(x,y,s)` and `(x',y',s')` with equal combined exponent, equal seed, and equal group
    element (`ehCfsTarget`) agree on `ehPhiBodyOut` at every wire `p` that is NOT an exponent window
    (`p < gidney25Dim`, i.e. data/scratch/target/residue, OR `gidney25Dim + (nx+ny) <= p`, i.e. high scratch).
    This is the go/no-go: EVERY such wire is accounted for and is a function of `(combinedExp, seed)` (given
    equal group element for the target register), so the cheap injOn route SURVIVES -- no raw-input wire. -/
theorem ehPhiBodyOut_dataScratch_eq_of_combinedExp (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (hQpos : 0 < N / 2 ^ t)
    (x y s x' y' s' : Nat) (hx : x + 2 ^ nx * y < 2 ^ (nx + ny)) (hx' : x' + 2 ^ nx * y' < 2 ^ (nx + ny))
    (hcomb : combinedExp nx d (x + 2 ^ nx * y) = combinedExp nx d (x' + 2 ^ nx * y'))
    (hseed : s = s')
    (hgrp : ehCfsTarget g h N x y = ehCfsTarget g h N x' y')
    (p : Nat)
    (hpwire : p < gidney25Dim accBits w bits numWin numP
      \/ gidney25Dim accBits w bits numWin numP + (nx + ny) <= p) :
    ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x y s p
      = ehPhiBodyOut P ainvssOf numP w bits numWin g h N nx ny d M accBits t x' y' s' p := by
  subst hseed
  rcases hpwire with hlt | hge
  . -- Region 1: p < gidney25Dim.  writeTargetVal splits into target / non-target sub-cases.
    unfold ehPhiBodyOut writeTargetVal
    by_cases htgt : p % 3 = 1 /\ p / 3 < accBits + 1
    . -- target wire: value = (s + ehCfsTarget).testBit (p/3); equal by equal seed + equal group element.
      rw [if_pos htgt, if_pos htgt, hgrp]
    . -- non-target interior wire: framed to gidney25ApproxModexp (combinedExp) on gidney25Input s.
      rw [if_neg htgt, if_neg htgt,
          ehActualBody_interior_frame P ainvssOf numP w bits numWin g N nx ny d M accBits t
            hnumP hw hbits haccBits hQpos (x + 2 ^ nx * y) s hx p hlt,
          ehActualBody_interior_frame P ainvssOf numP w bits numWin g N nx ny d M accBits t
            hnumP hw hbits haccBits hQpos (x' + 2 ^ nx * y') s hx' p hlt,
          hcomb]
  . -- Region 3: p >= gidney25Dim + (nx+ny).  Both sides are false (high scratch).
    have hnt : forall i, i < accBits + 1 -> Ne p (target_idx i) := by
      intro i hi
      have h1 : target_idx i < accSpan accBits := by
        unfold target_idx accSpan loBase adder_n_qubits; omega
      have h2 : accSpan accBits <= gidney25Dim accBits w bits numWin numP := by
        unfold gidney25Dim; exact Nat.le_add_right _ _
      omega
    unfold ehPhiBodyOut
    rw [writeTargetVal_off (accBits + 1) _ _ p hnt, writeTargetVal_off (accBits + 1) _ _ p hnt,
        ehActualBody_high_false P ainvssOf numP w bits numWin g N nx ny d M accBits t
          hnumP hw hbits haccBits hQpos (x + 2 ^ nx * y) s hx p hge,
        ehActualBody_high_false P ainvssOf numP w bits numWin g N nx ny d M accBits t
          hnumP hw hbits haccBits hQpos (x' + 2 ^ nx * y') s hx' p hge]

/-! ## L-DET. The phi branch index is DETERMINED by `(j,k,seed,group element)` under EHNoWrap.

    Under EHNoWrap the group element `g^(x+d*y) mod N` is INJECTIVE in the in-window combined exponent
    (`eh_group_reindex_injective_under_noWrap`), so equal group element (`ehCfsTarget`) forces equal
    `x + d*y`, hence equal `combinedExp` (`ehCombinedExp_eq_of_group_eq`).  Feeding that + equal seed + equal
    group element into L-SCR (data/scratch/target agree) and the overwritten `(j,k)` exponent windows
    (agree because `(j',k')=(j,k)` from the branch labels), the two `ehOverwriteTwo` funbools agree on
    `[0, selectModexpDim)`, hence the `ehPhiBranchIdx` (their `funbool_to_nat`) are equal. -/

/-- **Equal group element `=> equal combined exponent`, under EHNoWrap.**  With `h == g^d [MOD N]`, minimal
    order `r` window `2^(ell+m) + 2^ell*d <= r`, and `x,x' < 2^(ell+m)`, `y,y' < 2^ell`,
    `ehCfsTarget g h N x y = ehCfsTarget g h N x' y'` forces `x + d*y = x' + d*y'` (hence equal
    `combinedExp (ell+m) d (x + 2^(ell+m)*y)`).  `ehCfsTarget = g^(x+d*y) % N = g^((x+d*y) % r) % N`
    (`h == g^d`, `g^r == 1` mod N), then `eh_group_reindex_injective_under_noWrap` on the window `x + d*y <
    2^(ell+m) + 2^ell*d`. -/
theorem ehCombinedExp_eq_of_group_eq
    (ell m d g h N r : Nat) (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1)
    (hr : 0 < r) (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1))
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (x y x' y' : Nat) (hx : x < 2 ^ (ell + m)) (hy : y < 2 ^ ell)
    (hx' : x' < 2 ^ (ell + m)) (hy' : y' < 2 ^ ell)
    (hgrp : ehCfsTarget g h N x y = ehCfsTarget g h N x' y') :
    x + d * y = x' + d * y' := by
  -- ehCfsTarget = g^(x+d*y) % N = g^((x+d*y) % r) % N
  have hge : g ^ (x + d * y) % N = g ^ (x' + d * y') % N := by
    rw [<- FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d x y h_pow,
        <- FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d x' y' h_pow]; exact hgrp
  have hmod : g ^ ((x + d * y) % r) % N = g ^ ((x' + d * y') % r) % N := by
    have e1 : g ^ ((x + d * y) % r) % N = g ^ (x + d * y) % N :=
      (FormalRV.CFS.GroupResidue.gpow_modEq_gpow_mod g r N h_period (x + d * y)).symm
    have e2 : g ^ ((x' + d * y') % r) % N = g ^ (x' + d * y') % N :=
      (FormalRV.CFS.GroupResidue.gpow_modEq_gpow_mod g r N h_period (x' + d * y')).symm
    rw [e1, e2]; exact hge
  -- window: x + d*y < 2^(ell+m) + 2^ell*d
  have hwin : forall a b : Nat, a < 2 ^ (ell + m) -> b < 2 ^ ell ->
      a + d * b < 2 ^ (ell + m) + 2 ^ ell * d := by
    intro a b ha hb
    have hdb : d * b <= 2 ^ ell * d := by
      calc d * b <= d * 2 ^ ell := Nat.mul_le_mul_left d (by omega)
        _ = 2 ^ ell * d := Nat.mul_comm d (2 ^ ell)
    omega
  exact eh_group_reindex_injective_under_noWrap ell m d g N r h_period hr h_min hnw
    (x + d * y) (x' + d * y') (hwin x y hx hy) (hwin x' y' hx' hy') hmod

/-- **(star) L-DET.  Same `(j,k)`, same seed, same group element `=> equal phi branch index.**  Two phi
    branches `a, b` with equal Fourier outcomes (`a.j'=b.j'`, `a.k'=b.k'`), equal seed (`a.s=b.s`), and equal
    group element (`ehCfsTarget a.x a.y = ehCfsTarget b.x b.y`) have equal `ehPhiBranchIdx`.  On the exponent
    windows `ehOverwriteTwo` writes the (equal) `(j',k')`; off them it is `ehPhiBodyOut`, which L-SCR proves
    agrees given equal combined exponent (from the group element via `ehCombinedExp_eq_of_group_eq` under
    EHNoWrap) + equal seed + equal group element.  Hence the two overwritten funbools agree on
    `[0, selectModexpDim)`, so their `funbool_to_nat` (the branch indices) are equal. -/
theorem ehPhiBranchIdx_determined_by_e (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t r : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (hQpos : 0 < N / 2 ^ t)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1))
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (a b : EHPhiBranch (ell + m) ell)
    (hj : a.2.2.2.1 = b.2.2.2.1) (hk : a.2.2.2.2 = b.2.2.2.2) (hs : a.2.2.1 = b.2.2.1)
    (hgrp : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val) :
    ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
      = ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t b := by
  -- combined exponents agree (group element injectivity under EHNoWrap)
  have hcomb0 : a.1.val + d * a.2.1.val = b.1.val + d * b.2.1.val :=
    ehCombinedExp_eq_of_group_eq ell m d g h N r h_pow h_period hr h_min hnw
      a.1.val a.2.1.val b.1.val b.2.1.val a.1.isLt a.2.1.isLt b.1.isLt b.2.1.isLt hgrp
  -- input encodings fit the (nx+ny)-bit exponent register
  have hpow : (2 : Nat) ^ ((ell + m) + ell) = 2 ^ (ell + m) * 2 ^ ell := pow_add 2 (ell + m) ell
  have hpair : forall (u v : Nat), u < 2 ^ (ell + m) -> v < 2 ^ ell ->
      u + 2 ^ (ell + m) * v < 2 ^ ((ell + m) + ell) := by
    intro u v hu hv
    have hstep : u + 2 ^ (ell + m) * v < 2 ^ (ell + m) * 2 ^ ell := by
      calc u + 2 ^ (ell + m) * v
          < 2 ^ (ell + m) + 2 ^ (ell + m) * v := by omega
        _ = 2 ^ (ell + m) * (v + 1) := by ring
        _ <= 2 ^ (ell + m) * 2 ^ ell := Nat.mul_le_mul_left _ (by omega)
    rw [hpow]; exact hstep
  have hax : a.1.val + 2 ^ (ell + m) * a.2.1.val < 2 ^ ((ell + m) + ell) :=
    hpair a.1.val a.2.1.val a.1.isLt a.2.1.isLt
  have hbx : b.1.val + 2 ^ (ell + m) * b.2.1.val < 2 ^ ((ell + m) + ell) :=
    hpair b.1.val b.2.1.val b.1.isLt b.2.1.isLt
  -- combinedExp equal via combinedExp_encode
  have hcomb : combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)
      = combinedExp (ell + m) d (b.1.val + 2 ^ (ell + m) * b.2.1.val) := by
    rw [combinedExp_encode (ell + m) d a.1.val a.2.1.val a.1.isLt,
        combinedExp_encode (ell + m) d b.1.val b.2.1.val b.1.isLt]; exact hcomb0
  -- reduce to funbool agreement on [0, selectModexpDim)
  unfold ehPhiBranchIdx
  apply funbool_to_nat_congr
  intro p hp
  unfold ehOverwriteTwo
  by_cases h1 : p < gidney25Dim accBits w bits numWin numP
  . -- interior/data wire: ehOverwriteTwo = ehPhiBodyOut; L-SCR (Region 1)
    rw [if_pos h1, if_pos h1]
    exact ehPhiBodyOut_dataScratch_eq_of_combinedExp P ainvssOf numP w bits numWin g h N (ell + m) ell
      d M accBits t hnumP hw hbits haccBits hQpos a.1.val a.2.1.val a.2.2.1 b.1.val b.2.1.val b.2.2.1
      hax hbx hcomb hs hgrp p (Or.inl h1)
  . by_cases h2 : p < gidney25Dim accBits w bits numWin numP + (ell + m)
    . -- x-window: nat_to_funbool of j' = j'' (equal Fourier outcome)
      rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, hj]
    . by_cases h3 : p < gidney25Dim accBits w bits numWin numP + (ell + m) + ell
      . -- y-window: nat_to_funbool of k' = k'' (equal Fourier outcome)
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_pos h3, if_pos h3, hk]
      . -- high scratch: ehOverwriteTwo = ehPhiBodyOut; L-SCR (Region 3)
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]
        exact ehPhiBodyOut_dataScratch_eq_of_combinedExp P ainvssOf numP w bits numWin g h N (ell + m)
          ell d M accBits t hnumP hw hbits haccBits hQpos a.1.val a.2.1.val a.2.2.1 b.1.val b.2.1.val
          b.2.2.1 hax hbx hcomb hs hgrp p (Or.inr (by omega))

/-! ## The SHARPEST remaining sub-goal (HONEST-STOP): the seed/residue partial trace + residue Gauss-sum.

    STEP 0 verdict (collision-safety): the group reindex `e |-> g^(e mod r) mod N` IS injective on the
    exponent window `[0, 2^(ell+m) + 2^ell*d)` under EHNoWrap (`eh_group_reindex_injective_under_noWrap`,
    proven above), so distinct in-window exponents `e = x + d*y` never collide on the group element -- the
    reindex (S2) is SAFE.  What remains is NOT a collision obstruction but the genuinely-analytic
    partial-trace + character-sum identity the repo already names as the absent ~600-line core:

      * (S1) collapse the `s'` seed sweep (weight `ehAmp W = 1/sqrt W`, W-fold; the seed-collapse arithmetic
        `eh_seed_sum_gives_normalization` + the per-input single-hit `eh_seed_sweep_index_injective` are
        proven above) AND the interleaved residue register onto the bare group element `ehCfsTarget x y`, so
        the FINE full-funbool fibre `i : Fin(2^selectModexpDim)` coarsens to the group fibre
        `i : Fin(2^gbits)`;
      * (S2) reindex the residue register onto the exponent `e = x + d*y` (safe by the injectivity above) and
        run the residue<->centered-phase Gauss (character) sum that turns the IQFT product kernel into the
        group control-fibre amplitude of `groupFibreSumPlus`, producing the `M = 2^(ell+m)*2^ell`
        normalization.

    ROUND-1/2 PROGRESS (this file): the CHEAP-injOn `<=` direction is now FULLY CLOSED.
      * L-SCR (`ehPhiBodyOut_dataScratch_eq_of_combinedExp`): two phi branches with equal combined exponent,
        equal seed, equal group element agree on `ehPhiBodyOut` at EVERY non-exponent-window wire.  The FULL
        scratch enumeration is discharged -- Region 1 `[0, gidney25Dim)` (data/scratch/target/residue) via
        `ehActualBody_interior_frame` (multiplexer collapse + interior frame to
        `gidney25ApproxModexp (combinedExp)` on `gidney25Input s`), Region 3 high scratch via
        `ehActualBody_high_false` (branch body avoids `>= gidney25Dim`, input `false`).  GO-VERDICT: NO scratch
        wire depends on the raw input `x + 2^nx*y`; every wire is a clean function of `(combinedExp, seed)`
        (given equal group element for the target).
      * L-DET (`ehPhiBranchIdx_determined_by_e`): same `(j,k)`, same seed, same group element `=> equal
        ehPhiBranchIdx` (group `=> combinedExp` via `ehCombinedExp_eq_of_group_eq` + L-SCR on the funbool).

    WHAT REMAINS (the expensive terminus, the CONVERSE direction): the repartition of the LHS `sum_i` into
    (group element) x (seed) cells needs the map `(G, s) |-> i` to be INJECTIVE, i.e. the CONVERSE of L-DET:
    `ehPhiBranchIdx a = ehPhiBranchIdx b => (ehCfsTarget a, seed a) = (ehCfsTarget b, seed b)`.  This is NOT
    provable within `EHWiringPhiCharSum`'s hypotheses: two branches with the SAME index share the same
    residue wires (`resBitIdx j k = (modexpProd(e) mod P_j).testBit k`, seed-independent) and the same target
    read `s + g^e mod N`; but the target alone only gives `s_a + G_a = s_b + G_b` (a SINGLE equation coupling
    seed and group), and separating `G` from `s` requires recovering `G = g^e mod N` from the per-window
    residues `modexpProd(e) mod P_j` -- the CRT reconstruction `residue_modexp_via_crt`, which needs the prime
    family's primality/coprimality/`N^m <= prod P_j` hypotheses that `EHWiringPhiCharSum` does NOT carry.
    Equivalently this is the residue<->centered-phase Gauss (character) sum on the ACTUAL circuit-state
    marginal -- the ~600-line analytic core the repo names -- carried (with EHNoWrap) as the honest-stop
    `def : Prop` `EHWiringPhiCharSum`.  Its exact goal state (after `intro j k hj hk hnw`) is:

      sum_{i : Fin 2^selectModexpDim}
          [ ehRawPairVal ... i = j + 2^(ell+m)*k ] *
          normSq( sum_{a in ehBranchSet (ell+m) ell W, ehPhiBranchIdx a = i}
                    ehAmp W * IQFT_matrix (ell+m) <j> a.1 * IQFT_matrix ell <k> a.2.1 )
        = 2^(ell+m) * 2^ell * groupFibreSumPlus ell m g h N gbits j k hj hk

    NON-VACUITY: this `def : Prop` already ships a COMMITTED non-vacuity witness in EHWiringPeakLaw --
    `ehWiringPhiCharSum_sum_consistent` proves BOTH sides sum to `M = 2^(ell+m)*2^ell` over all `(j,k)` (it is
    a genuine, satisfiable, sum-consistent equation, not sum-obstructed).  See also
    `ehCharSumLHS_eq_rawMarginal` (its LHS per-fibre equals the RAW phi Born marginal).  The reusable lemmas
    here (L3 group reindex injectivity, L4 seed-sweep single-hit injectivity, L6 seed-sweep normalization,
    L-SCR data/scratch/target agreement, L-DET forward determination) are the de-risked building blocks; the
    coupled residue<->centered-phase character sum (the CONVERSE determination) is NOT proven here. -/

/-! ## ROUND-3. The CONVERSE (CRT injectivity): same fibre index => same group element.

    The repartition of the LHS `sum_i` into (group element G) x (seed s) cells needs the CONVERSE of
    L-DET: `ehPhiBranchIdx a = ehPhiBranchIdx b => ehCfsTarget a = ehCfsTarget b` (the fibre map must be
    INJECTIVE onto the group element, else two distinct group elements could collide on one funbool i and
    interfere in the LHS normSq but not the RHS).  Prior rounds correctly found this needs recovering
    `g^E mod N` from the residue wires -- CRT reconstruction -- which needs Gidney **Assumption 1** (the
    pairwise-coprime prime family `P_j` with `prod P_j = L >= N^m`) together with the RNS/CFS
    multiplier-invertibility side condition `EHResidueSide` (each `residueConst` a unit mod its residue prime;
    a companion to Assumption 1, NOT the paper's empirical Assumption 2 -- see the `EHResidueSide` docstring).
    Those are added here explicitly (the endpoint stays "unconditional modulo Assumption 1 + the RNS-invertibility
    side condition + EHNoWrap", with the paper's Assumption 2 entering the wider endpoint via the deviation
    inputs).  The CRT tool is `rns_recover` / `residue_modexp_via_crt` (`ResidueNumberSystem.lean`,
    `Reconstruction.lean`).

    STEP 1 (residue wires from the index).  For `j < numP`, `k < bits`, the residue wire
    `resBitIdx accBits w bits numWin j k` of `ehPhiBranchIdx a` reads
    `(modexpProd g N M (combinedExp (ell+m) d (a.x + 2^(ell+m)*a.y)) % P j).testBit k` -- a SEED-INDEPENDENT
    function of the combined exponent.  (`ehOverwriteTwo` = `ehPhiBodyOut` at an interior wire, then
    `ehPhiBodyOut_residue_agree` + `ehActualBody_residue_seed_indep`.) -/

/-- The residue wire `resBitIdx accBits w bits numWin j k` (for `j < numP`, `k < bits`) lies strictly
    below the Gidney dimension.  Inline copy (the public `resBitIdx_lt_gidney25Dim` lives in a heavy sibling
    module; keeping this file-local avoids the import). -/
theorem resBitIdx_lt_gidney25Dim_close (accBits w bits numWin numP j k : Nat)
    (hj : j < numP) (hk : k < bits) (hbits : numWin * w = bits) :
    resBitIdx accBits w bits numWin j k < gidney25Dim accBits w bits numWin numP := by
  unfold resBitIdx gidney25Dim residueWidth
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

/-- **STEP 1: the residue wire of a phi branch's overwritten funbool reads the modexp-product residue bit.**
    For a branch `a = (x,y,s,j',k')` with `x + 2^(ell+m)*y < 2^((ell+m)+ell)`, `s < N/2^t`, and the
    residue-const inverse conditions `hP` at `combinedExp (ell+m) d (x + 2^(ell+m)*y)`, the residue wire
    `resBitIdx ... j k` (`j < numP`, `k < bits`) of the branch's `ehOverwriteTwo(...)` funbool holds
    `(modexpProd g N M (combinedExp (ell+m) d (x + 2^(ell+m)*y)) % P j).testBit k`.  SEED-INDEPENDENT
    (`ehOverwriteTwo` = `ehPhiBodyOut` at the interior residue wire, then `ehPhiBodyOut_residue_agree` +
    `ehActualBody_residue_seed_indep`).  This is the residue read the CRT converse consumes. -/
theorem ehBranchFunbool_resBit (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (a : EHPhiBranch (ell + m) ell)
    (hax : a.1.val + 2 ^ (ell + m) * a.2.1.val < 2 ^ ((ell + m) + ell)) (hs : a.2.2.1 < N / 2 ^ t)
    (hP : forall jj, jj < numP -> 1 < P jj /\ 2 * P jj <= 2 ^ bits /\
      forall kk, kk < M -> ainvssOf (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) jj kk < P jj /\
        residueConst g N (P jj) (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) kk
          * ainvssOf (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) jj kk % (P jj) = 1)
    (j k : Nat) (hj : j < numP) (hk : k < bits) :
    ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) (ell + m) ell
        (ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
          a.1.val a.2.1.val a.2.2.1)
        a.2.2.2.1.val a.2.2.2.2.val (resBitIdx accBits w bits numWin j k)
      = (modexpProd g N M (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) % P j).testBit k := by
  -- resBitIdx < gidney25Dim (residue wire is interior)
  have hres_lt : resBitIdx accBits w bits numWin j k < gidney25Dim accBits w bits numWin numP :=
    resBitIdx_lt_gidney25Dim_close accBits w bits numWin numP j k hj hk hbits
  -- ehOverwriteTwo = ehPhiBodyOut at the interior residue wire
  rw [show ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) (ell + m) ell
            (ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
              a.1.val a.2.1.val a.2.2.1)
            a.2.2.2.1.val a.2.2.2.2.val (resBitIdx accBits w bits numWin j k)
          = ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
              a.1.val a.2.1.val a.2.2.1 (resBitIdx accBits w bits numWin j k) from by
        simp only [ehOverwriteTwo]; rw [if_pos hres_lt]]
  -- ehPhiBodyOut residue = actual oracle residue = modexp-product residue bit
  rw [ehPhiBodyOut_residue_agree P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
        a.1.val a.2.1.val a.2.2.1 j k]
  exact ehActualBody_residue_seed_indep P ainvssOf numP w bits numWin g N (ell + m) ell d M accBits t
    hnumP hw hbits haccBits h2t hQfit (a.1.val + 2 ^ (ell + m) * a.2.1.val) a.2.2.1 hax hs hP j k hj hk

/-! ## ROUND-3 STEP 2. The CRT converse: same branch index => same group element.

    Under Gidney **Assumption 1** (pairwise-coprime prime family `P_j`, `prod_j P_j = L >= N^M`) and the
    modexp-register-fit `E = x + d*y < 2^M`, equal branch indices force equal group elements
    `ehCfsTarget`.  Chain: equal indices => (funbool agreement) equal residue wires => (bit uniqueness,
    `P_j < 2^bits`) equal residue vector `(modexpProd(E) % P_j)_j` => (CRT `modEq_prod_of_forall`) equal
    `modexpProd(E) % L` => equal `% L % N` => (`residue_modexp_exact` + `E < 2^M` + `h == g^d`) equal
    `ehCfsTarget`. -/

/-- **The RNS/CFS multiplier-invertibility side condition** over the whole exponent window: for every
    combined-exponent input `e` and every prime index `jj < numP`, the residue prime `P_jj` is `> 1`, fits
    (`2*P_jj <= 2^bits`), and the reconstruction inverse `ainvssOf` is a genuine modular inverse of the residue
    constant `residueConst g N (P_jj) e kk` mod `P_jj` (i.e. `residueConst * ainvssOf % P_jj = 1`).  This says
    each per-step residue multiplier is a UNIT mod its residue prime -- exactly the in-place-uncompute
    precondition documented at `ResidueGate.lean:19` ("the multipliers are units mod the residue prime"), a
    COMPANION to Assumption 1's coprime prime family (both are number-theoretic design preconditions on the
    RNS/CRT layer).

    NOTE.  This is NOT the paper's Assumption 2.  Gidney 2025 Assumption 2 (main.tex l.788) is the EMPIRICAL
    masked-period-finding degradation model, carried elsewhere in the repo as
    `GidneyAssumption2MaskedPeriodFinding` (`EHMaskedPeriodFinding.lean:59-70`); in this endpoint it enters via
    the deviation/masking inputs (`hdistN`, `hmask`, `hdist`), NOT here.  `EHResidueSide` is `hP`
    (the residue-inverse precondition) re-quantified over the combined exponent `e`.

    QUANTIFIER NOTE (honest disclosure).  `EHResidueSide` is stated over ALL `e : Nat` for uniformity, but the
    CRT converse `ehCfsTarget_eq_of_branchIdx_eq` only ever CONSUMES it at the achievable combined exponent
    `e = combinedExp (ell+m) d (x + 2^(ell+m)*y) = x + d*y` with `x < 2^(ell+m)`, `y < 2^ell` (and once at
    `e = 0` for the prime-fit facts).  Restricting the binder to `e < 2^M` is sound in principle (the consumers
    already carry `x + d*y < 2^M`), but is deliberately NOT done here: it would thread an extra `e < 2^M`
    obligation through the whole CRT chain (`ehBranchFunbool_resBit`, `ehBranch_eq_of_branchIdx_eq`,
    `ehInner_fibre_eq_ehFiberK`, `ehCharSum_fibre_eq`, both headlines) for no correctness gain.  The
    over-quantification is thus disclosed rather than removed. -/
def EHResidueSide (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP bits g N M : Nat) : Prop :=
  forall e, forall jj, jj < numP -> 1 < P jj /\ 2 * P jj <= 2 ^ bits /\
    forall kk, kk < M -> ainvssOf e jj kk < P jj /\
      residueConst g N (P jj) e kk * ainvssOf e jj kk % (P jj) = 1

/-- **STEP 2 (the CRT converse).**  Under Assumption 1 (`hco` pairwise-coprime, `hLp` product `= L`,
    `hN`/`hM`/`hLN` giving `modexpProd < L`), the RNS/CFS multiplier-invertibility side condition (`hside`,
    each `residueConst` a unit mod its residue prime -- NOT the paper's Assumption 2), the modexp-fit
    `E < 2^M` for both branches, and `h == g^d [MOD N]`, equal branch indices force equal group elements:
    `ehPhiBranchIdx a = ehPhiBranchIdx b => ehCfsTarget g h N a.x a.y = ehCfsTarget g h N b.x b.y`.  This is
    the converse of the forward `ehPhiBranchIdx_determined_by_e` that the seed/group repartition consumes. -/
theorem ehCfsTarget_eq_of_branchIdx_eq (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hco : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
    (h_pow : Nat.ModEq N h (g ^ d))
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (a b : EHPhiBranch (ell + m) ell)
    (hax : a.1.val + 2 ^ (ell + m) * a.2.1.val < 2 ^ ((ell + m) + ell))
    (hbx : b.1.val + 2 ^ (ell + m) * b.2.1.val < 2 ^ ((ell + m) + ell))
    (hsa : a.2.2.1 < N / 2 ^ t) (hsb : b.2.2.1 < N / 2 ^ t)
    (hEa : a.1.val + d * a.2.1.val < 2 ^ M) (hEb : b.1.val + d * b.2.1.val < 2 ^ M)
    (hidx : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
      = ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t b) :
    ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val := by
  -- combinedExp of each branch encode = x + d*y
  have hea : combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val) = a.1.val + d * a.2.1.val :=
    combinedExp_encode (ell + m) d a.1.val a.2.1.val a.1.isLt
  have heb : combinedExp (ell + m) d (b.1.val + 2 ^ (ell + m) * b.2.1.val) = b.1.val + d * b.2.1.val :=
    combinedExp_encode (ell + m) d b.1.val b.2.1.val b.1.isLt
  -- funbool agreement from index equality
  have hag := (funbool_to_nat_eq_iff_agree (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
    _ _).mp hidx
  -- STEP 1 applied to both branches: residue wires read the modexp-product residue bit
  set Ea := a.1.val + d * a.2.1.val with hEadef
  set Eb := b.1.val + d * b.2.1.val with hEbdef
  have hPa : forall jj, jj < numP -> 1 < P jj /\ 2 * P jj <= 2 ^ bits /\
      forall kk, kk < M -> ainvssOf (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) jj kk < P jj /\
        residueConst g N (P jj) (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) kk
          * ainvssOf (combinedExp (ell + m) d (a.1.val + 2 ^ (ell + m) * a.2.1.val)) jj kk % (P jj) = 1 :=
    fun jj hjj => hside _ jj hjj
  have hPb : forall jj, jj < numP -> 1 < P jj /\ 2 * P jj <= 2 ^ bits /\
      forall kk, kk < M -> ainvssOf (combinedExp (ell + m) d (b.1.val + 2 ^ (ell + m) * b.2.1.val)) jj kk < P jj /\
        residueConst g N (P jj) (combinedExp (ell + m) d (b.1.val + 2 ^ (ell + m) * b.2.1.val)) kk
          * ainvssOf (combinedExp (ell + m) d (b.1.val + 2 ^ (ell + m) * b.2.1.val)) jj kk % (P jj) = 1 :=
    fun jj hjj => hside _ jj hjj
  -- equal residue vectors: for each j < numP, modexpProd(Ea) % P j = modexpProd(Eb) % P j
  have hres : forall jf : Fin numP,
      modexpProd g N M Ea % P jf.val = modexpProd g N M Eb % P jf.val := by
    intro jf
    -- equal residue bits for all k < bits
    have hbit : forall k, k < bits ->
        (modexpProd g N M Ea % P jf.val).testBit k = (modexpProd g N M Eb % P jf.val).testBit k := by
      intro k hk
      have hlt_sel : resBitIdx accBits w bits numWin jf.val k
          < selectModexpDim accBits w bits numWin numP ((ell + m) + ell) := by
        have := resBitIdx_lt_gidney25Dim_close accBits w bits numWin numP jf.val k jf.isLt hk hbits
        unfold selectModexpDim; omega
      have hp := hag (resBitIdx accBits w bits numWin jf.val k) hlt_sel
      unfold ehPhiBranchIdx at hp
      rw [ehBranchFunbool_resBit P ainvssOf numP w bits numWin g h N ell m d M accBits t
            hnumP hw hbits haccBits h2t hQfit a hax hsa hPa jf.val k jf.isLt hk,
          ehBranchFunbool_resBit P ainvssOf numP w bits numWin g h N ell m d M accBits t
            hnumP hw hbits haccBits h2t hQfit b hbx hsb hPb jf.val k jf.isLt hk] at hp
      rw [<- hea, <- heb]; exact hp
    -- bit-uniqueness: both residues < P j <= 2^bits (from 2*P j <= 2^bits)
    have hPj := (hside 0 jf.val jf.isLt)
    have hPjfit : P jf.val < 2 ^ bits := by omega
    have hra : modexpProd g N M Ea % P jf.val < 2 ^ bits :=
      Nat.lt_trans (Nat.mod_lt _ (by omega)) hPjfit
    have hrb : modexpProd g N M Eb % P jf.val < 2 ^ bits :=
      Nat.lt_trans (Nat.mod_lt _ (by omega)) hPjfit
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    . exact hbit i hi
    . rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hra (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  -- CRT: equal residues => equal modexpProd % L => equal % L % N
  have hmod : Nat.ModEq L (modexpProd g N M Ea) (modexpProd g N M Eb) := by
    rw [<- hLp]
    exact FormalRV.CFS.modEq_prod_of_forall (fun i : Fin numP => P i.val) hco _ _ (fun i => hres i)
  have hLNa : modexpProd g N M Ea < L := lt_of_lt_of_le (modexpProd_lt_pow g Ea hN hM) hLN
  have hLNb : modexpProd g N M Eb < L := lt_of_lt_of_le (modexpProd_lt_pow g Eb hN hM) hLN
  -- both = ehCfsTarget of their own branch (residue_modexp_exact + E < 2^M + h == g^d)
  have hta : modexpProd g N M Ea % L % N = ehCfsTarget g h N a.1.val a.2.1.val := by
    rw [FormalRV.CFS.residue_modexp_exact g Ea N L M hLNa, hEadef, Nat.mod_eq_of_lt hEa,
        FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d a.1.val a.2.1.val h_pow]
  have htb : modexpProd g N M Eb % L % N = ehCfsTarget g h N b.1.val b.2.1.val := by
    rw [FormalRV.CFS.residue_modexp_exact g Eb N L M hLNb, hEbdef, Nat.mod_eq_of_lt hEb,
        FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d b.1.val b.2.1.val h_pow]
  rw [<- hta, <- htb]
  rw [Nat.ModEq] at hmod
  rw [hmod]

/-- **Full converse: same branch index => same group element, seed, and Fourier outcome.**  Combines
    `ehCfsTarget_eq_of_branchIdx_eq` (group element, via CRT) with `ehPhiBranchIdx_rawPair` (Fourier
    outcome, from the two exponent windows) and `ehPhiBodyOut_target_bit` (seed, from the target register +
    equal group element + fit).  This is the complete converse of `ehPhiBranchIdx_determined_by_e`. -/
theorem ehBranch_eq_of_branchIdx_eq (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hco : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
    (h_pow : Nat.ModEq N h (g ^ d))
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (a b : EHPhiBranch (ell + m) ell)
    (hax : a.1.val + 2 ^ (ell + m) * a.2.1.val < 2 ^ ((ell + m) + ell))
    (hbx : b.1.val + 2 ^ (ell + m) * b.2.1.val < 2 ^ ((ell + m) + ell))
    (hsa : a.2.2.1 < N / 2 ^ t) (hsb : b.2.2.1 < N / 2 ^ t)
    (hEa : a.1.val + d * a.2.1.val < 2 ^ M) (hEb : b.1.val + d * b.2.1.val < 2 ^ M)
    (hfa : a.2.2.1 + ehCfsTarget g h N a.1.val a.2.1.val < 2 ^ (accBits + 1))
    (hfb : b.2.2.1 + ehCfsTarget g h N b.1.val b.2.1.val < 2 ^ (accBits + 1))
    (hidx : ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
      = ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t b) :
    ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val
      /\ a.2.2.1 = b.2.2.1 /\ a.2.2.2.1 = b.2.2.2.1 /\ a.2.2.2.2 = b.2.2.2.2 := by
  -- group element (CRT converse)
  have hG : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val :=
    ehCfsTarget_eq_of_branchIdx_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t L
      hnumP hw hbits haccBits h2t hQfit hN hM hLN hLp hco h_pow hside a b hax hbx hsa hsb hEa hEb hidx
  -- Fourier outcome (raw pair from the two exponent windows)
  have hrawa := ehPhiBranchIdx_rawPair P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
  have hrawb := ehPhiBranchIdx_rawPair P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t b
  rw [hidx] at hrawa
  have hpair : a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val
      = b.2.2.2.1.val + 2 ^ (ell + m) * b.2.2.2.2.val := by rw [<- hrawa, hrawb]
  have hjeq : a.2.2.2.1 = b.2.2.2.1 := by
    apply Fin.ext
    have hja : a.2.2.2.1.val < 2 ^ (ell + m) := a.2.2.2.1.isLt
    have hjb : b.2.2.2.1.val < 2 ^ (ell + m) := b.2.2.2.1.isLt
    have h1 : (a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val) % 2 ^ (ell + m) = a.2.2.2.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hja]
    have h2 : (b.2.2.2.1.val + 2 ^ (ell + m) * b.2.2.2.2.val) % 2 ^ (ell + m) = b.2.2.2.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjb]
    rw [<- h1, hpair, h2]
  have hkeq : a.2.2.2.2 = b.2.2.2.2 := by
    apply Fin.ext
    have hmul : 2 ^ (ell + m) * a.2.2.2.2.val = 2 ^ (ell + m) * b.2.2.2.2.val := by
      have := hjeq; rw [Fin.ext_iff] at this; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (ell + m)) hmul
  -- seed (target register bits + equal group element + fit)
  have hag := (funbool_to_nat_eq_iff_agree (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
    _ _).mp hidx
  have hseed : a.2.2.1 = b.2.2.1 := by
    have hsum : a.2.2.1 + ehCfsTarget g h N a.1.val a.2.1.val
        = b.2.2.1 + ehCfsTarget g h N b.1.val b.2.1.val := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < accBits + 1
      . -- target wire target_idx i is interior; both branches read (s + G).testBit i there
        have hti : target_idx i < gidney25Dim accBits w bits numWin numP :=
          target_idx_lt_gidney25Dim accBits w bits numWin numP i hi
        have hlt : target_idx i < selectModexpDim accBits w bits numWin numP ((ell + m) + ell) := by
          unfold selectModexpDim; omega
        have hp := hag (target_idx i) hlt
        unfold ehPhiBranchIdx at hp
        rw [show ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) (ell + m) ell
                  (ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
                    a.1.val a.2.1.val a.2.2.1) a.2.2.2.1.val a.2.2.2.2.val (target_idx i)
                = ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
                    a.1.val a.2.1.val a.2.2.1 (target_idx i) from by
              simp only [ehOverwriteTwo]; rw [if_pos hti],
            show ehOverwriteTwo (gidney25Dim accBits w bits numWin numP) (ell + m) ell
                  (ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
                    b.1.val b.2.1.val b.2.2.1) b.2.2.2.1.val b.2.2.2.2.val (target_idx i)
                = ehPhiBodyOut P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
                    b.1.val b.2.1.val b.2.2.1 (target_idx i) from by
              simp only [ehOverwriteTwo]; rw [if_pos hti]] at hp
        rw [ehPhiBodyOut_target_bit P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
              a.1.val a.2.1.val a.2.2.1 i hi,
            ehPhiBodyOut_target_bit P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t
              b.1.val b.2.1.val b.2.2.1 i hi] at hp
        exact hp
      . rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfa (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [hG] at hsum; omega
  exact And.intro hG (And.intro hseed (And.intro hjeq hkeq))

/-! ## ROUND-3 STEP 3. The group-fibre kernel `ehFiberK` and the RHS identity.

    `ehFiberK G` is the coherent QFT kernel over the `(x,y)` fibre of the group element `G`:
    `sum_{x} sum_{y : ehCfsTarget x y = G} IQFT<j>x * IQFT<k>y`.  The RHS `groupFibreSumPlus` factors
    through it: the group control-fibre amplitude `fiberCtrl (ehInput)(ehCfsTarget) i` is
    `ehInput_val * ehFiberK i.val`, `ehInput` being the constant `1/sqrt(2^(2ell+m))`.  So
    `M * groupFibreSumPlus = M * normSq(ehInput_val) * sum_i normSq(ehFiberK i.val) = sum_i normSq(ehFiberK i.val)`
    (since `M = 2^(2ell+m)` and `M * normSq(ehInput_val) = 1`). -/

/-- The coherent QFT product kernel over the `(x,y)`-fibre of a group element `G` (pinned outcome `(j,k)`).
    Matches the `fiberCtrl_apply_combine` inner form (matrix-times-basis entries) verbatim. -/
noncomputable def ehFiberK (ell m j k : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell)
    (tgt : Nat -> Nat -> Nat) (G : Nat) : Complex :=
  Finset.sum (Finset.range (2 ^ (ell + m))) (fun x =>
    Finset.sum ((Finset.range (2 ^ ell)).filter (fun y => tgt x y = G)) (fun y =>
      (IQFT_matrix (ell + m) * FormalRV.Framework.basis_vector (2 ^ (ell + m)) x) (Fin.mk j hj) 0
        * (IQFT_matrix ell * FormalRV.Framework.basis_vector (2 ^ ell) y) (Fin.mk k hk) 0))

/-- **The group control-fibre amplitude factors through `ehFiberK`.**  `ehInput` is the constant
    `1/sqrt(2^(2ell+m))`, so it pulls out of the fibre sum. -/
theorem fiberCtrl_ehInput_eq_ehFiberK (ell m g h N gbits j k : Nat)
    (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell) (i : Fin (2 ^ gbits)) :
    FormalRV.QFT.TwoRegisterQFT.fiberCtrl (ell + m) ell gbits
        (FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehInput ell m) (ehCfsTarget g h N) i
        (FormalRV.Framework.kron_vec_combine (Fin.mk j hj) (Fin.mk k hk)) 0
      = (1 / (Real.sqrt (2 ^ (2 * ell + m)) : Complex))
        * ehFiberK ell m j k hj hk (ehCfsTarget g h N) i.val := by
  rw [FormalRV.QFT.TwoRegisterQFT.fiberCtrl_apply_combine (ell + m) ell gbits
      (FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehInput ell m) (ehCfsTarget g h N) i j k hj hk]
  unfold ehFiberK FormalRV.Shor.EkeraHastad.EkeraHastadCircuit.ehInput
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

/-- `M * normSq(1/sqrt(2^(2ell+m))) = 1`, the ehInput normalization. -/
theorem M_normSq_ehInput (ell m : Nat) :
    ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
      * Complex.normSq (1 / (Real.sqrt (2 ^ (2 * ell + m)) : Complex)) = 1 := by
  rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by positivity)]
  rw [show (2 : Real) ^ (ell + m) * (2 : Real) ^ ell = (2 : Real) ^ (2 * ell + m) by
        rw [<- pow_add]; ring_nf]
  rw [mul_one_div, div_self (by positivity)]

/-- `ehFiberK` as a single filtered sum over the `Fin`-product `(x,y)` domain (matching branch labels). -/
theorem ehFiberK_eq_prod_filter (ell m j k : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell)
    (tgt : Nat -> Nat -> Nat) (G : Nat) :
    ehFiberK ell m j k hj hk tgt G
      = Finset.sum ((Finset.univ : Finset (Prod (Fin (2 ^ (ell + m))) (Fin (2 ^ ell)))).filter
          (fun p => tgt p.1.val p.2.val = G))
          (fun p => (IQFT_matrix (ell + m) * FormalRV.Framework.basis_vector (2 ^ (ell + m)) p.1.val)
                        (Fin.mk j hj) 0
                    * (IQFT_matrix ell * FormalRV.Framework.basis_vector (2 ^ ell) p.2.val)
                        (Fin.mk k hk) 0) := by
  unfold ehFiberK
  rw [Finset.sum_filter, Fintype.sum_prod_type,
      <- Fin.sum_univ_eq_sum_range (fun x =>
        Finset.sum ((Finset.range (2 ^ ell)).filter (fun y => tgt x y = G))
          (fun y => (IQFT_matrix (ell + m) * FormalRV.Framework.basis_vector (2 ^ (ell + m)) x)
                        (Fin.mk j hj) 0
                    * (IQFT_matrix ell * FormalRV.Framework.basis_vector (2 ^ ell) y) (Fin.mk k hk) 0))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_filter,
      <- Fin.sum_univ_eq_sum_range (fun y => if tgt x.val y = G then
        (IQFT_matrix (ell + m) * FormalRV.Framework.basis_vector (2 ^ (ell + m)) x.val) (Fin.mk j hj) 0
          * (IQFT_matrix ell * FormalRV.Framework.basis_vector (2 ^ ell) y) (Fin.mk k hk) 0 else 0)]

/-- **STEP 3 (RHS): `M * groupFibreSumPlus = sum_i normSq(ehFiberK i.val)`.**  The RHS collapses to the bare
    fibre-kernel norm-square sum over group elements (the `ehInput` normalization cancels the `M` prefactor). -/
theorem M_groupFibreSumPlus_eq_fiberK_sum (ell m g h N gbits j k : Nat)
    (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell) :
    ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) * groupFibreSumPlus ell m g h N gbits j k hj hk
      = Finset.sum Finset.univ (fun i : Fin (2 ^ gbits) =>
          Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) i.val)) := by
  unfold groupFibreSumPlus
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fiberCtrl_ehInput_eq_ehFiberK ell m g h N gbits j k hj hk i, Complex.normSq_mul]
  rw [show ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
        * (Complex.normSq (1 / (Real.sqrt (2 ^ (2 * ell + m)) : Complex))
            * Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) i.val))
      = (((2 : Real) ^ (ell + m) * (2 : Real) ^ ell)
            * Complex.normSq (1 / (Real.sqrt (2 ^ (2 * ell + m)) : Complex)))
          * Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) i.val) by ring,
      M_normSq_ehInput ell m, one_mul]

/-! ## ROUND-3 STEP 4. The inner branch-fibre sum collapses to `ehAmp W * ehFiberK G`.

    For a contributing fibre index `i = ehPhiBranchIdx a0` (with `a0` on the `(j,k)` fibre), the coherent inner
    sum over `{a in ehBranchSet : ehPhiBranchIdx a = i}` of the pinned kernel `ehAmp W * IQFT<j>a.x * IQFT<k>a.y`
    equals `ehAmp W * ehFiberK G` where `G = ehCfsTarget a0.x a0.y`.  The branch fibre bijects with the `(x,y)`
    group-fibre `{(x,y) : ehCfsTarget x y = G}` via `a |-> (a.x, a.y)` (forward `ehPhiBranchIdx_determined_by_e`,
    converse `ehBranch_eq_of_branchIdx_eq`), and the kernel is seed/outcome-INDEPENDENT (the seed and Fourier
    outcome are pinned across the fibre).  This consumes the full fibre bijection. -/

/-- The uniform per-branch fit + window + seed-range side condition (all branches fit the registers). -/
def EHBranchFit (g h N ell m d M accBits t W : Nat) : Prop :=
  forall x y s : Nat, x < 2 ^ (ell + m) -> y < 2 ^ ell -> s < W ->
    x + 2 ^ (ell + m) * y < 2 ^ ((ell + m) + ell) /\ s < N / 2 ^ t /\ x + d * y < 2 ^ M
      /\ s + ehCfsTarget g h N x y < 2 ^ (accBits + 1)

/-- **STEP 4: inner branch-fibre sum = `ehAmp W * ehFiberK G`.**  Load-bearing repartition step. -/
theorem ehInner_fibre_eq_ehFiberK (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L r W j k : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hco : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1))
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (hfit : EHBranchFit g h N ell m d M accBits t W)
    (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell)
    (a0 : EHPhiBranch (ell + m) ell) (hs0 : a0.2.2.1 < W)
    (hj0 : a0.2.2.2.1 = (Fin.mk j hj)) (hk0 : a0.2.2.2.2 = (Fin.mk k hk)) :
    Finset.sum ((ehBranchSet (ell + m) ell W).filter
        (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
          = ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a0))
        (fun a => ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1 * IQFT_matrix ell (Fin.mk k hk) a.2.1))
      = ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N)
          (ehCfsTarget g h N a0.1.val a0.2.1.val) := by
  set G := ehCfsTarget g h N a0.1.val a0.2.1.val with hGdef
  rw [ehFiberK_eq_prod_filter ell m j k hj hk (ehCfsTarget g h N) G, Finset.mul_sum]
  -- fit facts for a0
  have hf0 := hfit a0.1.val a0.2.1.val a0.2.2.1 a0.1.isLt a0.2.1.isLt hs0
  have ha0x := hf0.1
  have hsa0 := hf0.2.1
  have hEa0 := hf0.2.2.1
  have hfa0 := hf0.2.2.2
  refine Finset.sum_nbij'
    (fun a => (a.1, a.2.1))
    (fun p => (p.1, p.2, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk))) ?_ ?_ ?_ ?_ ?_
  . -- forward: branch on the fibre => (x,y) in the group-fibre
    intro a ha
    have haf := Finset.mem_filter.mp ha
    have hmem := haf.1
    have hidx := haf.2
    have hsa : a.2.2.1 < W := by
      have := (Finset.mem_product.mp hmem).2
      have := (Finset.mem_product.mp this).2
      have := (Finset.mem_product.mp this).1
      exact Finset.mem_range.mp this
    have hfa := hfit a.1.val a.2.1.val a.2.2.1 a.1.isLt a.2.1.isLt hsa
    have hcon := ehBranch_eq_of_branchIdx_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t L
      hnumP hw hbits haccBits h2t hQfit hN hM hLN hLp hco h_pow hside a a0 hfa.1 ha0x hfa.2.1 hsa0
      hfa.2.2.1 hEa0 hfa.2.2.2 hfa0 hidx
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hcon.1)
  . -- backward: (x,y) in group-fibre => branch (x,y,s0,j,k) on the fibre
    intro p hp
    have hpt : ehCfsTarget g h N p.1.val p.2.val = G := (Finset.mem_filter.mp hp).2
    have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
    refine Finset.mem_filter.mpr (And.intro ?_ ?_)
    . simp only [ehBranchSet, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and,
        and_true]; exact hs0
    . -- forward L-DET: (p.1,p.2,s0,j,k) and a0 share (j,k,s0,G) => same index
      apply ehPhiBranchIdx_determined_by_e P ainvssOf numP w bits numWin g h N ell m d M accBits t r
        hnumP hw hbits haccBits hQpos h_pow h_period hr h_min hnw
        (p.1, p.2, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk)) a0
      . show (Fin.mk j hj) = a0.2.2.2.1; rw [hj0]
      . show (Fin.mk k hk) = a0.2.2.2.2; rw [hk0]
      . rfl
      . show ehCfsTarget g h N p.1.val p.2.val = ehCfsTarget g h N a0.1.val a0.2.1.val
        rw [hpt]
  . -- left inverse
    intro a ha
    have haf := Finset.mem_filter.mp ha
    have hmem := haf.1
    have hidx := haf.2
    have hsa : a.2.2.1 < W := by
      have := (Finset.mem_product.mp hmem).2
      have := (Finset.mem_product.mp this).2
      have := (Finset.mem_product.mp this).1
      exact Finset.mem_range.mp this
    have hfa := hfit a.1.val a.2.1.val a.2.2.1 a.1.isLt a.2.1.isLt hsa
    have hcon := ehBranch_eq_of_branchIdx_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t L
      hnumP hw hbits haccBits h2t hQfit hN hM hLN hLp hco h_pow hside a a0 hfa.1 ha0x hfa.2.1 hsa0
      hfa.2.2.1 hEa0 hfa.2.2.2 hfa0 hidx
    have hseed := hcon.2.1
    have hjj : a.2.2.2.1 = (Fin.mk j hj) := by rw [hcon.2.2.1, hj0]
    have hkk : a.2.2.2.2 = (Fin.mk k hk) := by rw [hcon.2.2.2, hk0]
    -- rebuild the branch tuple
    show (a.1, a.2.1, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk)) = a
    rw [<- hseed, <- hjj, <- hkk]
  . -- right inverse
    intro p _
    rfl
  . -- coefficient match
    intro a ha
    rw [mul_basis_vector_apply (IQFT_matrix (ell + m)) a.1.val a.1.isLt (Fin.mk j hj),
        mul_basis_vector_apply (IQFT_matrix ell) a.2.1.val a.2.1.isLt (Fin.mk k hk)]

/-! ## ROUND-3 STEP 5. The outer reindex + seed collapse -> the CLOSE.

    The two collision directions make `ehPhiBranchIdx` and the label `(ehCfsTarget, seed)` induce the SAME
    partition on the `(j,k)` fibre-branch set; a same-partition image reindex turns the outer sum over
    contributing indices into a sum over `(group element, seed)` cells, where the seed collapses
    (`eh_seed_sum_gives_normalization`) leaving `sum_G normSq(ehFiberK G)` -- exactly the RHS
    (`M_groupFibreSumPlus_eq_fiberK_sum`). -/

/-- **Same-partition image reindex.**  If `idx` and `label` induce the SAME partition on `s`
    (`idx a = idx b <-> label a = label b`) and `F (idx a) = H (label a)` for every `a in s`, then the two
    image sums agree.  Uses `Finset.sum_bij'` with a `Classical.choose` witness section (the class
    representative). -/
theorem image_reindex_of_same_partition {alpha beta gamma : Type} {MM : Type} [AddCommMonoid MM]
    [DecidableEq beta] [DecidableEq gamma]
    (s : Finset alpha) (idx : alpha -> beta) (label : alpha -> gamma)
    (F : beta -> MM) (H : gamma -> MM)
    (hpart : forall a, Membership.mem s a -> forall b, Membership.mem s b ->
      (idx a = idx b <-> label a = label b))
    (hFH : forall a, Membership.mem s a -> F (idx a) = H (label a)) :
    Finset.sum (s.image idx) F = Finset.sum (s.image label) H := by
  refine Finset.sum_bij'
    (i := fun b hb => label (Classical.choose (Finset.mem_image.mp hb)))
    (j := fun c hc => idx (Classical.choose (Finset.mem_image.mp hc)))
    ?_ ?_ ?_ ?_ ?_
  . intro b hb
    have hspec := Classical.choose_spec (Finset.mem_image.mp hb)
    exact Finset.mem_image.mpr (Exists.intro _ (And.intro hspec.1 rfl))
  . intro c hc
    have hspec := Classical.choose_spec (Finset.mem_image.mp hc)
    exact Finset.mem_image.mpr (Exists.intro _ (And.intro hspec.1 rfl))
  . intro b hb
    simp only
    have hspecb := Classical.choose_spec (Finset.mem_image.mp hb)
    set hlb : Membership.mem (s.image label) (label (Classical.choose (Finset.mem_image.mp hb))) :=
      Finset.mem_image.mpr (Exists.intro _ (And.intro hspecb.1 rfl)) with hlbdef
    have hspeca' := Classical.choose_spec (Finset.mem_image.mp hlb)
    rw [(hpart _ hspeca'.1 _ hspecb.1).mpr (by rw [hspeca'.2])]
    exact hspecb.2
  . intro c hc
    simp only
    have hspecc := Classical.choose_spec (Finset.mem_image.mp hc)
    set hib : Membership.mem (s.image idx) (idx (Classical.choose (Finset.mem_image.mp hc))) :=
      Finset.mem_image.mpr (Exists.intro _ (And.intro hspecc.1 rfl)) with hibdef
    have hspeca' := Classical.choose_spec (Finset.mem_image.mp hib)
    rw [(hpart _ hspeca'.1 _ hspecc.1).mp (by rw [hspeca'.2])]
    exact hspecc.2
  . intro b hb
    simp only
    have hspecb := Classical.choose_spec (Finset.mem_image.mp hb)
    have hh := hFH _ hspecb.1
    rw [hspecb.2] at hh
    exact hh

/-- The reachable group image over the two exponent registers. -/
noncomputable def ehReachG (ell m g h N : Nat) : Finset Nat :=
  Finset.image (fun p : Prod (Fin (2 ^ (ell + m))) (Fin (2 ^ ell)) => ehCfsTarget g h N p.1.val p.2.val)
    Finset.univ

/-- Every reachable group element fits the group register (`< 2^gbits`, as `ehCfsTarget < N <= 2^gbits`). -/
theorem ehReachG_lt (ell m g h N gbits : Nat) (hN : 0 < N) (hgbits : N <= 2 ^ gbits)
    (G : Nat) (hG : Membership.mem (ehReachG ell m g h N) G) : G < 2 ^ gbits := by
  unfold ehReachG at hG
  have hmem := Finset.mem_image.mp hG
  have hp := hmem.choose_spec.2
  rw [<- hp]
  exact Nat.lt_of_lt_of_le (FormalRV.CFS.EHCfsTarget.ehCfsTarget_lt g h N _ _ hN) hgbits

/-- `ehFiberK` vanishes off the reachable image (empty `(x,y)`-fibre). -/
theorem ehFiberK_zero_off_reachG (ell m g h N j k : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell)
    (G : Nat) (hG : Not (Membership.mem (ehReachG ell m g h N) G)) :
    ehFiberK ell m j k hj hk (ehCfsTarget g h N) G = 0 := by
  unfold ehFiberK
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  exfalso
  apply hG
  unfold ehReachG
  apply Finset.mem_image.mpr
  refine Exists.intro (Fin.mk x (Finset.mem_range.mp hx),
      Fin.mk y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1))
    (And.intro (Finset.mem_univ _) ?_)
  exact (Finset.mem_filter.mp hy).2

/-- **Seed-collapse over the product cell.**  Summing `H(G,s) = normSq(ehAmp W * ehFiberK G)` over
    `reachG x range W` collapses the seed to `sum_G normSq(ehFiberK G)`. -/
theorem ehProduct_seed_collapse (ell m g h N j k W : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell)
    (hW : 0 < W) :
    Finset.sum (SProd.sprod (ehReachG ell m g h N) (Finset.range W))
        (fun p => Complex.normSq (ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) p.1))
      = Finset.sum (ehReachG ell m g h N)
          (fun G => Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) G)) := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro G _
  exact eh_seed_sum_gives_normalization W hW (ehFiberK ell m j k hj hk (ehCfsTarget g h N) G)

/-- **Extend the reachable sum to the whole group register.**  Off the reachable image `ehFiberK` is `0`,
    and reachable elements inject into `Fin (2^gbits)` via `.val`. -/
theorem ehReachG_sum_eq_univ (ell m g h N j k gbits : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell)
    (hN : 0 < N) (hgbits : N <= 2 ^ gbits) :
    Finset.sum (ehReachG ell m g h N)
        (fun G => Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) G))
      = Finset.sum (Finset.univ : Finset (Fin (2 ^ gbits)))
          (fun i => Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) i.val)) := by
  rw [<- Finset.sum_filter_of_ne (p := fun i : Fin (2 ^ gbits) => Membership.mem (ehReachG ell m g h N) i.val)
        (fun i _ hne => by
          by_contra hc
          exact hne (by rw [ehFiberK_zero_off_reachG ell m g h N j k hj hk i.val hc, Complex.normSq_zero]))]
  rw [<- Finset.sum_image (s := (Finset.univ : Finset (Fin (2 ^ gbits))).filter
          (fun i => Membership.mem (ehReachG ell m g h N) i.val))
        (g := fun i : Fin (2 ^ gbits) => i.val)
        (f := fun G => Complex.normSq (ehFiberK ell m j k hj hk (ehCfsTarget g h N) G))
        (by intro a _ b _ hh; exact Fin.ext hh)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.ext
  intro G
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine Iff.intro (fun hG => ?_) (fun he => ?_)
  . exact Exists.intro (Fin.mk G (ehReachG_lt ell m g h N gbits hN hgbits G hG)) (And.intro hG rfl)
  . have hi := he.choose_spec
    rw [<- hi.2]; exact hi.1

/-- The `(j,k)`-fibre branch set: branches whose Fourier outcome is exactly `(j,k)`. -/
noncomputable def ehBSjk (ell m W j k : Nat) (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell) :
    Finset (EHPhiBranch (ell + m) ell) :=
  (ehBranchSet (ell + m) ell W).filter (fun a => a.2.2.2.1 = (Fin.mk j hj) /\ a.2.2.2.2 = (Fin.mk k hk))

/-- **THE CLOSE (per `(j,k)`): the pinned-kernel fibre LHS equals `M * groupFibreSumPlus`.**  Combines the
    outer image reindex (`image_reindex_of_same_partition`, both collision directions), the inner closed form
    (`ehInner_fibre_eq_ehFiberK`), the seed collapse (`ehProduct_seed_collapse`), the reachable-image extension
    (`ehReachG_sum_eq_univ`), and the RHS identity (`M_groupFibreSumPlus_eq_fiberK_sum`). -/
theorem ehCharSum_fibre_eq (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L r W gbits j k : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits) (hW : 0 < W)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hco : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (hfit : EHBranchFit g h N ell m d M accBits t W)
    (hj : j < 2 ^ (ell + m)) (hk : k < 2 ^ ell) :
    Finset.sum Finset.univ (fun i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ell + m) + ell)) =>
        if ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ell + m) + ell))
            (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
                = i.val))
            (fun a => ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1
                * IQFT_matrix ell (Fin.mk k hk) a.2.1)))
        else 0)
      = ((2 : Real) ^ (ell + m) * (2 : Real) ^ ell) * groupFibreSumPlus ell m g h N gbits j k hj hk := by
  set SMD := selectModexpDim accBits w bits numWin numP ((ell + m) + ell) with hSMD
  set idx := fun a => ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
    with hidxdef
  set coeff := fun a : EHPhiBranch (ell + m) ell =>
    ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1 * IQFT_matrix ell (Fin.mk k hk) a.2.1) with hcoeffdef
  set innerFull := fun n => Finset.sum ((ehBranchSet (ell + m) ell W).filter (fun a => idx a = n)) coeff
    with hinnerdef
  set BSjk := ehBSjk ell m W j k hj hk with hBSjkdef
  set label := fun a : EHPhiBranch (ell + m) ell => (ehCfsTarget g h N a.1.val a.2.1.val, a.2.2.1)
    with hlabeldef
  set F := fun n => Complex.normSq (innerFull n) with hFdef
  set H := fun p : Prod Nat Nat =>
    Complex.normSq (ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) p.1) with hHdef
  -- rawPair of a fibre-branch index reads (j,k)  ==> cond holds on image
  have hrawcond : forall a, Membership.mem BSjk a ->
      ehRawPairVal SMD (gidney25Dim accBits w bits numWin numP) (ell + m) ell (idx a) = j + 2 ^ (ell + m) * k := by
    intro a ha
    have hf := Finset.mem_filter.mp ha
    have hjeq : a.2.2.2.1 = (Fin.mk j hj) := hf.2.1
    have hkeq : a.2.2.2.2 = (Fin.mk k hk) := hf.2.2
    have hraw := ehPhiBranchIdx_rawPair P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
    rw [hraw, hjeq, hkeq]
  -- STEP (I): LHS = sum over (BSjk.image idx) of F
  have hlhs : Finset.sum (Finset.univ : Finset (Fin (2 ^ SMD)))
        (fun i => if ehRawPairVal SMD (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val
            = j + 2 ^ (ell + m) * k then F i.val else 0)
      = Finset.sum (BSjk.image idx) F := by
    rw [<- Finset.sum_filter]
    rw [<- Finset.sum_filter_of_ne (p := fun i : Fin (2 ^ SMD) => Membership.mem (BSjk.image idx) i.val)
          (fun i hi hne => by
            rw [Finset.mem_filter] at hi
            by_contra hc
            apply hne
            -- innerFull i.val = 0: empty fibre (any branch with idx a = i.val + cond would be in BSjk.image)
            show F i.val = 0
            rw [hFdef]
            show Complex.normSq (innerFull i.val) = 0
            rw [hinnerdef]
            show Complex.normSq (Finset.sum
              ((ehBranchSet (ell + m) ell W).filter (fun a => idx a = i.val)) coeff) = 0
            have hzero : Finset.sum
                ((ehBranchSet (ell + m) ell W).filter (fun a => idx a = i.val)) coeff = 0 := by
              apply Finset.sum_eq_zero
              intro a ha
              exfalso
              have hamem := (Finset.mem_filter.mp ha).1
              have hidxa := (Finset.mem_filter.mp ha).2
              apply hc
              apply Finset.mem_image.mpr
              refine Exists.intro a (And.intro ?_ hidxa)
              -- a in BSjk: cond => j'=j, k'=k
              rw [hBSjkdef, ehBSjk, Finset.mem_filter]
              refine And.intro hamem ?_
              -- from cond at i.val = idx a, rawPair pins (j',k')
              have hraw := ehPhiBranchIdx_rawPair P ainvssOf numP w bits numWin g h N (ell + m) ell d M
                accBits t a
              rw [show ehPhiBranchIdx P ainvssOf numP w bits numWin g h N (ell + m) ell d M accBits t a
                    = i.val from hidxa] at hraw
              have hcondi := hi.2
              rw [hraw] at hcondi
              -- a.j' + 2^(ell+m)*a.k' = j + 2^(ell+m)*k  ==> a.j'=j, a.k'=k
              have hja : a.2.2.2.1.val < 2 ^ (ell + m) := a.2.2.2.1.isLt
              have hjeqv : a.2.2.2.1.val = j := by
                have e1 : (a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val) % 2 ^ (ell + m) = a.2.2.2.1.val := by
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hja]
                have e2 : (j + 2 ^ (ell + m) * k) % 2 ^ (ell + m) = j := by
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
                rw [<- e1, hcondi, e2]
              have hkeqv : a.2.2.2.2.val = k := by
                have hmul : 2 ^ (ell + m) * a.2.2.2.2.val = 2 ^ (ell + m) * k := by omega
                exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (ell + m)) hmul
              exact And.intro (Fin.ext hjeqv) (Fin.ext hkeqv)
            rw [hzero, Complex.normSq_zero])]
    rw [Finset.filter_comm,
        Finset.filter_true_of_mem (fun i hi => by
          have him := (Finset.mem_filter.mp hi).2
          have hmem := Finset.mem_image.mp him
          have hspec := hmem.choose_spec
          rw [<- hspec.2]; exact hrawcond _ hspec.1)]
    rw [<- Finset.sum_image (g := fun i : Fin (2 ^ SMD) => i.val) (f := F)
          (by intro a _ b _ hh; exact Fin.ext hh)]
    have hset : ((Finset.univ : Finset (Fin (2 ^ SMD))).filter
          (fun i => Membership.mem (BSjk.image idx) i.val)).image (fun i => i.val) = BSjk.image idx := by
      apply Finset.ext; intro n
      rw [Finset.mem_image]
      apply Iff.intro
      . intro hh
        have hs := hh.choose_spec
        rw [<- hs.2]; exact (Finset.mem_filter.mp hs.1).2
      . intro hn
        have hex := Finset.mem_image.mp hn
        have hsp := hex.choose_spec
        have hidxlt : idx hex.choose < 2 ^ SMD := funbool_to_nat_lt SMD _
        have hnlt : n < 2 ^ SMD := by rw [<- hsp.2]; exact hidxlt
        exact Exists.intro (Fin.mk n hnlt)
          (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hn)) rfl)
    rw [hset]
  rw [show (fun i : Fin (2 ^ SMD) =>
        if ehRawPairVal SMD (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val
            = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => idx a = i.val)) coeff)
        else 0)
      = (fun i : Fin (2 ^ SMD) =>
        if ehRawPairVal SMD (gidney25Dim accBits w bits numWin numP) (ell + m) ell i.val
            = j + 2 ^ (ell + m) * k then F i.val else 0) from rfl, hlhs]
  -- STEP (I'): image reindex to (BSjk.image label) of H
  have hreindex : Finset.sum (BSjk.image idx) F = Finset.sum (BSjk.image label) H := by
    apply image_reindex_of_same_partition BSjk idx label F H
    . -- same partition
      intro a ha b hb
      have haf := Finset.mem_filter.mp ha
      have hbf := Finset.mem_filter.mp hb
      have hamem := haf.1; have hbmem := hbf.1
      have hsaW : a.2.2.1 < W := by
        have := (Finset.mem_product.mp hamem).2
        have := (Finset.mem_product.mp this).2
        exact Finset.mem_range.mp (Finset.mem_product.mp this).1
      have hsbW : b.2.2.1 < W := by
        have := (Finset.mem_product.mp hbmem).2
        have := (Finset.mem_product.mp this).2
        exact Finset.mem_range.mp (Finset.mem_product.mp this).1
      have hfa := hfit a.1.val a.2.1.val a.2.2.1 a.1.isLt a.2.1.isLt hsaW
      have hfb := hfit b.1.val b.2.1.val b.2.2.1 b.1.isLt b.2.1.isLt hsbW
      apply Iff.intro
      . intro hidxeq
        have hcon := ehBranch_eq_of_branchIdx_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t L
          hnumP hw hbits haccBits h2t hQfit hN hM hLN hLp hco h_pow hside a b hfa.1 hfb.1 hfa.2.1 hfb.2.1
          hfa.2.2.1 hfb.2.2.1 hfa.2.2.2 hfb.2.2.2 hidxeq
        show (ehCfsTarget g h N a.1.val a.2.1.val, a.2.2.1) = (ehCfsTarget g h N b.1.val b.2.1.val, b.2.2.1)
        rw [hcon.1, hcon.2.1]
      . intro hlabeleq
        have hGeq : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val :=
          congrArg Prod.fst hlabeleq
        have hseq : a.2.2.1 = b.2.2.1 := congrArg Prod.snd hlabeleq
        -- both in BSjk: j'=j, k'=k; forward L-DET
        apply ehPhiBranchIdx_determined_by_e P ainvssOf numP w bits numWin g h N ell m d M accBits t r
          hnumP hw hbits haccBits (Nat.div_pos h2t (Nat.two_pow_pos t)) h_pow h_period hr h_min hnw a b
        . rw [haf.2.1, hbf.2.1]
        . rw [haf.2.2, hbf.2.2]
        . exact hseq
        . exact hGeq
    . -- F (idx a) = H (label a)
      intro a ha
      have haf := Finset.mem_filter.mp ha
      have hamem := haf.1
      have hsaW : a.2.2.1 < W := by
        have := (Finset.mem_product.mp hamem).2
        have := (Finset.mem_product.mp this).2
        exact Finset.mem_range.mp (Finset.mem_product.mp this).1
      show Complex.normSq (innerFull (idx a))
        = Complex.normSq (ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) (label a).1)
      rw [hinnerdef]
      simp only []
      rw [ehInner_fibre_eq_ehFiberK P ainvssOf numP w bits numWin g h N ell m d M accBits t L r W j k
        hnumP hw hbits haccBits h2t hQfit hN hM hLN hLp hco h_pow h_period hr h_min hnw hside hfit hj hk
        a hsaW haf.2.1 haf.2.2]
  rw [hreindex]
  -- STEP (II): BSjk.image label = reachG x range W
  have himg : BSjk.image label = SProd.sprod (ehReachG ell m g h N) (Finset.range W) := by
    apply Finset.ext; intro gs
    rw [Finset.mem_image]
    apply Iff.intro
    . intro hh
      have hs := hh.choose_spec
      have haf := Finset.mem_filter.mp hs.1
      have hamem := haf.1
      have hsaW : (hh.choose).2.2.1 < W := by
        have := (Finset.mem_product.mp hamem).2
        have := (Finset.mem_product.mp this).2
        exact Finset.mem_range.mp (Finset.mem_product.mp this).1
      rw [<- hs.2]
      apply Finset.mem_product.mpr
      refine And.intro ?_ (Finset.mem_range.mpr hsaW)
      apply Finset.mem_image.mpr
      exact Exists.intro (hh.choose.1, hh.choose.2.1) (And.intro (Finset.mem_univ _) rfl)
    . intro hgs
      have hg1 := (Finset.mem_product.mp hgs).1
      have hg2 := (Finset.mem_product.mp hgs).2
      have hgimg := Finset.mem_image.mp hg1
      have hp := hgimg.choose_spec
      refine Exists.intro (hgimg.choose.1, hgimg.choose.2, gs.2, (Fin.mk j hj), (Fin.mk k hk)) ?_
      refine And.intro ?_ ?_
      . rw [hBSjkdef, ehBSjk, Finset.mem_filter]
        refine And.intro ?_ (And.intro rfl rfl)
        simp only [ehBranchSet, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]
        exact Finset.mem_range.mp hg2
      . show (ehCfsTarget g h N (hgimg.choose.1).val (hgimg.choose.2).val, gs.2) = gs
        rw [hp.2]
  rw [himg, ehProduct_seed_collapse ell m g h N j k W hj hk hW,
      ehReachG_sum_eq_univ ell m g h N j k gbits hj hk (by omega) hgbits,
      M_groupFibreSumPlus_eq_fiberK_sum ell m g h N gbits j k hj hk]

/-! ## ROUND-3 HEADLINE. `EHWiringPhiCharSum` is now a THEOREM.

    Assumption basis: Gidney Assumption 1 (the CRT coprime prime family: `hLp`/`hLN`/`hco`) + the RNS/CFS
    multiplier-invertibility side condition (`EHResidueSide` -- each `residueConst` a unit mod its residue
    prime, a companion to Assumption 1, NOT the paper's Assumption 2) + EHNoWrap-supporting order facts
    (`h_pow`/`h_period`/`hr`/`h_min`/`hnw`) + mechanical fits (`EHBranchFit` + the register bundle).
    Packaging `ehCharSum_fibre_eq` over all `(j,k)` discharges the honest-stopped `def : Prop`
    `EHWiringPhiCharSum`, and threading it through `ehPhiUnit_A2_transfer_of_phiCharSum` makes the Gidney2025
    A2 additive success endpoint UNCONDITIONAL modulo that basis + the paper's Assumption 2 (masked period
    finding, which enters the wider endpoint via the deviation inputs `hdistN`/`hmask`/`hdist`). -/

/-- **(star star star) `EHWiringPhiCharSum` PROVEN.**  The sharpened M2 core is a theorem under Gidney
    Assumption 1 (`hLp` product `= L`, `hLN` `N^M <= L`, `hco` pairwise-coprime), the RNS/CFS
    multiplier-invertibility side condition (`hside` = `EHResidueSide`, each `residueConst` a unit mod its
    residue prime -- a companion to Assumption 1, NOT the paper's empirical Assumption 2), EHNoWrap-supporting
    order facts, and the mechanical register-fit `hfit` (`EHBranchFit`). -/
theorem ehWiringPhiCharSum_holds (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L r W gbits : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hQfit : N / 2 ^ t <= 2 ^ accBits) (hW : 0 < W)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hco : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (hfit : EHBranchFit g h N ell m d M accBits t W) :
    EHWiringPhiCharSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W gbits r := by
  intro j k hj hk hnw
  exact ehCharSum_fibre_eq P ainvssOf numP w bits numWin g h N ell m d M accBits t L r W gbits j k
    hnumP hw hbits haccBits h2t hQfit hW hN hM hLN hLp hco h_pow h_period hr h_min hgbits hnw hside hfit hj hk

/-- **(star star star) THE A2 ADDITIVE ENDPOINT, UNCONDITIONAL modulo the named assumption basis.**
    Discharging `EHWiringPhiCharSum` inside `ehPhiUnit_A2_transfer_of_phiCharSum` (with the same hypotheses)
    makes the Gidney2025 A2 additive success endpoint hold with NO abstract analytic input remaining.  The
    endpoint rests on: **Assumption 1** (the CRT coprime prime family: `hLp`/`hLN`/`hcoP`) + **Assumption 2**
    (the paper's empirical masked-period-finding model, entering via the deviation/masking inputs
    `hdistN`/`hmask`/`hdist`) + the **RNS/CFS multiplier-invertibility side condition** `hside` (`EHResidueSide`
    -- each `residueConst` a unit mod its residue prime; a number-theoretic companion to Assumption 1, DISTINCT
    from the paper's Assumption 2) + **EHNoWrap** (the carried order-size assumption via `hnw` + the order facts
    `h_pow`/`h_period`/`hr`/`h_min`) + **mechanical fits** (`EHBranchFit` `hfit` + the register bundle).  This is
    the A2 TERMINAL for the M2 wiring layer. -/
theorem ehPhiUnit_A2_transfer_unconditional (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat)
    (numP w bits numWin g h N ell m d M accBits t L : Nat) (W tau S eps gbits r : Nat) (balancedJ : Finset Nat)
    (hsub : HasSubset.Subset balancedJ (Finset.range (2 ^ (ell + m))))
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (hell : 0 < ell) (hm : 0 < m) (hW : 0 < W) (hWfit : W <= 2 ^ (accBits + 1))
    (hQfit : N / 2 ^ t <= 2 ^ accBits) (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hN : 2 <= N) (hM : 1 <= M) (hLN : N ^ M <= L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => P i.val)) = L)
    (hcoP : forall i j : Fin numP, Ne i j -> Nat.Coprime (P i.val) (P j.val))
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
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : forall s, 0 < s -> s < r -> Not (Nat.ModEq N (g ^ s) 1)) (hgbits : N <= 2 ^ gbits)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d <= r)
    (hside : EHResidueSide P ainvssOf numP bits g N M)
    (hfit : EHBranchFit g h N ell m d M accBits t W) :
    idealTauPlusSuccessMass ell m d tau balancedJ
        - 2 * Real.sqrt (2 * ((eps : Real) / S))
      <= ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ell m d M accBits t
          (ehUniformAmp ell m) W tau balancedJ :=
  ehPhiUnit_A2_transfer_of_phiCharSum P ainvssOf numP w bits numWin g h N ell m d M accBits t W tau S eps
    gbits r balancedJ hsub hnumP hw hbits haccBits h2t hell hm hW hWfit hQfit hNq hS hP hnwTrunc hfitPhi
    hfa hfb hdist hdistN hmask h_pow h_period hr h_min hgbits hnw
    (ehWiringPhiCharSum_holds P ainvssOf numP w bits numWin g h N ell m d M accBits t L r W gbits
      hnumP hw hbits haccBits h2t hQfit hW hN hM hLN hLp hcoP h_pow h_period hr h_min hgbits hside hfit)

/-! ## Committed NON-VACUITY of the added bundles.

    The two new carried Props `EHResidueSide` (the RNS/CFS multiplier-invertibility side condition,
    re-quantified over the combined exponent -- NOT the paper's Assumption 2) and `EHBranchFit` (mechanical
    register fit) are SATISFIABLE.  We ship:
      * a DEGENERATE witness of each (`g = 1` so every `residueConst = 1`, `ainvssOf = 1` its own inverse;
        a slack-heavy fit) -- the minimal "not-False" check;
      * a NON-DEGENERATE `EHResidueSide` witness with `g = 2 > 1` that genuinely exercises the invertibility
        (`residueConst = 2 != 1` for odd `e`, `ainvssOf = 4` its real modular inverse mod `7`,
        `ehResidueSide_nonvacuous_nondegenerate`); and
      * a JOINT small-`N` consistency witness (`ehJoint_all_bundles`) where Assumption 1, EHNoWrap + its order
        facts, `EHResidueSide`, and `EHBranchFit` all hold SIMULTANEOUSLY at a fully concrete small instance
        (`g=2, N=5, r=4, one prime P=7`), proving the added-hypothesis bundle is jointly satisfiable.
    `EHWiringPhiCharSum` itself already ships its committed non-vacuity `ehWiringPhiCharSum_sum_consistent`
    (both sides sum to `M`). -/

/-- Non-vacuity of `EHResidueSide` (DEGENERATE): a concrete satisfying instance (`P = 3`, one prime, `g = 1`
    so `residueConst = 1` for all `e`).  Minimal "not-False" check; see the non-degenerate witness below for
    the real invertibility content. -/
theorem ehResidueSide_nonvacuous :
    EHResidueSide (fun _ => 3) (fun _ _ _ => 1) 1 3 1 8 5 := by
  intro e jj hjj
  have hjj0 : jj = 0 := Nat.lt_one_iff.mp hjj
  subst hjj0
  refine And.intro (by norm_num) (And.intro (by norm_num) (fun kk _ => And.intro (by norm_num) ?_))
  show residueConst 1 8 3 e kk * 1 % 3 = 1
  simp only [residueConst, Mconst, one_pow, Nat.one_mod, mul_one]

/-- Non-vacuity of `EHResidueSide` (NON-DEGENERATE, `g = 2 > 1`).  With `g = 2`, `N = 5`, one residue prime
    `P = 7`, `bits = 4`, `M = 1`, the residue constant `residueConst 2 5 7 e 0 = 2^(e % 2) % 7` GENUINELY
    equals `2 != 1` when `e` is odd (and `1` when `e` is even), so the unit condition has real content -- and
    `ainvssOf e _ _ = if e % 2 = 1 then 4 else 1` is its ACTUAL modular inverse mod `7`
    (`2 * 4 % 7 = 1`, `1 * 1 % 7 = 1`).  Proven by concrete arithmetic on the two `e`-parities. -/
theorem ehResidueSide_nonvacuous_nondegenerate :
    EHResidueSide (fun _ => 7) (fun e _ _ => if e % 2 = 1 then 4 else 1) 1 4 2 5 1 := by
  intro e jj hjj
  have hjj0 : jj = 0 := Nat.lt_one_iff.mp hjj
  subst hjj0
  refine And.intro (by norm_num) (And.intro (by norm_num) (fun kk hkk => ?_))
  have hkk0 : kk = 0 := Nat.lt_one_iff.mp hkk
  subst hkk0
  -- residueConst 2 5 7 e 0 = Mconst 2 5 0 ^ (e % 2) % 7 = 2 ^ (e % 2) % 7
  have hbit : bit e 0 = e % 2 := by simp only [bit, pow_zero, Nat.div_one]
  have hrc : residueConst 2 5 7 e 0 = 2 ^ (e % 2) % 7 := by
    simp only [residueConst, Mconst, hbit]; norm_num
  -- split on the parity of e; ainvssOf = 4 (odd) / 1 (even), the actual modular inverse mod 7
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  . -- e even: residueConst = 2^0 % 7 = 1, ainvssOf = 1, 1*1 % 7 = 1
    refine And.intro ?_ ?_
    . simp only [h]; decide            -- ainvssOf: if (0 = 1) then 4 else 1 = 1 < 7
    . rw [hrc]; simp only [h]; decide  -- 2^0 % 7 * (if 0 = 1 ...) % 7 = 1
  . -- e odd: residueConst = 2^1 % 7 = 2 != 1 (real content), ainvssOf = 4, 2*4 % 7 = 1
    refine And.intro ?_ ?_
    . simp only [h]; decide            -- ainvssOf: if (1 = 1) then 4 else 1 = 4 < 7
    . rw [hrc]; simp only [h]; decide  -- 2^1 % 7 * (if 1 = 1 ...) % 7 = 8 % 7 = 1

/-- Non-vacuity of `EHBranchFit` (DEGENERATE): a slack-heavy satisfying instance (huge `M`, `accBits`,
    `N/2^t`).  Minimal "not-False" check; see `ehJoint_all_bundles` for a joint instance consistent with
    Assumption 1 + EHNoWrap. -/
theorem ehBranchFit_nonvacuous :
    EHBranchFit 1 1 8 1 1 1 100 100 0 4 := by
  intro x y s hx hy hs
  simp only [pow_one] at hx hy
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . -- x + 2^(1+1)*y < 2^((1+1)+1) : x<4, y<2 => x + 4y < 8
    have : (2 : Nat) ^ (1 + 1) = 4 := by norm_num
    have h2 : (2 : Nat) ^ ((1 + 1) + 1) = 8 := by norm_num
    omega
  . -- s < N/2^t = 8/1 = 8
    show s < 8 / 2 ^ 0
    simp only [pow_zero, Nat.div_one]
    omega
  . -- x + d*y < 2^M = 2^100, trivially (x<4,y<2,d=1)
    have : (4 : Nat) <= 2 ^ 100 := by
      calc (4 : Nat) = 2 ^ 2 := by norm_num
        _ <= 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  . -- s + ehCfsTarget 1 1 8 x y < 2^(accBits+1) = 2^101
    have hct : ehCfsTarget 1 1 8 x y < 8 :=
      FormalRV.CFS.EHCfsTarget.ehCfsTarget_lt 1 1 8 x y (by norm_num)
    have hbig : (8 : Nat) <= 2 ^ (100 + 1) := by
      calc (8 : Nat) = 2 ^ 3 := by norm_num
        _ <= 2 ^ (100 + 1) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega

#verify_clean ehResidueSide_nonvacuous
#verify_clean ehBranchFit_nonvacuous
#verify_clean ehResidueSide_nonvacuous_nondegenerate

/-! ## JOINT small-`N` consistency witness (the added-hypothesis bundle is jointly satisfiable).

    ONE fully-concrete small instance where **Assumption 1** (`prod P = L`, `N^M <= L`, pairwise-coprime `P`),
    **EHNoWrap** (`2^(ell+m) + 2^ell*d <= r`) together with its **order facts**
    (`h_pow`/`h_period`/`hr`/`h_min`), the **RNS/CFS multiplier-invertibility side condition**
    (`EHResidueSide`), and the **mechanical register fit** (`EHBranchFit`) all hold SIMULTANEOUSLY.  Parameters:
    `g = 2`, `N = 5` (order of `2` mod `5` is exactly `r = 4`), one residue prime `P = 7` (so `L = 7`,
    `N^M = 5 <= 7`, coprimality vacuous), `h = 2 = g^d` at `d = 1`, `ell = 0`, `m = 1` (so
    `2^(ell+m) + 2^ell*d = 2 + 1 = 3 <= 4 = r`), `M = 1`, `bits = 4`, `accBits = 4`, `t = 0`, `W = 5`.  The
    minimal multiplicative order `r = 4` makes `h_min` decidable (`interval_cases` over `s in {1,2,3}`).  This
    turns "jointly non-vacuous by construction" into a THEOREM: the whole bundle is genuinely satisfiable, not
    an over-constrained (vacuous) conjunction.

    (The ONLY assumption of the endpoint that is NOT jointly witnessed here is the paper's empirical
    **Assumption 2** -- the masked-period-finding degradation model, `GidneyAssumption2MaskedPeriodFinding`,
    which is a Monte-Carlo-validated real-number contract entering the wider `ehPhiUnit_A2_transfer_*` endpoint
    via the deviation inputs, not this M2 core.  That is the standing honest residual.) -/
theorem ehJoint_all_bundles :
    -- Assumption 1: product of the prime family = L
    (Finset.prod (Finset.univ : Finset (Fin 1)) (fun i => (fun _ => 7) i.val) = 7)
    /\ (5 ^ 1 <= 7)  -- N^M <= L
    /\ (forall i j : Fin 1, Ne i j -> Nat.Coprime ((fun _ => 7) i.val) ((fun _ => 7) j.val))  -- pairwise coprime
    -- EHNoWrap order facts (g = 2, N = 5, r = 4)
    /\ Nat.ModEq 5 2 (2 ^ 1)  -- h_pow: h == g^d  (h = 2, d = 1)
    /\ Nat.ModEq 5 (2 ^ 4) 1  -- h_period: g^r == 1
    /\ (0 < 4)                -- hr
    /\ (forall s, 0 < s -> s < 4 -> Not (Nat.ModEq 5 (2 ^ s) 1))  -- h_min: minimal order
    /\ (2 ^ (0 + 1) + 2 ^ 0 * 1 <= 4)  -- hnw: EHNoWrap (ell = 0, m = 1, d = 1)
    -- the RNS/CFS multiplier-invertibility side condition
    /\ EHResidueSide (fun _ => 7) (fun e _ _ => if e % 2 = 1 then 4 else 1) 1 4 2 5 1
    -- the mechanical register fit (ell = 0, m = 1, d = 1, M = 1, accBits = 4, t = 0, W = 5)
    /\ EHBranchFit 2 2 5 0 1 1 1 4 0 5 := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  . -- prod over Fin 1 of the constant 7 = 7
    simp
  . -- 5^1 = 5 <= 7
    norm_num
  . -- coprimality vacuous: Fin 1 has i = j always
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  . -- h_pow: 2 % 5 = 2^1 % 5
    unfold Nat.ModEq; decide
  . -- h_period: 2^4 % 5 = 1 % 5
    unfold Nat.ModEq; decide
  . -- hr
    decide
  . -- h_min: for s in {1,2,3}, 2^s % 5 != 1 % 5
    intro s hs0 hs4
    interval_cases s <;> (unfold Nat.ModEq; decide)
  . -- hnw: 2 + 1 <= 4
    norm_num
  . -- EHResidueSide (same as the non-degenerate witness)
    exact ehResidueSide_nonvacuous_nondegenerate
  . -- EHBranchFit
    intro x y s hx hy hs
    -- 2^(0+1) = 2, 2^0 = 1, so x < 2, y < 1 (y = 0), s < 5
    have hx2 : x < 2 := by have : (2 : Nat) ^ (0 + 1) = 2 := by norm_num
                           omega
    have hy0 : y = 0 := by have : (2 : Nat) ^ 0 = 1 := by norm_num
                           omega
    subst hy0
    have hct : ehCfsTarget 2 2 5 x 0 < 5 :=
      FormalRV.CFS.EHCfsTarget.ehCfsTarget_lt 2 2 5 x 0 (by norm_num)
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . -- x + 2^(0+1)*0 < 2^((0+1)+0) = 2^1 = 2
      have h1 : (2 : Nat) ^ ((0 + 1) + 0) = 2 := by norm_num
      omega
    . -- s < N/2^t = 5/2^0 = 5
      have h1 : (5 : Nat) / 2 ^ 0 = 5 := by norm_num
      omega
    . -- x + 1*0 < 2^M = 2^1 = 2
      have h1 : (2 : Nat) ^ 1 = 2 := by norm_num
      omega
    . -- s + ehCfsTarget 2 2 5 x 0 < 2^(4+1) = 32
      have hbig : (2 : Nat) ^ (4 + 1) = 32 := by norm_num
      omega

#verify_clean ehJoint_all_bundles

/-! ## Verifier gates for the ROUND-1/2 headline lemmas (axiom-clean:
    {propext, Classical.choice, Quot.sound}). -/

#verify_clean resBitIdx_lt_gidney25Dim_close
#verify_clean ehBranchFunbool_resBit
#verify_clean ehCfsTarget_eq_of_branchIdx_eq
#verify_clean ehActualBody_interior_frame
#verify_clean ehActualBody_high_false
#verify_clean ehPhiBodyOut_dataScratch_eq_of_combinedExp
#verify_clean ehCombinedExp_eq_of_group_eq
#verify_clean ehPhiBranchIdx_determined_by_e
#verify_clean ehBranch_eq_of_branchIdx_eq
#verify_clean fiberCtrl_ehInput_eq_ehFiberK
#verify_clean M_groupFibreSumPlus_eq_fiberK_sum
#verify_clean ehFiberK_eq_prod_filter
#verify_clean ehInner_fibre_eq_ehFiberK
#verify_clean image_reindex_of_same_partition
#verify_clean ehProduct_seed_collapse
#verify_clean ehReachG_sum_eq_univ
#verify_clean ehCharSum_fibre_eq
#verify_clean ehWiringPhiCharSum_holds
#verify_clean ehPhiUnit_A2_transfer_unconditional

end FormalRV.CFS

#verify_clean FormalRV.CFS.M_normSq_ehInput
#verify_clean FormalRV.CFS.ehReachG_lt
#verify_clean FormalRV.CFS.ehFiberK_zero_off_reachG
