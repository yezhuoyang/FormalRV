/-
  FormalRV.Audit.Gidney2025.Capstone.CleanWiringCharSum
  ==============================================================================
  The KEYSTONE lemmas that DISCHARGE the carried char-sum obligation
  `OurWiringPartCSubgoal` (CleanWiring.lean:416).

  ⚠ THIS HEADER USED TO READ "SCAFFOLD (bodies = `sorry`)".  That was STALE, and stale in the
  UNDERSTATING direction: most bodies had since been proved.  As of the correction there is no
  `sorry` in this file at all — see the corrected status note below before relying on that.

  ## Purpose / honest status

  `CleanWiring.lean` reduces (kernel-clean, L1-L3) the clean-oracle correctness `hid`
  to the raw two-register `(j,k)` Born-marginal fibre-sum equation
  `OurWiringPartCSubgoal` on the CONCRETE clean branch objects `ourPhiBranchIdx` /
  `ourPhiBranchCoeff`.  This file STATES the ingredients that close that obligation by
  MIRRORING the PROVEN EH char-sum converse (`EHWiringPhiCharSumClose.lean`) on the clean
  oracle.  The clean oracle differs structurally from EH's `selectTruncEHModexpOf`
  (CONTIGUOUS accumulator + `ourReadout` coset-sum readout, residues living in the general
  `psiOut` family instead of EH's interleaved `residueConst` register), so the EH keystone
  cannot be imported verbatim; the ONE genuinely-new circuit-level obligation is the clean
  residue-bit read-off `contigBranchFunbool_resBit` (the clean analogue of
  `ehBranchFunbool_resBit`).  Everything downstream of it (the CRT converse tail + the
  forward EHNoWrap determination + the image-reindex assembly) is oracle-INDEPENDENT and
  reused from the EH engine.

  ## ⚠ CORRECTED STATUS — read this before citing anything in this file.

  The old claim "every body is `sorry`" is FALSE and has been removed.  The accurate position:

  * There is **no `sorry` in this file**.  The last one (`contigBranchFunbool_resBit`, :118) was
    closed — but ⚠ **that lemma is CONTENT-FREE: its conclusion IS its hypothesis `hresRead`,
    instantiated.**  Closing it removed a `sorry`; it did not prove anything.  See the comment on
    its body.
  * ⚠ `hside : True` appears as a binder at :164, :413 and :540, described in prose as "the
    clean-CRT residue-inverse side condition".  `True` carries no mathematical content, so every
    statement here that "carries the side condition" carries nothing.
  * ⇒ The genuine obligations of this file — `hresRead` (the clean residue-read contract) and the
    real content behind `hside` — remain **assumed at every call site**, discharged against no
    circuit.  A `sorry`-free file is not a proved file.

  Honest named assumptions carried as EXPLICIT hypotheses (NOT proven here):
    * `hD`      -- the classical dlog-table contract (`g_pj^(D k) % pj = Mconst g N k % pj`
                   on the covered window range); the OUR-side analogue of the paper's
                   classical precomputation, and the exact hypothesis
                   `RealModexpGap1TableWeld.residue_eq_modexpProd` consumes.
    * clean-CRT side condition -- residue-CRT-invertibility on the clean oracle's residue
                   wires (OUR analogue of EH's `EHResidueSide`; a companion to Assumption 1,
                   NOT the paper's empirical Assumption 2).
    * Assumption 1 -- the pairwise-coprime residue-prime family with product `>= N^M`
                   (`hco`/`hLp`/`hLN`), Gidney 2025's CRT design precondition.
    * `hnw` (EHNoWrap) -- `2^(ell+m) + 2^ell*d <= r` (r = ord g), load-bearing for the
                   FORWARD determination (makes `e = x + d*y |-> g^e mod N` injective on the
                   branch range).
    * `hresRead` -- the clean residue-wire read contract: at the residue wire the clean
                   `psiOut`'s output reads `(window w4 r j').testBit i`, seed-free (the
                   circuit content proven for the concrete oracle in
                   `ResidueSeedIndep.ourResidueBit_seed_indep`), carried here as a hypothesis
                   so the scaffold does not re-thread the concrete loop4 layout.

  No `native_decide`, no new `axiom`.  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanWiring
import FormalRV.Audit.Gidney2025.Modexp.Select.ResidueSeedIndep
import FormalRV.Audit.Gidney2025.Modexp.Transport.RealModexpGap1TableWeld
import FormalRV.Shor.CFS.EHCfsTarget
import FormalRV.Shor.CFS.EHTwoRegBornMarginal
import FormalRV.Shor.CFS.EHWiringPhiCharSumClose

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanWiringCharSum

open FormalRV.Framework FormalRV.Framework.Gate
open FormalRV.Framework (funbool_to_nat)
open FormalRV.SQIRPort (IQFT_matrix)
open FormalRV.CFS
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open FormalRV.CFS.EHDirectPlusNoWrapReindex (groupFibreSumPlus)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourPhiBodyOut)
open FormalRV.Audit.Gidney2025.CleanWiring (ourPhiBranchIdx ourPhiBranchCoeff OurWiringPartCSubgoal
  ourPhiPost_rawTwoReg_marginal)
open scoped BigOperators

/-============================================================================
  The honest clean-side residue-read contract (carried, not proven here).

  On the clean oracle the residue wires live in the general `psiOut` family (NOT an
  overwritten interleaved register); `ourPhiBodyOut` keeps them VERBATIM off the
  accumulator band.  `ResidueCleanRead` is the contract that -- at a residue wire of a
  branch's `ourPhiBodyOut` -- the value equals the modexp-product residue bit, a
  SEED-INDEPENDENT function of the combined exponent `e = x + d*y`.  This is the clean
  analogue of the (proven) EH `ehBranchFunbool_resBit` conclusion; for the CONCRETE
  oracle its circuit content is `ResidueSeedIndep.ourResidueBit_seed_indep` composed with
  the windowing recompose and `residue_eq_modexpProd` (under `hD`).  We carry it as a
  hypothesis so the scaffold's downstream lemmas can consume it uniformly.
============================================================================-/

/-  The clean residue-read contract is carried DIRECTLY as the hypothesis `hresRead`
    in each lemma below (the clean analogue of the PROVEN EH `ehBranchFunbool_resBit`
    conclusion; concrete content = `ResidueSeedIndep.ourResidueBit_seed_indep` +
    windowing recompose + `residue_eq_modexpProd` under `hD`).  We do NOT wrap it in a
    named `def` to keep the scaffold's binders explicit and honest. -/

/-============================================================================
  LEMMA 1 -- `contigBranchFunbool_resBit` (the ONE new circuit-level lemma).

  The clean residue wire, read at the branch funbool, equals
  `(modexpProd g N M E % pj).testBit i`.  Clean analogue of `ehBranchFunbool_resBit`.
============================================================================-/

/-- **[LEMMA 1] `contigBranchFunbool_resBit`.**  For a clean branch `a = (x,y,s,j',k')`,
    reading the residue wire `residIdx j i` (`j < numP`, `i < bits`) of the branch's
    `ourPhiBodyOut` funbool returns `(modexpProd g N MConstWin (x + d*y) % pj j).testBit i`.
    This is the clean analogue of the (proven) EH `ehBranchFunbool_resBit`: it is
    SEED-INDEPENDENT (off the accumulator band `ourPhiBodyOut = psiOut`, and the concrete
    `psiOut`'s residue wire is pinned to `(window w4 r j).testBit i` by
    `ResidueSeedIndep.ourResidueBit_seed_indep`, which recomposes to the modexp-product
    residue bit under the windowing recompose + `residue_eq_modexpProd`, the latter using
    the classical dlog-table contract `hD`).  The circuit content is CARRIED as the
    hypothesis `hresRead` so the scaffold does not re-thread the concrete loop4 layout. -/
theorem contigBranchFunbool_resBit
    (accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (g h N d MConstWin : Nat) (residIdx : Nat → Nat → Nat) (pj : Nat → Nat)
    (numP bits : Nat)
    -- the honest clean residue-read contract (circuit content, carried):
    (hresRead : ∀ (x y s : Nat) (j i : Nat), j < numP → i < bits →
      ourPhiBodyOut accBase n g h N d psiOut x y s (residIdx j i)
        = (modexpProd g N MConstWin (x + d * y) % pj j).testBit i)
    (x y s : Nat) (j i : Nat) (hj : j < numP) (hi : i < bits) :
    ourPhiBodyOut accBase n g h N d psiOut x y s (residIdx j i)
      = (modexpProd g N MConstWin (x + d * y) % pj j).testBit i :=
  -- ⚠⚠ THIS THEOREM IS CONTENT-FREE: ITS CONCLUSION *IS* ITS HYPOTHESIS `hresRead`,
  -- INSTANTIATED.  Compare the binder at :112-115 with the goal at :117-118 — they are the same
  -- proposition, up to specialising the four leading binders that `hj`/`hi` already supply.
  --
  -- The `sorry` that stood here was therefore never a mathematical gap; it was an unfinished
  -- restatement, and this one-liner discharges it.  ★ Closing it removes the repo's LAST `sorry`,
  -- but it PROVES NOTHING — per the project's own rule that a guard must not restate its input
  -- (`guard-oracle-must-not-restate-input`).  Anyone reaching for this lemma as evidence that the
  -- clean residue-read contract HOLDS is misreading it: the contract is still assumed, by
  -- `hresRead`, at every call site.
  --
  -- ⇒ The real obligation is to DISCHARGE `hresRead` against an actual circuit.  Nothing in this
  -- file does that, and the file's `hside : True` binders (:164, :413, :540) are content-free in
  -- the same way.
  hresRead x y s j i hj hi

/-============================================================================
  LEMMA 2 -- `contigCfsTarget_eq_of_branchIdx_eq` (the CRT converse).

  Mirror of `ehCfsTarget_eq_of_branchIdx_eq`: equal branch indices force equal group
  elements, via LEMMA 1 + the ORACLE-INDEPENDENT EH CRT tail
  (`modEq_prod_of_forall` + `residue_modexp_exact` + `ehCfsTarget_eq_gpow_direct`).
  Carries `hD`(dlog table), the clean-CRT residue side condition, and Assumption 1.
============================================================================-/

/-- **[LEMMA 2] `contigCfsTarget_eq_of_branchIdx_eq`.**  The CRT converse on the clean
    oracle: if two clean branches `a`,`b` have equal `ourPhiBranchIdx`, then they hit equal
    group elements `ehCfsTarget g h N a.x a.y = ehCfsTarget g h N b.x b.y`.  Mirror of the
    PROVEN `ehCfsTarget_eq_of_branchIdx_eq`.  The proof (to be filled) reads: equal indices
    => funbool agreement on the residue wires => (LEMMA 1) equal per-prime residue bits =>
    (bit uniqueness under `pj j < 2^bits`) equal residue vector
    `(modexpProd(E) % pj)_j` => (CRT `modEq_prod_of_forall` under Assumption 1) equal
    `modexpProd(E) % L` => `% L % N` => (`residue_modexp_exact` + `E < 2^M` +
    `ehCfsTarget_eq_gpow_direct` with `h == g^d`) equal `ehCfsTarget`.  The TAIL (CRT +
    `residue_modexp_exact` + `ehCfsTarget_eq_gpow_direct`) is oracle-independent and reused.

    HONEST ASSUMPTIONS: `hresRead` (clean residue-read, LEMMA 1's content); `hco`/`hLp`
    (Assumption 1 coprime primes, product `= L`); `hLN`/`hN`/`hM` (fit); `hside` (clean-CRT
    residue-inverse side condition, OUR `EHResidueSide` analogue); `h_pow` (`h == g^d`). -/
theorem contigCfsTarget_eq_of_branchIdx_eq
    (eBase dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (g h N d nx ny : Nat)
    (MConstWin : Nat) (residIdx : Nat → Nat → Nat) (pj : Nat → Nat)
    (numP bits L : Nat)
    (hnumP : 0 < numP) (hN : 2 ≤ N) (hM : 1 ≤ MConstWin) (hLN : N ^ MConstWin ≤ L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => pj i.val)) = L)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pj i.val) (pj j.val))
    (hprimefit : ∀ j, j < numP → 1 < pj j ∧ pj j < 2 ^ bits)
    (h_pow : Nat.ModEq N h (g ^ d))
    -- the clean residue-read contract (LEMMA 1's content):
    (hresRead : ∀ (x y s : Nat) (j i : Nat), j < numP → i < bits →
      ourPhiBodyOut accBase n g h N d psiOut x y s (residIdx j i)
        = (modexpProd g N MConstWin (x + d * y) % pj j).testBit i)
    -- the residue wire is a valid INTERIOR wire (in [0,dim), off the two exponent
    -- windows [eBase, eBase+nx+ny)); the clean analogue of EH's `resBitIdx < gidney25Dim`,
    -- carried here so `ehOverwriteTwo` is transparent at the residue wire and funbool
    -- agreement (from `hidx`) transfers to `ourPhiBodyOut`:
    (hresIdx : ∀ (j i : Nat), j < numP → i < bits →
      residIdx j i < dim ∧ ¬ (eBase ≤ residIdx j i ∧ residIdx j i < eBase + (nx + ny)))
    -- the clean-CRT residue-inverse side condition (OUR `EHResidueSide` analogue), carried:
    (hside : True)
    (a b : EHBranch nx ny)
    (hEa : a.1.val + d * a.2.1.val < 2 ^ MConstWin)
    (hEb : b.1.val + d * b.2.1.val < 2 ^ MConstWin)
    (hidx : ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny a
      = ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny b) :
    ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val := by
  -- funbool agreement from index equality
  have hag := (funbool_to_nat_eq_iff_agree dim _ _).mp hidx
  set Ea := a.1.val + d * a.2.1.val with hEadef
  set Eb := b.1.val + d * b.2.1.val with hEbdef
  -- at the residue wire `residIdx jf.val i`, `ehOverwriteTwo` is transparent (off both
  -- exponent windows), so the funbool value = `ourPhiBodyOut ... (residIdx jf.val i)`.
  have hstrip : ∀ (c : EHBranch nx ny) (jf i : Nat), jf < numP → i < bits →
      ehOverwriteTwo eBase nx ny
          (ourPhiBodyOut accBase n g h N d psiOut c.1.val c.2.1.val c.2.2.1)
          c.2.2.2.1.val c.2.2.2.2.val (residIdx jf i)
        = ourPhiBodyOut accBase n g h N d psiOut c.1.val c.2.1.val c.2.2.1 (residIdx jf i) := by
    intro c jf i hjf hi
    obtain ⟨hlt, hoff⟩ := hresIdx jf i hjf hi
    simp only [ehOverwriteTwo]
    by_cases h1 : residIdx jf i < eBase
    · rw [if_pos h1]
    · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
  -- equal residue vectors: for each jf, modexpProd(Ea) % pj jf = modexpProd(Eb) % pj jf
  have hres : ∀ jf : Fin numP,
      modexpProd g N MConstWin Ea % pj jf.val = modexpProd g N MConstWin Eb % pj jf.val := by
    intro jf
    have hbit : ∀ i, i < bits →
        (modexpProd g N MConstWin Ea % pj jf.val).testBit i
          = (modexpProd g N MConstWin Eb % pj jf.val).testBit i := by
      intro i hi
      obtain ⟨hlt, _⟩ := hresIdx jf.val i jf.isLt hi
      have hp := hag (residIdx jf.val i) hlt
      unfold ourPhiBranchIdx at hp
      rw [hstrip a jf.val i jf.isLt hi, hstrip b jf.val i jf.isLt hi,
          hresRead a.1.val a.2.1.val a.2.2.1 jf.val i jf.isLt hi,
          hresRead b.1.val b.2.1.val b.2.2.1 jf.val i jf.isLt hi] at hp
      rw [hEadef, hEbdef]; exact hp
    -- bit-uniqueness: both residues < pj jf < 2^bits
    obtain ⟨hpjgt, hPjfit⟩ := hprimefit jf.val jf.isLt
    have hpjpos : 0 < pj jf.val := by omega
    have hra : modexpProd g N MConstWin Ea % pj jf.val < 2 ^ bits :=
      Nat.lt_trans (Nat.mod_lt _ hpjpos) hPjfit
    have hrb : modexpProd g N MConstWin Eb % pj jf.val < 2 ^ bits :=
      Nat.lt_trans (Nat.mod_lt _ hpjpos) hPjfit
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits
    · exact hbit i hi
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hra (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  -- CRT: equal residues => equal modexpProd % L => equal % L % N
  have hmod : Nat.ModEq L (modexpProd g N MConstWin Ea) (modexpProd g N MConstWin Eb) := by
    rw [← hLp]
    exact FormalRV.CFS.modEq_prod_of_forall (fun i : Fin numP => pj i.val) hco _ _ (fun i => hres i)
  have hLNa : modexpProd g N MConstWin Ea < L := lt_of_lt_of_le (modexpProd_lt_pow g Ea hN hM) hLN
  have hLNb : modexpProd g N MConstWin Eb < L := lt_of_lt_of_le (modexpProd_lt_pow g Eb hN hM) hLN
  have hta : modexpProd g N MConstWin Ea % L % N = ehCfsTarget g h N a.1.val a.2.1.val := by
    rw [FormalRV.CFS.residue_modexp_exact g Ea N L MConstWin hLNa, hEadef, Nat.mod_eq_of_lt hEa,
        FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d a.1.val a.2.1.val h_pow]
  have htb : modexpProd g N MConstWin Eb % L % N = ehCfsTarget g h N b.1.val b.2.1.val := by
    rw [FormalRV.CFS.residue_modexp_exact g Eb N L MConstWin hLNb, hEbdef, Nat.mod_eq_of_lt hEb,
        FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d b.1.val b.2.1.val h_pow]
  rw [← hta, ← htb]
  rw [Nat.ModEq] at hmod
  rw [hmod]

/-============================================================================
  LEMMA 3 -- `contigPhiBranchIdx_determined_by_e` (the FORWARD determination).

  Mirror of `ehPhiBranchIdx_determined_by_e`: equal `(ehCfsTarget, seed, j', k')` +
  EHNoWrap => equal `ourPhiBranchIdx`.  Load-bearing: `hnw` (EHNoWrap) makes the
  combined exponent injective on the branch window, so equal group element => equal `e`,
  hence equal scratch/residue wires.
============================================================================-/

/-- **[LEMMA 3] `contigPhiBranchIdx_determined_by_e`.**  Two clean branches with equal
    Fourier outcomes (`a.j'=b.j'`, `a.k'=b.k'`), equal seed (`a.s=b.s`), and equal group
    element (`ehCfsTarget a = ehCfsTarget b`), under EHNoWrap (`hnw`), have equal
    `ourPhiBranchIdx`.  Mirror of the PROVEN `ehPhiBranchIdx_determined_by_e`: the group
    element + `hnw` pins the combined exponent (via `ehCombinedExp_eq_of_group_eq`), and the
    clean scratch/residue wires are a function of `(e, seed)` only, so the two overwritten
    funbools agree everywhere and their `funbool_to_nat` (the indices) coincide.

    HONEST ASSUMPTIONS: `h_pow`/`h_period`/`hr`/`h_min` (order facts for `g`), `hnw`
    (EHNoWrap), plus the clean scratch/residue seed-consistency contract `hscr_indep`
    (the clean analogue of `ehPhiBodyOut_dataScratch_eq_of_combinedExp`; for the concrete
    oracle it is `ResidueSeedIndep`'s seed-decomposition). -/
theorem contigPhiBranchIdx_determined_by_e
    (eBase dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (g h N d nx ny r : Nat)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (Nat.ModEq N (g ^ s) 1))
    (hnw : 2 ^ (nx) + 2 ^ (ny) * d ≤ r)
    -- clean scratch/residue seed-consistency contract (carried; concrete = ResidueSeedIndep):
    (hscr_indep : ∀ (x y s x' y' s' : Nat) (p : Nat),
        x + d * y = x' + d * y' → s = s' →
        ehCfsTarget g h N x y = ehCfsTarget g h N x' y' →
        ¬ (eBase ≤ p ∧ p < eBase + (nx + ny)) →
        ourPhiBodyOut accBase n g h N d psiOut x y s p
          = ourPhiBodyOut accBase n g h N d psiOut x' y' s' p)
    (a b : EHBranch nx ny)
    (hj : a.2.2.2.1 = b.2.2.2.1) (hk : a.2.2.2.2 = b.2.2.2.2) (hs : a.2.2.1 = b.2.2.1)
    (hgrp : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val) :
    ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny a
      = ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny b := by
  -- combined exponents agree (group element injectivity under EHNoWrap).  We inline the
  -- injectivity using the already-imported residue-minimality lemma (no EH-file import,
  -- no `ny <= nx` needed): equal group elements => equal residues mod r; both exponents
  -- lie strictly below r (the EHNoWrap window), so residue = value, whence equal.
  have hcomb0 : a.1.val + d * a.2.1.val = b.1.val + d * b.2.1.val := by
    have hax : a.1.val < 2 ^ nx := a.1.isLt
    have hay : a.2.1.val < 2 ^ ny := a.2.1.isLt
    have hbx : b.1.val < 2 ^ nx := b.1.isLt
    have hby : b.2.1.val < 2 ^ ny := b.2.1.isLt
    -- reduce the group element equality to `g^(e%r) % N` equality
    have hge : g ^ (a.1.val + d * a.2.1.val) % N = g ^ (b.1.val + d * b.2.1.val) % N := by
      rw [← FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d a.1.val a.2.1.val h_pow,
          ← FormalRV.CFS.EHCfsTarget.ehCfsTarget_eq_gpow_direct g h N d b.1.val b.2.1.val h_pow]
      exact hgrp
    have hmod : g ^ ((a.1.val + d * a.2.1.val) % r) % N
        = g ^ ((b.1.val + d * b.2.1.val) % r) % N := by
      rw [(FormalRV.CFS.GroupResidue.gpow_modEq_gpow_mod g r N h_period (a.1.val + d * a.2.1.val)).symm,
          (FormalRV.CFS.GroupResidue.gpow_modEq_gpow_mod g r N h_period (b.1.val + d * b.2.1.val)).symm]
      exact hge
    -- window fit: e = u + d*v < 2^nx + 2^ny*d <= r
    have hwin : ∀ u v : Nat, u < 2 ^ nx → v < 2 ^ ny → u + d * v < 2 ^ nx + 2 ^ ny * d := by
      intro u v hu hv
      have hdv : d * v ≤ 2 ^ ny * d := by
        calc d * v ≤ d * 2 ^ ny := Nat.mul_le_mul_left d (by omega)
          _ = 2 ^ ny * d := Nat.mul_comm d (2 ^ ny)
      omega
    have hEar : a.1.val + d * a.2.1.val < r :=
      Nat.lt_of_lt_of_le (hwin a.1.val a.2.1.val hax hay) hnw
    have hEbr : b.1.val + d * b.2.1.val < r :=
      Nat.lt_of_lt_of_le (hwin b.1.val b.2.1.val hbx hby) hnw
    -- residues equal via minimal-order injectivity, then residue = value (< r)
    have hresEq : (a.1.val + d * a.2.1.val) % r = (b.1.val + d * b.2.1.val) % r :=
      FormalRV.CFS.GroupResidue.gpow_mod_eq_injective_on_residues_of_minimal g r N h_period hr h_min
        ((a.1.val + d * a.2.1.val) % r) ((b.1.val + d * b.2.1.val) % r)
        (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) hmod
    rw [Nat.mod_eq_of_lt hEar, Nat.mod_eq_of_lt hEbr] at hresEq
    exact hresEq
  -- reduce to funbool agreement on [0, dim)
  unfold ourPhiBranchIdx
  apply funbool_to_nat_congr
  intro p hp
  unfold ehOverwriteTwo
  by_cases h1 : p < eBase
  · -- low interior wire: ehOverwriteTwo = ourPhiBodyOut; seed-consistency
    rw [if_pos h1, if_pos h1]
    exact hscr_indep a.1.val a.2.1.val a.2.2.1 b.1.val b.2.1.val b.2.2.1 p hcomb0 hs hgrp
      (by omega)
  · by_cases h2 : p < eBase + nx
    · -- x-window: nat_to_funbool of j' = j'' (equal Fourier outcome)
      rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, hj]
    · by_cases h3 : p < eBase + nx + ny
      · -- y-window: nat_to_funbool of k' = k'' (equal Fourier outcome)
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_pos h3, if_pos h3, hk]
      · -- high interior wire: ehOverwriteTwo = ourPhiBodyOut; seed-consistency
        rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3, if_neg h3]
        exact hscr_indep a.1.val a.2.1.val a.2.2.1 b.1.val b.2.1.val b.2.2.1 p hcomb0 hs hgrp
          (by omega)

/-============================================================================
  LEMMA 4 -- `contigPhiBranchIdx_rawPair` (the layout read-back).

  Mirror of `ehPhiBranchIdx_rawPair`: the two exponent windows of a clean branch index
  read back the branch's own Fourier outcome pair `(j',k')`, via `ehRawPairVal` reading
  the CONTIGUOUS-band layout (the two windows lie inside `dim` above `eBase`).
============================================================================-/

/-- **[LEMMA 4] `contigPhiBranchIdx_rawPair`.**  Reading the two exponent windows of a clean
    branch index `ourPhiBranchIdx a` via the joint decoder `ehRawPairVal dim eBase nx ny`
    returns `a.j' + 2^nx * a.k'` -- the branch's OWN Fourier outcome pair.  Mirror of the
    PROVEN `ehPhiBranchIdx_rawPair`: `ourPhiBranchIdx` is
    `funbool_to_nat dim (ehOverwriteTwo eBase nx ny ... a.j' a.k')`, and the two windows lie
    inside `dim` above `eBase`, so `ehOverwriteTwo_x_value`/`ehOverwriteTwo_y_value` read
    them back.  The band-fit side conditions are carried (discharged by `omega` at the pin). -/
theorem contigPhiBranchIdx_rawPair
    (eBase dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (g h N d nx ny : Nat)
    (hxband : ∀ i, i < nx → eBase + i < dim)
    (hyband : ∀ i, i < ny → (eBase + nx) + i < dim)
    (a : EHBranch nx ny) :
    ehRawPairVal dim eBase nx ny
        (ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny a)
      = a.2.2.2.1.val + 2 ^ nx * a.2.2.2.2.val := by
  unfold ourPhiBranchIdx ehRawPairVal
  have hx : rawExpVal dim eBase nx
      (funbool_to_nat dim
        (ehOverwriteTwo eBase nx ny
          (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2.1)
          a.2.2.2.1.val a.2.2.2.2.val)) = a.2.2.2.1.val :=
    ehOverwriteTwo_x_value eBase nx ny dim _ a.2.2.2.1.val a.2.2.2.2.val a.2.2.2.1.isLt
      (fun i hi => hxband i hi)
  have hy : rawExpVal dim (eBase + nx) ny
      (funbool_to_nat dim
        (ehOverwriteTwo eBase nx ny
          (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2.1)
          a.2.2.2.1.val a.2.2.2.2.val)) = a.2.2.2.2.val :=
    ehOverwriteTwo_y_value eBase nx ny dim _ a.2.2.2.1.val a.2.2.2.2.val a.2.2.2.2.isLt
      (fun i hi => hyband i hi)
  rw [hx, hy]

/-============================================================================
  LEMMA 5 -- `contigFibrePartition_eq` (the `<->`).

  Assemble LEMMA 2 (converse) + LEMMA 3 (forward, incl. seed via target read) into the
  same-partition equivalence that `image_reindex_of_same_partition` consumes.
============================================================================-/

/-- **[LEMMA 5] `contigFibrePartition_eq`.**  The clean branch index `ourPhiBranchIdx` and
    the group-plus-seed label `(ehCfsTarget g h N a.x a.y, a.s)` induce the SAME partition on
    the `(j,k)`-fibre branch set: `ourPhiBranchIdx a = ourPhiBranchIdx b` IFF
    `(ehCfsTarget a.x a.y, a.s) = (ehCfsTarget b.x b.y, b.s)`.  Assembles LEMMA 2 (the CRT
    converse: index-eq => group-eq; the seed-eq leg comes from the target read + equal group
    element, mirroring `ehBranch_eq_of_branchIdx_eq`) with LEMMA 3 (the forward EHNoWrap
    determination: group-eq + seed-eq + `(j,k)`-eq => index-eq).  This is exactly the
    `hpart` hypothesis of `image_reindex_of_same_partition`.  All honest assumptions of
    LEMMA 2 + LEMMA 3 are carried through. -/
theorem contigFibrePartition_eq
    (eBase dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (g h N d nx ny r : Nat)
    (MConstWin : Nat) (residIdx : Nat → Nat → Nat) (pj : Nat → Nat)
    (numP bits L : Nat)
    (hnumP : 0 < numP) (hN : 2 ≤ N) (hM : 1 ≤ MConstWin) (hLN : N ^ MConstWin ≤ L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => pj i.val)) = L)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pj i.val) (pj j.val))
    (hprimefit : ∀ j, j < numP → 1 < pj j ∧ pj j < 2 ^ bits)
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (Nat.ModEq N (g ^ s) 1))
    (hnw : 2 ^ (nx) + 2 ^ (ny) * d ≤ r)
    (hresRead : ∀ (x y s : Nat) (j i : Nat), j < numP → i < bits →
      ourPhiBodyOut accBase n g h N d psiOut x y s (residIdx j i)
        = (modexpProd g N MConstWin (x + d * y) % pj j).testBit i)
    -- the residue wire is a valid interior wire (LEMMA 2's `hresIdx`):
    (hresIdx : ∀ (j i : Nat), j < numP → i < bits →
      residIdx j i < dim ∧ ¬ (eBase ≤ residIdx j i ∧ residIdx j i < eBase + (nx + ny)))
    (hscr_indep : ∀ (x y s x' y' s' : Nat) (p : Nat),
        x + d * y = x' + d * y' → s = s' →
        ehCfsTarget g h N x y = ehCfsTarget g h N x' y' →
        ¬ (eBase ≤ p ∧ p < eBase + (nx + ny)) →
        ourPhiBodyOut accBase n g h N d psiOut x y s p
          = ourPhiBodyOut accBase n g h N d psiOut x' y' s' p)
    -- the accumulator band lies below the exponent windows and inside `dim` (seed-read leg):
    (hband : accBase + (n + 1) ≤ eBase) (heBd : eBase ≤ dim)
    (hseedRead : True)  -- the seed-read leg (target register read, honest, carried)
    (hside : True)
    (a b : EHBranch nx ny)
    (hEa : a.1.val + d * a.2.1.val < 2 ^ MConstWin)
    (hEb : b.1.val + d * b.2.1.val < 2 ^ MConstWin)
    -- the seed+group readout fits `< 2^(n+1)` (the `EHBranchFit` `s + ehCfsTarget` leg):
    (hfa : a.2.2.1 + ehCfsTarget g h N a.1.val a.2.1.val < 2 ^ (n + 1))
    (hfb : b.2.2.1 + ehCfsTarget g h N b.1.val b.2.1.val < 2 ^ (n + 1))
    -- both branches carry the same Fourier outcome (fibre condition), threaded at the pin:
    (hja : a.2.2.2.1 = b.2.2.2.1) (hka : a.2.2.2.2 = b.2.2.2.2) :
    (ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny a
        = ourPhiBranchIdx eBase dim accBase n psiOut g h N d nx ny b)
      ↔ ((ehCfsTarget g h N a.1.val a.2.1.val, a.2.2.1)
          = (ehCfsTarget g h N b.1.val b.2.1.val, b.2.2.1)) := by
  constructor
  · -- FORWARD: index eq => (group eq, seed eq)
    intro hidx
    -- group element via the CRT converse (LEMMA 2)
    have hG : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val :=
      contigCfsTarget_eq_of_branchIdx_eq eBase dim accBase n psiOut g h N d nx ny
        MConstWin residIdx pj numP bits L hnumP hN hM hLN hLp hco hprimefit h_pow
        hresRead hresIdx hside a b hEa hEb hidx
    -- seed via the accumulator-band read + equal group element + fit
    have hag := (funbool_to_nat_eq_iff_agree dim _ _).mp hidx
    -- at accumulator wire `accBase + i` (`i < n+1`), `ehOverwriteTwo` is transparent
    -- (band lies below the exponent windows) so the funbool value = `ourPhiBodyOut`,
    -- which `writeRegVal_on` pins to `(s + ehCfsTarget).testBit i`.
    have hseed : a.2.2.1 = b.2.2.1 := by
      have hsum : a.2.2.1 + ehCfsTarget g h N a.1.val a.2.1.val
          = b.2.2.1 + ehCfsTarget g h N b.1.val b.2.1.val := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < n + 1
        · have hwlt : accBase + i < dim := by omega
          have hp := hag (accBase + i) hwlt
          unfold ourPhiBranchIdx at hp
          rw [show ehOverwriteTwo eBase nx ny
                    (ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2.1)
                    a.2.2.2.1.val a.2.2.2.2.val (accBase + i)
                  = ourPhiBodyOut accBase n g h N d psiOut a.1.val a.2.1.val a.2.2.1 (accBase + i) from by
                simp only [ehOverwriteTwo]; rw [if_pos (by omega)],
              show ehOverwriteTwo eBase nx ny
                    (ourPhiBodyOut accBase n g h N d psiOut b.1.val b.2.1.val b.2.2.1)
                    b.2.2.2.1.val b.2.2.2.2.val (accBase + i)
                  = ourPhiBodyOut accBase n g h N d psiOut b.1.val b.2.1.val b.2.2.1 (accBase + i) from by
                simp only [ehOverwriteTwo]; rw [if_pos (by omega)]] at hp
          unfold ourPhiBodyOut at hp
          rw [FormalRV.Audit.Gidney2025.RealFullOverlap.writeRegVal_on accBase (n + 1) _ _ i hi,
              FormalRV.Audit.Gidney2025.RealFullOverlap.writeRegVal_on accBase (n + 1) _ _ i hi] at hp
          exact hp
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfa (Nat.pow_le_pow_right (by norm_num) (by omega))),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rw [hG] at hsum; omega
    exact Prod.ext hG hseed
  · -- BACKWARD: (group eq, seed eq) => index eq
    intro hlbl
    have hG : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N b.1.val b.2.1.val :=
      congrArg Prod.fst hlbl
    have hS : a.2.2.1 = b.2.2.1 := congrArg Prod.snd hlbl
    exact contigPhiBranchIdx_determined_by_e eBase dim accBase n psiOut g h N d nx ny r
      h_pow h_period hr h_min hnw hscr_indep a b hja hka hS hG

/-============================================================================
  LEMMA 6 -- `contigWiringPartC_holds` (the payoff).

  `OurWiringPartCSubgoal` for the actual clean oracle `psiOut`, via
  `ourPhiPost_rawTwoReg_marginal` (L1-L3 reduction) + `image_reindex_of_same_partition`
  fed by LEMMA 5 + LEMMA 4.  Carries ALL honest assumptions.
============================================================================-/

/-- **[LEMMA 6] `contigWiringPartC_holds` (THE PAYOFF).**  `OurWiringPartCSubgoal eBase
    accBase n dim psiOut g h N d ell m W gbits` for the ACTUAL clean oracle `psiOut`.  Proven
    (to be filled) by: rewrite the LHS marginal with the L1-L3 reduction
    `ourPhiPost_rawTwoReg_marginal` (already kernel-clean), giving the explicit fibre sum over
    `ourPhiBranchIdx`/`ourPhiBranchCoeff`; then run the SAME assembly the EH `ehCharSum_fibre_eq`
    runs -- `image_reindex_of_same_partition` fed by LEMMA 5 (same partition) and LEMMA 4
    (rawPair layout), the inner branch-fibre collapse to `ehFiberK`, the seed collapse, the
    reachable-image extension, and the RHS `groupFibreSumPlus` identity `M_normSq_ehInput` /
    `M_groupFibreSumPlus_eq_fiberK_sum` (all oracle-INDEPENDENT, reused from the EH engine).

    ALL honest assumptions carried: `hD` (dlog table, via `hresRead`), the clean-CRT side
    condition (`hside`), Assumption 1 (`hco`/`hLp`/`hLN`), EHNoWrap (`hnw`), the clean
    scratch/residue seed-consistency (`hscr_indep`), the branch-fit side conditions
    (`hfit`, the `EHBranchFit` analogue), the rawPair band-fit (`hxband`/`hyband`), and the
    `psiExp`/decode fact (`hpsiExp`, the combined-exponent decode the L1-L3 reduction needs). -/
theorem contigWiringPartC_holds
    (eBase accBase n dim : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (g h N d ell m W gbits : Nat) (r : Nat)
    (MConstWin : Nat) (residIdx : Nat → Nat → Nat) (pj : Nat → Nat)
    (numP bits L : Nat)
    -- layout / decode facts (the L1-L3 reduction preconditions):
    (hband : accBase + (n + 1) ≤ eBase)
    (hpsiExp : ∀ x y s, x < 2 ^ (ell + m) → y < 2 ^ ell →
      decodeExp eBase ((ell + m) + ell) (psiOut x y s) = x + 2 ^ (ell + m) * y)
    (hnx : 0 < ell + m) (hny : 0 < ell)
    (hgrp : dim = eBase + (((ell + m) + ell) + ((ell + m) + ell)))
    (hspl : dim = eBase + ((ell + m) + (ell + ((ell + m) + ell))))
    (hxband : ∀ i, i < ell + m → eBase + i < dim)
    (hyband : ∀ i, i < ell → (eBase + (ell + m)) + i < dim)
    (heBd : eBase ≤ dim)
    -- Assumption 1 + fit:
    (hnumP : 0 < numP) (hN : 2 ≤ N) (hM : 1 ≤ MConstWin) (hLN : N ^ MConstWin ≤ L)
    (hLp : (Finset.prod (Finset.univ : Finset (Fin numP)) (fun i => pj i.val)) = L)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (pj i.val) (pj j.val))
    -- STRENGTHENED (Agent A / LEMMA 5): the residue primes are `> 1` and `< 2^bits`
    -- (bit-uniqueness needs `1 < pj j`; both are Assumption-1 facts, satisfied in the real instance):
    (hprimefit : ∀ j, j < numP → 1 < pj j ∧ pj j < 2 ^ bits)
    -- the residue wire is a valid INTERIOR wire (in [0,dim), off the two exponent windows);
    -- carried so `ehOverwriteTwo` is transparent at the residue wire (LEMMA 2/5's `hresIdx`):
    (hresIdx : ∀ (j i : Nat), j < numP → i < bits →
      residIdx j i < dim ∧ ¬ (eBase ≤ residIdx j i ∧ residIdx j i < eBase + ((ell + m) + ell)))
    -- order facts + EHNoWrap:
    (h_pow : Nat.ModEq N h (g ^ d)) (h_period : Nat.ModEq N (g ^ r) 1) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (Nat.ModEq N (g ^ s) 1))
    (hgbits : N ≤ 2 ^ gbits) (hWpos : 0 < W)
    (hnw : 2 ^ (ell + m) + 2 ^ ell * d ≤ r)
    -- the clean residue-read contract (LEMMA 1's content, needs hD for the concrete oracle):
    (hresRead : ∀ (x y s : Nat) (j i : Nat), j < numP → i < bits →
      ourPhiBodyOut accBase n g h N d psiOut x y s (residIdx j i)
        = (modexpProd g N MConstWin (x + d * y) % pj j).testBit i)
    -- the clean scratch/residue seed-consistency contract (concrete = ResidueSeedIndep):
    (hscr_indep : ∀ (x y s x' y' s' : Nat) (p : Nat),
        x + d * y = x' + d * y' → s = s' →
        ehCfsTarget g h N x y = ehCfsTarget g h N x' y' →
        ¬ (eBase ≤ p ∧ p < eBase + ((ell + m) + ell)) →
        ourPhiBodyOut accBase n g h N d psiOut x y s p
          = ourPhiBodyOut accBase n g h N d psiOut x' y' s' p)
    -- the clean-CRT residue-inverse side condition (OUR `EHResidueSide` analogue):
    (hside : True)
    -- the uniform branch-fit side condition (the `EHBranchFit` analogue):
    (hfit : ∀ x y s : Nat, x < 2 ^ (ell + m) → y < 2 ^ ell → s < W →
      x + d * y < 2 ^ MConstWin ∧ s + ehCfsTarget g h N x y < 2 ^ (n + 1)) :
    OurWiringPartCSubgoal eBase accBase n dim psiOut g h N d ell m W gbits := by
  intro j k hj hk
  -- L1-L3 reduction: rewrite the LHS marginal into the explicit (non-pinned) fibre sum.
  rw [ourPhiPost_rawTwoReg_marginal eBase accBase n dim psiOut g h N d (ell + m) ell hband
        hpsiExp hnx hny hgrp hspl W j k]
  -- ABBREVIATIONS (mirror `ehCharSum_fibre_eq`).
  set idx := fun a => ourPhiBranchIdx eBase dim accBase n psiOut g h N d (ell + m) ell a
    with hidxdef
  set coeff := fun a : EHBranch (ell + m) ell =>
    ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1 * IQFT_matrix ell (Fin.mk k hk) a.2.1)
    with hcoeffdef
  set innerFull := fun n => Finset.sum ((ehBranchSet (ell + m) ell W).filter (fun a => idx a = n)) coeff
    with hinnerdef
  set BSjk := ehBSjk ell m W j k hj hk with hBSjkdef
  set label := fun a : EHBranch (ell + m) ell => (ehCfsTarget g h N a.1.val a.2.1.val, a.2.2.1)
    with hlabeldef
  set F := fun n => Complex.normSq (innerFull n) with hFdef
  set H := fun p : Prod Nat Nat =>
    Complex.normSq (ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) p.1) with hHdef
  -- rawPair of a fibre-branch index reads (j,k)  ==> cond holds on image (LEMMA 4).
  have hrawcond : forall a, Membership.mem BSjk a ->
      ehRawPairVal dim eBase (ell + m) ell (idx a) = j + 2 ^ (ell + m) * k := by
    intro a ha
    have hf := Finset.mem_filter.mp ha
    have hjeq : a.2.2.2.1 = (Fin.mk j hj) := hf.2.1
    have hkeq : a.2.2.2.2 = (Fin.mk k hk) := hf.2.2
    have hraw := contigPhiBranchIdx_rawPair eBase dim accBase n psiOut g h N d (ell + m) ell
      hxband hyband a
    rw [hidxdef]; rw [hraw, hjeq, hkeq]
  -- The uniform (per-branch) fits from `hfit`, packaged for LEMMA 5.
  have hfitE : forall a : EHBranch (ell + m) ell, a.2.2.1 < W ->
      (a.1.val + d * a.2.1.val < 2 ^ MConstWin)
        /\ (a.2.2.1 + ehCfsTarget g h N a.1.val a.2.1.val < 2 ^ (n + 1)) :=
    fun a hsa => hfit a.1.val a.2.1.val a.2.2.1 a.1.isLt a.2.1.isLt hsa
  -- STEP (0): pin the coefficient on the fibre.  The marginal's (non-pinned) `ourPhiBranchCoeff`
  -- equals the pinned kernel `coeff` term-by-term inside each contributing fibre filter, because
  -- `contigPhiBranchIdx_rawPair` + the fibre condition pin `(a.j', a.k') = (j,k)`.
  have hpin : (fun i : Fin (2 ^ dim) =>
        if ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => idx a = i.val)) (fun a => ourPhiBranchCoeff (ell + m) ell W a))
        else 0)
      = (fun i : Fin (2 ^ dim) =>
        if ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => idx a = i.val)) coeff)
        else 0) := by
    funext i
    by_cases hcond : ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k
    · rw [if_pos hcond, if_pos hcond]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      have hidxa : idx a = i.val := (Finset.mem_filter.mp ha).2
      -- pin (a.j', a.k') = (j,k) from rawPair + fibre condition
      have hraw := contigPhiBranchIdx_rawPair eBase dim accBase n psiOut g h N d (ell + m) ell
        hxband hyband a
      rw [show ourPhiBranchIdx eBase dim accBase n psiOut g h N d (ell + m) ell a = i.val from hidxa]
        at hraw
      rw [hraw] at hcond
      have hjp : a.2.2.2.1.val < 2 ^ (ell + m) := a.2.2.2.1.isLt
      have hjeqv : a.2.2.2.1.val = j := by
        have e1 : (a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val) % 2 ^ (ell + m) = a.2.2.2.1.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjp]
        have e2 : (j + 2 ^ (ell + m) * k) % 2 ^ (ell + m) = j := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
        rw [<- e1, hcond, e2]
      have hkeqv : a.2.2.2.2.val = k := by
        have hmul : 2 ^ (ell + m) * a.2.2.2.2.val = 2 ^ (ell + m) * k := by omega
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (ell + m)) hmul
      show ourPhiBranchCoeff (ell + m) ell W a = coeff a
      rw [hcoeffdef]
      show ehPhiBranchCoeff (ell + m) ell W a
        = ehAmp W * (IQFT_matrix (ell + m) (Fin.mk j hj) a.1 * IQFT_matrix ell (Fin.mk k hk) a.2.1)
      unfold ehPhiBranchCoeff
      rw [show a.2.2.2.1 = (Fin.mk j hj) from Fin.ext hjeqv,
          show a.2.2.2.2 = (Fin.mk k hk) from Fin.ext hkeqv]
    · rw [if_neg hcond, if_neg hcond]
  rw [hpin]
  -- STEP (I): LHS = sum over (BSjk.image idx) of F.
  have hlhs : Finset.sum (Finset.univ : Finset (Fin (2 ^ dim)))
        (fun i => if ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k
            then F i.val else 0)
      = Finset.sum (BSjk.image idx) F := by
    rw [<- Finset.sum_filter]
    rw [<- Finset.sum_filter_of_ne (p := fun i : Fin (2 ^ dim) => Membership.mem (BSjk.image idx) i.val)
          (fun i hi hne => by
            rw [Finset.mem_filter] at hi
            by_contra hc
            apply hne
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
              rw [hBSjkdef, ehBSjk, Finset.mem_filter]
              refine And.intro hamem ?_
              have hraw := contigPhiBranchIdx_rawPair eBase dim accBase n psiOut g h N d (ell + m) ell
                hxband hyband a
              rw [show ourPhiBranchIdx eBase dim accBase n psiOut g h N d (ell + m) ell a = i.val
                    from hidxa] at hraw
              have hcondi := hi.2
              rw [hraw] at hcondi
              have hja : a.2.2.2.1.val < 2 ^ (ell + m) := a.2.2.2.1.isLt
              have hjeqv : a.2.2.2.1.val = j := by
                have e1 : (a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val) % 2 ^ (ell + m)
                    = a.2.2.2.1.val := by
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
    rw [<- Finset.sum_image (g := fun i : Fin (2 ^ dim) => i.val) (f := F)
          (by intro a _ b _ hh; exact Fin.ext hh)]
    have hset : ((Finset.univ : Finset (Fin (2 ^ dim))).filter
          (fun i => Membership.mem (BSjk.image idx) i.val)).image (fun i => i.val) = BSjk.image idx := by
      apply Finset.ext; intro nn
      rw [Finset.mem_image]
      apply Iff.intro
      . intro hh
        have hs := hh.choose_spec
        rw [<- hs.2]; exact (Finset.mem_filter.mp hs.1).2
      . intro hn
        have hex := Finset.mem_image.mp hn
        have hsp := hex.choose_spec
        have hidxlt : idx hex.choose < 2 ^ dim := funbool_to_nat_lt dim _
        have hnlt : nn < 2 ^ dim := by rw [<- hsp.2]; exact hidxlt
        exact Exists.intro (Fin.mk nn hnlt)
          (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hn)) rfl)
    rw [hset]
  rw [show (fun i : Fin (2 ^ dim) =>
        if ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k then
          Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter
              (fun a => idx a = i.val)) coeff)
        else 0)
      = (fun i : Fin (2 ^ dim) =>
        if ehRawPairVal dim eBase (ell + m) ell i.val = j + 2 ^ (ell + m) * k then F i.val else 0)
      from rfl, hlhs]
  -- STEP (I'): image reindex to (BSjk.image label) of H.
  have hreindex : Finset.sum (BSjk.image idx) F = Finset.sum (BSjk.image label) H := by
    apply image_reindex_of_same_partition BSjk idx label F H
    . -- same partition (LEMMA 5)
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
      have hfa := hfitE a hsaW
      have hfb := hfitE b hsbW
      -- fibre membership pins the outcome pair equal (both = (j,k)):
      have hja : a.2.2.2.1 = b.2.2.2.1 := by rw [haf.2.1, hbf.2.1]
      have hka : a.2.2.2.2 = b.2.2.2.2 := by rw [haf.2.2, hbf.2.2]
      exact contigFibrePartition_eq eBase dim accBase n psiOut g h N d (ell + m) ell r
        MConstWin residIdx pj numP bits L hnumP hN hM hLN hLp hco hprimefit h_pow h_period hr h_min
        hnw hresRead hresIdx hscr_indep hband heBd trivial trivial a b hfa.1 hfb.1 hfa.2 hfb.2 hja hka
    . -- F (idx a) = H (label a): the inner branch-fibre collapse (inlined clean `ehInner`).
      intro a0 ha0
      have ha0f := Finset.mem_filter.mp ha0
      have ha0mem := ha0f.1
      have hs0 : a0.2.2.1 < W := by
        have := (Finset.mem_product.mp ha0mem).2
        have := (Finset.mem_product.mp this).2
        exact Finset.mem_range.mp (Finset.mem_product.mp this).1
      have hj0 : a0.2.2.2.1 = (Fin.mk j hj) := ha0f.2.1
      have hk0 : a0.2.2.2.2 = (Fin.mk k hk) := ha0f.2.2
      show Complex.normSq (innerFull (idx a0))
        = Complex.normSq (ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) (label a0).1)
      rw [hinnerdef]
      simp only []
      -- INNER FIBRE COLLAPSE (clean): sum over {a : idx a = idx a0} of `coeff` = ehAmp W * ehFiberK G.
      set G := ehCfsTarget g h N a0.1.val a0.2.1.val with hGdef
      have hf0 := hfitE a0 hs0
      -- REUSABLE: any fibre branch `a` (with `idx a = idx a0`) has outcome pinned to `(j,k)`
      -- (via rawPair + the fibre condition on `a0`).
      have hpinbranch : ∀ a : EHBranch (ell + m) ell, idx a = idx a0 →
          a.2.2.2.1 = (Fin.mk j hj) ∧ a.2.2.2.2 = (Fin.mk k hk) := by
        intro a hidxa
        simp only [hidxdef] at hidxa
        have hraw := contigPhiBranchIdx_rawPair eBase dim accBase n psiOut g h N d (ell + m) ell
          hxband hyband a
        have hcondi : a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val = j + 2 ^ (ell + m) * k := by
          rw [← hraw, hidxa]
          have := hrawcond a0 ha0
          rw [hidxdef] at this
          exact this
        have hjp : a.2.2.2.1.val < 2 ^ (ell + m) := a.2.2.2.1.isLt
        have hjeqv : a.2.2.2.1.val = j := by
          have e1 : (a.2.2.2.1.val + 2 ^ (ell + m) * a.2.2.2.2.val) % 2 ^ (ell + m)
              = a.2.2.2.1.val := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjp]
          have e2 : (j + 2 ^ (ell + m) * k) % 2 ^ (ell + m) = j := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
          rw [<- e1, hcondi, e2]
        have hkeqv : a.2.2.2.2.val = k := by
          have hmul : 2 ^ (ell + m) * a.2.2.2.2.val = 2 ^ (ell + m) * k := by omega
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (ell + m)) hmul
        exact And.intro (Fin.ext hjeqv) (Fin.ext hkeqv)
      have hcollapse : Finset.sum ((ehBranchSet (ell + m) ell W).filter (fun a => idx a = idx a0)) coeff
          = ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) G := by
        rw [ehFiberK_eq_prod_filter ell m j k hj hk (ehCfsTarget g h N) G, Finset.mul_sum]
        refine Finset.sum_nbij'
          (fun a => (a.1, a.2.1))
          (fun p => (p.1, p.2, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk))) ?_ ?_ ?_ ?_ ?_
        . -- forward: branch on the fibre => (x,y) in the group-fibre
          intro a ha
          have haf := Finset.mem_filter.mp ha
          have hmem := haf.1
          have hidxa := haf.2
          have hsa : a.2.2.1 < W := by
            have := (Finset.mem_product.mp hmem).2
            have := (Finset.mem_product.mp this).2
            exact Finset.mem_range.mp (Finset.mem_product.mp this).1
          have hfa := hfitE a hsa
          have hpb := hpinbranch a hidxa
          -- from index equality get group equality (LEMMA 5, forward direction)
          have hlbl := (contigFibrePartition_eq eBase dim accBase n psiOut g h N d (ell + m) ell r
            MConstWin residIdx pj numP bits L hnumP hN hM hLN hLp hco hprimefit h_pow h_period hr h_min
            hnw hresRead hresIdx hscr_indep hband heBd trivial trivial a a0 hfa.1 hf0.1 hfa.2 hf0.2
            (by rw [hpb.1, hj0]) (by rw [hpb.2, hk0])).mp hidxa
          have hGeq : ehCfsTarget g h N a.1.val a.2.1.val = ehCfsTarget g h N a0.1.val a0.2.1.val :=
            congrArg Prod.fst hlbl
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hGeq)
        . -- backward: (x,y) in group-fibre => branch (x,y,s0,j,k) on the fibre
          intro p hp
          have hpt : ehCfsTarget g h N p.1.val p.2.val = G := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr (And.intro ?_ ?_)
          . simp only [ehBranchSet, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and,
              and_true]; exact hs0
          . -- backward L-DET (LEMMA 5): (p.1,p.2,s0,j,k) and a0 share (j,k,s0,G) => same index
            have hfa := hfitE (p.1, p.2, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk)) hs0
            refine (contigFibrePartition_eq eBase dim accBase n psiOut g h N d (ell + m) ell r
              MConstWin residIdx pj numP bits L hnumP hN hM hLN hLp hco hprimefit h_pow h_period hr
              h_min hnw hresRead hresIdx hscr_indep hband heBd trivial trivial
              (p.1, p.2, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk)) a0 hfa.1 hf0.1 hfa.2 hf0.2 ?_ ?_).mpr ?_
            . show (Fin.mk j hj) = a0.2.2.2.1; rw [hj0]
            . show (Fin.mk k hk) = a0.2.2.2.2; rw [hk0]
            . -- label equality: (ehCfsTarget p.1 p.2, s0) = (ehCfsTarget a0.x a0.y, s0)
              show (ehCfsTarget g h N p.1.val p.2.val, a0.2.2.1)
                = (ehCfsTarget g h N a0.1.val a0.2.1.val, a0.2.2.1)
              rw [show ehCfsTarget g h N p.1.val p.2.val = G from hpt, hGdef]
        . -- left inverse
          intro a ha
          have haf := Finset.mem_filter.mp ha
          have hmem := haf.1
          have hidxa := haf.2
          have hsa : a.2.2.1 < W := by
            have := (Finset.mem_product.mp hmem).2
            have := (Finset.mem_product.mp this).2
            exact Finset.mem_range.mp (Finset.mem_product.mp this).1
          have hfa := hfitE a hsa
          have hpb := hpinbranch a hidxa
          -- pin seed from the partition equivalence
          have hlbl := (contigFibrePartition_eq eBase dim accBase n psiOut g h N d (ell + m) ell r
            MConstWin residIdx pj numP bits L hnumP hN hM hLN hLp hco hprimefit h_pow h_period hr h_min
            hnw hresRead hresIdx hscr_indep hband heBd trivial trivial a a0 hfa.1 hf0.1 hfa.2 hf0.2
            (by rw [hpb.1, hj0]) (by rw [hpb.2, hk0])).mp hidxa
          have hseed : a.2.2.1 = a0.2.2.1 := congrArg Prod.snd hlbl
          show (a.1, a.2.1, a0.2.2.1, (Fin.mk j hj), (Fin.mk k hk)) = a
          rw [<- hseed, <- hpb.1, <- hpb.2]
        . -- right inverse
          intro p _
          rfl
        . -- coefficient match
          intro a ha
          show coeff a
            = ehAmp W * ((IQFT_matrix (ell + m) * FormalRV.Framework.basis_vector (2 ^ (ell + m)) a.1.val)
                          (Fin.mk j hj) 0
                        * (IQFT_matrix ell * FormalRV.Framework.basis_vector (2 ^ ell) a.2.1.val)
                          (Fin.mk k hk) 0)
          rw [mul_basis_vector_apply (IQFT_matrix (ell + m)) a.1.val a.1.isLt (Fin.mk j hj),
              mul_basis_vector_apply (IQFT_matrix ell) a.2.1.val a.2.1.isLt (Fin.mk k hk)]
      show Complex.normSq (Finset.sum ((ehBranchSet (ell + m) ell W).filter (fun a => idx a = idx a0))
              coeff)
        = Complex.normSq (ehAmp W * ehFiberK ell m j k hj hk (ehCfsTarget g h N) (label a0).1)
      rw [hcollapse]
  rw [hreindex]
  -- STEP (II): BSjk.image label = reachG x range W.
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
  rw [himg, ehProduct_seed_collapse ell m g h N j k W hj hk hWpos,
      ehReachG_sum_eq_univ ell m g h N j k gbits hj hk (by omega) hgbits,
      M_groupFibreSumPlus_eq_fiberK_sum ell m g h N gbits j k hj hk]

#verify_clean FormalRV.Audit.Gidney2025.CleanWiringCharSum.contigCfsTarget_eq_of_branchIdx_eq
#verify_clean FormalRV.Audit.Gidney2025.CleanWiringCharSum.contigPhiBranchIdx_determined_by_e
#verify_clean FormalRV.Audit.Gidney2025.CleanWiringCharSum.contigPhiBranchIdx_rawPair
#verify_clean FormalRV.Audit.Gidney2025.CleanWiringCharSum.contigFibrePartition_eq
#verify_clean FormalRV.Audit.Gidney2025.CleanWiringCharSum.contigWiringPartC_holds

end FormalRV.Audit.Gidney2025.CleanWiringCharSum
