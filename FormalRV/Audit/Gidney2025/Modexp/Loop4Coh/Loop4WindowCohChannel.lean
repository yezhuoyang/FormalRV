/-
  FormalRV.Audit.Gidney2025.Loop4WindowCohChannel
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE COHERENCE-PRESERVING loop4 WINDOW LOOKUP-ADD.

  ## THE BRICK THIS FILE BUILDS (the per-window add-half of the coherence weld)

  Loop4's window step is `contigLookupSubStep = contigWindowAddStep(complTable) ;
  contigReduceGate` (RealModexpLoop4Contig).  `Loop4CohReduce` already closed the REDUCE
  half's coherence-preserving channel (`contigReduceGateCoh_channel_eq_conj` = reversible-twin
  conjugation on a superposition).  This file closes the LOOKUP-ADD half.

  The measured `contigWindowAddStep` (RealModexpLoop1Contig) is
      copyWindowTo(addr)  ;  unaryQROMAt(read T[addr] onto the addend)  ;
      relocatedAdderCircuit(Q += addend)  ;  mzList(clear the addend)  ;  copyWindowTo(uncopy)
  and its DESTRUCTIVE part is the `mzList` over the addend block: on a superposition the
  `EGate.mz` lifts to a Z-basis measure-and-reset that DECOHERES wherever the addend word
  differs across branches.  (At the `mzList` point the addend still holds `T[addr]` -- the
  relocated adder RESTORES the addend, `relocated_addendRestored` -- so it is a genuine word
  release.)

  ## THE COHERENCE-PRESERVING RELEASE THAT FITS THIS LAYOUT (honest reuse)

  The paper's uncomputation is X-basis / coherence-preserving.  The repo has TWO proven
  coherence-preserving word releases:

    * the SHARED single-lookup release `sharedWordRelease` (proven perfect-clear by
      `OurSharedReleasePerfectClear.our_sharedReleasePerfectClear`), and
    * the Bennett coherent re-read release (`babbushReadInPlaceCoh`,
      `babbushLookupAddCohBennett_channel`).

  BOTH are HARD-WIRED to the INTERLEAVED `ulookup_*` layout: their `GoodState`/`decAddr`/
  `phaseLookup` read the control at `ulookup_ctrl_idx = 0`, the address at
  `ulookup_address_idx i = 1 + 2 i`, and the AND-ancillas at `ulookup_and_idx i = 1 + 2 i + 1`.
  But `contigWindowAddStep`'s QROM is `unaryQROMAt (fun k => addBase + k) bits T addrBase
  ancBase w 0 0` -- a FULLY PARAMETRIC `addrBase`/`ancBase` layout (the `ContigLayout` stacks
  `Q < addend < address < anc`, so the address is at `addrBase > addBase`, NOT at `1 + 2 i`).
  So `sharedWordRelease`'s `decAddr` would read the WRONG wires -- the shared-release instantiation
  does NOT fit `contigWindowAddStep`.  (See the honest-stop note at the end of this file.)

  The coherence-preserving release that DOES fit the parametric layout is the pure-`Gate`
  Bennett reversible re-read `unaryQROMAtRev` (ModExpAtUnmul): after the adder restores the
  addend to `T[addr]`, a SECOND reversible read XORs `T[addr]` back to `|0...0>`.  The repo has
  ALREADY assembled `copyWindowTo ; unaryQROMAtRev ; adder ; unaryQROMAtRev ; copyWindowTo`
  into the seed-clean reversible twin `contigWindowAddStepRev` (PerPrimeBodyRev), with:
    * `contigWindowAddStepRev_agrees`     -- its `Gate.applyNat` = the measured
      `contigWindowAddStep`'s `EGate.applyNat` on every clean loop1 per-window input, and
    * `contigWindowAddStepRev_wellTyped`  -- it is well-typed at `dim` (OraclePlumbing).

  ## WHAT THIS FILE DELIVERS (each `#verify_clean`, axioms subset {propext, Classical.choice, Quot.sound})

    (A) `contigWindowAddStepCoh` -- the coherence-preserving loop4 window lookup-add: the
        reversible twin `contigWindowAddStepRev` (destructive `mzList` REPLACED by the Bennett
        reversible re-read) lifted to a density block `Com.embedU (Gate.toUCom dim ...)`.  A
        real `BaseCom dim`.

    (B) `contigWindowAddStepCoh_channel` -- ** THE CRUX **: on ANY loaded superposition family
        `sum_i alpha_i |e i>`, the coherent window add-step's density channel EQUALS the
        reversible-twin UNITARY CONJUGATION
          `uc_eval (WindowAddRevTwin) * rho * (uc_eval WindowAddRevTwin)^H`,
        with `WindowAddRevTwin := Gate.toUCom dim (contigWindowAddStepRev ...)`.  Coherences
        PRESERVED (the Z-basis `mzList` decoheres this; the reversible re-read does NOT).
        UNCONDITIONAL given the twin's well-typedness (fed via `contigWindowAddStepRev_wellTyped`
        in `..._channel_of_layout`).

    (C) `contigWindowAddStepCoh_channel_of_layout` -- (B) with the well-typedness DISCHARGED from
        the concrete `ContigLayout`-shaped register bounds (via `contigWindowAddStepRev_wellTyped`),
        so no abstract `hwt` is left open.

    (D) `contigWindowAddStepCoh_channel_measured` -- (B) with the twin's per-branch Boolean action
        RE-EXPRESSED as the MEASURED `contigWindowAddStep`'s output on the loaded family (via
        `contigWindowAddStepRev_agrees`): the coherent channel produces the pure density of the
        family `sum_i alpha_i |EGate.applyNat contigWindowAddStep (e i)>`.  This is what makes the
        channel genuinely RELATE the coherent object to the measured circuit (not a self-referential
        weld): the reversible-twin conjugation carries the SAME value output the destructive mz-step
        computes, coherences intact.

    (E) `contigLookupSubStepCoh_channel` -- the COMPOSED one-window channel: add-coh (this file's
        `contigWindowAddStepCoh`) THEN reduce-coh (`Loop4CohReduce.contigReduceGateCoh`), whose
        channel = conjugation by the PRODUCT twin `uc_eval Rreduce * WindowAddRevTwin`.  Assembled
        by chaining (B) with `contigReduceGateCoh_channel_eq_conj`, the two conjugations composing
        into one (a single reversible-twin conjugation on the superposition).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false/vacuous weld.
  ASCII-only comments.  NOT wired into any aggregate root; edits no existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.MeasuredCoherentUncompute
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRev
import FormalRV.Audit.Gidney2025.Modexp.Select.OraclePlumbing
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4CohReduce

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.Loop4WindowCohChannel

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_embedU)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
  (contigWindowAddStep ContigLayout)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
  (contigWindowAddStepRev contigWindowAddStepRev_agrees)
open FormalRV.Audit.Gidney2025.OraclePlumbing (contigWindowAddStepRev_wellTyped)
open Matrix

noncomputable section

/-============================================================================
  Sec.A -- THE COHERENCE-PRESERVING loop4 WINDOW LOOKUP-ADD `contigWindowAddStepCoh`.

  The measured `contigWindowAddStep`'s destructive `mzList` addend release is REPLACED by
  the Bennett reversible re-read (`unaryQROMAtRev`), giving the pure-`Gate` reversible twin
  `contigWindowAddStepRev`; we lift it to a density block with `Com.embedU`.  The read/add
  prefix and the release are ALL reversible, so the whole is a coherence-transparent block.
============================================================================-/

/-- **[A] -- THE COHERENCE-PRESERVING loop4 WINDOW LOOKUP-ADD** (density-level `BaseCom`).  The
    reversible twin `contigWindowAddStepRev` (copy addr ; reversible QROM read ; relocated adder ;
    Bennett reversible re-read [replaces the destructive `mzList`] ; uncopy addr), lifted to a
    density unitary block `Com.embedU (Gate.toUCom dim ...)`.  This is the loop4 window lookup-add
    with the destructive addend measurement REPLACED by the paper-faithful coherence-preserving
    reversible re-read release. -/
def contigWindowAddStepCoh
    (dim w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat) :
    BaseCom dim :=
  Com.embedU (Gate.toUCom dim
    (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j))

/-- **The reversible window twin as a density unitary** -- `WindowAddRevTwin`, the conjugation
    the coherent window add-step realises. -/
def WindowAddRevTwin
    (dim w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat) :
    BaseUCom dim :=
  Gate.toUCom dim (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j)

/-============================================================================
  Sec.B -- ** THE CRUX: THE COHERENT WINDOW ADD-STEP CHANNEL ON A SUPERPOSITION. **

  On ANY loaded family `sum_i alpha_i |e i>`, the coherent window add-step's density channel
  EQUALS the reversible-twin unitary conjugation.  Coherences preserved.  A direct
  `embedU_gate_on_superposition` (the block is a permutation, so it conjugates the density) plus
  `conj_outer_product` (re-fold the pushed-through family into a conjugation).
============================================================================-/

/-- **[B] -- ★★★ THE COHERENT WINDOW ADD-STEP CHANNEL (the crux).**  On the loaded superposition
    `sum_i alpha_i |e i>`, given the twin is well-typed at `dim` (`hwt`), the coherent window
    lookup-add's density channel EQUALS the reversible-twin conjugation
      `uc_eval (WindowAddRevTwin ...) * (psi psi^H) * (uc_eval WindowAddRevTwin ...)^H`.
    The destructive `mzList` would decohere this; the reversible Bennett re-read does NOT. -/
theorem contigWindowAddStepCoh_channel
    {dim : Nat} {iota : Type*}
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (hwt : Gate.WellTyped dim
      (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j))
    (s : Finset iota) (alpha : iota → ℂ) (e : iota → Nat → Bool) :
    c_eval (contigWindowAddStepCoh dim w bits dlogBase addBase ancBase addrBase yBase T j)
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = Framework.uc_eval (WindowAddRevTwin dim w bits dlogBase addBase ancBase addrBase yBase T j)
          * ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
              * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
          * (Framework.uc_eval (WindowAddRevTwin dim w bits dlogBase addBase ancBase addrBase yBase T j))ᴴ := by
  -- unfold both the coherent object and the twin to the concrete `Gate.toUCom dim (rev-twin)`.
  simp only [contigWindowAddStepCoh, WindowAddRevTwin]
  set G := contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j with hG
  -- the block is a permutation, so it pushes the family through per branch.
  rw [embedU_gate_on_superposition G hwt s alpha e]
  -- re-fold the pushed-through family into a conjugation by the twin.
  have hRevpsi : Framework.uc_eval (Gate.toUCom dim G)
        * (∑ i ∈ s, alpha i • f_to_vec dim (e i))
      = ∑ i ∈ s, alpha i • f_to_vec dim (Gate.applyNat G (e i)) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim G hwt (e i)]
  rw [conj_outer_product (Framework.uc_eval (Gate.toUCom dim G))
        (∑ i ∈ s, alpha i • f_to_vec dim (e i)), hRevpsi]

/-============================================================================
  Sec.C -- WELL-TYPEDNESS DISCHARGED FROM THE CONCRETE LAYOUT.
============================================================================-/

/-- **[C] -- THE COHERENT WINDOW ADD-STEP CHANNEL with `hwt` DISCHARGED.**  (B) with the twin's
    well-typedness supplied from the concrete `ContigLayout`-shaped register bounds via
    `contigWindowAddStepRev_wellTyped` -- no abstract well-typedness hypothesis left open. -/
theorem contigWindowAddStepCoh_channel_of_layout
    {dim : Nat} {iota : Type*}
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (h0 : 0 < dim) (hw : 0 < w)
    (hgap : dlogBase + bits ≤ addBase)
    (haddr_hi : addBase + bits < addrBase)
    (haddr_anc : addrBase + w ≤ ancBase)
    (hanc_dim : ancBase + w ≤ dim)
    (hcarry_dim : addBase + bits < dim)
    (hsrc_dim : ∀ i, i < w → yBase + j * w + i < dim)
    (hsrc_ne_addr : ∀ i k, i < w → k < w → yBase + j * w + i ≠ addrBase + k)
    (s : Finset iota) (alpha : iota → ℂ) (e : iota → Nat → Bool) :
    c_eval (contigWindowAddStepCoh dim w bits dlogBase addBase ancBase addrBase yBase T j)
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = Framework.uc_eval (WindowAddRevTwin dim w bits dlogBase addBase ancBase addrBase yBase T j)
          * ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
              * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
          * (Framework.uc_eval (WindowAddRevTwin dim w bits dlogBase addBase ancBase addrBase yBase T j))ᴴ :=
  contigWindowAddStepCoh_channel w bits dlogBase addBase ancBase addrBase yBase T j
    (contigWindowAddStepRev_wellTyped w bits dlogBase addBase ancBase addrBase yBase T j dim
      h0 hw hgap haddr_hi haddr_anc hanc_dim hcarry_dim hsrc_dim hsrc_ne_addr)
    s alpha e

/-============================================================================
  Sec.D -- THE CHANNEL RELATES THE COHERENT OBJECT TO THE MEASURED CIRCUIT.

  On the loaded family the twin's per-branch Boolean action reproduces the MEASURED
  `contigWindowAddStep`'s output (`contigWindowAddStepRev_agrees`).  So the coherent channel
  = the pure density of the MEASURED value-output family, coherences preserved.  This is what
  makes the weld genuine: the reversible-twin conjugation carries EXACTLY the value the
  destructive mz-step computes.
============================================================================-/

/-- **[D] -- THE COHERENT WINDOW CHANNEL = PURE DENSITY OF THE MEASURED VALUE-OUTPUT FAMILY.**
    On the loaded window family (each `e i` a clean loop1 per-window input: `ContigLayout`,
    clean QROM ancillas/addend/carry/address, ctrl set, `Q_dlog = dlog0 i`, exponent window `j`
    holds `v i < 2^w`, `T (v i) < 2^bits`), the coherent window add-step's density channel EQUALS
    the pure density of the family `sum_i alpha_i |EGate.applyNat contigWindowAddStep (e i)>` --
    the MEASURED step's own value output -- with coherences preserved.  The twin's per-branch
    action = the measured step's (via `contigWindowAddStepRev_agrees`), so the reversible-twin
    conjugation genuinely carries the measured circuit's value output. -/
theorem contigWindowAddStepCoh_channel_measured
    {dim : Nat} {iota : Type*}
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (T : Nat → Nat) (j : Nat)
    (hwt : Gate.WellTyped dim
      (contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j))
    (hw : 0 < w) (hbits : 0 < bits)
    (s : Finset iota) (alpha : iota → ℂ) (e : iota → Nat → Bool)
    (dlog0 v : iota → Nat)
    (hL : ∀ i ∈ s, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hv : ∀ i ∈ s, v i < 2 ^ w)
    (hdlog0 : ∀ i ∈ s, dlog0 i < 2 ^ bits)
    (hTv : ∀ i ∈ s, T (v i) < 2 ^ bits)
    (hctrl : ∀ i ∈ s, e i 0 = true)
    (hanc : ∀ i ∈ s, ∀ k, k < w → e i (ancBase + k) = false)
    (haddend : ∀ i ∈ s, ∀ k, k < bits → e i (addBase + k) = false)
    (hcarry : ∀ i ∈ s, e i (addBase + bits) = false)
    (haddr : ∀ i ∈ s, ∀ k, k < w → e i (addrBase + k) = false)
    (hdlog : ∀ i ∈ s, decodeReg (fun k => dlogBase + k) bits (e i) = dlog0 i)
    (hwin : ∀ i ∈ s, ∀ k, k < w → e i (yBase + j * w + k) = (v i).testBit k) :
    c_eval (contigWindowAddStepCoh dim w bits dlogBase addBase ancBase addrBase yBase T j)
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim
              (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) (e i)))
          * (∑ i ∈ s, alpha i • f_to_vec dim
              (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) (e i)))ᴴ := by
  set G := contigWindowAddStepRev w bits dlogBase addBase ancBase addrBase yBase T j with hG
  -- push the family through the coherent block (per branch).
  have hpush : c_eval (contigWindowAddStepCoh dim w bits dlogBase addBase ancBase addrBase yBase T j)
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim (Gate.applyNat G (e i)))
          * (∑ i ∈ s, alpha i • f_to_vec dim (Gate.applyNat G (e i)))ᴴ := by
    show c_eval (Com.embedU (Gate.toUCom dim G)) _ = _
    exact embedU_gate_on_superposition G hwt s alpha e
  rw [hpush]
  -- on the loaded family, the twin's per-branch action = the measured step's.
  have hagree : ∀ i ∈ s, Gate.applyNat G (e i)
      = EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) (e i) :=
    fun i hi => by
      rw [hG]
      exact contigWindowAddStepRev_agrees w bits dlogBase addBase ancBase addrBase yBase T j
        (dlog0 i) (v i) (e i) (hL i hi) hw (hv i hi) hbits (hdlog0 i hi) (hTv i hi)
        (hctrl i hi) (hanc i hi) (haddend i hi) (hcarry i hi) (haddr i hi) (hdlog i hi) (hwin i hi)
  -- rewrite both family sums branch-by-branch.
  have hLsum : (∑ i ∈ s, alpha i • f_to_vec dim (Gate.applyNat G (e i)))
      = ∑ i ∈ s, alpha i • f_to_vec dim
          (EGate.applyNat (contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase T j) (e i)) :=
    Finset.sum_congr rfl (fun i hi => by rw [hagree i hi])
  rw [hLsum]

/-============================================================================
  Sec.E -- THE COMPOSED ONE-WINDOW CHANNEL (add-coh THEN reduce-coh).

  `contigLookupSubStep = contigWindowAddStep(complTable) ; contigReduceGate` (RealModexpLoop4Contig).
  The coherent one-window step is `contigWindowAddStepCoh(complTable) ; contigReduceGateCoh`; its
  density channel = conjugation by the PRODUCT twin `uc_eval Rreduce * WindowAddRevTwin`.  Chains
  this file's Sec.B with `Loop4CohReduce.contigReduceGateCoh_channel_eq_conj`, the two
  conjugations composing into one reversible-twin conjugation on the superposition.
============================================================================-/

/-- **[E] -- THE COHERENT ONE-WINDOW LOOKUP-SUB CHANNEL (add-coh THEN reduce-coh).**  Compose the
    coherent window lookup-add (Sec.B, with `T := complTable ...` -- the coset SUBTRACT table) with
    the coherent reduce (`Loop4CohReduce.contigReduceGateCoh`).  The resulting density channel =
    conjugation by the PRODUCT twin `uc_eval Rreduce * WindowAddRevTwin`, where `WindowAddRevTwin`
    is the add twin (Sec.B) and `Rreduce` is any reversible reduce twin reproducing the measured
    reduce's flag-clear on the ADD-STEP-loaded family (its `hRev` value hypothesis, the
    `contigReduceGateFullRev` twin's Boolean action).  Both halves are the reversible-twin
    conjugation on the superposition; they compose into ONE conjugation.  Coherences PRESERVED
    end-to-end across the whole window step. -/
theorem contigLookupSubStepCoh_channel
    {dim : Nat} {iota : Type*}
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase : Nat)
    (Tsub : Nat → Nat) (trunc : Nat) (j : Nat)
    (hwtAdd : Gate.WellTyped dim
      (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j))
    -- the add-step twin (Sec.B):
    (Radd : BaseUCom dim)
    (hRaddDef : Radd = WindowAddRevTwin dim w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j)
    -- the reduce twin (Loop4CohReduce.Sec.E):
    (Rreduce : BaseUCom dim)
    -- the coherent-reduce channel hypotheses (Loop4CohReduce.contigReduceGateCoh_channel_eq_conj):
    (hflag : flagPos < dim)
    (hacc_ne : ∀ i, i < n + 1 → flagPos ≠ accBase + i)
    (htp_ne : ∀ i, i < n + 1 → flagPos ≠ tPos + i)
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat  : accBase + (n + 2) < tPos)
    (htc  : tPos + (n + 2) < cadBase)
    (hdim : cadBase + (n + 2) + 1 ≤ dim)
    (hflag_cmp : ∀ i, i < n + 2 → flagPos ≠ cmpBase + i)
    (hflag_cad : ∀ i, i < n + 2 → flagPos ≠ cadBase + i)
    (hflag_cadc : flagPos ≠ cadBase + (n + 2))
    (hflag_acctop : flagPos ≠ accBase + (n + 1))
    (hflag_accc : flagPos ≠ accBase + (n + 2))
    (hflag_ttop : flagPos ≠ tPos + (n + 1))
    (hflag_tc : flagPos ≠ tPos + (n + 2))
    (s : Finset iota) (alpha : iota → ℂ) (e : iota → Nat → Bool)
    (x0 t : iota → Nat)
    (hwtRed : Gate.WellTyped dim
      (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc))
    (hx0 : ∀ i ∈ s, x0 i < trunc) (ht : ∀ i ∈ s, t i < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    -- the reduce's loaded-family hypotheses read the ADD-COH OUTPUT family
    --   `d i := Gate.applyNat (contigWindowAddStepRev ... Tsub ...) (e i)`
    -- (the state fed to the reduce is the add-step twin's output on `e i`):
    (hload_flag : ∀ i ∈ s,
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) flagPos
        = ((x0 i + (2 ^ (n + 1) - t i)) % 2 ^ (n + 1)).testBit n)
    (hload_y : ∀ i ∈ s, decodeReg (fun k => accBase + k) (n + 1)
        (Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)))
        = FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.cosetStepVal (x0 i) (t i) trunc)
    (hload_t : ∀ i ∈ s, decodeReg (fun k => tPos + k) (n + 1)
        (Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i))) = t i)
    (hg_cmp0 : ∀ i ∈ s, ∀ k, k < n + 2 →
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (cmpBase + k) = false)
    (hg_cad0 : ∀ i ∈ s, ∀ k, k < n + 2 →
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (cadBase + k) = false)
    (hg_cadc : ∀ i ∈ s,
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (cadBase + (n + 2)) = false)
    (hg_acctop : ∀ i ∈ s,
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (accBase + (n + 1)) = false)
    (hg_accc : ∀ i ∈ s,
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (accBase + (n + 2)) = false)
    (hg_ttop : ∀ i ∈ s,
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (tPos + (n + 1)) = false)
    (hg_tc : ∀ i ∈ s,
        Gate.applyNat (FormalRV.Audit.Gidney2025.Loop4CohReduce.reducePreGate accBase addBase flagPos n trunc)
          (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)) (tPos + (n + 2)) = false)
    -- the reduce twin `Rreduce` reproduces the measured reduce's value output on the add-coh family:
    (hRevReduce : ∀ i ∈ s, Framework.uc_eval Rreduce
        * f_to_vec dim (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i))
        = f_to_vec dim (EGate.applyNat
            (FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.contigReduceGate accBase addBase flagPos n trunc)
            (Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)))) :
    c_eval
        (Com.useq
          (contigWindowAddStepCoh dim w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j)
          (FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh dim accBase addBase flagPos tPos cmpBase cadBase n trunc))
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = (Framework.uc_eval Rreduce * Framework.uc_eval Radd)
          * ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
              * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
          * (Framework.uc_eval Rreduce * Framework.uc_eval Radd)ᴴ := by
  -- abbreviate the add-coh output family `d i`.
  set d : iota → Nat → Bool :=
    fun i => Gate.applyNat (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) (e i)
    with hd
  -- Radd * (sum alpha |e i>) = sum alpha |d i>  (the add twin pushes the family per branch).
  have hRadd_psi : Framework.uc_eval Radd * (∑ i ∈ s, alpha i • f_to_vec dim (e i))
      = ∑ i ∈ s, alpha i • f_to_vec dim (d i) := by
    rw [hRaddDef]
    simp only [WindowAddRevTwin]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Matrix.mul_smul,
        uc_eval_toUCom_acts_on_basis dim
          (contigWindowAddStepRev w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j) hwtAdd (e i)]
  -- STEP 1: the add-coh block conjugates by Radd, producing the family `sum_i alpha_i |d i>`.
  rw [c_eval_useq]
  rw [contigWindowAddStepCoh_channel w4 (n + 1) accBase addBase ancBase addrBase residBase Tsub j
        hwtAdd s alpha e, ← hRaddDef]
  rw [conj_outer_product (Framework.uc_eval Radd) (∑ i ∈ s, alpha i • f_to_vec dim (e i)), hRadd_psi]
  -- STEP 2: the reduce-coh block conjugates the `d`-family by Rreduce.
  rw [FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_channel_eq_conj
        accBase addBase flagPos tPos cmpBase cadBase n trunc hflag hacc_ne htp_ne hcma hat htc hdim
        hflag_cmp hflag_cad hflag_cadc hflag_acctop hflag_accc hflag_ttop hflag_tc Rreduce
        s alpha d x0 t hwtRed hx0 ht htrunc_pos htrunc_band
        hload_flag hload_y hload_t hg_cmp0 hg_cad0 hg_cadc hg_acctop hg_accc hg_ttop hg_tc
        hRevReduce]
  -- STEP 3: compose the two conjugations into one by the product twin.  Both sides equal
  -- `((Rreduce*Radd)*E) * ((Rreduce*Radd)*E)^H`; establish that vector equality and fold.
  have hprod : Framework.uc_eval Rreduce * Framework.uc_eval Radd
        * (∑ i ∈ s, alpha i • f_to_vec dim (e i))
      = Framework.uc_eval Rreduce * (∑ i ∈ s, alpha i • f_to_vec dim (d i)) := by
    rw [Matrix.mul_assoc, hRadd_psi]
  rw [conj_outer_product (Framework.uc_eval Rreduce) (∑ i ∈ s, alpha i • f_to_vec dim (d i)),
      conj_outer_product (Framework.uc_eval Rreduce * Framework.uc_eval Radd)
        (∑ i ∈ s, alpha i • f_to_vec dim (e i)),
      hprod]

end

/-============================================================================
  VERIFICATION GATES -- all defs/theorems axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigWindowAddStepCoh_channel
#verify_clean FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigWindowAddStepCoh_channel_of_layout
#verify_clean FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigWindowAddStepCoh_channel_measured
#verify_clean FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigLookupSubStepCoh_channel

#print axioms FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigWindowAddStepCoh_channel
#print axioms FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigWindowAddStepCoh_channel_measured
#print axioms FormalRV.Audit.Gidney2025.Loop4WindowCohChannel.contigLookupSubStepCoh_channel

/-============================================================================
  HONEST-STOP NOTE -- the SHARED-release (paper-exact count) instantiation does NOT fit.

  The prompt preferred the SHARED single-lookup release `sharedWordRelease`
  (`OurSharedReleasePerfectClear.our_sharedReleasePerfectClear`) for the paper-exact count.
  It does NOT fit `contigWindowAddStep`'s layout, for a precise structural reason:

    * `our_sharedReleasePerfectClear`'s hypotheses `GoodState w (g i)` and `hword`
      (`g i (pos j) = (T (decAddr w (g i))).testBit j`) are HARD-WIRED to the interleaved
      `ulookup_*` layout: `GoodState` reads the control at `ulookup_ctrl_idx = 0` and the
      AND-ancillas at `ulookup_and_idx i = 1 + 2 i + 1`; `decAddr w` reads the address wires at
      `ulookup_address_idx i = 1 + 2 i`.  (Same for the Bennett coherent read
      `babbushReadInPlaceCoh = unaryQROMPosCoh ulookup_address_idx ulookup_and_idx pos ...`.)

    * `contigWindowAddStep`'s QROM is `unaryQROMAt (fun k => addBase + k) bits T addrBase ancBase
      w 0 0` -- a FULLY PARAMETRIC `addrBase`/`ancBase` layout.  In the actual `ContigLayout`
      the stacking is `Q_dlog < addend < address < anc`, so the address register is at
      `addrBase >= addBase + bits + 1` and the AND-ancillas at `ancBase >= addrBase + w`, NOT at
      `1 + 2 i` / `1 + 2 i + 1`.  Hence `decAddr` would read the WRONG wires and the shared
      release's perfect-clear hypotheses cannot be instantiated against this circuit without an
      address-layout ADAPTER reconciling `ulookup_address_idx` with `addrBase + i` (a separate,
      non-mechanical brick).

  RESOLUTION taken here (honest, fully proven): the coherence-preserving release that DOES fit the
  parametric layout is the Bennett reversible re-read `unaryQROMAtRev` -- the exact release the
  repo already uses in the seed-clean reversible twin `contigWindowAddStepRev`.  The coherent
  object `contigWindowAddStepCoh = embedU (Gate.toUCom dim contigWindowAddStepRev)` therefore
  REPLACES the destructive `mzList` by this coherence-preserving re-read, and its channel is the
  reversible-twin conjugation on the superposition (Sec.B/D), UNCONDITIONALLY.  The paper-exact
  COUNT of the shared-release variant is a separate resource concern (the value/coherence weld and
  the count are counted on different objects per the repo's paper-faithful-count rule); the
  shared-release adapter is left as a precisely-isolated residual, NOT forced.
============================================================================-/

end FormalRV.Audit.Gidney2025.Loop4WindowCohChannel
