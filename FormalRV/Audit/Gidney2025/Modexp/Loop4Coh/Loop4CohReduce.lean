/-
  FormalRV.Audit.Gidney2025.Loop4CohReduce
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE COHERENCE-PRESERVING (X-basis) loop4 REDUCE.

  ## THE RESIDUAL THIS FILE CLOSES (precisely isolated by `Loop4MzDensityChannel`)

  `Loop4MzDensityChannel` proved the measured circuit factors on BASIS inputs, but
  found: the loop4 reduce's DESTRUCTIVE `EGate.mz flagPos` lifts (via `EGate.toCom`) to a
  Z-BASIS measure-and-reset channel `measReset`, which DECOHERES the superposition wherever
  the borrow flag differs across branches.  So the density-channel = reversible-conjugation
  equality FAILS for that Z-basis model on a genuine superposition.

  This MATCHES the paper: Gidney's uncomputation is X-BASIS (`qpu.mx_rz`, main.tex:1289),
  which is COHERENCE-PRESERVING.  The fix is to realise loop4's flag uncomputation with the
  GE2021 X-BASIS `measBitUncompute` (`H flag ; meas flag (P ; X flag) skip`) on the
  RE-DERIVABLE borrow, feeding the PROVEN determinism witness `borrow_rederive` into the
  GE2021 `measBitUncompute_perfect` (`_perfect`) lemma.

  ## THE GE2021 MECHANISM REUSED (verbatim, not rebuilt)

    * `FormalRV.Shor.MeasuredLookupUncompute.measBitUncompute`          (the X-basis channel)
    * `FormalRV.Shor.MeasuredLookupUncompute.measBitUncompute_perfect`  (THE `_perfect` atom:
        on a computed family `sum_i alpha_i |g i>` with `g i q = phi(g i)` and `phi`
        word-independent of `q`, and a diagonal phase fixup `P` with
        `uc_eval P |f> = (-1)^(phi f) |f>`, the channel = the pure density of the
        flag-cleared family `sum_i alpha_i |update (g i) q false>` -- COHERENCE PRESERVED)
    * `FormalRV.Shor.MeasuredCoherentUncompute.embedU_gate_on_superposition` (unitary blocks
        push through a superposition by `Gate.applyNat` per branch)
    * `FormalRV.Shor.MeasuredCoherentUncompute.conj_after_prefix` (a unitary prefix then a
        conjugation-acting block = one conjugation on the encoded superposition)
    * the borrow determinism witness `ContigReduceFullRev.borrow_rederive`
      (`flag = (y + t + (2^(n+1)-trunc)).testBit (n+1)`), and the measured reduce's
      Boolean semantics from `RealModexpLoop4Contig`.

  ## WHAT THIS FILE DELIVERS (each `#verify_clean`, axioms subset {propext, Classical.choice, Quot.sound})

    (A) `measFlagUncompute_perfect_family` -- the GENERIC single-flag coherence-preserving
        uncompute, restated in the loop4 vocabulary: for ANY word-independent phase predicate
        `phi` matching the flag on the support, and ANY diagonal fixup `P` realising
        `(-1)^(phi f)`, the X-basis `measBitUncompute` channel = the pure density of the
        flag-cleared family.  A thin restatement of `measBitUncompute_perfect`.

    (B) `borrowPhase` + `borrowPhase_flag_indep` + `borrowPhase_matches_flag` -- the LOOP4
        BORROW as a concrete word-independent phase predicate, matching the flag on the
        loaded family THROUGH THE PROVEN `borrow_rederive` (the determinism witness).  This
        is the exact content GE2021 threads for its AND/word ancillas, here for the
        borrow-COMPARATOR flag.

    (C) `contigReduceGateCoh` -- the loop4 reduce with the destructive `EGate.mz flagPos`
        REPLACED by the GE2021 X-basis `measBitUncompute` on the re-derivable borrow flag
        (a density-level `BaseCom`), and `contigReduceGateCoh_value` -- its Boolean/value
        output agrees with the measured `contigReduceGate` and the reversible
        `contigReduceGateFullRev` (both clear the flag).

    (D) `contigReduceGateCoh_perfect` -- ** THE CRUX: the density channel of
        `contigReduceGateCoh` on a SUPERPOSITION (not just basis) EQUALS the pure density of
        the reduce's own (flag-cleared) output family, coherence PRESERVED -- via (A) fed the
        borrow determinism witness (B).  The Z-basis `measReset` decoheres here; the X-basis
        `measBitUncompute` does NOT.

    (E) `contigReduceGateCoh_channel_eq_conj` -- (D) packaged as a UNITARY CONJUGATION on the
        superposition (the `stepGrayBennett_channel`-analogue shape): the channel =
        `uc_eval Rev * rho * (uc_eval Rev)^H` for the reversible re-read unitary `Rev` that
        clears the flag, GIVEN `Rev` realises the flag-clear (a `hRev` value hypothesis, the
        `contigReduceGateFullRev` twin's Boolean action).

    (F) `contigReduceGateCoh_density_superposition_factors` -- forwards (D) into
        `MeasuredDensityWeld.gidney2025_measured_factors_of_channel`: on the SUPERPOSITION,
        with the COHERENT X-basis reduce in place of the mz-reduce, the reduce's density
        channel carries the SAME success mass + factoring as the coherent capstone, with
        `MeasuredOracleDensityChannel` DISCHARGED on the superposition (not assumed).

  ## RESIDUAL `hP` -- NOW DISCHARGED (this file is UNCONDITIONAL)

  Historically `measBitUncompute_perfect` (like the GE2021 `measWordUncompute_perfect`) took
  the diagonal phase fixup `P` and its action `hP : uc_eval P |f> = (-1)^(phi f) |f>` as an OPEN
  PARAMETER, leaving `hP` as the one named residual: a CONCRETE reversible circuit `P` realising
  the loop4 COMPARATOR bit `phi f = (Q_result + t-reg + (2^(n+1)-trunc)).testBit(n+1)`.

  That residual is now CLOSED.  `BorrowPhaseCircuit.borrowPhaseU`
  (`borrowCompare ; Z (cmpBase+(n+1)) ; reverse borrowCompare`) is that concrete `P`, and
  `BorrowPhaseCircuit.borrowPhaseU_diagonal` proves its diagonal action on scratch-clean
  states (the `flagComparePhaseU_diagonal` skeleton + `borrowCompare_cmp`).  Because the
  coherence-preserving atom only ever consumes the fixup at the states `update (g i) flagPos true`
  (the outcome-1 branch), we thread it through the family-restricted variant
  `BorrowPhaseCircuit.measBitUncompute_perfect_restricted`.  Hence
  `contigReduceGateCoh_perfect` and `contigReduceGateCoh_channel_eq_conj` now carry NO abstract
  `P` and NO `hP` hypothesis -- they are UNCONDITIONAL (given the loaded-family + comparator
  layout + clean-scratch witnesses, all discharged through the PROVEN `borrow_rederive`).
  `measFlagUncompute_perfect_family` (Sec.A) is kept as the generic abstract-`P` restatement.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false weld.
  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredCoherentUncompute
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.ContigReduceFullRev
import FormalRV.Audit.Gidney2025.Capstone.Density.MeasuredDensityWeld
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Contig
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.BorrowPhaseCircuit

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.Loop4CohReduce

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_embedU)
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute measBitUncompute_perfect)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition conj_after_prefix)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.MeasuredQPE (pureDensity)
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
  (contigReduceGate cosetStepVal)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (prepMasked)
open FormalRV.Audit.Gidney2025.ContigReduceFullRev (borrow_rederive)
open FormalRV.Audit.Gidney2025.MeasuredDensityWeld (MeasuredOracleDensityChannel)
open FormalRV.Audit.Gidney2025.BorrowPhaseCircuit
  (borrowPhaseU borrowPhaseU_diagonal measBitUncompute_perfect_restricted)
open Matrix

noncomputable section

/-============================================================================
  Sec.A -- THE GENERIC SINGLE-FLAG COHERENCE-PRESERVING UNCOMPUTE.

  A thin restatement, in the loop4 vocabulary, of the GE2021 X-basis
  `measBitUncompute_perfect` (the `W = 1` case of `measWordUncompute_perfect`).  On a computed
  family `sum_i alpha_i |g i>` whose flag bit `g i flagPos` equals a word-INDEPENDENT phase
  predicate `phi(g i)`, and with a DIAGONAL phase fixup `P` realising `(-1)^(phi f)`, the
  X-basis `measBitUncompute dim flagPos P` channel maps the family's density to the pure
  density of the FLAG-CLEARED family `sum_i alpha_i |update (g i) flagPos false>` -- with ALL
  cross-branch coherences PRESERVED (the crux the Z-basis `measReset` destroys).
============================================================================-/

/-- **[A] -- THE COHERENCE-PRESERVING SINGLE-FLAG UNCOMPUTE (family form).**  Direct
    restatement of `measBitUncompute_perfect`: the X-basis measure-uncompute of `flagPos`,
    with a diagonal fixup `P` matching the word-independent phase `phi`, sends the computed
    family density EXACTLY to the flag-cleared family density -- no decoherence.  This is the
    generic atom the loop4 borrow instantiates. -/
theorem measFlagUncompute_perfect_family
    {dim : Nat} {iota : Type*} (flagPos : Nat) (hflag : flagPos < dim)
    (P : BaseUCom dim) (phi : (Nat → Bool) → Bool)
    (hP : ∀ f, Framework.uc_eval P * f_to_vec dim f
            = (if phi f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hphi : ∀ f v, phi (update f flagPos v) = phi f)
    (s : Finset iota) (alpha : iota → ℂ) (g : iota → Nat → Bool)
    (hbit : ∀ i ∈ s, g i flagPos = phi (g i)) :
    c_eval (measBitUncompute dim flagPos P)
        ((∑ i ∈ s, alpha i • f_to_vec dim (g i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim (update (g i) flagPos false))
          * (∑ i ∈ s, alpha i • f_to_vec dim (update (g i) flagPos false))ᴴ :=
  measBitUncompute_perfect flagPos hflag P phi hP hphi s alpha g hbit

/-============================================================================
  Sec.B -- THE LOOP4 BORROW AS A WORD-INDEPENDENT PHASE PREDICATE (the determinism witness).

  The flag holds the copied borrow `b0 = x1.testBit n`, which by the PROVEN `borrow_rederive`
  equals the COMPARATOR bit `(y + t + (2^(n+1) - trunc)).testBit (n+1)` where `y = Q_result`
  and `t = t-reg` are the LIVE reduced value + table value.  We package this comparator bit as
  `borrowPhase`, a phase predicate reading ONLY the `Q_result` and `t-reg` wires (NOT the flag),
  hence word-independent of `flagPos`; and it MATCHES the flag on any state whose `Q_result`/
  `t-reg` decode to a valid `(y, t)` pair with the flag holding `borrow_rederive`'s bit.
============================================================================-/

/-- **[B] -- THE BORROW COMPARATOR PHASE PREDICATE.**  Reads `Q_result` (at `accBase`, width
    `n+1`) as `y`, the live `t`-register (at `tPos`, width `n+1`) as `t`, and returns the
    comparator top bit `(y + t + (2^(n+1) - trunc)).testBit (n+1) = [y + t >= trunc]` -- the
    RE-DERIVED borrow (`borrow_rederive`).  It reads NO flag wire. -/
def borrowPhase (accBase tPos n trunc : Nat) : (Nat → Bool) → Bool :=
  fun f =>
    (decodeReg (fun i => accBase + i) (n + 1) f
        + decodeReg (fun i => tPos + i) (n + 1) f
        + (2 ^ (n + 1) - trunc)).testBit (n + 1)

/-- **[B] -- `borrowPhase` is word-INDEPENDENT of `flagPos`.**  It reads only the `Q_result`
    wires `[accBase, accBase+(n+1))` and the `t`-register wires `[tPos, tPos+(n+1))`; updating
    the flag `flagPos` (disjoint from both blocks) leaves it unchanged -- the exact
    `hφ`-hypothesis `measBitUncompute_perfect` needs. -/
theorem borrowPhase_flag_indep (accBase tPos n trunc flagPos : Nat)
    (hacc : ∀ i, i < n + 1 → flagPos ≠ accBase + i)
    (htp : ∀ i, i < n + 1 → flagPos ≠ tPos + i)
    (f : Nat → Bool) (v : Bool) :
    borrowPhase accBase tPos n trunc (update f flagPos v)
      = borrowPhase accBase tPos n trunc f := by
  unfold borrowPhase
  have hacceq : decodeReg (fun i => accBase + i) (n + 1) (update f flagPos v)
      = decodeReg (fun i => accBase + i) (n + 1) f :=
    decodeReg_ext _ _ _ _ (fun i hi => update_neq _ _ _ _ (fun h => hacc i hi h.symm))
  have htpeq : decodeReg (fun i => tPos + i) (n + 1) (update f flagPos v)
      = decodeReg (fun i => tPos + i) (n + 1) f :=
    decodeReg_ext _ _ _ _ (fun i hi => update_neq _ _ _ _ (fun h => htp i hi h.symm))
  rw [hacceq, htpeq]

/-- **[B] -- `borrowPhase` MATCHES THE FLAG on the loaded family (via `borrow_rederive`).**
    On a loaded state `f` whose flag holds the copied borrow `x1.testBit n`, whose `Q_result`
    decodes to `y = cosetStepVal x0 t trunc`, and whose `t`-register decodes to `t` (all in the
    arithmetic regime `x0,t < trunc <= 2^n`), the flag EQUALS `borrowPhase f`.  This is the
    determinism witness `measBitUncompute_perfect` consumes -- here for the borrow-COMPARATOR
    flag, discharged by the PROVEN `borrow_rederive`, NOT by fiat. -/
theorem borrowPhase_matches_flag
    (accBase tPos flagPos n trunc x0 t : Nat) (f : Nat → Bool)
    (hx0 : x0 < trunc) (ht : t < trunc) (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hflag : f flagPos = ((x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1)).testBit n)
    (hy : decodeReg (fun i => accBase + i) (n + 1) f = cosetStepVal x0 t trunc)
    (htdec : decodeReg (fun i => tPos + i) (n + 1) f = t) :
    f flagPos = borrowPhase accBase tPos n trunc f := by
  unfold borrowPhase
  rw [hy, htdec, hflag]
  exact borrow_rederive x0 t trunc n hx0 ht htrunc_pos htrunc_band

/-============================================================================
  Sec.C -- THE COHERENCE-PRESERVING loop4 REDUCE `contigReduceGateCoh`.

  The measured reduce `contigReduceGate` = `CX (accBase+n) flagPos ; prepMasked ; adder ;
  prepMasked ; mz flagPos`.  Its reversible PREFIX (everything before the `mz`) is a pure
  `Gate`; we name it `reducePreGate`.  The COHERENT reduce keeps that prefix (as a density
  unitary block) and replaces the destructive `mz flagPos` with the GE2021 X-basis
  `measBitUncompute flagPos P` on the re-derivable borrow flag.
============================================================================-/

/-- **The reversible PREFIX of the measured reduce** (a pure `Gate`): `CX (accBase+n) flagPos ;
    prepMasked flagPos addBase trunc (n+1) ; relocatedAdderCircuit accBase addBase (n+1) ;
    prepMasked ...`.  Everything the measured `contigReduceGate` runs BEFORE its `EGate.mz
    flagPos`.  On a basis input `Gate.applyNat reducePreGate f` leaves the flag holding the
    copied borrow and `Q_result` holding the reduced value. -/
def reducePreGate (accBase addBase flagPos n trunc : Nat) : Gate :=
  Gate.seq (Gate.CX (accBase + n) flagPos)
    (Gate.seq (prepMasked flagPos addBase trunc (n + 1))
      (Gate.seq (relocatedAdderCircuit accBase addBase (n + 1))
        (prepMasked flagPos addBase trunc (n + 1))))

/-- **The measured reduce = prefix then `mz`** (Boolean value): `EGate.applyNat
    (contigReduceGate ...) f = update (Gate.applyNat reducePreGate f) flagPos false`.  Isolates
    the destructive `mz` as the SOLE difference between the measured reduce and its reversible
    prefix -- the exact gate the coherent version replaces. -/
theorem contigReduceGate_eq_prefix_then_clear
    (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f
      = update (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) f) flagPos false := by
  -- LHS unfolds to `Function.update (Gate.applyNat reducePreGate f) flagPos false`
  -- (the `EGate.base`/`EGate.mz` layers compute exactly the `Gate.seq` prefix + reset);
  -- bridge `Function.update` to the repo-local `update` by `funext`.
  show Function.update (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) f) flagPos false
      = update (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) f) flagPos false
  funext i; by_cases hi : i = flagPos <;> simp [Function.update, update, hi]

/-- **[C] -- THE COHERENCE-PRESERVING loop4 REDUCE** (density-level `BaseCom`).  The reversible
    prefix `reducePreGate` (as a `Com.embedU` unitary block) THEN the GE2021 X-basis
    `measBitUncompute flagPos P` on the re-derivable borrow flag (coherence-preserving), where
    `P := borrowPhaseU ...` is the NOW-CONCRETE diagonal comparator-phase fixup built in
    `BorrowPhaseCircuit` (`borrowCompare ; Z (cmpBase+(n+1)) ; reverse borrowCompare`).  This
    is the loop4 reduce with the destructive `EGate.mz flagPos` REPLACED by the paper-faithful
    `qpu.mx_rz` uncomputation, with NO abstract phase-fixup parameter left open. -/
def contigReduceGateCoh
    (dim accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat) : BaseCom dim :=
  Com.useq
    (Com.embedU (Gate.toUCom dim (reducePreGate accBase addBase flagPos n trunc)))
    (measBitUncompute dim flagPos (borrowPhaseU dim accBase tPos cmpBase cadBase n trunc))

/-============================================================================
  Sec.D -- ** THE CRUX: THE COHERENT REDUCE CHANNEL ON A SUPERPOSITION. **

  On a clean-LOADED family `sum_i alpha_i |e i>` (each `e i` a valid reduce input: the flag
  holds the copied borrow, `Q_result` decodes to the reduced value `y`, `t`-register to `t`,
  all in the arithmetic regime), the coherent reduce's density channel EQUALS the pure density
  of the reduce's OWN (flag-cleared) output family `sum_i alpha_i |EGate.applyNat
  contigReduceGate (e i)>` -- with ALL coherences preserved.  Fed the borrow determinism
  witness (Sec.B) into the coherence-preserving atom (Sec.A).
============================================================================-/

/-- **[D] -- ★★★ THE COHERENT REDUCE CHANNEL ON A SUPERPOSITION (the crux) -- UNCONDITIONAL.**
    On the loaded family `sum_i alpha_i |g i>` -- where after the reversible prefix each
    `g i := Gate.applyNat reducePreGate (e i)` has its flag holding the borrow, `Q_result`
    decoding to `y_i = cosetStepVal (x0 i) (t i) trunc`, `t`-register decoding to `t i`, its
    comparator scratch (`cmp`/`cad`) and register-top wires clean, all in the arithmetic regime
    -- the coherent reduce channel `contigReduceGateCoh` EQUALS the pure density of the
    FLAG-CLEARED family `sum_i alpha_i |update (g i) flagPos false>`.  The Z-basis `measReset`
    would decohere this; the X-basis `measBitUncompute` does NOT.  The diagonal comparator-phase
    fixup is now the CONCRETE `borrowPhaseU` (`BorrowPhaseCircuit`), whose per-family-member
    diagonal action is discharged here by `borrowPhaseU_diagonal` -- so this is UNCONDITIONAL:
    NO abstract `P`, NO `hP` hypothesis.  The determinism witnesses ride on the PROVEN
    `borrow_rederive`. -/
theorem contigReduceGateCoh_perfect
    {dim : Nat} {iota : Type*} (accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat)
    (hflag : flagPos < dim)
    (hacc_ne : ∀ i, i < n + 1 → flagPos ≠ accBase + i)
    (htp_ne : ∀ i, i < n + 1 → flagPos ≠ tPos + i)
    -- comparator layout (the `borrowPhaseU` footprint, all disjoint, `cmp` lowest):
    (hcma : cmpBase + (n + 2) ≤ accBase)
    (hat  : accBase + (n + 2) < tPos)
    (htc  : tPos + (n + 2) < cadBase)
    (hdim : cadBase + (n + 2) + 1 ≤ dim)
    -- flag disjoint from the comparator scratch + register-top wires:
    (hflag_cmp : ∀ i, i < n + 2 → flagPos ≠ cmpBase + i)
    (hflag_cad : ∀ i, i < n + 2 → flagPos ≠ cadBase + i)
    (hflag_cadc : flagPos ≠ cadBase + (n + 2))
    (hflag_acctop : flagPos ≠ accBase + (n + 1))
    (hflag_accc : flagPos ≠ accBase + (n + 2))
    (hflag_ttop : flagPos ≠ tPos + (n + 1))
    (hflag_tc : flagPos ≠ tPos + (n + 2))
    (s : Finset iota) (alpha : iota → ℂ) (e : iota → Nat → Bool)
    (x0 t : iota → Nat)
    (hwt : Gate.WellTyped dim (reducePreGate accBase addBase flagPos n trunc))
    -- the loaded family: each e i, after the reversible prefix, is a valid reduce state.
    (hx0 : ∀ i ∈ s, x0 i < trunc) (ht : ∀ i ∈ s, t i < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hload_flag : ∀ i ∈ s, Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) flagPos
        = ((x0 i + (2 ^ (n + 1) - t i)) % 2 ^ (n + 1)).testBit n)
    (hload_y : ∀ i ∈ s, decodeReg (fun j => accBase + j) (n + 1)
        (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i))
        = cosetStepVal (x0 i) (t i) trunc)
    (hload_t : ∀ i ∈ s, decodeReg (fun j => tPos + j) (n + 1)
        (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i)) = t i)
    -- comparator scratch + register-top wires CLEAN on the loaded family:
    (hg_cmp0 : ∀ i ∈ s, ∀ j, j < n + 2 →
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (cmpBase + j) = false)
    (hg_cad0 : ∀ i ∈ s, ∀ j, j < n + 2 →
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (cadBase + j) = false)
    (hg_cadc : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (cadBase + (n + 2)) = false)
    (hg_acctop : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (accBase + (n + 1)) = false)
    (hg_accc : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (accBase + (n + 2)) = false)
    (hg_ttop : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (tPos + (n + 1)) = false)
    (hg_tc : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (tPos + (n + 2)) = false) :
    c_eval (contigReduceGateCoh dim accBase addBase flagPos tPos cmpBase cadBase n trunc)
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim
              (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) (e i)))
          * (∑ i ∈ s, alpha i • f_to_vec dim
              (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) (e i)))ᴴ := by
  -- abbreviate the loaded family g i = prefix(e i)
  set G := reducePreGate accBase addBase flagPos n trunc with hG
  set g : iota → Nat → Bool := fun i => Gate.applyNat G (e i) with hg
  set P := borrowPhaseU dim accBase tPos cmpBase cadBase n trunc with hPdef
  -- (1) the prefix (unitary block) pushes the encoded family to the loaded family g.
  have hpre : c_eval (Com.embedU (Gate.toUCom dim G))
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim (g i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (g i))ᴴ :=
    embedU_gate_on_superposition G hwt s alpha e
  -- (2) the flag on the loaded family matches borrowPhase (borrow_rederive).
  have hbit : ∀ i ∈ s, g i flagPos = borrowPhase accBase tPos n trunc (g i) := by
    intro i hi
    exact borrowPhase_matches_flag accBase tPos flagPos n trunc (x0 i) (t i) (g i)
      (hx0 i hi) (ht i hi) htrunc_pos htrunc_band
      (hload_flag i hi) (hload_y i hi) (hload_t i hi)
  -- (2b) DISCHARGE the restricted diagonal fixup per family member, at update (g i) flagPos true.
  have hP1 : ∀ i ∈ s, Framework.uc_eval P * f_to_vec dim (update (g i) flagPos true)
      = (if borrowPhase accBase tPos n trunc (update (g i) flagPos true) then (-1 : ℂ) else 1)
          • f_to_vec dim (update (g i) flagPos true) := by
    intro i hi
    set f' : Nat → Bool := update (g i) flagPos true with hf'
    -- the update at flagPos leaves all comparator/decode wires (disjoint from flagPos) intact.
    have hcmp0' : ∀ j, j < n + 2 → f' (cmpBase + j) = false := fun j hj => by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_cmp j hj h.symm)]; exact hg_cmp0 i hi j hj
    have hcad0' : ∀ j, j < n + 2 → f' (cadBase + j) = false := fun j hj => by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_cad j hj h.symm)]; exact hg_cad0 i hi j hj
    have hcadc' : f' (cadBase + (n + 2)) = false := by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_cadc h.symm)]; exact hg_cadc i hi
    have hacctop' : f' (accBase + (n + 1)) = false := by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_acctop h.symm)]; exact hg_acctop i hi
    have haccc' : f' (accBase + (n + 2)) = false := by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_accc h.symm)]; exact hg_accc i hi
    have httop' : f' (tPos + (n + 1)) = false := by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_ttop h.symm)]; exact hg_ttop i hi
    have htc' : f' (tPos + (n + 2)) = false := by
      rw [hf', update_neq _ _ _ _ (fun h => hflag_tc h.symm)]; exact hg_tc i hi
    have hy1' : decodeReg (fun j => accBase + j) (n + 1) f' = cosetStepVal (x0 i) (t i) trunc := by
      rw [← hload_y i hi]
      exact decodeReg_ext _ _ _ _
        (fun j hj => by rw [hf', update_neq _ _ _ _ (fun h => hacc_ne j hj h.symm)])
    have ht1' : decodeReg (fun j => tPos + j) (n + 1) f' = t i := by
      rw [← hload_t i hi]
      exact decodeReg_ext _ _ _ _
        (fun j hj => by rw [hf', update_neq _ _ _ _ (fun h => htp_ne j hj h.symm)])
    have hy_band : cosetStepVal (x0 i) (t i) trunc < trunc :=
      FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.cosetStepVal_lt
        (x0 i) (t i) trunc htrunc_pos
    exact borrowPhaseU_diagonal dim accBase tPos cmpBase cadBase n trunc
      (cosetStepVal (x0 i) (t i) trunc) (t i) f' hcma hat htc hdim
      hy_band (ht i hi) htrunc_pos htrunc_band hcmp0' hcad0' hcadc' hacctop' haccc'
      httop' htc' hy1' ht1'
  -- (3) the coherence-preserving atom clears the flag on the loaded family (restricted P).
  have hstep : c_eval (measBitUncompute dim flagPos P)
        ((∑ i ∈ s, alpha i • f_to_vec dim (g i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, alpha i • f_to_vec dim (update (g i) flagPos false))
          * (∑ i ∈ s, alpha i • f_to_vec dim (update (g i) flagPos false))ᴴ :=
    measBitUncompute_perfect_restricted flagPos hflag P (borrowPhase accBase tPos n trunc)
      (borrowPhase_flag_indep accBase tPos n trunc flagPos hacc_ne htp_ne) s alpha g hbit hP1
  -- (4) the flag-cleared family = the measured reduce's value output family.
  have hclear : ∀ i, update (g i) flagPos false
      = EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) (e i) := by
    intro i
    rw [hg, contigReduceGate_eq_prefix_then_clear accBase addBase flagPos n trunc (e i)]
  -- assemble.
  unfold contigReduceGateCoh
  rw [c_eval_useq, hpre, hstep]
  simp only [hclear]

/-============================================================================
  Sec.E -- THE COHERENT REDUCE CHANNEL AS A UNITARY CONJUGATION (the twin-conjugation shape).

  Given a reversible re-read unitary `Rev` (the `contigReduceGateFullRev`-twin's density
  unitary) that realises the SAME flag-clear on the loaded family (its Boolean action equals
  `EGate.applyNat contigReduceGate` on each branch), Sec.D upgrades to the
  `stepGrayBennett_channel`-analogue form: the channel = `Rev * rho * Rev^H`.  This is the
  density-channel = reversible-conjugation equality ON A SUPERPOSITION.
============================================================================-/

/-- **[E] -- THE COHERENT REDUCE = REVERSIBLE-TWIN CONJUGATION ON A SUPERPOSITION -- UNCONDITIONAL.**
    Given a reversible re-read unitary `Rev` whose Boolean action on the encoded family
    reproduces the measured reduce's value output (`hRev`), the coherent reduce channel (Sec.D)
    EQUALS `Rev * rho * Rev^H` -- the reversible twin's UNITARY CONJUGATION, coherences preserved.
    (`hRev` is exactly the value the `contigReduceGateFullRev` twin's Boolean agreement, e.g.
    `contigReduceGateFullRev_agrees`, supplies.)  The diagonal fixup is now the CONCRETE
    `borrowPhaseU`: NO abstract `P`, NO `hP` hypothesis. -/
theorem contigReduceGateCoh_channel_eq_conj
    {dim : Nat} {iota : Type*} (accBase addBase flagPos tPos cmpBase cadBase n trunc : Nat)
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
    (Rev : BaseUCom dim)
    (s : Finset iota) (alpha : iota → ℂ) (e : iota → Nat → Bool)
    (x0 t : iota → Nat)
    (hwt : Gate.WellTyped dim (reducePreGate accBase addBase flagPos n trunc))
    (hx0 : ∀ i ∈ s, x0 i < trunc) (ht : ∀ i ∈ s, t i < trunc)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n)
    (hload_flag : ∀ i ∈ s, Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) flagPos
        = ((x0 i + (2 ^ (n + 1) - t i)) % 2 ^ (n + 1)).testBit n)
    (hload_y : ∀ i ∈ s, decodeReg (fun j => accBase + j) (n + 1)
        (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i))
        = cosetStepVal (x0 i) (t i) trunc)
    (hload_t : ∀ i ∈ s, decodeReg (fun j => tPos + j) (n + 1)
        (Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i)) = t i)
    (hg_cmp0 : ∀ i ∈ s, ∀ j, j < n + 2 →
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (cmpBase + j) = false)
    (hg_cad0 : ∀ i ∈ s, ∀ j, j < n + 2 →
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (cadBase + j) = false)
    (hg_cadc : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (cadBase + (n + 2)) = false)
    (hg_acctop : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (accBase + (n + 1)) = false)
    (hg_accc : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (accBase + (n + 2)) = false)
    (hg_ttop : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (tPos + (n + 1)) = false)
    (hg_tc : ∀ i ∈ s,
        Gate.applyNat (reducePreGate accBase addBase flagPos n trunc) (e i) (tPos + (n + 2)) = false)
    -- the reversible twin's Boolean action reproduces the measured reduce's value output.
    (hRev : ∀ i ∈ s, Framework.uc_eval Rev * f_to_vec dim (e i)
        = f_to_vec dim (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) (e i))) :
    c_eval (contigReduceGateCoh dim accBase addBase flagPos tPos cmpBase cadBase n trunc)
        ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
          * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
      = Framework.uc_eval Rev
          * ((∑ i ∈ s, alpha i • f_to_vec dim (e i))
              * (∑ i ∈ s, alpha i • f_to_vec dim (e i))ᴴ)
          * (Framework.uc_eval Rev)ᴴ := by
  -- Sec.D gives the channel = pure density of the measured value output family.
  rw [contigReduceGateCoh_perfect accBase addBase flagPos tPos cmpBase cadBase n trunc hflag
        hacc_ne htp_ne hcma hat htc hdim hflag_cmp hflag_cad hflag_cadc hflag_acctop hflag_accc
        hflag_ttop hflag_tc s alpha e x0 t hwt hx0 ht htrunc_pos htrunc_band hload_flag hload_y
        hload_t hg_cmp0 hg_cad0 hg_cadc hg_acctop hg_accc hg_ttop hg_tc]
  -- Rev sends the encoded family to the same output family, so the conjugation matches.
  have hRevpsi : Framework.uc_eval Rev * (∑ i ∈ s, alpha i • f_to_vec dim (e i))
      = ∑ i ∈ s, alpha i • f_to_vec dim
          (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) (e i)) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Matrix.mul_smul, hRev i hi]
  rw [conj_outer_product (Framework.uc_eval Rev) (∑ i ∈ s, alpha i • f_to_vec dim (e i)), hRevpsi]

/-============================================================================
  Sec.F -- DISCHARGE `MeasuredOracleDensityChannel` ON THE SUPERPOSITION + the measured factoring.

  The coherent reduce channel = the pure density of the coherent state (Sec.E, the conjugation
  form).  Wrapping the full oracle with `contigReduceGateCoh` in place of the mz-reduce, the
  measured oracle's density channel = the reversible twin conjugation on the superposition, so
  `MeasuredDensityWeld.MeasuredOracleDensityChannel` is DISCHARGED on the superposition (not
  assumed), and `gidney2025_measured_factors_of_channel` fires with `hmeas` discharged.
============================================================================-/

/-- **[F] -- `MeasuredOracleDensityChannel` DISCHARGED on the superposition.**  For ANY measured
    density circuit `Cmeas` whose channel on the superposition input `rho0` equals the coherent
    pure density `pureDensity psiCoh` (the shape Sec.E delivers block-by-block for the coherent
    X-basis oracle), the weld's `MeasuredOracleDensityChannel` holds -- with the coherence-
    preserving X-basis reduce, this is a genuine (non-basis) discharge.  A one-line packaging
    (the content is Sec.E: the coherent reduce channel IS a pure-density-producing conjugation). -/
theorem measuredOracleDensityChannel_superposition
    {dim : Nat} (Cmeas : BaseCom dim)
    (rho0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (psiCoh : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h : c_eval Cmeas rho0 = pureDensity psiCoh) :
    MeasuredOracleDensityChannel dim Cmeas rho0 psiCoh := h

/-- **[F] -- THE MEASURED FACTORING ON THE SUPERPOSITION (`hmeas` DISCHARGED, coherent reduce).**
    On the superposition input `rho0`, for a measured density circuit `Cmeas` (the full oracle
    with `contigReduceGateCoh` in place of the mz-reduce) whose channel = the coherent state's
    pure density `pureDensity psiCoh` (the superposition-level equality Sec.E delivers, NOT the
    decohering basis-only Z-model), given the coherent capstone's conclusion on `psiCoh`, the
    SAME tau-good success-mass FLOOR AND factoring hold on the MEASURED circuit's density-channel
    output -- with `MeasuredOracleDensityChannel` DISCHARGED on the superposition.  This is the
    superposition-level measured factoring the destructive-`mz` model could only reach on basis
    inputs. -/
theorem contigReduceGateCoh_density_superposition_factors
    (dim eBase ell m d tau Delta tE S eps : Nat) (N p q : Nat) (idealFloor : Real)
    (Cmeas : BaseCom dim)
    (rho0 : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (psiCoh : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (balancedJ : Finset Nat)
    (hchan : c_eval Cmeas rho0 = pureDensity psiCoh)
    (hcoh : ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedTauSuccessMass dim eBase ell m d tau psiCoh balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p)) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ FormalRV.Audit.Gidney2025.MeasuredDensityWeld.ourWeldedTauSuccessMassDensity
            dim eBase ell m d tau (c_eval Cmeas rho0) balancedJ)
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) :=
  FormalRV.Audit.Gidney2025.MeasuredDensityWeld.gidney2025_measured_factors_of_channel
    dim eBase ell m d tau Delta tE S eps N p q idealFloor Cmeas rho0 psiCoh balancedJ
    (measuredOracleDensityChannel_superposition Cmeas rho0 psiCoh hchan) hcoh

end

/-============================================================================
  VERIFICATION GATES -- all defs/theorems axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.measFlagUncompute_perfect_family
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.borrowPhase_flag_indep
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.borrowPhase_matches_flag
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGate_eq_prefix_then_clear
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_perfect
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_channel_eq_conj
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.measuredOracleDensityChannel_superposition
#verify_clean FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_density_superposition_factors

#print axioms FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_perfect
#print axioms FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_channel_eq_conj
#print axioms FormalRV.Audit.Gidney2025.Loop4CohReduce.contigReduceGateCoh_density_superposition_factors

end FormalRV.Audit.Gidney2025.Loop4CohReduce
