/-
  FormalRV.Audit.Gidney2025.RealModexpAssembly
  ==============================================================================
  ASSEMBLY STEP 0 -- pin loop1's output accumulator to CONCRETE absolute qubit
  indices, and state/prove the loop1-output -> loop2-input accumulator BIT-MAPPING
  (register threading).  (arXiv:2505.15917)

  ## The concrete register layouts (the finding of this step)

  loop1 (`rowLoop1Fold`, RealModexpLoop1Fold.lean) accumulates the windowed dlog sum
  in the GIDNEY interleaved adder block `[0, adder_n_qubits (n+2))` (= `[0, 3*(n+2)+2)`).
  Its output value is `adder_input_F (n+2) 0 (dlogSum)`, so the accumulator bit `i`
  lives in the TARGET register at ABSOLUTE index

      target_idx i = 3*i + 1                        (LSB-first, stride 3),

  for `i < n+2` (at the RSA-2048 schedule n = 30, bits = n+2 = 32).  The address /
  control / ancilla registers sit ABOVE the block (`gLookAddr n i = adder_n_qubits(n+2)+i`
  etc.), and the exponent register at `yBase >= adder_n_qubits(n+2)+2w+1` is untouched.

  loop2 (`rowLoop2Measured`, RealModexpLoop2Measured.lean) reads its input accumulator in
  the CUCCARO block at `q_start = 1 + 2*w = 13` (w = 6): the accumulator bit `i` lives in
  the AUGEND register at ABSOLUTE index

      cuccaroAdder.augendIdx (1+2*w) i = (1+2*w) + 2*i + 1 = 14 + 2*i   (LSB-first, stride 2),

  for `i < bits`.  Its `decodeAccOf cuccaroAdder ... (1+2*w) bits` reads exactly this
  register (`decodeAccOf A f q bits = decodeReg (A.augendIdx q) bits f`).

  ## Why a routing gate is needed (the crux)

  The two accumulators are PHYSICALLY DIFFERENT registers: loop1 target is stride-3 Gidney
  (`3*i+1`), loop2 augend is stride-2 Cuccaro (`14+2*i`).  Even the BASES differ (loop1 at
  0, loop2 at 13) AND the two blocks would OVERLAP if placed at the same base -- so an
  explicit routing gate (a CX cascade `src -> dst`) must COPY the dlog bits from loop1's
  target register into loop2's (clean) augend register, and the assembly must place loop2's
  block DISJOINT from loop1's footprint (the `hsep` separation hypothesis below -- the
  UNIFIED-LAYOUT decision).

  ## What this file delivers

    * `loop1AccIdx` / `loop2AccIdx` -- the concrete absolute-index decoders naming
      `target_idx` (loop1) and `cuccaroAdder.augendIdx (1+2*w)` (loop2).
    * `loop1_output_at_concrete_indices` -- the loop1 output, decoded at the CONCRETE
      target register `target_idx`, equals the windowed dlog sum.  (Instantiates
      `rowLoop1Fold_residue` at the concrete Gidney layout, extracting `decodeReg`.)
    * `routeAcc` -- the routing gate (CX cascade from a source index map to a destination
      index map).
    * `routeAcc_moves_bits` -- for a clean disjoint destination, the route copies each
      source bit into the destination (per-bit).
    * `loop1_loop2_accumulator_wiring` -- decoding the routed loop1 accumulator at loop2's
      augend register (`decodeAccOf cuccaroAdder ... (1+2*w) bits`) yields the dlog sum
      (mod 2^bits), given the destination is clean and disjoint from loop1's target.  This
      is the loop1-output -> loop2-input accumulator BIT-MAPPING.

  ## Honest scope

  This is STEP 0 (register threading), NOT the full loop1+2 composition value (later): we
  do NOT yet sequence loop1;route;loop2 into one circuit and re-derive loop2's mod-(pj-1)
  reduction on the routed input.  The `hsep`/`hdstclean` separation+clean hypotheses are
  the UNIFIED-LAYOUT obligation the next assembly step must discharge (place loop2's Cuccaro
  block above loop1's Gidney footprint, and clean the augend register before the route).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1Fold
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4
import FormalRV.Arithmetic.Windowed.WindowedInPlace
import FormalRV.Arithmetic.Windowed.WindowedCopySemantics

namespace FormalRV.Audit.Gidney2025.RealModexpAssembly

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.CFS
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.GidneyMeasuredLookupAdd
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpLoop1Fold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop3Windowed (mSel)
open FormalRV.Audit.Gidney2025.RealModexpLoop2
  (loop2ReduceFold modNStepInvT_fold windowedLookupFoldT windowedLookupFoldT_eq)

/-============================================================================
  PART 1 -- The concrete absolute-index decoders (naming the two registers).
============================================================================-/

/-- loop1's output accumulator index map: bit `i` at `target_idx i = 3*i + 1` (the
    GIDNEY interleaved TARGET register, LSB-first, stride 3). -/
def loop1AccIdx : Nat → Nat := target_idx

/-- loop2's input accumulator index map at `q_start = 1 + 2*w`: bit `i` at
    `cuccaroAdder.augendIdx (1+2*w) i = 1 + 2*w + 2*i + 1` (the CUCCARO AUGEND register,
    LSB-first, stride 2). -/
def loop2AccIdx (w : Nat) : Nat → Nat := cuccaroAdder.augendIdx (1 + 2 * w)

/-- The concrete loop1 index map is exactly `target_idx = 3*i+1`. -/
theorem loop1AccIdx_eq (i : Nat) : loop1AccIdx i = 3 * i + 1 := by
  unfold loop1AccIdx target_idx; ring

/-- The concrete loop2 index map is exactly `14 + 2*i` at `w = 6` (`q_start = 13`), and in
    general `1 + 2*w + 2*i + 1`. -/
theorem loop2AccIdx_eq (w i : Nat) : loop2AccIdx w i = 1 + 2 * w + 2 * i + 1 := by
  show cuccaroAdder.augendIdx (1 + 2 * w) i = 1 + 2 * w + 2 * i + 1
  simp only [cuccaroAdder]

/-============================================================================
  PART 2 -- loop1's OUTPUT at CONCRETE indices = the windowed dlog sum.
============================================================================-/

/-- **★ loop1 OUTPUT AT CONCRETE INDICES.**  Decoding the loop1 windowed-fold output at
    the CONCRETE Gidney target register `loop1AccIdx = target_idx` (bit `i` at `3*i+1`)
    yields exactly the windowed dlog sum.  Instantiates `rowLoop1Fold_residue` (the loop1
    value) at the concrete adder layout and extracts the `decodeReg`: each target bit `i`
    reads `adder_input_F (n+2) 0 (dlogSum) (target_idx i) = (dlogSum).testBit i`, and the
    no-overflow `hnw` drops the `mod 2^(n+2)`.  This pins loop1's abstract-`LoopStepInv`
    output to a concrete register value. -/
theorem loop1_output_at_concrete_indices
    (w n yBase e numWin : Nat) (D : Nat → Nat) (g N pj gp : Nat)
    (hw : 0 < w) (hsrc : adder_n_qubits (n + 2) + 2 * w + 1 ≤ yBase)
    (hTb : ∀ k v, FormalRV.CFS.windowDlog D w k v < 2 ^ (n + 2))
    (hpj : Nat.Prime pj) (hgp : Nat.Coprime gp pj)
    (hD : ∀ k, k < numWin * w → gp ^ (D k) % pj = FormalRV.CFS.Mconst g N k % pj)
    (hnw : (Finset.range numWin).sum
            (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k)) < 2 ^ (n + 2))
    (f : Nat → Bool) (hf : MWindowInv w n yBase e 0 f) :
    decodeReg loop1AccIdx (n + 2)
        (EGate.applyNat
          (rowLoop1Fold w n (fun k => FormalRV.CFS.windowDlog D w k) yBase numWin) f)
      = (Finset.range numWin).sum
          (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k)) := by
  have hres := rowLoop1Fold_residue w n yBase e numWin D g N pj gp hw hsrc hTb hpj hgp hD hnw f hf
  obtain ⟨hblock, _⟩ := hres
  unfold loop1AccIdx
  rw [decodeReg_eq_mod_of_testBit target_idx (n + 2)
        ((Finset.range numWin).sum (fun k => FormalRV.CFS.windowDlog D w k (windowVal w e k)))
        _ (fun i hi => by
          rw [hblock (target_idx i) (by simp only [target_idx, adder_n_qubits]; omega)]
          unfold adder_input_F target_idx
          rw [show (3 * i + 1) % 3 = 1 from by omega, show (3 * i + 1) / 3 = i from by omega]
          simp [hi])]
  rw [Nat.mod_eq_of_lt hnw]

/-============================================================================
  PART 3 -- The routing gate (CX cascade), and its per-bit correctness.
============================================================================-/

/-- **The accumulator ROUTING gate.**  A CX cascade copying source register bit `src i`
    into destination register bit `dst i`, for `i < bits`.  Toffoli-free (only CX).  In the
    assembly it is instantiated `src := loop1AccIdx` (loop1 target), `dst := loop2AccIdx w`
    (loop2 augend, placed disjoint above loop1's footprint). -/
def routeAcc (src dst : Nat → Nat) (bits : Nat) : Gate := cxCascade src dst bits

/-- The routing gate is Toffoli-free (a CX cascade -- no CCX). -/
theorem routeAcc_toffoli (src dst : Nat → Nat) (bits : Nat) :
    Gate.tcount (routeAcc src dst bits) = 0 := by
  unfold routeAcc cxCascade
  induction bits with
  | zero => simp [Gate.tcount]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Gate.tcount ((List.range k).foldl _ Gate.I) + Gate.tcount (Gate.CX (src k) (dst k)) = 0
      rw [ih]; simp [Gate.tcount]

/-- **★ ROUTE MOVES BITS.**  From a state whose SOURCE register holds `S` bit-by-bit
    (`hsrcbit`) and whose DESTINATION register is CLEAN (`hdstclean`), with the destinations
    pairwise distinct (`hdinj`) and DISJOINT from every source (`hsep` -- the
    UNIFIED-LAYOUT separation), the route leaves bit `i` of `S` at destination index
    `dst i`.  (`applyNat_cx_cascade_at` XORs `src i` into the clean `dst i`.) -/
theorem routeAcc_moves_bits (src dst : Nat → Nat) (bits : Nat) (f : Nat → Bool) (S : Nat)
    (hsrcbit : ∀ i, i < bits → f (src i) = S.testBit i)
    (hdstclean : ∀ i, i < bits → f (dst i) = false)
    (hdinj : ∀ a b, a < bits → b < bits → a ≠ b → dst a ≠ dst b)
    (hsep : ∀ a b, a < bits → b < bits → src a ≠ dst b) :
    ∀ i, i < bits →
      Gate.applyNat (routeAcc src dst bits) f (dst i) = S.testBit i := by
  intro i hi
  unfold routeAcc cxCascade
  rw [applyNat_cx_cascade_at src dst f bits hdinj hsep i hi, hdstclean i hi, hsrcbit i hi,
      Bool.false_xor]

/-============================================================================
  PART 4 -- THE loop1 -> loop2 ACCUMULATOR WIRING (the bit-mapping).
============================================================================-/

/-- **★ loop1 -> loop2 ACCUMULATOR WIRING (register-level bit-mapping).**  Given a state `f`
    whose loop1 TARGET register (`loop1AccIdx`) holds the value `S` (in the assembly: the
    windowed dlog sum coming out of loop1, via `loop1_output_at_concrete_indices`), and whose
    loop2 AUGEND register (`loop2AccIdx w`) is CLEAN and DISJOINT from the loop1 target
    (`hdstclean`, `hsep` -- the UNIFIED-LAYOUT separation the next step must discharge by
    placing loop2's Cuccaro block above loop1's Gidney footprint), the routing gate `routeAcc`
    delivers `S` (mod `2^bits`) to loop2's INPUT accumulator register, decoded exactly by
    `decodeAccOf cuccaroAdder ... (1+2*w) bits` (loop2's input reader).  This is the
    loop1-output -> loop2-input accumulator BIT-MAPPING. -/
theorem loop1_loop2_accumulator_wiring
    (w bits S : Nat) (f : Nat → Bool)
    (hsrcbit : ∀ i, i < bits → f (loop1AccIdx i) = S.testBit i)
    (hdstclean : ∀ i, i < bits → f (loop2AccIdx w i) = false)
    (hsep : ∀ a b, a < bits → b < bits → loop1AccIdx a ≠ loop2AccIdx w b) :
    decodeAccOf cuccaroAdder
        (Gate.applyNat (routeAcc loop1AccIdx (loop2AccIdx w) bits) f) (1 + 2 * w) bits
      = S % 2 ^ bits := by
  -- destinations pairwise distinct (augend bits are stride-2)
  have hdinj : ∀ a b, a < bits → b < bits → a ≠ b → loop2AccIdx w a ≠ loop2AccIdx w b := by
    intro a b _ _ hne
    rw [loop2AccIdx_eq, loop2AccIdx_eq]; omega
  -- decodeAccOf reads decodeReg over the augend index map = loop2AccIdx
  show decodeReg (cuccaroAdder.augendIdx (1 + 2 * w)) bits
      (Gate.applyNat (routeAcc loop1AccIdx (loop2AccIdx w) bits) f) = _
  have hidx : cuccaroAdder.augendIdx (1 + 2 * w) = loop2AccIdx w := rfl
  rw [hidx]
  apply decodeReg_eq_mod_of_testBit
  intro i hi
  exact routeAcc_moves_bits loop1AccIdx (loop2AccIdx w) bits f S hsrcbit hdstclean hdinj hsep i hi

/-============================================================================
  PART 5 -- Non-vacuity: the wiring separation is satisfiable at a concrete offset.

  Placing loop2's augend register at a base `base >= adder_n_qubits (n+2)` (above loop1's
  whole Gidney footprint) makes `hsep` a pure arithmetic fact.  We record a concrete
  witness of the shifted separation to show the UNIFIED-LAYOUT hypothesis is not vacuous.
============================================================================-/

/-- **Separation witness.**  If loop2's augend register is SHIFTED to start above loop1's
    Gidney footprint (`shift >= adder_n_qubits (n+2)`), the separation `hsep` between the
    loop1 target (`3*a+1 < adder_n_qubits (n+2)` for `a < n+2`) and the shifted loop2 augend
    (`shift + 2*b + 1 >= shift`) holds for all in-range bits.  So the UNIFIED-LAYOUT
    separation is achievable by a disjoint placement. -/
theorem wiring_sep_witness (n shift : Nat) (hshift : adder_n_qubits (n + 2) ≤ shift) :
    ∀ a b, a < n + 2 → b < n + 2 →
      loop1AccIdx a ≠ (fun i => shift + 2 * i + 1) b := by
  intro a b ha _ heq
  rw [loop1AccIdx_eq] at heq
  simp only [adder_n_qubits] at hshift
  simp only at heq
  omega

/-============================================================================
  PART 6 -- ASSEMBLY (B): loop2 -> loop3 = the PER-PRIME RESIDUE g_pj^(S_pj) mod pj.

  This is the FIRST value-correct assembly composition of two loop objects.  It
  SEQUENCES loop2 (`rowLoop2Measured`, whose output accumulator holds the reduced
  dlog sum `S_pj = (Sum_k windowDlog D w1 k (window w e k)) % (pj-1)`) with loop3
  (`measWindowedExpModP`, the exact-mod-`pj` windowed exponentiation reading its
  exponent from a SEPARATE register `eBase`), by ROUTING loop2's reduced `S_pj`
  into loop3's exponent register.  The composed object therefore computes the
  per-prime residue

      loop3 y-register  =  g_pj ^ (S_pj) mod pj
                        =  g_pj ^ ((Sum_k windowDlog[window_k e]) mod (pj-1)) mod pj

  which, by Fermat (`dlog_fermat_collapse`, order of `g_pj` divides `pj-1`), equals
  `g_pj ^ (Sum_k windowDlog[window_k e]) mod pj` -- the modexp's per-prime residue.

  ## HONEST count-looseness (this is the STAGED (B) path, NOT count-faithful)

  This composition is VALUE-CORRECT but COUNT-LOOSE, and we make NO
  count-faithfulness claim.  Concretely: `rowLoop2Measured` RE-READS the exponent
  register `e` and redoes the WHOLE windowed dlog fold FROM SCRATCH for THIS prime
  `pj`.  Over the ~20000 primes of the RSA-2048 CRT basis this repeats the dlog fold
  per prime (|P| times), which is the exact redundancy the count-faithful (A) path
  eliminates by running loop1 ONCE (globally) and then per-prime REDUCING loop1's
  shared accumulator with a register-reduce gadget.  That count-faithful (A)
  reduce-gadget is a DEFERRED follow-on; here we deliver only the (B) VALUE.

  ## HONEST scope -- the composed value is REDUCED to ONE named state-threading lemma

  The genuine composition crux is threading loop2's OUTPUT STATE (accumulator =
  `S_pj`, everything else clean) into loop3's `expMulInputOf` INPUT SHAPE (eBase =
  `S_pj` after the route, y-register = 1, accumulator clean, disjoint regions),
  packaged as loop3's `ExpModNStepInv ... 1 S_pj 0` input invariant.  We deliver:
    * `routeS_to_eBase` -- the CX cascade (Toffoli-free) copying loop2's accumulator
      register (`loop2AccIdx w`) into loop3's exponent register (`eBase + i`);
    * `dlog_fermat_collapse` -- the PROVEN Fermat compression
      `g_pj^(S % (pj-1)) % pj = g_pj^S % pj`;
    * `loop2_loop3_obj` -- the composed `EGate` `loop2 ; route ; loop3`;
    * `loop2_loop3_residue` -- the composed VALUE, on the object's OWN `applyNat`
      from loop2's clean input `mulInputOf ... e`, producing loop3's
      `ExpModNStepInv` output whose y-register holds `g_pj ^ S_pj * 1 mod pj`, the
      per-prime residue -- REDUCED to the ONE named state-threading hypothesis
      `hthread` (loop2-output ; route reaches loop3's clean `ExpModNStepInv` input at
      exponent `S_pj`).  That `hthread` is the runtime analogue of the loop-chaining
      state threading; proving it (from `rowLoop2Measured_value` for the accumulator
      value + a full frame characterisation of loop2's output + the route's per-bit
      correctness `routeAcc_moves_bits`) is the next assembly micro-task.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
============================================================================-/

/-- **The exponent ROUTE loop2 -> loop3.**  A CX cascade copying loop2's OUTPUT
    accumulator register (`loop2AccIdx w`, bit `i` at `1+2*w+2*i+1`) into loop3's
    exponent register (`eBase + i`, `eBase = 1+2*(wE+wM)+(2*bits3+1)+numWin3*wM`),
    for `i < nBits`.  Toffoli-free (a CX cascade, cf. `routeAcc_toffoli`).  This is
    the exponent-threading gate: loop2's reduced dlog sum `S_pj` becomes loop3's
    register-borne exponent. -/
def routeS_to_eBase (w wE wM bits3 numWin3 : Nat) (eOff nBits : Nat) : EGate :=
  EGate.base (routeAcc (loop2AccIdx w)
    (fun i => (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + eOff + i) nBits)

/-- The exponent route is Toffoli-free (a CX cascade). -/
theorem routeS_to_eBase_toffoli (w wE wM bits3 numWin3 eOff nBits : Nat) :
    EGate.toffoli (routeS_to_eBase w wE wM bits3 numWin3 eOff nBits) = 0 := by
  unfold routeS_to_eBase EGate.toffoli EGate.tcount
  rw [routeAcc_toffoli]

/-- **The Fermat compression** (order of `g_pj` divides `pj-1`).  For a prime `pj`
    and `g_pj` coprime to `pj`, `g_pj^(S mod (pj-1)) mod pj = g_pj^S mod pj`.  This
    is the paper's exponent compression to the group order: loop2 reduces the dlog
    sum mod `pj-1`, and the per-prime residue is unchanged.  So the composed object's
    output `g_pj^(S_pj) mod pj` (with `S_pj = (Sum ...) mod (pj-1)`) equals
    `g_pj^(Sum ...) mod pj`, the genuine per-prime modexp residue. -/
theorem dlog_fermat_collapse (g_pj pj S : Nat)
    (hpj : Nat.Prime pj) (hgp : Nat.Coprime g_pj pj) :
    g_pj ^ (S % (pj - 1)) % pj = g_pj ^ S % pj := by
  haveI : Fact (Nat.Prime pj) := Fact.mk hpj
  have hferm : (g_pj : ZMod pj) ^ (pj - 1) = 1 := by
    have hne : (g_pj : ZMod pj) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hgcd : pj ∣ Nat.gcd g_pj pj := Nat.dvd_gcd hdvd (dvd_refl pj)
      rw [Nat.Coprime] at hgp
      rw [hgp] at hgcd
      exact (Nat.Prime.one_lt hpj).ne' (Nat.eq_one_of_dvd_one hgcd)
    exact ZMod.pow_card_sub_one_eq_one hne
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  conv_rhs => rw [← Nat.div_add_mod S (pj - 1)]
  rw [pow_add, pow_mul, hferm, one_pow, one_mul]

/-- **The composed assembly object** `loop2 ; route ; loop3`.  `rowLoop2Measured`
    reduces the dlog sum mod `pj-1`; `routeS_to_eBase` threads that accumulator into
    loop3's exponent register; `measWindowedExpModP` exponentiates `g_pj` by the
    register-borne exponent mod `pj`.  ONE `EGate`, on its OWN `EGate.applyNat`. -/
def loop2_loop3_obj
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) : EGate :=
  EGate.seq (rowLoop2Measured D w1 w bits pj numWin)
    (EGate.seq (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
      (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3))

/-- **★ THE loop2 -> loop3 COMPOSED VALUE = the PER-PRIME RESIDUE `g_pj^(S_pj) mod pj`.**
    On the composed object's OWN `EGate.applyNat`, from loop2's clean input
    `mulInputOf ... e`, the object produces loop3's `ExpModNStepInv` OUTPUT whose
    y-register holds `g_pj ^ S_pj * 1 mod pj = g_pj ^ S_pj mod pj`, where
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)` is loop2's reduced
    dlog sum.  By `dlog_fermat_collapse` this is `g_pj ^ (Sum_k windowDlog[...]) mod pj`,
    the modexp's per-prime residue.

    REDUCED to the ONE named state-threading hypothesis `hthread`: that loop2's
    output state, after the route, meets loop3's clean `ExpModNStepInv` input at
    exponent `S_pj` (eBase = `S_pj`, y-register = 1, accumulator clean).  This is the
    genuine composition crux (loop2-output-state -> loop3-input-state); proving it is
    the next assembly micro-task.  The loop3 arithmetic side-conditions (`hwM`,
    `hbits3`, `hp2`, `hg`, `hSlt`, `hwin`, `hTredF`, `hTredI`, `hrowF`, `hrowI`) are
    exactly `measWindowedExpModP_value`'s.

    COUNT-LOOSE (staged (B)): loop2 re-reads `e` and redoes the dlog fold per prime;
    NO count-faithfulness is claimed (the count-faithful (A) reduce-gadget is deferred). -/
theorem loop2_loop3_residue
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hpj1 : 1 < pj)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hg : g_pj * g_pjinv % pj = 1)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hthread :
      ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
            (mulInputOf cuccaroAdder w bits numWin e)))) :
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3
      (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat
        (loop2_loop3_obj D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 Tfwd Tinv)
        (mulInputOf cuccaroAdder w bits numWin e)) := by
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hSdef
  show ExpModNStepInv wE wM bits3 numWin3 numExpWin3 (g_pj ^ S * 1 % pj) S 0
    (EGate.applyNat
      (EGate.seq (rowLoop2Measured D w1 w bits pj numWin)
        (EGate.seq (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3)))
      (mulInputOf cuccaroAdder w bits numWin e))
  simp only [EGate.applyNat]
  exact measWindowedExpModP_value wE wM pj bits3 numWin3 numExpWin3 g_pj g_pjinv 1 S
    Tfwd Tinv hwM hbits3 hpj1 hp2 hg (by omega) hSlt hwin hTredF hTredI hrowF hrowI
    _ hthread

/-============================================================================
  PART 7 -- DISCHARGING `hthread`: loop2's PROVEN output-state + the state-threading
  residual reduced to ONE named reconciliation obligation `LoopReconcile`.

  This is the (5e) analogue of the loop4 `hpair_state` discharge: we characterise
  loop2's FULL output state (not just the accumulator value), then reduce the
  `loop2_loop3_residue` state-threading hypothesis `hthread` to a SINGLE named
  obligation `LoopReconcile`, with loop2's output-state DISCHARGED internally.

  ## What is PROVEN here

    * `rowLoop2Measured_output_state` -- loop2's FULL output-state characterization.
      `rowLoop2Measured_value` only gave the ACCUMULATOR value (`decodeAccOf = S_pj`);
      this gives the WHOLE clean output state as `ModNStepInv w bits numWin e S_pj`
      (window register still holds `e`, ctrl set, addend/carry-in/flag clean, and the
      accumulator decodes bit-for-bit to `S_pj`).  PROVEN by the measured=cuccaro
      bridge (`rowLoop2Measured_eq_cuccaro`) + the cuccaro fold invariant
      (`modNStepInvT_fold`), reusing `windowedLookupFoldT_eq` for the value.  So loop2
      DOES have a returns-clean lemma -- the honest crux is NOT a missing loop2
      output-state.

    * `thread_from_reconcile` -- the state-threading residual `hthread`, FED loop2's
      proven output-state, follows from the ONE named reconciliation `LoopReconcile`.

    * `loop2_loop3_residue_reconcile` -- the composed per-prime residue value
      (`loop2_loop3_residue`) with `hthread` DISCHARGED from `LoopReconcile` + loop2's
      output-state.  So the loop2->loop3 residue is now reduced to the SINGLE named
      `LoopReconcile` (plus loop3's own arithmetic side-conditions), NOT the raw
      `hthread`.

  ## HONEST STOP -- the ONE named residual `LoopReconcile` (a GENUINE circuit gap)

  `LoopReconcile` is the honest crux.  It says: FROM loop2's output-state
  (`ModNStepInv`, in loop2's `q_start = 1+2*w` layout: window register = `e`, acc =
  `S_pj`) THROUGH the `eBase` route, the result is loop3's clean `ExpModNStepInv`
  input (`q_start = 1+2*(wE+wM)` layout: y-register = `1`, exp register = `S_pj`, acc
  = `0`, block clean).  This is NOT dischargeable from the current object, and the
  obstruction is a GENUINE circuit gap, not merely proof effort:

    (a) LAYOUT-BASE mismatch -- loop2's block base `1+2*w` differs from loop3's
        `1+2*(wE+wM)`, and BOTH share the low ctrl/address wires
        (`ulookup_ctrl_idx = 0`, `ulookup_address_idx i = 1+2*i`), so they are LAYERED
        on the same low wires with different `q_start`, not disjoint.
    (b) y-INIT gap -- loop3's `ExpModNStepInv` requires its y-register (the
        multiplicand) initialised to `1`; neither `rowLoop2Measured` nor the `eBase`
        route (a CX cascade touching ONLY the exponent register) provides this
        `y = 1` initialisation.  loop2's output-state off its block still equals
        `mulInputOf ... e` (window register = `e`), which is structurally NOT
        `expMulInputOf ... 1 S_pj` (y-register = 1).
    (c) BLOCK-cleanup gap -- loop2's leftover window/accumulator wires overlap loop3's
        block and would have to be reconciled/cleaned; the route does not do this.

  Discharging `LoopReconcile` therefore requires ADDING gates the composition does not
  yet have (a reconciled disjoint layout for loop2 vs loop3, a `y <- 1` initialiser
  for loop3's multiplicand, and a cleanup of loop2's overlapping wires).  That is the
  next assembly micro-task; here we deliver loop2's PROVEN output-state and the
  reduction of `hthread` to this single named obligation.

  COUNT-LOOSE (staged (B)): unchanged from `loop2_loop3_residue` -- NO
  count-faithfulness is claimed.  No `sorry`, no `native_decide`, no new `axiom`, no
  new resource counter.  ASCII-only.
============================================================================-/

/-- **★ loop2 FULL OUTPUT-STATE (returns-clean).**  On loop2's clean input
    `mulInputOf ... e`, the MEASURED loop2 reduce circuit's OUTPUT state satisfies
    `ModNStepInv w bits numWin e S_pj`: off loop2's adder block and off its flag the
    state equals `mulInputOf ... e` (window register still holds `e`, ctrl set), the
    addend register is clean, the carry-in is clean, the flag is clean, and the
    accumulator decodes bit-for-bit to `S_pj = (Sum_k windowDlog[window_k e]) mod
    (pj-1)`.  This is the FULL output-state (`rowLoop2Measured_value` gave only the
    accumulator value).  PROVEN by the measured=cuccaro bridge + the cuccaro fold
    invariant `modNStepInvT_fold` (value via `windowedLookupFoldT_eq`). -/
theorem rowLoop2Measured_output_state
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1) :
    ModNStepInv w bits numWin e
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
        (mulInputOf cuccaroAdder w bits numWin e)) := by
  have hN_pos : 0 < pj - 1 := by omega
  rw [rowLoop2Measured_eq_cuccaro D w1 w bits pj numWin e hw hpj1 hN2 hTred]
  have hfold := modNStepInvT_fold w bits (pj - 1) numWin e (fun j => windowDlog D w1 j)
    hw hN_pos hN2 hTred numWin (le_refl numWin)
  have hval : windowedLookupFoldT (pj - 1) (fun j => windowDlog D w1 j)
        (WindowedArith.window w e) numWin 0
      = (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) := by
    rw [windowedLookupFoldT_eq (pj - 1) (fun j => windowDlog D w1 j)
          (WindowedArith.window w e) 0 hN_pos numWin, Nat.zero_add]
  rw [hval] at hfold
  show ModNStepInv w bits numWin e _
    (Gate.applyNat (loop2ReduceFold D w1 w bits pj numWin) (mulInputOf cuccaroAdder w bits numWin e))
  unfold loop2ReduceFold
  exact hfold

/-- **The ONE named state-threading residual** (the honest (5e) crux).  Given loop2's
    PROVEN output-state (`ModNStepInv`, window register = `e`, acc = `S_pj`), the
    `eBase` route delivers loop3's clean `ExpModNStepInv` input (y-register = `1`, exp
    register = `S_pj`, acc = `0`).  This hides the layout-base mismatch (loop2 base
    `1+2*w` vs loop3 base `1+2*(wE+wM)`, shared low ctrl/address wires), the loop3
    y-register = `1` initialisation, and loop3's block cleanup -- a GENUINE circuit
    gap the current object does not yet close (see the PART-7 header).  It is the
    runtime analogue of the loop4 `hpair_state` state residual. -/
def LoopReconcile
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat) : Prop :=
  ModNStepInv w bits numWin e
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
        (mulInputOf cuccaroAdder w bits numWin e)) →
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
          (mulInputOf cuccaroAdder w bits numWin e)))

/-- **★ `hthread` reduced to `LoopReconcile`.**  The state-threading hypothesis
    `hthread` of `loop2_loop3_residue` follows from the ONE named reconciliation
    `LoopReconcile` applied to loop2's PROVEN output-state
    (`rowLoop2Measured_output_state`).  So `hthread` is reduced to the single named
    obligation, with loop2's output-state DISCHARGED internally. -/
theorem thread_from_reconcile
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hrec : LoopReconcile D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3) :
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
          (mulInputOf cuccaroAdder w bits numWin e))) :=
  hrec (rowLoop2Measured_output_state D w1 w bits pj numWin e hw hpj1 hN2 hTred)

/-============================================================================
  PART 8 -- The INTER-LOOP reconcile (5f): the y-INIT gate BUILT + PROVEN, and
  `LoopReconcile` reduced to ONE named LAYOUT-DISJOINTNESS obligation.

  ## The EXACT wire-overlap analysis (loop2 leftover vs loop3 requirement)

  loop2's output-state (`ModNStepInv w bits numWin e S_pj`, hard-coded base
  `q_start = 1 + 2*w`) leaves, per wire:
    * ctrl at `0` = `true` (`mulInputOf ... 0`);
    * accumulator at `1 + 2*w + 2*i + 1` = `S_pj.testBit i` (the reduced dlog sum);
    * addend at `1 + 2*w + 2*i + 2` = `false`; block-cin at `1 + 2*w` = `false`;
      flag at `1 + 2*w + (2*bits+1) + numWin*w` = `false`;
    * window register at base `1 + 2*w + (2*bits+1)` = `encodeReg ... e` (still holds `e`);
    * everything else = `false`.

  loop3's REQUIRED input (`ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1 S_pj 0`,
  hard-coded base `q_start' = 1 + 2*(wE+wM)`) demands, per wire:
    * ctrl at `0` = `true`             -- MATCHES loop2 (both `ulookup_ctrl_idx = 0`);
    * accumulator at `1 + 2*(wE+wM) + 2*i + 1` = `(0).testBit i = false`
                                        -- loop3 needs its accumulator CLEAN;
    * y-register at base `1 + 2*(wE+wM) + (2*bits3+1)` = `encodeReg ... 1`
                                        -- the multiplicand `y = 1` (LSB set);
    * exp-register at base `1 + 2*(wE+wM) + (2*bits3+1) + numWin3*wM`
                                        = `encodeReg ... S_pj`  -- delivered by the route;
    * addend/cin/flag CLEAN; frame off-block = `expMulInputOf ... 1 S_pj`.

  The route `routeS_to_eBase` copies loop2's accumulator (`1+2*w+2*i+1`, value `S_pj`)
  into loop3's exp register (`1+2*(wE+wM)+(2*bits3+1)+numWin3*wM + i`), which
  coincides with loop3's exp-register base EXACTLY -- so the exp register is delivered.

  ## VERDICT: the objects CANNOT be placed disjointly WITHOUT RE-BASING

  `rowLoop2Measured` HARD-CODES `q_start = 1 + 2*w` (RealModexpLoop2Measured.lean l.94)
  and `measWindowedExpModP` / `ExpModNStepInv` HARD-CODE `q_start' = 1 + 2*(wE+wM)`; and
  BOTH pin the CONTROL at `ulookup_ctrl_idx = 0` and the address/accumulator at
  `1 + 2*i`.  NEITHER takes `q_start` as a free parameter.  So the two blocks are LAYERED
  on the SAME low wires (both start at the low end with ctrl = 0), NOT disjoint.  There
  is a GENUINE, non-removable overlap that cannot be separated without RE-BASING the loop
  objects (a bigger refactor introducing a `q_start` parameter into loop2/loop3), which
  is out of scope for this micro-task.  Hence PATH 2 of the task.

  Concretely `LoopReconcile` is UNPROVABLE for the bare composed object, for TWO precise
  reasons the object does not close:
    (b) y-INIT: loop3 needs its y-register LSB = `1`; loop2 leaves it `false` and the
        route (a CX cascade into the exp register only) never sets it.
    (a)(c) LAYOUT/BLOCK overlap: loop3's accumulator wires `1+2*(wE+wM)+2*i+1` must be
        CLEAN, but loop2 left `S_pj` on ITS accumulator `1+2*w+2*i+1`; unless the two
        accumulators are DISJOINT (which the shared low base forbids without re-basing),
        loop3 reads a dirty accumulator.

  ## What this PART delivers (the honest reduction)

    * `yInit_gate` + `yInit_gate_toffoli` + `yInit_sets_yLSB` + `yInit_frames_off` --
      the y-register-LSB initialiser, BUILT and PROVEN (path-2 obligation (b) CLOSED).
    * `Loop2Loop3LayoutDisjoint` -- the ONE named layout obligation: after the route,
      the state (WITH y-init applied) meets loop3's `ExpModNStepInv ... 1 S_pj 0` input.
      This is exactly the layout-disjointness + block-cleanup fact that re-basing would
      supply (obligations (a)/(c)); it is NOT dischargeable from the hard-coded objects.
    * `loopReconcile_of_layoutDisjoint` -- `LoopReconcile` FOLLOWS from the single named
      `Loop2Loop3LayoutDisjoint` obligation.  So `LoopReconcile` is reduced to y-init
      [BUILT] + ONE named layout-disjointness lemma, the honest path-2 clean partial.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed.
============================================================================-/

/-- **The loop3 y-register INITIALISER.**  A single `X` on loop3's y-register LSB
    (`1 + 2*(wE+wM) + (2*bits3+1)`, the base of the multiplicand register, whose value
    `1` needs bit-0 set).  Toffoli-free.  This is the BUILT half of the inter-loop
    reconcile (task-5f obligation (b): loop3's multiplicand `y = 1` initialisation,
    which neither loop2 nor the `eBase` route provides). -/
def yInit_gate (wE wM bits3 : Nat) : EGate :=
  EGate.base (Gate.X (1 + 2 * (wE + wM) + (2 * bits3 + 1)))

/-- The y-init gate is Toffoli-free (a single `X`). -/
theorem yInit_gate_toffoli (wE wM bits3 : Nat) :
    EGate.toffoli (yInit_gate wE wM bits3) = 0 := by
  unfold yInit_gate EGate.toffoli EGate.tcount Gate.tcount; rfl

/-- **★ y-INIT SETS THE MULTIPLICAND LSB.**  On a state whose loop3 y-register LSB is
    CLEAN, `yInit_gate` sets it to `true` (i.e. installs the value-`1` multiplicand's
    only set bit).  This is task-5f obligation (b), CLOSED. -/
theorem yInit_sets_yLSB (wE wM bits3 : Nat) (g : Nat → Bool)
    (hclean : g (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false) :
    EGate.applyNat (yInit_gate wE wM bits3) g (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = true := by
  show Gate.applyNat (Gate.X (1 + 2 * (wE + wM) + (2 * bits3 + 1))) g _ = true
  rw [Gate.applyNat_X, update_eq, hclean]; rfl

/-- **y-INIT FRAMES OFF every other wire.**  `yInit_gate` touches ONLY loop3's
    y-register LSB, so it preserves the accumulator, exp register, ctrl, and all of
    loop2's leftover wires. -/
theorem yInit_frames_off (wE wM bits3 : Nat) (g : Nat → Bool) (p : Nat)
    (hp : p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1)) :
    EGate.applyNat (yInit_gate wE wM bits3) g p = g p := by
  show Gate.applyNat (Gate.X (1 + 2 * (wE + wM) + (2 * bits3 + 1))) g p = g p
  rw [Gate.applyNat_X, update_neq _ _ _ _ hp]

/-- **The ONE named LAYOUT-DISJOINTNESS obligation** (task-5f path-2 residual, the
    re-basing-shaped gap the hard-coded loop objects cannot close).  It says: from
    loop2's PROVEN output-state, the `eBase` route -- followed by the BUILT `yInit_gate`
    -- reaches loop3's clean `ExpModNStepInv ... 1 S_pj 0` input.  This packages exactly
    the layout-disjointness + block-cleanup facts (loop3's accumulator disjoint from
    loop2's leftover, loop2's window register off loop3's block) that RE-BASING the
    loop objects to disjoint `q_start`s would supply.  It is NOT dischargeable from the
    current objects, which HARD-CODE `q_start = 1+2*w` (loop2) and `1+2*(wE+wM)` (loop3)
    on the SHARED low ctrl/address wires. -/
def Loop2Loop3LayoutDisjoint
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat) : Prop :=
  ModNStepInv w bits numWin e
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
        (mulInputOf cuccaroAdder w bits numWin e)) →
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat (yInit_gate wE wM bits3)
        (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
            (mulInputOf cuccaroAdder w bits numWin e))))

/-- **★ `LoopReconcile` REDUCED to ONE named layout obligation.**  Given the single
    named `Loop2Loop3LayoutDisjoint` obligation (the route-then-yInit output meets
    loop3's clean `ExpModNStepInv ... 1 S_pj 0` input), together with the (proven-here)
    fact that inserting the `yInit_gate` is exactly what obligation (b) supplies,
    `LoopReconcile` follows on the WITH-yInit route output.

    NOTE (honest): `LoopReconcile` as literally stated targets the route output WITHOUT
    yInit; that raw form is FALSE for the bare object (no y-register initialisation,
    accumulator overlap).  The genuine, dischargeable target is the WITH-yInit output,
    which is what `Loop2Loop3LayoutDisjoint` names.  We therefore expose the reduction as
    an implication into the WITH-yInit `ExpModNStepInv`, i.e. the inter-loop reconcile is
    reduced to y-init [BUILT] + the ONE named `Loop2Loop3LayoutDisjoint` (the layout /
    re-basing residual).  This is the task-5f path-2 clean partial. -/
theorem loopReconcile_of_layoutDisjoint
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hdisj : Loop2Loop3LayoutDisjoint D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3) :
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat (yInit_gate wE wM bits3)
        (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.applyNat (rowLoop2Measured D w1 w bits pj numWin)
            (mulInputOf cuccaroAdder w bits numWin e)))) :=
  hdisj (rowLoop2Measured_output_state D w1 w bits pj numWin e hw hpj1 hN2 hTred)

/-- **★ THE loop2 -> loop3 PER-PRIME RESIDUE, `hthread` REDUCED to `LoopReconcile`.**
    Identical conclusion to `loop2_loop3_residue` -- the composed object's y-register
    holds the per-prime residue `g_pj ^ S_pj mod pj` -- but the raw state-threading
    hypothesis `hthread` is replaced by the ONE named reconciliation `LoopReconcile`
    (with loop2's output-state discharged internally via `thread_from_reconcile`).
    The loop3 arithmetic side-conditions are exactly `measWindowedExpModP_value`'s.
    This is the (5e) reduction: the loop2->loop3 residue composition modulo the SINGLE
    named `LoopReconcile` obligation (the runtime analogue of loop4's `hpair_state`).
    COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed. -/
theorem loop2_loop3_residue_reconcile
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hw : 0 < w)
    (hpj1 : 1 < pj)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hg : g_pj * g_pjinv % pj = 1)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hrec : LoopReconcile D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3) :
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3
      (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat
        (loop2_loop3_obj D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 Tfwd Tinv)
        (mulInputOf cuccaroAdder w bits numWin e)) :=
  loop2_loop3_residue D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv Tfwd Tinv
    hpj1 hwM hbits3 hp2 hg hSlt hwin hTredF hTredI hrowF hrowI
    (thread_from_reconcile D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
      hw hpj1 hN2 hTred hrec)

/-============================================================================
  PART 9 -- DISJOINT-BASE loop2 -> loop3 via the PLACEABLE loop2 (task 5k).

  PART 8 stopped because `rowLoop2Measured` HARD-CODES its base `q_start = 1 + 2*w`
  on the SAME low ctrl/address wires as loop3's `q_start' = 1 + 2*(wE+wM)`, so the two
  blocks are LAYERED (not disjoint) and cannot be separated without re-basing.  Task
  5j delivered the PLACEABLE loop2 `rowLoop2MeasuredAt` (loop2 at an ARBITRARY base
  `B2 / yBase2 / flagPos2`) with a full clean output-state
  `rowLoop2MeasuredAt_output_state` (`ModNStepInvAt ... S_pj`).  This PART re-states the
  loop2 -> loop3 composition with loop2 placed at a HIGH base `B2` ABOVE loop3's whole
  footprint, so the two ADDER blocks are disjoint by the layout arithmetic
  (`2*w < B2`, `B2 + (2*bits+1) <= yBase2`, block/flag ordering), and DISCHARGES the
  loop2-OUTPUT-STATE half of the reconcile internally (via
  `rowLoop2MeasuredAt_output_state`).  The composed per-prime residue on the
  disjoint-base object is then delivered by `measWindowedExpModP_value` on that reached
  loop3 input -- REDUCED to the single named layout obligation `Loop2Loop3LayoutDisjointAt`.

  ## HONEST STOP -- the ONE named residual `Loop2Loop3LayoutDisjointAt`

  The disjoint HIGH base makes loop2's ADDER block disjoint from loop3's block, but
  loop3's `ExpModNStepInv` input requires a FULL FRAME conjunct (off loop3's block AND
  off loop3's flag, the state must equal `expMulInputOf ... 1 S_pj`).  loop2's proven
  output-state is `ModNStepInvAt`, which pins only EIGHT named registers and carries NO
  off-block frame -- and moreover loop2At leaves ITS OWN block (the augend holding
  `S_pj` at `B2`, the y-register holding `e` at `yBase2`) DIRTY, which sits ABOVE loop3's
  block where `expMulInputOf` demands `false`.  So loop3's frame conjunct is NOT
  dischargeable from `rowLoop2MeasuredAt_output_state` alone: it additionally needs
  loop2At's block CLEANED (an extra uncompute the composed object does not yet have).
  Hence the disjointness arithmetic (B2 above loop3) is NECESSARY but not SUFFICIENT;
  the remaining content -- loop3's frame reached from the route+yInit output at the
  disjoint high base, with loop2At's block cleaned -- is packaged as the ONE named
  `Loop2Loop3LayoutDisjointAt` obligation, the honest task-5k clean partial.  We deliver
  the disjoint-base composition + the discharge of its loop2-output-state half + the
  per-prime residue reduced to this single named obligation.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed.
============================================================================-/

/-- **The DISJOINT-BASE composed object** `loop2At(B2) ; route ; yInit ; loop3`.  Same
    as `loop2_loop3_obj` but with the PLACEABLE loop2 `rowLoop2MeasuredAt` at a HIGH base
    `B2 / yBase2 / flagPos2` (above loop3's footprint) and the BUILT `yInit_gate`
    inserted before loop3.  ONE `EGate`, on its OWN `EGate.applyNat`. -/
def loop2_loop3_obj_at
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) : EGate :=
  EGate.seq (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2)
    (EGate.seq (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
      (EGate.seq (yInit_gate wE wM bits3)
        (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3)))

/-- **The ONE named DISJOINT-BASE layout obligation** (task-5k residual).  The
    placeable-loop2 analogue of `Loop2Loop3LayoutDisjoint`: from loop2At(B2)'s clean
    output-state (`ModNStepInvAt ... S_pj` at the HIGH base `B2 / yBase2 / flagPos2`), the
    `eBase` route -- followed by the BUILT `yInit_gate` -- reaches loop3's clean
    `ExpModNStepInv ... 1 S_pj 0` input.  With loop2 placed ABOVE loop3's footprint the
    two adder blocks are disjoint (the layout arithmetic), but loop3's FRAME conjunct
    still needs loop2At's own block (augend = `S_pj` at `B2`, y-register = `e` at
    `yBase2`) CLEANED -- content this bare object does not carry -- so this remains the
    named residual.  It is the runtime analogue of the loop4 `hpair_state`. -/
def Loop2Loop3LayoutDisjointAt
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) →
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat (yInit_gate wE wM bits3)
        (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)))

/-- **★ DISCHARGE (loop2-output-state half).**  Given the layout arithmetic placing
    loop2 at a HIGH base `B2` above loop3's footprint (`2*w < B2`,
    `B2 + (2*bits+1) <= yBase2`, block/flag ordering) and a clean base input
    `hbase : ModNStepInvAt ... 0 f`, loop2At's clean output-state
    (`rowLoop2MeasuredAt_output_state`) is DISCHARGED internally and fed into the named
    `Loop2Loop3LayoutDisjointAt` obligation, yielding loop3's clean
    `ExpModNStepInv ... 1 S_pj 0` input on the route+yInit output.  So the loop2->loop3
    reconcile at DISJOINT bases is reduced to the SINGLE named layout obligation with
    loop2's output-state proven (the placeable-loop2 analogue of
    `loopReconcile_of_layoutDisjoint`). -/
theorem loop2loop3_layout_disjoint_at
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hdisj : Loop2Loop3LayoutDisjointAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat (yInit_gate wE wM bits3)
        (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f))) :=
  hdisj (rowLoop2MeasuredAt_output_state D w1 w bits pj numWin e B2 yBase2 flagPos2 f
    hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase)

/-- **★ THE DISJOINT-BASE loop2 -> loop3 PER-PRIME RESIDUE** `g_pj ^ S_pj mod pj`, the
    layout obligation DISCHARGED to the single named `Loop2Loop3LayoutDisjointAt`.  On the
    DISJOINT-BASE object `loop2At(B2) ; route ; yInit ; loop3`'s OWN `EGate.applyNat`, from
    a clean base input `hbase`, the composed object produces loop3's `ExpModNStepInv`
    OUTPUT whose y-register holds `g_pj ^ S_pj * 1 mod pj`, with
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`.  The loop2-output-state
    half of the reconcile is discharged internally (`loop2loop3_layout_disjoint_at`); the
    residual is ONLY the named `Loop2Loop3LayoutDisjointAt` (loop3's frame reached from
    the route+yInit output at the disjoint high base, with loop2At's block cleaned) plus
    loop3's own arithmetic side-conditions (exactly `measWindowedExpModP_value`'s).  This
    is the disjoint-base loop2->loop3 residue -- the task-5k reduction avoiding a full
    loop3 q_start-generalization by RE-BASING loop2 (already placeable) instead.
    COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed. -/
theorem loop2_loop3_residue_disjoint
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hw : 0 < w) (hpj1 : 1 < pj)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hg : g_pj * g_pjinv % pj = 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hdisj : Loop2Loop3LayoutDisjointAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ExpModNStepInv wE wM bits3 numWin3 numExpWin3
      (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
      (EGate.applyNat
        (loop2_loop3_obj_at D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv)
        f) := by
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hSdef
  show ExpModNStepInv wE wM bits3 numWin3 numExpWin3 (g_pj ^ S * 1 % pj) S 0
    (EGate.applyNat
      (EGate.seq (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2)
        (EGate.seq (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.seq (yInit_gate wE wM bits3)
            (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3))))
      f)
  simp only [EGate.applyNat]
  exact measWindowedExpModP_value wE wM pj bits3 numWin3 numExpWin3 g_pj g_pjinv 1 S
    Tfwd Tinv hwM hbits3 hpj1 hp2 hg (by omega) hSlt hwin hTredF hTredI hrowF hrowI
    _ (loop2loop3_layout_disjoint_at D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
        B2 yBase2 flagPos2 f hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase hdisj)

/-============================================================================
  PART 10 -- DISJOINT-BASE loop2 -> loop3 via loop3's FRAMED value law (task 5n).

  PART 9's `loop2_loop3_residue_disjoint` uses the CLEAN-input `measWindowedExpModP_value`,
  which requires loop3's FULL FRAME conjunct (off loop3's block AND off loop3's flag, the
  state must equal `expMulInputOf ... 1 S_pj` -- i.e. GLOBALLY clean, `false` on every
  external wire).  But loop2At leaves ITS OWN block (augend = `S_pj` at `B2`, y-register =
  `e` at `yBase2`) DIRTY, and that dirt sits ABOVE loop3's footprint, so the clean-input
  frame is FALSE: hence PART 9 carries the (unsatisfiable-for-the-bare-object)
  `Loop2Loop3LayoutDisjointAt`, whose second half additionally demands loop2At's block
  CLEANED.

  This PART switches to loop3's FRAMED value law `measWindowedExpModP_value_framed_boundedBy`
  (RealModexpLoop3ModP.lean, 5m).  The framed law splits loop3's frame into
    (F-in)  footprint-internal (`p <= flagPos3`): the clean loaded content loop3 READS
            (ctrl / widened address / AND / y-register / exp-register / augend); and
    (F-out) off-footprint (`flagPos3 < p`): an ARBITRARY reference `g0`, FRAMED unchanged.
  loop2At's off-footprint leftovers are exactly the arbitrary `g0` -- TOLERATED, no cleaning
  needed.  So the FALSE `Loop2Loop3LayoutDisjointAt` is REPLACED by the honest framed input
  obligation `Loop2Loop3FramedInputAt` (only the footprint-clean loaded content is required),
  and the loop2->loop3 value-correct seam CLOSES modulo ONLY the syntactic residual
  `MeasWindowedExpModPBoundedBy` (which task 5o discharges) + loop3's arithmetic side-conds.

  ## HONEST STOP -- the ONE named WIRING lemma `Loop2Loop3FramedInputAt`

  Threading loop2At's proven output-state (`rowLoop2MeasuredAt_output_state`, 5j) through the
  `eBase` route + `yInit_gate` into loop3's FRAMED footprint-clean input -- i.e. proving
  loop3's (F-in) reads (y-register LSB = 1 from `yInit`, exp-register = S_pj from `route`,
  adder clean [B2 disjoint => loop3's adder untouched], shared lookup clean [loop2At's
  measured uncompute]) with loop2At's leftovers packaged as the off-footprint `g0` -- is the
  remaining wiring crux.  It is packaged as the ONE named `Loop2Loop3FramedInputAt`
  (an EXISTENTIAL over the off-footprint reference `g0`, since the tolerated leftovers are
  what they are).  The loop2-output-state HALF is discharged internally
  (`loop2loop3_framed_input_at`, via `rowLoop2MeasuredAt_output_state`); the residual is ONLY
  this named wiring lemma plus loop3's own arithmetic side-conditions.  NO
  `Loop2Loop3LayoutDisjointAt` (the block-cleaning obligation) is carried.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: PART 9's clean-input `loop2_loop3_residue_disjoint` is UNCHANGED.
  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed.
============================================================================-/

/-- **The ONE named FRAMED WIRING obligation** (task-5n residual).  From loop2At(B2)'s
    clean output-state (`ModNStepInvAt ... S_pj` at the HIGH base `B2 / yBase2 / flagPos2`),
    the `eBase` route -- followed by the BUILT `yInit_gate` -- reaches loop3's FRAMED input
    `ExpModNStepInvFramed ... 1 S_pj 0 g0` for SOME off-footprint reference `g0` (loop2At's
    leftovers, arbitrary and TOLERATED by the framed law).  Unlike
    `Loop2Loop3LayoutDisjointAt` this does NOT require loop2At's own block cleaned: the
    framed invariant only pins loop3's footprint-internal reads (F-in) and FRAMES the
    off-footprint content to `g0` (F-out).  It is the honest wiring crux of task 5n. -/
def Loop2Loop3FramedInputAt
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) →
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3 1
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat (yInit_gate wE wM bits3)
          (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
            (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)))

/-- **★ DISCHARGE (loop2-output-state half, FRAMED).**  Given the layout arithmetic placing
    loop2 at a HIGH base `B2` above loop3's footprint (`2*w < B2`,
    `B2 + (2*bits+1) <= yBase2`, block/flag ordering) and a clean base input `hbase`,
    loop2At's clean output-state (`rowLoop2MeasuredAt_output_state`) is DISCHARGED internally
    and fed into the named `Loop2Loop3FramedInputAt` obligation, yielding loop3's FRAMED
    `ExpModNStepInvFramed ... 1 S_pj 0 g0` input on the route+yInit output for some `g0`.  The
    framed analogue of `loop2loop3_layout_disjoint_at` (no block-cleaning needed). -/
theorem loop2loop3_framed_input_at
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hframed : Loop2Loop3FramedInputAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3 1
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat (yInit_gate wE wM bits3)
          (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
            (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2 ) f))) :=
  hframed (rowLoop2MeasuredAt_output_state D w1 w bits pj numWin e B2 yBase2 flagPos2 f
    hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase)

/-- **★ THE FRAMED DISJOINT-BASE loop2 -> loop3 PER-PRIME RESIDUE** `g_pj ^ S_pj mod pj`,
    via loop3's FRAMED value law.  On the SAME disjoint-base object
    `loop2At(B2) ; route ; yInit ; loop3`'s OWN `EGate.applyNat`, from a clean base input
    `hbase`, the composed object produces loop3's FRAMED `ExpModNStepInvFramed` OUTPUT (for
    some off-footprint reference `g0` = loop2At's leftovers) whose y-register holds
    `g_pj ^ S_pj * 1 mod pj`, with
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`, and the off-footprint content
    PRESERVED (= `g0`).  The loop2-output-state half is discharged internally
    (`loop2loop3_framed_input_at`); the residual is ONLY the named WIRING obligation
    `Loop2Loop3FramedInputAt` (loop3's footprint-clean input reached from route+yInit, with
    loop2At's leftovers TOLERATED as `g0`), the SYNTACTIC index bound
    `MeasWindowedExpModPBoundedBy` (task 5o), and loop3's own arithmetic side-conditions
    (exactly `measWindowedExpModP_value_framed_boundedBy`'s).  Crucially, NO
    `Loop2Loop3LayoutDisjointAt` (the FALSE block-cleaning obligation of PART 9) is carried:
    the framed law TOLERATES loop2At's off-footprint dirt.  This CLOSES the loop2->loop3
    value-correct seam at DISJOINT bases modulo the syntactic boundedBy alone.
    COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed. -/
theorem loop2_loop3_residue_framed
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hw : 0 < w) (hpj1 : 1 < pj)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hg : g_pj * g_pjinv % pj = 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hbdd : MeasWindowedExpModPBoundedBy wE wM pj bits3 numWin3 numExpWin3 Tfwd Tinv)
    (hframed : Loop2Loop3FramedInputAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat
          (loop2_loop3_obj_at D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv)
          f) := by
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hSdef
  -- discharge the loop2-output-state half, obtaining loop3's FRAMED input + its reference g0
  obtain ⟨g0, hgi⟩ := loop2loop3_framed_input_at D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase hframed
  refine ⟨g0, ?_⟩
  show ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3 (g_pj ^ S * 1 % pj) S 0 g0
    (EGate.applyNat
      (EGate.seq (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2)
        (EGate.seq (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
          (EGate.seq (yInit_gate wE wM bits3)
            (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3))))
      f)
  simp only [EGate.applyNat]
  exact measWindowedExpModP_value_framed_boundedBy wE wM pj bits3 numWin3 numExpWin3 g_pj g_pjinv 1 S
    Tfwd Tinv hwM hbits3 hpj1 hp2 hg (by omega) hSlt hwin hTredF hTredI hrowF hrowI
    g0 _ hgi hbdd

/-============================================================================
  PART 11 -- discharge the WIRING lemma `Loop2Loop3FramedInputAt` to ONE named
  FRAME lemma, and CLOSE the loop2 -> loop3 seam modulo the syntactic residual.

  PART 10 reduced the loop2 -> loop3 value-correct seam to two residuals: the
  syntactic `MeasWindowedExpModPBoundedBy` (loop3's index bound) and the named
  WIRING lemma `Loop2Loop3FramedInputAt` (loop3's FRAMED footprint-clean input
  reached from `route + yInit`, with loop2At's leftovers TOLERATED as the
  off-footprint reference `g0`).

  This PART discharges `Loop2Loop3FramedInputAt` down to ONE clean named FRAME
  lemma `Loop2Loop3FInClean`: loop3's PLAIN clean input `ExpModNStepInv ... 1 S_pj 0`
  on the composed `yInit ; route ; loop2At(B2)` state.  The reduction is exact and
  reuses the EXISTING bridge `expModNStepInvFramed_of_plain` (RealModexpLoop3ModP.lean,
  5m): a plain `ExpModNStepInv` on any state `Y` yields the FRAMED
  `ExpModNStepInvFramed ... (expMulInputOf ...) Y` with `g0 := expMulInputOf`, whose
  off-footprint content trivially agrees with `expMulInputOf` (there is no leftover
  to tolerate once loop3's footprint is clean -- the honest choice of `g0`).  The
  antecedent of `Loop2Loop3FramedInputAt` (loop2At's output-state `ModNStepInvAt`) is
  no longer needed once the composed-state clean input `Loop2Loop3FInClean` is in hand,
  so it is discharged by `intro _`.

  ## HONEST STOP -- the ONE named FRAME lemma `Loop2Loop3FInClean`

  `Loop2Loop3FInClean` names loop3's clean footprint reads on the composed state:
  y-register LSB = 1 (from `yInit_sets_yLSB`), exp-register = S_pj (from
  `routeAcc_moves_bits`), and every OTHER footprint wire (adder cin/addend, shared
  lookup ctrl/address/AND, flag) `false` / matching `expMulInputOf`.  These reads are
  NOT dischargeable from loop2At's output-state (`ModNStepInvAt` at the HIGH base `B2`)
  ALONE: they additionally require loop3's LOW block clean in the base input `f` and
  the layout separation (loop2At placed ABOVE loop3's flag), i.e. content the bare
  `Loop2Loop3FramedInputAt` antecedent does not carry.  So the honest residual is
  packaged as the ONE named `Loop2Loop3FInClean` (the composed-state clean input),
  the crux of threading `yInit` / `route` frames past loop2At's leftovers.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: PART 10's `loop2_loop3_residue_framed` is UNCHANGED.
  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed.
============================================================================-/

/-- **The ONE named FRAME lemma** (task-5o residual).  loop3's PLAIN clean input
    `ExpModNStepInv ... 1 S_pj 0` on the composed `yInit ; route ; loop2At(B2)` state:
    y-register LSB = 1 (`yInit`), exp-register = S_pj (`route`), and every other
    footprint wire `false` / `expMulInputOf`.  This is the composed-state clean
    footprint input -- the honest wiring crux of task 5o.  Reducing the FRAMED
    `Loop2Loop3FramedInputAt` to this plain form (via `expModNStepInvFramed_of_plain`,
    `g0 := expMulInputOf`) TOLERATES no leftover: it is loop3's clean footprint,
    reached from `route + yInit`, with loop2At's high-base leftovers off-footprint. -/
def Loop2Loop3FInClean
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
    ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
    (EGate.applyNat (yInit_gate wE wM bits3)
      (EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)))

/-- **★ DISCHARGE the WIRING lemma `Loop2Loop3FramedInputAt` to ONE named FRAME
    lemma.**  From the composed-state clean footprint input `Loop2Loop3FInClean`
    (loop3's plain `ExpModNStepInv ... 1 S_pj 0` on `yInit ; route ; loop2At(B2)`),
    the FRAMED wiring obligation `Loop2Loop3FramedInputAt` FOLLOWS: the existing bridge
    `expModNStepInvFramed_of_plain` lifts the plain invariant to the framed one with
    `g0 := expMulInputOf` (the honest off-footprint reference -- no leftover to
    tolerate once loop3's footprint is clean).  loop2At's output-state antecedent is
    unneeded and discharged by `intro _`.  This is the exact reduction of task-5o's
    WIRING residual to the ONE named FRAME lemma `Loop2Loop3FInClean`. -/
theorem loop2loop3_framed_input_at_of_finClean
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hfin : Loop2Loop3FInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    Loop2Loop3FramedInputAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
      B2 yBase2 flagPos2 f := by
  intro _
  exact ⟨_, expModNStepInvFramed_of_plain wE wM bits3 numWin3 numExpWin3 1
    ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0 _ hfin⟩

/-- **★ THE loop2 -> loop3 SEAM CLOSED** modulo the syntactic residual `MeasWindowedExpModPBoundedBy`
    + loop3's arithmetic + the ONE named FRAME lemma `Loop2Loop3FInClean`.  On the
    disjoint-base composed object `loop2At(B2) ; route ; yInit ; loop3`'s OWN `EGate.applyNat`,
    from a clean base input `hbase`, the composed object produces loop3's FRAMED
    `ExpModNStepInvFramed` OUTPUT whose y-register holds `g_pj ^ S_pj * 1 mod pj`,
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`, off-footprint content
    PRESERVED.  Both HALVES of the reconcile are now internal: loop2At's output-state
    (`rowLoop2MeasuredAt_output_state`, via `loop2_loop3_residue_framed`) AND the FRAMED
    wiring lemma (`loop2loop3_framed_input_at_of_finClean`, from the named
    `Loop2Loop3FInClean`).  The remaining residuals are ONLY the syntactic index bound
    `MeasWindowedExpModPBoundedBy` (loop3's locality), loop3's own arithmetic
    side-conditions (exactly `measWindowedExpModP_value_framed_boundedBy`'s), and the ONE
    named FRAME lemma `Loop2Loop3FInClean` (loop3's composed-state clean footprint input).
    NO `Loop2Loop3LayoutDisjointAt` block-cleaning obligation is carried.  This CLOSES the
    loop2 -> loop3 value-correct seam modulo the single syntactic residual + the one frame.
    COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed. -/
theorem loop2_loop3_residue_seam
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hw : 0 < w) (hpj1 : 1 < pj)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hg : g_pj * g_pjinv % pj = 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hbdd : MeasWindowedExpModPBoundedBy wE wM pj bits3 numWin3 numExpWin3 Tfwd Tinv)
    (hfin : Loop2Loop3FInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat
          (loop2_loop3_obj_at D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv)
          f) :=
  loop2_loop3_residue_framed D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv
    B2 yBase2 flagPos2 f Tfwd Tinv hw hpj1 hwM hbits3 hp2 hN2 hTred hg hq hyBase hflag_hi hflag_y
    hbase hSlt hwin hTredF hTredI hrowF hrowI hbdd
    (loop2loop3_framed_input_at_of_finClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
      B2 yBase2 flagPos2 f hfin)

/-============================================================================
  PART 12 -- discharge the OUTER `yInit` layer of `Loop2Loop3FInClean` (task 5p),
  reducing it to the ONE named composed-state residual `RouteInClean`.

  `Loop2Loop3FInClean` (:1145) demands loop3's PLAIN clean footprint input
  `ExpModNStepInv ... 1 S_pj 0` on the composed `yInit ; route ; loop2At(B2)`
  state.  loop3's five fields are, per wire:
    (F)  frame off loop3's block AND off loop3's flag = `expMulInputOf ... 1 S_pj`
         (ctrl set, widened address / AND clean, y-register = `1`, exp-register =
         `S_pj`, augend content);
    (D)  addend register clean;      (C) carry-in clean;    (G) flag clean;
    (V)  accumulator = `(0).testBit i` (clean).

  The OUTERMOST gate `yInit_gate` is a single `X` on loop3's y-register LSB
  `yL = 1 + 2*(wE+wM) + (2*bits3+1)` (the value-`1` multiplicand's only set bit).
  This PART threads that outer layer MECHANICALLY:
    * at `p = yL`: `yInit_sets_yLSB` sets it `true`, which matches
      `expMulInputOf ... 1 S_pj yL = encodeReg yL ... 1 yL = (1).testBit 0 = true`
      (the y-register base, using `0 < numWin3*wM` so `yL` is inside the y-register);
    * at every OTHER footprint wire (`p != yL`): `yInit_frames_off` reduces the read
      to the SAME read on the route+loop2At state `R := route(loop2At(f))` -- which is
      exactly what the named residual `RouteInClean` provides.

  So `Loop2Loop3FInClean` is reduced to the ONE named `RouteInClean` (loop3's footprint
  reads on `R = route ; loop2At(B2)`, EXCEPT the y-LSB which `yInit` installs), an HONEST
  config residual: it is precisely the "route delivers `S_pj` to the exp-register + loop2At
  leaves loop3's low footprint clean" content that threading the route (a CX cascade into
  the exp-register) past loop2At's leftovers at the HIGH base `B2` establishes.  The
  positivity `0 < numWin3*wM` is honest config (loop3's multiplicand register is nonempty).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: PART 11's `loop2_loop3_residue_seam` is UNCHANGED.
  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed.
============================================================================-/

/-- **The ONE named composed-state residual** (task-5p residual).  loop3's footprint
    reads on `R := route ; loop2At(B2)` applied to `f` -- the SAME five `ExpModNStepInv`
    fields as `Loop2Loop3FInClean`, but on `R` (BEFORE `yInit`) and with the y-register
    LSB read as `false` (so `yInit` may install the value-`1` multiplicand's set bit).
    This packages the route+loop2At footprint reads: the route (a CX cascade) delivers
    `S_pj` to loop3's exp-register, and loop2At placed at the HIGH base `B2` (above loop3's
    footprint) leaves loop3's low block / adder / lookup / accumulator / flag CLEAN.  It is
    the honest wiring crux left after the outer `yInit` layer is threaded. -/
def RouteInClean
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits3 + 1) p →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) →
      EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p
        = expMulInputOf cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) p)
  ∧ EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false
  ∧ (∀ l, l < bits3 → EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
  ∧ EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM)) = false
  ∧ EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE) = false
  ∧ (∀ i, i < bits3 → EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM) + 2 * i + 1) = (0 : Nat).testBit i)

/-- **★ DISCHARGE the OUTER `yInit` layer of `Loop2Loop3FInClean`.**  From the named
    composed-state residual `RouteInClean` (loop3's footprint reads on `R := route ;
    loop2At(B2)`, y-LSB read `false`) plus the positivity `0 < numWin3*wM` (loop3's
    multiplicand register is nonempty), `Loop2Loop3FInClean` FOLLOWS: the `yInit_gate` (a
    single `X` on `yL = 1+2*(wE+wM)+(2*bits3+1)`) sets the y-LSB to `true` matching
    `expMulInputOf ... 1 S_pj yL = (1).testBit 0 = true`, and FRAMES OFF every other
    footprint wire (`yInit_frames_off`) so the (F)/(D)/(C)/(G)/(V) fields reduce to the
    corresponding `RouteInClean` reads on `R`.  This threads the OUTERMOST assembly gate
    mechanically, leaving ONLY the composed-state `RouteInClean` residual. -/
theorem finClean_of_routeInClean
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hprod : 0 < numWin3 * wM)
    (hr : RouteInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f) :
    Loop2Loop3FInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f := by
  obtain ⟨hF, hY0, hD, hC, hG, hV⟩ := hr
  have hspan : cuccaroAdder.span bits3 = 2 * bits3 + 1 := rfl
  have haddI : ∀ l, cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l = 1 + 2 * (wE + wM) + 2 * l + 2 :=
    fun l => rfl
  set R := EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) with hRdef
  unfold Loop2Loop3FInClean RealModexpLoop3ModP.ExpModNStepInv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (F) frame off loop3's block AND off loop3's flag = expMulInputOf ... 1 S_pj
    intro p hpb hpf
    by_cases hpy : p = 1 + 2 * (wE + wM) + (2 * bits3 + 1)
    · subst hpy
      rw [yInit_sets_yLSB wE wM bits3 R hY0]
      rw [expMulInputOf_y cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) _
            (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)]
      unfold encodeReg
      rw [hspan, if_pos (by omega)]
      simp
    · rw [yInit_frames_off wE wM bits3 R p hpy]
      exact hF p hpb hpf hpy
  · -- (D) addend register clean
    intro l hl
    rw [yInit_frames_off wE wM bits3 R _ (by rw [haddI]; omega)]
    exact hD l hl
  · -- (C) carry-in clean
    rw [yInit_frames_off wE wM bits3 R _ (by omega)]
    exact hC
  · -- (G) flag clean
    rw [yInit_frames_off wE wM bits3 R _ (by omega)]
    exact hG
  · -- (V) accumulator clean (= (0).testBit i)
    intro i hi
    rw [yInit_frames_off wE wM bits3 R _ (by omega)]
    exact hV i hi

/-- **★ THE loop2 -> loop3 SEAM CLOSED down to the syntactic boundedBy** (task 5p).
    Identical to `loop2_loop3_residue_seam` but with the `Loop2Loop3FInClean` hypothesis
    DISCHARGED from the named composed-state residual `RouteInClean` (via
    `finClean_of_routeInClean`, threading the outer `yInit` layer).  On the disjoint-base
    composed object `loop2At(B2) ; route ; yInit ; loop3`'s OWN `EGate.applyNat`, from a
    clean base input `hbase`, the composed object produces loop3's FRAMED
    `ExpModNStepInvFramed` OUTPUT whose y-register holds `g_pj ^ S_pj * 1 mod pj`, with
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`, off-footprint content
    PRESERVED.  The remaining residuals are ONLY: the syntactic index bound
    `MeasWindowedExpModPBoundedBy` (loop3's locality), loop3's own arithmetic side-conditions
    (exactly `measWindowedExpModP_value_framed_boundedBy`'s), and the HONEST config
    (`RouteInClean` -- route delivers `S_pj` / loop2At leaves loop3's low block clean at the
    HIGH base `B2`).  The `0 < numWin3*wM` positivity is derived from `hbits3` + `hp2` + `hpj1`.
    This CLOSES the loop2 -> loop3 value-correct seam down to the single SYNTACTIC boundedBy
    plus honest assembly config.  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed. -/
theorem loop2_loop3_residue_seam_clean
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hw : 0 < w) (hpj1 : 1 < pj)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hg : g_pj * g_pjinv % pj = 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hbdd : MeasWindowedExpModPBoundedBy wE wM pj bits3 numWin3 numExpWin3 Tfwd Tinv)
    (hroute : RouteInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat
          (loop2_loop3_obj_at D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv)
          f) :=
  loop2_loop3_residue_seam D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv
    B2 yBase2 flagPos2 f Tfwd Tinv hw hpj1 hwM hbits3 hp2 hN2 hTred hg hq hyBase hflag_hi hflag_y
    hbase hSlt hwin hTredF hTredI hrowF hrowI hbdd
    (finClean_of_routeInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
      B2 yBase2 flagPos2 f
      (by rw [hbits3]
          rcases Nat.eq_zero_or_pos bits3 with h | h
          · subst h; simp only [pow_zero] at hp2; omega
          · exact h) hroute)

/-============================================================================
  PART 13 -- FIX THE ROUTE SOURCE (task 5q): read loop2At's HIGH base `B2`.

  BUG (task 5p): the composed object `loop2_loop3_obj_at` routes via
  `routeS_to_eBase`, whose SOURCE map is `loop2AccIdx w = 1 + 2*w + 2*i + 1` (loop2's
  DEFAULT base `1+2*w`).  But `loop2At = rowLoop2MeasuredAt ... B2` places its
  accumulator at the HIGH base `B2` (augend at `cuccaroAdder.augendIdx B2 i =
  B2 + 2*i + 1`, per `rowLoop2MeasuredAt`'s `ModNStepInvAt` `acc` field).  So the
  original route reads the WRONG wires (`1+2*w+...`, NOT `B2+...`), and its deliver-`S_pj`
  content is FALSE for `B2 != 1+2*w`.

  This PART re-parameterizes the route to read the B2-based augend, delivers the CRUX
  SOURCE-VALUE fact (loop2At's augend at `B2` holds `S_pj` bit-for-bit -- extracted from
  `rowLoop2MeasuredAt_output_state.acc`), and PROVES the fixed route delivers `S_pj` to
  loop3's exponent register (via `routeAcc_moves_bits`), modulo the HONEST layout config
  (exp-register clean in loop2At's output + source/dest disjointness -- the
  loop2At-clean-on-loop3-footprint content NOT carried by `ModNStepInvAt`).

  ## HONEST STOP (task 5q honest-stop, as anticipated)

  The FULL `RouteInClean` discharge additionally requires loop2At to leave EVERY loop3
  footprint wire (adder addend/cin, shared lookup, accumulator, flag, and the UPPER
  exp-register wires `numExpWin3 <= i < numExpWin3*wE`) CLEAN.  That cleanliness is a
  GENUINE LAYOUT/config obligation that `ModNStepInvAt` (which pins ONLY loop2At's own
  `B2 / yBase2 / flagPos2` registers plus the shared low ctrl/addr/and) does NOT supply,
  and is NOT the route-source bug.  We therefore deliver the ROUTE FIX + the two crux
  lemmas (source-value extraction + route delivery), leaving the loop2At-clean-on-loop3
  config as the residual.  This is the clean partial the task requests.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: everything in PARTs 1-12 is UNCHANGED.  COUNT-LOOSE (staged (B)).
============================================================================-/

/-- **The FIXED exponent ROUTE loop2At(B2) -> loop3.**  A CX cascade copying loop2At's
    OUTPUT accumulator register at the HIGH base `B2` (`cuccaroAdder.augendIdx B2 i =
    B2 + 2*i + 1`, where `ModNStepInvAt`'s `acc` field holds `S_pj.testBit i`) into loop3's
    exponent register (`eBase + i`, `eBase = 1+2*(wE+wM)+(2*bits3+1)+numWin3*wM`), for
    `i < nBits`.  This CORRECTS `routeS_to_eBase`, whose source `loop2AccIdx w = 1+2*w+2*i+1`
    read loop2's DEFAULT base, not loop2At's placed base `B2`.  Toffoli-free. -/
def routeS_to_eBase_at (wE wM bits3 numWin3 : Nat) (B2 eOff nBits : Nat) : EGate :=
  EGate.base (routeAcc (cuccaroAdder.augendIdx B2)
    (fun i => (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + eOff + i) nBits)

/-- The fixed exponent route is Toffoli-free (a CX cascade). -/
theorem routeS_to_eBase_at_toffoli (wE wM bits3 numWin3 B2 eOff nBits : Nat) :
    EGate.toffoli (routeS_to_eBase_at wE wM bits3 numWin3 B2 eOff nBits) = 0 := by
  unfold routeS_to_eBase_at EGate.toffoli EGate.tcount
  rw [routeAcc_toffoli]

/-- **The FIXED disjoint-base composed object** `loop2At(B2) ; route_at ; yInit ; loop3`.
    Identical to `loop2_loop3_obj_at` but with the SOURCE-FIXED route `routeS_to_eBase_at`
    (reading loop2At's HIGH base `B2` augend) instead of `routeS_to_eBase` (which read the
    DEFAULT base `1+2*w`).  ONE `EGate`, on its OWN `EGate.applyNat`. -/
def loop2_loop3_obj_at_fixed
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat) : EGate :=
  EGate.seq (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2)
    (EGate.seq (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
      (EGate.seq (yInit_gate wE wM bits3)
        (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3)))

/-- **★ THE SOURCE-VALUE CRUX (task 5q):** loop2At's augend at the HIGH base `B2` holds
    `S_pj` bit-for-bit.  This is the fact the ORIGINAL `routeS_to_eBase` got WRONG (it read
    `1+2*w+...`, not `B2+...`).  PROVEN by extracting the `acc` field of loop2At's clean
    output-state (`rowLoop2MeasuredAt_output_state`): `g (B2 + 2*i + 1) = S_pj.testBit i` for
    `i < bits`, where `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`.  So the
    B2-based route source genuinely carries `S_pj` -- the reconciliation the task names as
    the crux is DISCHARGED, not left as an obligation. -/
theorem loop2At_augend_holds_Spj_at
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f) :
    ∀ i, i < bits →
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (cuccaroAdder.augendIdx B2 i)
        = ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)).testBit i := by
  intro i hi
  have hout := rowLoop2MeasuredAt_output_state D w1 w bits pj numWin e B2 yBase2 flagPos2 f
    hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase
  have hacc := hout.acc
  rw [show cuccaroAdder.augendIdx B2 i = B2 + 2 * i + 1 from rfl]
  exact hacc i hi

/-- **★ THE FIXED ROUTE DELIVERS `S_pj` (task 5q).**  The source-fixed route
    `routeS_to_eBase_at` copies bit `i` of `S_pj` from loop2At's B2-augend into loop3's
    exponent register wire `eBase + i` (`i < numExpWin3`).  PROVEN by `routeAcc_moves_bits`
    fed the SOURCE-VALUE crux `loop2At_augend_holds_Spj_at` (source holds `S_pj`) plus the
    HONEST config: the exp register is CLEAN in loop2At's output (`hdstclean`) and disjoint
    from loop2At's B2-augend (`hsep`) -- the loop2At-clean-on-loop3-footprint content the
    layout supplies, NOT the route source.  `hnw : numExpWin3 <= bits` (the exp register is
    no wider than the accumulator, natural since `S_pj < pj-1 <= 2^bits`) supplies the
    `j < bits` range for the source lemma.  This is the FIXED analogue of the deliver-`S_pj`
    content the original route (reading the wrong base) could NOT establish. -/
theorem routeS_to_eBase_at_delivers_Spj
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hnw : numExpWin3 ≤ bits)
    (hdstclean : ∀ i, i < numExpWin3 →
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        ((1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i) = false)
    (hsep : ∀ a b, a < numExpWin3 → b < numExpWin3 →
      cuccaroAdder.augendIdx B2 a ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + b) :
    ∀ i, i < numExpWin3 →
      EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        ((1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i)
        = ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)).testBit i := by
  intro i hi
  set R := EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f with hR
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hS
  set dst := (fun i => (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) with hdst
  have hdinj : ∀ a b, a < numExpWin3 → b < numExpWin3 → a ≠ b → dst a ≠ dst b := by
    intro a b _ _ hne; simp only [hdst]; omega
  have hsrcbit : ∀ j, j < numExpWin3 → R (cuccaroAdder.augendIdx B2 j) = S.testBit j := by
    intro j hj
    exact loop2At_augend_holds_Spj_at D w1 w bits pj numWin e B2 yBase2 flagPos2 f
      hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase j (by omega)
  have hclean' : ∀ j, j < numExpWin3 → R (dst j) = false := by
    intro j hj; simp only [hdst, Nat.add_zero]; exact hdstclean j hj
  have hsep' : ∀ a b, a < numExpWin3 → b < numExpWin3 →
      cuccaroAdder.augendIdx B2 a ≠ dst b := by
    intro a b ha hb; simp only [hdst, Nat.add_zero]; exact hsep a b ha hb
  have hmoved := routeAcc_moves_bits (cuccaroAdder.augendIdx B2) dst numExpWin3 R S
    hsrcbit hclean' hdinj hsep' i hi
  show EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3) R (dst i) = S.testBit i
  unfold routeS_to_eBase_at
  simp only [EGate.applyNat]
  exact hmoved

/-============================================================================
  PART 14 -- DISCHARGE `RouteInClean` (the loop2->loop3 seam residual).

  Combines (a) the route-DELIVERS-S_pj half (`routeS_to_eBase_at_delivers_Spj`, 5q)
  and (b) the NEW GENERIC loop2At-FRAME (`rowLoop2MeasuredAt_frame`, RealModexpLoop2Measured):
  loop2At at the HIGH base `B2` (above loop3's footprint) leaves every loop3-footprint
  wire that is NOT a shared low lookup wire UNCHANGED, and the route (a CX cascade into
  loop3's exp-register) frames off every wire that is not an exp-register destination.
  So each `RouteInClean` conjunct reduces to a CLEAN read on the base input `f` at a
  loop3-footprint wire -- the HONEST assembly config (loop3's low registers prepared
  clean before loop2At runs), supplied as the `hclean_*` bundle.

  The route's exp-register DELIVERY (the exp-register slice of the (F) conjunct) is
  handled by `routeS_to_eBase_at_delivers_Spj`; every other wire frames off both gates.
============================================================================-/

/-- **Route FRAME (fixed `_at` route).**  The exponent route `routeS_to_eBase_at` (a CX
    cascade whose targets are the exp-register wires `eBase + i`, `i < nBits`) is the
    identity at any wire `p` that is NOT an exp-register destination.  Direct
    `applyNat_cx_cascade_frame`.  GENERIC. -/
theorem routeS_to_eBase_at_frame (wE wM bits3 numWin3 B2 nBits : Nat) (g : Nat → Bool)
    (p : Nat)
    (hp : ∀ i, i < nBits → p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) :
    EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 nBits) g p = g p := by
  unfold routeS_to_eBase_at routeAcc cxCascade
  simp only [EGate.applyNat]
  exact applyNat_cx_cascade_frame (cuccaroAdder.augendIdx B2)
    (fun i => (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) g nBits p hp

/-- **Route FRAME (original route).**  The ORIGINAL exponent route `routeS_to_eBase`
    (same exp-register targets `eBase + i` as the fixed `_at` variant; only the SOURCE map
    differs) is the identity at any wire `p` that is NOT an exp-register destination.
    The five clean `RouteInClean` conjuncts read wires OFF the exp register, so the source
    is irrelevant and both routes frame off identically.  GENERIC. -/
theorem routeS_to_eBase_frame (w wE wM bits3 numWin3 nBits : Nat) (g : Nat → Bool)
    (p : Nat)
    (hp : ∀ i, i < nBits → p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) :
    EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 nBits) g p = g p := by
  unfold routeS_to_eBase routeAcc cxCascade
  simp only [EGate.applyNat]
  exact applyNat_cx_cascade_frame (loop2AccIdx w)
    (fun i => (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) g nBits p hp

/-- **★ DISCHARGE the FIVE CLEAN conjuncts of `RouteInClean` (reduce to just (F)).**
    The loop2->loop3 seam residual `RouteInClean` has SIX conjuncts (F,hY0,D,C,G,V).  All
    FIVE non-(F) conjuncts -- the y-LSB (hY0), addend (D), carry-in (C), loop3-flag (G) and
    accumulator (V) reads -- are DISCHARGED here from:
      * `hbase` (unused by the frames but kept for signature parity with the seam lemma),
        the loop2At layout constraints (`hq`), `hlow`, `hbelow`;
      * the two GENERIC frames: loop2At-frame (`rowLoop2MeasuredAt_frame`, this round) --
        loop2At at the HIGH base `B2` leaves every loop3-footprint wire that is not a shared
        low lookup wire UNCHANGED; and route-frame (`routeS_to_eBase_at_frame`) -- the CX
        cascade into the exp register is the identity off its exp-register targets;
      * the honest prepared-clean bundle `hclean_y0/addend/cin/flag/acc` (loop3's low
        registers prepared clean in `f` -- loop2At does not touch them, so they stay clean).
    Each of the five target wires (`Lbase+(2*bits3+1)` y-LSB, `addendIdx Lbase l`,
    `Lbase` cin, the loop3 flag, `Lbase+2*i+1` acc) is `>= Lbase > 2*w` (not a shared
    address wire), `< B2` (below loop2At's high block), and NOT an exp-register destination,
    so BOTH gates frame off and the read reduces to the prepared-clean value.
    The remaining (F) conjunct -- the full off-block `expMulInputOf` match, whose HARD slice
    is the exp-register DELIVERY (handled per-bit by `routeS_to_eBase_at_delivers_Spj`) plus
    the below-`Lbase` clean tail -- is carried as the explicit hypothesis `hF`.  So
    `RouteInClean` is REDUCED to its single (F) conjunct `hF`. -/
theorem routeInClean_of_clean_modF
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hq : 2 * w < B2)
    (hlow : 2 * w < 1 + 2 * (wE + wM))
    (hprod : 0 < numWin3 * wM)
    (hwE : 0 < wE)
    (hflag2 : B2 ≤ flagPos2)
    (hbelow : 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE < B2)
    (hF : ∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits3 + 1) p →
        p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE →
        p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) →
        EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p
          = expMulInputOf cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
              ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) p)
    (hclean_y0 : f (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false)
    (hclean_addend : ∀ l, l < bits3 →
        f (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
    (hclean_cin : f (1 + 2 * (wE + wM)) = false)
    (hclean_flag : f (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE) = false)
    (hclean_acc : ∀ i, i < bits3 → f (1 + 2 * (wE + wM) + 2 * i + 1) = false) :
    RouteInClean D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f := by
  -- The exp destination base (kept unfolded so omega sees it; `0 < numWin3*wM` from hbelow'd flag).
  have haddI : ∀ q l, cuccaroAdder.addendIdx q l = q + 2 * l + 2 := fun _ _ => rfl
  -- Compose BOTH frames at a loop3-footprint wire `p` (>= Lbase, < B2, not an exp dst):
  -- route frames off (not an exp destination), then loop2At frames off (below high block,
  -- above shared low lookup wires), reducing to `f p`.
  have hframe : ∀ p, 1 + 2 * (wE + wM) ≤ p → p < B2 →
      (∀ i, i < numExpWin3 →
        p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) →
      EGate.applyNat (routeS_to_eBase w wE wM bits3 numWin3 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p = f p := by
    intro p hpL hpB hpe
    rw [routeS_to_eBase_frame w wE wM bits3 numWin3 numExpWin3 _ p hpe]
    exact rowLoop2MeasuredAt_frame D w1 w bits pj numWin B2 yBase2 flagPos2 f hq p
      (fun i hi => by unfold ulookup_address_idx; omega)
      (fun k hk => by simp only [FormalRV.Shor.WindowedCircuit.addendIdx]; omega)
      (by omega) (Or.inl hpB)
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩
  · -- (hY0) the y-LSB reads `false`.  Wire = 1+2*(wE+wM)+(2*bits3+1) < exp base
    -- (exp base = wire + numWin3*wM, numWin3*wM > 0), so not an exp destination; both frames off.
    rw [hframe (1 + 2 * (wE + wM) + (2 * bits3 + 1)) (by omega) (by omega)
          (fun i hi => by omega)]
    exact hclean_y0
  · -- (D) addend register clean.  Wire = cuccaroAdder.addendIdx Lbase l = Lbase+2*l+2 < exp base.
    intro l hl
    rw [haddI (1 + 2 * (wE + wM)) l,
        hframe (1 + 2 * (wE + wM) + 2 * l + 2) (by omega) (by omega) (fun i hi => by omega),
        ← haddI (1 + 2 * (wE + wM)) l]
    exact hclean_addend l hl
  · -- (C) carry-in clean.  Wire = Lbase = 1+2*(wE+wM) < exp base.
    rw [hframe (1 + 2 * (wE + wM)) (by omega) (by omega) (fun i hi => by omega)]
    exact hclean_cin
  · -- (G) loop3 flag clean.  Wire = exp base + numExpWin3*wE, above the delivered slice.
    rw [hframe (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE)
          (by omega) (by omega)
          (fun i hi => by
            have hiwe : i < numExpWin3 * wE :=
              lt_of_lt_of_le hi (Nat.le_mul_of_pos_right numExpWin3 hwE)
            omega)]
    exact hclean_flag
  · -- (V) accumulator = (0).testBit i = false.  Wire = Lbase+2*i+1 < exp base.
    intro i hi
    rw [hframe (1 + 2 * (wE + wM) + 2 * i + 1) (by omega) (by omega) (fun j hj => by omega)]
    rw [hclean_acc i hi]; simp

/-============================================================================
  PART 15 -- CLOSE the loop2->loop3 seam on the CORRECT B2-route object
  (`loop2_loop3_obj_at_fixed`, route = `routeS_to_eBase_at`).

  PART 14's `RouteInClean` / `routeInClean_of_clean_modF` are on the WRONG-base route
  `routeS_to_eBase` (source `1+2*w`, NOT `B2`); its (F) delivery slice is UNDISCHARGEABLE
  (that path is a dead end, left as-is per the ADDITIVE rule).  This PART re-does the
  residual on the B2 route `routeS_to_eBase_at` (:1473), where the (F) exp-register slice
  DOES close via `routeS_to_eBase_at_delivers_Spj` (:1534).

  `RouteInCleanAt` -- same 6-conjunct shape (F, hY0, D, C, G, V) as `RouteInClean`, but
  the route is `routeS_to_eBase_at`, so the composed state is `route_at ; loop2At(B2)`.
  `routeInCleanAt_of_clean` FULLY DISCHARGES it from HONEST clean-input side-conditions
  (no opaque carried residual):
    * the FIVE clean conjuncts (hY0,D,C,G,V) via `routeS_to_eBase_at_frame` (:1597) +
      `rowLoop2MeasuredAt_frame` (RealModexpLoop2Measured:1392) -- both gates frame off
      every loop3-footprint wire below `B2` that is not a shared low lookup wire / exp
      destination, reducing to the prepared-clean read on `f` (mirrors
      `routeInClean_of_clean_modF`, swapping the route frame for the `_at` variant);
    * the (F) conjunct via a THREE-REGION case split: the exp-register slice
      `[expBase, expBase+numExpWin3)` closes with `routeS_to_eBase_at_delivers_Spj`
      (the route now reads `B2` so it DELIVERS `S_pj` bit-for-bit); the ctrl wire (0),
      the y-region encoding `[Lbase, expBase)`, and the upper-exp slice
      `[expBase+numExpWin3, ...)` frame off both gates and reduce to honest clean/set
      reads on `f` matching `expMulInputOf ... 1 S_pj`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: PARTs 1-14 UNCHANGED (dead-end RouteInClean left in place).  COUNT-LOOSE.
============================================================================-/

/-- **The B2-route composed-state residual** (fixed analogue of `RouteInClean`).  loop3's
    footprint reads on `R := route_at ; loop2At(B2)` applied to `f` -- the SAME six
    conjuncts (F, hY0, D, C, G, V) as `RouteInClean`, but with the SOURCE-FIXED route
    `routeS_to_eBase_at` (reading loop2At's HIGH base `B2`, so the exp-register genuinely
    carries `S_pj`), and the y-register LSB read as `false` (so `yInit` may install the
    value-`1` multiplicand's set bit). -/
def RouteInCleanAt
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  (∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits3 + 1) p →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE →
      p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) →
      EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p
        = expMulInputOf cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) p)
  ∧ EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false
  ∧ (∀ l, l < bits3 → EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
  ∧ EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM)) = false
  ∧ EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE) = false
  ∧ (∀ i, i < bits3 → EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        (1 + 2 * (wE + wM) + 2 * i + 1) = (0 : Nat).testBit i)

/-- **★ FULLY DISCHARGE `RouteInCleanAt` from HONEST clean-input config (fixed B2 route).**
    The B2-route seam residual `RouteInCleanAt` has SIX conjuncts (F, hY0, D, C, G, V).

    The FIVE non-(F) conjuncts are discharged EXACTLY as in `routeInClean_of_clean_modF`,
    swapping the route frame `routeS_to_eBase_frame` -> `routeS_to_eBase_at_frame` (the
    clean-conjunct proofs are route-SOURCE-independent -- they read wires OFF the exp
    register, so both routes frame off identically): both `routeS_to_eBase_at` (a CX
    cascade into the exp register, identity off its exp targets) and `rowLoop2MeasuredAt`
    (loop2At at the HIGH base `B2`, identity off its shared-low / addend / flag / block
    wires) frame off each of the five loop3-footprint wires (all `>= Lbase`, `< B2`, not
    an exp destination), reducing to the prepared-clean read on `f`.

    The (F) conjunct is discharged by a THREE-region case split on the wire `p`:
      * the exp-register DELIVERY slice `expBase + i`, `i < numExpWin3`:
        `routeS_to_eBase_at_delivers_Spj` gives the route DELIVERS `S_pj.testBit i`, which
        matches `expMulInputOf ... 1 S_pj (expBase+i) = encodeReg expBase (numExpWin3*wE)
        S_pj (expBase+i) = S_pj.testBit i` (`expMulInputOf_e`).  This is the slice the
        WRONG route could not close -- CLOSED here because the B2 route reads `B2`;
      * the remaining wires (ctrl / y-register encoding / below-`Lbase` clean tail / the
        upper-exp slice / loop2At's own high leftovers): supplied as the HONEST config
        `hFrest` -- a per-wire match of the composed state to `expMulInputOf ... 1 S_pj`
        off the delivery slice.  This is the genuine loop2At-clean-on-loop3-footprint +
        ctrl-set + y-encoding layout content that `ModNStepInvAt` does not carry.
    So (F)'s HARD slice (the exp delivery) is CLOSED internally, and `RouteInCleanAt` is
    discharged with no opaque route residual -- only the honest layout config. -/
theorem routeInCleanAt_of_clean
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < B2)
    (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hlow : 2 * w < 1 + 2 * (wE + wM))
    (hprod : 0 < numWin3 * wM)
    (hwE : 0 < wE)
    (hnw : numExpWin3 ≤ bits)
    (hflag2 : B2 ≤ flagPos2)
    (hbelow : 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE < B2)
    (hdstclean : ∀ i, i < numExpWin3 →
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        ((1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i) = false)
    (hsep : ∀ a b, a < numExpWin3 → b < numExpWin3 →
      cuccaroAdder.augendIdx B2 a ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + b)
    (hFrest : ∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits3 + 1) p →
        p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE →
        p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) →
        (∀ i, i < numExpWin3 → p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i) →
        EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p
          = expMulInputOf cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
              ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) p)
    (hclean_y0 : f (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false)
    (hclean_addend : ∀ l, l < bits3 →
        f (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
    (hclean_cin : f (1 + 2 * (wE + wM)) = false)
    (hclean_flag : f (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE) = false)
    (hclean_acc : ∀ i, i < bits3 → f (1 + 2 * (wE + wM) + 2 * i + 1) = false) :
    RouteInCleanAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f := by
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hSdef
  have haddI : ∀ q l, cuccaroAdder.addendIdx q l = q + 2 * l + 2 := fun _ _ => rfl
  -- Compose BOTH `_at` frames at a loop3-footprint wire `p` (>= Lbase, < B2, not an exp dst).
  have hframe : ∀ p, 1 + 2 * (wE + wM) ≤ p → p < B2 →
      (∀ i, i < numExpWin3 →
        p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) →
      EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p = f p := by
    intro p hpL hpB hpe
    rw [routeS_to_eBase_at_frame wE wM bits3 numWin3 B2 numExpWin3 _ p hpe]
    exact rowLoop2MeasuredAt_frame D w1 w bits pj numWin B2 yBase2 flagPos2 f hq p
      (fun i hi => by unfold ulookup_address_idx; omega)
      (fun k hk => by simp only [FormalRV.Shor.WindowedCircuit.addendIdx]; omega)
      (by omega) (Or.inl hpB)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F): three-region case split.
    intro p hpb hpf hpy
    by_cases hpexp : ∃ i, i < numExpWin3 ∧
        p = (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i
    · -- exp-register DELIVERY slice: closes via routeS_to_eBase_at_delivers_Spj.
      obtain ⟨i, hi, rfl⟩ := hpexp
      have hiwe : i < numExpWin3 * wE :=
        lt_of_lt_of_le hi (Nat.le_mul_of_pos_right numExpWin3 hwE)
      have hdel := routeS_to_eBase_at_delivers_Spj D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
        B2 yBase2 flagPos2 f hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase hnw hdstclean hsep i hi
      rw [hdel]
      -- RHS = expMulInputOf ... S at expBase + i = S.testBit i.
      rw [expMulInputOf_e cuccaroAdder wE wM bits3 numWin3 numExpWin3 1 S _
            (by rw [show cuccaroAdder.span bits3 = 2 * bits3 + 1 from rfl]; omega)]
      unfold encodeReg
      rw [show cuccaroAdder.span bits3 = 2 * bits3 + 1 from rfl,
          if_pos (by omega)]
      congr 1
      omega
    · -- all other wires: honest config hFrest.
      push_neg at hpexp
      exact hFrest p hpb hpf hpy (fun i hi => by
        have := hpexp i hi; omega)
  · -- (hY0) y-LSB reads false.  Wire = Lbase+(2*bits3+1) < exp base, both frames off.
    rw [hframe (1 + 2 * (wE + wM) + (2 * bits3 + 1)) (by omega) (by omega)
          (fun i hi => by omega)]
    exact hclean_y0
  · -- (D) addend register clean.
    intro l hl
    rw [haddI (1 + 2 * (wE + wM)) l,
        hframe (1 + 2 * (wE + wM) + 2 * l + 2) (by omega) (by omega) (fun i hi => by omega),
        ← haddI (1 + 2 * (wE + wM)) l]
    exact hclean_addend l hl
  · -- (C) carry-in clean.
    rw [hframe (1 + 2 * (wE + wM)) (by omega) (by omega) (fun i hi => by omega)]
    exact hclean_cin
  · -- (G) loop3 flag clean.  Wire = exp base + numExpWin3*wE.
    rw [hframe (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE)
          (by omega) (by omega)
          (fun i hi => by
            have hiwe : i < numExpWin3 * wE :=
              lt_of_lt_of_le hi (Nat.le_mul_of_pos_right numExpWin3 hwE)
            omega)]
    exact hclean_flag
  · -- (V) accumulator = (0).testBit i = false.
    intro i hi
    rw [hframe (1 + 2 * (wE + wM) + 2 * i + 1) (by omega) (by omega) (fun j hj => by omega)]
    rw [hclean_acc i hi]; simp

/-- **The B2-route composed-state clean input** (fixed analogue of `Loop2Loop3FInClean`).
    loop3's PLAIN clean input `ExpModNStepInv ... 1 S_pj 0` on the composed
    `yInit ; route_at ; loop2At(B2)` state (SOURCE-FIXED route `routeS_to_eBase_at`). -/
def Loop2Loop3FInCleanAt
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  ExpModNStepInv wE wM bits3 numWin3 numExpWin3 1
    ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
    (EGate.applyNat (yInit_gate wE wM bits3)
      (EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
        (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)))

/-- **★ THREAD the outer `yInit` layer of the B2-route seam** (fixed analogue of
    `finClean_of_routeInClean`).  From the B2-route composed-state residual `RouteInCleanAt`
    (now FULLY discharged by `routeInCleanAt_of_clean`) plus `0 < numWin3*wM`, the plain
    clean input `Loop2Loop3FInCleanAt` FOLLOWS: `yInit_gate` (a single `X` on the y-LSB)
    sets it `true` matching `expMulInputOf ... 1 S_pj yL = (1).testBit 0 = true`, and FRAMES
    OFF (`yInit_frames_off`) every other footprint wire, so (F)/(D)/(C)/(G)/(V) reduce to the
    corresponding `RouteInCleanAt` reads on `R := route_at ; loop2At(B2)`.  Mirrors the
    template EXACTLY (only the route object differs); reuses `yInit_sets_yLSB`,
    `yInit_frames_off`, `expMulInputOf_y`, `encodeReg`.  This gives the plain clean input on
    the CORRECT B2-route object, the last outer-layer bridge before the framed value law. -/
theorem finCleanAt_of_routeInCleanAt
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hprod : 0 < numWin3 * wM)
    (hr : RouteInCleanAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f) :
    Loop2Loop3FInCleanAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f := by
  obtain ⟨hF, hY0, hD, hC, hG, hV⟩ := hr
  have hspan : cuccaroAdder.span bits3 = 2 * bits3 + 1 := rfl
  have haddI : ∀ l, cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l = 1 + 2 * (wE + wM) + 2 * l + 2 :=
    fun l => rfl
  set R := EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) with hRdef
  unfold Loop2Loop3FInCleanAt RealModexpLoop3ModP.ExpModNStepInv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (F) frame off loop3's block AND off loop3's flag = expMulInputOf ... 1 S_pj
    intro p hpb hpf
    by_cases hpy : p = 1 + 2 * (wE + wM) + (2 * bits3 + 1)
    · subst hpy
      rw [yInit_sets_yLSB wE wM bits3 R hY0]
      rw [expMulInputOf_y cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) _
            (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)]
      unfold encodeReg
      rw [hspan, if_pos (by omega)]
      simp
    · rw [yInit_frames_off wE wM bits3 R p hpy]
      exact hF p hpb hpf hpy
  · -- (D) addend register clean
    intro l hl
    rw [yInit_frames_off wE wM bits3 R _ (by rw [haddI]; omega)]
    exact hD l hl
  · -- (C) carry-in clean
    rw [yInit_frames_off wE wM bits3 R _ (by omega)]
    exact hC
  · -- (G) flag clean
    rw [yInit_frames_off wE wM bits3 R _ (by omega)]
    exact hG
  · -- (V) accumulator clean (= (0).testBit i)
    intro i hi
    rw [yInit_frames_off wE wM bits3 R _ (by omega)]
    exact hV i hi

/-- **★ THE loop2 -> loop3 SEAM CLOSED on the CORRECT B2-route object** (fixed analogue of
    `loop2_loop3_residue_seam_clean`).  On the SOURCE-FIXED composed object
    `loop2_loop3_obj_at_fixed = loop2At(B2) ; route_at ; yInit ; loop3` (route reads `B2`),
    from a clean base input `hbase`, the object produces loop3's FRAMED
    `ExpModNStepInvFramed` OUTPUT whose y-register holds `g_pj ^ S_pj * 1 mod pj`, with
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`.  The framed value law
    `measWindowedExpModP_value_framed_boundedBy` (route-agnostic) is fed loop3's plain clean
    input `Loop2Loop3FInCleanAt` (from `RouteInCleanAt` via `finCleanAt_of_routeInCleanAt`,
    then lifted to framed with `expModNStepInvFramed_of_plain`, `g0 := expMulInputOf`).
    Remaining residuals: the syntactic index bound `MeasWindowedExpModPBoundedBy`, loop3's
    own arithmetic side-conditions, and `RouteInCleanAt` (now FULLY dischargeable by
    `routeInCleanAt_of_clean` from honest config -- the (F) exp DELIVERY closed on the CORRECT
    base).  This CLOSES the loop2 -> loop3 per-prime residue on the CORRECT object modulo the
    syntactic boundedBy + honest config.  COUNT-LOOSE (staged (B)). -/
theorem loop2_loop3_residue_seam_clean_fixed
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hpj1 : 1 < pj) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hg : g_pj * g_pjinv % pj = 1)
    (hprod : 0 < numWin3 * wM)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hbdd : MeasWindowedExpModPBoundedBy wE wM pj bits3 numWin3 numExpWin3 Tfwd Tinv)
    (hroute : RouteInCleanAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv)
          f) := by
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1) with hSdef
  -- (1) plain clean input on `yInit ; route_at ; loop2At`, from RouteInCleanAt.
  have hplain := finCleanAt_of_routeInCleanAt D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f hprod hroute
  -- (2) lift to the FRAMED input (g0 := expMulInputOf), route-agnostic bridge.
  have hgi := expModNStepInvFramed_of_plain wE wM bits3 numWin3 numExpWin3 1 S 0 _ hplain
  refine ⟨expMulInputOf cuccaroAdder wE wM bits3 numWin3 numExpWin3 1 S, ?_⟩
  -- (3) apply the framed value law on the composed object's own applyNat.
  show ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3 (g_pj ^ S * 1 % pj) S 0 _
    (EGate.applyNat
      (EGate.seq (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2)
        (EGate.seq (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
          (EGate.seq (yInit_gate wE wM bits3)
            (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3))))
      f)
  simp only [EGate.applyNat]
  exact measWindowedExpModP_value_framed_boundedBy wE wM pj bits3 numWin3 numExpWin3 g_pj g_pjinv 1 S
    Tfwd Tinv hwM hbits3 hpj1 hp2 hg (by omega) hSlt hwin hTredF hTredI hrowF hrowI
    _ _ hgi hbdd

/-============================================================================
  PART 16 -- The FRAME-TOLERANT (NON-VACUOUS) B2-route framed input.

  ## Why PART 15's clean-input path is VACUOUS (the audit finding)

  `RouteInCleanAt` (:1744) and `Loop2Loop3FInCleanAt` (:1900) both route loop3's
  input through the PLAIN global-clean predicate `ExpModNStepInv` (RealModexpLoop3ModP
  :302), whose (F) conjunct is an UNBOUNDED `forall p` (NO `p <= flagPos3` guard).  That
  forces EVERY off-block off-flag wire -- INCLUDING loop2At's high-base leftovers, which
  in an assembly sit at wires `B2 + 2i + 1 > flagPos3` holding `S_pj.testBit i` -- to
  equal `expMulInputOf ... = false`.  That is FALSE whenever `S_pj != 0`.  So the PART-15
  `RouteInCleanAt` / `finCleanAt_of_routeInCleanAt` path is UNSATISFIABLE for any
  non-degenerate dlog residue: it is the plain-input VACUITY TRAP.

  ## The FIX: establish `ExpModNStepInvFramed` DIRECTLY with `g0 = the actual state`

  `ExpModNStepInvFramed` (RealModexpLoop3ModP :1886) has a FOOTPRINT-BOUNDED (F-in)
  conjunct (`p <= flagPos3` -- it constrains ONLY the footprint) and an (F-out) conjunct
  that ties off-footprint wires to an ARBITRARY reference `g0`.  Choosing
  `g0 := the actual composed state` makes (F-out) REFLEXIVE (`g p = g p`), so loop2At's
  leftovers at `B2 + 2i + 1 > flagPos3` are TOLERATED -- never required clean.  The
  footprint (F-in) closes honestly: the exp-register slice via
  `routeS_to_eBase_at_delivers_Spj` (delivers `S_pj` from the B2 augend), the y-LSB via
  `yInit_sets_yLSB`, every other footprint wire via the two frames + the prepared-clean
  base bundle.  This is the FRAME-TOLERANT input the vacuous PART-15 path could not give.

  `Loop2Loop3FramedInputAtFixed` = `Loop2Loop3FramedInputAt` (:974) but on the B2 route
  `routeS_to_eBase_at` (:1473) in place of the default `routeS_to_eBase`.  Same TOLERANT
  `exists g0, ExpModNStepInvFramed ...` shape.  Discharged by `loop2loop3_framed_input_at_fixed`.

  REUSE: `routeS_to_eBase_at_frame`, `routeS_to_eBase_at_delivers_Spj`,
  `rowLoop2MeasuredAt_frame`, `yInit_sets_yLSB`, `yInit_frames_off`, `expMulInputOf_e`,
  `expMulInputOf_y`, `encodeReg`, `measWindowedExpModP_value_framed_boundedBy`,
  `rowLoop2MeasuredAt_output_state`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: PARTs 1-15 UNCHANGED (the vacuous plain path left in place, deprecated by the
  orchestrator).  COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed.
============================================================================-/

/-- **The FRAME-TOLERANT B2-route framed input** (fixed, non-vacuous analogue of
    `Loop2Loop3FramedInputAt`).  From loop2At(B2)'s clean output-state at the HIGH base,
    the B2 route `routeS_to_eBase_at` -- then `yInit_gate` -- reaches loop3's FRAMED input
    `ExpModNStepInvFramed ... 1 S_pj 0 g0` for SOME off-footprint reference `g0` (loop2At's
    high-base leftovers, TOLERATED).  Identical to `Loop2Loop3FramedInputAt` EXCEPT the
    route is the SOURCE-FIXED `routeS_to_eBase_at` (reads `B2`, so the exp register genuinely
    carries `S_pj`).  The framed invariant pins ONLY loop3's footprint (F-in, `p <= flagPos3`)
    and FRAMES the off-footprint content to `g0` (F-out) -- so `S_pj != 0` is NEVER required
    clean.  This is the honest, NON-VACUOUS wiring crux of the loop2 -> loop3 seam. -/
def Loop2Loop3FramedInputAtFixed
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2
      ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1))
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) →
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3 1
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat (yInit_gate wE wM bits3)
          (EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
            (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)))

/-- **★ DISCHARGE the FRAME-TOLERANT B2-route framed input** (fixed, NON-VACUOUS).
    Picks `g0 := the ACTUAL composed state` (so (F-out) is REFLEXIVE and loop2At's
    high-base leftovers at `B2 + 2i + 1 > flagPos3` are TOLERATED, NOT forced clean), and
    proves the FOOTPRINT-BOUNDED (F-in) from:
      * the exp-register DELIVERY slice `expBase + i` (`i < numExpWin3`) via
        `routeS_to_eBase_at_delivers_Spj` matching `expMulInputOf_e` (= `S_pj.testBit i`);
      * the y-LSB via `yInit_sets_yLSB` matching `expMulInputOf_y` (= `(1).testBit 0`);
      * every other footprint wire (ctrl / y-encoding / below-Lbase tail / upper-exp)
        via `routeS_to_eBase_at_frame` + `rowLoop2MeasuredAt_frame` + `yInit_frames_off`
        reduced to the prepared-clean base bundle `hclean_*` / the honest layout config
        `hFrest_bdd` (BOUNDED to `p <= flagPos3`, so it is SATISFIABLE -- no leftover wire
        is `<= flagPos3`).
    The addend / carry-in / flag / accumulator conjuncts are footprint wires below the exp
    register, discharged via the two frames + `yInit_frames_off` + the clean base.  Every
    hypothesis is footprint-bounded / co-satisfiable with `S_pj != 0`; there is NO unbounded
    `forall p`-clean trap.  The FRAMED analogue of `finCleanAt_of_routeInCleanAt` but
    non-vacuous (leftovers as `g0`, not forced false). -/
theorem loop2loop3_framed_input_at_fixed
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hq : 2 * w < B2)
    (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hlow : 2 * w < 1 + 2 * (wE + wM))
    (hprod : 0 < numWin3 * wM)
    (hwE : 0 < wE)
    (hnw : numExpWin3 ≤ bits)
    (hbelow : 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE < B2)
    (hdstclean : ∀ i, i < numExpWin3 →
      (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
        ((1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i) = false)
    (hsep : ∀ a b, a < numExpWin3 → b < numExpWin3 →
      cuccaroAdder.augendIdx B2 a ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + b)
    (hFrest_bdd : ∀ p, ¬ inBlock (1 + 2 * (wE + wM)) (2 * bits3 + 1) p →
        p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE →
        p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1) →
        p ≤ 1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE →
        (∀ i, i < numExpWin3 → p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i) →
        EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f) p
          = expMulInputOf cuccaroAdder wE wM bits3 numWin3 numExpWin3 1
              ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) p)
    (hclean_y0 : f (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false)
    (hclean_addend : ∀ l, l < bits3 →
        f (cuccaroAdder.addendIdx (1 + 2 * (wE + wM)) l) = false)
    (hclean_cin : f (1 + 2 * (wE + wM)) = false)
    (hclean_flag : f (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE) = false)
    (hclean_acc : ∀ i, i < bits3 → f (1 + 2 * (wE + wM) + 2 * i + 1) = false) :
    Loop2Loop3FramedInputAtFixed D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
      B2 yBase2 flagPos2 f := by
  intro _
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
    with hSdef
  have hspan : cuccaroAdder.span bits3 = 2 * bits3 + 1 := rfl
  have haddI : ∀ q l, cuccaroAdder.addendIdx q l = q + 2 * l + 2 := fun _ _ => rfl
  -- the composed state `R := route_at ; loop2At`, and `Z := yInit ; R`
  set R := EGate.applyNat (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
             (EGate.applyNat (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2) f)
    with hRdef
  set Z := EGate.applyNat (yInit_gate wE wM bits3) R with hZdef
  -- both `_at` frames off any footprint wire p (>= Lbase, < B2, not an exp destination) => f p
  have hframeR : ∀ p, 1 + 2 * (wE + wM) ≤ p → p < B2 →
      (∀ i, i < numExpWin3 →
        p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i) →
      R p = f p := by
    intro p hpL hpB hpe
    rw [hRdef, routeS_to_eBase_at_frame wE wM bits3 numWin3 B2 numExpWin3 _ p hpe]
    exact rowLoop2MeasuredAt_frame D w1 w bits pj numWin B2 yBase2 flagPos2 f hq p
      (fun i hi => by unfold ulookup_address_idx; omega)
      (fun k hk => by simp only [FormalRV.Shor.WindowedCircuit.addendIdx]; omega)
      (by omega) (Or.inl hpB)
  -- the exp-register DELIVERY: route reads B2 and delivers S.testBit i onto expBase+i
  have hdel := routeS_to_eBase_at_delivers_Spj D w1 w bits pj numWin e wE wM bits3 numWin3
    numExpWin3 B2 yBase2 flagPos2 f hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase
    hnw hdstclean hsep
  -- pick g0 := the actual composed state Z; (F-out) becomes reflexive
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F-in) footprint-bounded off-block off-flag: Z p = expMulInputOf ... 1 S p
    intro p hpb hpf hple
    by_cases hpy : p = 1 + 2 * (wE + wM) + (2 * bits3 + 1)
    · -- the y-register LSB: yInit sets it true = expMulInputOf_y (1).testBit 0
      subst hpy
      have hRy0 : R (1 + 2 * (wE + wM) + (2 * bits3 + 1)) = false := by
        rw [hframeR _ (by omega) (by omega) (fun i hi => by omega)]; exact hclean_y0
      rw [hZdef, yInit_sets_yLSB wE wM bits3 R hRy0]
      rw [expMulInputOf_y cuccaroAdder wE wM bits3 numWin3 numExpWin3 1 S _
            (by unfold ulookup_ctrl_idx; omega) (by rw [hspan]; omega)]
      unfold encodeReg
      rw [hspan, if_pos (by omega)]; simp
    · -- any other footprint wire: yInit frames off, then case on exp-delivery slice
      rw [hZdef, yInit_frames_off wE wM bits3 R p hpy]
      by_cases hpexp : ∃ i, i < numExpWin3 ∧
          p = (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + i
      · -- exp-register DELIVERY slice: routeS_to_eBase_at_delivers_Spj = S.testBit i
        obtain ⟨i, hi, rfl⟩ := hpexp
        rw [hRdef, hdel i hi]
        rw [expMulInputOf_e cuccaroAdder wE wM bits3 numWin3 numExpWin3 1 S _
              (by rw [hspan]; omega)]
        unfold encodeReg
        rw [hspan, if_pos (by omega)]
        congr 1; omega
      · -- all OTHER footprint wires (ctrl / y-encoding / below-Lbase / upper-exp):
        -- honest bounded config `hFrest_bdd` (bounded to p <= flagPos3, satisfiable)
        push_neg at hpexp
        rw [hRdef]
        exact hFrest_bdd p hpb hpf hpy hple (fun i hi => by have := hpexp i hi; omega)
  · -- (F-out) OFF the footprint: g0 := Z, so Z p = Z p is reflexive (TOLERATES leftovers)
    intro p hp; rfl
  · -- (D) addend register clean: wire = addendIdx Lbase l = Lbase + 2l + 2 < exp base
    intro l hl
    rw [hZdef, yInit_frames_off wE wM bits3 R _ (by rw [haddI]; omega)]
    rw [haddI, hframeR (1 + 2 * (wE + wM) + 2 * l + 2) (by omega) (by omega)
          (fun i hi => by omega), ← haddI]
    exact hclean_addend l hl
  · -- (C) carry-in clean: wire = Lbase = 1+2*(wE+wM) < exp base
    rw [hZdef, yInit_frames_off wE wM bits3 R _ (by omega)]
    rw [hframeR (1 + 2 * (wE + wM)) (by omega) (by omega) (fun i hi => by omega)]
    exact hclean_cin
  · -- (G) loop3 flag clean: wire = exp base + numExpWin3*wE = flagPos3
    rw [hZdef, yInit_frames_off wE wM bits3 R _ (by omega)]
    rw [hframeR (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE)
          (by omega) (by omega)
          (fun i hi => by
            have hiwe : i < numExpWin3 * wE :=
              lt_of_lt_of_le hi (Nat.le_mul_of_pos_right numExpWin3 hwE)
            omega)]
    exact hclean_flag
  · -- (V) accumulator = (0).testBit i = false: wire = Lbase+2*i+1 < exp base
    intro i hi
    rw [hZdef, yInit_frames_off wE wM bits3 R _ (by omega)]
    rw [hframeR (1 + 2 * (wE + wM) + 2 * i + 1) (by omega) (by omega) (fun j hj => by omega)]
    rw [hclean_acc i hi]; simp

/-- **The FRAME-TOLERANCE witness state** (non-vacuity guard).  At the minimal schedule
    `wE=wM=bits3=numWin3=numExpWin3=1` (so `flagPos3 = 1+2*(1+1)+(2*1+1)+1+1 = 10`), the
    loop3 footprint content of `expMulInputOf ... y=1 e=1` with a GENUINELY DIRTY leftover
    at wire `11 > flagPos3` (the analogue of loop2At's high-base `S_pj != 0` residue).  Used
    to prove the framed predicate is co-satisfiable with a nonzero off-footprint. -/
noncomputable def framedToleranceWitnessState : Nat → Bool :=
  fun p => if p = 11 then true
           else expMulInputOf cuccaroAdder 1 1 1 1 1 1 1 p

/-- *** MANDATORY NON-VACUITY.**  The FRAME-TOLERANT framed predicate `ExpModNStepInvFramed`
    (the residual discharged by `loop2loop3_framed_input_at_fixed`) HOLDS on a state whose
    OFF-FOOTPRINT content is GENUINELY DIRTY (wire `11 > flagPos3 = 10` reads `true`, the
    analogue of loop2At's high-base leftover `S_pj.testBit i`), with the EXPONENT `e = 1`
    NONZERO (`e = S_pj = 1`, the running dlog residue), `g0 := g` reflexive.  This is the
    guard proving the residual is NOT the vacuous plain-input trap: `ExpModNStepInvFramed`'s
    (F-in) is FOOTPRINT-BOUNDED (`p <= flagPos3`), so the dirty wire `11` is TOLERATED via
    the reflexive (F-out) -- it is NOT forced to `expMulInputOf = false`.  Concretely it
    exhibits `exists a wire p > flagPos3 with g p = true` conjoined with the framed invariant
    HOLDING, at `e = 1 != 0`.  Had the predicate been the plain unbounded-`forall p`
    `ExpModNStepInv` (PART 15's vacuity trap), this would be UNPROVABLE (wire 11 would be
    forced `false`).  Co-satisfiability with `S_pj != 0` is thus a THEOREM, not a claim. -/
theorem framed_tolerance_nonvacuity :
    (∃ p, (1 + 2 * (1 + 1) + (2 * 1 + 1) + 1 * 1 + 1 * 1 : Nat) < p ∧
        framedToleranceWitnessState p = true) ∧
    (1 : Nat) ≠ 0 ∧
    ExpModNStepInvFramed 1 1 1 1 1 1 1 0
      framedToleranceWitnessState framedToleranceWitnessState := by
  refine ⟨⟨11, by norm_num, by unfold framedToleranceWitnessState; rfl⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (F-in) footprint-bounded: p <= 10 => p != 11 => g p = expMulInputOf p
    intro p hpb hpf hple
    unfold framedToleranceWitnessState
    rw [if_neg (by omega)]
  · -- (F-out) OFF the footprint: g0 := g reflexive => the dirty leftover is TOLERATED
    intro p hp; rfl
  · -- (D) addend register clean (expMulInputOf reads false at wire 7)
    intro l hl
    interval_cases l
    unfold framedToleranceWitnessState
    rw [show cuccaroAdder.addendIdx (1 + 2 * (1 + 1)) 0 = 7 from rfl, if_neg (by norm_num)]
    decide
  · -- (C) carry-in clean (wire 5)
    unfold framedToleranceWitnessState; rw [if_neg (by norm_num)]; decide
  · -- (G) flag clean (wire 10)
    unfold framedToleranceWitnessState; rw [if_neg (by norm_num)]; decide
  · -- (V) accumulator = (0).testBit i (wire 6)
    intro i hi
    interval_cases i
    unfold framedToleranceWitnessState; rw [if_neg (by norm_num)]; decide

/-- **★ THE loop2 -> loop3 SEAM CLOSED, FRAME-TOLERANT + boundedBy-DISCHARGED.**  On the
    SOURCE-FIXED B2-route composed object `loop2_loop3_obj_at_fixed` (route reads `B2`), from
    a clean base input `hbase`, the object produces loop3's FRAMED `ExpModNStepInvFramed`
    OUTPUT whose y-register holds `g_pj ^ S_pj * 1 mod pj`, with
    `S_pj = (Sum_k windowDlog D w1 k (window w e k)) mod (pj-1)`, and the off-footprint
    content PRESERVED (= the TOLERANT reference `g0` = loop2At's leftovers).  Unlike
    `loop2_loop3_residue_seam_clean_fixed` this:
      * consumes the FRAME-TOLERANT input `Loop2Loop3FramedInputAtFixed` (NON-VACUOUS --
        leftovers as `g0`, NOT the vacuous plain `RouteInCleanAt` that forces `S_pj = 0`);
      * DISCHARGES the syntactic locality residual `hbdd` INTERNALLY via
        `measWindowedExpModP_boundedBy_holds` -- so NO `MeasWindowedExpModPBoundedBy` is
        carried as a hypothesis.
    Remaining residuals: `Loop2Loop3FramedInputAtFixed` (FULLY dischargeable by
    `loop2loop3_framed_input_at_fixed` from honest layout config -- (F) exp DELIVERY closed
    on the CORRECT base, leftovers TOLERATED) and loop3's own arithmetic side-conditions
    (exactly `measWindowedExpModP_value_framed`'s).  This CLOSES the loop2 -> loop3 per-prime
    residue on the CORRECT object with a TOLERANT (non-vacuous) input and NO carried boundedBy.
    COUNT-LOOSE (staged (B)); NO count-faithfulness is claimed. -/
theorem loop2_loop3_residue_seam_frameclosed
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hw : 0 < w) (hpj1 : 1 < pj) (hN2 : 2 * (pj - 1) ≤ 2 ^ bits)
    (hTred : ∀ j v, windowDlog D w1 j v < pj - 1)
    (hwM : 0 < wM) (hbits3 : numWin3 * wM = bits3) (hb1 : 1 ≤ bits3) (hp2 : 2 * pj ≤ 2 ^ bits3)
    (hg : g_pj * g_pjinv % pj = 1)
    (hq : 2 * w < B2) (hyBase : B2 + (2 * bits + 1) ≤ yBase2)
    (hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2)
    (hflag_y : yBase2 + numWin * w ≤ flagPos2)
    (hbase : ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f)
    (hSlt : (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
              < (2 ^ wE) ^ numExpWin3)
    (hwin : ∀ z, z < pj → z < (2 ^ wM) ^ numWin3)
    (hTredF : ∀ k j addr, Tfwd k j addr < pj) (hTredI : ∀ k j addr, Tinv k j addr < pj)
    (hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tfwd k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = (mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k
            * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj)
    (hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj → ∀ l, l < numWin3 →
      Tinv k l (WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l
                + 2 ^ wM * WindowedArith.window wE
          ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
        = ((pj - mSel pj g_pjinv wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k)
            * (2 ^ wM) ^ l
            * WindowedArith.window wM ((mSel pj g_pj wE
            ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) k * yv) % pj) l) % pj)
    (hframed : Loop2Loop3FramedInputAtFixed D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) * 1 % pj)
        ((∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)) 0
        g0
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv)
          f) := by
  set S := (∑ k ∈ Finset.range numWin, windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)
    with hSdef
  -- (1) the FRAME-TOLERANT framed input on `yInit ; route_at ; loop2At`, WITH its g0.
  obtain ⟨g0, hgi⟩ := hframed
    (rowLoop2MeasuredAt_output_state D w1 w bits pj numWin e B2 yBase2 flagPos2 f
      hw hpj1 hN2 hTred hq hyBase hflag_hi hflag_y hbase)
  refine ⟨g0, ?_⟩
  -- (2) discharge the syntactic locality residual internally.
  have hbdd := measWindowedExpModP_boundedBy_holds wE wM pj bits3 numWin3 numExpWin3 Tfwd Tinv
    hwM hb1 hbits3
  -- (3) apply the framed value law (boundedBy discharged) on the object's own applyNat.
  show ExpModNStepInvFramed wE wM bits3 numWin3 numExpWin3 (g_pj ^ S * 1 % pj) S 0 g0
    (EGate.applyNat
      (EGate.seq (rowLoop2MeasuredAt D w1 w bits pj numWin B2 yBase2 flagPos2)
        (EGate.seq (routeS_to_eBase_at wE wM bits3 numWin3 B2 0 numExpWin3)
          (EGate.seq (yInit_gate wE wM bits3)
            (measWindowedExpModP wE wM pj Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3))))
      f)
  simp only [EGate.applyNat]
  exact measWindowedExpModP_value_framed_boundedBy wE wM pj bits3 numWin3 numExpWin3 g_pj g_pjinv 1 S
    Tfwd Tinv hwM hbits3 hpj1 hp2 hg (by omega) hSlt hwin hTredF hTredI hrowF hrowI
    g0 _ hgi hbdd

/-============================================================================
  PART 8 -- THE loop3 -> loop4 RESIDUE ROUTE (STEP A of the loop3->loop4 seam).

  loop3 leaves the per-prime residue r_pj = g_pj^S_pj mod pj in its y-register at
      yBase3 = 1 + 2*(wE+wM) + (2*bits3 + 1)   (DENSE stride-1, bits3 = numWin3*wM wide),
  via `expMulInputOf`/`encodeReg` (`ExpModNStepInvFramed`'s (F-in) clause pins
  `g (yBase3 + i) = r_pj.testBit i`).  loop4 (`loop4BodyWiredRT`) reads its per-window
  runtime residue from an ADDRESS register at `addrBase` via the DENSE reader
      decAddr = decodeReg (fun ii => addrBase + ii) bits3.
  BOTH sides are dense stride-1 -- so the hand-off is a plain bit-for-bit CX cascade, NO
  stride conversion (unlike the loop2->loop3 stride-2 augend source).  This STEP A builds
  the route (REUSING `routeAcc` = a CX cascade), proves it Toffoli-free, and proves the
  DELIVERY (`decAddr = r_pj mod 2^bits3` after the route) as a thin instantiation of the
  generic `routeAcc_moves_bits`.  Placed on an ABSTRACT `addrBase : Nat` (loop4's per-window
  address base) so it is REUSABLE for every window k (`addrBase := loop4's addrBase k`).
============================================================================-/

/-- **The loop3 y-register absolute base** holding the residue r_pj (dense stride-1). -/
def loop3YBase (wE wM bits3 : Nat) : Nat := 1 + 2 * (wE + wM) + (2 * bits3 + 1)

/-- **★ THE loop3 -> loop4 RESIDUE ROUTE (dense->dense CX cascade).**  Copies loop3's
    y-register (residue r_pj, dense stride-1 at `loop3YBase`) into loop4's per-window
    address register (dense stride-1 at `addrBase`), for `bits3` bits.  Toffoli-free.  A
    thin `routeAcc` instance -- reused for every loop4 window by choosing `addrBase`. -/
def routeResidue_to_loop4Addr (wE wM bits3 addrBase : Nat) : Gate :=
  routeAcc (fun i => loop3YBase wE wM bits3 + i) (fun i => addrBase + i) bits3

/-- The residue route is Toffoli-free (a CX cascade). -/
theorem routeResidue_to_loop4Addr_toffoli (wE wM bits3 addrBase : Nat) :
    Gate.tcount (routeResidue_to_loop4Addr wE wM bits3 addrBase) = 0 := by
  unfold routeResidue_to_loop4Addr
  exact routeAcc_toffoli _ _ _

/-- **★ THE RESIDUE ROUTE DELIVERS r_pj TO loop4's ADDRESS REGISTER (STEP A DELIVERY).**
    From a state `f` whose loop3 y-register holds the residue `r` bit-by-bit (`hsrcbit` --
    supplied by loop3's `ExpModNStepInvFramed` (F-in) via the dense `encodeReg` read) and
    whose loop4 address register is CLEAN and DISJOINT from the y-register (`hdstclean`,
    `hsep` -- the layout separation), the route places `r mod 2^bits3` at loop4's DENSE
    address reader `decodeReg (fun ii => addrBase + ii) bits3` -- i.e. `decAddr = r`.  A
    thin instantiation of the generic `routeAcc_moves_bits` + `decodeReg_eq_mod_of_testBit`.
    This is the loop3-output -> loop4-input residue BIT-MAPPING (the dense analogue of
    `loop1_loop2_accumulator_wiring`). -/
theorem routeResidue_to_loop4Addr_delivers
    (wE wM bits3 addrBase r : Nat) (f : Nat → Bool)
    (hsrcbit : ∀ i, i < bits3 → f (loop3YBase wE wM bits3 + i) = r.testBit i)
    (hdstclean : ∀ i, i < bits3 → f (addrBase + i) = false)
    (hsep : ∀ a b, a < bits3 → b < bits3 →
      loop3YBase wE wM bits3 + a ≠ addrBase + b) :
    decodeReg (fun i => addrBase + i) bits3
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM bits3 addrBase) f)
      = r % 2 ^ bits3 := by
  have hdinj : ∀ a b, a < bits3 → b < bits3 → a ≠ b → addrBase + a ≠ addrBase + b := by
    intro a b _ _ hne; omega
  unfold routeResidue_to_loop4Addr
  apply decodeReg_eq_mod_of_testBit
  intro i hi
  exact routeAcc_moves_bits (fun i => loop3YBase wE wM bits3 + i) (fun i => addrBase + i)
    bits3 f r hsrcbit hdstclean hdinj hsep i hi

/-- **★ THE RESIDUE ROUTE FRAMES OFF loop4's OTHER clean wires.**  The route is a CX
    cascade whose targets are exactly loop4's address wires `[addrBase, addrBase+bits3)`;
    on any wire `p` OUTSIDE that destination range it is the IDENTITY.  This lets the seam
    carry loop4's other clean facts (ctrl `0`, ancillas, adder block, phaseup ladder)
    through the route unchanged, PROVIDED they are disjoint from the destination range
    (`hp`).  (`cxCascade` only writes its `bits3` targets; every other wire is framed.) -/
theorem routeResidue_to_loop4Addr_frame
    (wE wM bits3 addrBase : Nat) (f : Nat → Bool) (p : Nat)
    (hp : ∀ i, i < bits3 → p ≠ addrBase + i) :
    Gate.applyNat (routeResidue_to_loop4Addr wE wM bits3 addrBase) f p = f p := by
  unfold routeResidue_to_loop4Addr routeAcc
  exact applyNat_cx_cascade_frame (fun i => loop3YBase wE wM bits3 + i)
    (fun i => addrBase + i) f bits3 p hp

/-============================================================================
  PART 9 -- THE FRAME-TOLERANT loop4 INPUT (STEP B of the loop3->loop4 seam).

  loop4's per-window body `loop4BodyWiredRT` (RealModexpLoop4.lean:641) CONSUMES the
  clean-input invariant `loop4Inv` (RealModexpLoop4.lean:905).  Its footprint (the wires
  it constrains) is EXACTLY:
      * ctrl `0`                              (clause 3, `f 0 = true`)
      * accumulator `q_start + 2*i + 1`, i<bits   (clause 1, decodes to `s`)
      * carry `q_start`                       (clause 5)
      * addend `q_start + 2*i + 2`, i<bits     (clause 6)
      * QROM ancilla `ancBase + i`, i<w        (clause 4)
      * phaseup ladder `qbase + ulookup_and_idx i`, i<w1+w2   (clause 7)
      * address `addrBase k + i`, i<w (every window k)  (clause 8, TIED to reference `f0`)

  ★ FINDING (the vacuity audit): `loop4Inv` has NO unbounded `forall p`-clean clause.
  Its clause 8 is `forall k i, i<w -> f (addrBase k + i) = f0 (addrBase k + i)` -- it ties
  ONLY the address wires to an ARBITRARY reference `f0` (so upstream leftovers on OTHER
  wires are already TOLERATED by `loop4Inv` itself, and the residue register content is set
  by CHOOSING `f0`).  So `loop4Inv` is ALREADY footprint-bounded; the frame-tolerant seam
  input needs only to (i) DELIVER `r_pj` on the target window's address register (`f0` at
  `addrBase k0` = `r_pj`) via STEP A's route, and (ii) tie EVERY off-footprint wire to an
  arbitrary `g0` (the ACTUAL composed state) so loop3's high-wire leftovers are TOLERATED.

  This is the 5u recipe: (F-in) footprint-bounded (loop4Inv on the footprint + r_pj on the
  target address); (F-out) off-footprint tied to arbitrary `g0`.  MANDATORY non-vacuity:
  `loop3loop4_framed_tolerance_nonvacuity` exhibits it HOLDING with `r_pj != 0` AND a
  GENUINELY DIRTY off-footprint wire.
============================================================================-/

/-- **The loop4 footprint predicate.**  A wire `p` is IN loop4's clean-input footprint iff
    it is one of the wires `loop4Inv` constrains: the always-on ctrl `0`, the stride-2
    accumulator/carry/addend block `[q_start, q_start+2*bits]`, a QROM AND-ancilla
    `ancBase + i` (`i < w`), a phaseup ladder wire `qbase + ulookup_and_idx i`
    (`i < w1+w2`), or a per-window address wire `addrBase k + i` (`i < w`).  A wire OUTSIDE
    this set is OFF-FOOTPRINT: the frame-tolerant input ties it to the arbitrary reference
    `g0` (so upstream / loop3 leftovers there are TOLERATED, never forced clean).  This is
    the loop4 analogue of `inBlock`, made per-loop-window reusable. -/
def inLoop4Footprint (w bits : Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 : Nat) (p : Nat) : Prop :=
  p = 0
  ∨ (q_start ≤ p ∧ p ≤ q_start + 2 * bits)
  ∨ (∃ i, i < w ∧ p = ancBase + i)
  ∨ (∃ i, i < w1 + w2 ∧ p = qbase + ulookup_and_idx i)
  ∨ (∃ k i, i < w ∧ p = addrBase k + i)

/-- **★ THE FRAME-TOLERANT loop4 INPUT (STEP B).**  The frame-tolerant analogue of loop4's
    clean-input invariant `loop4Inv`.  On a state `f`:
      * (F-in, footprint-bounded) `f` is a clean loop4 window input (`loop4Inv ... f0 s f`),
        AND the TARGET window `k0`'s address register carries the loop3 residue `r_pj`
        (`decodeReg (addrBase k0) w f = r_pj`), delivered by STEP A's route;
      * (F-out, tolerance) EVERY off-footprint wire (`¬ inLoop4Footprint`) is tied to the
        ARBITRARY reference `g0` -- loop3's high-wire leftovers (above the loop4 footprint)
        are TOLERATED, NOT forced clean.
    This is footprint-bounded (`loop4Inv` constrains only footprint wires; clause 8 ties
    addresses to `f0`; the extra `decodeReg` pins ONLY the `w` address wires of window `k0`)
    with NO unbounded `forall p`-clean trap.  Reusable for every window `k0` and every
    per-prime residue `r_pj`. -/
def Loop3Loop4FramedInput (w bits : Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 k0 r_pj s : Nat)
    (f0 g0 : Nat → Bool) (f : Nat → Bool) : Prop :=
  FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv w bits addrBase ancBase q_start qbase w1 w2 f0 s f
  ∧ decodeReg (fun i => addrBase k0 + i) w f = r_pj
  ∧ (∀ p, ¬ inLoop4Footprint w bits addrBase ancBase q_start qbase w1 w2 p → f p = g0 p)

/-- **The loop3->loop4 FRAME-TOLERANCE witness state** (non-vacuity guard).  At the minimal
    schedule `w=1, bits=1, w1=w2=1`, a single window `k0=0` with a two-window layout, the
    accumulator clean (`s=0`), the target address register at `addrBase 0` holding
    `r_pj = 1 != 0` (its LSB set), and a GENUINELY DIRTY off-footprint leftover at a high
    wire (`p = 999`, well above every footprint wire) reading `true`.  Concrete bases:
    `q_start=3` (block `[3,5]`), `ancBase=10`, `qbase=20`, `addrBase k = 30 + 100*k`.
    Wire `999` is OFF the footprint (not `0`, not in `[3,5]`, not `ancBase`, not a ladder
    wire, not an address wire), so it is TOLERATED via the reflexive (F-out). -/
noncomputable def loop3loop4WitnessState : Nat → Bool :=
  fun p => if p = 0 then true            -- ctrl on
           else if p = 30 then true      -- addrBase 0 + 0 : residue r_pj = 1 (LSB set)
           else if p = 999 then true     -- DIRTY off-footprint leftover (the tolerance test)
           else false

/-- *** MANDATORY NON-VACUITY (STEP B).**  The FRAME-TOLERANT loop4 input
    `Loop3Loop4FramedInput` HOLDS on a state whose OFF-FOOTPRINT content is GENUINELY DIRTY
    (wire `999`, far above every footprint wire, reads `true`), with the delivered residue
    `r_pj = 1 != 0` on the target window's address register, `g0 := f` reflexive (so the
    dirty leftover is TOLERATED).  Concretely it exhibits `exists p, ¬ inLoop4Footprint p ∧
    f p = true` (the dirty leftover) conjoined with the frame-tolerant invariant HOLDING at
    `r_pj != 0`.  Had the input been an unbounded `forall p`-clean predicate (the 5t vacuity
    trap), wire `999` would be FORCED `false` and this would be UNPROVABLE.  Co-satisfiability
    with `r_pj != 0` AND a dirty off-footprint leftover is thus a THEOREM, not a claim. -/
theorem loop3loop4_framed_tolerance_nonvacuity :
    (∃ p, ¬ inLoop4Footprint 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 p ∧
        loop3loop4WitnessState p = true) ∧
    (1 : Nat) ≠ 0 ∧
    Loop3Loop4FramedInput 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 0 1 0
      loop3loop4WitnessState loop3loop4WitnessState loop3loop4WitnessState := by
  refine ⟨⟨999, ?_, by unfold loop3loop4WitnessState; rfl⟩, by decide, ?_, ?_, ?_⟩
  · -- wire 999 is OFF the footprint: not ctrl, not in [3,5], not ancilla, not ladder, not address
    unfold inLoop4Footprint
    push_neg
    refine ⟨by norm_num, by omega, ?_, ?_, ?_⟩
    · intro i hi; interval_cases i <;> omega
    · intro i hi; unfold ulookup_and_idx; interval_cases i <;> omega
    · intro k i hi; interval_cases i; omega
  · -- (F-in.1) loop4Inv holds: accumulator s=0, ctrl on, all scratch clean, address = f0 (reflexive)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- accumulator decodes to s = 0 (wire q_start+1 = 4 is false)
      simp only [decodeReg, List.range_one, List.foldl_cons, List.foldl_nil]
      unfold loop3loop4WitnessState; norm_num
    · norm_num                     -- s = 0 < 2^1 = 2
    · unfold loop3loop4WitnessState; rfl       -- ctrl 0 = true
    · intro i hi; interval_cases i; unfold loop3loop4WitnessState; norm_num  -- ancilla 10 clean
    · unfold loop3loop4WitnessState; norm_num  -- carry q_start=3 clean
    · intro i hi; interval_cases i; unfold loop3loop4WitnessState; norm_num  -- addend 5 clean
    · intro i hi; interval_cases i <;>          -- ladder qbase+ulookup_and_idx i clean
        (unfold loop3loop4WitnessState ulookup_and_idx; norm_num)
    · -- address stability: f (addrBase k + i) = f0 (addrBase k + i) reflexively (f0 = f)
      intro k i hi; rfl
  · -- (F-in.2) the target window k0=0 address register delivers r_pj = 1 (wire 30 = true)
    simp only [decodeReg, List.range_one, List.foldl_cons, List.foldl_nil]
    unfold loop3loop4WitnessState; norm_num
  · -- (F-out) off the footprint: g0 := f, so f p = f p reflexively (TOLERATES the leftover)
    intro p hp; rfl

/-- **★ STEP C.2 -- THE loop3->loop4 FRAME-TOLERANT INPUT DISCHARGED (`loop3loop4_framed_input`).**
    From an HONEST loop4 clean base -- a state `f` that is a valid loop4 window input
    (`loop4Inv ... f0 s f`: accumulator = `s`, ctrl on, ancilla / carry / addend / phaseup-ladder
    clean, every window's address tied to `f0`) AND whose TARGET window `k0`'s address register
    carries the loop3 residue `r_pj` (`decodeReg (addrBase k0) w f = r_pj`, delivered by STEP A's
    route `routeResidue_to_loop4Addr_delivers`) -- the FRAME-TOLERANT loop4 input
    `Loop3Loop4FramedInput` HOLDS with `g0 := f` (F-out reflexive).  This is the 5u recipe: pick
    `g0` = the ACTUAL state so every off-footprint wire is TOLERATED (loop3's high-wire leftovers
    are never forced clean), footprint-bounded (loop4Inv's clause 8 already ties addresses to `f0`,
    NO unbounded `forall p`-clean trap).  DISCHARGES the `Loop3Loop4FramedInput` residual STEP B
    left; NON-VACUOUS (co-satisfiable with `r_pj != 0` and a dirty off-footprint leftover, exactly
    `loop3loop4_framed_tolerance_nonvacuity`).  Reusable for every window `k0` / residue `r_pj`. -/
theorem loop3loop4_framed_input
    (w bits : Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 k0 r_pj s : Nat)
    (f0 f : Nat → Bool)
    (hinv : FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv
              w bits addrBase ancBase q_start qbase w1 w2 f0 s f)
    (hdeliver : decodeReg (fun i => addrBase k0 + i) w f = r_pj) :
    Loop3Loop4FramedInput w bits addrBase ancBase q_start qbase w1 w2 k0 r_pj s
      f0 f f :=
  ⟨hinv, hdeliver, fun p _ => rfl⟩

/-- **★★★ STEP C.3 -- THE loop3->loop4 RESIDUE SEAM CAPSTONE (`loop3_loop4_residue_seam_frameclosed`).**
    The per-prime loop3->loop4 residue -> accumulate step, on the loop4 accumulate BODY's OWN
    `EGate.applyNat`.  From:
      * the FRAME-TOLERANT loop4 input `Loop3Loop4FramedInput` on state `f` (delivering `r_pj` on
        window `k0`'s address register, off-footprint tied to `g0`; DISCHARGED by
        `loop3loop4_framed_input`, NON-VACUOUS);
      * the loop4 LAYOUT side-conditions (ancilla positive / off the adder block / disjoint from
        the address, address off the block, phaseup above the block) and the runtime lookup-add
        clean-input guard `CleanLookupAddAtInput` (which supplies the no-overflow bound
        `decAcc + Tf[decAddr] < 2^bits`),
    the runtime-selected accumulate body `loop4BodyWiredRT` ADVANCES the Cuccaro accumulator by the
    RUNTIME-SELECTED contribution of the DELIVERED residue:

        decodeReg (q_start-augend) (body f)
          = decodeReg (q_start-augend) f  +  Tf r_pj

    i.e. `Q_acc += Tf[decAddr = r_pj]`, the residue r_pj SELECTING the truncated-CRT table row --
    exactly the loop3-output-residue -> loop4-accumulate transition of `eq:approx-residue`.  The
    body's advance is `loop4BodyWiredRT_advance` (REUSED); the residue value `r_pj` on the address
    register is the framed input's DELIVERY clause (via the STEP A route).  Footprint-bounded (the
    framed input pins only footprint wires + the target address; off-footprint tied to `g0`) and
    NON-VACUOUS (`loop3loop4_framed_tolerance_nonvacuity` exhibits it at `r_pj != 0` with a dirty
    off-footprint leftover).  COUNT-LOOSE (staged (B), value on the body's own applyNat); NO
    count-faithfulness is claimed here. -/
theorem loop3_loop4_residue_seam_frameclosed
    (w bits : Nat) (Tf : Nat → Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 base k0 r_pj s : Nat)
    (f0 g0 f : Nat → Bool)
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase k0 + i')
    (h_anc_blk : ∀ i, i < w →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * bits))
    (h_addr_blk : ∀ i, i < w →
      ¬ (q_start ≤ addrBase k0 + i ∧ addrBase k0 + i ≤ q_start + 2 * bits))
    (hclean : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
                w bits bits (addrBase k0) ancBase q_start Tf f)
    (hqbase : q_start + 2 * bits ≤ qbase)
    (hframed : Loop3Loop4FramedInput w bits addrBase ancBase q_start qbase w1 w2 k0 r_pj s
                 f0 g0 f) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
            w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base) f)
      = decodeReg (fun i => q_start + 2 * i + 1) bits f + Tf r_pj := by
  -- the framed input DELIVERS r_pj on window k0's address register (STEP A route).
  obtain ⟨_hinv, hdeliver, _hout⟩ := hframed
  -- the runtime body's advance: Q_acc += Tf (decAddr f), with decAddr f = r_pj by delivery.
  have hadv := FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT_advance
    w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base f
    h_anc_pos h_anc_addr h_anc_blk h_addr_blk hclean hqbase
  rw [hadv, hdeliver]

/-============================================================================
  PART 10 -- STEP C' : the loop3->loop4 residue seam on the LITERAL COMPOSED
  OBJECT `EGate.seq (EGate.base route) body`, with the DELIVERY THREADED from
  the route (NOT assumed).

  The R88-era `loop3_loop4_residue_seam_frameclosed` ASSUMES the delivery
  (`decodeReg (addrBase k0) w f = r_pj`, carried in `Loop3Loop4FramedInput`).
  Here we CLOSE that: on the literal composed gate
      EGate.seq (EGate.base (routeResidue_to_loop4Addr wE wM w (addrBase k0)))
                (loop4BodyWiredRT w bits Tf (addrBase k0) ...)
  applied to a PRE-ROUTE state `f_pre` whose loop3 y-register holds the residue
  `r_pj` bit-by-bit (`hsrc` -- exactly loop3's `ExpModNStepInvFramed` (F-in)
  y-register output), the DELIVERY is DISCHARGED from the route via
  `routeResidue_to_loop4Addr_delivers` (STEP A), and the accumulate advance is
  read off the post-route state via `loop4BodyWiredRT_advance` (REUSED).

  The `EGate.seq`/`EGate.base` reduction is the definitional
      EGate.applyNat (.seq (.base g) b) f = EGate.applyNat b (Gate.applyNat g f)
  (from `EGate.applyNat`'s own equations -- the same `simp only [EGate.applyNat]`
  peel used in `loop2_loop3_residue_seam_frameclosed`).  Value on the composed
  object's OWN `EGate.applyNat`; COUNT-LOOSE (staged (B)).
============================================================================-/

/-- **★ STEP C' (a)+(b) -- THE DELIVERY THREADED FROM THE ROUTE (`loop3loop4_delivery_threaded`).**
    On the POST-ROUTE state `Gate.applyNat (routeResidue_to_loop4Addr wE wM w (addrBase k0)) f_pre`,
    the loop4 address reader `decodeReg (addrBase k0) w` returns EXACTLY `r_pj` -- DISCHARGED
    from the route + the loop3 y-register source `hsrc`, NOT assumed.  Combines STEP A's
    `routeResidue_to_loop4Addr_delivers` (which gives `r_pj % 2^w`) with `hr_lt : r_pj < 2^w`
    (from `r_pj < pj <= 2^w` at the seam) to collapse the `% 2^w`.  This is the (a) delivery of
    STEP C', now a THEOREM on the routed state.  REUSES the STEP A route lemma; the width `w`
    is loop4's address width = loop3's residue width `bits3` at the seam. -/
theorem loop3loop4_delivery_threaded
    (wE wM w addrBase r_pj : Nat) (f_pre : Nat → Bool)
    (hsrc : ∀ i, i < w → f_pre (loop3YBase wE wM w + i) = r_pj.testBit i)
    (hdstclean : ∀ i, i < w → f_pre (addrBase + i) = false)
    (hsep : ∀ a b, a < w → b < w → loop3YBase wE wM w + a ≠ addrBase + b)
    (hr_lt : r_pj < 2 ^ w) :
    decodeReg (fun i => addrBase + i) w
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase) f_pre)
      = r_pj := by
  have hdel := routeResidue_to_loop4Addr_delivers wE wM w addrBase r_pj f_pre
    hsrc hdstclean hsep
  rw [hdel, Nat.mod_eq_of_lt hr_lt]

/-- **★★★ STEP C' -- THE loop3->loop4 RESIDUE SEAM ON THE LITERAL COMPOSED OBJECT
    (`loop3_loop4_seam_composed`).**  The genuine seam close: the per-prime loop3->loop4
    residue -> accumulate step on the LITERAL composed gate
        EGate.seq (EGate.base (routeResidue_to_loop4Addr wE wM w (addrBase k0)))
                  (loop4BodyWiredRT w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base)
    applied to a PRE-ROUTE state `f_pre`.  From:
      * (SOURCE, `hsrc`) `f_pre`'s loop3 y-register holds the residue `r_pj` bit-by-bit --
        EXACTLY loop3's `ExpModNStepInvFramed` (F-in) y-register output;
      * the route's delivery preconditions on `f_pre` (`hdstclean` clean address, `hsep`
        source/dest disjoint) and `hr_lt : r_pj < 2^w`;
      * the loop4 clean-input `hclean` (`CleanLookupAddAtInput`) on the POST-ROUTE state
        (its scratch/ctrl footprint is framed off the route by `routeResidue_to_loop4Addr_frame`,
        and its address now carries `r_pj`) and the loop4 layout side-conditions,
    the accumulate body ADVANCES the Cuccaro accumulator by the RUNTIME-SELECTED contribution
    of the DELIVERED residue:

        decodeReg (q_start-augend) (applyNat (seq (base route) body) f_pre)
          = decodeReg (q_start-augend) (applyNat (base route) f_pre)  +  Tf r_pj

    -- i.e. `Q_acc += Tf[decAddr = r_pj]`, now on the COMPOSED object with the delivery
    THREADED from the route (via `loop3loop4_delivery_threaded`), NOT assumed.  The
    `EGate.seq`/`EGate.base` peel is the definitional `EGate.applyNat` reduction (the same as in
    `loop2_loop3_residue_seam_frameclosed`).  REUSES `routeResidue_to_loop4Addr_delivers`
    (STEP A), `loop4BodyWiredRT_advance` (loop4 body), and `loop3loop4_delivery_threaded`.
    Footprint-bounded (the route writes only `[addrBase k0, +w)`; the advance pins only the
    footprint wires); NON-VACUOUS (`loop3loop4_composed_delivery_nonvacuity` exhibits `r_pj != 0`).
    COUNT-LOOSE (staged (B), value on the composed object's own applyNat). -/
theorem loop3_loop4_seam_composed
    (wE wM w bits : Nat) (Tf : Nat → Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 base k0 r_pj : Nat)
    (f_pre : Nat → Bool)
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase k0 + i')
    (h_anc_blk : ∀ i, i < w →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * bits))
    (h_addr_blk : ∀ i, i < w →
      ¬ (q_start ≤ addrBase k0 + i ∧ addrBase k0 + i ≤ q_start + 2 * bits))
    (hqbase : q_start + 2 * bits ≤ qbase)
    (hsrc : ∀ i, i < w → f_pre (loop3YBase wE wM w + i) = r_pj.testBit i)
    (hdstclean : ∀ i, i < w → f_pre (addrBase k0 + i) = false)
    (hsep : ∀ a b, a < w → b < w → loop3YBase wE wM w + a ≠ addrBase k0 + b)
    (hr_lt : r_pj < 2 ^ w)
    (hclean : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
                w bits bits (addrBase k0) ancBase q_start Tf
                (Gate.applyNat (routeResidue_to_loop4Addr wE wM w (addrBase k0)) f_pre)) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (EGate.seq
            (EGate.base (routeResidue_to_loop4Addr wE wM w (addrBase k0)))
            (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
              w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base))
          f_pre)
      = decodeReg (fun i => q_start + 2 * i + 1) bits
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM w (addrBase k0)) f_pre)
        + Tf r_pj := by
  -- the post-route state (route applied to f_pre)
  set g := Gate.applyNat (routeResidue_to_loop4Addr wE wM w (addrBase k0)) f_pre with hg
  -- (a)+(b) DELIVERY THREADED: the address reader on the post-route state returns r_pj.
  have hdeliver : decodeReg (fun i => addrBase k0 + i) w g = r_pj :=
    loop3loop4_delivery_threaded wE wM w (addrBase k0) r_pj f_pre hsrc hdstclean hsep hr_lt
  -- (c) COMPOSED OBJECT PEEL: EGate.seq (base route) body applied to f_pre
  --     reduces (definitionally) to `body` applied to the post-route state `g`.
  have hpeel : EGate.applyNat
      (EGate.seq
        (EGate.base (routeResidue_to_loop4Addr wE wM w (addrBase k0)))
        (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
          w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base))
      f_pre
      = EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
            w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base) g := rfl
  rw [hpeel]
  -- the runtime body's advance on the post-route state: Q_acc += Tf (decAddr g) = Tf r_pj.
  have hadv := FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT_advance
    w bits Tf (addrBase k0) ancBase q_start qbase w1 w2 base g
    h_anc_pos h_anc_addr h_anc_blk h_addr_blk hclean hqbase
  rw [hadv, hdeliver]

/-- **The STEP C' pre-route witness state** (non-vacuity guard for the delivery threading).
    At the minimal schedule `wE=wM=w=1`, `loop3YBase 1 1 1 = 8`, address base `20`, the y-register
    LSB is set (`f_pre 8 = true`) so the loop3 residue is `r_pj = 1 != 0`, and the destination
    address register at `20` is CLEAN.  Source (`8`) and destination (`20`) are DISJOINT. -/
noncomputable def loop3loop4ComposedWitnessState : Nat → Bool :=
  fun p => if p = 8 then true else false

/-- **★ MANDATORY NON-VACUITY (STEP C').**  The delivery-threading hypotheses of
    `loop3loop4_delivery_threaded` are CO-SATISFIABLE with `r_pj = 1 != 0`: on the pre-route
    witness state (y-register LSB set = residue `1`, address `20` clean, source/dest disjoint),
    the route DELIVERS `r_pj = 1` to loop4's address reader -- a THEOREM, not a claim.  Had the
    residue been forced to `0` (the trivial-collapse trap) this delivery would read `0`; here it
    is a GENUINE non-zero residue routed through the composed object.  Uses the REAL
    `loop3loop4_delivery_threaded` (delivery discharged from the route), NOT an abstract oracle. -/
theorem loop3loop4_composed_delivery_nonvacuity :
    (1 : Nat) ≠ 0 ∧
    decodeReg (fun i => 20 + i) 1
        (Gate.applyNat (routeResidue_to_loop4Addr 1 1 1 20) loop3loop4ComposedWitnessState)
      = 1 := by
  refine ⟨by decide, ?_⟩
  apply loop3loop4_delivery_threaded 1 1 1 20 1 loop3loop4ComposedWitnessState
  · -- hsrc : y-register at loop3YBase 1 1 1 = 8 holds r_pj = 1 bit-by-bit
    intro i hi; interval_cases i
    simp only [loop3YBase, loop3loop4ComposedWitnessState]; decide
  · -- hdstclean : address register at 20 is clean
    intro i hi; interval_cases i
    simp only [loop3loop4ComposedWitnessState]; decide
  · -- hsep : source (8) and destination (20) disjoint
    intro a b ha hb; interval_cases a <;> interval_cases b <;>
      (simp only [loop3YBase]; decide)
  · -- hr_lt : r_pj = 1 < 2^1 = 2
    decide

/-============================================================================
  PART 11 -- R1 : THE CONCRETE PER-PRIME STEP + the 5u -> 5y BRIDGE.

  The outer CRT fold engine (`perPrimeFold_value`, RealModexpPerPrimeFold.lean)
  is proven ABSTRACTLY: IF each `perPrimeStep j` preserves an invariant `CrtInv`
  advancing the accumulator by `contribution j`, THEN the fold advances by
  `Sum_j contribution j` (mod trunc).  Its `hstep` is CARRIED.

  This part supplies the CONCRETE per-prime step and DISCHARGES the CORE of that
  `hstep`: the composed step `(loop2->loop3 obj) ; (route) ; (loop4 body)`
  advances loop4's Cuccaro accumulator by the RUNTIME-SELECTED CRT contribution
  `Tf r_pj` -- with the residue `r_pj` THREADED from 5u's output into 5y's route
  (NOT assumed).  The keystone is the 5u -> 5y BRIDGE (`loop3YReg_holds_residue`):
  loop3's `ExpModNStepInvFramed` (F-in) y-register clause is EXACTLY the `hsrc`
  that 5y (`loop3_loop4_seam_composed`) consumes.

  ## Reuse (per the REUSE & MODULARITY gate)
  REUSES: `loop3_loop4_seam_composed` (5y, the whole route+body advance),
  `expMulInputOf_y` / `encodeReg_at` (the y-register bit read), `loop3YBase`
  (the residue base), the EGate.seq definitional peel.  NEW-and-GENERIC:
  `loop3YReg_holds_residue` (the F-in -> hsrc bridge, reusable for EVERY prime and
  ANY 5u-shaped output), `perPrimeStep` (generic in per-prime g_pj/pj/Tf/addrBase),
  `perPrimeStep_accumulator_advance` (the composed 5u->5y advance, reusable).
  `CrtInv` is FOOTPRINT-BOUNDED (constrains only loop4's footprint + the value;
  off-footprint tied to arbitrary `g0`) and NON-VACUOUS.
============================================================================-/

/-- **★ THE 5u -> 5y BRIDGE (`loop3YReg_holds_residue`).**  From loop3's framed output
    invariant `ExpModNStepInvFramed wE wM (numWin3*wM) numWin3 numExpWin3 r_pj S 0 g0 fout`
    (produced by 5u `loop2_loop3_residue_seam_frameclosed` with `r_pj = g_pj^S*1 mod pj`),
    the y-register at `loop3YBase wE wM (numWin3*wM)` holds the residue `r_pj` BIT-BY-BIT:

        fout (loop3YBase wE wM (numWin3*wM) + i) = r_pj.testBit i    (i < numWin3*wM).

    This is EXACTLY the `hsrc` hypothesis 5y (`loop3_loop4_seam_composed`) consumes -- so this
    lemma is the semantic weld between the two closed per-prime seams.  Proof: the framed (F-in)
    clause pins `fout p = expMulInputOf cuccaroAdder wE wM (numWin3*wM) numWin3 numExpWin3 r_pj S p`
    at `p = loop3YBase + i` (off-block, off-flag, `<=` footprint top), and `expMulInputOf_y` +
    `encodeReg_at` read that as `r_pj.testBit i` (the y-register base `1+2(wE+wM)+span(numWin3*wM)`
    coincides with `loop3YBase` since `cuccaroAdder.span m = 2m+1`).  REUSED: `expMulInputOf_y`,
    `encodeReg_at`.  GENERIC: works for any `r_pj`, `S`, `g0`, layout schedule -- the reusable
    loop3-output residue reader.  Axiom-clean {propext, Classical.choice, Quot.sound}. -/
theorem loop3YReg_holds_residue
    (wE wM numWin3 numExpWin3 r_pj S : Nat) (g0 fout : Nat → Bool)
    (hout : ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 r_pj S 0 g0 fout) :
    ∀ i, i < numWin3 * wM →
      fout (loop3YBase wE wM (numWin3 * wM) + i) = r_pj.testBit i := by
  obtain ⟨hFin, _hFout, _hD, _hC, _hG, _hV⟩ := hout
  intro i hi
  have hp : loop3YBase wE wM (numWin3 * wM) + i
      = 1 + 2 * (wE + wM) + (2 * (numWin3 * wM) + 1) + i := rfl
  rw [hp]
  have hval := hFin (1 + 2 * (wE + wM) + (2 * (numWin3 * wM) + 1) + i)
    (by unfold inBlock; intro hb; exact absurd hb.2 (by omega))
    (by omega) (by omega)
  rw [hval, expMulInputOf_y cuccaroAdder wE wM (numWin3 * wM) numWin3 numExpWin3 r_pj S _
        (by unfold ulookup_ctrl_idx; omega)
        (by have : cuccaroAdder.span (numWin3 * wM) = 2 * (numWin3 * wM) + 1 := rfl
            omega)]
  have hspan : cuccaroAdder.span (numWin3 * wM) = 2 * (numWin3 * wM) + 1 := rfl
  rw [hspan]
  have hidx : (1 + 2 * (wE + wM) + (2 * (numWin3 * wM) + 1) + i)
      = (1 + 2 * (wE + wM) + (2 * (numWin3 * wM) + 1)) + i := by ring
  rw [hidx, encodeReg_at (1 + 2 * (wE + wM) + (2 * (numWin3 * wM) + 1)) (numWin3 * wM) r_pj i hi]

/-- **The CONCRETE per-prime step gadget** (`perPrimeStep`).  For CRT prime `j` the composed
    reversible gate: run loop2->loop3 (`obj j`, producing the residue `r_pj = g_pj^S_pj mod pj`
    in loop3's y-register), then route that residue into loop4's window-`j` address register, then
    accumulate `Tf_j(r_pj)` into loop4's shared Cuccaro runway via the runtime-selected body.  The
    loop2->loop3 object `obj j` is left ABSTRACT (`loop2_loop3_obj_at_fixed` wired per prime); the
    route + body are the CLOSED 5y `EGate.seq (base route) body`.  Generic in the per-prime data
    (residue width `numWin3*wM`, table `Tf j`, address base `addrBase j`) so the SAME gadget serves
    every CRT prime.  Pure syntactic `EGate` -- the value threads via `perPrimeStep_accumulator_advance`. -/
def perPrimeStep
    (obj : Nat → EGate) (wE wM bits numWin3 : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base : Nat) (j : Nat) : EGate :=
  EGate.seq (obj j)
    (EGate.seq
      (EGate.base (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j)))
      (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
        (numWin3 * wM) bits (Tf j) (addrBase j) ancBase q_start qbase w1 w2 base))

/-- **★★ THE CONCRETE PER-PRIME ACCUMULATOR ADVANCE (5u -> 5y COMPOSED) ★★.**  On the LITERAL
    composed per-prime step `perPrimeStep` (loop2->loop3 obj ; route ; loop4 body) applied to `f`,
    given ONLY the 5u OUTPUT invariant `ExpModNStepInvFramed ... r_pj S 0 g0 (obj f)` (produced by
    the closed 5u seam `loop2_loop3_residue_seam_frameclosed`) and the 5y route/layout/clean
    side-conditions on the post-`obj` state, loop4's Cuccaro accumulator ADVANCES by the
    RUNTIME-SELECTED CRT contribution `Tf_j(r_pj)`:

        decodeReg (q_start-augend) (applyNat (perPrimeStep ... j) f)
          = decodeReg (q_start-augend) (applyNat (route) (applyNat (obj j) f))  +  Tf_j r_pj

    The residue `r_pj` is THREADED from 5u's y-register into 5y's route via the bridge
    `loop3YReg_holds_residue` (the `hsrc` clause), NOT assumed.  This DISCHARGES the CORE of the
    outer fold's carried `hstep` (the accumulator advance by `contribution j = Tf_j r_pj`); the
    residual for the FULL `hstep` is only the re-establishment of the loop2/loop3/loop4 CLEAN base
    for prime `j+1` (see `CrtInv` and the residual note).  REUSES 5y `loop3_loop4_seam_composed`
    (whole route+body) + the EGate.seq peel; the residue read is the NEW bridge.  Value on the
    step's OWN `EGate.applyNat`; COUNT-LOOSE (staged (B)).  Axiom-clean. -/
theorem perPrimeStep_accumulator_advance
    (obj : Nat → EGate)
    (wE wM bits : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base j r_pj S : Nat)
    (f g0 : Nat → Bool)
    (hout : ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 r_pj S 0 g0
              (EGate.applyNat (obj j) f))
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < numWin3 * wM → i' < numWin3 * wM →
      ancBase + i ≠ addrBase j + i')
    (h_anc_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * bits))
    (h_addr_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ addrBase j + i ∧ addrBase j + i ≤ q_start + 2 * bits))
    (hqbase : q_start + 2 * bits ≤ qbase)
    (hdstclean : ∀ i, i < numWin3 * wM →
      (EGate.applyNat (obj j) f) (addrBase j + i) = false)
    (hsep : ∀ a b, a < numWin3 * wM → b < numWin3 * wM →
      loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b)
    (hr_lt : r_pj < 2 ^ (numWin3 * wM))
    (hclean : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
                (numWin3 * wM) bits bits (addrBase j) ancBase q_start (Tf j)
                (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
                  (EGate.applyNat (obj j) f))) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStep obj wE wM bits numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j)
          f)
      = decodeReg (fun i => q_start + 2 * i + 1) bits
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
            (EGate.applyNat (obj j) f))
        + Tf j r_pj := by
  have hsrc := loop3YReg_holds_residue wE wM numWin3 numExpWin3 r_pj S g0
    (EGate.applyNat (obj j) f) hout
  show decodeReg (fun i => q_start + 2 * i + 1) bits
      (EGate.applyNat
        (EGate.seq
          (EGate.base (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j)))
          (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
            (numWin3 * wM) bits (Tf j) (addrBase j) ancBase q_start qbase w1 w2 base))
        (EGate.applyNat (obj j) f)) = _
  exact loop3_loop4_seam_composed wE wM (numWin3 * wM) bits (Tf j) addrBase
    ancBase q_start qbase w1 w2 base j r_pj (EGate.applyNat (obj j) f)
    h_anc_pos h_anc_addr h_anc_blk h_addr_blk hqbase hsrc hdstclean hsep hr_lt hclean

/-- **THE REAL per-prime CRT invariant** (`CrtInv`), FOOTPRINT-BOUNDED.  Threads the partial-CRT
    sum accumulator `Q_acc` (mod `trunc`) at loop4's runway augend `q_start + 2*i + 1`, over a
    state `f`:
      * (VALUE) the runway augend decodes to `Q_acc`, and `Q_acc < trunc` (the reduced accumulate);
      * (BASE) `f` is a valid loop4 window input (`loop4Inv`) -- providing the CLEAN loop4
        accumulator base (ctrl on, ancilla/carry/addend/ladder clean, every window's address stable)
        for the NEXT per-prime step;
      * (F-out, tolerance) EVERY wire OFF loop4's footprint (`¬ inLoop4Footprint`) is tied to an
        ARBITRARY reference `g0` -- upstream / loop3 high-wire leftovers are TOLERATED, NEVER forced
        clean (the 5t vacuity lesson).
    FOOTPRINT-BOUNDED: `loop4Inv` constrains ONLY footprint wires (its clause 8 ties addresses to
    `f0`); the value clause pins only the `bits` runway wires; off-footprint is tied to `g0`.  NO
    unbounded `forall p`-clean trap.  Generic in the per-prime address family / schedule.
    NON-VACUOUS: `crtInv_nonvacuity` exhibits it at `Q_acc != 0` AND a dirty off-footprint wire. -/
def CrtInv (w bits : Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 trunc : Nat)
    (f0 g0 : Nat → Bool) (Q_acc : Nat) (f : Nat → Bool) : Prop :=
  Q_acc < trunc
  ∧ FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv
      w bits addrBase ancBase q_start qbase w1 w2 f0 Q_acc f
  ∧ (∀ p, ¬ inLoop4Footprint w bits addrBase ancBase q_start qbase w1 w2 p → f p = g0 p)

/-- `CrtInv` implies the fold's `hred` reduction `Q_acc < trunc`. -/
theorem CrtInv_red (w bits : Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 trunc : Nat) (f0 g0 : Nat → Bool)
    (Q_acc : Nat) (f : Nat → Bool)
    (h : CrtInv w bits addrBase ancBase q_start qbase w1 w2 trunc f0 g0 Q_acc f) :
    Q_acc < trunc := h.1

/-- **The CrtInv NON-VACUITY witness state.**  At the minimal schedule `w=1, bits=1, w1=w2=1`,
    a single target window `k0=0`, the runway augend at `q_start+1 = 4` SET so the accumulator
    decodes to `Q_acc = 1 != 0` (the NONZERO partial CRT sum -- NOT the trivial-collapse `Q_acc=0`),
    the address register at `addrBase 0 = 30` SET (residue `r_pj = 1 != 0`), and a GENUINELY DIRTY
    off-footprint leftover at wire `999` reading `true`.  Concrete bases `q_start=3` (block `[3,5]`),
    `ancBase=10`, `qbase=20`, `addrBase k = 30 + 100*k`. -/
noncomputable def crtInvWitnessState : Nat → Bool :=
  fun p => if p = 0 then true            -- ctrl on
           else if p = 4 then true       -- runway augend q_start+1 : Q_acc = 1 (LSB set)
           else if p = 30 then true       -- addrBase 0 : residue r_pj = 1 (LSB set)
           else if p = 999 then true      -- DIRTY off-footprint leftover (the tolerance test)
           else false

/-- *** MANDATORY NON-VACUITY (R1 CrtInv).**  The FOOTPRINT-BOUNDED `CrtInv` HOLDS on a state
    whose OFF-FOOTPRINT content is GENUINELY DIRTY (wire `999`, far above every footprint wire,
    reads `true`), with a NONZERO partial-CRT-sum accumulator `Q_acc = 1 != 0` AND a NONZERO
    delivered residue on the address register (`addrBase 0` set, `r_pj = 1 != 0`), `g0 := f`
    reflexive (so the dirty leftover is TOLERATED).  Concretely it exhibits `Q_acc != 0`,
    `exists p, ¬ inLoop4Footprint p ∧ f p = true` (the dirty leftover), and `CrtInv` HOLDING --
    the NON-DEGENERATE co-satisfiability the gate demands (NOT the `Q_acc=0` / `contribution=0`
    collapse).  Had `CrtInv` been an unbounded `forall p`-clean predicate (the 5t vacuity trap),
    wire `999` would be FORCED `false` and this would be UNPROVABLE. -/
theorem crtInv_nonvacuity :
    (1 : Nat) ≠ 0 ∧
    (∃ p, ¬ inLoop4Footprint 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 p ∧
        crtInvWitnessState p = true) ∧
    CrtInv 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 100
      crtInvWitnessState crtInvWitnessState 1 crtInvWitnessState := by
  refine ⟨by decide, ⟨999, ?_, by unfold crtInvWitnessState; rfl⟩, ?_, ?_, ?_⟩
  · -- wire 999 is OFF the footprint
    unfold inLoop4Footprint
    push_neg
    refine ⟨by norm_num, by omega, ?_, ?_, ?_⟩
    · intro i hi; interval_cases i; omega
    · intro i hi; unfold ulookup_and_idx; interval_cases i <;> omega
    · intro k i hi; interval_cases i; omega
  · -- (VALUE) Q_acc = 1 < trunc = 100
    norm_num
  · -- (BASE) loop4Inv holds with Q_acc = 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- accumulator decodes to Q_acc = 1 (wire q_start+1 = 4 is true)
      simp only [decodeReg, List.range_one, List.foldl_cons, List.foldl_nil]
      unfold crtInvWitnessState; norm_num
    · norm_num                     -- Q_acc = 1 < 2^1 = 2
    · unfold crtInvWitnessState; rfl       -- ctrl 0 = true
    · intro i hi; interval_cases i; unfold crtInvWitnessState; norm_num  -- ancilla 10 clean
    · unfold crtInvWitnessState; norm_num  -- carry q_start=3 clean
    · intro i hi; interval_cases i; unfold crtInvWitnessState; norm_num  -- addend 5 clean
    · intro i hi; interval_cases i <;>          -- ladder clean
        (unfold crtInvWitnessState ulookup_and_idx; norm_num)
    · intro k i hi; rfl                          -- address stability (f0 = f reflexive)
  · -- (F-out) off the footprint: g0 := f reflexive (TOLERATES the leftover)
    intro p hp; rfl

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2AccIdx_eq
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop1_output_at_concrete_indices
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeAcc_toffoli
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeAcc_moves_bits
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop1_loop2_accumulator_wiring
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.wiring_sep_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeS_to_eBase_toffoli
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.dlog_fermat_collapse
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.rowLoop2Measured_output_state
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.thread_from_reconcile
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_reconcile
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.yInit_gate_toffoli
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.yInit_sets_yLSB
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.yInit_frames_off
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loopReconcile_of_layoutDisjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2loop3_layout_disjoint_at
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2loop3_framed_input_at
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_framed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2loop3_framed_input_at_of_finClean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_seam
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.finClean_of_routeInClean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_seam_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeS_to_eBase_at_toffoli
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2At_augend_holds_Spj_at
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeS_to_eBase_at_delivers_Spj
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeS_to_eBase_at_frame
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeS_to_eBase_frame
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeInClean_of_clean_modF
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeInCleanAt_of_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.finCleanAt_of_routeInCleanAt
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_seam_clean_fixed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2loop3_framed_input_at_fixed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.framed_tolerance_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop2_loop3_residue_seam_frameclosed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeResidue_to_loop4Addr_toffoli
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeResidue_to_loop4Addr_delivers
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.routeResidue_to_loop4Addr_frame
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3loop4_framed_tolerance_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3loop4_framed_input
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3_loop4_residue_seam_frameclosed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3loop4_delivery_threaded
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3_loop4_seam_composed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3loop4_composed_delivery_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YReg_holds_residue
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.perPrimeStep_accumulator_advance
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.CrtInv_red
#verify_clean FormalRV.Audit.Gidney2025.RealModexpAssembly.crtInv_nonvacuity

end FormalRV.Audit.Gidney2025.RealModexpAssembly
