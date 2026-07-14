/-
  FormalRV.Shor.CFS.CoherentDlogResidueReduced -- GAP-2 Milestone 5a for the Gidney 2025
  (2505.15917) CFS formalization: the REDUCE-PER-WINDOW modular dlog loop, dropping the
  discrete-log accumulator width from  len(UNREDUCED S) ~33 bits  to  len(pj-1) ~22 bits
  (paper main.tex:929, the len(p) win) -- DIVMOD-FREE.

  ## What this file does

  Milestone 4.5 (`CoherentDlogResidue.lean`) closed the coherent weld at exponent width
  `Md = len(UNREDUCED S)`: `dlogLoop1` accumulates the windowed dlog sum `S` mod `2^Md` with
  NO per-window reduction, so the accumulator can be as wide as the whole sum.

  This file REPLACES `dlogLoop1` by its MODULAR analogue `dlogLoop1Reduced`, the
  `Tfam k := windowDlog D w1 k % (pj-1)` / `M := pj-1` instance of the SHARED generic modular
  windowed lookup-add fold `modGrayWindowedFoldTOf` (Arithmetic/Windowed/WindowedModularGrayFold.lean).
  Per window it does the SAME Gray-code lookup-add as `dlogLoop1` -- on the PRE-REDUCED table
  (each looked-up addend `< pj-1`) -- then a per-window REDUCE gate `redGate` (a bounded
  conditional-subtract of the CONSTANT `pj-1`, divmod-free), keeping the accumulator `< pj-1`
  throughout.

  ## Deliverables landed here

    * `dlogLoop1Reduced` -- the modular dlog loop (INSTANTIATES the shared fold; NO CFS-local
      generic machinery).

    * `dlogLoop1Reduced_value` (VALUE, deliverable 2 instantiated): GIVEN the reduce contract
      `hred : ModReduceContract cuccaroAdder w1 Md numWin_dlog e (pj-1) redGate` (the precise,
      divmod-free per-window obligation a bounded conditional-subtract of `pj-1` satisfies), the
      accumulator decodes to `(Sum_{k<numWin_dlog} windowDlog D w1 k (window_k e)) % (pj-1)` --
      the REDUCED sum, `< pj-1`, width `len(pj-1)`.  The `<M` invariant is threaded through EVERY
      window by the shared `modGrayStepInv_foldT`; the collapse of the reduce-per-window fold to
      one `% (pj-1)` of the flat sum is the shared `foldReducedSum_reducedTable_eq_sum_mod`.

    * `dlogLoop1Reduced_reconstructs_residue` (deliverable 3 core): exponentiating the REDUCED
      accumulator by `gp` recovers the pseudo-residue `modexpProd g N (numWin_dlog*w1) e % pj`,
      via Milestone-2's `dlog_value_heart_windowed` -- whose exponent argument is EXACTLY the
      reduced accumulator `(sum) % (pj-1)` (Fermat `pow_mod_sub_one` is already baked into the
      heart).  So the reduced accumulator IS the heart's exponent argument, with NO extra
      truncation hypothesis (the `hSfit : S < 2^Md` of the UNREDUCED path is GONE -- the reduced
      accumulator is `< pj-1 <= 2^Md` by construction).

    * `tcount_dlogLoop1Reduced` (RESOURCE, deliverable 4): T-count on the SAME `dlogLoop1Reduced`
      gate INCLUDING the per-window reduce gate (no free reduction), via the shared
      `tcount_modGrayWindowedFoldTOf`.

  ## The reduce contract (the honest remaining obligation)

  `ModReduceContract cuccaroAdder w1 Md numWin_dlog e (pj-1) redGate` is a PRECISE NAMED
  state-level obligation (Arithmetic/Windowed/WindowedModularGrayFold.lean), NOT an assumed
  bridge and NOT an axiom: it says the reduce gate maps a `StepInv`-carrying state with a
  bounded-`< 2(pj-1)` accumulator to one with the accumulator reduced `% (pj-1)` AND re-establishes
  the FULL `StepInv` (so the frame -- including any external reduce-flag qubit -- returns clean).

  A CONCRETE reduce gate `dlogReduceGate` (Section 4b) is built BY REUSE from the verified clean
  comparator `sqir_style_compareConst_candidate` and conditional subtract `sqir_conditionalSubConstGate`
  (via the shared `cuccaroBoundedReduceGate`, `Arithmetic/Cuccaro/CuccaroBoundedReduce.lean`) -- NO new
  compare/subtract gate.  For it the VALUE half of the contract is PROVEN
  (`dlogReduceGate_target_decode`: accumulator -> `acc % (pj-1)`, one bounded subtract, divmod-free).

  But the FLAG half of the contract is a PROVEN OBSTRUCTION, NOT a proof gap:
  `dlogReduceGate_flag_dirty` shows the external reduce flag ends `= decide ((pj-1) <= acc)`, dirty on
  the subtract branch (reachable at `s = t = pj-2`), and `dlogReduce_flag_not_recoverable` shows this
  borrow flag is NOT a function of the reduced value alone -- so no rerun-comparator on the reduced
  register can clean it (the exact-budget modular-reduction blocker, `CuccaroModReduce.lean`, made
  precise).  Hence `ModReduceContract` is NOT dischargeable by this concrete gate: `hred` stays a
  GENUINE hypothesis threaded through every VALUE / RESIDUE theorem below (each is a real REDUCTION to
  that obligation), and the M4.5/hrecon "banked" bar is NOT met.

  ## Wording note (len(p) vs len(unreduced S)) -- CONDITIONAL

  The `<M` value theorem (`dlogLoop1Reduced_value`) makes the exponentiation in
  `dlogLoop1Reduced_reconstructs_residue` read `len(pj-1)` -- exponent argument the REDUCED accumulator
  `(sum) % (pj-1) < pj-1`.  This len(p) reduction is granted ONLY CONDITIONAL on the named `hred`
  reduce contract, which -- per Section 4b -- is NOT discharged for the concrete gate (the flag-clean
  half is a proven obstruction).  So len(p) is NOT banked: the caveat "conditional on ModReduceContract"
  stands.

  REMAINING len(p) WORK (accurate record): the const-adder flag-clean is a proven obstruction, but the
  register-register path is a BOUNDED ASSEMBLY, not new machinery -- the register comparator
  `regCompareXor` (WindowedModN/Comparators.lean, the repo's first register-register comparator,
  XORs `[acc < addend]`) is ALREADY PROVEN.  Remaining = assemble the register-register modular add
  (add ; conditional-subtract ; `regCompareXor` flag-clean while the looked-up addend is live) and its
  StepInv frames, then discharge `ModReduceContract`.  Deferred as a resource refinement (M4.5 already
  gives the closed oracle at len(unreduced S)); not a dead-end.

  This file is ASCII-only (no Unicode anywhere, including comments).  No
  sorry/admit/axiom/native_decide.
-/
import FormalRV.Shor.CFS.DlogLoop1
import FormalRV.Arithmetic.Windowed.WindowedModularGrayFold
import FormalRV.Arithmetic.Cuccaro.CuccaroBoundedReduce
import FormalRV.Arithmetic.Cuccaro.CuccaroOverlayCommute

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit

/-! ## Section 1. The reduce-per-window modular dlog loop.

  `dlogLoop1Reduced` is the `Tfam k := windowDlog D w1 k % (pj-1)` / `M := pj-1` instance of the
  SHARED `modGrayWindowedFoldTOf`.  It holds NO generic machinery of its own -- only the
  instantiation, exactly as `dlogLoop1` only instantiates `grayWindowedMulCircuitTOf`. -/

/-- The PRE-REDUCED discrete-log table family: window `k`'s dlog contribution, already reduced
    mod `pj-1` so every looked-up addend is `< pj-1` (a positive modulus).  Classical / free
    (evaluated on the table, not in the circuit). -/
def reducedDlogTable (D : Nat -> Nat) (w1 pj : Nat) : Nat -> Nat -> Nat :=
  fun k v => windowDlog D w1 k v % (pj - 1)

/-- **The reduce-per-window modular dlog loop.**  Per window: the SAME Gray-code lookup-add as
    `dlogLoop1` on the PRE-REDUCED table `reducedDlogTable`, THEN the per-window reduce gate
    `redGate` (a bounded conditional-subtract of the constant `pj-1`).  Keeps the accumulator
    `< pj-1` throughout.  The `Tfam := reducedDlogTable D w1 pj`, `M := pj-1`, `redGate` instance
    of the shared `modGrayWindowedFoldTOf`. -/
def dlogLoop1Reduced (A : Adder) (D : Nat -> Nat) (w1 Md pj numWin_dlog : Nat)
    (redGate : Gate) : Gate :=
  modGrayWindowedFoldTOf A w1 Md (reducedDlogTable D w1 pj) redGate numWin_dlog

/-! ## Section 2. VALUE: the reduced accumulator = (windowed dlog sum) % (pj-1).

  Instantiates the shared `<M` value theorem (`modGrayWindowedFoldTOf_value`) at `M := pj-1`,
  then collapses the reduce-per-window fold to one `% (pj-1)` of the flat sum via the shared
  `foldReducedSum_reducedTable_eq_sum_mod`.  The `<M` invariant threading is entirely in the
  shared layer; here we only supply the reduce contract and the pre-reduced-table addend bound. -/

/-- Each pre-reduced addend is `< pj-1` (a `% (pj-1)`), for a positive modulus `1 < pj`. -/
theorem reducedDlogTable_lt (D : Nat -> Nat) (w1 pj : Nat) (hpj : 1 < pj)
    (k v : Nat) : reducedDlogTable D w1 pj k v < pj - 1 :=
  Nat.mod_lt _ (by omega)

/-- **VALUE HEADLINE (deliverable 2, instantiated at M := pj-1).**  GIVEN the per-window reduce
    contract `hred` at modulus `pj-1` (the divmod-free bounded conditional-subtract obligation),
    running `dlogLoop1Reduced` on the encoded input leaves in the accumulator the REDUCED windowed
    dlog sum `(Sum_{k<numWin_dlog} windowDlog D w1 k (window_k e)) % (pj-1)` -- of width
    `len(pj-1)`, `< pj-1` by construction, with NO truncation hypothesis.  The `<M` invariant is
    threaded through EVERY window by the shared `modGrayStepInv_foldT`. -/
theorem dlogLoop1Reduced_value (A : Adder) (D : Nat -> Nat) (w1 Md pj numWin_dlog e : Nat)
    (redGate : Gate) (hw : 0 < w1) (hpj : 1 < pj) (hMdfit : pj - 1 <= 2 ^ Md)
    (hred : ModReduceContract A w1 Md numWin_dlog e (pj - 1) redGate)
    (hclean : A.ancClean (mulInputOf A w1 Md numWin_dlog e) Md (1 + 2 * w1)) :
    decodeAccOf A (Gate.applyNat (dlogLoop1Reduced A D w1 Md pj numWin_dlog redGate)
        (mulInputOf A w1 Md numWin_dlog e)) (1 + 2 * w1) Md
      = (Finset.sum (Finset.range numWin_dlog)
          (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1))) % (pj - 1) := by
  unfold dlogLoop1Reduced
  rw [modGrayWindowedFoldTOf_value A w1 Md (reducedDlogTable D w1 pj) redGate numWin_dlog e (pj - 1)
        hw (by omega) hMdfit
        (fun k _ => reducedDlogTable_lt D w1 pj hpj k _) hred hclean]
  -- Collapse the reduce-per-window fold to one % (pj-1) of the flat sum, then re-slice windows.
  unfold reducedDlogTable
  rw [foldReducedSum_reducedTable_eq_sum_mod w1 (pj - 1) (fun k => windowDlog D w1 k) e numWin_dlog]
  refine congrArg (fun s => s % (pj - 1)) ?_
  exact Finset.sum_congr rfl (fun k _ => by rw [window_eq_dlogSlice w1 e k])

/-! ## Section 3. Pseudo-residue reconstruction: the len(p) win.

  Fusing the reduced-accumulator VALUE with Milestone-2's `dlog_value_heart_windowed`.  The heart
  states `gp ^ ((sum) % (pj-1)) % pj = modexpProd g N (numWin*w1) e % pj` -- its exponent argument
  is EXACTLY `(sum) % (pj-1)`, which is what the reduced accumulator decodes to.  So the reduced
  accumulator feeds the heart DIRECTLY, with NO `S < 2^Md` truncation hypothesis (the UNREDUCED
  path's `hSfit`).  The exponentiation now reads `len(pj-1)` (the exponent is `< pj-1`). -/

/-- **RECONSTRUCTION HEADLINE (deliverable 3 core) -- the len(p) win.**  GIVEN the reduce contract
    `hred`, exponentiating the REDUCED accumulator of `dlogLoop1Reduced` by `gp` recovers the
    pseudo-residue `modexpProd g N (numWin_dlog*w1) e % pj`.  The exponent argument is the reduced
    accumulator `(sum) % (pj-1)`, of width `len(pj-1)` -- the len(p) reduction, granted because the
    `<M` value theorem `dlogLoop1Reduced_value` is proven (modulo the named `hred`).  Consumes
    Milestone-2's `dlog_value_heart_windowed`; NO truncation hypothesis. -/
theorem dlogLoop1Reduced_reconstructs_residue (A : Adder) (D : Nat -> Nat)
    (g N pj w1 Md numWin_dlog e gp : Nat) (redGate : Gate)
    (hw : 0 < w1) (hpj : Nat.Prime pj) (hMdfit : pj - 1 <= 2 ^ Md)
    (hgp : Nat.Coprime gp pj)
    (hD : forall k, k < numWin_dlog * w1 -> gp ^ (D k) % pj = Mconst g N k % pj)
    (hred : ModReduceContract A w1 Md numWin_dlog e (pj - 1) redGate)
    (hclean : A.ancClean (mulInputOf A w1 Md numWin_dlog e) Md (1 + 2 * w1)) :
    gp ^ (decodeAccOf A (Gate.applyNat (dlogLoop1Reduced A D w1 Md pj numWin_dlog redGate)
          (mulInputOf A w1 Md numWin_dlog e)) (1 + 2 * w1) Md) % pj
      = modexpProd g N (numWin_dlog * w1) e % pj := by
  rw [dlogLoop1Reduced_value A D w1 Md pj numWin_dlog e redGate hw hpj.one_lt hMdfit hred hclean]
  exact dlog_value_heart_windowed g N pj numWin_dlog w1 e gp D hpj hgp hD

/-! ## Section 4. RESOURCE: T-count on the SAME gate, reduction INCLUDED. -/

/-- **RESOURCE HEADLINE (deliverable 4) -- T-count of the reduce-per-window dlog loop.**  On the
    SAME `dlogLoop1Reduced` gate whose reduced-accumulator value is characterized above:
    `numWin_dlog` windows, EACH a Gray-code lookup-add (two `14*(2^w1 - 1)`-T reads + adder) PLUS
    the per-window reduce gate `redGate` -- the reduction charged HONESTLY (not free), via the
    shared `tcount_modGrayWindowedFoldTOf`.  Now the per-window adder / accumulator width is
    `Md = len(pj-1)` (the reduced accumulator stays `< pj-1`), NOT `len(UNREDUCED S)`. -/
theorem tcount_dlogLoop1Reduced (A : Adder) (D : Nat -> Nat) (w1 Md pj numWin_dlog : Nat)
    (redGate : Gate) :
    tcount (dlogLoop1Reduced A D w1 Md pj numWin_dlog redGate)
      = numWin_dlog * (2 * (14 * (2 ^ w1 - 1)) + tcount (A.circuit Md (1 + 2 * w1))
          + tcount redGate) := by
  unfold dlogLoop1Reduced
  rw [tcount_modGrayWindowedFoldTOf]

/-! ## Section 4b. The CONCRETE reduce gate + the M5a discharge STATUS (honest-partial).

  The abstract `redGate` / `hred : ModReduceContract` above is instantiated at the CONCRETE
  bounded conditional-subtract gate `cuccaroBoundedReduceGate` (shared arithmetic layer,
  `Arithmetic/Cuccaro/CuccaroBoundedReduce.lean`), composed BY REUSE from the verified
  `sqir_style_compareConst_candidate` (clean comparator) and `sqir_conditionalSubConstGate`
  (conditional subtract) -- NO new compare/subtract gate is written.  `dlogReduceGate` is the
  `M := pj-1`, `q_start := 1 + 2*w1`, `bits := Md` instance, with the reduce flag at an EXTERNAL
  qubit `flagPos` above the residue engine (`Md`-wide, so `flagPos` outside the adder workspace).

  ### What the concrete gate PROVES (the VALUE half of `ModReduceContract`)

  `dlogReduceGate_target_decode` -- on the clean single-flag block input, the reduce gate decodes
  the accumulator to `acc % (pj-1)`, the bounded (one-subtract, divmod-free) modular reduction, for
  any pre-reduce `acc < 2(pj-1)`.  This is EXACTLY the value-transformation `ModReduceContract`'s
  conclusion asks for on the augend register.

  ### Why `hred` is NOT discharged (the PROVEN flag obstruction)

  `ModReduceContract` demands the reduce gate re-establish the FULL `StepInv`, which includes frame
  cleanliness at every position OUTSIDE the adder block -- in particular the external reduce-flag
  qubit must return to `false`.  But `dlogReduceGate_flag_dirty` PROVES the flag ends at
  `decide ((pj-1) <= acc)`, DIRTY whenever `(pj-1) <= acc` (reachable at `s = t = pj-2`).  And
  `dlogReduce_flag_not_recoverable` PROVES this borrow flag is NOT a function of the reduced value
  `acc % (pj-1)` alone (`acc = 0` and `acc = pj-1` both reduce to `0` yet carry flags `false`/`true`),
  so NO rerun-comparator on the reduced register can uncompute it -- this is the exact-budget
  modular-reduction blocker (`CuccaroModReduce.lean`) made precise, NOT a proof gap.

  CONSEQUENCE: `hred` remains a genuine, UN-discharged hypothesis on the VALUE / RESIDUE theorems
  above; the len(p) wording stays CONDITIONAL (the M4.5/hrecon bar is NOT met for this concrete
  gate).  Cleaning the flag requires retaining extra information (the pre-reduce value / addend) --
  an external mechanism beyond a single bounded subtract on the reduced register alone. -/

/-- **The concrete per-window reduce gate** for the dlog residue engine: the bounded
    conditional-subtract of the constant `pj-1` at the accumulator workspace `q_start = 1 + 2*w1`,
    `Md`-wide, with the reduce flag at the external qubit `flagPos`.  REUSES
    `cuccaroBoundedReduceGate` (= clean compare ; conditional-sub ; rerun-compare) -- no new gate. -/
def dlogReduceGate (w1 Md pj flagPos : Nat) : Gate :=
  cuccaroBoundedReduceGate Md (1 + 2 * w1) (pj - 1) flagPos

/-- **VALUE (the closing half of `ModReduceContract`).**  On the clean single-flag block input, the
    concrete `dlogReduceGate` decodes the accumulator register to `acc % (pj-1)` -- the bounded
    (one-subtract, divmod-free) modular reduction -- for any pre-reduce `acc < 2(pj-1)`.  Reuses
    `cuccaroBoundedReduceGate_target_decode`. -/
theorem dlogReduceGate_target_decode (w1 Md pj acc flagPos : Nat)
    (hMd : 1 <= Md) (hpj : 1 < pj) (hMfit : pj - 1 <= 2 ^ Md)
    (hacc2 : acc < 2 * (pj - 1)) (haccp : acc < 2 ^ Md)
    (hflag_out : Or (flagPos < 1 + 2 * w1) (1 + 2 * w1 + 2 * Md + 1 <= flagPos)) :
    cuccaro_target_val Md (1 + 2 * w1)
        (Gate.applyNat (dlogReduceGate w1 Md pj flagPos)
          (update (cuccaro_input_F (1 + 2 * w1) false 0 acc) flagPos false))
      = acc % (pj - 1) := by
  unfold dlogReduceGate
  exact cuccaroBoundedReduceGate_target_decode Md (1 + 2 * w1) (pj - 1) acc flagPos hMd
    (by omega) hMfit hacc2 haccp hflag_out

/-- **FLAG OBSTRUCTION (why `hred` is NOT discharged).**  After the concrete `dlogReduceGate`, the
    external reduce-flag qubit reads `decide ((pj-1) <= acc)`, NOT its input value `false` -- dirty
    on the subtract branch (reachable), so the frame conjunct of `StepInv` is NOT re-established.
    Reuses `cuccaroBoundedReduceGate_flag_value`. -/
theorem dlogReduceGate_flag_dirty (w1 Md pj acc flagPos : Nat)
    (hMd : 1 <= Md) (hpj : 1 < pj) (hMfit : pj - 1 <= 2 ^ Md)
    (hacc2 : acc < 2 * (pj - 1)) (haccp : acc < 2 ^ Md)
    (hflag_out : Or (flagPos < 1 + 2 * w1) (1 + 2 * w1 + 2 * Md + 1 <= flagPos)) :
    Gate.applyNat (dlogReduceGate w1 Md pj flagPos)
        (update (cuccaro_input_F (1 + 2 * w1) false 0 acc) flagPos false) flagPos
      = decide (pj - 1 <= acc) := by
  unfold dlogReduceGate
  exact cuccaroBoundedReduceGate_flag_value Md (1 + 2 * w1) (pj - 1) acc flagPos hMd
    (by omega) hMfit hacc2 haccp hflag_out

/-- **The borrow flag is NOT a function of the reduced value** (the obstruction, made precise).
    `acc = 0` and `acc = pj-1` are both `< 2(pj-1)` and both reduce to `0`, yet carry DIFFERENT
    borrow flags -- so no gate reading only the reduced register can uncompute the reduce flag.
    Reuses `boundedReduce_flag_not_recoverable`. -/
theorem dlogReduce_flag_not_recoverable (pj : Nat) (hpj : 1 < pj) :
    And ((0 : Nat) % (pj - 1) = (pj - 1) % (pj - 1))
      (Ne (decide (pj - 1 <= (0 : Nat))) (decide (pj - 1 <= pj - 1))) :=
  boundedReduce_flag_not_recoverable (pj - 1) (by omega)

/-! ## Section 5. Axiom audit: every headline is #verify_clean (subset of
    {propext, Classical.choice, Quot.sound}). -/

#verify_clean reducedDlogTable_lt
#verify_clean dlogLoop1Reduced_value
#verify_clean dlogLoop1Reduced_reconstructs_residue
#verify_clean tcount_dlogLoop1Reduced
#verify_clean dlogReduceGate_target_decode
#verify_clean dlogReduceGate_flag_dirty
#verify_clean dlogReduce_flag_not_recoverable

/-! ## Section 6. Committed non-vacuity witness (re-checked every build).

  Concrete `numWin_dlog = 2`, `w1 = 2` (so the accumulator sees `numWin_dlog >= 2, w1 >= 2`),
  with a CONCRETE prime `pj = 7` (so `pj - 1 = 6` is concrete and the reduced accumulator lives
  at width `len(6) = 3 <= Md`), table `D = [1,4,0,0]`, generator `gp = 3` (primitive root mod 7),
  `g = 3`, `N = 5`, `e = 3` -- the SAME committed instance as Milestone 2 (`dlog_value_heart_windowed`
  witness).  The example forces the pseudo-residue reconstruction on the REDUCED accumulator value
  and pins it to the concrete value `5`, ruling out joint unsatisfiability of the reconstruction
  hypotheses (Prime, Coprime, the joint table contract) at `numWin_dlog = 2, w1 = 2`. -/

/-- `pj - 1 = 6` is concrete at the committed prime `pj = 7`. -/
example : (7 : Nat) - 1 = 6 := by decide

/-- The reduced accumulator value (windowed dlog sum reduced mod `pj-1 = 6`) at the committed
    instance decodes to the SAME reduced exponent Milestone 2 consumes, and exponentiating recovers
    the concrete pseudo-residue `5`.  (Pins the reduced-exponent -> pseudo-residue leg at
    `numWin_dlog = 2, w1 = 2`, concrete prime.) -/
example :
    (3 : Nat) ^ ((Finset.range 2).sum
        (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
          ((3 / 2 ^ (k * 2)) % 2 ^ 2)) % (7 - 1)) % 7
      = modexpProd 3 5 (2 * 2) 3 % 7 :=
  dlog_value_heart_windowed 3 5 7 2 2 3 3
    (fun j => if j = 0 then 1 else if j = 1 then 4 else 0)
    (by norm_num) (by decide) (by intro k hk; interval_cases k <;> decide)

/-- Both sides pin to the concrete value `5` (`= 12 % 7`). -/
example : modexpProd 3 5 (2 * 2) 3 % 7 = 5 := by decide

/-! ### Committed non-vacuity for the CONCRETE reduce gate (Section 4b).

  `w1 = 2`, `Md = 3`, `pj = 7` (so `pj - 1 = 6` concrete, `len(6) = 3 = Md`), reduce flag at the
  external qubit `flagPos = 12` (block is `[5, 12)`, so `12` is outside).  A pre-reduce accumulator
  `acc = 7 < 12 = 2(pj-1)` reduces to `7 % 6 = 1` (VALUE) while the borrow flag ends DIRTY
  `decide (6 <= 7) = true` (OBSTRUCTION) -- both on the SAME concrete gate, at `w1 >= 2`. -/

/-- The concrete reduce gate decodes the accumulator to `acc % (pj-1) = 7 % 6 = 1`. -/
example :
    cuccaro_target_val 3 (1 + 2 * 2)
        (Gate.applyNat (dlogReduceGate 2 3 7 12)
          (update (cuccaro_input_F (1 + 2 * 2) false 0 7) 12 false))
      = 1 :=
  dlogReduceGate_target_decode 2 3 7 7 12 (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inr (by decide))

/-- The SAME concrete reduce gate leaves the flag DIRTY `= decide (6 <= 7) = true` (not clean). -/
example :
    Gate.applyNat (dlogReduceGate 2 3 7 12)
        (update (cuccaro_input_F (1 + 2 * 2) false 0 7) 12 false) 12
      = true :=
  (dlogReduceGate_flag_dirty 2 3 7 7 12 (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inr (by decide))).trans (by decide)

end FormalRV.CFS
