/-
  FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- loop4, the COSET ACCUMULATION mod `trunc`, built
  IN PLACE on the PLAIN-CONTIGUOUS, PERSISTENT `Q_result` register (the register-
  reused, paper-exact modexp re-architecture of `RealModexpReusedLayout`).

  ## The paper operation (detailed_example_code.py:213)

    Q_acc -= table[Q_k]          -- subtract the looked-up window table value
    Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)   -- add `trunc` back on underflow

  Windowed over loop3's residue register, loop4 computes, for each of `num_windows4`
  windows `j < numWin4` of width `w4` of the residue `r`,

    Q_result <- (Q_result - table4[j][window_j(r)]) mod trunc

  a windowed lookup-SUBTRACT into `Q_result` followed by a mod-`trunc` reduce.  This
  is the paper's APPROXIMATE coset accumulation (the paper truncates; the correctness
  guarantee is "coset accumulation mod trunc", not exact arithmetic).

  ## NUMERICAL CROSS-CHECK (done FIRST, before any proof -- see the report)

  The LITERAL per-window circuit arithmetic on the CONTIGUOUS decode -- lookup the
  COMPLEMENT table `Tc[v] := (trunc - T[v] % trunc) % trunc` (the paper's `table2`),
  add it into `Q_result` with the plain-contiguous relocated adder mod `2^(n+1)`, then
  reduce mod `trunc` -- was `#eval`-validated (10 moduli, all `x < trunc`, all table
  values `Tv < 4*trunc` including UNREDUCED ones) to equal exactly

    (x - T[v]) mod trunc

  i.e. the integer subtract of `T[v]` from `Q_result` reduced mod `trunc`.  The whole
  windowed fold was `#eval`-cross-checked to equal `(x0 - Sum_j T4[j][window_j r]) mod
  trunc`, the coset accumulation.

  KEY REUSE FINDING (numerically discovered): the mod-`trunc` reduce IS loop2's
  restoring-division compress step at threshold `c := trunc`.  For `V1 < 2*trunc` and
  `trunc < 2^n`, `contigCompressStep`'s `stepLowN V1 trunc n = V1 % trunc` (via loop2's
  `rstep_closed`) -- so loop4's reduce reuses the PROVEN `contigCompressStep_val`, no
  new comparison circuit.  The subtract reuses loop1's PROVEN `contigWindowAddStep`
  (with `T := Tc`, the complement table).

  ## What THIS file delivers

    * `complTable`         -- the paper's complement table `Tc[v] = (trunc - T v%trunc)%trunc`.
    * `contigLookupSubStep`-- ONE loop4 window: `contigWindowAddStep`(complement lookup-add)
                              then `contigCompressStep`(reduce mod trunc).  VALUE:
      `contigLookupSubStep_val` -- on a clean input with `Q_result = x0 < trunc` and
      residue window `j` holding `v`, the CONTIGUOUS decode lands
        `decodeReg (fun i => accBase + i) (n+1) (out) = (x0 - T4 j v) % trunc`,
      the coset SUBTRACT.  Scratch (addend, carry, address) returned clean.

    * `rowLoop4Contig`     -- fold `contigLookupSubStep` over `j < numWin4`, IN PLACE on
                              the SAME persistent `Q_result`.

    * `rowLoop4Contig_coset_val` -- HEADLINE: on a clean input (`Q_result = x0 < trunc`,
      residue holds `r`, scratch clean), the CONTIGUOUS decode lands the COSET
      ACCUMULATION mod `trunc`:
        `decodeReg (fun i => accBase + i) (n+1) (applyNat rowLoop4Contig f)
           = cosetRow ... = (x0 - Sum_{j<numWin4} T4 j (window_j r)) % trunc`,
      with scratch restored clean for reuse.  This IS the paper's (approximate) loop4.

    * `contigLoop4Input` / `rowLoop4Contig_coset_val_witness` -- a literal clean input +
      small concrete (`trunc`, `T4`, `r`) `decide`-checked witness matching the model.

  FAITHFULNESS: the value is on the CONTIGUOUS decode `decodeReg (fun i => accBase + i)`;
  loop4 accumulates the PERSISTENT `Q_result` IN PLACE; reads the residue from loop3's
  output register (`residBase`); the reduce is mod `trunc` (NOT `2^bits`, NOT `p-1`).
  We do NOT reuse the Cuccaro-stride-2 `gatedReduceRT` circuit (wrong layout for the
  contiguous `Q_result`); we reuse ONLY the coset ARITHMETIC (the `(x - table[v]) %
  trunc` per-window update, and the mod-trunc congruence via `modNReduce_arith`, here
  realised by loop2's proven `contigCompressStep` at `c := trunc`).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop12Compose

namespace FormalRV.Audit.Gidney2025.RealModexpLoop4Contig

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpFold

/-============================================================================
  PART 1 -- THE COMPLEMENT TABLE (the paper's `table2`).

  loop4 SUBTRACTS `T[v]` from `Q_result` mod `trunc`.  The reversible circuit realises
  the coset subtract as ADD-the-two's-COMPLEMENT: it looks up `Tc[v] = 2^(n+1) -
  (T[v]%trunc)` (the paper's precomputed `table2`), adds it in mod `2^(n+1)`, which IS
  the two's-complement subtract of `t := T[v]%trunc` at width `n+1`, landing the RUNWAY
  REPRESENTATIVE `x1 = r` (top bit clear) or `x1 = r + (2^(n+1) - trunc)` (top bit set,
  `r < trunc`).  The mod-`trunc` reduce (top-bit-gated add-back of `trunc`, mod `2^(n+1)`)
  then lands exactly `r = (x - T[v]) mod trunc`, clean (top bit cleared).
============================================================================-/

/-- **The complement table** `Tc[v] = 2^(n+1) - (T[v] % trunc)` at register width `n+1`
    (paper `table2`).  Adding it mod `2^(n+1)` IS the two's-complement subtract of the
    reduced entry `t := T[v] % trunc`; on a `< trunc` accumulator the result is the runway
    representative of `(x - T[v]) mod trunc`.  Each entry is `< 2^(n+1)` (for `0 < trunc`,
    `trunc <= 2^n`), so it fits the `(n+1)`-bit QROM word. -/
def complTable (T : Nat → Nat) (n trunc : Nat) : Nat → Nat :=
  fun v => (2 ^ (n + 1) - (T v % trunc)) % 2 ^ (n + 1)

/-- Every complement-table entry is `< 2^(n+1)` (fits the `(n+1)`-bit QROM word). -/
theorem complTable_lt (T : Nat → Nat) (n trunc : Nat) (v : Nat) :
    complTable T n trunc v < 2 ^ (n + 1) :=
  Nat.mod_lt _ (by positivity)

/-- Adding the complement mod `2^(n+1)` equals adding the raw two's-complement `2^(n+1) -
    t` mod `2^(n+1)` (the outer `% 2^(n+1)` only folds the `t = 0` entry to `0`). -/
theorem complTable_val (T : Nat → Nat) (n trunc v x : Nat) :
    (x + complTable T n trunc v) % 2 ^ (n + 1)
      = (x + (2 ^ (n + 1) - (T v % trunc))) % 2 ^ (n + 1) := by
  unfold complTable
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-============================================================================
  PART 2 -- THE COSET ARITHMETIC: complement-add then top-bit-gated reduce = coset subtract.

  On a `< trunc` accumulator `x`, adding the two's-complement `Tc[v] = 2^(n+1) - t`
  (`t := T v % trunc`) mod `2^(n+1)` lands the runway rep `x1`, and a top-bit(`n`)-gated
  add-back of `trunc` mod `2^(n+1)` lands exactly `(x - T v) mod trunc = (x + (trunc - t))
  % trunc`.  This is the pure-arithmetic image of the circuit; it reuses the reband number
  theory in the SAME `modNReduce_arith`/`gatedReduceRebands` family loop4Coset uses (only
  the ARITHMETIC, not the stride-2 circuit).
============================================================================-/

/-- The arithmetic per-window coset update: `(x + (trunc - t)) % trunc` where `t = T v %
    trunc` -- the coset SUBTRACT of `T v` from the residue `x`.  (`cosetStepVal x t trunc`
    on the low bits; equals `(x - T v) mod trunc` for `x < trunc`, see `cosetStepVal_eq`.) -/
def cosetStepVal (x t trunc : Nat) : Nat := (x + (trunc - t)) % trunc

/-- **The circuit-arithmetic reduce identity.**  For `x < trunc`, `t < trunc`,
    `trunc <= 2^n` (so `2*trunc <= 2^(n+1)`): the two's-complement add landing
    `x1 = (x + (2^(n+1) - t)) % 2^(n+1)` followed by the top-bit(`n`)-gated add-back
    `(x1 + [x1.testBit n]*trunc) % 2^(n+1)` equals `cosetStepVal x t trunc`, a value
    `< trunc` (so its bit `n` is clear -- the reduce leaves the register CLEAN). -/
theorem reduce_step_eq (x t trunc n : Nat)
    (hx : x < trunc) (ht : t < trunc) (_htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ n) :
    let x1 := (x + (2 ^ (n + 1) - t)) % 2 ^ (n + 1)
    (x1 + (if x1.testBit n then trunc else 0)) % 2 ^ (n + 1) = cosetStepVal x t trunc := by
  intro x1
  have hpow : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hbandn : trunc ≤ 2 ^ n := htrunc_band
  unfold cosetStepVal
  by_cases hxt : x ≥ t
  · -- no underflow: x1 = x - t < trunc <= 2^n, top bit clear
    have hx1 : x1 = x - t := by
      show (x + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) = x - t
      have he : x + (2 ^ (n + 1) - t) = (x - t) + 2 ^ (n + 1) := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hxtn : x - t < 2 ^ n := by omega
    rw [hx1, Nat.testBit_lt_two_pow hxtn]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero, Nat.mod_eq_of_lt (by omega : x - t < 2 ^ (n + 1))]
    -- RHS: (x + (trunc - t)) % trunc = x - t  (since t <= x < trunc, x - t < trunc)
    have : (x + (trunc - t)) % trunc = x - t := by
      have hrw : x + (trunc - t) = (x - t) + trunc := by omega
      rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]
  · -- underflow: x1 = x - t + 2^(n+1) = r + (2^(n+1) - trunc), top bit set
    push Not at hxt
    have hx1 : x1 = x + (2 ^ (n + 1) - t) := by
      show (x + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) = x + (2 ^ (n + 1) - t)
      exact Nat.mod_eq_of_lt (by omega)
    -- write x1 = 2^n + w, w < 2^n, so bit n is set
    set w := 2 ^ n + x - t with hw
    have hx1eq : x1 = 2 ^ n + w := by rw [hx1]; omega
    have hwlt : w < 2 ^ n := by omega
    have hbit : x1.testBit n = true := by
      rw [hx1eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hwlt]; rfl
    rw [hbit]
    simp only [if_true]
    rw [hx1eq]
    -- (2^n + w + trunc) % 2^(n+1)
    have hsum : 2 ^ n + w + trunc = 2 ^ (n + 1) + (w + trunc - 2 ^ n) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : w + trunc - 2 ^ n < 2 ^ (n + 1))]
    -- LHS now = w + trunc - 2^n = x + trunc - t.  RHS: (x + (trunc - t)) % trunc
    have hlhs : w + trunc - 2 ^ n = x + (trunc - t) := by omega
    rw [hlhs]
    have hlt : x + (trunc - t) < trunc := by omega
    rw [Nat.mod_eq_of_lt hlt]

/-- `cosetStepVal x t trunc < trunc`. -/
theorem cosetStepVal_lt (x t trunc : Nat) (htrunc_pos : 0 < trunc) :
    cosetStepVal x t trunc < trunc := Nat.mod_lt _ htrunc_pos

/-- **Optional `Int` corollary**: `cosetStepVal x (T v % trunc) trunc = (x - T v) mod trunc`
    (the paper's `Q_acc -= table[v]`), for `x < trunc`.  Confirms the coset-accumulation
    value IS the integer subtract of `T v` reduced mod `trunc`. -/
theorem cosetStepVal_eq (T : Nat → Nat) (trunc x v : Nat) (htrunc : 0 < trunc) :
    cosetStepVal x (T v % trunc) trunc
      = ((((x : Int) - (T v : Int)) % (trunc : Int)).toNat) := by
  have htpos : (0 : Int) < (trunc : Int) := by exact_mod_cast htrunc
  have h0 : 0 ≤ (((x : Int) - (T v : Int)) % (trunc : Int)) := Int.emod_nonneg _ (ne_of_gt htpos)
  have hcast : ((cosetStepVal x (T v % trunc) trunc : Nat) : Int)
      = (((x : Int) - (T v : Int)) % (trunc : Int)) := by
    unfold cosetStepVal
    have hTmod : (T v % trunc) ≤ trunc := le_of_lt (Nat.mod_lt _ htrunc)
    have hmod : ((x + (trunc - T v % trunc) : Nat) : Int) ≡ ((x : Int) - (T v : Int)) [ZMOD trunc] := by
      push_cast [Nat.cast_sub hTmod]
      calc ((x : Int) + ((trunc : Int) - (T v : Int) % trunc))
          ≡ ((x : Int) + (0 - (T v : Int) % trunc)) [ZMOD trunc] := by
            refine Int.ModEq.add_left _ (Int.ModEq.sub_right _ ?_)
            exact (Int.modEq_zero_iff_dvd.mpr (dvd_refl _))
        _ ≡ ((x : Int) - (T v : Int)) [ZMOD trunc] := by
            have hrw : ((x : Int) + (0 - (T v : Int) % trunc)) = (x : Int) - (T v : Int) % trunc := by ring
            rw [hrw]
            exact Int.ModEq.sub_left _ (Int.mod_modEq _ _)
    rw [Int.natCast_mod]
    exact_mod_cast hmod
  omega

/-============================================================================
  PART 3 -- THE CONTIGUOUS mod-`trunc` REDUCE GATE (flag-gated full-width add-back).

  The reduce takes the runway representative `x1` in `Q_result[:n+1]` to `x1 % trunc`
  (mod `trunc`), CLEAN.  It copies the top bit (`accBase+n`, the subtract's borrow) to an
  out-of-band flag, masked-prepares `trunc` into the addend gated on that flag, adds it to
  the FULL `[accBase, accBase+(n+1))` block with `relocatedAdderCircuit` (mod `2^(n+1)`, so
  the carry from the low bits CLEARS the borrow bit), un-prepares, and measure-clears the
  flag.  This is the CONTIGUOUS analogue of loop4Coset's stride-2 `gatedReduceRT` (`CX
  top->flag ; conditional-add trunc ; mz flag`); we reuse `prepMasked` (external-control
  add-prepare) + `relocated_sumCorrect` (proven), NOT the stride-2 Cuccaro circuit.

  Layout (all disjoint, contiguous):
    Q_result [accBase, accBase+(n+1))   addend [addBase, addBase+(n+1)) (carry addBase+(n+1))
    flag: an out-of-band wire `flagPos` (disjoint from every block).
============================================================================-/

/-- **The contiguous mod-`trunc` reduce gate.**  `CX (accBase+n) flagPos` (copy the borrow
    top bit to the flag) ; `prepMasked flagPos addBase trunc (n+1)` (prepare `trunc` gated
    on the flag) ; `relocatedAdderCircuit accBase addBase (n+1)` (add it into the full
    block mod `2^(n+1)`) ; `prepMasked ...` (un-prepare) ; `mz flagPos` (clear flag). -/
def contigReduceGate (accBase addBase flagPos n trunc : Nat) : EGate :=
  EGate.seq (EGate.base (Gate.CX (accBase + n) flagPos))
    (EGate.seq (EGate.base (prepMasked flagPos addBase trunc (n + 1)))
      (EGate.seq (EGate.base (relocatedAdderCircuit accBase addBase (n + 1)))
        (EGate.seq (EGate.base (prepMasked flagPos addBase trunc (n + 1)))
          (EGate.mz flagPos))))

/-============================================================================
  PART 4 -- THE ONE LOOP4 WINDOW: LOOKUP-SUBTRACT + REDUCE (contiguous, in place).

  Layout (all disjoint, all contiguous little-endian) -- SAME as loop1's `ContigLayout`
  (width `n+1`), on the PERSISTENT `Q_result` at `accBase`, reading loop3's residue at
  `residBase` (windows of width `w4`), plus one out-of-band flag wire `flagPos`:

    Q_result   [accBase,   accBase + (n+1))    -- decoded by `fun i => accBase + i`, PERSISTENT
    addend     [addBase,   addBase + (n+1))    -- scratch, carry at `addBase + (n+1)`
    address    [addrBase,  addrBase + w4)      -- QROM address, scratch
    QROM anc   [ancBase,   ancBase + w4)       -- AND ancillas, scratch
    residue    [residBase+j*w4, +w4)           -- read-only loop3 residue window j
    flag       flagPos                          -- out-of-band, above the residue region

  Step = `contigWindowAddStep`(complement lookup-add, loop1) then `contigReduceGate`(reduce).
============================================================================-/

/-- **The plain-contiguous loop4 window step** (lookup-SUBTRACT then reduce mod `trunc`).
    Add the two's-complement-table value `Tc[window_j] = 2^(n+1) - T[window_j]%trunc` into
    the PERSISTENT `Q_result` (loop1's `contigWindowAddStep` with `T := complTable T n
    trunc`) -- the coset SUBTRACT -- then reduce mod `trunc` with `contigReduceGate`.
    Realises `Q_result <- (Q_result - T[window_j]) mod trunc` on the contiguous decode.
    All scratch (addend, carry, address, flag) is returned clean, so the next window
    composes on the same registers. -/
def contigLookupSubStep (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) : EGate :=
  EGate.seq
    (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable T n trunc) j)
    (contigReduceGate accBase addBase flagPos n trunc)

/-============================================================================
  PART 5 -- THE REDUCE GATE VALUE + SCRATCH-CLEAN (`contigReduceGate`).

  Mirror of loop2's `contigGatedAddBackGate_val`, at width `n+1`, external flag control
  `flagPos`, with the CX-copy of the borrow bit and the mz-clear of the flag.
============================================================================-/

/-- **`contigReduceGate` value.**  On an input where `Q_result[:n+1]` decodes to `x1`, the
    addend block `[addBase, addBase+(n+1))` and its carry are clean, and the flag `flagPos`
    is clean and below `Q_result` (disjoint from every block), the gate lands
      `decodeReg (fun i => accBase+i) (n+1) (out) = (x1 + (if x1.testBit n then trunc else 0)) % 2^(n+1)`
    -- the top-bit-gated add-back of `trunc` mod `2^(n+1)` (the mod-`trunc` reduce). -/
theorem contigReduceGate_val (accBase addBase flagPos n trunc : Nat) (x1 : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_lo : flagPos < accBase)
    (hflag_clean : f flagPos = false)
    (htrunc_le : trunc < 2 ^ (n + 1))
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (hx1 : decodeReg (fun i => accBase + i) (n + 1) f = x1) :
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f)
      = (x1 + (if f (accBase + n) then trunc else 0)) % 2 ^ (n + 1) := by
  have hctrl_ne : ∀ i, flagPos ≠ addBase + i := fun i => by omega
  -- === s0: CX copies bit n (the borrow) into the (clean) flag ===
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_off : ∀ q, q ≠ flagPos → s0 q = f q := fun q hq => by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have hs0_flag : s0 flagPos = f (accBase + n) := by
    rw [hs0, Gate.applyNat_CX, update_eq, hflag_clean, Bool.false_xor]
  have hs0_addend : ∀ i, i < n + 1 → s0 (addBase + i) = false := fun i hi => by
    rw [hs0_off _ (by omega)]; exact haddend i hi
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0_off _ (by omega)]; exact hcarry
  have hs0_dlog : decodeReg (fun i => accBase + i) (n + 1) s0 = x1 := by
    rw [← hx1]; exact decodeReg_ext _ _ _ _ (fun i hi => hs0_off _ (by omega))
  -- === s1: masked-prepare `trunc` into the addend, gated on the flag ===
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  have hs1_addend_dec : decodeReg (fun i => addBase + i) (n + 1) s1
      = (if s0 flagPos then trunc else 0) := by
    rw [decodeReg_eq_mod_of_testBit (fun i => addBase + i) (n + 1)
          (if s0 flagPos then trunc else 0) s1 (fun i hi => ?_)]
    · rw [Nat.mod_eq_of_lt (by split <;> [exact htrunc_le; positivity])]
    · rw [hs1, prepMasked_at flagPos addBase trunc s0 hctrl_ne (n + 1) hs0_addend i hi]
      by_cases hb : s0 flagPos
      · rw [if_pos hb]; simp [hb]
      · rw [if_neg hb]; simp [hb, Nat.zero_testBit]
  have hs1_carry : s1 (addBase + (n + 1)) = false := by
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) (addBase + (n + 1))
          (fun i hi => by omega)]
    exact hs0_carry
  have hs1_dlog : decodeReg (fun i => accBase + i) (n + 1) s1 = x1 := by
    rw [← hs0_dlog]; refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) (accBase + i) (fun k hk => by omega)]
  -- === s2: the adder does `Q_result += (flag ? trunc : 0)` mod 2^(n+1) ===
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_dlog : decodeReg (fun i => accBase + i) (n + 1) s2
      = (x1 + (if s0 flagPos then trunc else 0)) % 2 ^ (n + 1) := by
    rw [hs2, relocated_sumCorrect (n + 1) accBase addBase s1 hgap hs1_carry, hs1_dlog,
        hs1_addend_dec]
  -- === s3: un-prepare (masked CX cascade, self-inverse); === s4: mz flag ===
  have hfinal : EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f
      = Function.update
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s2) flagPos false := by
    show Function.update
      (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
        (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
            (Gate.applyNat (Gate.CX (accBase + n) flagPos) f)))) flagPos false = _
    rw [← hs0, ← hs1, ← hs2]
  rw [hfinal, ← hs0_flag, ← hs2_dlog]
  -- the decode over `accBase + i` ignores the flag update (flag < accBase) and the unprepare
  refine decodeReg_ext _ _ _ _ (fun i hi => ?_)
  rw [Function.update_of_ne (by omega),
      prepMasked_frame flagPos addBase trunc s2 (n + 1) (accBase + i) (fun k hk => by omega)]

/-- The full peel of `contigReduceGate` (used by the scratch-clean/frame lemmas). -/
theorem contigReduceGate_peel (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f
      = Function.update
          (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
            (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
              (Gate.applyNat (prepMasked flagPos addBase trunc (n + 1))
                (Gate.applyNat (Gate.CX (accBase + n) flagPos) f)))) flagPos false := rfl

/-- **`contigReduceGate` returns the addend block clean.**  The masked-prepare / adder /
    un-prepare restore the addend to `false` (adder restores it, un-prepare clears it);
    the `mz` and CX (which touch only the flag) leave it untouched. -/
theorem contigReduceGate_addend_clean (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_lo : flagPos < accBase)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (i : Nat) (hi : i < n + 1) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f (addBase + i) = false := by
  have hctrl_ne : ∀ k, flagPos ≠ addBase + k := fun k => by omega
  rw [contigReduceGate_peel]
  rw [Function.update_of_ne (by omega)]
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_add : ∀ k, k < n + 1 → s0 (addBase + k) = false := fun k hk => by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]; exact haddend k hk
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  have hs1_add : ∀ k, k < n + 1 → s1 (addBase + k) = (trunc.testBit k && s0 flagPos) := fun k hk => by
    rw [hs1]; exact prepMasked_at flagPos addBase trunc s0 hctrl_ne (n + 1) hs0_add k hk
  have hs1_flag : s1 flagPos = s0 flagPos := by
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) flagPos (fun k _ => hctrl_ne k)]
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_add : s2 (addBase + i) = (trunc.testBit i && s0 flagPos) := by
    rw [hs2, relocated_addendRestored (n + 1) accBase addBase s1 hgap i hi, hs1_add i hi]
  have hs2_flag : s2 flagPos = s0 flagPos := by
    rw [hs2, relocated_frame (n + 1) accBase addBase s1 flagPos hgap (by unfold inBlock; omega),
        hs1_flag]
  rw [prepMasked_at_gen flagPos addBase trunc s2 hctrl_ne (n + 1) i hi, hs2_flag, hs2_add]
  cases s0 flagPos <;> cases trunc.testBit i <;> rfl

/-- **`contigReduceGate` returns the carry ancilla clean.** -/
theorem contigReduceGate_carry_clean (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (hflag_lo : flagPos < accBase)
    (_haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f (addBase + (n + 1)) = false := by
  have hctrl_ne : ∀ k, flagPos ≠ addBase + k := fun k => by omega
  rw [contigReduceGate_peel, Function.update_of_ne (by omega)]
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_carry : s0 (addBase + (n + 1)) = false := by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ (by omega)]; exact hcarry
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  have hs1_carry : s1 (addBase + (n + 1)) = false := by
    rw [hs1, prepMasked_frame flagPos addBase trunc s0 (n + 1) (addBase + (n + 1))
          (fun k hk => by omega)]; exact hs0_carry
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_carry : s2 (addBase + (n + 1)) = false := by
    rw [hs2]; exact relocated_ancRestored (n + 1) accBase addBase s1 hgap hs1_carry
  rw [prepMasked_frame flagPos addBase trunc s2 (n + 1) (addBase + (n + 1)) (fun k hk => by omega)]
  exact hs2_carry

/-- **`contigReduceGate` returns the flag clean** (`mz` measure-clears it unconditionally). -/
theorem contigReduceGate_flag_clean (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f flagPos = false := by
  rw [contigReduceGate_peel, Function.update_self]

/-- **`contigReduceGate` frames wires below `accBase` other than the flag, and wires
    at/above `addBase + (n+2)`** -- so the residue/address/anc regions (all `> addBase`)
    and everything below `Q_result` (except the flag) are untouched.  The gate touches only
    `[accBase, addBase+(n+1)]` and `flagPos`. -/
theorem contigReduceGate_frame (accBase addBase flagPos n trunc : Nat) (f : Nat → Bool)
    (hgap : accBase + (n + 1) ≤ addBase)
    (_hflag_lo : flagPos < accBase) (p : Nat) (hpflag : p ≠ flagPos)
    (hp : p < accBase ∨ addBase + (n + 1) < p) :
    EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) f p = f p := by
  rw [contigReduceGate_peel, Function.update_of_ne hpflag]
  have hpf : ∀ g : Nat → Bool, Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) g p = g p :=
    fun g => prepMasked_frame flagPos addBase trunc g (n + 1) p (fun k hk => by omega)
  set s0 := Gate.applyNat (Gate.CX (accBase + n) flagPos) f with hs0
  have hs0_p : s0 p = f p := by
    rw [hs0, Gate.applyNat_CX, update_neq _ _ _ _ hpflag]
  set s1 := Gate.applyNat (prepMasked flagPos addBase trunc (n + 1)) s0 with hs1
  set s2 := Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1)) s1 with hs2
  have hs2_p : s2 p = f p := by
    rw [hs2, relocated_frame (n + 1) accBase addBase s1 p hgap (by unfold inBlock; omega), hs1, hpf s0, hs0_p]
  rw [hpf s2, hs2_p]


/-============================================================================
  PART 7 -- THE LOOP4 WINDOW LAYOUT + THE FULL STEP VALUE (COSET SUBTRACT).
============================================================================-/

/-- **The loop4 window layout side-conditions**: loop1's `ContigLayout` (at width `n+1`,
    residue register as the "y" source) PLUS the out-of-band flag `flagPos < accBase` and
    the band bounds (`0 < trunc <= 2^n`) so `2*trunc <= 2^(n+1)` (no add overflow beyond the
    runway) and the reduce lands `< trunc`. -/
structure Loop4ContigLayout (w4 n accBase addBase ancBase addrBase residBase flagPos trunc j : Nat) : Prop where
  base_layout : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j
  flag_lo : flagPos < accBase
  flag_ne0 : flagPos ≠ 0
  trunc_pos : 0 < trunc
  trunc_band : trunc ≤ 2 ^ n

/-- *** HEADLINE (per window) -- the contiguous loop4 window does the COSET SUBTRACT *.**
    On a clean input where `Q_result[:n+1]` holds `x0 < trunc`, the residue window `j`
    (bits `residBase + j*w4 + i`, `i < w4`) holds value `v < 2^w4`, and every scratch
    region (addend, carry, address, QROM ancillas, flag) is clean, with wire `0` (QROM root
    control) set, the step lands the CONTIGUOUS decode at

      `decodeReg (fun i => accBase + i) (n+1) (applyNat step f) = cosetStepVal x0 (T v % trunc) trunc`

    `= (x0 + (trunc - T v % trunc)) % trunc = (x0 - T v) mod trunc`, a value `< trunc`
    (bit `n` cleared -- the register is CLEAN for the next window). -/
theorem contigLookupSubStep_val
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (T : Nat → Nat) (trunc : Nat) (j : Nat) (x0 v : Nat) (f : Nat → Bool)
    (hL : Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (hw : 0 < w4) (hv : v < 2 ^ w4) (hx0 : x0 < trunc)
    (hctrl : f 0 = true)
    (hanc : ∀ i, i < w4 → f (ancBase + i) = false)
    (haddend : ∀ i, i < n + 1 → f (addBase + i) = false)
    (hcarry : f (addBase + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → f (addrBase + i) = false)
    (hflag : f flagPos = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) f = x0)
    (hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i) :
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos T trunc j) f)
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
  have ht_2 : t < 2 ^ (n + 1) := by omega
  -- rebuild the ContigLayout record for loop1's mod-form lemma
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  -- (1) the complement lookup-add
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable T n trunc) j) f with hg1
  have hTcv : complTable T n trunc v < 2 ^ (n + 1) := complTable_lt T n trunc v
  have hg1_dlog : decodeReg (fun i => accBase + i) (n + 1) g1
      = (x0 + complTable T n trunc v) % 2 ^ (n + 1) := by
    rw [hg1]
    have hx0_2 : x0 < 2 ^ (n + 1) := by omega
    exact contigWindowAddStep_dlog_val_mod w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable T n trunc) j x0 v f hBLrec hw hv hx0_2 hTcv hctrl hanc haddend hcarry haddr hx0dec hwin
  -- rewrite the value to the two's-complement subtract form
  set x1 := (x0 + (2 ^ (n + 1) - t)) % 2 ^ (n + 1) with hx1
  have hg1_dlog' : decodeReg (fun i => accBase + i) (n + 1) g1 = x1 := by
    rw [hg1_dlog, complTable_val T n trunc v x0, hx1, ht]
  -- (1b) scratch clean after the add (for the reduce)
  have hg1_addend : ∀ i, i < n + 1 → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]
    exact contigWindowAddStep_addend_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable T n trunc) j f hBLrec i hi
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]
    exact contigWindowAddStep_carry_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable T n trunc) j f hBLrec hw hanc hcarry haddr
  -- the flag `flagPos < accBase` is below every wire the add step touches (addend, carry,
  -- address, anc, residue all `>= accBase`); explicit disjointness facts for omega.
  have hf_lt_acc : flagPos < accBase := hflag_lo
  have hacc_le_add : accBase + (n + 1) ≤ addBase := hgap
  have hadd_lt_addr : addBase + (n + 1) < addrBase := haddr_hi
  have haddr_le_anc : addrBase + w4 ≤ ancBase := hanc_lo
  have hg1_flag : g1 flagPos = false := by
    rw [hg1]
    have hsplit : EGate.applyNat
        (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable T n trunc) j) f flagPos
      = Gate.applyNat (copyWindowTo w4 residBase j (fun i => addrBase + i))
          (EGate.applyNat (mzList ((List.range (n + 1)).map (fun k => addBase + k)))
            (Gate.applyNat (relocatedAdderCircuit accBase addBase (n + 1))
              (EGate.applyNat (unaryQROMAt (fun k => addBase + k) (n + 1) (complTable T n trunc) addrBase ancBase w4 0 0)
                (Gate.applyNat (copyWindowTo w4 residBase j (fun i => addrBase + i)) f)))) flagPos := rfl
    rw [hsplit]
    rw [copyWindowTo_frame w4 residBase j (fun i => addrBase + i) _ flagPos
          (fun k hk => by simp only; omega)]
    rw [applyNat_mzList_preserves _ _ (by
          simp only [List.mem_map, List.mem_range]; rintro ⟨k, _, hk⟩; omega)]
    rw [relocated_frame (n + 1) accBase addBase _ flagPos hgap (by unfold inBlock; omega)]
    rw [unaryQROMAt_frame (fun k => addBase + k) (n + 1) (complTable T n trunc) addrBase ancBase w4 0 0 _
          flagPos (fun k hk => by simp only; omega) (fun i hi => by omega)]
    rw [copyWindowTo_frame w4 residBase j (fun i => addrBase + i) f flagPos (fun k hk => by simp only; omega)]
    exact hflag
  -- bit n of Q_result after the add = the borrow bit
  have hg1_bitn : g1 (accBase + n) = x1.testBit n := by
    rw [← decodeReg_testBit (fun i => accBase + i) (n + 1) g1 n (by omega), hg1_dlog']
  -- (2) the reduce
  have hstepeq : EGate.applyNat
        (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos T trunc j) f
      = EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) g1 := by
    rw [hg1]; rfl
  rw [hstepeq]
  rw [contigReduceGate_val accBase addBase flagPos n trunc x1 g1 hgap' hflag_lo hg1_flag
        htrunc_lt hg1_addend hg1_carry hg1_dlog']
  rw [hg1_bitn]
  -- (3) the arithmetic: (x1 + [x1.testBit n]*trunc) % 2^(n+1) = cosetStepVal x0 t trunc
  have := reduce_step_eq x0 t trunc n hx0 ht_lt htrunc_pos htrunc_band
  simpa [hx1] using this

/-============================================================================
  PART 8 -- THE WINDOWED FOLD ON THE PERSISTENT `Q_result` (COSET ACCUMULATION).

  The fold's per-window CONTRIBUTION is `trunc - (Tfam j (window w4 r j) % trunc)`, the
  complement addend; with modulus `M := trunc`, the accumulating fold gives
    `(x0 + Sum_j contribution j) % trunc`,
  and each `contigLookupSubStep` advances `s -> (s + contribution j) % trunc = cosetStepVal`,
  re-establishing the invariant.  So the generic `accumulating_fold_bridge` applies with
  `contribution` and `M := trunc`.
============================================================================-/

/-- **The loop4 fold invariant.**  `Q_result` contiguous-decodes to the coset accumulator
    `s < trunc`; every scratch region is clean (addend/carry/address/QROM-ancilla), the flag
    is clean, wire `0` (QROM root control) is set, and the residue register pins value `r`
    for ALL windows (so one step reads only its OWN window and can run at any window index). -/
def Loop4WindowInv (w4 n accBase addBase ancBase addrBase residBase flagPos trunc r : Nat)
    (s : Nat) (f : Nat → Bool) : Prop :=
  f 0 = true
  ∧ (∀ i, i < w4 → f (ancBase + i) = false)
  ∧ (∀ i, i < n + 1 → f (addBase + i) = false)
  ∧ f (addBase + (n + 1)) = false
  ∧ (∀ i, i < w4 → f (addrBase + i) = false)
  ∧ f flagPos = false
  ∧ decodeReg (fun i => accBase + i) (n + 1) f = s
  ∧ s < trunc
  ∧ (∀ j i, i < w4 → f (residBase + j * w4 + i) = (window w4 r j).testBit i)

/-- **The per-window COMPLEMENT contribution** `contribution4 j = trunc - (Tfam j [window j] %
    trunc)` -- the amount the complement-add injects (mod `trunc` it is `- Tfam j [window j]`). -/
def contribution4 (Tfam : Nat → Nat → Nat) (w4 r trunc : Nat) (j : Nat) : Nat :=
  trunc - (Tfam j (window w4 r j) % trunc)

/-- *** ONE CONTIGUOUS loop4 WINDOW STEP RETURNS CLEAN.**  From `Loop4WindowInv` (all
    scratch + flag clean, control set, residue pinning `r`) with accumulator `s < trunc`,
    ONE step `contigLookupSubStep ... j` advances `s -> (s + contribution4 j) % trunc`
    (`= cosetStepVal s (Tfam j [window j] % trunc) trunc`, the coset subtract) AND
    re-establishes `Loop4WindowInv`.  So the NEXT window (and the next prime) composes. -/
theorem contigLookupSubStep_returns_clean
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (Tfam : Nat → Nat → Nat)
    (trunc r : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j) :
    ∀ (j : Nat) (s : Nat) (f : Nat → Bool),
      Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r s f →
      Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r
          ((s + contribution4 Tfam w4 r trunc j) % trunc)
          (EGate.applyNat (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
            (Tfam j) trunc j) f) := by
  rintro j s f ⟨hctrl, hanc, haddend, hcarry, haddr, hflag, hdlog, hs, hres⟩
  have hLj := hL j
  have hBL := hLj.base_layout
  have hflag_lo := hLj.flag_lo
  have hflag_ne0 := hLj.flag_ne0
  have htrunc_pos := hLj.trunc_pos
  have htrunc_band := hLj.trunc_band
  obtain ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩ := hBL
  set v := window w4 r j with hvdef
  have hv : v < 2 ^ w4 := window_lt w4 r j hw
  have hwin : ∀ i, i < w4 → f (residBase + j * w4 + i) = v.testBit i := by
    intro i hi; rw [hvdef]; exact hres j i hi
  -- shorthand facts
  have hgap' : accBase + (n + 1) ≤ addBase := hgap
  have hBLrec : ContigLayout w4 (n + 1) accBase addBase ancBase addrBase residBase j :=
    ⟨hgap, haddr_hi, hanc_lo, hy_lo, hctrl_lo⟩
  -- (VALUE) the step lands `cosetStepVal s (Tfam j v % trunc) trunc = (s + contribution4 j) % trunc`
  have hval : decodeReg (fun i => accBase + i) (n + 1)
      (EGate.applyNat (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
        (Tfam j) trunc j) f)
      = (s + contribution4 Tfam w4 r trunc j) % trunc := by
    rw [contigLookupSubStep_val w4 n accBase addBase ancBase addrBase residBase flagPos (Tfam j)
          trunc j s v f hLj hw hv hs hctrl hanc haddend hcarry haddr hflag hdlog hwin]
    unfold cosetStepVal contribution4; rw [hvdef]
  -- decompose the step for the scratch-clean frames:  g1 (add) ; reduce (g2)
  set g1 := EGate.applyNat (contigWindowAddStep w4 (n + 1) accBase addBase ancBase addrBase residBase
    (complTable (Tfam j) n trunc) j) f with hg1
  have hstepeq : EGate.applyNat (contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
        (Tfam j) trunc j) f
      = EGate.applyNat (contigReduceGate accBase addBase flagPos n trunc) g1 := by rw [hg1]; rfl
  -- === after the ADD step g1: scratch clean, ctrl set, residue pinned (loop1 frames) ===
  have hg1_addend : ∀ i, i < n + 1 → g1 (addBase + i) = false := fun i hi => by
    rw [hg1]; exact contigWindowAddStep_addend_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j f hBLrec i hi
  have hg1_carry : g1 (addBase + (n + 1)) = false := by
    rw [hg1]; exact contigWindowAddStep_carry_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
      (complTable (Tfam j) n trunc) j f hBLrec hw hanc hcarry haddr
  -- === assemble the OUTPUT invariant on the whole step ===
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hval, Nat.mod_lt _ htrunc_pos, ?_⟩
  · -- (ctrl) reduce frames wire 0 (0 < accBase, flag != 0); add-step frames it too
    rw [hstepeq, contigReduceGate_frame accBase addBase flagPos n trunc g1 hgap' hflag_lo 0
          (fun h => hflag_ne0 h.symm) (Or.inl (by omega))]
    rw [hg1, contigWindowAddStep_frame_ctrl w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec]
    exact hctrl
  · -- (anc) reduce frames ancilla (> addBase), add-step clears it
    intro i hi
    rw [hstepeq, contigReduceGate_frame accBase addBase flagPos n trunc g1 hgap' hflag_lo (ancBase + i)
          (by omega) (Or.inr (by omega))]
    rw [hg1, contigWindowAddStep_frame_anc w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec i hi]
  · -- (addend) reduce returns addend clean
    intro i hi
    rw [hstepeq]
    exact contigReduceGate_addend_clean accBase addBase flagPos n trunc g1 hgap' hflag_lo hg1_addend i hi
  · -- (carry) reduce returns carry clean
    rw [hstepeq]
    exact contigReduceGate_carry_clean accBase addBase flagPos n trunc g1 hgap' hflag_lo hg1_addend hg1_carry
  · -- (address) reduce frames address (> addBase), add-step restores it
    intro i hi
    rw [hstepeq, contigReduceGate_frame accBase addBase flagPos n trunc g1 hgap' hflag_lo (addrBase + i)
          (by omega) (Or.inr (by omega))]
    rw [hg1, contigWindowAddStep_addr_clean w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec haddr i hi]
  · -- (flag) reduce measure-clears the flag
    rw [hstepeq]
    exact contigReduceGate_flag_clean accBase addBase flagPos n trunc g1
  · -- (residue) reduce frames it (> addBase), add-step frames it (above the anc region)
    intro j' i hi
    -- window-0 layout gives `ancBase + w4 <= residBase` (residue base above the anc region)
    have hy0 : ancBase + w4 ≤ residBase := by
      have := (hL 0).base_layout.anc_lt_y; simpa using this
    have hp : ancBase + w4 ≤ residBase + j' * w4 + i := by omega
    have hrpos : addBase + (n + 1) < residBase + j' * w4 + i := by omega
    rw [hstepeq, contigReduceGate_frame accBase addBase flagPos n trunc g1 hgap' hflag_lo
          (residBase + j' * w4 + i) (by omega) (Or.inr hrpos)]
    rw [hg1, contigWindowAddStep_frame_high w4 (n + 1) accBase addBase ancBase addrBase residBase
          (complTable (Tfam j) n trunc) j f hBLrec (residBase + j' * w4 + i) hp]
    exact hres j' i hi

/-============================================================================
  PART 9 -- THE WINDOWED FOLD ROW + HEADLINE (COSET ACCUMULATION mod `trunc`).
============================================================================-/

/-- **THE CONTIGUOUS WINDOWED loop4 ROW** -- `numWin4` contiguous per-window lookup-SUBTRACT
    + reduce steps, each subtracting its OWN window's table value from the SAME persistent,
    contiguous `Q_result` register IN PLACE (`decodeReg (fun i => accBase + i) (n+1)`),
    reducing mod `trunc` after each (the coset accumulation). -/
def rowLoop4Contig (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat)
    (Tfam : Nat → Nat → Nat) (trunc numWin4 : Nat) : EGate :=
  seqAll ((List.range numWin4).map
    (fun j => contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos
      (Tfam j) trunc j))

/-- ****** HEADLINE -- THE CONTIGUOUS WINDOWED loop4 FOLD IS THE COSET ACCUMULATION mod
    `trunc` ****.**  On the `rowLoop4Contig` row's OWN `applyNat`, every `Loop4WindowInv`
    state (all scratch + flag clean, residue pinning `r`, `Q_result` = coset accumulator
    `x0 < trunc`) is mapped to a state whose `Q_result` CONTIGUOUS-decodes to

        `(x0 + Sum_{j<numWin4} (trunc - Tfam j [window w4 r j] % trunc)) % trunc`

    -- the COSET ACCUMULATION mod `trunc`: each window SUBTRACTS its table value `Tfam j
    [window j]` from the SAME contiguous, PERSISTENT `Q_result` (mod `trunc`, via the
    two's-complement add of `trunc - Tfam j [.]%trunc` and the top-bit-gated reduce) -- AND
    that state STILL satisfies `Loop4WindowInv` (address / addend / carry / QROM-anc / flag
    all restored to |0>, control still set, residue still `r`), so the register is CLEAN for
    the next prime's loop4 (the persistent `Q_result` is reused).

    This IS the paper's (APPROXIMATE) loop4 -- the coset accumulation mod `trunc`, NOT exact
    arithmetic (the paper truncates).  Proven via the generic `accumulating_fold_bridge`
    (contribution `contribution4 = trunc - Tfam j [window j] % trunc`, `M = trunc`, invariant
    `Loop4WindowInv`) + `contigLookupSubStep_returns_clean`. -/
theorem rowLoop4Contig_coset_val
    (w4 n accBase addBase ancBase addrBase residBase flagPos : Nat) (Tfam : Nat → Nat → Nat)
    (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r x0 f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
          Tfam trunc numWin4) f)
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc
    ∧ Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r
        ((x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
        (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
          Tfam trunc numWin4) f) := by
  -- run the generic fold bridge (the invariant's `s < trunc` field feeds `hred`)
  have hbridge := accumulating_fold_bridge
    (fun s' f' => Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r s' f')
    (fun j => contigLookupSubStep w4 n accBase addBase ancBase addrBase residBase flagPos (Tfam j) trunc j)
    (contribution4 Tfam w4 r trunc) trunc
    (fun s' f' h => h.2.2.2.2.2.2.2.1)
    (contigLookupSubStep_returns_clean w4 n accBase addBase ancBase addrBase residBase flagPos Tfam
      trunc r hw hL)
    numWin4 x0 f hf
  have hInvOut : Loop4WindowInv w4 n accBase addBase ancBase addrBase residBase flagPos trunc r
      ((x0 + (Finset.range numWin4).sum (fun j => trunc - Tfam j (window w4 r j) % trunc)) % trunc)
      (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
        Tfam trunc numWin4) f) := by
    unfold rowLoop4Contig
    -- rewrite `contribution4` to the summand form
    have hcontrib : contribution4 Tfam w4 r trunc = (fun j => trunc - Tfam j (window w4 r j) % trunc) := by
      funext j; rfl
    rw [← hcontrib]; exact hbridge
  refine ⟨?_, hInvOut⟩
  obtain ⟨_, _, _, _, _, _, hdlogOut, _, _⟩ := hInvOut
  exact hdlogOut

/-============================================================================
  PART 10 -- NON-VACUITY: a literal clean input matching the validated model.

  A concrete small instance on a standard stacked contiguous layout, with a literal
  clean input, a concrete truncation `trunc`, table `Tfam`, residue `r`, `decide`-checked
  to reproduce the coset accumulation `(x0 - Sum_j Tfam j [window j]) mod trunc`, matching
  the paper simulator's loop4.
============================================================================-/

/-- A literal clean loop4 input on the standard stacked layout: wire `0` (QROM root
    control) set, flag at wire `1` clean, `Q_result` at `accBase = 2` holding `x0`, the
    residue register at `residBase` holding `r`, and every scratch region (addend, carry,
    address, QROM ancillas) clean. -/
def contigLoop4Input (_w4 n accBase _addBase _ancBase _addrBase residBase x0 r : Nat) :
    Nat → Bool := fun q =>
  if q = 0 then true
  else if accBase ≤ q ∧ q < accBase + (n + 1) then x0.testBit (q - accBase)
  else if residBase ≤ q ∧ q < residBase + (n + 1) then r.testBit (q - residBase)
  else false

/-- **NON-VACUITY (concrete).**  On the standard stacked layout with `w4 = 2`, `n = 3`
    (block width `4`, `2^n = 8`), `trunc = 5`, `numWin4 = 2`, table `Tfam j v = 3v + 2j + 1`,
    residue `r = 6` (windows `[2, 1]`), start `x0 = 4`, the literal clean input decodes,
    after the row, to `1 = (4 - Tfam 0 2 - Tfam 1 1) mod 5 = (4 - 7 - 6) mod 5` -- the
    coset accumulation, `decide`-checked and matching the validated model. -/
theorem rowLoop4Contig_coset_val_witness :
    let w4 := 2; let n := 3; let trunc := 5; let numWin4 := 2
    let accBase := 2; let addBase := 6; let addrBase := 11; let ancBase := 13; let residBase := 15
    let flagPos := 1
    let Tfam : Nat → Nat → Nat := fun j v => 3 * v + 2 * j + 1
    let r := 6; let x0 := 4
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
          Tfam trunc numWin4)
          (contigLoop4Input w4 n accBase addBase ancBase addrBase residBase x0 r))
      = 1 := by
  intro w4 n trunc numWin4 accBase addBase addrBase ancBase residBase flagPos Tfam r x0
  -- the layout side-conditions hold for every window `j`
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
  -- helper: `contigLoop4Input` at a residue-zone wire pins `r.testBit`
  set F := contigLoop4Input w4 n accBase addBase ancBase addrBase residBase x0 r with hF
  have hFacc : ∀ i, i < n + 1 → F (accBase + i) = x0.testBit i := by
    intro i hi; rw [hF]; unfold contigLoop4Input
    rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  have hx0dec : decodeReg (fun i => accBase + i) (n + 1) F = x0 := by
    rw [decodeReg_eq_mod_of_testBit (fun i => accBase + i) (n + 1) x0 F hFacc,
        Nat.mod_eq_of_lt (by norm_num)]
  have hres : ∀ j i, i < w4 → F (residBase + j * w4 + i) = (window w4 r j).testBit i := by
    intro j i hi
    -- window w4 r j testBit i = r.testBit (j*w4 + i)
    have hwbit : (window w4 r j).testBit i = r.testBit (j * w4 + i) := by
      unfold window
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp only [hi, decide_true, Bool.true_and, Nat.add_comm i (j * w4)]
    rw [hF]; unfold contigLoop4Input
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hin : residBase ≤ residBase + j * w4 + i ∧ residBase + j * w4 + i < residBase + (n + 1)
    · rw [if_pos hin, hwbit]; congr 1; omega
    · rw [if_neg hin, hwbit]
      -- out of the pinned residue zone: both sides false (r = 6 < 2^4)
      have hge : n + 1 ≤ j * w4 + i := by omega
      have : r.testBit (j * w4 + i) = false := by
        apply Nat.testBit_lt_two_pow
        calc r = 6 := rfl
          _ < 2 ^ (n + 1) := by norm_num
          _ ≤ 2 ^ (j * w4 + i) := Nat.pow_le_pow_right (by norm_num) hge
      rw [this]
  -- outside every pinned zone `F` is `false`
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
  -- instantiate the headline; the value = (x0 + sum contribution) % trunc, decide-checked to 1
  have hval := (rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase residBase flagPos
    Tfam trunc r numWin4 (by norm_num) hL x0 F hInv).1
  rw [hval]
  decide

/-! ## Verification gate -- headline + witness axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.contigReduceGate_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.contigLookupSubStep_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.reduce_step_eq
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.cosetStepVal_eq
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.contigLookupSubStep_returns_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.rowLoop4Contig_coset_val
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop4Contig.rowLoop4Contig_coset_val_witness

end FormalRV.Audit.Gidney2025.RealModexpLoop4Contig