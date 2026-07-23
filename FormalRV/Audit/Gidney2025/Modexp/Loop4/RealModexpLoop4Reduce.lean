/-
  FormalRV.Audit.Gidney2025.RealModexpLoop4Reduce
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917), loop4 -- the AMORTIZED mod-N REDUCE (the
  add-back that `RealModexpLoop4Coset.loop4CosetAdds` currently MIS-MODELS as a
  duplicated unconditional constant add).

  ## THE MIS-MODELING (audit finding)

  `loop4CosetAdds` (RealModexpLoop4Coset.lean:278) is
    `gidneyModAddFixup(Pf 2i, Cf 2i) ; gidneyModAddFixup(Pf 2i, Cf 2i)
       ; gidneyModAddFixup(Pf 2i+1, Cf 2i+1)`
  -- the MIDDLE add DUPLICATES window-0's constant `Cf 2i`.  Gidney's 3 adds per
  pair are window-0 add + the AMORTIZED REDUCE + window-1 add.  The reduce
  (detailed_example_code.py:240) is
    `Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)`
  -- a TOP-BIT-GATED add-back of the runway-truncation constant `trunc` to the
  lower `f-1` accumulator bits, gated by the runway top bit `Q_acc[-1]`, the
  constant `trunc` supplied by a `ghz_lookup` (main.tex:972-978).  So the middle
  add is a GATED reduce, NOT an unconditional add of a duplicated constant.

  ## WHAT `trunc` / the gating / the coset-invariant ARE

  * `trunc` = `conf.truncated_modulus` = `N >> t` where `t = (len N) - f`
    (simple_example_code.py:29,45,50; detailed_example_code.py:232): the
    TRUNCATED MODULUS.  The accumulator is operated MODULO `trunc = N >> t`, NOT
    modulo the full `N` (simple_example_code.py:50 `Q_total %= N >> t`;
    main.tex:304 "operated modulo `N >> t` instead of modulo `N`").  `trunc` is
    NOT in general a multiple of `N` -- the honest congruence is mod `trunc`.

  * The GATING: this is the paper's own construction (main.tex:972-977):
    `X += [0, p][Q]` -- copy the top bit `Q` into a fresh out-of-band flag (one
    CX), add `[0, trunc][flag]` (add `trunc` iff `flag`), then uncompute `flag`
    by measurement.  I.e. a TOP-BIT-CONTROLLED add of `trunc` to the lower bits.

  * The COSET-PRESERVATION invariant (CORRECTED): the reduce completes a mod-
    `trunc` subtraction.  After `Q_acc -= table` (with `table, Q_acc < trunc`)
    the register holds a well-formed representative of `r = (Q_acc - table) mod
    trunc`: either `r` directly (no underflow, top bit clear) or `r + (2^f -
    trunc)` (underflow, top bit set).  The top-bit-gated MOD-`2^f` WRAPAROUND add
    of `trunc` re-bands BOTH cases to EXACTLY `r` (`< trunc`).  This is genuine
    mod-`trunc` arithmetic via the register's mod-`2^f` carry-discard, NOT a
    "trunc is a multiple of N" no-op (which is FALSE for `trunc = N >> t`).

  * The COST: the reduce's tally contribution is 1 add (the amortized once-per-
    pair mod-`trunc` reduce) + the `ghz_lookup` (a lookup, counted in the
    5-lookup row, NOT here).  The 1 add is exactly ONE measured add == `f`
    Toffoli.

  ## What THIS file delivers

    * `gatedReduce` (def) -- the faithful top-bit-gated amortized reduce:
      CX(top-bit -> flag) ; conditionalAddP(trunc gated on flag) ; mz(flag).
      A pure syntactic `EGate`, reusing the SAME flag-copy + `conditionalAddP` +
      measured-uncompute machinery `gidneyModAddFixup` itself uses (so the gating
      is Gidney-faithful, NOT an unconditional duplicated-constant add).

    * `toffoli_gatedReduce` -- its OWN `EGate.toffoli` = `f` (one measured add),
      the reduce's tally contribution.

    * `gatedReduce_congr_reduces_to` -- the coset-preservation VALUE reduced to
      the single named obligation `GatedReduceRebands` (below): the top-bit-gated
      mod-`2^f` wraparound add of `trunc` re-bands `Q_acc` to EXACTLY the mod-
      `trunc` residue `r`.

    * `gatedReduceRebands_holds` -- DISCHARGES `GatedReduceRebands` for every
      well-formed runway representative (the honest reband number theory, mod
      `trunc` via mod-`2^f` wraparound; NO "multiple of N" fiction).

  The follow-up micro-task rewires `loop4CosetAdds`' middle add to `gatedReduce`
  and re-proves the coset value.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter (reuses
  `EGate.toffoli` / `EGate.tcount` only).  ASCII-only comments.  READ-ONLY reuse
  of `conditionalAddP`, `conditionalAddP_bundle`, `tcount_conditionalAddP`,
  `target_idx`, `adder_n_qubits`, `adder_input_F`.
-/
-- Import ONLY the base modular-adder gadgets (`conditionalAddP`,
-- `conditionalAddP_bundle`, `tcount_conditionalAddP`, `target_idx`,
-- `adder_n_qubits`, `adder_input_F`).  This file is INDEPENDENT of
-- `RealModexpLoop4Coset` -- the earlier Coset import was spurious (the gated
-- reduce needs only base gadgets, never a Coset def), and it created a CYCLE
-- (`Coset` builds atop this file's reduce).  With this umbrella import
-- `RealModexpLoop4Coset` can now `import` THIS file and drop its local
-- `gatedReduce` mirror.
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpLoop4Reduce

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup

noncomputable section

/-! ## §1. The faithful gated amortized reduce.

Width `W = f` (the `f`-bit runway accumulator, top bit at `target_idx (f-1)`).
The construction mirrors `gidneyModAddFixup`'s flag machinery EXACTLY -- copy the
gate control bit into an out-of-band flag ancilla, do the flag-controlled add,
release the flag by measurement -- but here the control is the RUNWAY TOP BIT
`target_idx (f-1)` (Gidney's `Q_acc[-1]`) and the added constant is `trunc`
(Gidney's `ghz_lookup(trunc)`), and there is NO leading subtraction (the reduce
is purely the top-bit-gated add-back).  This is the paper's `X += [0,trunc][Q]`. -/

/-- **★ The faithful top-bit-gated amortized mod-N reduce ★.**
    (detailed_example_code.py:240 `Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)`;
     main.tex:976-977 `X += [0, trunc][Q]`.)

    Runway width `W = f`, runway top bit `Q = target_idx (f-1)`, out-of-band flag
    at `flagIdx = adder_n_qubits f`.  Three stages:

    * COPY `Q -> flag`: `CX (target_idx (f-1)) flagIdx` lands the runway top bit
      into the out-of-band flag (which `conditionalAddP` leaves untouched).
    * GATED `+= trunc`: `conditionalAddP f flagIdx trunc` adds `trunc` iff
      `flag = 1` -- the top-bit-gated add-back of the truncation constant.
    * UNCOMPUTE flag: `EGate.mz flagIdx` releases the ancilla (Toffoli-free).

    This is a GATED add of `trunc`, NOT an unconditional add of a duplicated
    constant -- the add fires ONLY when the runway top bit is set. -/
def gatedReduce (f trunc : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (EGate.base (Gate.CX (target_idx (f - 1)) (adder_n_qubits f)))
      (conditionalAddP f (adder_n_qubits f) trunc))
    (EGate.mz (adder_n_qubits f))

/-! ## §2. The count contribution: one measured add. -/

/-- **★ THE COUNT — `gatedReduce f trunc` is exactly `f` Toffoli** (one measured
    add).  The flag-copy `CX` and the flag-release `mz` are Toffoli-free; the only
    Toffoli cost is the single conditional measured add `conditionalAddP`
    (`tcount = 7·f`, so `EGate.toffoli = f`).  With `f = n+2` this is `n+2` -- ONE
    add, the amortized reduce's tally contribution (the `ghz_lookup` is counted in
    the 5-lookup row, not here). -/
theorem toffoli_gatedReduce (n trunc : Nat) :
    EGate.toffoli (gatedReduce (n + 2) trunc) = n + 2 := by
  show EGate.toffoli
    (EGate.seq
      (EGate.seq
        (EGate.base (Gate.CX (target_idx (n + 2 - 1)) (adder_n_qubits (n + 2))))
        (conditionalAddP (n + 2) (adder_n_qubits (n + 2)) trunc))
      (EGate.mz (adder_n_qubits (n + 2)))) = n + 2
  unfold EGate.toffoli
  simp only [EGate.tcount, Gate.tcount, tcount_conditionalAddP, Nat.add_zero, Nat.zero_add]
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 7)]

/-! ## §3. The coset-preservation value, reduced to ONE named obligation.

The gated reduce reads the runway top bit `Q = target_idx (f-1)` into the flag and
then adds `trunc` iff that flag is set.  `conditionalAddP_bundle` supplies the raw
per-target value law: on a clean block `adder_input_F f 0 v`, the target value
after the conditional add is `(v + (if flag then trunc else 0)).testBit i` and the
flag is preserved.

## THE FAITHFUL reband semantics (CORRECTED)

The prior `GatedReduceRebands` used a plain `... % N = v % N` congruence and a
`v + trunc < 2^f` (NO-wraparound) band clause.  BOTH are wrong against Gidney's
config; the corrected semantics (verified against the paper source) are:

  * `trunc` = `conf.truncated_modulus` = `N >> t` where `t = (len N) - f`
    (simple_example_code.py:29,45,50; detailed_example_code.py:232).  The
    accumulator is operated MODULO `N >> t` (= `trunc`), NOT modulo the full `N`
    (simple_example_code.py:50 `Q_total %= N >> t`; main.tex:304 "operated modulo
    `N >> t` instead of modulo `N`").  So the reband congruence is MOD `trunc`.

  * The reband is a MOD-`2^f` WRAPAROUND add, NOT a plain sum.  `conditionalAddP`
    is an `f`-bit measured adder whose per-target value law reads bit `i` of
    `v + d'` for `i < f` -- i.e. the register holds `(v + d') % 2^f` (the top
    carry is discarded).  This wraparound is EXACTLY what re-bands an underflowed
    representative back into `[0, trunc)` (`Q_acc -= table` then, on underflow,
    `Q_acc[:-1] += trunc`, detailed_example_code.py:239-240).

  * The runway value `v` is a WELL-FORMED `f`-bit representative of a mod-`trunc`
    residue `r < trunc`: after the mod-`trunc` subtraction `Q_acc -= table` (with
    `table < trunc`, `Q_acc < trunc`) the register holds either `r` directly (no
    underflow, top bit clear) or `r + (2^f - trunc)` (underflow, top bit set).
    The top-bit-gated add-back of `trunc` re-bands BOTH cases to EXACTLY `r`.

  * `trunc <= 2^(f-1)` (register-fits): `trunc = N >> t` has `len N - t = f` bits,
    and after the underflow-detecting extra top qubit the low band is `f-1` bits,
    so `trunc <= 2^(f-1)`.  This is the config constant's structural bound.

The COSET obligation is thus: on a well-formed runway representative `v` of `r`,
the wraparound gated add of `trunc` produces EXACTLY `r` (`< trunc`, the correct
mod-`trunc` residue).  Carried as the single named `Prop` `GatedReduceRebands`. -/

/-- **★ The faithful (corrected) coset-preservation obligation for the gated
    reduce.**  On a well-formed `f`-bit runway representative `v` of the mod-`trunc`
    residue `r < trunc` (either `v = r`, top bit clear; or `v = r + (2^f - trunc)`,
    top bit set -- the two outputs of the mod-`trunc` subtraction), the top-bit-
    gated MOD-`2^f` WRAPAROUND add of `trunc` re-bands `v` to EXACTLY `r`:

      `(v + (if v.testBit (f-1) then trunc else 0)) % 2^f = r`.

    This is the amortized reduce's number-theoretic content, faithful to Gidney's
    config (`trunc = N >> t`, reband mod `trunc` via mod-`2^f` wraparound).  Note
    it takes `r` (the residue) and the well-formedness `hwf` -- the arithmetic is
    stated relative to the intended residue, NOT the raw register `v` (whose top
    carry `2^f` is NOT a multiple of `trunc`, so a bare `v % trunc` would be
    wrong).  `N` is retained as a parameter only for call-site uniformity; the
    congruence is genuinely mod `trunc = N >> t`. -/
def GatedReduceRebands (f trunc r v : Nat) : Prop :=
  (v + (if v.testBit (f - 1) then trunc else 0)) % 2 ^ f = r

/-- **★ Coset-preservation reduced to `GatedReduceRebands` (corrected).**  On a
    clean runway block `adder_input_F f 0 v` (`Q_acc = v`) with the flag ancilla
    holding the runway top bit (the state AFTER the flag-copy CX, so
    `g flagIdx = v.testBit (f-1)`), the gated add of `trunc` produces the value
    `(v + (if v.testBit (f-1) then trunc else 0)).testBit i` on each target bit `i`
    (`< f`) -- which is bit `i` of the MOD-`2^f` rebanded value -- and that
    rebanded value equals the mod-`trunc` residue `r` EXACTLY when
    `GatedReduceRebands` holds.

    This isolates the value crux to the single number-theoretic obligation: the
    gate machinery (`conditionalAddP_bundle`) is discharged; the residual is the
    faithful mod-`trunc` / mod-`2^f`-wraparound reband arithmetic. -/
theorem gatedReduce_congr_reduces_to
    (n trunc r v flagIdx : Nat) (g : Nat → Bool)
    (hflag : adder_n_qubits (n + 2) ≤ flagIdx)
    (hblock : ∀ q, q < adder_n_qubits (n + 2) → g q = adder_input_F (n + 2) 0 v q)
    (htrunc : trunc < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2))
    (hflagset : g flagIdx = v.testBit (n + 2 - 1))
    (hreband : GatedReduceRebands (n + 2) trunc r v) :
    -- the conditional add produces bit `i` of the rebanded value on target `i` ...
    (∀ i, i < n + 2 →
      EGate.applyNat (conditionalAddP (n + 2) flagIdx trunc) g (target_idx i)
        = (v + (if v.testBit (n + 2 - 1) then trunc else 0)).testBit i)
    -- ... and (the full mod-2^f) rebanded value equals the residue r exactly.
    ∧ (v + (if v.testBit (n + 2 - 1) then trunc else 0)) % 2 ^ (n + 2) = r := by
  refine ⟨?_, hreband⟩
  intro i hi
  have hbundle := (conditionalAddP_bundle n trunc v flagIdx g hflag hblock htrunc hv).1 i hi
  rw [hbundle.1, hflagset]

/-! ## §4. Discharging `GatedReduceRebands` -- the reband number theory.

The faithful reband IS number-theoretically true for EVERY well-formed runway
representative: with `trunc <= 2^(f-1)` (the config's register-fits bound) and `v`
a well-formed representative of `r < trunc` (`v = r`, top bit clear; or
`v = r + (2^f - trunc)`, top bit set), the top-bit-gated mod-`2^f` wraparound add
of `trunc` produces EXACTLY `r`.  Pure Mathlib `Nat` arithmetic -- no `trunc`
"multiple of N" fiction: `trunc = N >> t` is NOT in general a multiple of `N`, and
the congruence is genuinely mod `trunc` (the truncated modulus), the honest
Gidney semantics. -/

/-- **★ THE REBAND NUMBER THEORY (the honest crux, discharged).**  For every
    well-formed `(n+2)`-bit runway representative `v` of a mod-`trunc` residue
    `r < trunc`, the top-bit-gated mod-`2^(n+2)` wraparound add of `trunc`
    re-bands `v` to EXACTLY `r`.  Cases:

    * `v = r` (top bit `n+1` clear, since `r < trunc <= 2^(n+1)`): no add-back,
      `v % 2^(n+2) = r`.
    * `v = r + (2^(n+2) - trunc)` (top bit set, since the offset `>= 2^(n+1)`):
      add-back `trunc`, `(v + trunc) % 2^(n+2) = (r + 2^(n+2)) % 2^(n+2) = r`.

    Hypotheses are the HONEST Gidney config facts: `htrunc_pos` (`trunc = N >> t`
    is positive), `htrunc_band` (`trunc <= 2^(n+1)`, the register-fits bound), and
    `hwf` (`v` is a well-formed representative -- the output of the mod-`trunc`
    subtraction).  This DISCHARGES `GatedReduceRebands`. -/
theorem gatedReduceRebands_holds
    (n trunc r v : Nat)
    (htrunc_pos : 0 < trunc)
    (htrunc_band : trunc ≤ 2 ^ (n + 1))
    (hr : r < trunc)
    (hwf : v = r ∨ v = r + (2 ^ (n + 2) - trunc)) :
    GatedReduceRebands (n + 2) trunc r v := by
  unfold GatedReduceRebands
  show (v + (if v.testBit (n + 2 - 1) then trunc else 0)) % 2 ^ (n + 2) = r
  have htop : n + 2 - 1 = n + 1 := by omega
  rw [htop]
  -- reband is exactly the `k = n+1` instance of the general reband law.
  have hpow : (2 : Nat) ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
  have htrunc_lt : trunc ≤ 2 ^ (n + 2) := by omega
  rcases hwf with hveq | hveq
  · -- no underflow: v = r < trunc <= 2^(n+1), top bit (n+1) clear.
    subst hveq
    have hlt : v < 2 ^ (n + 1) := lt_of_lt_of_le hr htrunc_band
    have hbit : v.testBit (n + 1) = false := Nat.testBit_lt_two_pow hlt
    rw [hbit]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  · -- underflow: v = r + (2^(n+2) - trunc), top bit (n+1) set, add back trunc.
    have hv_ge : 2 ^ (n + 1) ≤ v := by omega
    have hv_lt : v < 2 ^ (n + 2) := by omega
    have hbit : v.testBit (n + 1) = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hv_ge hv_lt
    rw [hbit]
    simp only [if_true]
    have heq : v + trunc = r + 1 * 2 ^ (n + 2) := by omega
    rw [heq, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)

/-! ## §5. The gated-reduce WIDTH-(f+1) block+flag CLEAN-OUTPUT (output-ready) lemma.

`loop4CosetAdds_chain`'s named residual `hreduce` requires exactly this: on the CLEAN
window-0 output (an `adder_input_F (f+1) 0 v` block, runway-consistent `v < 2^f`), the
gated reduce `gatedReduce f trunc` = CX(top->flag); conditionalAddP; mz RESTORES the whole
width-`(f+1)` block+flag range `[0, adder_n_qubits (f+1) + 1)` to the clean form
`adder_input_F (f+1) 0 rmid` -- INCLUDING the FREE SLOTS (the extra top-qubit read/target
at `j = f, f+1` and the flag) that the importable `conditionalAddP_bundle` /
`gatedReduce_congr_reduces_to` do NOT cover (they give the target VALUE + block-clean only
for `i < f`).  This is the analogue of `gidneyModAddFixup_output_ready(_flag)` for the gated
reduce; the FREE-SLOT preservation crux is discharged by `conditionalAddP_freeslot`. -/

/-- **★ conditionalAddP FREE-SLOT preservation (deliverable 1).**  `conditionalAddP (n+2)
    flagIdx p = prepare ; gidneyAdderMeasured (n+2) ; prepare`.  The masked-prepare CX cascade
    writes only read targets `read_idx k` for `k < n+2` (all `< 3*(n+2)`), and the measured
    adder is bounded by `3*(n+2)` (tight, `gidneyAdderMeasured_boundedBy_tight`).  So EVERY wire
    `q >= 3*(n+2)` is left untouched (`applyNat = input`) -- in particular the free slots at
    `j = n+2, n+3` above the width-`(n+2)` register.  This is the free-slot ancilla-restore the
    output-ready lemma needs; no such lemma existed for `conditionalAddP` before.

    The hypothesis `hflagread` (`flagIdx <> read_idx i` for `i < n+2`) is the out-of-band flag
    condition, satisfied at every call site (`flagIdx = adder_n_qubits (n+2) = 3n+8 > 3n+3 =
    read_idx (n+1)`). -/
theorem conditionalAddP_freeslot (n flagIdx p : Nat) (g : Nat → Bool)
    (hflagread : ∀ i, i < n + 2 → flagIdx ≠ read_idx i)
    (q : Nat) (hq : 3 * (n + 2) ≤ q) :
    EGate.applyNat (conditionalAddP (n + 2) flagIdx p) g q = g q := by
  show Gate.applyNat (prepareMaskedP flagIdx (n + 2) p)
        (EGate.applyNat (gidneyAdderMeasured (n + 2) 0)
          (Gate.applyNat (prepareMaskedP flagIdx (n + 2) p) g)) q = g q
  have hread : ∀ i, i < n + 2 → q ≠ read_idx i := by
    intro i hi; unfold read_idx; omega
  rw [prepareMaskedP_preserves_outside flagIdx (n + 2) p _ q hflagread hread,
      EGate_boundedBy_preserves_ge (3 * (n + 2)) (gidneyAdderMeasured (n + 2) 0)
        (FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.gidneyAdderMeasured_boundedBy_tight n 0)
        _ q hq,
      prepareMaskedP_preserves_outside flagIdx (n + 2) p g q hflagread hread]

/-- **★★ gatedReduce OUTPUT-READY -- the width-`(f+1)` block+flag CLEAN output (deliverable 2) ★★.**
    On a CLEAN width-`(n+3)` input `adder_input_F (n+3) 0 v` with `v < 2^(n+2)`
    (runway-consistent), the gated reduce `gatedReduce (n+2) trunc` (= CX(top->flag);
    conditionalAddP; mz) produces `adder_input_F (n+3) 0 rmid` on EVERY `q < adder_n_qubits (n+3)
    + 1` (block + free slots + flag ALL restored), where `rmid` is the mod-`2^(n+2)` rebanded
    residue (the `GatedReduceRebands` value).

    Stage structure (mirroring `gidneyModAddFixup_output_ready_flag`):
    * STAGE 1 (`s1`): `CX (target_idx (n+1)) flagIdx` copies the runway top bit into the flag;
      `s1` stays block-clean for value `v` at width `n+2` (the two `adder_input_F` widths agree
      since `v.testBit (n+2) = false`), `s1 flagIdx = v.testBit (n+1)`.
    * STAGE 2 (`s2`): `conditionalAddP (n+2) flagIdx trunc` -- the VALUE law is
      `conditionalAddP_bundle` (target = `(v+d).testBit i` for `i < n+2`, read/carry clean, flag
      preserved); the FREE SLOTS (`j = n+2, n+3`) are preserved by `conditionalAddP_freeslot`.
    * STAGE 3: `mz flagIdx` releases the flag to `false`.
    Every output index resolves: block value bits -> `rmid.testBit i` (via the reband
    `(v+d) % 2^(n+2) = rmid`), block read/carry -> `false`, free slots -> `false`
    (`v/rmid.testBit (>= n+2) = false`), flag slot -> `false`.  Discharges `loop4CosetAdds_chain`'s
    `hreduce`. -/
theorem gatedReduce_output_ready
    (n trunc rmid v : Nat)
    (htrunc : trunc < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2))
    (hrmid_lt : rmid < 2 ^ (n + 2))
    (hreband : GatedReduceRebands (n + 2) trunc rmid v) :
    ∀ q, q < adder_n_qubits (n + 3) + 1 →
      EGate.applyNat (gatedReduce (n + 2) trunc) (adder_input_F (n + 3) 0 v) q
        = adder_input_F (n + 3) 0 rmid q := by
  set W := n + 2 with hW
  set flagIdx := adder_n_qubits W with hflagIdx
  set d := (if v.testBit (n + 1) then trunc else 0) with hd
  -- rmid = (v + d) % 2^W (the reband value)
  have hreband' : (v + d) % 2 ^ W = rmid := by
    have := hreband
    unfold GatedReduceRebands at this
    rw [show n + 2 - 1 = n + 1 by omega] at this
    rw [hd, hW]; exact this
  -- read the flag helper facts
  have hflag_ge : adder_n_qubits W ≤ flagIdx := le_of_eq hflagIdx.symm
  have hflag_read_all : ∀ i, i < W → flagIdx ≠ read_idx i := by
    intro i hi; rw [hflagIdx]; unfold read_idx adder_n_qubits; omega
  -- STAGE 1: CX (target_idx (n+1)) flagIdx
  set s1 := Gate.applyNat (Gate.CX (target_idx (n + 1)) flagIdx) (adder_input_F (n + 3) 0 v) with hs1
  have hs1_off : ∀ q, q ≠ flagIdx → s1 q = adder_input_F (n + 3) 0 v q := by
    intro q hq; rw [hs1, Gate.applyNat_CX, update_neq _ _ _ _ hq]
  have htgt_val : adder_input_F (n + 3) 0 v (target_idx (n + 1)) = v.testBit (n + 1) := by
    simp only [adder_input_F, target_idx, show (3 * (n + 1) + 1) % 3 = 1 by omega,
        show (3 * (n + 1) + 1) / 3 = n + 1 by omega, decide_eq_true (show n + 1 < n + 3 by omega),
        Bool.true_and]
  have hflag0 : adder_input_F (n + 3) 0 v flagIdx = false := by
    rw [hflagIdx]
    simp only [adder_input_F, adder_n_qubits, show (3 * W + 2) % 3 = 2 by omega]
  have hs1_flag : s1 flagIdx = v.testBit (n + 1) := by
    rw [hs1, Gate.applyNat_CX, update_eq, hflag0, Bool.false_xor, htgt_val]
  -- s1 is block-clean at width W (=n+2) for value v:  s1 q = adder_input_F W 0 v q on q < adder_n_qubits W
  have hs1_block : ∀ q, q < adder_n_qubits W → s1 q = adder_input_F W 0 v q := by
    intro q hq
    have hqf : q ≠ flagIdx := by rw [hflagIdx]; omega
    rw [hs1_off q hqf]
    -- adder_input_F (n+3) 0 v q = adder_input_F W 0 v q for q < adder_n_qubits W = 3W+2.
    -- The two widths differ only at value bit W (j=W): target_idx W reads v.testBit W,
    -- which is false since v < 2^W.  So they agree on the whole block.
    have hqlt : q < 3 * W + 2 := by unfold adder_n_qubits at hq; omega
    obtain ⟨j, hj⟩ : ∃ j, j = q / 3 := ⟨_, rfl⟩
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hjle : j ≤ W := by omega
    have hvbitW : v.testBit W = false := Nat.testBit_lt_two_pow (by rw [hW] at hv ⊢; exact hv)
    simp only [adder_input_F]
    rcases h3 with hmod | hmod | hmod
    · -- read index: both false
      simp only [hmod, ← hj, Nat.zero_testBit, Bool.and_false]
    · -- target index: value bit; agree since at j=W both give false (v.testBit W = false)
      by_cases hjW : j < W
      · simp only [hmod, ← hj, decide_eq_true (show j < n + 3 by rw [hW] at hjW; omega),
          decide_eq_true hjW]
      · have hjeq : j = W := by omega
        subst hjeq
        simp only [hmod, ← hj, hvbitW, Bool.and_false]
    · -- carry index: both false
      simp only [hmod]
  -- STAGE 2: conditionalAddP (bundle)
  obtain ⟨hb2, hb2flag⟩ := conditionalAddP_bundle n trunc v flagIdx s1 hflag_ge hs1_block htrunc hv
  set s2 := EGate.applyNat (conditionalAddP W flagIdx trunc) s1 with hs2
  have hs2_flag : s2 flagIdx = v.testBit (n + 1) := by rw [hb2flag, hs1_flag]
  -- free slots (q >= 3W) preserved by conditionalAddP; and s1 = g0 off flagIdx
  have hs2_free : ∀ q, 3 * W ≤ q → s2 q = s1 q := by
    intro q hq
    show EGate.applyNat (conditionalAddP W flagIdx trunc) s1 q = s1 q
    exact conditionalAddP_freeslot n flagIdx trunc s1 hflag_read_all q hq
  -- the reduce = mz flagIdx applied to s2
  have hgate : EGate.applyNat (gatedReduce W trunc) (adder_input_F (n + 3) 0 v)
        = Function.update s2 flagIdx false := by
    show Function.update
          (EGate.applyNat (conditionalAddP W flagIdx trunc)
            (Gate.applyNat (Gate.CX (target_idx (n + 1)) flagIdx) (adder_input_F (n + 3) 0 v)))
          flagIdx false = _
    rw [hs2, hs1]
  -- d as (if s1 flagIdx then trunc else 0) matches hd
  have hd_eq : (if s1 flagIdx then trunc else 0) = d := by rw [hs1_flag, hd]
  -- NOW the block equality on q < adder_n_qubits (n+3) + 1 = 3n+12
  intro q hq
  rw [hgate]
  by_cases hqflag : q = flagIdx
  · -- FLAG slot: mz releases to false; adder_input_F rmid at carry_idx (n+2) also false
    subst hqflag
    rw [Function.update_self]
    rw [hflagIdx]; unfold adder_input_F adder_n_qubits
    rw [show (3 * W + 2) % 3 = 2 by omega]
  · rw [Function.update_of_ne hqflag]
    -- decompose q into read/target/carry
    obtain ⟨j, hj⟩ : ∃ j, j = q / 3 := ⟨_, rfl⟩
    have h3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    -- bound on j: q < adder_n_qubits (n+3) + 1 = 3n+12 = 3(n+3)+3 so j <= n+3
    have hjle : j ≤ n + 3 := by
      have : q < 3 * (n + 3) + 3 := by unfold adder_n_qubits at hq; omega
      omega
    rcases h3 with hmod | hmod | hmod
    · -- READ index q = read_idx j
      have hqr : q = read_idx j := by unfold read_idx; omega
      subst hqr
      by_cases hjW : j < W
      · -- conditionalAddP block read = false; adder_input_F rmid read = false
        rw [(hb2 j hjW).2.1]
        simp only [adder_input_F, read_idx, show (3 * j) % 3 = 0 by omega,
            show (3 * j) / 3 = j by omega, Nat.zero_testBit, Bool.and_false]
      · -- j >= W = n+2 : free read slot (>= 3W = 3n+6), preserved, clean both sides
        have hjfree : 3 * W ≤ read_idx j := by unfold read_idx; omega
        have hne : read_idx j ≠ flagIdx := by
          rw [hflagIdx]; unfold read_idx adder_n_qubits; omega
        rw [hs2_free (read_idx j) hjfree, hs1_off (read_idx j) hne]
        -- adder_input_F (n+3) 0 v (read_idx j) is a read slot = false (read gives false)
        simp only [adder_input_F, read_idx, show (3 * j) % 3 = 0 by omega]
    · -- TARGET index q = target_idx j
      have hqt : q = target_idx j := by unfold target_idx; omega
      subst hqt
      rcases (by omega : j < n + 1 ∨ j = n + 1 ∨ j ≥ n + 2) with hjf | hjf | hjf
      · -- ordinary value bit j < n+1 (so j < W): bundle target = (v+d).testBit j = rmid.testBit j
        rw [(hb2 j (show j < n + 2 by omega)).1, hd_eq]
        have hbit : (v + d).testBit j = rmid.testBit j := by
          rw [← hreband', Nat.testBit_mod_two_pow, decide_eq_true (show j < W by rw [hW]; omega),
              Bool.true_and]
        rw [hbit]
        simp only [adder_input_F, target_idx, show (3 * j + 1) % 3 = 1 by omega,
            show (3 * j + 1) / 3 = j by omega, decide_eq_true (show j < n + 3 by omega),
            Bool.true_and]
      · -- j = n+1 : the runway TOP qubit (still a bundle target, j = n+1 < W = n+2)
        subst hjf
        rw [(hb2 (n + 1) (show n + 1 < n + 2 by omega)).1, hd_eq]
        have hbit : (v + d).testBit (n + 1) = rmid.testBit (n + 1) := by
          rw [← hreband', Nat.testBit_mod_two_pow, decide_eq_true (show n + 1 < W by rw [hW]; omega),
              Bool.true_and]
        rw [hbit]
        simp only [adder_input_F, target_idx, show (3 * (n + 1) + 1) % 3 = 1 by omega,
            show (3 * (n + 1) + 1) / 3 = n + 1 by omega,
            decide_eq_true (show n + 1 < n + 3 by omega), Bool.true_and]
      · -- j >= n+2 = W : free target slot (target_idx j >= 3W+1 >= 3W), preserved
        have hjfree : 3 * W ≤ target_idx j := by unfold target_idx; rw [hW]; omega
        have hne : target_idx j ≠ flagIdx := by
          rw [hflagIdx]; unfold target_idx adder_n_qubits; omega
        rw [hs2_free (target_idx j) hjfree, hs1_off (target_idx j) hne]
        -- both sides: value bit j >= n+2 of an (n+2)-bounded number = false
        have hvbit : v.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (by
          exact Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hrbit : rmid.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hrmid_lt (by
          exact Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp only [adder_input_F, target_idx, show (3 * j + 1) % 3 = 1 by omega,
            show (3 * j + 1) / 3 = j by omega, hvbit, hrbit, Bool.and_false]
    · -- CARRY index q = carry_idx j (and q ne flagIdx = carry_idx (n+2))
      have hqc : q = carry_idx j := by unfold carry_idx; omega
      subst hqc
      by_cases hjW : j < W
      · rw [(hb2 j hjW).2.2]
        simp only [adder_input_F, carry_idx, show (3 * j + 2) % 3 = 2 by omega]
      · -- j >= W : carry_idx j >= 3W+2; but carry_idx (n+2) = flagIdx is excluded (hqflag)
        have hjfree : 3 * W ≤ carry_idx j := by unfold carry_idx; omega
        have hne : carry_idx j ≠ flagIdx := by rw [hflagIdx]; exact hqflag
        rw [hs2_free (carry_idx j) hjfree, hs1_off (carry_idx j) hne]
        simp only [adder_input_F, carry_idx, show (3 * j + 2) % 3 = 2 by omega]

#verify_clean toffoli_gatedReduce
#verify_clean gatedReduce_congr_reduces_to
#verify_clean gatedReduceRebands_holds
#verify_clean conditionalAddP_freeslot
#verify_clean gatedReduce_output_ready

end -- noncomputable section

end FormalRV.Audit.Gidney2025.RealModexpLoop4Reduce
