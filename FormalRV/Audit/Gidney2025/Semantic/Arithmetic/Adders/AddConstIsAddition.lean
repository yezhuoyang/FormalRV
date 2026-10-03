/-
  FormalRV.Audit.Gidney2025.Semantic.AddConstIsAddition — **`addConstNoCarry`'s DATA MAP IS
  `(x + d) mod 2^W`.**

  `ConstAdders.lean` ends with `MxLC_addConstNoCarry`: the gadget's mixture ledger, whose data map
  is the CONJUGATE

      prepConst(W,d) ∘ (the carry-free measured adder) ∘ prepConst(W,d)

  written out in `.prog` vocabulary (`vMFirst`, `vRevSeg`, `vCas`, `vFwd`).  That is a shape, not
  yet an arithmetic statement.  This file closes the gap: the conjugate is `addConstGate W d`, and
  on `adder_input_F W 0 x` its target register holds `(x + d) mod 2^W`.

  ★★ **EVERY STEP IS A CITATION — THE ONLY NEW LEMMAS ARE TWO PIECES OF PLUMBING.**

    §1  `read_or_target_of_off_carry`   NEW — "not a carry" ⇒ "a read or a target"; `omega`
    §2  `vAll_eq_gidAdderG_off_carry`   NEW — the WELD, and it is four citations
    §3  `Ptw_prepareConstRead`          NEW — the companion of `ConstAdders` §10's `Frames`
    §4  `addConstAll_eq_addConstGate_off_carry`  §3 ∘ §2 ∘ `ConstAdders` §8 ∘ `maAddConstG_applyNat`
    §5  `addConstAll_target_bit`        + `addConstGate_state_eq_general`
    §6  `CngOC`                        NEW -- the notion `Ptw` was too strong to be
    §7  `condAddAll_eq_condAddGate_off_carry`   the same four citations, for `conditionalAddPNC`
    §8  ⚠ the NAT reading of §7 is BLOCKED -- read it before starting there

  ⚠ **`gidAdderG` IS THE *PATCHED* CHAIN AND `vAll` IS THE *UNPATCHED* ONE.**  They are two
  different gates; they agree at read and target wires only, by
  `patched_full_reverse_eq_unpatched_at_read` / `_at_target`.  That is why §2's conclusion is
  off-carry and not everywhere, and it is why §1 exists at all — the off-carry hypothesis has to
  become "read or target" before those two lemmas apply.  Widening §2 to every wire would be FALSE.

  ⚠ **THE OFF-CARRY CAVEAT IS THE ONE THING TO CHECK, AND §V CHECKS IT.**  An exhaustive `#eval`
  sweep over every basis state was attempted first and did NOT return in reasonable time (the
  interpreter rebuilds `gidAdderG` per state), so the evidence here is §V's controls, not a sweep:
  §1's hypothesis is refuted at a carry wire, and §3 is shown not to follow from `ConstAdders` §10.
  The parent claim — that `addConstNoCarry` computes `l2sub` — is separately covered numerically by
  `.recycle_design/validate_gLoop2Step_spec.py` (40,096 states, four mutation controls).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdders
import FormalRV.Arithmetic.Corpus.CorpusArithModularAdder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.AddConstIsAddition

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Examples.MeasAdder.Spec (vAll vCas vFwd vMFirst vRevSeg vAll_eq_unitary_off_carry
  Frames Frm Frm_vAll)
open FormalRV.QParamSpec.CorpusArithGidney (gidAdderG gidAdderG_applyNat)
open FormalRV.QParamSpec.CorpusArithModularAdder (maAddConstG maAddConstG_applyNat
  maCondAddG maCondAddG_applyNat)
open FormalRV.Audit.Gidney2025.ConstAdders (ncAll_eq_vAll_off_carry ncAll_eq_vAll_off_band)

/-! ## §1 ★★★★ "NOT A CARRY" IS "A READ OR A TARGET"

The stride-3 layout has no fourth class, so `∀ m, q ≠ carry_idx m` — the hypothesis every measured
lemma on this rail carries — is exactly `q % 3 ≠ 2`, and `omega` turns that into the disjunction the
patched/unpatched agreement lemmas want.  Instantiating `hq` at `q / 3` is the whole content. -/

theorem read_or_target_of_off_carry (q : Nat) (hq : ∀ m, q ≠ carry_idx m) :
    ∃ i, q = read_idx i ∨ q = target_idx i := by
  refine ⟨q / 3, ?_⟩
  have h := hq (q / 3)
  unfold read_idx target_idx carry_idx at *
  omega

/-! ## §2 ★★★★★★★ THE WELD — `vAll` **IS** THE UNMEASURED ADDER `gidAdderG`, OFF THE CARRIES

`vAll J` is `MeasAdderLegacy.prog`'s data map; `gidAdderG (J+2)` is `gidney_modadd.prog`'s.  One is
measured, one is unitary, and both are already identified with the same three post-states — so the
weld is four rewrites and no induction:

    vAll_eq_unitary_off_carry     `vAll` IS `revPost ∘ cascadePost ∘ fwdPost`
    gidAdderG_applyNat            `gidAdderG` IS the patched no-measurement adder
    patched_full_reverse_eq_unpatched_at_read/_at_target   the patch is invisible off the carries
    the three `…_applyNat` bridges  `Gate.applyNat` IS the post-state

⚠ This is the link the two lanes never had: `Arithmetic/` proved the UNITARY adder adds, and
`QParamSpec/MeasAdder` proved the MEASURED one matches the program.  Neither cited the other. -/

theorem vAll_eq_gidAdderG_off_carry (J : Nat) (f : BasisFn) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    vAll J f q = Gate.applyNat (gidAdderG (J + 2)) f q := by
  rw [vAll_eq_unitary_off_carry J f q hq, gidAdderG_applyNat J f]
  show gidney_full_reverse_post_state (J + 2)
        (gidney_final_cx_cascade_post_state (J + 2)
          (gidney_forward_faithful_full_post_state (J + 2) f)) q
      = Gate.applyNat (gidney_adder_forward_faithful_full_reverse_patched (J + 2))
          (Gate.applyNat (gidney_final_cx_cascade (J + 2))
            (Gate.applyNat (gidney_adder_forward_faithful_full (J + 2)) f)) q
  obtain ⟨i, hi⟩ := read_or_target_of_off_carry q hq
  rcases hi with h | h <;> subst h
  · rw [patched_full_reverse_eq_unpatched_at_read J _ i,
        gidney_adder_forward_faithful_full_applyNat, gidney_final_cx_cascade_applyNat,
        gidney_adder_forward_faithful_full_reverse_applyNat]
  · rw [patched_full_reverse_eq_unpatched_at_target J _ i,
        gidney_adder_forward_faithful_full_applyNat, gidney_final_cx_cascade_applyNat,
        gidney_adder_forward_faithful_full_reverse_applyNat]

/-! ## §3 ★★★★★ `prepareConstRead` IS POINTWISE — the companion of `ConstAdders` §10

§2 is an equation AT ONE WIRE, and the conjugation applies a further gate on top of it.  To push a
one-wire equation through that gate, the gate must not READ any other wire — which is true of a
product of `X`s and is what `Ptw` names.  `ConstAdders` §10 proved the sibling fact (`Frames` — it
does not WRITE the record band) by the same induction; this is the read-side half. -/

def Ptw (F : BasisFn → BasisFn) : Prop := ∀ X Y q, X q = Y q → F X q = F Y q

theorem Ptw_comp (F G : BasisFn → BasisFn) (hF : Ptw F) (hG : Ptw G) :
    Ptw (fun f => G (F f)) := fun X Y q h => hG _ _ q (hF X Y q h)

theorem Ptw_applyNat_I : Ptw (Gate.applyNat Gate.I) := fun _ _ _ h => h

theorem Ptw_applyNat_X (w : Nat) : Ptw (Gate.applyNat (Gate.X w)) := by
  intro X Y q h
  simp only [Gate.applyNat_X]
  by_cases hq : q = w
  · subst hq; rw [update_eq, update_eq, h]
  · rw [update_neq _ _ _ _ hq, update_neq _ _ _ _ hq]; exact h

theorem Ptw_prepareConstRead : ∀ (n c : Nat), Ptw (Gate.applyNat (prepareConstRead n c)) := by
  intro n
  induction n with
  | zero => intro _; exact fun _ _ _ h => h
  | succ p ih =>
      intro c
      have hstep : Ptw
          (Gate.applyNat (if c.testBit p then Gate.X (read_idx p) else Gate.I)) := by
        by_cases hb : c.testBit p
        · rw [if_pos hb]; exact Ptw_applyNat_X (read_idx p)
        · rw [if_neg hb]; exact Ptw_applyNat_I
      -- ⚠ BOTH factors must be given: with `_ _` the higher-order unifier takes the
      --   trivial solution `F := fun f => f` and the composite fails to type-check.
      exact Ptw_comp (Gate.applyNat (prepareConstRead p c))
        (Gate.applyNat (if c.testBit p then Gate.X (read_idx p) else Gate.I)) (ih c) hstep

/-! ## §4 ★★★★★★★ `addConstNoCarry`'s DATA MAP **IS** `addConstGate`

`MxLC_addConstNoCarry`'s data map, verbatim, on the left.  Every step is a citation:

    maAddConstG_applyNat        `gidney_modadd.prog`'s SAME conjugation over the unmeasured adder
                                is `addConstGate` — proved, and stated at `m+2` for the same reason
    Ptw_prepareConstRead        push the one-wire equation through the outer `prepConst`
    ncAll_eq_vAll_off_carry     `ConstAdders` §8 — the `.prog` map IS `vAll`
    vAll_eq_gidAdderG_off_carry §2 — and `vAll` IS the unmeasured adder

⚠ The inner `prepConst` needs NO congruence: it is applied to the same `f` on both sides, so it is
the argument, not a step. -/

theorem addConstAll_eq_addConstGate_off_carry (J D : Nat) (f : BasisFn) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    Gate.applyNat (prepareConstRead (J + 2) D)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareConstRead (J + 2) D) f))))) q
      = Gate.applyNat (addConstGate (J + 2) D) f q := by
  rw [← maAddConstG_applyNat J D f]
  show _ = Gate.applyNat (prepareConstRead (J + 2) D)
      (Gate.applyNat (gidAdderG (J + 2))
        (Gate.applyNat (prepareConstRead (J + 2) D) f)) q
  refine Ptw_prepareConstRead (J + 2) D _ _ q ?_
  rw [ncAll_eq_vAll_off_carry J _ q hq]
  exact vAll_eq_gidAdderG_off_carry J _ q hq

/-! ## §5 ★★★★★★ AND ON THE ADDER'S INPUT SHAPE, THE TARGET REGISTER HOLDS `(x + d) mod 2^W`

`addConstGate_state_eq_general` is the arithmetic — proved in
`Arithmetic/ModularAdder/Gidney/ForwardFaithfulness/`.  This states it about the `.prog` map. -/

theorem adder_input_F_target (n b i : Nat) (hi : i < n) :
    adder_input_F n 0 b (target_idx i) = b.testBit i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  show (match (3 * i + 1) % 3 with
        | 0 => decide ((3 * i + 1) / 3 < n) && Nat.testBit 0 ((3 * i + 1) / 3)
        | 1 => decide ((3 * i + 1) / 3 < n) && b.testBit ((3 * i + 1) / 3)
        | _ => false) = _
  rw [h1, h2]
  simp [hi]

theorem addConstAll_target_bit (J D x i : Nat) (hD : D < 2 ^ (J + 2))
    (hx : x < 2 ^ (J + 2)) (hi : i < J + 2) :
    Gate.applyNat (prepareConstRead (J + 2) D)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareConstRead (J + 2) D)
            (adder_input_F (J + 2) 0 x)))))) (target_idx i)
      = ((x + D) % 2 ^ (J + 2)).testBit i := by
  have hq : ∀ m, target_idx i ≠ carry_idx m := by
    intro m; unfold target_idx carry_idx; omega
  rw [addConstAll_eq_addConstGate_off_carry J D _ (target_idx i) hq,
      addConstGate_state_eq_general (J + 2) D x (by omega) hD hx]
  exact adder_input_F_target (J + 2) _ i hi

/-! ## §6 ★★★★★★ `Ptw` IS TOO STRONG FOR THE MASKED PREP — `CngOC` IS THE RIGHT NOTION

`conditionalAddPNC` is the SAME conjugation as `addConstNoCarry` with `prepMaskedP` in place of
`prepConst`, so §4 ought to transport verbatim.  It does not, and the reason is exact:

    prepareConstRead        `Gate.X (read_idx k)`            reads ONLY the wire it writes
    prepareMaskedConstRead  `Gate.CX flag (read_idx k)`      ALSO reads the FLAG

So the masked prep is NOT `Ptw`, and §3 cannot carry it.  What it IS is a map that preserves
AGREEMENT OFF THE CARRIES -- which is all §4 ever needed, because `ncAll_eq_vAll_off_carry` and §2
both hold at EVERY non-carry wire, not just at the one being read.

★ `CngOC` is therefore the notion §3 should have used, and `CngOC_of_Ptw` keeps §3 as a special
case rather than a rival.  The only side condition is that the FLAG is not a carry wire -- which
for `gLoop2Step`'s `conditionalAddPNC(n, 3*n+1, ...)` is `3*n+1 != 3*m+2`, true for every `m`. -/

def CngOC (F : BasisFn → BasisFn) : Prop :=
  ∀ X Y : BasisFn, (∀ q, (∀ m, q ≠ carry_idx m) → X q = Y q) →
    ∀ q, (∀ m, q ≠ carry_idx m) → F X q = F Y q

theorem CngOC_of_Ptw (F : BasisFn → BasisFn) (h : Ptw F) : CngOC F :=
  fun X Y hXY q hq => h X Y q (hXY q hq)

theorem CngOC_comp (F G : BasisFn → BasisFn) (hF : CngOC F) (hG : CngOC G) :
    CngOC (fun f => G (F f)) := fun X Y hXY => hG _ _ (hF X Y hXY)

theorem CngOC_applyNat_I : CngOC (Gate.applyNat Gate.I) := fun _ _ h => h

theorem CngOC_applyNat_CX (ctl tgt : Nat) (hctl : ∀ m, ctl ≠ carry_idx m) :
    CngOC (Gate.applyNat (Gate.CX ctl tgt)) := by
  intro X Y hXY q hq
  simp only [Gate.applyNat_CX]
  by_cases hqt : q = tgt
  · subst hqt
    rw [update_eq, update_eq, hXY q hq, hXY ctl hctl]
  · rw [update_neq _ _ _ _ hqt, update_neq _ _ _ _ hqt]
    exact hXY q hq

/-- ★★★★★ the masked prep preserves off-carry agreement, provided its FLAG is not a carry. -/
theorem CngOC_prepareMaskedConstRead (flag : Nat) (hflag : ∀ m, flag ≠ carry_idx m) :
    ∀ (n N : Nat), CngOC (Gate.applyNat (prepareMaskedConstRead n N flag)) := by
  intro n
  induction n with
  | zero => intro _; exact fun _ _ h => h
  | succ p ih =>
      intro N
      have hstep : CngOC
          (Gate.applyNat (if N.testBit p then Gate.CX flag (read_idx p) else Gate.I)) := by
        by_cases hb : N.testBit p
        · rw [if_pos hb]; exact CngOC_applyNat_CX flag (read_idx p) hflag
        · rw [if_neg hb]; exact CngOC_applyNat_I
      exact CngOC_comp (Gate.applyNat (prepareMaskedConstRead p N flag))
        (Gate.applyNat (if N.testBit p then Gate.CX flag (read_idx p) else Gate.I)) (ih N) hstep

/-! ## §7 ★★★★★★★ `conditionalAddPNC`'s DATA MAP **IS** `conditionalAddConstGate`

§4's mirror, and the proof is the same four citations with `CngOC` doing what `Ptw` did.  Note
what is NOT needed: no hypothesis on where the flag sits relative to the adder's band.  The flag
placement only becomes a question at the NAT reading -- see §8. -/

theorem condAddAll_eq_condAddGate_off_carry (J P flag : Nat)
    (hflag : ∀ m, flag ≠ carry_idx m) (f : BasisFn) (q : Nat)
    (hq : ∀ m, q ≠ carry_idx m) :
    Gate.applyNat (prepareMaskedConstRead (J + 2) P flag)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareMaskedConstRead (J + 2) P flag) f))))) q
      = Gate.applyNat (conditionalAddConstGate (J + 2) P flag) f q := by
  rw [← maCondAddG_applyNat J P flag f]
  show _ = Gate.applyNat (prepareMaskedConstRead (J + 2) P flag)
      (Gate.applyNat (gidAdderG (J + 2))
        (Gate.applyNat (prepareMaskedConstRead (J + 2) P flag) f)) q
  refine CngOC_prepareMaskedConstRead flag hflag (J + 2) P _ _ ?_ q hq
  intro q' hq'
  rw [ncAll_eq_vAll_off_carry J _ q' hq']
  exact vAll_eq_gidAdderG_off_carry J _ q' hq'

/-- and `gLoop2Step`'s own flag discharges §7's side condition outright. -/
theorem gLoop2Step_flag_not_carry (n : Nat) : ∀ m, 3 * n + 1 ≠ carry_idx m := by
  intro m; unfold carry_idx; omega

/-! ## §8 ✅ RESOLVED (2026-08-28) — `BQAlgo.condAddGate_state_eq_tight`

⚠⚠ WHAT FOLLOWS IS THE ORIGINAL BLOCKER NOTE, KEPT BECAUSE THE DIAGNOSIS WAS RIGHT AND THE ROUTE
IT PREDICTED IS NOT THE ONE THAT WORKED.  The fix did NOT weaken the five lemmas under `hflagIdx`.
It observed instead that at a KNOWN flag value the masked prep IS the unmasked one
(`masked_is_const_flag_true` / `masked_is_id_flag_false`), which collapses the conditional gate
onto `addConstGate` -- whose `_state_eq_general` carries no flag hypothesis at all.  The only
place the tight `WellTyped (3*bits)` is needed is the final commute, and
`RippleCarryAdder/UncomputeCascade/WellTypedTight.lean` supplies it (the adder's span is exactly
`3*bits`, measured).  ★ So "two of the five are unchecked" never had to be settled.

--- original note follows ---

## §8 (was) ⚠⚠⚠ THE NAT READING OF §7 IS **BLOCKED**, AND ON A HYPOTHESIS THAT IS OFF BY ONE

§5 read `addConstGate`'s target register through `addConstGate_state_eq_general`, which carries no
constraint beyond `x, D < 2^bits`.  The conditional mirror, `conditionalAddConstGate_state_eq`,
carries one more:

    hflagIdx : adder_n_qubits bits <= flagIdx        i.e.  3*bits + 2 <= flagIdx

and `gLoop2Step` calls `conditionalAddPNC(n, 3*n+1, ...)`, so `bits = n` and `flagIdx = 3*n+1`.
**ONE BELOW THE BOUND.**  That is not an accident of our port: the flag IS `target_idx n`, the very
bit `l2fix` tests, so it necessarily sits inside `adder_n_qubits n`.

⚠ THE BOUND LOOKS CONSERVATIVE, NOT NECESSARY -- but that is a hypothesis, not a finding:

  * `conditionalAddConstGate_preserves_above_not_flag` already needs only `3 * bits <= p`.
  * `prepareMaskedConstRead_yields_input_F` -- the substantive step, masked prep at a KNOWN flag
    value IS the unmasked prep -- needs only `∀ j < bits, flagIdx ≠ read_idx j`, and `3*n+1` is
    never `3*j`.
  * `Gate.WellTyped (flagIdx + 1) ...`, the first conjunct of `conditionalAddConstGate_clean`,
    holds at `flagIdx = 3*n+1` exactly (`3*n+2 = adder_n_qubits n`).

So the route is: re-assemble `_state_eq` at `3*bits + 1 <= flagIdx` via
`applyNat_commute_update_above_dim` + `addConstGate_state_eq_general`, which needs the patched
adder at `Gate.WellTyped (3*bits)` -- TIGHTER than the shipped
`gidney_adder_full_faithful_no_measurement_patched_wellTyped`, which is stated at
`adder_n_qubits bits`.  Three sub-gate `wellTyped` lemmas would have to be restated.

⚠⚠ DO NOT ASSUME THE WEAKENING GOES THROUGH -- five lemmas carry `hflagIdx` and only three have
been checked.  Numerical evidence is also NOT available by the usual route: `conditionalAddConstGate`
is built from `gidney_adder_full_faithful_no_measurement_patched`, which `#eval` cannot compute in
reasonable time (see the note in §V).  Test it through `maCondAddG` instead -- proved equal by
`maCondAddG_applyNat` and built from the corpus `gidAdderG`, which does evaluate. -/

/-! ## §9 ★★★★★★★ OFF THE **IN-BAND** CARRIES — the form a real flag placement needs

§2 and §7 exclude EVERY carry index.  That is stronger than the truth and, where it matters,
UNUSABLE: `gidneyModAddBack` puts its flag at `3*(J+2)+2`, which IS `carry_idx (J+2)` — one slot
above the width-`J+2` adder — so §7's `hflag` is unsatisfiable there and the row cannot use it.

★ The two maps also agree ABOVE the band, because both FIX it: `Frm_vAll` on one side and the
patched adder's `preserves_above` on the other.  So the honest exclusion is `m < J+2`, and §9
is what a measuring row over this gadget actually consumes.

⚠ `CngOCW` is `CngOC` with the same widening.  It has to be a separate definition, not a
corollary: the quantifier that changed is inside the HYPOTHESIS as well as the conclusion, so
`CngOC W` neither implies nor follows from it. -/

theorem vAll_eq_gidAdderG_off_band (J : Nat) (f : BasisFn) (q : Nat)
    (hq : ∀ m, m < J + 2 → q ≠ carry_idx m) :
    vAll J f q = Gate.applyNat (gidAdderG (J + 2)) f q := by
  by_cases hb : 3 * (J + 2) ≤ q
  · rw [Frm_vAll J f q hb, gidAdderG_applyNat J f,
        gidney_adder_full_faithful_no_measurement_patched_preserves_above (J + 2) f q hb]
  · refine vAll_eq_gidAdderG_off_carry J f q (fun m => ?_)
    rcases Nat.lt_or_ge m (J + 2) with h | h
    · exact hq m h
    · unfold carry_idx; omega

def CngOCW (W : Nat) (F : BasisFn → BasisFn) : Prop :=
  ∀ X Y : BasisFn, (∀ q, (∀ m, m < W → q ≠ carry_idx m) → X q = Y q) →
    ∀ q, (∀ m, m < W → q ≠ carry_idx m) → F X q = F Y q

theorem CngOCW_comp (W : Nat) (F G : BasisFn → BasisFn) (hF : CngOCW W F) (hG : CngOCW W G) :
    CngOCW W (fun f => G (F f)) := fun X Y hXY => hG _ _ (hF X Y hXY)

theorem CngOCW_applyNat_I (W : Nat) : CngOCW W (Gate.applyNat Gate.I) := fun _ _ h => h

theorem CngOCW_applyNat_CX (W ctl tgt : Nat) (hctl : ∀ m, m < W → ctl ≠ carry_idx m) :
    CngOCW W (Gate.applyNat (Gate.CX ctl tgt)) := by
  intro X Y hXY q hq
  simp only [Gate.applyNat_CX]
  by_cases hqt : q = tgt
  · subst hqt
    rw [update_eq, update_eq, hXY q hq, hXY ctl hctl]
  · rw [update_neq _ _ _ _ hqt, update_neq _ _ _ _ hqt]
    exact hXY q hq

theorem CngOCW_prepareMaskedConstRead (W flag : Nat)
    (hflag : ∀ m, m < W → flag ≠ carry_idx m) :
    ∀ (n N : Nat), CngOCW W (Gate.applyNat (prepareMaskedConstRead n N flag)) := by
  intro n
  induction n with
  | zero => intro _; exact fun _ _ h => h
  | succ p ih =>
      intro N
      have hstep : CngOCW W
          (Gate.applyNat (if N.testBit p then Gate.CX flag (read_idx p) else Gate.I)) := by
        by_cases hb : N.testBit p
        · rw [if_pos hb]; exact CngOCW_applyNat_CX W flag (read_idx p) hflag
        · rw [if_neg hb]; exact CngOCW_applyNat_I W
      exact CngOCW_comp W (Gate.applyNat (prepareMaskedConstRead p N flag))
        (Gate.applyNat (if N.testBit p then Gate.CX flag (read_idx p) else Gate.I)) (ih N) hstep

/-- ★★★★★★★ §7, with the exclusion narrowed to the carries the adder actually owns. -/
theorem condAddAll_eq_condAddGate_off_band (J P flag : Nat)
    (hflag : ∀ m, m < J + 2 → flag ≠ carry_idx m) (f : BasisFn) (q : Nat)
    (hq : ∀ m, m < J + 2 → q ≠ carry_idx m) :
    Gate.applyNat (prepareMaskedConstRead (J + 2) P flag)
        (vMFirst (vRevSeg J J (vCas (J + 2) (vFwd J
          (Gate.applyNat (prepareMaskedConstRead (J + 2) P flag) f))))) q
      = Gate.applyNat (conditionalAddConstGate (J + 2) P flag) f q := by
  rw [← maCondAddG_applyNat J P flag f]
  show _ = Gate.applyNat (prepareMaskedConstRead (J + 2) P flag)
      (Gate.applyNat (gidAdderG (J + 2))
        (Gate.applyNat (prepareMaskedConstRead (J + 2) P flag) f)) q
  refine CngOCW_prepareMaskedConstRead (J + 2) flag hflag (J + 2) P _ _ ?_ q hq
  intro q' hq'
  rw [ncAll_eq_vAll_off_band J _ q' hq']
  exact vAll_eq_gidAdderG_off_band J _ q' hq'

/-- `gidneyModAddBack`'s flag IS `carry_idx (J+2)` — excluded by §7, admitted by §9. -/
theorem modAddBack_flag_off_band (J : Nat) :
    ∀ m, m < J + 2 → 3 * (J + 2) + 2 ≠ carry_idx m := by
  intro m hm; unfold carry_idx; omega

/-! ## §V ANTI-VACUITY — the two hypotheses, each refuted when dropped

★ **CONTROL 1 — "OFF THE CARRIES" IS LOAD-BEARING ON HALF OF ALL STATES.**  `vAll` is the MEASURED
adder and `gidAdderG` the PATCHED unitary one; at width 2 they disagree at carry wire `2` on 32 of
the 64 basis states — exactly those with wire `2` set.  So §2 without `hq` is not merely unproved,
it is FALSE, and §4 and §5 inherit the restriction honestly.  (Found by `#eval` over all 64 states;
one witness is pinned below so the file itself carries the refutation.)

★ **CONTROL 2 — §3 IS NOT A COROLLARY OF `ConstAdders` §10.**  `Frames` says a map does not WRITE
the band; `Ptw` says it does not READ another wire.  `frameNotPtw` below is `Frames 2` and not
`Ptw`, so the two are independent and §3 had to be proved.

★ **CONTROL 3 — §1's HYPOTHESIS IS EXACTLY WHAT MAKES IT TRUE.**  A carry wire is neither a read
nor a target, so the conclusion fails at `q = 2` without `hq`. -/

section AntiVacuity

/-- CONTROL 1.  Wire `2` is `carry_idx 0`, and the two maps differ there. -/
example : vAll 0 (fun p => decide (p = 2)) 2
    ≠ Gate.applyNat (gidAdderG 2) (fun p => decide (p = 2)) 2 := by decide

/-- CONTROL 2.  Reads wire `1` into wire `0` — frames the band `[2, ∞)`, but is not pointwise. -/
def frameNotPtw : BasisFn → BasisFn := fun f q => if q = 0 then (f 0 && f 1) else f q

example : Frames 2 frameNotPtw := by
  intro g s b hs
  funext q
  show (if q = 0 then (update g s b 0 && update g s b 1) else update g s b q)
      = update (fun p => if p = 0 then (g 0 && g 1) else g p) s b q
  simp only [update]
  have h0 : (0 : Nat) ≠ s := by omega
  have h1 : (1 : Nat) ≠ s := by omega
  by_cases hq0 : q = 0
  · subst hq0; simp [h0, h1]
  · by_cases hqs : q = s
    · subst hqs; simp [hq0]
    · simp [hq0, hqs]

example : ¬ Ptw frameNotPtw := by
  intro h
  have := h (fun p => decide (p = 0)) (fun _ => true) 0 (by decide)
  revert this
  decide

/-- CONTROL 3.  Drop `hq` and §1 is false at the first carry wire. -/
example : ¬ (∃ i, 2 = read_idx i ∨ 2 = target_idx i) := by
  rintro ⟨i, h | h⟩ <;> simp only [read_idx, target_idx] at h <;> omega

end AntiVacuity

end FormalRV.Audit.Gidney2025.AddConstIsAddition
