import FormalRV.Audit.Textbook.Semantic.Composition.Proof.SwapRows

/-!
# The modular adder `cAddModN`

The parse of `cAddModN` and its four sub-gadget commands, the Beauregard arithmetic that is its only
real mathematics, the state normalisation that turns readings into a state map, the five statements
of its body as state maps and their composition, and the row `cAddModN_correct`; then the bridge to
`FormalRV/Arithmetic/ModMult/` (a shape identity) and the guard and the ascending fold as gates.
-/

open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §N.20 `cAddModN`, obligation 1 of 4 — the corpus's deepest parse

```
gadget cAddModN[q: 4*bits + 3](bits, base, N, cst, ctrl, flag):
  if not cst = 0:
    condAdd(bits, base, cst, ctrl) @ id()
    compareConst(bits, base, N, flag) @ id()
    condSub(bits, base, N, flag) @ id()
    ctrlCompare(bits, base, cst, ctrl, flag) @ id()
    CX(ctrl, flag)
```

Five statements, four of them composites that are themselves multi-statement, under a
compile-time branch; the lowering is four `toBaseCom_seq` plus four pin quotes.  Every pin is an
existing one, general in environment, arguments and fuel, so this parse needs no new machinery.

The fuel budget is the only delicate part.  `.seq` decrements and the body is right-nested, so
from an outer `F+19` the five statements land at `F+16, F+15, F+14, F+13, F+13`, and the `ite`
costs one on top of the call.  `ctrlCompare` needs `+13` and `compareConst` `+13`, which is what
forces `+19` rather than something smaller.

The guard parses as `ite (isZero cst) skip (chain)`: the true branch is the empty circuit, so the
two branches are `cskip` and the chain, in that order.  At a symbolic `cst` it does not reduce:
`by_cases` then `elab_ite`, the `prepConst` recipe.

This is obligation 1 of the four (circuit).  Obligation 2 (semantics) is free via §13.
Obligations 3–4 (§N.21–§N.24) use each sub-gadget's basis action as a standalone lemma, since a
`specTriple` is not composable, plus the Beauregard uncompute argument; see `TRANSPLANT.md`.

`ccCX_lower` is `cxLit_lower_G` at one fixed control. -/

/-! ## the four sub-gadget commands, named -/

noncomputable abbrev cmCondAdd (dim bits B C CT : Nat) : BaseCom dim :=
  Com.useq (caPM dim B C CT bits)
    (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B)) (caPM dim B C CT bits))

noncomputable abbrev cmCompare (dim bits B N FL : Nat) : BaseCom dim :=
  Com.useq (gateCom dim (ccPrep bits B N))
    (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
      (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
        (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
          (gateCom dim (ccPrep bits B N)))))

noncomputable abbrev cmCtrlCompare (dim bits B C CT FL : Nat) : BaseCom dim :=
  Com.useq (caPM dim B (2^bits - C) CT bits)
    (Com.useq (gateCom dim (cuccaro_maj_chain bits B))
      (Com.useq (Com.embedU (BaseUCom.CNOT (B + 2*bits) FL))
        (Com.useq (gateCom dim (cuccaro_maj_chain_inv bits B))
          (caPM dim B (2^bits - C) CT bits))))

/-! ## The lowering -/

theorem cAddModN_lower_G (dim bits B N C CT FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) env
        (Circ.call "cAddModN"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (if C = 0 then Com.cskip
              else Com.useq (cmCondAdd dim bits B C CT)
                (Com.useq (cmCompare dim bits B N FL)
                  (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
                    (Com.useq (cmCtrlCompare dim bits B C CT FL)
                      (Com.embedU (BaseUCom.CNOT CT FL)))))) := by
  show (FormalRV.QParam.elabAt shGadgets [] (F+18) env
          (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip
            (Circ.seq
              (Circ.call "condAdd"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT] MapExpr.idM)
              (Circ.seq
                (Circ.call "compareConst"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM)
                (Circ.seq
                  (Circ.call "condSub"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM)
                  (Circ.seq
                    (Circ.call "ctrlCompare"
                      [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
                      MapExpr.idM)
                    (Circ.CX (GExpr.lit CT) (GExpr.lit FL)))))))).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_ite]
  by_cases hC : C = 0
  · rw [ite_eq_left (show (GPred.isZero (GExpr.lit C)).eval env [] = true by simp [GPred.eval, nexpr_eval, hC]), ite_eq_left hC]
    rfl
  · rw [ite_eq_right (show ¬ ((GPred.isZero (GExpr.lit C)).eval env [] = true) by simp [GPred.eval, nexpr_eval, hC]),
        ite_eq_right hC]
    show (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+16) env
              (Circ.call "condAdd"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT] MapExpr.idM))
            (Circ.seq
              (FormalRV.QParam.elabAt shGadgets [] (F+15) env
                (Circ.call "compareConst"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+14) env
                  (Circ.call "condSub"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL] MapExpr.idM))
                (Circ.seq
                  (FormalRV.QParam.elabAt shGadgets [] (F+13) env
                    (Circ.call "ctrlCompare"
                      [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
                      MapExpr.idM))
                  (FormalRV.QParam.elabAt shGadgets [] (F+13) env
                    (Circ.CX (GExpr.lit CT) (GExpr.lit FL))))))).toBaseCom [] dim venv 0 = _
    exact toBaseCom_seq [] venv 0 _ _ _ _ (condAdd_lower_G dim bits B C CT (F+5) env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _ (compareConst_lower_G dim bits B N FL (F+2) env venv)
        (toBaseCom_seq [] venv 0 _ _ _ _ (condSub_lower_G dim bits B N FL (F+2) env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _
            (ctrlCompare_lower_G dim bits B C CT FL F env venv)
            (cxLit_lower_G dim CT FL (F+12) env venv))))

/-! ## §N.21 `cAddModN`'s mathematics — the content of obligations 3–4

§N.20 discharges the circuit obligation.  This section proves the part of the remaining two that
is not plumbing: the Beauregard argument that the accumulator lands on `(u + d*cst) % N` and the
flag returns to zero.  The second half matters most: a flag left dirty is not an uncompute.

The state plumbing — each of the five statements' basis action at the shared state shape
`update (update (cuccaro_input_F B false 0 v) flag bf) ctrl bd`, needed because a `specTriple` is
not composable (§13) — is §N.22–§N.24. -/

/-! ## the beauregard arithmetic — `cAddModN`'s only real mathematics -/

/-- **THE MODULAR ADDER'S CORRECTNESS, AS PURE ARITHMETIC.**

`cAddModN` runs `acc += d*cst`, `flag ^= (acc ≥ N)`, `acc -= N if flag`, `flag ^= d*(acc ≥ cst)`,
`flag ^= d`.  This says the accumulator ends at `(u + d*cst) % N` AND the flag ends at ZERO —
the second half is the whole point, because a flag left dirty is not an uncompute.

Every hypothesis is load-bearing and each comes from the block's own `requires`/binders:
`2*N ≤ 2^bits` is what stops the FIRST addition wrapping (`u + d*cst < 2N ≤ 2^bits`), and
`cst < N` together with `u < N` is what makes the flag cancel — with `cst ≥ N` the
`ctrlCompare` step reads the wrong side of the comparison and the flag survives. -/
theorem cAddModN_arith (bits N C u : Nat) (bd : Bool)
    (hN : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N) (hu : u < N) :
    ((u + (if bd then 1 else 0)*C) % 2^bits
        + (if decide (N ≤ (u + (if bd then 1 else 0)*C) % 2^bits) then 1 else 0)
          * (2^bits - N)) % 2^bits
      = (u + (if bd then 1 else 0)*C) % N
    ∧ xor (xor (decide (N ≤ (u + (if bd then 1 else 0)*C) % 2^bits))
            (bd && decide (C ≤
              ((u + (if bd then 1 else 0)*C) % 2^bits
                + (if decide (N ≤ (u + (if bd then 1 else 0)*C) % 2^bits) then 1 else 0)
                  * (2^bits - N)) % 2^bits))) bd = false := by
  -- the FIRST addition does not wrap
  have hsum : u + (if bd then 1 else 0)*C < 2^bits := by
    cases bd
    · simp; omega
    · simp; omega
  have hv1 : (u + (if bd then 1 else 0)*C) % 2^bits = u + (if bd then 1 else 0)*C :=
    Nat.mod_eq_of_lt hsum
  rw [hv1]
  set a := u + (if bd then 1 else 0)*C with ha
  have haN : a < 2*N := by
    rw [ha]; cases bd
    · simp; omega
    · simp; omega
  by_cases hge : N ≤ a
  · -- the conditional subtraction FIRES
    rw [ite_eq_left (by simp [hge]), Nat.one_mul,
        show a + (2^bits - N) = (a - N) + 2^bits from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - N < 2^bits)]
    refine ⟨?_, ?_⟩
    · rw [show a % N = a - N from by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]]
    · rw [decide_eq_true hge]
      cases bd with
      | false =>
          -- `bd = false` forces `a = u < N`, contradicting `hge`
          exfalso; rw [ha] at hge; simp at hge; omega
      | true => rw [show decide (C ≤ a - N) = false from by
                      rw [decide_eq_false_iff_not]
                      rw [ha]; simp; omega]
                rfl
  · -- no subtraction
    rw [ite_eq_right (by simp [hge]), Nat.zero_mul, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega : a < 2^bits)]
    refine ⟨(Nat.mod_eq_of_lt (by omega : a < N)).symm, ?_⟩
    rw [decide_eq_false (by simpa using! hge)]
    cases bd with
    | false => rfl
    | true =>
        rw [show decide (C ≤ a) = true from by
              rw [decide_eq_true_iff, ha]; simp]
        rfl

/-! ## §N.22 State normalisation — turning readings into a state map

§13 says the composable unit is the basis ACTION, and §N.21 supplies the mathematics; what was
missing between them is that the prior design gives its results as READINGS (`cuccaro_target_val`,
`cuccaro_read_val`, the carry) rather than as an equation between STATES.  A composite cannot
consume three numbers — the next statement takes a state.

`prep_normalises` and `adder_normalises` close that gap: each maps one `cuccaro_input_F` to
another, so a whole `condAdd` chain collapses to an arithmetic step on `(a, b)`.  Both are proved
by `funext` over `input_F_cases` — every wire is the carry, an odd (`b`) wire, an even (`a`) wire,
or outside the block, and there is no fifth case.

`prep_normalises` is used TWICE per `condAdd`, in opposite directions: to LOAD (`a: 0 → K`) and
to CLEAR (`a: K → 0`).  Both are the same lemma because the gate XORs — `K ^^^ K = 0` is the
uncompute. -/

/-- off the block, `cuccaro_input_F` is `false` — for ANY `a`, `b` under `2^bits`. -/
theorem input_F_out (B bits a b q : Nat) (ha : a < 2^bits) (hb : b < 2^bits)
    (hout : q < B ∨ B + 2*bits + 1 ≤ q) :
    cuccaro_input_F B false a b q = false := by
  rcases hout with h | h
  · simp [cuccaro_input_F, h]
  · have h1 : ¬ (q < B) := by omega
    have h2 : ¬ (q - B = 0) := by omega
    simp only [cuccaro_input_F, ite_eq_right h1, h2, ite_false]
    by_cases h3 : (q - B) % 2 = 1
    · rw [ite_eq_left h3]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [ite_eq_right h3]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))

/-- every wire is the carry, an odd (`b`) wire, an even (`a`) wire, or outside the block. -/
theorem input_F_cases (B bits q : Nat) :
    q < B ∨ q = B ∨ (∃ j, j < bits ∧ q = B + 2*j + 1) ∨ (∃ j, j < bits ∧ q = B + 2*j + 2)
      ∨ B + 2*bits + 1 ≤ q := by
  by_cases h1 : q < B
  · exact Or.inl h1
  by_cases h2 : q = B
  · exact Or.inr (Or.inl h2)
  by_cases h3 : B + 2*bits + 1 ≤ q
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  by_cases hpar : (q - B) % 2 = 1
  · exact Or.inr (Or.inr (Or.inl ⟨(q - B - 1) / 2, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(q - B - 2) / 2, by omega, by omega⟩)))

/-- **THE PREPARE GATE, NORMALISED.**  `cuccaro_prepareConstRead` XORs the constant into the
    `a` register and touches nothing else, so it maps one `cuccaro_input_F` to another.  This is
    what lets a `condAdd`-shaped chain be read as a STATE MAP rather than a per-cell argument —
    and it is used twice per `condAdd`: once to LOAD (`a = 0 → K`) and once to CLEAR
    (`a = K → 0`), since `K ^^^ K = 0`. -/
theorem prep_normalises (bits B K a b : Nat) (hK : K < 2^bits) (ha : a < 2^bits)
    (hb : b < 2^bits) :
    Gate.applyNat (cuccaro_prepareConstRead bits B K) (cuccaro_input_F B false a b)
      = cuccaro_input_F B false (a ^^^ K) b := by
  have hxor : a ^^^ K < 2^bits := Nat.xor_lt_two_pow ha hK
  funext q
  rcases input_F_cases B bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [cuccaro_prepareConstRead_at_other bits B K q (fun i hi => by omega),
        input_F_out B bits a b q ha hb (Or.inl h),
        input_F_out B bits (a ^^^ K) b q hxor hb (Or.inl h)]
  · rw [h, cuccaro_prepareConstRead_at_other bits B K B (fun i hi => by omega),
        cuccaro_input_F_at_c_in, cuccaro_input_F_at_c_in]
  · rw [cuccaro_prepareConstRead_at_other bits B K _ (fun i hi => by omega),
        cuccaro_input_F_at_b, cuccaro_input_F_at_b]
  · rw [cuccaro_prepareConstRead_at_read bits B K j hj,
        cuccaro_input_F_at_a, cuccaro_input_F_at_a, Nat.testBit_xor]
  · rw [cuccaro_prepareConstRead_at_other bits B K q (fun i hi => by omega),
        input_F_out B bits a b q ha hb (Or.inr h),
        input_F_out B bits (a ^^^ K) b q hxor hb (Or.inr h)]

/-- **THE ADDER, NORMALISED.**  `cuccaro_adder_correct_full` gives three READINGS (target,
    read register, carry); this turns them into ONE state equation, which is what a composite
    needs — the next statement consumes a STATE, not three numbers. -/
theorem adder_normalises (bits B a b : Nat) (ha : a < 2^bits) (hb : b < 2^bits) :
    Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false a b)
      = cuccaro_input_F B false a ((a + b) % 2^bits) := by
  have hmod : (a + b) % 2^bits < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  have hfull := cuccaro_adder_correct_full bits B a b ha hb
  funext q
  rcases input_F_cases B bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · rw [cuccaro_n_bit_adder_full_frame_below bits B _ q h,
        input_F_out B bits a b q ha hb (Or.inl h),
        input_F_out B bits a ((a+b) % 2^bits) q ha hmod (Or.inl h)]
  · subst h
    rw [hfull.2.2.2, cuccaro_input_F_at_c_in]
  · rw [cuccaro_input_F_at_b]
    have hT := cuccaro_target_val_testBit bits B
      (Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false a b)) j hj
    rw [hfull.2.1] at hT
    exact hT.symm
  · rw [cuccaro_input_F_at_a]
    have hR := cuccaro_read_val_testBit bits B
      (Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false a b)) j hj
    rw [hfull.2.2.1] at hR
    exact hR.symm
  · rw [cuccaro_n_bit_adder_full_frame_above bits B _ q h,
        input_F_out B bits a b q ha hb (Or.inr h),
        input_F_out B bits a ((a+b) % 2^bits) q ha hmod (Or.inr h)]

/-! ## the `condAdd` step -/

/-- **`condAdd` AS A STATE MAP** — the template every `cAddModN` statement follows.

**THE CONTROL AND THE SPECTATOR ARE BOTH PARAMETERS, and that is not cosmetic.**  Inside
`cAddModN` the two off-block wires SWAP ROLES: `condAdd(…, ctrl)` is controlled by `ctrl` with
`flag` a spectator, and `condSub(…, flag)` is the SAME gadget controlled by `flag` with `ctrl` a
spectator.  A lemma that fixed either wire would serve one statement and not the other.

The spectator can only be pulled out through the two `Gate`s (§12d); it CANNOT be pulled out
through `pmF`, because `pmF` READS its control wire — that is what `pmF_eq_prep` is for, and it
must be applied BEFORE any update is moved. -/
theorem condAdd_step (bits B C W1 W2 v : Nat) (b1 b2 : Bool)
    (hC : C < 2^bits) (hv : v < 2^bits)
    (hW1 : W1 < B ∨ B + 2*bits + 1 ≤ W1)
    (hW2 : W2 < B ∨ B + 2*bits + 1 ≤ W2)
    (hne : W2 ≠ W1) :
    pmF B C W1 bits
      (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (pmF B C W1 bits (update (update (cuccaro_input_F B false 0 v) W1 b1) W2 b2)))
      = update (update (cuccaro_input_F B false 0
          (((if b1 then C else 0) + v) % 2^bits)) W1 b1) W2 b2 := by
  have hKb : (if b1 then C else 0) < 2^bits := by
    by_cases h : b1
    · rw [ite_eq_left h]; exact hC
    · rw [ite_eq_right h]; exact Nat.two_pow_pos bits
  have hmod : ((if b1 then C else 0) + v) % 2^bits < 2^bits :=
    Nat.mod_lt _ (Nat.two_pow_pos bits)
  have hW1b : ∀ i, i < bits → W1 ≠ B + 2*i + 2 := fun i hi => by omega
  have hPw : gWithin B (B + 2*bits + 1)
      (cuccaro_prepareConstRead bits B (if b1 then C else 0)) :=
    prepareConstRead_within B (B + 2*bits + 1) B _ bits (le_refl B) (by omega)
  have hAw : gWithin B (B + 2*bits + 1) (cuccaro_n_bit_adder_full bits B) :=
    cuccaro_adder_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  -- STEP 1 — the controlled prepare LOADS `b1 * C`
  have h1 : pmF B C W1 bits (update (update (cuccaro_input_F B false 0 v) W1 b1) W2 b2)
      = update (update (cuccaro_input_F B false (if b1 then C else 0) v) W1 b1) W2 b2 := by
    rw [pmF_eq_prep B C W1 bits _ hW1b, update_neq _ _ _ _ hne.symm, update_eq,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ W2 b2 hW2,
        applyNat_update_out B (B + 2*bits + 1) _ hPw _ W1 b1 hW1,
        prep_normalises bits B _ 0 v hKb (Nat.two_pow_pos bits) hv, Nat.zero_xor]
  -- STEP 2 — the adder, then STEP 3 — the second prepare CLEARS
  rw [h1, applyNat_update_out B (B + 2*bits + 1) _ hAw _ W2 b2 hW2,
      applyNat_update_out B (B + 2*bits + 1) _ hAw _ W1 b1 hW1,
      adder_normalises bits B _ v hKb hv,
      pmF_eq_prep B C W1 bits _ hW1b, update_neq _ _ _ _ hne.symm, update_eq,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ W2 b2 hW2,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ W1 b1 hW1,
      prep_normalises bits B _ _ _ hKb hKb hmod, Nat.xor_self]

/-! ## §N.23 The other four steps — `cAddModN`'s five statements, all as state maps

With §N.22's `condAdd_step` these are the five, and every one has the same shape: the block is
restored and only the FLAG moves.  `compare_mid` is the part `compareConst` and `ctrlCompare`
SHARE — it stops one statement short, because the two differ in exactly the closing prepare
(`compareConst` closes with an UNCONTROLLED `ccPrep`, `ctrlCompare` with a CONTROLLED `pmF`).

Splitting there is not tidiness: it is what leaves the control's value as the OUTERMOST update,
which is the only reason `pmF_eq_prep` can fire on the closing statement at all.

`rw` picks the FIRST match, and in `ctrlCompare_step` BOTH the inner and the outer `pmF` match
`pmF_eq_prep`.  Pin the inner one by passing its state explicitly, or the rewrite silently lands on
the wrong statement.

`ctrlCompare_step` needs NO case split on the control: the `d = 0` branch comes out as
"compare against `2^bits`", which every `v < 2^bits` fails — the same trick as §N.16. -/

/-- the COMPARE shape, up to but NOT including the closing prepare.

The two users differ ONLY in that last statement — `compareConst` closes with an UNCONTROLLED
`ccPrep`, `ctrlCompare` with a CONTROLLED `pmF` — so the shared part has to stop here.  Splitting
it at this point is what lets `pmF_eq_prep` fire on the closing statement with the control's value
still visible as the OUTERMOST update. -/
theorem compare_mid (bits B M FL CT v : Nat) (bf bd : Bool)
    (hM0 : 0 < M) (hMb : M ≤ 2^bits) (hv : v < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    Gate.applyNat (cuccaro_maj_chain_inv bits B)
      (ccAct B bits FL
        (Gate.applyNat (cuccaro_maj_chain bits B)
          (Gate.applyNat (ccPrep bits B M)
            (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd))))
      = update (update (Gate.applyNat (ccPrep bits B M) (cuccaro_input_F B false 0 v)) FL
          (xor bf (decide (M ≤ v)))) CT bd := by
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B M) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - M) bits (le_refl B) (by omega)
  have hMw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  have hMIw : gWithin B (B + 2*bits + 1) (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)
  rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL bf hFL,
      applyNat_update_out B (B + 2*bits + 1) _ hMw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hMw _ FL bf hFL,
      show Gate.applyNat (cuccaro_maj_chain bits B)
            (Gate.applyNat (ccPrep bits B M) (cuccaro_input_F B false 0 v))
          = Gate.applyNat (cuccaro_compareConstForwardGate bits B M)
              (cuccaro_input_F B false 0 v) from rfl]
  unfold ccAct
  rw [update_neq _ _ _ _ hne.symm, update_eq,
      update_neq _ _ _ _ (show B + 2*bits ≠ CT by omega),
      update_neq _ _ _ _ (show B + 2*bits ≠ FL by omega),
      cuccaro_compareConstForward_top_carry bits B M v hM0 hMb hv,
      FormalRV.Framework.update_comm _ CT FL _ _ hne, update_update,
      applyNat_update_out B (B + 2*bits + 1) _ hMIw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hMIw _ FL _ hFL,
      show Gate.applyNat (cuccaro_compareConstForwardGate bits B M)
            (cuccaro_input_F B false 0 v)
          = Gate.applyNat (cuccaro_maj_chain bits B)
              (Gate.applyNat (ccPrep bits B M) (cuccaro_input_F B false 0 v)) from rfl,
      cuccaro_maj_chain_inv_after_chain_eq_id bits B _]

/-- `compareConst`'s step: the block is restored and only the FLAG moves. -/
theorem compareConst_step (bits B N FL CT v : Nat) (bf bd : Bool)
    (hN0 : 0 < N) (hNb : N ≤ 2^bits) (hv : v < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    Gate.applyNat (ccPrep bits B N)
      (Gate.applyNat (cuccaro_maj_chain_inv bits B)
        (ccAct B bits FL
          (Gate.applyNat (cuccaro_maj_chain bits B)
            (Gate.applyNat (ccPrep bits B N)
              (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd)))))
      = update (update (cuccaro_input_F B false 0 v) FL (xor bf (decide (N ≤ v)))) CT bd := by
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B N) :=
    prepareConstRead_within B (B + 2*bits + 1) B (2^bits - N) bits (le_refl B) (by omega)
  rw [compare_mid bits B N FL CT v bf bd hN0 hNb hv hFL hCT hne,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFL,
      prepareConstRead_involutive]

/-- `ctrlCompare`'s step.  Both prepares are CONTROLLED, so `pmF_eq_prep` fires twice — and the
    SECOND time only works because `compare_mid` leaves the control's value as the OUTERMOST
    update.  The `d = 0` branch comes out as "compare against `2^bits`", which every `v < 2^bits`
    fails, so no case split on the control is needed until the very last step. -/
theorem ctrlCompare_step (bits B C CT FL v : Nat) (bf bd : Bool)
    (hC0 : 0 < C) (hCb : C ≤ 2^bits) (hv : v < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    pmF B (2^bits - C) CT bits
      (Gate.applyNat (cuccaro_maj_chain_inv bits B)
        (ccAct B bits FL
          (Gate.applyNat (cuccaro_maj_chain bits B)
            (pmF B (2^bits - C) CT bits
              (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd)))))
      = update (update (cuccaro_input_F B false 0 v) FL
          (xor bf (bd && decide (C ≤ v)))) CT bd := by
  have hCTb : ∀ i, i < bits → CT ≠ B + 2*i + 2 := fun i hi => by omega
  have hsel : (if bd then 2^bits - C else 0) = 2^bits - (if bd then C else 2^bits) := by
    by_cases h : bd
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; omega
  have hN0 : 0 < (if bd then C else 2^bits) := by
    by_cases h : bd
    · rw [ite_eq_left h]; exact hC0
    · rw [ite_eq_right h]; exact Nat.two_pow_pos bits
  have hNb : (if bd then C else 2^bits) ≤ 2^bits := by
    by_cases h : bd
    · rw [ite_eq_left h]; exact hCb
    · rw [ite_eq_right h]
  have hbit : decide ((if bd then C else 2^bits) ≤ v) = (bd && decide (C ≤ v)) := by
    by_cases h : bd
    · rw [ite_eq_left h, h, Bool.true_and]
    · simp only [Bool.not_eq_true] at h
      rw [h, ite_eq_right (by simp), Bool.false_and]
      exact decide_eq_false (by omega)
  have hPw : gWithin B (B + 2*bits + 1) (ccPrep bits B (if bd then C else 2^bits)) :=
    prepareConstRead_within B (B + 2*bits + 1) B _ bits (le_refl B) (by omega)
  rw [pmF_eq_prep B (2^bits - C) CT bits
        (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) hCTb,
      update_eq, hsel]
  rw [compare_mid bits B (if bd then C else 2^bits) FL CT v bf bd hN0 hNb hv hFL hCT hne,
      hbit, pmF_eq_prep B (2^bits - C) CT bits _ hCTb, update_eq, hsel]
  rw [applyNat_update_out B (B + 2*bits + 1) _ hPw _ CT bd hCT,
      applyNat_update_out B (B + 2*bits + 1) _ hPw _ FL _ hFL,
      prepareConstRead_involutive]

/-- the closing `CX(ctrl, flag)`. -/
theorem cx_step (B FL CT v : Nat) (bf bd : Bool) (hne : CT ≠ FL) :
    update (update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) FL
        (xor ((update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) FL)
          ((update (update (cuccaro_input_F B false 0 v) FL bf) CT bd) CT))
      = update (update (cuccaro_input_F B false 0 v) FL (xor bf bd)) CT bd := by
  rw [update_neq _ _ _ _ hne.symm, update_eq, update_eq,
      FormalRV.Framework.update_comm _ CT FL _ _ hne, update_update]

/-! ## §N.24 `cAddModN`'s body, composed — five steps, one state map

§N.22 and §N.23 turned each statement into a state map; this chains them and discharges the
result with §N.21's arithmetic.  The accumulator lands on `(u + d*cst) % N` **and the flag returns
to ZERO** — both halves fall out of one `cAddModN_arith`.

**THE TWO OFF-BLOCK WIRES CHANGE NESTING ORDER BETWEEN STATEMENTS, and that is not avoidable.**
`condAdd_step` wants its CONTROL as the inner update and its spectator outer.  Statement 1 is
controlled by `ctrl`, statement 3 by `flag` — so the state has to be commuted once, between steps 1
and 2, and NOT again.  Commuting where it is not needed is just as fatal as omitting it: the step
lemma then fails to match and the error points at the wrong statement.

`rw [hval, hflag]` FAILS while `rw [hflag, hval]` succeeds.  The accumulator value occurs INSIDE
the flag expression (the final `ctrlCompare` compares against it), so rewriting the accumulator
first destroys the flag lemma's left-hand side.  Discharge the flag FIRST.

`condAdd_step` produces `(K + v) % 2^bits` and the arithmetic is stated as
`(v + K*1) % 2^bits`; the two differ in argument order AND in whether the `if` carries the constant
or a `1`.  One `hform` bridges both. -/

/-- **`cAddModN`'s BODY, AS ONE STATE MAP.**  Five steps composed and discharged by
    §N.21's arithmetic: the accumulator lands on `(u + d*cst) % N` and the flag RETURNS TO ZERO. -/
theorem cAddModN_chain (bits B N C CT FL u : Nat) (bd : Bool)
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N) (hu : u < N)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) (hCT : CT < B ∨ B + 2*bits + 1 ≤ CT)
    (hne : CT ≠ FL) :
    (fun g => update g FL (xor (g FL) (g CT)))
      (pmF B (2^bits - C) CT bits
        (Gate.applyNat (cuccaro_maj_chain_inv bits B)
          (ccAct B bits FL
            (Gate.applyNat (cuccaro_maj_chain bits B)
              (pmF B (2^bits - C) CT bits
                (pmF B (2^bits - N) FL bits
                  (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                   (pmF B (2^bits - N) FL bits
                    (Gate.applyNat (ccPrep bits B N)
                    (Gate.applyNat (cuccaro_maj_chain_inv bits B)
                      (ccAct B bits FL
                        (Gate.applyNat (cuccaro_maj_chain bits B)
                          (Gate.applyNat (ccPrep bits B N)
                            (pmF B C CT bits
                              (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                               (pmF B C CT bits
                                (update (update (cuccaro_input_F B false 0 u) CT bd)
                                  FL false)))))))))))))))))
      = update (update (cuccaro_input_F B false 0
          ((u + (if bd then 1 else 0) * C) % N)) FL false) CT bd := by
  have hCb : C < 2^bits := by omega
  have hNb : N ≤ 2^bits := by omega
  have hub : u < 2^bits := by omega
  have hKb : (2:Nat)^bits - N < 2^bits := by have := Nat.two_pow_pos bits; omega
  -- STEP 1 — `condAdd`, controlled by `ctrl`; the flag is the SPECTATOR here
  have h1 : pmF B C CT bits (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (pmF B C CT bits
          (update (update (cuccaro_input_F B false 0 u) CT bd) FL false)))
      = update (update (cuccaro_input_F B false 0
          (((if bd then C else 0) + u) % 2^bits)) CT bd) FL false :=
    condAdd_step bits B C CT FL u bd false hCb hub hCT hFL hne.symm
  rw [h1, FormalRV.Framework.update_comm _ CT FL _ _ hne]
  set v1 := ((if bd then C else 0) + u) % 2^bits with hv1
  have hv1b : v1 < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- STEP 2 — `compareConst`
  rw [compareConst_step bits B N FL CT v1 false bd hN0 hNb hv1b hFL hCT hne]
  -- STEP 3 — `condSub` = `condAdd` at `2^bits - N`, controlled by the FLAG
  rw [condAdd_step bits B (2^bits - N) FL CT v1 (xor false (decide (N ≤ v1))) bd
        hKb hv1b hFL hCT hne]
  set v2 := ((if xor false (decide (N ≤ v1)) then 2^bits - N else 0) + v1) % 2^bits with hv2
  have hv2b : v2 < 2^bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  -- STEP 4 — `ctrlCompare`
  rw [ctrlCompare_step bits B C CT FL v2 (xor false (decide (N ≤ v1))) bd
        hC0 (by omega) hv2b hFL hCT hne]
  -- STEP 5 — the closing `CX(ctrl, flag)`
  rw [show (fun g => update g FL (xor (g FL) (g CT)))
            (update (update (cuccaro_input_F B false 0 v2) FL
              (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd)
          = update (update (update (cuccaro_input_F B false 0 v2) FL
              (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd) FL
              (xor ((update (update (cuccaro_input_F B false 0 v2) FL
                (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd) FL)
                ((update (update (cuccaro_input_F B false 0 v2) FL
                  (xor (xor false (decide (N ≤ v1))) (bd && decide (C ≤ v2)))) CT bd) CT))
          from rfl,
      cx_step B FL CT v2 _ bd hne]
  -- the ARITHMETIC closes both halves at once
  obtain ⟨hval, hflag⟩ := cAddModN_arith bits N C u bd hN0 h2N hC0 hCN hu
  have hform : ∀ (c : Bool) (X : Nat),
      ((if c then 2^bits - N else 0) + X) % 2^bits
        = (X + (if c then 1 else 0) * (2^bits - N)) % 2^bits := by
    intro c X; cases c <;> simp [Nat.add_comm]
  have hA : (if bd then C else 0) + u = u + (if bd then 1 else 0) * C := by
    cases bd <;> simp <;> omega
  simp only [hv2, hv1, Bool.false_xor, hA, hform]
  rw [hflag, hval]

/-! ## §N.25 The `cAddModN` row — the modular adder

The four obligations are circuit (§N.20), semantics (§13), mathematics (§N.21) and plumbing
(§N.22–§N.24).  The body's five statements are state maps, they compose, and one `cAddModN_arith`
closes both the accumulator and the flag.

The `assumes` has `|0⟩` at the flag — a `ketConst`, not the `|f⟩` every other row carries — so
`condAdd_basisOf` does not apply and `cn_basisOf` redoes the bridge for this shape.  The flag being
a constant rather than a binder is what makes the row's postcondition "the flag is clean"
checkable: there is no `f` to hide behind.

The `if cst = 0` guard never fires under the block's own `requires` (`0 < cst`), so the
lowering's branch is discharged by `ite_eq_right` rather than proved twice.

`simp only [hs0, update_comm, hchain]` does not work: `simp` re-applies `update_comm` to the result
as well as the input, and the cells then read the two off-block wires in the wrong nesting.  Use
`simp only [hs0]` then `rw [update_comm …, hchain]`, so the commute lands once.  `hchain` is
beta-reduced first (`simp only [] at hchain`): `simp only [hs0]` beta-reduces the goal, after which
the chain's `(fun g => …) x` head no longer matches. -/

/-! ## the pins -/

abbrev cnW (val : SExpr) : Writer :=
  ((((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE val caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketConst false (Band.one Space.q (.var "flag")))).tensor
    (Writer.ketE (.var "d") (Band.one Space.q (.var "ctrl")))

theorem cAddModN_binders : shCAddModNReq.binders
    = [("u", some (SExpr.var "N")), ("d", some (SExpr.lit 2))] := rfl

theorem cAddModN_assumes : shCAddModNReq.assumes
    = some { ket := Ket.w (cnW (.var "u")) } := rfl

theorem cAddModN_ensures : shCAddModNReq.ensures
    = some { ket := Ket.w (cnW (SExpr.mod
        (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N"))) } := rfl

/-- the `assumes` state.  The flag is `|0⟩` — a `ketConst`, not the `|f⟩` every other row
    carries — so `condAdd_basisOf` does NOT apply and the bridge is redone for this shape. -/
theorem cn_basisOf (F : Nat) (c : Ctx) (B bits FL CT w jd : Nat) (val : SExpr)
    (hb : SExpr.evalF shDefs F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hval : toN (SExpr.evalF shDefs F c val) = w)
    (hd : SExpr.evalF shDefs F c (SExpr.var "d") = ((jd : Nat) : ℂ))
    (hfl : SExpr.evalF shDefs F c (SExpr.var "flag") = (FL : ℂ))
    (hct : SExpr.evalF shDefs F c (SExpr.var "ctrl") = (CT : ℂ))
    (hw : w < 2^bits)
    (hFL : FL < B ∨ B + 2*bits + 1 ≤ FL) :
    basisOf shDefs F c (cnW val) (fun _ => false)
      = update (update (cuccaro_input_F B false 0 w) FL false) CT (Nat.testBit jd 0) := by
  show writeBits (Band.wires shDefs F c (Band.one Space.q (.var "ctrl")))
        (toN (SExpr.evalF shDefs F c (SExpr.var "d")))
        ((Band.wires shDefs F c (Band.one Space.q (.var "flag"))).foldl
          (fun g q => setAt g q false)
          ((Band.wires shDefs F c caEven).foldl (fun g q => setAt g q false)
            (writeBits (Band.wires shDefs F c caOdd)
              (toN (SExpr.evalF shDefs F c val))
              ((Band.wires shDefs F c (Band.one Space.q (.var "base"))).foldl
                (fun g q => setAt g q false) (fun _ => false))))) = _
  rw [wires_one_q shDefs F c _ CT hct, wires_one_q shDefs F c _ FL hfl,
      wires_carry shDefs F c B hb, wires_ca_odd shDefs F c B bits hb hn,
      wires_pc shDefs F c B bits hb hn, valN_toN hd, hval, writeBits_one]
  have hz : ([B].foldl (fun g q => setAt g q false) (fun _ => false)) = (fun _ => false) := by
    funext x; simp [setAt]
  rw [hz]
  congr 1
  funext q
  by_cases hqf : q = FL
  · rw [hqf, foldl_setAtBit_mem false [FL] _ FL (by simp), update_eq]
  · rw [foldl_setAtC_notMem false [FL] _ q (by intro x hx; simp at hx; omega),
        update_neq _ _ _ _ hqf]
    rcases input_F_cases B bits q with h | h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
    · rw [foldl_setAtC_notMem false _ _ q (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off (B+1) 2 w bits _ q (fun i hi => by omega),
          input_F_out B bits 0 w q (Nat.two_pow_pos bits) hw (Or.inl h)]
    · rw [h, foldl_setAtC_notMem false _ _ B (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off (B+1) 2 w bits _ B (fun i hi => by omega),
          cuccaro_input_F_at_c_in]
    · rw [foldl_setAtC_notMem false _ _ _ (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          show B + 2*j + 1 = (B+1) + 2*j from by omega,
          writeBits_stride_at (B+1) 2 w (by omega) bits _ j hj,
          show (B+1) + 2*j = B + 2*j + 1 from by omega,
          cuccaro_input_F_at_b]
    · rw [foldl_setAtBit_mem false _ _ (B + 2*j + 2) (by
            refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
            omega),
          cuccaro_input_F_at_a]
      simp
    · rw [foldl_setAtC_notMem false _ _ q (by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off (B+1) 2 w bits _ q (fun i hi => by omega),
          input_F_out B bits 0 w q (Nat.two_pow_pos bits) hw (Or.inr h)]

/-! ## The row -/

set_option maxHeartbeats 4000000 in
theorem cAddModN_correct (F : Nat) (c : Ctx) (dim bits B N C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hCc : c.lookupVar "cst" = (C : ℂ))
    (hctc : c.lookupVar "ctrl" = (CT : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim) :
    specTriple shCAddModNReq shDefs F c dim
      (Com.useq (cmCondAdd dim bits B C CT)
        (Com.useq (cmCompare dim bits B N FL)
          (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
            (Com.useq (cmCtrlCompare dim bits B C CT FL)
              (Com.embedU (BaseUCom.CNOT CT FL)))))) := by
  have hCTb : ∀ i, i < bits → CT ≠ B + 2*i + 2 := fun i hi => by omega
  have hFLb : ∀ i, i < bits → FL ≠ B + 2*i + 2 := fun i hi => by omega
  have hPwt : Gate.WellTyped dim (ccPrep bits B N) :=
    cuccaro_prepareConstRead_wellTyped bits B (2^bits - N) dim (by omega)
  have hMwt : Gate.WellTyped dim (cuccaro_maj_chain bits B) :=
    cuccaro_maj_chain_wellTyped bits B dim (by omega)
  have hMIwt : Gate.WellTyped dim (cuccaro_maj_chain_inv bits B) :=
    cuccaro_maj_chain_inv_wellTyped bits B dim (by omega)
  have hAwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits B) :=
    Gate.WellTyped.mono
      (cuccaro_adder_correct_full bits B 0 0 (Nat.two_pow_pos bits)
        (Nat.two_pow_pos bits)).1 (by omega)
  have hpm : ∀ (K W : Nat), W < dim → (∀ i, i < bits → W ≠ B + 2*i + 2) →
      ∀ f, c_eval (caPM dim B K W bits) (pureOf dim f) = pureOf dim (pmF B K W bits f) := by
    intro K W hWd hWb f
    exact c_eval_loop_basis (dim := dim) (pmCell dim 0 B K W) (pmAct B K W) (List.range bits)
      (fun k hk g => pmCell_basis dim B K W k
        (by have := List.mem_range.mp hk; omega) hWd
        (by have := hWb k (List.mem_range.mp hk); omega) g) f
  refine specTriple_of_basis_relabel shCAddModNReq shDefs F c dim _ _ _
    (fun c' =>
      (fun g => update g FL (xor (g FL) (g CT)))
        (pmF B (2^bits - C) CT bits
          (Gate.applyNat (cuccaro_maj_chain_inv bits B)
            (ccAct B bits FL
              (Gate.applyNat (cuccaro_maj_chain bits B)
                (pmF B (2^bits - C) CT bits
                  (pmF B (2^bits - N) FL bits
                   (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                    (pmF B (2^bits - N) FL bits
                     (Gate.applyNat (ccPrep bits B N)
                      (Gate.applyNat (cuccaro_maj_chain_inv bits B)
                        (ccAct B bits FL
                          (Gate.applyNat (cuccaro_maj_chain bits B)
                            (Gate.applyNat (ccPrep bits B N)
                              (pmF B C CT bits
                               (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
                                (pmF B C CT bits
                                 (basisOf shDefs F c' (cnW (.var "u"))
                                   (fun _ => false)))))))))))))))))))
    cAddModN_assumes cAddModN_ensures rfl rfl ?_
  rw [cAddModN_binders]
  intro ju hju jd hjd
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "d" ((jd : Nat) : ℂ) with hccx
  have hb : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "base") = (B : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc)
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hNe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "N") = (N : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hNc)
  have hCe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "cst") = (C : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hCc)
  have hCTe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "ctrl") = (CT : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hctc)
  have hFLe : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "flag") = (FL : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hfc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hdv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "d") = ((jd : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < N := by rw [valN_toN (valN_var shDefs F c _ N hNc)] at hju; exact hju
  have hjd2 : jd < 2 := by
    simpa [valN_toN (evalF_lit_any shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using! hjd
  have hjub : ju < 2^bits := by omega
  have hdN : jd = (if Nat.testBit jd 0 then 1 else 0) := by interval_cases jd <;> simp
  have hVb : (ju + (if Nat.testBit jd 0 then 1 else 0) * C) % N < 2^bits := by
    have := Nat.mod_lt (ju + (if Nat.testBit jd 0 then 1 else 0) * C) hN0; omega
  -- the ASSUMES state, and the CHAIN
  have hs0 := cn_basisOf F cc B bits FL CT ju jd (.var "u") (hb _) (hn _)
    (valN_toN (hu _)) (hdv _) (hFLe _) (hCTe _) hjub hFLout
  have hchain := cAddModN_chain bits B N C CT FL ju (Nat.testBit jd 0)
    hN0 h2N hC0 hCN hjuN hFLout hCTout hne
  have hV : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "d") (.var "cst"))) (.var "N")))
      = (ju + (if Nat.testBit jd 0 then 1 else 0) * C) % N := by
    rw [show (if Nat.testBit jd 0 then 1 else 0) * C = jd * C from by rw [← hdN]]
    exact valN_toN (valN_mod _ _ _ _ _ (ju + jd*C) N
      (evalF_add_nat _ _ _ _ _ ju (jd*C) (hu _) (evalF_mul_nat _ _ _ _ _ jd C (hdv _) (hCe _)))
      (hNe _) hN0)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_carry shDefs F cc B (hb _),
               wires_one_q shDefs F cc _ FL (hFLe _), wires_one_q shDefs F cc _ CT (hCTe _),
               wires_ca_odd shDefs F cc B bits (hb _) (hn _),
               wires_pc shDefs F cc B bits (hb _) (hn _),
               hV, valN_toN (hdv _), List.mem_append] at hp
    simp only [] at hchain
    simp only [hs0]
    rw [FormalRV.Framework.update_comm _ FL CT _ _ hne.symm, hchain]
    rcases hp with ((((hp | hp) | hp) | hp) | hp)
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [update_neq _ _ _ _ (show B ≠ CT by omega),
            update_neq _ _ _ _ (show B ≠ FL by omega)]
        exact cuccaro_input_F_at_c_in B false 0 _⟩
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 1 ≠ FL by omega)]
      exact cuccaro_input_F_at_b B q.2 false 0 _
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ CT by omega),
          update_neq _ _ _ _ (show B + 2*q.2 + 2 ≠ FL by omega),
          cuccaro_input_F_at_a B q.2 false 0 _]
      simp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hfd, by rw [update_neq _ _ _ _ hne.symm, update_eq]⟩
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hctd, by rw [update_eq]⟩
  · simp only [hs0]
    refine c_eval_useq_basis _ _ _ _
      (fun f => c_eval_useq_basis _ _ _ _ (hpm C CT hctd hCTb)
        (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hAwt) (hpm C CT hctd hCTb) g) f)
      (fun f => c_eval_useq_basis _ _ _ _
        (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hPwt)
          (fun h => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
            (fun k => c_eval_useq_basis _ _ _ _
              (fun l => ccCX_basis dim B bits FL (by omega) hfd (by omega) l)
              (fun l => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt)
                (c_eval_gateCom _ hPwt) l) k) h) g)
        (fun g => c_eval_useq_basis _ _ _ _
          (fun h => c_eval_useq_basis _ _ _ _ (hpm (2^bits - N) FL hfd hFLb)
            (fun k => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hAwt)
              (hpm (2^bits - N) FL hfd hFLb) k) h)
          (fun h => c_eval_useq_basis _ _ _ _
            (fun k => c_eval_useq_basis _ _ _ _ (hpm (2^bits - C) CT hctd hCTb)
              (fun l => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMwt)
                (fun m => c_eval_useq_basis _ _ _ _
                  (fun o => ccCX_basis dim B bits FL (by omega) hfd (by omega) o)
                  (fun o => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hMIwt)
                    (hpm (2^bits - C) CT hctd hCTb) o) m) l) k)
            (fun k => c_eval_cx_basis dim CT FL hctd hfd hne k) h) g) f) _

/-- **THE TWO HALVES MEET** for `cAddModN`.
    The `if cst = 0` guard never fires under the block's own `requires` (`0 < cst`), so the
    lowering's branch is discharged by `ite_eq_right` rather than proved twice. -/
theorem cAddModN_meets_its_spec (F : Nat) (c : Ctx) (dim bits B N C CT FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hNc : c.lookupVar "N" = (N : ℂ)) (hCc : c.lookupVar "cst" = (C : ℂ))
    (hctc : c.lookupVar "ctrl" = (CT : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits) (hC0 : 0 < C) (hCN : C < N)
    (hCTout : CT < B ∨ B + 2*bits + 1 ≤ CT) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hne : CT ≠ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hctd : CT < dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+19) env
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C,
               GExpr.lit CT, GExpr.lit FL] MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCAddModNReq shDefs F c dim Cm := by
  rw [cAddModN_lower_G, ite_eq_right (show ¬ (C = 0) by omega)] at hC2
  cases hC2
  exact cAddModN_correct F c dim bits B N C CT FL hnc hbc hNc hCc hctc hfc
    hN0 h2N hC0 hCN hCTout hFLout hne hdim hctd hfd

/-- ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering.  `bits=3, N=4` makes
    `2*N ≤ 2^bits` TIGHT (8 ≤ 8), and `ctrl`/`flag` sit ABOVE the block `[0,7)`. -/
theorem cAddModN_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hNc : c.lookupVar "N" = ((4 : Nat) : ℂ)) (hCc : c.lookupVar "cst" = ((1 : Nat) : ℂ))
    (hctc : c.lookupVar "ctrl" = ((8 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((7 : Nat) : ℂ)) :
    specTriple shCAddModNReq shDefs F c 9
      (Com.useq (cmCondAdd 9 3 0 1 8)
        (Com.useq (cmCompare 9 3 0 4 7)
          (Com.useq (cmCondAdd 9 3 0 (2^3 - 4) 7)
            (Com.useq (cmCtrlCompare 9 3 0 1 8 7)
              (Com.embedU (BaseUCom.CNOT 8 7)))))) :=
  cAddModN_meets_its_spec F c 9 3 0 4 1 8 7 hnc hbc hNc hCc hctc hfc
    (by omega) (by norm_num) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
    0 [] [] _ (cAddModN_lower_G 9 3 0 4 1 8 7 0 [] [])

/-! ## §N.26 The bridge to `FormalRV/Arithmetic/ModMult/` — a shape identity

**THE PREVIOUS DESIGN ALREADY PROVES THE MODULAR MULTIPLIER.**  `Shor.prog`'s `cAddModN`
body is a TRANSCRIPTION of `sqir_style_controlledModAddConst_candidate`
(`Cuccaro/CuccaroSQIRDirtyFlag/CuccaroModularAddDefinitions.lean:61`): five statements, same order,
same arguments.  The tell was `modMulConst`'s control expression — the `.prog` writes
`2+(2*bits+1)+w` and `mult_control_idx bits j := 2 + (2*bits+1) + j` is that text CHARACTER FOR
CHARACTER.  When a corpus expression looks oddly un-simplified, grep `FormalRV/Arithmetic/` for it
VERBATIM before proving anything.

I re-derived the accumulator arithmetic from scratch against Mathlib before searching —
`modmult_acc_spec_from` (`ModMult/Internal/Spec.lean:20`) was already my definition, exactly.  All of
it was discarded unlanded.  SEARCH FIRST.

What this section buys: `c_eval_gateCom` (§12) turns every `Gate.applyNat` theorem in
`FormalRV/Arithmetic/` into a `c_eval` theorem, so once the corpus's lowered command IS a `gateCom`,
the whole `ModMult/` layer applies to the corpus rail — in particular
`modmult_prefix_state_eq_from` (the loop invariant AT STATE LEVEL) and
`modmult_acc_spec_from_eq_add_mul_mod` (`= (acc + a*m) % N`), which between them ARE the
`modMulConst` row.

`gateCom` distributes over `seq` DEFINITIONALLY, and `gateCom dim Gate.I = Com.cskip`, so three of
the four pins below are `rfl` once `caPM` is rewritten.  Only the `prepMasked` fold needs an
induction: `caPM` is a `List.foldl` over `List.range bits` and `sqir_prepareMaskedConstRead` is a
structural recursion, so `List.range_succ` + `List.foldl_append` line the two peels up.

`pmCell` takes an `off` and `caPM` passes `0`; `0 + FL` is NOT defeq to `FL` at symbolic `FL`, so
`Nat.zero_add` has to be in the `simp` set even though the offset is a literal zero. -/

/-- the `prepMasked` FOLD **is** the `sqir` masked-prep GATE, lowered. -/
theorem caPM_eq_gateCom (dim B C FL : Nat) : ∀ bits,
    caPM dim B C FL bits = gateCom dim (sqir_prepareMaskedConstRead bits B C FL) := by
  intro bits
  induction bits with
  | zero => rfl
  | succ n ih =>
      show (List.range (n+1)).foldl _ _ = _
      rw [List.range_succ, List.foldl_append]
      show Com.useq (caPM dim B C FL n) (pmCell dim 0 B C FL n) = _
      rw [ih]
      show _ = Com.useq (gateCom dim (sqir_prepareMaskedConstRead n B C FL))
                        (gateCom dim (cond (Nat.testBit C n) (Gate.CX FL (B + 2*n + 2)) Gate.I))
      congr 1
      unfold pmCell
      cases Nat.testBit C n <;> simp only [cond_true, cond_false, ite_true,
        ite_false, Nat.zero_add, Bool.false_eq_true] <;> rfl

/-- `condAdd`'s lowered command IS the `sqir` conditional-add gate. -/
theorem cmCondAdd_eq (dim bits B C CT : Nat) :
    cmCondAdd dim bits B C CT = gateCom dim (sqir_conditionalAddConstGate bits B C CT) := by
  show Com.useq (caPM dim B C CT bits) (Com.useq _ (caPM dim B C CT bits)) = _
  rw [caPM_eq_gateCom]; rfl

/-- `compareConst`'s lowered command IS the `sqir` compare candidate — `rfl`, because
    `ccPrep bits B N` is `cuccaro_prepareConstRead bits B (2^bits - N)` on the nose. -/
theorem cmCompare_eq (dim bits B N FL : Nat) :
    cmCompare dim bits B N FL = gateCom dim (sqir_style_compareConst_candidate bits B N FL) := rfl

/-- `ctrlCompare`'s lowered command IS the `sqir` controlled-compare gate. -/
theorem cmCtrlCompare_eq (dim bits B C CT FL : Nat) :
    cmCtrlCompare dim bits B C CT FL
      = gateCom dim (sqir_controlledCompareConst bits B C CT FL) := by
  show Com.useq (caPM dim B (2^bits - C) CT bits) _ = _
  rw [caPM_eq_gateCom]; rfl

/-- **THE BRIDGE**: the corpus's five-statement `cAddModN` body, lowered, IS the previous
    design's `sqir_style_controlledModAddConst_candidate`.  A SHAPE identity — no mathematics. -/
theorem cAddModN_com_eq_gateCom (dim bits B N C CT FL : Nat) :
    Com.useq (cmCondAdd dim bits B C CT)
      (Com.useq (cmCompare dim bits B N FL)
        (Com.useq (cmCondAdd dim bits B (2^bits - N) FL)
          (Com.useq (cmCtrlCompare dim bits B C CT FL)
            (Com.embedU (BaseUCom.CNOT CT FL)))))
      = gateCom dim (sqir_style_controlledModAddConst_candidate bits B N C CT FL) := by
  rw [cmCondAdd_eq, cmCompare_eq, cmCondAdd_eq, cmCtrlCompare_eq]
  rfl

/-! ## §N.27 The guard and the loop — `cAddModN` and the ascending fold, as gates

§N.26 pinned the five-statement BODY; these two pin the wrappers around it.  The corpus emits
`Com.cskip` for `cst = 0` and `sqir_style_controlledModAddConst_gate` is `if c = 0 then Gate.I`, and
`gateCom dim Gate.I = Com.cskip` — so the guard matches on the nose and `cAddModN_lower_gate` needs
only a `by_cases`.

`modmult_prefix_gate` is `| 0 => Gate.I | k+1 => seq (prefix k) (step k)` — an ASCENDING append,
which is exactly the shape §10's `toBaseCom_unrollAsc` produces
(`(List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip`).  Same induction as
`caPM_eq_gateCom`: `List.range_succ` + `List.foldl_append` line the two peels up, and the step is
`rfl`.  This is the EASY loop shape — `unrollAsc` appends at the end and is seed-independent;
contrast `unrollHead` (prepends and SHIFTS) and `unrollDown` (changes the SEED). -/

/-- the corpus's `cAddModN`, lowered, IS the previous design's TOTAL gate (guard and all). -/
theorem cAddModN_lower_gate (dim bits B N C CT FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) env
        (Circ.call "cAddModN"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (sqir_style_controlledModAddConst_gate bits B N C CT FL)) := by
  rw [cAddModN_lower_G]
  congr 1
  unfold sqir_style_controlledModAddConst_gate
  by_cases h : C = 0
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, cAddModN_com_eq_gateCom]

/-- the ASCENDING loop fold IS `modmult_prefix_gate`, lowered. -/
theorem prefixFold_eq_gateCom (dim bits N a : Nat) : ∀ n,
    (List.range n).foldl
        (fun acc k => Com.useq acc (gateCom dim (modmult_step_gate bits N a k))) Com.cskip
      = gateCom dim (modmult_prefix_gate bits N a n) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

end FormalRV.QParamSpec.CorpusShor
