import FormalRV.Audit.Textbook.Semantic.Composition.Proof.SwapRows

/-!
# The modular adder `cAddModN`

The parse of `cAddModN` and its four sub-gadget commands, the Beauregard arithmetic that is its only
real mathematics (`cAddModN_arith`), two facts about `cuccaro_input_F` off its bands, and the
`cAddModN` pins; then the bridge to `FormalRV/Arithmetic/ModMult/` (a shape identity) and the guard
and the ascending fold as gates. The `cAddModN` row, `cAddModN_from_chain`, is proved from its callee
rows in `ChainCAddModN`.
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

This is the circuit half of the row. The row itself (`cAddModN_from_chain`, `ChainCAddModN`)
composes the callee rows with the call rule; its only arithmetic is §N.21's `cAddModN_arith`.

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
  · rw [if_pos (show (GPred.isZero (GExpr.lit C)).eval env [] = true by simp [GPred.eval, nexpr_eval, hC]), if_pos hC]
    rfl
  · rw [if_neg (show ¬ ((GPred.isZero (GExpr.lit C)).eval env [] = true) by simp [GPred.eval, nexpr_eval, hC]),
        if_neg hC]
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

/-! ## §N.21 `cAddModN`'s mathematics

The Beauregard argument that the accumulator lands on `(u + d*cst) % N` and the flag returns to
zero. The second half matters most: a flag left dirty is not an uncompute. -/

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
    rw [if_pos (by simp [hge]), Nat.one_mul,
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
    rw [if_neg (by simp [hge]), Nat.zero_mul, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega : a < 2^bits)]
    refine ⟨(Nat.mod_eq_of_lt (by omega : a < N)).symm, ?_⟩
    rw [decide_eq_false (by simpa using hge)]
    cases bd with
    | false => rfl
    | true =>
        rw [show decide (C ≤ a) = true from by
              rw [decide_eq_true_iff, ha]; simp]
        rfl

/-! ## §N.22 `cuccaro_input_F` off its bands

Every wire is the carry, an odd (`b`) wire, an even (`a`) wire, or outside the block
(`input_F_cases`), and outside the block the encoding is `false` (`input_F_out`). `modMulConst`'s
`assumes` bridge (`ModMulRows`) splits on both. -/

/-- off the block, `cuccaro_input_F` is `false` — for ANY `a`, `b` under `2^bits`. -/
theorem input_F_out (B bits a b q : Nat) (ha : a < 2^bits) (hb : b < 2^bits)
    (hout : q < B ∨ B + 2*bits + 1 ≤ q) :
    cuccaro_input_F B false a b q = false := by
  rcases hout with h | h
  · simp [cuccaro_input_F, h]
  · have h1 : ¬ (q < B) := by omega
    have h2 : ¬ (q - B = 0) := by omega
    simp only [cuccaro_input_F, if_neg h1, h2, if_false]
    by_cases h3 : (q - B) % 2 = 1
    · rw [if_pos h3]
      exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    · rw [if_neg h3]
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

/-! ## §N.25 The `cAddModN` pins

The `assumes` has `|0⟩` at the flag, a `ketConst` rather than the `|f⟩` the `condAdd` rows carry, so
the row's postcondition "the flag is clean" is checkable: there is no `f` to hide behind. -/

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
      cases Nat.testBit C n <;> simp only [cond_true, cond_false, if_true,
        if_false, Nat.zero_add, Bool.false_eq_true] <;> rfl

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
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, cAddModN_com_eq_gateCom]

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
