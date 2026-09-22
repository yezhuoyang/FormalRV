/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter — ★★★★★
  **THE ITERATION ROWS OF `FormalRV/Arithmetic/UnaryLookup/unarylookup.prog`.**

  ★ WHAT THIS FILE ADDS.  `CorpusArithResourceUnaryLookup` bound the file and closed the four
  prefix-ladder rows (`ulPrefixStep`, `ulPrefixCascade`, `ulPrefixUncompute`,
  `ulPrefixComputeUncompute`) — all Toffoli-only, all `clifford = 0`.  This file closes the three
  rows that carry a REAL `clifford` line: `ulAddrFlips`, `ulWordCnots` and `ulIteration`.

  ⚠ MEASURED BEFORE PROVING.  Every row here was priced through `Circ.cost?` first:
  `ulAddrFlips` at FOUR points (`(w,v) = (4,5)/(4,15)/(4,0)/(5,9)` → `2/0/4/3`, i.e. popcounts
  `2/4/0/2` including BOTH extremes), `ulWordCnots` at two table entries with different popcounts
  (`T[0]=5 → 2`, `T[3]=14 → 3`), `ulIteration` at `(w,W,v) = (2,4,1)` → `(28,4,4)`.  All agree with
  `unarylookup.prog`.  No `.prog` line was touched.

  ## THE TWO THINGS THAT ARE GENUINELY NEW HERE

  ⚠⚠ **1. A ROW THAT COUNTS *ZERO* BITS.**  `ulAddrFlips` flips the address wires where `v` is
  **clear**, so its `clifford` is `w − popc(w, v)` and the rail's `Grover.sum_bitmask` — which
  counts SET bits — does not apply.  ★ **NO NEW INDUCTION WAS WRITTEN.**  §2's
  `sum_bitmask_zeros` pairs each summand with `sum_bitmask`'s and collapses the pair to `1`
  (`Finset.sum_add_distrib`), giving `Σzeros + popc = m` in three lines.  ★ It also hands back
  `popcN_le` — `popc(m, C) ≤ m` — which is the side condition `SExpr.sub` needs on the SPEC side,
  and which nothing in this tree had.

  ⚠⚠ **2. THE LOOP INDEX IS REVERSED.**  Both bitmask loops read bit `(w−1)−k`, not bit `k`
  (the address is written most-significant-first).  `Finset.sum_range_reflect` turns the
  componentwise sum back into the forward one; no descending rule is needed and none is written.

  ★ AND ONE THING THAT LOOKED NEW AND IS NOT.  `unarylookup.prog` writes the `ulAddrFlips` guard as
  `if (v >> ((w-1)-k)) % 2 = 0`, i.e. a NEGATED bit test, and `GPred` has no negation constructor.
  It does not need one: the parser emits `GPred.testBit` with the two BRANCHES SWAPPED
  (`Circ.ite (testBit …) Circ.skip (X …)`), so the elaborator decides it exactly as it decides the
  positive form.  ⚠ Read out of the parse with `#eval repr`, not assumed.

  ⚠⚠ `ulWordCnots` READS AN ARRAY.  Its mask is `T[tOff + v]`, so both halves of the row live over
  a non-empty `ArrEnv` on the circuit side and a `Ctx.lookupArr` on the spec side — every other
  Arithmetic row so far has been at `aenv = []`.  The two are tied together by an explicit
  hypothesis, `hTv`, rather than by a coincidence of notation.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops` and `qubits`
  dispatch to `True`; the `trivial`s are one per line so that stays visible.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean.  After editing
  `unarylookup.prog`, change THIS file or the `rfl`-pinned parses below keep the OLD text.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookup
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter

open FormalRV.QParamSpec.CorpusArithResourceUnaryLookup (ulG ulD ulCasc_cost ulUnc_cost)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody popc_value_gen)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_seq cost_add_eq cost_unrollAsc_sum)
/-! ## §1 ★★★★★ THE ZERO-BIT SUM, AND `popcN ≤ m` — WITHOUT A NEW INDUCTION

★ `Grover.sum_bitmask` counts SET bits.  `ulAddrFlips` counts CLEAR ones.  Rather than write a
second bitmask induction beside it, pair the two summands: `(if b then 0 else 1) + (if b then 1
else 0) = 1` pointwise, so the two sums add to `m` by `Finset.sum_add_distrib` and nothing else.

⚠⚠ `popcN_le` IS NOT A CONVENIENCE — IT IS THE SIDE CONDITION THAT MAKES THE ROW TRUE.  The
`resource` line is `w − popc(w, v)` and `SExpr.sub` is TRUE subtraction over ℂ while `Cost.cliff`
is ℕ-monus.  They agree only under `popc(w, v) ≤ w`.  Without it the row would be FALSE past the
crossing, not merely unprovable — and there is no crossing precisely because of this lemma. -/

/-- ★★★★★ **THE COMPLEMENT OF `sum_bitmask`.**  Three lines, no induction. -/
theorem sum_bitmask_zeros (C m : Nat) :
    (∑ k ∈ Finset.range m, (if Nat.testBit C k then 0 else 1)) + popcN C m = m := by
  rw [popcN, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl
    (show ∀ k ∈ Finset.range m,
        ((if Nat.testBit C k then 0 else 1) + (if Nat.testBit C k then 1 else 0)) = 1 from
      fun k _ => by by_cases h : Nat.testBit C k <;> simp [h])]
  simp

/-- ★★★★ **A POPCOUNT NEVER EXCEEDS THE WIDTH.**  Falls straight out of the pairing above. -/
theorem popcN_le (C m : Nat) : popcN C m ≤ m := by
  have := sum_bitmask_zeros C m; omega

/-- ⚠⚠ ANTI-VACUITY.  Both bounds are ATTAINED, so `popcN_le` is not a statement about an empty
    range and `sum_bitmask_zeros` is not counting the same thing twice. -/
theorem the_complement_is_tight :
    popcN 15 4 = 4 ∧ popcN 0 4 = 0
      ∧ (∑ k ∈ Finset.range 4, (if Nat.testBit 15 k then 0 else 1)) = 0
      ∧ (∑ k ∈ Finset.range 4, (if Nat.testBit 0 k then 0 else 1)) = 4 := by decide

#print axioms sum_bitmask_zeros
#print axioms popcN_le


/-! ## §2 `popc` AS A VALUE OVER `unarylookup.prog`'s OWN `DefEnv`

★ `popc` and `bit` reach this file through `unarylookup.prog`'s `use ../Cuccaro/cuccaro.prog`, so
the `DefEnv`-general chain in `CorpusArithResourceCuccaro` §1 applies unchanged — these two `rfl`s
are all that is needed to instantiate it.  ⚠ That the lookups succeed AT ALL is the check that the
`use` really spliced the defines; a `.prog` that lost the edge would break here, loudly. -/

theorem ul_popc_lookup : ulD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem ul_bit_lookup : ulD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl


/-! ## §3 ★★★★★★ `ulAddrFlips` — THE ZERO-COUNTING BITMASK LOOP, INDEX REVERSED -/

qparmspec_def rAF from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulAddrFlips"

/-- ⚠ THE CELL, READ OUT OF THE PARSE.  Note the branch order: the `.prog` guard is `= 0`, and the
    parser encodes it as `testBit` with `skip` on the TRUE branch. -/
abbrev afCell (W V : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit V)
      (GExpr.sub (GExpr.sub (GExpr.lit W) (GExpr.lit 1)) (GExpr.var "k")))
    Circ.skip
    (Circ.X (GExpr.add (GExpr.lit 1)
      (GExpr.mul (GExpr.lit 2)
        (GExpr.sub (GExpr.sub (GExpr.lit W) (GExpr.lit 1)) (GExpr.var "k")))))

/-- the cell, priced BY ITS INDEX — and the index it reads is `W − 1 − k`, not `k`. -/
theorem afCell_cost (F W V : Nat) (env : VarEnv) (aenv : ArrEnv) : ∀ k,
    Circ.cost? env aenv (elabAt ulG aenv (F+2) (("k", 0+k) :: env) (afCell W V))
      = some ({ cliff := if Nat.testBit V (W - 1 - k) then 0 else 1 } : Cost) := by
  intro k
  rw [Nat.zero_add]
  by_cases h : Nat.testBit V (W - 1 - k)
  · rw [if_pos h,
      FormalRV.QParam.elab_ite_true ulG aenv (F+1) (("k", k) :: env)
        (show (GPred.testBit (GExpr.lit V)
            (GExpr.sub (GExpr.sub (GExpr.lit W) (GExpr.lit 1)) (GExpr.var "k"))).eval
              (("k", k) :: env) aenv = true from h) _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false ulG aenv (F+1) (("k", k) :: env)
        (show (GPred.testBit (GExpr.lit V)
            (GExpr.sub (GExpr.sub (GExpr.lit W) (GExpr.lit 1)) (GExpr.var "k"))).eval
              (("k", k) :: env) aenv = false from by simpa using h) _ _]
    rfl

theorem ulAddrFlips_resource_is_the_parse :
    rAF.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford,
           SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])),
         (ResKey.qubits,
           SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"]))] := rfl

theorem ulAddrFlips_resource_is_not_empty : rAF.resource ≠ [] := by
  rw [ulAddrFlips_resource_is_the_parse]; simp

/-- ★★★★★ **THE PRICED PARSE.**  `cost_unrollAsc_sum` for the componentwise answer,
    `Finset.sum_range_reflect` to undo the reversal, `sum_bitmask_zeros` to name the number. -/
theorem ulAddrFlips_cost_G (F : Nat) (env : VarEnv) (aenv : ArrEnv) (wE vE : GExpr) :
    Circ.cost? env aenv (elabAt ulG aenv (F+4) env
        (Circ.call "ulAddrFlips" [wE, vE] MapExpr.idM))
      = some { t := 0, toff := 0,
               cliff := wE.eval env aenv - popcN (vE.eval env aenv) (wE.eval env aenv),
               rot := 0, meas := 0 } := by
  have hz := sum_bitmask_zeros (vE.eval env aenv) (wE.eval env aenv)
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt ulG aenv (F+2) (("k", 0+k) :: env)
        (afCell (wE.eval env aenv) (vE.eval env aenv))) (wE.eval env aenv)).costN? 0 env aenv = _
  rw [cost_unrollAsc_sum env aenv 0
        (fun k => ({ cliff := if Nat.testBit (vE.eval env aenv)
                        ((wE.eval env aenv) - 1 - k) then 0 else 1 } : Cost))
        (afCell_cost F (wE.eval env aenv) (vE.eval env aenv) env aenv) (wE.eval env aenv)]
  simp only [Option.some.injEq, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rw [Finset.sum_range_reflect
    (fun j => if Nat.testBit (vE.eval env aenv) j then 0 else 1) (wE.eval env aenv)]
  omega

theorem ulAddrFlips_cost (F W V : Nat) (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (elabAt ulG aenv (F+4) env
        (Circ.call "ulAddrFlips" [GExpr.lit W, GExpr.lit V] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := W - popcN V W, rot := 0, meas := 0 } :=
  ulAddrFlips_cost_G F env aenv (GExpr.lit W) (GExpr.lit V)

/-- ★ the `clifford` line as a VALUE.  ⚠ `popcN_le` is what lets `valN_sub` fire — see §1. -/
theorem v_af_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (W V : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c
        (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"]))
      = ((W - popcN V W : Nat) : ℂ) :=
  valN_sub de (F+2) c _ _ W (popcN V W) (valN_var _ _ _ _ _ hw)
    (popc_value_gen de hlkP hlkB F c _ _ W V
      (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hv))
    (popcN_le V W)

/-- the `ulD` instance, so §3's column and control read unchanged. -/
theorem v_af (F : Nat) (c : Ctx) (W V : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ)) :
    SExpr.evalF ulD (F+2) c
        (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"]))
      = ((W - popcN V W : Nat) : ℂ) :=
  v_af_gen ulD ul_popc_lookup ul_bit_lookup F c W V hw hv

theorem ulAddrFlips_specCostOK (F : Nat) (c : Ctx) (W V : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ)) :
    specCostOK rAF ulD (F+2) c
      { t := 0, toff := 0, cliff := W - popcN V W, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulAddrFlips_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := W - popcN V W) (v_af F c W V hw hv)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem ulAddrFlips_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W V : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ W - popcN V W) :
    ¬ specCostOK rAF ulD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"]))
      ∈ rAF.resource := by
    rw [ulAddrFlips_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF ulD (F+2) c
      (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"]))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := W - popcN V W) (v_af F c W V hw hv)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `w = 4`, `v = 5`: the true `clifford` is `4 − 2 = 2`. -/
theorem ulAddrFlips_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((4 : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rAF ulD (F+2) c { cliff := 5 } :=
  ulAddrFlips_refutes_a_wrong_clifford F c 4 5 hw hv { cliff := 5 } (by decide)

#print axioms ulAddrFlips_cost_G
#print axioms ulAddrFlips_specCostOK
#print axioms ulAddrFlips_refutes_a_wrong_clifford


/-! ## §4 ★★★★★★ `ulWordCnots` — THE SAME LOOP OVER AN ARRAY-VALUED MASK

⚠⚠ THIS IS THE FIRST ARITHMETIC ROW WHOSE MASK IS NOT A PARAMETER.  The guard tests a bit of
`T[tOff + v]`, so the circuit side reads an `ArrEnv` and the spec side reads `Ctx.lookupArr`.
`hTc` below is what ties the two together; without it the two halves would be about different
tables and the row would be a well-typed claim about nothing. -/

qparmspec_def rWC from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulWordCnots"

/-- ⚠⚠ THE MASK STAYS AN EXPRESSION.  The obvious move — rewrite the array read to
    `GExpr.lit TV` and reuse §3's shape — is IMPOSSIBLE: `GExpr.idx` and `GExpr.lit` are different
    constructors and no `rfl` relates them, only their VALUES agree.  So the cell is parameterised
    by the mask `GExpr` and the value arrives as a hypothesis.

    ⚠ AND GENERAL IN THE CONTROL.  A cell's cost is one Clifford whatever the control wire is, so
    pinning it at `2·w` was an unneeded specialisation — and `ulGrayWalk`'s LEAF is this very cell
    with `parent` as control.  Generalising removes a specialisation rather than adding a rail. -/
abbrev wcCell (ctrl : GExpr) (WD PB PS : Nat) (mask : GExpr) : Circ :=
  Circ.ite (GPred.testBit mask
      (GExpr.sub (GExpr.sub (GExpr.lit WD) (GExpr.lit 1)) (GExpr.var "k")))
    (Circ.CX ctrl
      (GExpr.add (GExpr.lit PB)
        (GExpr.mul (GExpr.lit PS)
          (GExpr.sub (GExpr.sub (GExpr.lit WD) (GExpr.lit 1)) (GExpr.var "k")))))
    Circ.skip

/-- ⚠ `hm` is quantified over the ENVIRONMENT because the loop binder extends it at every trip.
    That is not a strengthening in practice: the mask this row is used at is
    `T[tOff + v]` with both indices already literalised, so its value never reads a `VarEnv` and
    a caller discharges `∀ e` by handing over the same proof. -/
theorem wcCell_cost {genv : GadgetEnv} (F : Nat) (ctrl : GExpr) (WD PB PS TV : Nat)
    (env lenv : VarEnv) (aenv : ArrEnv) (mask : GExpr)
    (hm : ∀ e : VarEnv, GExpr.eval e aenv mask = TV) : ∀ k,
    Circ.cost? lenv aenv (elabAt genv aenv (F+2) (("k", 0+k) :: env) (wcCell ctrl WD PB PS mask))
      = some ({ cliff := if Nat.testBit TV (WD - 1 - k) then 1 else 0 } : Cost) := by
  intro k
  rw [Nat.zero_add]
  by_cases h : Nat.testBit TV (WD - 1 - k)
  · rw [if_pos h,
      FormalRV.QParam.elab_ite_true genv aenv (F+1) (("k", k) :: env)
        (show (GPred.testBit mask
            (GExpr.sub (GExpr.sub (GExpr.lit WD) (GExpr.lit 1)) (GExpr.var "k"))).eval
              (("k", k) :: env) aenv = true from by
          show Nat.testBit (FormalRV.Symbolic.NExpr.eval (("k", k) :: env) aenv mask) _ = true
          rw [hm]; exact h) _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false genv aenv (F+1) (("k", k) :: env)
        (show (GPred.testBit mask
            (GExpr.sub (GExpr.sub (GExpr.lit WD) (GExpr.lit 1)) (GExpr.var "k"))).eval
              (("k", k) :: env) aenv = false from by
          show Nat.testBit (FormalRV.Symbolic.NExpr.eval (("k", k) :: env) aenv mask) _ = false
          rw [hm]; simpa using h) _ _]
    rfl

theorem ulWordCnots_resource_is_the_parse :
    rWC.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford,
           SExpr.app "popc" [SExpr.var "W",
             SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.app "popc" [SExpr.var "W",
             SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]),
         (ResKey.qubits,
           SExpr.add
             (SExpr.app "popc" [SExpr.var "W",
               SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])
             (SExpr.lit 1))] := rfl

theorem ulWordCnots_resource_is_not_empty : rWC.resource ≠ [] := by
  rw [ulWordCnots_resource_is_the_parse]; simp

/-- ★★★★★ **THE PRICED PARSE.**  `hTa` is the CIRCUIT-side table read: it says what the elaborated
    guard is testing.  Stated as a hypothesis rather than computed, so the lemma holds at ANY
    `ArrEnv` and the caller supplies the table. -/
theorem ulWordCnots_cost_G (F : Nat) (env : VarEnv) (aenv : ArrEnv)
    (wE wdE pbE psE toE vE : GExpr) (TV : Nat)
    (hTa : ∀ e : VarEnv, GExpr.eval e aenv
      (GExpr.idx "T" (GExpr.add (GExpr.lit (toE.eval env aenv))
        (GExpr.lit (vE.eval env aenv)))) = TV) :
    Circ.cost? env aenv (elabAt ulG aenv (F+4) env
        (Circ.call "ulWordCnots" [wE, wdE, pbE, psE, toE, vE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN TV (wdE.eval env aenv), rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt ulG aenv (F+2) (("k", 0+k) :: env)
        (wcCell (GExpr.mul (GExpr.lit 2) (GExpr.lit (wE.eval env aenv)))
          (wdE.eval env aenv) (pbE.eval env aenv) (psE.eval env aenv)
          (GExpr.idx "T" (GExpr.add (GExpr.lit (toE.eval env aenv))
            (GExpr.lit (vE.eval env aenv))))))
      (wdE.eval env aenv)).costN? 0 env aenv = _
  rw [cost_unrollAsc_sum env aenv 0
        (fun k => ({ cliff := if Nat.testBit TV ((wdE.eval env aenv) - 1 - k)
                      then 1 else 0 } : Cost))
        (wcCell_cost F (GExpr.mul (GExpr.lit 2) (GExpr.lit (wE.eval env aenv)))
          (wdE.eval env aenv) (pbE.eval env aenv)
          (psE.eval env aenv) TV env env aenv _ hTa) (wdE.eval env aenv)]
  simp only [Option.some.injEq, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rw [Finset.sum_range_reflect
    (fun j => if Nat.testBit TV j then 1 else 0) (wdE.eval env aenv)]
  rfl

/-- ★ the `clifford` line as a VALUE.  ⚠ `hTc` is the SPEC-side table read and it is a SEPARATE
    hypothesis from `hTa`: one is `ArrEnv`, the other is `Ctx.lookupArr`.  A row that assumed they
    agreed would be assuming exactly what the obligation is supposed to check. -/
theorem v_wc_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (WD TO V TV : Nat)
    (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c
        (SExpr.app "popc" [SExpr.var "W",
          SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])
      = ((popcN TV WD : Nat) : ℂ) := by
  refine popc_value_gen de hlkP hlkB F c _ _ WD TV
    (valN_var _ _ _ _ _ hwd) ?_
  rw [evalF_idx_any,
    valN_toN (valN_add de (F+1) c _ _ TO V (valN_var _ _ _ _ _ hto) (valN_var _ _ _ _ _ hv))]
  exact hTc

/-- the `ulD` instance. -/
theorem v_wc (F : Nat) (c : Ctx) (WD TO V TV : Nat)
    (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    SExpr.evalF ulD (F+2) c
        (SExpr.app "popc" [SExpr.var "W",
          SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])
      = ((popcN TV WD : Nat) : ℂ) :=
  v_wc_gen ulD ul_popc_lookup ul_bit_lookup F c WD TO V TV hwd hto hv hTc

theorem ulWordCnots_specCostOK (F : Nat) (c : Ctx) (WD TO V TV : Nat)
    (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    specCostOK rWC ulD (F+2) c
      { t := 0, toff := 0, cliff := popcN TV WD, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulWordCnots_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN TV WD) (v_wc F c WD TO V TV hwd hto hv hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ulWordCnots_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (WD TO V TV : Nat)
    (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN TV WD) :
    ¬ specCostOK rWC ulD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.app "popc" [SExpr.var "W",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]) ∈ rWC.resource := by
    rw [ulWordCnots_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF ulD (F+2) c
      (SExpr.app "popc" [SExpr.var "W",
        SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN TV WD) (v_wc F c WD TO V TV hwd hto hv hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `W = 4`, `T[tOff+v] = 5`: the true `clifford` is `popc(4, 5) = 2`. -/
theorem ulWordCnots_refutes_five_at_four_five (F : Nat) (c : Ctx) (TO V : Nat)
    (hwd : c.lookupVar "W" = ((4 : ℕ) : ℂ)) (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rWC ulD (F+2) c { cliff := 5 } :=
  ulWordCnots_refutes_a_wrong_clifford F c 4 TO V 5 hwd hto hv hTc { cliff := 5 } (by decide)

#print axioms ulWordCnots_cost_G
#print axioms ulWordCnots_specCostOK
#print axioms ulWordCnots_refutes_a_wrong_clifford


/-! ## §5 ★★★★★★ `ulIteration` — FIVE CALLS, AND THE LADDER PAYS THE TOFFOLIS

★ `ulAddrFlips ⨾ ulPrefixCascade ⨾ ulWordCnots ⨾ ulPrefixUncompute ⨾ ulAddrFlips`.  The two
ladder legs contribute all `2w` Toffolis and NO Cliffords; the two flip legs contribute
`2(w − popc(w,v))` Cliffords and no Toffolis; the word leg contributes `popc(W, T[tOff+v])`.  Every
one of the five is cited from a lemma — nothing is unrolled and no induction is written.

⚠ THE FUEL, ONCE.  `elab_call_idM` spends one unit entering the call and `elab_seq` one per
nesting level of the right-nested body, so from an outer `F+9` the five statements land at
`F+7, F+6, F+5, F+4, F+4` — the last TWO share a level, which is what a right-nested chain does. -/

qparmspec_def rIT from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulIteration"

theorem ulIteration_resource_is_the_parse :
    rIT.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "w")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "w")),
         (ResKey.clifford,
           SExpr.add
             (SExpr.mul (SExpr.lit 2)
               (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
             (SExpr.app "popc" [SExpr.var "W",
               SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))
               (SExpr.mul (SExpr.lit 2)
                 (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"]))))
             (SExpr.app "popc" [SExpr.var "W",
               SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])),
         (ResKey.qubits,
           SExpr.add
             (SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1))
             (SExpr.app "popc" [SExpr.var "W",
               SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))] := rfl

theorem ulIteration_resource_is_not_empty : rIT.resource ≠ [] := by
  rw [ulIteration_resource_is_the_parse]; simp

theorem ulIteration_cost_G (F W WD PB PS TO TV : Nat) (vE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ e : VarEnv,
      GExpr.eval e aenv
        (GExpr.idx "T" (GExpr.add (GExpr.lit TO) (GExpr.lit (vE.eval env aenv)))) = TV) :
    Circ.cost? env aenv (elabAt ulG aenv (F+9) env
        (Circ.call "ulIteration"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO, vE]
          MapExpr.idM))
      = some { t := W*7 + W*7, toff := W*1 + W*1,
               cliff := (W - popcN (vE.eval env aenv) W)
                          + ((W - popcN (vE.eval env aenv) W) + popcN TV WD),
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt ulG aenv (F+7) env (Circ.call "ulAddrFlips"
        [GExpr.lit W, GExpr.lit (vE.eval env aenv)] MapExpr.idM))
      (Circ.seq
        (elabAt ulG aenv (F+6) env (Circ.call "ulPrefixCascade"
          [GExpr.lit W] MapExpr.idM))
        (Circ.seq
          (elabAt ulG aenv (F+5) env (Circ.call "ulWordCnots"
            [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO,
             GExpr.lit (vE.eval env aenv)]
            MapExpr.idM))
          (Circ.seq
            (elabAt ulG aenv (F+4) env (Circ.call "ulPrefixUncompute"
              [GExpr.lit W] MapExpr.idM))
            (elabAt ulG aenv (F+4) env (Circ.call "ulAddrFlips"
              [GExpr.lit W, GExpr.lit (vE.eval env aenv)] MapExpr.idM)))))).costN? 0 env aenv = _
  refine Eq.trans (cost_seq (ulAddrFlips_cost (F+3) W (vE.eval env aenv) env aenv)
    (cost_seq (ulCasc_cost (F+2) W (GExpr.lit W) env aenv rfl)
      (cost_seq (ulWordCnots_cost_G (F+1) env aenv (GExpr.lit W) (GExpr.lit WD) (GExpr.lit PB)
          (GExpr.lit PS) (GExpr.lit TO) (GExpr.lit (vE.eval env aenv)) TV hTa)
        (cost_seq (ulUnc_cost F W (GExpr.lit W) env aenv rfl)
          (ulAddrFlips_cost F W (vE.eval env aenv) env aenv))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

/-- ★ the literal instance — `elabAt` literalises its arguments, so this is the `_G` form at
    `vE := GExpr.lit V` and nothing more. -/
theorem ulIteration_cost (F W WD PB PS TO V TV : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ e : VarEnv,
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit TO) (GExpr.lit V))) = TV) :
    Circ.cost? env aenv (elabAt ulG aenv (F+9) env
        (Circ.call "ulIteration"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO, GExpr.lit V]
          MapExpr.idM))
      = some { t := W*7 + W*7, toff := W*1 + W*1,
               cliff := (W - popcN V W) + ((W - popcN V W) + popcN TV WD),
               rot := 0, meas := 0 } :=
  ulIteration_cost_G F W WD PB PS TO TV (GExpr.lit V) env aenv hTa

/-- ★ the `clifford` line as a VALUE — `2·(w − popc(w,v)) + popc(W, T[tOff+v])`, i.e. §3's and
    §4's values combined and nothing new. -/
theorem v_it_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (W WD TO V TV : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
          (SExpr.app "popc" [SExpr.var "W",
            SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))
      = ((2 * (W - popcN V W) + popcN TV WD : Nat) : ℂ) :=
  valN_add de (F+2) c _ _ (2 * (W - popcN V W)) (popcN TV WD)
    (valN_mul de (F+2) c _ _ 2 (W - popcN V W) (valN_lit _ _ _ _)
      (v_af_gen de hlkP hlkB F c W V hw hv))
    (v_wc_gen de hlkP hlkB F c WD TO V TV hwd hto hv hTc)

/-- the `ulD` instance. -/
theorem v_it (F : Nat) (c : Ctx) (W WD TO V TV : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    SExpr.evalF ulD (F+2) c
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
          (SExpr.app "popc" [SExpr.var "W",
            SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))
      = ((2 * (W - popcN V W) + popcN TV WD : Nat) : ℂ) :=
  v_it_gen ulD ul_popc_lookup ul_bit_lookup F c W WD TO V TV hw hwd hto hv hTc

theorem ulIteration_specCostOK (F : Nat) (c : Ctx) (W WD TO V TV : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ)) :
    specCostOK rIT ulD (F+2) c
      { t := 14 * W, toff := 2 * W, cliff := 2 * (W - popcN V W) + popcN TV WD,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulIteration_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*W)
      (valN_mul ulD (F+2) c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
  · exact toI_of_natCast_eq (m := 14*W)
      (valN_mul ulD (F+2) c _ _ 14 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
  · exact toI_of_natCast_eq (m := 2 * (W - popcN V W) + popcN TV WD)
      (v_it F c W WD TO V TV hw hwd hto hv hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ulIteration_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD TO V TV : Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((V : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + V) = ((TV : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 2 * (W - popcN V W) + popcN TV WD) :
    ¬ specCostOK rIT ulD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add
        (SExpr.mul (SExpr.lit 2)
          (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
        (SExpr.app "popc" [SExpr.var "W",
          SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])) ∈ rIT.resource := by
    rw [ulIteration_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF ulD (F+2) c
      (SExpr.add
        (SExpr.mul (SExpr.lit 2)
          (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
        (SExpr.app "popc" [SExpr.var "W",
          SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2 * (W - popcN V W) + popcN TV WD)
        (v_it F c W WD TO V TV hw hwd hto hv hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `w = 2`, `W = 4`, `v = 1`, `T[tOff+1] = 3`: the true `clifford` is
    `2·(2 − 1) + popc(4,3) = 2 + 2 = 4`, which is what `Circ.cost?` reports. -/
theorem ulIteration_refutes_five_at_the_measured_point (F : Nat) (c : Ctx) (TO : Nat)
    (hw : c.lookupVar "w" = ((2 : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((4 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ)) (hv : c.lookupVar "v" = ((1 : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (TO + 1) = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK rIT ulD (F+2) c { cliff := 5 } :=
  ulIteration_refutes_a_wrong_clifford F c 2 4 TO 1 3 hw hwd hto hv hTc { cliff := 5 }
    (by decide)

#print axioms ulIteration_cost
#print axioms ulIteration_specCostOK
#print axioms ulIteration_refutes_a_wrong_clifford


/-! ## §5b ★★★★★★ `ulMultiIteration` — THE Σ ROW, AND IT IS THE ONE WINDOWED DEPENDS ON

★ `for 0 ≤ k < 2^w: ulIteration(…, (2^w − 1) − k)`.  The cell is a CALL whose cost VARIES with `k`
(through both `popc(w, v)` and the table entry `T[tOff+v]`), so this is
`CostCallLoop.cost_call_forRange_sum_env` — the Σ form — and NOT the constant-cell one the ladder
rows use.  `Finset.sum_range_reflect` then turns the reversed index back into the `.prog`'s own
`Σ v < 2^w`.

⚠⚠ **THE FUEL IS FORCED BY `hga`, NOT BY THE COST CHAIN.**  `groundAfter` recurses on fuel and its
certificate must be a NUMERAL, so `fc` has to exceed the CELL'S CALL DEPTH — through `ulIteration`,
into each of its five callees, down to the primitive.  `fc = 12` does it, and `hfc : 12 ≤ F + 12`
is `omega`; the row therefore states at `F + 14`, not the `F + 11` the cost chain alone would want.
★ `hga` itself is `rfl`: the certificate never evaluates an index or a bound, so it closes through
the call at symbolic `w`/`W`/`posBase`/`posStride`/`tOff`.

⚠ THE TABLE IS A FUNCTION NOW.  Each trip reads a DIFFERENT row (`T[tOff + (2^w−1−k)]`), so the
hypothesis is `TV : Nat → Nat` rather than one value — which is exactly why the Σ cannot collapse
to a constant-cell rule. -/

/-- ★ `ulIteration`'s cost, NORMALISED.  Same theorem, arithmetic tidied, so the Σ below sums a
    readable summand rather than `W*7 + W*7`. -/
theorem ulIteration_cost2 (F W WD PB PS TO TV : Nat) (vE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hTa : ∀ e : VarEnv,
      GExpr.eval e aenv
        (GExpr.idx "T" (GExpr.add (GExpr.lit TO) (GExpr.lit (vE.eval env aenv)))) = TV) :
    Circ.cost? env aenv (elabAt ulG aenv (F+9) env
        (Circ.call "ulIteration"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO, vE]
          MapExpr.idM))
      = some { t := 14*W, toff := 2*W,
               cliff := 2*(W - popcN (vE.eval env aenv) W) + popcN TV WD,
               rot := 0, meas := 0 } := by
  refine Eq.trans (ulIteration_cost_G F W WD PB PS TO TV vE env aenv hTa) ?_
  simp only [Option.some.injEq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★ the `List`-sum `evalF_sum_nat` answers with IS the `Finset`-sum the cost rail produces.
    ⚠ A fold reconciliation, nothing arithmetic — but without it the two halves of the row would
    be about two different sums. -/
theorem list_range_map_sum (g : Nat → Nat) :
    ∀ m, ((List.range m).map g).sum = ∑ k ∈ Finset.range m, g k := by
  intro m
  induction m with
  | zero => rfl
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

qparmspec_def rMI from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulMultiIteration"

theorem ulMultiIteration_resource_is_the_parse :
    rMI.resource
      = [(ResKey.toffoli,
           SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))),
         (ResKey.t,
           SExpr.mul (SExpr.mul (SExpr.lit 14) (SExpr.var "w"))
             (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))),
         (ResKey.clifford,
           SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
             (SExpr.add
               (SExpr.mul (SExpr.lit 2)
                 (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
               (SExpr.app "popc" [SExpr.var "W",
                 SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.mul (SExpr.mul (SExpr.lit 2) (SExpr.var "w"))
               (SExpr.pow (SExpr.lit 2) (SExpr.var "w")))
             (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
               (SExpr.add
                 (SExpr.mul (SExpr.lit 2)
                   (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
                 (SExpr.app "popc" [SExpr.var "W",
                   SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))))] := rfl

theorem ulMultiIteration_resource_is_not_empty : rMI.resource ≠ [] := by
  rw [ulMultiIteration_resource_is_the_parse]; simp

/-- ★★★★★★ **THE PRICED PARSE.**  ⚠ `TV` is a FUNCTION — every trip reads a different table row. -/
theorem ulMultiIteration_cost (F W WD PB PS TO : Nat) (env : VarEnv) (aenv : ArrEnv)
    (TV : Nat → Nat)
    (hTa : ∀ (v : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit TO) (GExpr.lit v))) = TV v) :
    Circ.cost? env aenv (elabAt ulG aenv (F+14) env
        (Circ.call "ulMultiIteration"
          [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM))
      = some { t := ∑ _k ∈ Finset.range (2^W), 14*W,
               toff := ∑ _k ∈ Finset.range (2^W), 2*W,
               cliff := ∑ v ∈ Finset.range (2^W),
                          (2*(W - popcN v W) + popcN (TV v) WD),
               rot := 0, meas := 0 } := by
  have hstep := FormalRV.QParamSpec.CostCallLoop.cost_call_forRange_sum_env
    (genv := ulG) (aenv := aenv) env env (F+12) 12
    (name := "ulMultiIteration") rfl
    [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO]
    (m := MapExpr.idM) rfl rfl
    (v := "k") (lo := GExpr.lit 0) (hi := GExpr.pow (GExpr.lit 2) (GExpr.lit W))
    (cell := Circ.call "ulIteration"
      [GExpr.lit W, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO,
       GExpr.sub (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit W)) (GExpr.lit 1))
         (GExpr.var "k")] MapExpr.idM)
    rfl (by omega) rfl
    (fun k => ({ t := 14*W, toff := 2*W,
                 cliff := 2*(W - popcN (2^W - 1 - (0+k)) W) + popcN (TV (2^W - 1 - (0+k))) WD,
                 rot := 0, meas := 0 } : Cost))
    (fun k => ulIteration_cost2 (F+3) W WD PB PS TO (TV (2^W - 1 - (0+k)))
      (GExpr.sub (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit W)) (GExpr.lit 1))
        (GExpr.var "k"))
      (("k", 0 + k) :: env) aenv (fun e => hTa (2^W - 1 - (0+k)) e))
  refine Eq.trans hstep ?_
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero, Nat.zero_add, Option.some.injEq, Cost.mk.injEq]
  -- ⚠ the `t`/`toff`/`rot`/`meas` conjuncts are `True` after `simp only`, not equations — `rfl`
  --   does not inhabit `True`.  Same trap as the `and_intros <;> omega` one, one layer out.
  refine ⟨trivial, trivial, ?_, by simp, by simp⟩
  exact Finset.sum_range_reflect
    (fun v => 2*(W - popcN v W) + popcN (TV v) WD) (2^W)

/-- ★ the `clifford` line as a VALUE — the `.prog`'s own `Σ v < 2^w`, through `evalF_sum_nat`.

    ⚠⚠ THE SUMMAND CARRIES BOTH A `SExpr.sub` AND A `SExpr.idx` UNDER THE BINDER, which is what
    made this row look harder than it is.  Neither needs anything new: `popcN_le` discharges the
    `sub` (§1) and `evalF_idx_any` the `idx` (§4), both at the EXTENDED context — and `withVar "v"`
    shadows nothing the summand reads except `v` itself. -/
theorem v_mi_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (W WD TO : Nat) (TV : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ j, c.lookupArr "T" (TO + j) = ((TV j : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c
        (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
            (SExpr.app "popc" [SExpr.var "W",
              SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])))
      = (((∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD)) : Nat) : ℂ) := by
  have hbd : toN (SExpr.evalF de (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) = 2^W :=
    valN_toN (valN_pow de (F+2) c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
  have hpt : ∀ j, j < 2^W →
      SExpr.evalF de (F+2) (c.withVar "v" ((j : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
            (SExpr.app "popc" [SExpr.var "W",
              SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))
        = (((2*(W - popcN j W) + popcN (TV j) WD : Nat)) : ℂ) := by
    intro j _
    have hw2 : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "w" = ((W : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hw
    have hwd2 : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "W" = ((WD : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hwd
    have hto2 : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TO : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hto
    have hv2 : (c.withVar "v" ((j : ℕ) : ℂ)).lookupVar "v" = ((j : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hTc2 : (c.withVar "v" ((j : ℕ) : ℂ)).lookupArr "T" (TO + j) = ((TV j : ℕ) : ℂ) := by
      simpa [Ctx.withVar] using hTc j
    exact v_it_gen de hlkP hlkB F (c.withVar "v" ((j : ℕ) : ℂ)) W WD TO j (TV j)
      hw2 hwd2 hto2 hv2 hTc2
  rw [evalF_sum_nat de (F+2) c "v" _ _ (2^W)
        (fun j => 2*(W - popcN j W) + popcN (TV j) WD) hbd hpt,
      list_range_map_sum]

/-- the `ulD` instance — `ulMultiIteration`'s own column reads unchanged. -/
theorem v_mi (F : Nat) (c : Ctx) (W WD TO : Nat) (TV : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ j, c.lookupArr "T" (TO + j) = ((TV j : ℕ) : ℂ)) :
    SExpr.evalF ulD (F+2) c
        (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
          (SExpr.add
            (SExpr.mul (SExpr.lit 2)
              (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
            (SExpr.app "popc" [SExpr.var "W",
              SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])))
      = (((∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD)) : Nat) : ℂ) :=
  v_mi_gen ulD ul_popc_lookup ul_bit_lookup F c W WD TO TV hw hwd hto hTc

theorem ulMultiIteration_specCostOK (F : Nat) (c : Ctx) (W WD TO : Nat) (TV : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ j, c.lookupArr "T" (TO + j) = ((TV j : ℕ) : ℂ)) :
    specCostOK rMI ulD (F+2) c
      { t := 14*W*2^W, toff := 2*W*2^W,
        cliff := ∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD),
        rot := 0, meas := 0 } := by
  have hpow : SExpr.evalF ulD (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
      = ((2^W : Nat) : ℂ) :=
    valN_pow ulD (F+2) c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw)
  intro key val hmem
  rw [ulMultiIteration_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*W*2^W)
      (valN_mul ulD (F+2) c _ _ (2*W) (2^W)
        (valN_mul ulD (F+2) c _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw)) hpow)
  · exact toI_of_natCast_eq (m := 14*W*2^W)
      (valN_mul ulD (F+2) c _ _ (14*W) (2^W)
        (valN_mul ulD (F+2) c _ _ 14 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw)) hpow)
  · exact toI_of_natCast_eq
      (m := ∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD))
      (v_mi F c W WD TO TV hw hwd hto hTc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key

theorem ulMultiIteration_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (W WD TO : Nat)
    (TV : Nat → Nat)
    (hw : c.lookupVar "w" = ((W : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WD : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ j, c.lookupArr "T" (TO + j) = ((TV j : ℕ) : ℂ))
    (k : Cost)
    (hk : k.cliff ≠ ∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD)) :
    ¬ specCostOK rMI ulD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
          (SExpr.app "popc" [SExpr.var "W",
            SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]))) ∈ rMI.resource := by
    rw [ulMultiIteration_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF ulD (F+2) c
      (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))
        (SExpr.add
          (SExpr.mul (SExpr.lit 2)
            (SExpr.sub (SExpr.var "w") (SExpr.app "popc" [SExpr.var "w", SExpr.var "v"])))
          (SExpr.app "popc" [SExpr.var "W",
            SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))])))) := h _ _ hmem
  rw [← toI_of_natCast_eq
        (m := ∑ v ∈ Finset.range (2^W), (2*(W - popcN v W) + popcN (TV v) WD))
        (v_mi F c W WD TO TV hw hwd hto hTc)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED at `w = 2`, `W = 4`, table `[5,3,9,14]`: the Σ is `6+4+4+3 = 17`, which is exactly
    what `Circ.cost?` reports for the whole loop.  A claimed `5` really is refused. -/
theorem ulMultiIteration_refutes_five_at_the_measured_point (F : Nat) (c : Ctx) (TO : Nat)
    (hw : c.lookupVar "w" = ((2 : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((4 : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TO : ℕ) : ℂ))
    (hTc : ∀ j, c.lookupArr "T" (TO + j) = ((([5,3,9,14].getD j 0) : ℕ) : ℂ)) :
    ¬ specCostOK rMI ulD (F+2) c { cliff := 5 } :=
  ulMultiIteration_refutes_a_wrong_clifford F c 2 4 TO (fun j => [5,3,9,14].getD j 0)
    hw hwd hto hTc { cliff := 5 } (by decide)

/-- ⚠⚠ AND THE Σ REALLY IS `17` AT THAT POINT — the number `Circ.cost?` printed, pinned as a
    theorem so the refutation above is about a MEASURED value and not a placeholder. -/
theorem the_measured_multi_iteration_sum :
    (∑ v ∈ Finset.range (2^2),
      (2*(2 - popcN v 2) + popcN ([5,3,9,14].getD v 0) 4)) = 17 := by decide

#print axioms ulMultiIteration_cost
#print axioms ulMultiIteration_specCostOK
#print axioms ulMultiIteration_refutes_a_wrong_clifford



/-! ## §6 ⚠⚠ ANTI-VACUITY — THE PARAMETRIC THEOREMS REPRODUCE THE MEASURED WALK

★ These instantiate the lemmas above at the points `#eval Circ.cost? …` was run at, and pin the
numbers it printed.  ⚠⚠ THE POPCOUNTS DIFFER ON PURPOSE, and for `ulAddrFlips` they include BOTH
EXTREMES — `popc(4,15) = 4` (every bit set, so ZERO flips) and `popc(4,0) = 0` (no bit set, so
FOUR flips).  A row that had the complement backwards passes at neither. -/

theorem the_measured_addrflips :
    4 - popcN 5 4 = 2 ∧ 4 - popcN 15 4 = 0 ∧ 4 - popcN 0 4 = 4 ∧ 5 - popcN 9 5 = 3 := by decide

theorem the_measured_wordcnots : popcN 5 4 = 2 ∧ popcN 14 4 = 3 := by decide

example (aenv : ArrEnv) : Circ.cost? [] aenv (elabAt ulG aenv 24 []
    (Circ.call "ulAddrFlips" [GExpr.lit 4, GExpr.lit 5] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 4 - popcN 5 4, rot := 0, meas := 0 } :=
  ulAddrFlips_cost 20 4 5 [] aenv

/-- ★ EVERY BIT SET — the loop fires ZERO times.  This is the point a backwards complement fails. -/
example (aenv : ArrEnv) : Circ.cost? [] aenv (elabAt ulG aenv 24 []
    (Circ.call "ulAddrFlips" [GExpr.lit 4, GExpr.lit 15] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 4 - popcN 15 4, rot := 0, meas := 0 } :=
  ulAddrFlips_cost 20 4 15 [] aenv

/-- ★ NO BIT SET — the loop fires `w` times. -/
example (aenv : ArrEnv) : Circ.cost? [] aenv (elabAt ulG aenv 24 []
    (Circ.call "ulAddrFlips" [GExpr.lit 4, GExpr.lit 0] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 4 - popcN 0 4, rot := 0, meas := 0 } :=
  ulAddrFlips_cost 20 4 0 [] aenv

example (aenv : ArrEnv) : Circ.cost? [] aenv (elabAt ulG aenv 24 []
    (Circ.call "ulAddrFlips" [GExpr.lit 5, GExpr.lit 9] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 5 - popcN 9 5, rot := 0, meas := 0 } :=
  ulAddrFlips_cost 20 5 9 [] aenv


/-! ## §7 ⚠ WHAT THIS FILE DOES **NOT** CLOSE

`unarylookup.prog` has TEN gadgets.  Four were closed by `CorpusArithResourceUnaryLookup`, three
are closed here, and THREE remain:

  * **`ulMultiIteration`** — ORDINARY WORK, not a blocker.  Its body is a call-cell loop whose cell
    is `ulIteration` REINDEXED `k ↦ 2^w − 1 − k`, so the cost side is
    `CostCallLoop.cost_call_forRange_sum_env` (the cell varies with `k`, so the Σ form, not the
    constant one) followed by `Finset.sum_range_reflect` — exactly the two rails §3 already spends.
    ★ MEASURED at `(w,W) = (2,4)` over the table `[5,3,9,14]`: `(t,toff,cliff) = (112,16,17)`, and
    the `.prog`'s `Σ v < 2^w . (2(w−popc(w,v)) + popc(W, T[tOff+v]))` evaluates to `[6,4,4,3]`
    summing to **17** — it AGREES.  ⚠ What it still needs is the SPEC side: the declared value is
    an `SExpr.sum`, so it wants `QParamEval.evalF_sum_nat` at a summand that contains BOTH a
    `SExpr.sub` (needing §1's `popcN_le` under the binder) and a `SExpr.idx`.  That is assembly,
    not a missing rule.  ⚠ `hfc` forces the row's fuel: `groundAfter` must be certified at a
    NUMERAL exceeding the cell's call depth, so the statement has to be at `F + 14`, not `F + 11`.

  * **`ulGrayWalk`, `ulGrayRead`** — BLOCKED, and by the one blocker the campaign already knows:
    `ulGrayWalk` CALLS ITSELF (`unarylookup.prog:146`), so no rule on the
    `unrollAsc`/`unrollDown`/`unrollHead` rail applies and `QParamSpec/CostSelfRec.lean` — which
    proves the recurrence — is not yet instantiable.  ⚠ Do NOT re-survey these: the obstruction is
    measured and recorded (the two recursive children land at `f − 6` and `f − 8`, two fuel apart,
    while the rule wants both at one index).  Seventeen rows tree-wide sit behind it. -/

end FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter
