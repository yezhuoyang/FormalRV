/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceModAdd — ★★★★★
  **THE RESOURCE COLUMN FOR `FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog`.**

  ★ WHY A SEPARATE FILE, LIKE `CorpusArithResource`.  `CorpusArithModularAdder.lean` owns the
  STATE column of this `.prog` and is edited by another lane.  Declaring this file's own
  `prog_env` / `qparmspec_defs` keeps the resource campaign from colliding with it and costs
  nothing: a `prog_env` is a re-read of the same text, not a second source.

  ★ SIX PIECES PER ROW, and all six or the row does not count:
      `_resource_is_the_parse`  the parsed block, pinned by `rfl` (anti-drift)
      `_resource_is_not_empty`  ⚠⚠ `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so an EMPTY list
                                holds of EVERY cost — without this the column is green and dead
      `_cost`                   `Circ.cost?` of the elaborated call, at a LITERAL fuel
      `_specCostOK`             the parsed block met by the priced cost
      `_refutes_a_wrong_*`      ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`
      `#verify_clean`           axioms exactly `propext`, `Classical.choice`, `Quot.sound`
  and, for the five PARAMETRIC rows (all but `maCopyFlag`), an INHABITED instance of the negative
  control, so that it is not a statement about an empty family.

  ⚠⚠ **WHAT IS NOT HERE, AND WHY — READ THIS BEFORE PLANNING THE NEXT ROW.**  Nine of the
  fifteen gadgets in this `.prog` reach `gidAdder` (through `maAddConst` / `maCondAdd`), and
  `gidAdder`'s own body is
      `gidForwardFull(n) ⨾ gidFinalCxCascade(n) ⨾ gidForwardFullRevPatched(n)`
  whose third factor is `gidLastRevPatched(n-1) ⨾ gidPropRevPatched(n-1)`, and
  `gidPropRevPatched` is written `for n > j ≥ 0:` — a DESCENDING loop.  `elabAt` compiles that to
  `FormalRV.QParam.unrollDown` / `downFrom` (`Elab.lean:356,379`), and **this tree has no cost
  rule for `unrollDown` at all**: `Core.Ledger.unrollAsc` / `unrollAsc_head_rest` and
  `Grover.cost_unrollAsc_sum` / `_const` all walk the ASCENDING fold, whose peel is at the tail,
  and `Elab.downFrom_succ` proves the descending shape has no seed-independent peel.
  (`Audit/CainXu2026/ResourceProof.lean:1229` records the same hole from the other side.)
  So those nine rows are DEFERRED ON A NAMED RAIL HOLE, not on arithmetic — their numbers were
  re-measured here against `Circ.cost?` and every one of them is RIGHT.  §7 records the
  measurements so the next agent does not re-derive them.

  ⚠ THE FUEL MUST BE A NUMERAL — `elabAt … (F+4) …` does not reduce and the `rfl` then fails with
  a metavariable mismatch that READS LIKE A WRONG COST.  Literal fuel, `env` quantified.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `ops` and `qubits`
  dispatch to `True`.  The `trivial`s below are one per line so that stays visible: those keys are
  DECORATION, not claims.

  ⚠ THE TWO `popc` ROWS ARE STATED AT FUEL `F + 2`, NOT AT ARBITRARY `F`.  `.app` is the only
  fuel-consuming arm of `SExpr.evalF` (`QParamExpr.lean:441`) and `popc(n,x) = Σ b < n . bit(x,b)`
  is a define whose body calls a second define, so the block genuinely does not evaluate below
  fuel 2.  `F + 2` quantifies over every fuel that can evaluate it, which is the honest form.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean, and `touch` does not either.
  After editing `gidney_modadd.prog`, change THIS file or the `rfl` pins silently keep the OLD
  parse.

  ⚠ WIRING: this module is NOT reachable from `FormalRV.lean` until an `import` is added there —
  `CorpusArithResource` spent a whole session outside the build graph for exactly that reason
  (`367ea4ac`).  Add `import FormalRV.Arithmetic.Corpus.CorpusArithResourceModAdd` alongside it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceModAdd

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_call_forRange_sum cost_call_forRange_const)

/-! ## §0 THE FILE, AS A PARSE -/

prog_env maG from "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"
qparmspec_defs maGD from "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog"

/-- ⚠ ANTI-DRIFT: 30 = this file's own 15 gadgets plus the 15 it reads through
    `use ../RippleCarryAdder/gidney.prog`.  A gadget added on either side breaks the build here. -/
theorem maG_count : maG.length = 30 := rfl

/-! ## §0b ★★★★ THE `popc` BRIDGE — the `.prog`'s own `define`, EVALUATED

⚠ `popc` is NOT inlined in this `.prog` the way DJ and Grover inline theirs: `gidney_modadd.prog`
declares `define popc(n, x) = Σ b < n . bit(x, b)` and `define bit(e, k) = (e >> k) % 2`, so a
`resource` line reading `popc(bits, cst)` parses to `SExpr.app "popc" […]` and reaching a number
means unfolding TWO nested defines.  ★ Nothing new is proved here: the `Σ` walk is
`QParamEval.evalF_sum_nat`, the summand is `QParamEval.evalF_bit_any`, and the `.app` step is
`QParamEval.evalF_app_any`.  This section is only the composition, done once for both rows. -/

/-- `popcN` (the rail's ℕ popcount, `Grover.lean:1925`) as a `List` sum — the shape
    `evalF_sum_nat` hands back.  ⚠ An arithmetic identity, NOT a loop rule. -/
theorem popcN_eq_list_sum (C : Nat) : ∀ n : Nat,
    popcN C n = ((List.range n).map (fun j => if C.testBit j then 1 else 0)).sum := by
  intro n
  induction n with
  | zero => simp [popcN]
  | succ t ih => rw [popcN_succ, ih, List.range_succ]; simp

theorem toN_natCast (m : Nat) : toN ((m : ℕ) : ℂ) = m := by simp [toN]

/-- ★★★★★ **`popc(A, B)` IS `popcN`.**  Stated at ABSTRACT argument expressions `A`/`B`, so both
    `popc(bits, N)` and `popc(bits, cst)` are instances and neither row re-derives it.
    ⚠ Fuel `F + 2`: one `.app` for `popc`, one for the `bit` it calls. -/
theorem popc_app_eval (F : Nat) (c : Ctx) (A B : SExpr) (nv xv : Nat)
    (hA : SExpr.evalF maGD (F + 1) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF maGD (F + 1) c B = ((xv : ℕ) : ℂ)) :
    SExpr.evalF maGD (F + 2) c (SExpr.app "popc" [A, B]) = ((popcN xv nv : ℕ) : ℂ) := by
  rw [evalF_app_any maGD (F + 1) c "popc" "popc" [A, B] _ rfl]
  rw [evalF_sum_nat maGD (F + 1) _ "b" (SExpr.var "n")
        (SExpr.app "bit" [SExpr.var "x", SExpr.var "b"]) nv
        (fun j => if xv.testBit j then 1 else 0)
        (by rw [evalF_var_any]
            show toN (SExpr.evalF maGD (F + 1) c A) = nv
            rw [hA]; exact toN_natCast nv)
        (by intro j _
            rw [evalF_app_any maGD F _ "bit" "bit" [SExpr.var "x", SExpr.var "b"] _ rfl]
            -- ⚠ `SExpr.evalF` is a WF recursion, so the callee `Ctx` is NOT defeq-transparent
            --   until the two argument evaluations are rewritten by their own arm.
            simp only [List.map_cons, List.map_nil, evalF_var_any]
            refine evalF_bit_any maGD F _ "e" "k" xv j ?_ ?_
            · show SExpr.evalF maGD (F + 1) c B = ((xv : ℕ) : ℂ)
              exact hB
            · rfl)]
  rw [popcN_eq_list_sum]


/-! ## §1 `maCopyFlag` — the leaf

★ A LEAF's cost is `rfl`: the body is one `CX`, so `elabAt` yields a closed term and `Circ.cost?`
folds it to a numeral at ANY `bits`/`flag`. -/

qparmspec_def maCopyFlagR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maCopyFlag"

theorem maCopyFlag_resource_is_the_parse :
    maCopyFlagR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 1), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 1),
         (ResKey.qubits, SExpr.lit 2)] := rfl

theorem maCopyFlag_resource_is_not_empty : maCopyFlagR.resource ≠ [] := by
  rw [maCopyFlag_resource_is_the_parse]; simp

theorem maCopyFlag_cost (bits flag : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] 16 env
        (Circ.call "maCopyFlag" [GExpr.lit bits, GExpr.lit flag] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := rfl

theorem maCopyFlag_specCostOK (F : Nat) (c : Ctx) :
    specCostOK maCopyFlagR maGD F c { t := 0, toff := 0, cliff := 1, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maCopyFlag_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem maCopyFlag_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 1) :
    ¬ specCostOK maCopyFlagR maGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 1) ∈ maCopyFlagR.resource := by
    rw [maCopyFlag_resource_is_the_parse]; simp
  -- ⚠ the type ascription is what REDUCES `specCostOK`'s `match` on the literal key.
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF maGD F c (SExpr.lit 1)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)] at h2
  exact hk (by exact_mod_cast h2)


/-! ## §2 `maRegSwap` — a CONSTANT-cell loop, PARAMETRIC in `n`

★ `cost_call_forRange_const` is the whole proof: the `call → forRange → cell` descent is the
rail's (`Grover.lean:2005`), the cell is three `CX`s and discharges with `fun k => rfl`. -/

qparmspec_def maRegSwapR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maRegSwap"

theorem maRegSwap_resource_is_the_parse :
    maRegSwapR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "n"))] := rfl

theorem maRegSwap_resource_is_not_empty : maRegSwapR.resource ≠ [] := by
  rw [maRegSwap_resource_is_the_parse]; simp

theorem maRegSwap_cost (n offA offB : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] 16 env
        (Circ.call "maRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3 * n, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.elabAt maG [] (14 + 2) env
      (Circ.call "maRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB]
        MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_const env env 14 (genv := maG) (aenv := []) (name := "maRegSwap") rfl
        [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] rfl rfl rfl
        ({ cliff := 3 } : Cost) n rfl (fun k => rfl)]
  simp [Nat.mul_comm]

theorem maRegSwap_specCostOK (F : Nat) (c : Ctx) (n : Nat)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) :
    specCostOK maRegSwapR maGD F c { t := 0, toff := 0, cliff := 3 * n, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maRegSwap_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3 * n)
      (by rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost` — the column can REFUSE. -/
theorem maRegSwap_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (n : Nat)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3 * n) :
    ¬ specCostOK maRegSwapR maGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "n"))
      ∈ maRegSwapR.resource := by
    rw [maRegSwap_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD F c (SExpr.mul (SExpr.lit 3) (SExpr.var "n"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3 * n)
        (by rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED: at `n = 4` the cost `{cliff := 11}` really is refused. -/
theorem maRegSwap_refutes_eleven_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK maRegSwapR maGD F c { cliff := 11 } :=
  maRegSwap_refutes_a_wrong_clifford F c 4 hn { cliff := 11 } (by decide)


/-! ## §3 `maRevRegSwap` — the same loop, the REVERSED pairing

⚠ The cell is `CX(offA + k, offB + (n-1-k))`, so the CIRCUIT differs from `maRegSwap`'s at every
`n ≥ 2` — but the COST does not: three `CX`s either way.  That is why the two rows are separate
statements over the same rule rather than one theorem quoted twice. -/

qparmspec_def maRevRegSwapR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maRevRegSwap"

theorem maRevRegSwap_resource_is_the_parse :
    maRevRegSwapR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "n"))] := rfl

theorem maRevRegSwap_resource_is_not_empty : maRevRegSwapR.resource ≠ [] := by
  rw [maRevRegSwap_resource_is_the_parse]; simp

theorem maRevRegSwap_cost (n offA offB : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] 16 env
        (Circ.call "maRevRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3 * n, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.elabAt maG [] (14 + 2) env
      (Circ.call "maRevRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB]
        MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_const env env 14 (genv := maG) (aenv := []) (name := "maRevRegSwap") rfl
        [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] rfl rfl rfl
        ({ cliff := 3 } : Cost) n rfl (fun k => rfl)]
  simp [Nat.mul_comm]

theorem maRevRegSwap_specCostOK (F : Nat) (c : Ctx) (n : Nat)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) :
    specCostOK maRevRegSwapR maGD F c
      { t := 0, toff := 0, cliff := 3 * n, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maRevRegSwap_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3 * n)
      (by rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem maRevRegSwap_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (n : Nat)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3 * n) :
    ¬ specCostOK maRevRegSwapR maGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "n"))
      ∈ maRevRegSwapR.resource := by
    rw [maRevRegSwap_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD F c (SExpr.mul (SExpr.lit 3) (SExpr.var "n"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3 * n)
        (by rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

theorem maRevRegSwap_refutes_eleven_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK maRevRegSwapR maGD F c { cliff := 11 } :=
  maRevRegSwap_refutes_a_wrong_clifford F c 4 hn { cliff := 11 } (by decide)


/-! ## §4 `maMultTargetSwap` — the same rule, over `multBits`

⚠ THE ROW IS PARAMETRIC IN `multBits`, NOT IN `bits`.  `bits` appears only in the WIRE indices
`3*bits + 5 + k`, which the cost walk never reads — so `bits` is universally quantified in the
cost statement and does not appear in the answer. -/

qparmspec_def maMultTargetSwapR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maMultTargetSwap"

theorem maMultTargetSwap_resource_is_the_parse :
    maMultTargetSwapR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "multBits")),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "multBits"))] := rfl

theorem maMultTargetSwap_resource_is_not_empty : maMultTargetSwapR.resource ≠ [] := by
  rw [maMultTargetSwap_resource_is_the_parse]; simp

theorem maMultTargetSwap_cost (bits multBits : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] 16 env
        (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3 * multBits, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.elabAt maG [] (14 + 2) env
      (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits]
        MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_const env env 14 (genv := maG) (aenv := [])
        (name := "maMultTargetSwap") rfl [GExpr.lit bits, GExpr.lit multBits] rfl rfl rfl
        ({ cliff := 3 } : Cost) multBits rfl (fun k => rfl)]
  simp [Nat.mul_comm]

theorem maMultTargetSwap_specCostOK (F : Nat) (c : Ctx) (multBits : Nat)
    (hm : c.lookupVar "multBits" = ((multBits : ℕ) : ℂ)) :
    specCostOK maMultTargetSwapR maGD F c
      { t := 0, toff := 0, cliff := 3 * multBits, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maMultTargetSwap_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3 * multBits)
      (by rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hm]; push_cast; ring)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem maMultTargetSwap_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (multBits : Nat)
    (hm : c.lookupVar "multBits" = ((multBits : ℕ) : ℂ)) (k : Cost)
    (hk : k.cliff ≠ 3 * multBits) :
    ¬ specCostOK maMultTargetSwapR maGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "multBits"))
      ∈ maMultTargetSwapR.resource := by
    rw [maMultTargetSwap_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD F c (SExpr.mul (SExpr.lit 3) (SExpr.var "multBits"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3 * multBits)
        (by rw [evalF_mul_any, evalF_lit_any, evalF_var_any, hm]; push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

theorem maMultTargetSwap_refutes_ten_at_three (F : Nat) (c : Ctx)
    (hm : c.lookupVar "multBits" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK maMultTargetSwapR maGD F c { cliff := 10 } :=
  maMultTargetSwap_refutes_a_wrong_clifford F c 3 hm { cliff := 10 } (by decide)


/-! ## §5 `maPrepConst` — the BITMASK loop, and `popc` on both sides

★★★ THIS IS THE ROW THE `popc` MACHINERY EXISTS FOR.  `elabAt` decides `if (cst >> k) % 2 = 1` at
ELABORATION time (`elab_ite`), so cell `k` is EITHER an `X` OR `skip` — a VARYING cell, which
`cost_unrollAsc_sum` (through `cost_call_forRange_sum`) already walks.  `Grover.sum_bitmask` turns
the componentwise answer into `popcN cst bits`, and §0b turns the PARSED `popc(bits, cst)` into
the same number.  ⚠ `cost_unrollAsc_const` genuinely does NOT apply: at `cst = 5` cell 0 costs a
clifford and cell 1 costs nothing. -/

qparmspec_def maPrepConstR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maPrepConst"

theorem maPrepConst_resource_is_the_parse :
    maPrepConstR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.qubits, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])] := rfl

theorem maPrepConst_resource_is_not_empty : maPrepConstR.resource ≠ [] := by
  rw [maPrepConst_resource_is_the_parse]; simp

/-- ⚠ **STATED AT `F + 16`, NOT AT THE LITERAL `16`.**  A caller's parse puts this callee at
    whatever fuel the CALLER had minus one, and `maAddConst` / `maCondAdd` sit above it at
    `F + 19` — so a pin at the numeral `16` cannot be composed.  Groundness saturation
    (`Elab.elab_lower_ge`) does NOT rescue a numeral pin here: §7b′ records that the witness
    `isGround (elabAt … f env c) = true` is not computable at a SYMBOLIC `bits`, because `elabAt`
    produces `unrollAsc … (bits - 0)`.  The fuel variable is the honest form and the proof is
    unchanged — `14` becomes `F + 14`. -/
theorem maPrepConst_cost (F bits cst : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 16) env
        (Circ.call "maPrepConst" [GExpr.lit bits, GExpr.lit cst] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN cst bits, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.elabAt maG [] ((F + 14) + 2) env
      (Circ.call "maPrepConst" [GExpr.lit bits, GExpr.lit cst] MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_sum env env (F + 14) (genv := maG) (aenv := [])
        (name := "maPrepConst") rfl [GExpr.lit bits, GExpr.lit cst] rfl rfl
        (v := "k") (lo := GExpr.lit 0) (hi := GExpr.lit bits)
        (cell := Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "k"))
                   (Circ.X ((GExpr.lit 3).mul (GExpr.var "k"))) Circ.skip) rfl
        (fun k => ({ cliff := if Nat.testBit cst k then 1 else 0 } : Cost))
        (fun k => by
          show (FormalRV.QParam.elabAt maG [] ((F + 13) + 1) (("k", 0 + k) :: env)
              (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "k"))
                (Circ.X ((GExpr.lit 3).mul (GExpr.var "k"))) Circ.skip)).costN? 0 env [] = _
          rw [FormalRV.QParam.elab_ite]
          cases hb : Nat.testBit cst k <;> simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hb] <;> rfl)]
  simp only [Nat.sub_zero, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Finset.sum_const_zero]
  rw [sum_bitmask cst 1 bits]
  simp

theorem maPrepConst_specCostOK (F : Nat) (c : Ctx) (bits cst : Nat)
    (hb : c.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cst : ℕ) : ℂ)) :
    specCostOK maPrepConstR maGD (F + 2) c
      { t := 0, toff := 0, cliff := popcN cst bits, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maPrepConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN cst bits)
      (popc_app_eval F c (SExpr.var "bits") (SExpr.var "cst") bits cst
        (by rw [evalF_var_any]; exact hb) (by rw [evalF_var_any]; exact hc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem maPrepConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (bits cst : Nat)
    (hb : c.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((cst : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ popcN cst bits) :
    ¬ specCostOK maPrepConstR maGD (F + 2) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])
      ∈ maPrepConstR.resource := by
    rw [maPrepConst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD (F + 2) c
              (SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN cst bits)
        (popc_app_eval F c (SExpr.var "bits") (SExpr.var "cst") bits cst
          (by rw [evalF_var_any]; exact hb) (by rw [evalF_var_any]; exact hc))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED — `popc(4, 5) = 2`, so `{cliff := 3}` is refused.
    ★ This is also the ANTI-VACUITY pin on `popc` itself: it counts BITS, not trips. -/
theorem maPrepConst_refutes_three_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK maPrepConstR maGD (F + 2) c { cliff := 3 } :=
  maPrepConst_refutes_a_wrong_clifford F c 4 5 hb hc { cliff := 3 } (by decide)


/-! ## §6 `maPrepMasked` — the same bitmask loop, through the FLAG

⚠ The cell is `CX(flag, 3*k)` where `maPrepConst`'s is `X(3*k)`, and the mask is `N` not `cst` —
same rule, different `popc` argument.  ⚠ `flag` is universally quantified in the cost statement:
it is a WIRE INDEX and the cost walk never reads it. -/

qparmspec_def maPrepMaskedR from
  "FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog" for "maPrepMasked"

theorem maPrepMasked_resource_is_the_parse :
    maPrepMaskedR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "N"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "popc" [SExpr.var "bits", SExpr.var "N"]),
         (ResKey.qubits, SExpr.add (SExpr.app "popc" [SExpr.var "bits", SExpr.var "N"])
                                    (SExpr.lit 1))] := rfl

theorem maPrepMasked_resource_is_not_empty : maPrepMaskedR.resource ≠ [] := by
  rw [maPrepMasked_resource_is_the_parse]; simp

/-- ⚠ FUEL-GENERAL for the same reason as `maPrepConst_cost` above — `maCondAdd` composes it. -/
theorem maPrepMasked_cost (F bits N flag : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt maG [] (F + 16) env
        (Circ.call "maPrepMasked" [GExpr.lit bits, GExpr.lit N, GExpr.lit flag] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN N bits, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.elabAt maG [] ((F + 14) + 2) env
      (Circ.call "maPrepMasked" [GExpr.lit bits, GExpr.lit N, GExpr.lit flag]
        MapExpr.idM)).costN? 0 env [] = _
  rw [cost_call_forRange_sum env env (F + 14) (genv := maG) (aenv := [])
        (name := "maPrepMasked") rfl [GExpr.lit bits, GExpr.lit N, GExpr.lit flag] rfl rfl
        (v := "k") (lo := GExpr.lit 0) (hi := GExpr.lit bits)
        (cell := Circ.ite (GPred.testBit (GExpr.lit N) (GExpr.var "k"))
                   (Circ.CX (GExpr.lit flag) ((GExpr.lit 3).mul (GExpr.var "k"))) Circ.skip) rfl
        (fun k => ({ cliff := if Nat.testBit N k then 1 else 0 } : Cost))
        (fun k => by
          show (FormalRV.QParam.elabAt maG [] ((F + 13) + 1) (("k", 0 + k) :: env)
              (Circ.ite (GPred.testBit (GExpr.lit N) (GExpr.var "k"))
                (Circ.CX (GExpr.lit flag) ((GExpr.lit 3).mul (GExpr.var "k")))
                Circ.skip)).costN? 0 env [] = _
          rw [FormalRV.QParam.elab_ite]
          cases hb : Nat.testBit N k <;> simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hb] <;> rfl)]
  simp only [Nat.sub_zero, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Finset.sum_const_zero]
  rw [sum_bitmask N 1 bits]
  simp

theorem maPrepMasked_specCostOK (F : Nat) (c : Ctx) (bits N : Nat)
    (hb : c.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((N : ℕ) : ℂ)) :
    specCostOK maPrepMaskedR maGD (F + 2) c
      { t := 0, toff := 0, cliff := popcN N bits, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [maPrepMasked_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN N bits)
      (popc_app_eval F c (SExpr.var "bits") (SExpr.var "N") bits N
        (by rw [evalF_var_any]; exact hb) (by rw [evalF_var_any]; exact hN))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem maPrepMasked_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (bits N : Nat)
    (hb : c.lookupVar "bits" = ((bits : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ popcN N bits) :
    ¬ specCostOK maPrepMaskedR maGD (F + 2) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "N"])
      ∈ maPrepMaskedR.resource := by
    rw [maPrepMasked_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF maGD (F + 2) c
              (SExpr.app "popc" [SExpr.var "bits", SExpr.var "N"])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN N bits)
        (popc_app_eval F c (SExpr.var "bits") (SExpr.var "N") bits N
          (by rw [evalF_var_any]; exact hb) (by rw [evalF_var_any]; exact hN))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ INHABITED — `popc(5, 21) = 3`, so `{cliff := 5}` (the TRIP count) is refused. -/
theorem maPrepMasked_refutes_five_at_five_twentyone (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((5 : ℕ) : ℂ))
    (hN : c.lookupVar "N" = ((21 : ℕ) : ℂ)) :
    ¬ specCostOK maPrepMaskedR maGD (F + 2) c { cliff := 5 } :=
  maPrepMasked_refutes_a_wrong_clifford F c 5 21 hb hN { cliff := 5 } (by decide)


/-! ## §7 ⚠⚠ THE NINE ROWS THIS FILE DOES NOT CLOSE — ✅ **SEVEN OF THEM ARE NOW CLOSED
    ELSEWHERE**, AND THE BLOCKER BELOW WAS ALREADY DEAD WHEN IT WAS WRITTEN

★ NOTHING BELOW IS REFUTED.  Every one of the nine declared blocks was re-measured against
`Circ.cost?` on the elaborated call at the parameter points listed, and every one AGREES.  The
obstruction is a STATEMENT-SHAPE / RAIL problem, not a number problem, so each is DEFERRED.

⚠⚠⚠ **UPDATE 2026-08-24 — THE BLOCKER STATED BELOW DOES NOT EXIST, AND THE FIX IT ASKS FOR WAS
ALREADY IN THE TREE.**  The paragraph asks for *"a shape bridge
`unrollDown g n = unrollAsc (fun k => g (n-1-k)) n`"*.  That is
`FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev` (`ExE_Loops.lean:163`), in those characters,
and it predates this refusal.  `CorpusArithResourceB` §7–§9 had ALREADY used it to price
`gidPropRevPatched`, `gidForwardFullRevPatched` and `gidAdder` parametrically at all `n ≥ 2`
(`gadder_cost`, `:581`).  ⇒ Seven of the nine rows — `maAddConst`, `maSubConst`, `maCondAdd`,
`maModAddDirty`, `maFlagUncompute`, `maModAddConst`, `maCtrlModAddConst` — are closed in
`Corpus/CorpusArithResourceModAddChain.lean`, exactly as the last line of this section predicted
(`cost_seq` compositions over §5/§6).  Only `maModMultConst` and `maModMultInPlace` remain, on the
`Σ`-bridge noted below.

★★ **THE LESSON, AND IT IS THE ONE WORTH KEEPING.**  This refusal was accurate about the SHAPE it
needed and wrong about whether the tree had it.  A refusal that names a missing lemma must be
re-tested against the tree before it is inherited — `grep` for the statement, not for the prose.
Two other refusals in this campaign were stale in the same way on the same day.

⚠ HISTORICAL, kept because §7b pins it: the chain is

    gidAdder(n)                  = gidForwardFull(n) ⨾ gidFinalCxCascade(n)
                                     ⨾ gidForwardFullRevPatched(n)
    gidForwardFullRevPatched(n)  = gidLastRevPatched(n-1) ⨾ gidPropRevPatched(n-1)
    gidPropRevPatched(n)         = `for n > j ≥ 0:` …                   ← DESCENDING

and `elabAt` does compile a descending loop to `FormalRV.QParam.unrollDown` (`Elab.lean:356,379`).
What was false is the next clause — that no rule walks it.  ⚠ `Audit/CainXu2026/ResourceProof.lean:1229`
records the same hole independently and is stale for the same reason.

★ THE MEASUREMENTS, so the next agent does not re-derive them.  `Circ.cost? [] [] (elabAt maG []
<fuel> [] (Circ.call n <args> MapExpr.idM))`, and `gidAdder(n)` itself for reference:

| gadget              | args                          | toff | t    | cliff |
|---------------------|-------------------------------|------|------|-------|
| `gidAdder`          | n=2 / 3 / 4 / 5               | 4/6/8/10 | 28/42/56/70 | 10/18/26/34 |
| `maAddConst`        | bits=2 cst=1                  | 4    | 28   | 12    |
| `maAddConst`        | bits=3 cst=3                  | 6    | 42   | 22    |
| `maAddConst`        | bits=4 cst=5                  | 8    | 56   | 30    |
| `maSubConst`        | bits=3 N=5                    | 6    | 42   | 22    |
| `maCondAdd`         | bits=3 N=5 flag=40            | 6    | 42   | 22    |
| `maModAddDirty`     | bits=2 N=3 cst=1 flag=40      | 18   | 126  | 65    |
| `maFlagUncompute`   | bits=2 cst=1 flag=40          | 12   | 84   | 46    |
| `maModAddConst`     | bits=2 N=3 cst=1              | 30   | 210  | 111   |
| `maModAddConst`     | bits=3 N=7 cst=3              | 40   | 280  | 157   |
| `maModAddConst`     | bits=4 N=13 cst=5             | 50   | 350  | 201   |
| `maCtrlModAddConst` | bits=2 N=3 cst=1 ctl=40 fl=41 | 32   | 224  | 109   |
| `maCtrlModAddConst` | bits=3 N=7 cst=3 ctl=40 fl=41 | 42   | 294  | 155   |
| `maModMultConst`    | bits=2 N=3 a=2 mb=2           | 64   | 448  | 216   |
| `maModMultInPlace`  | bits=2 N=3 a=2 ainv=2 mb=2    | 128  | 896  | 438   |

⇒ `gidAdder(n)` is `toffoli 2n`, `t 14n`, `clifford 8n − 6` — which is what its own `resource`
line already claims, and what `addCliff(n,c) = (8n − 6) + 2·popc(n,c)` is built out of.  Every
`maModAddConst` / `maCtrlModAddConst` / `maModMultConst` / `maModMultInPlace` figure above is
EXACTLY the (corrected, 2026-08-24) `.prog` line.  ★ In particular the two `CCX`s of
`maCtrlModAddConst` are visible here as the `+2` toffoli / `+14` t against `maModAddConst` at
equal `bits`, and the `−2` clifford — the two rows are NOT interchangeable and the corrected
blocks say so.

⚠ SECOND, INDEPENDENT SHAPE OBSTRUCTION, recorded because it survives the rail fix.
`maModMultConst`'s `clifford` / `ops` are `Σ k < multBits . ctrlCliff(bits+1, N, (a·2^k) % N)` —
a parsed `Σ` over a `define` call whose argument moves with `k`.  §0b's `popc_app_eval` is the
two-level instance of exactly this and generalises (`evalF_sum_nat` is already fuel- and
binder-general), but the *cost* side needs `cost_unrollAsc_sum` at a cell that is itself a
`maCtrlModAddConst` call — i.e. it needs the nine rows above first.  It is not an extra hole,
only an extra step.

⚠ THIRD: `maPrepMasked`, `maCondAdd`, `maCopyFlag`, `maModAddDirty`, `maFlagUncompute`,
`maCtrlModAddConst`, `maMultTargetSwap`, `maModMultInPlace`, `maRegSwap`, `maRevRegSwap` all carry
a `max(…)` in their `[q: …]` header.  That does NOT block a COST row — `Circ.cost?` never reads
the header — and §1–§4/§6 above are the proof that it does not.  It blocks a `toBaseCom` / state
row, which is a different obligation and a different file. -/

/-! ### §7b ⚠⚠ THE REFUSAL, PINNED — so it is a MACHINE-CHECKED claim, not a prose one

★ A refusals section that only ASSERTS its blocker cannot be falsified when the blocker is fixed.
These four `rfl`s make it falsifiable: rewrite `gidPropRevPatched` as an ascending sweep, or give
`unrollDown` a cost rule, and the claim below stops matching the tree. -/

/-- ⚠⚠ **THE BLOCKER.**  `gidPropRevPatched`'s PARSED body is a `Circ.forRangeDown`. -/
theorem gidPropRevPatched_body_is_descending :
    ((GadgetEnv.find maG "gidPropRevPatched").map (fun d =>
      match d.body with
      | Circ.forRangeDown _ _ _ => true
      | _ => false)) = some true := rfl

/-- ★ CONTRAST — the FORWARD sweep is ASCENDING, which is exactly why §2–§6's rows close and the
    nine of §7 do not.  The two sweeps differ in loop DIRECTION, nothing else. -/
theorem gidForwardProp_body_is_ascending :
    ((GadgetEnv.find maG "gidForwardProp").map (fun d =>
      match d.body with
      | Circ.forRange _ _ _ _ => true
      | _ => false)) = some true := rfl

/-- ⚠⚠ …and `elabAt` sends a descending loop to `FormalRV.QParam.unrollDown`, the ONE of the three
    unrolled shapes this tree has no cost rule for.  ★ Stated at an ABSTRACT `env` so it is about
    the elaborator, not about one setting. -/
theorem descending_loop_elaborates_to_unrollDown (env : List (String × Nat)) :
    FormalRV.QParam.elabAt maG [] 4 env (Circ.forRangeDown "j" (GExpr.lit 3) Circ.skip)
      = FormalRV.QParam.unrollDown
          (fun k => FormalRV.QParam.elabAt maG [] 3 (("j", k) :: env) Circ.skip) 3 := rfl

/-- ★ AND ONE DEFERRAL IS CHEAPER THAN IT LOOKS: `maSubConst(bits, N)` IS `maAddConst` at the
    two's-complement constant, as a PARSE.  So the two rows are one row plus an argument
    evaluation, and `maSubConst`'s `resource` line (`addCliff(bits, 2^bits − N)`) is literally
    `maAddConst`'s with the substituted argument — nothing independent is owed. -/
theorem maSubConst_body_is_maAddConst_at_the_complement :
    ((GadgetEnv.find maG "maSubConst").map (fun d => d.body))
      = some (Circ.call "maAddConst"
          [GExpr.var "bits",
           GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "bits")) (GExpr.var "N")]
          (MapExpr.gen (GExpr.var "#i"))) := rfl

#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.popc_app_eval
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maCopyFlag_specCostOK
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maCopyFlag_refutes_a_wrong_clifford
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maRegSwap_cost
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maRegSwap_specCostOK
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maRegSwap_refutes_a_wrong_clifford
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maRevRegSwap_cost
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maRevRegSwap_specCostOK
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maRevRegSwap_refutes_a_wrong_clifford
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maMultTargetSwap_cost
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maMultTargetSwap_specCostOK
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maMultTargetSwap_refutes_a_wrong_clifford
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maPrepConst_cost
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maPrepConst_specCostOK
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maPrepConst_refutes_a_wrong_clifford
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maPrepMasked_cost
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maPrepMasked_specCostOK
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.maPrepMasked_refutes_a_wrong_clifford
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.gidPropRevPatched_body_is_descending
#verify_clean FormalRV.QParamSpec.CorpusArithResourceModAdd.descending_loop_elaborates_to_unrollDown

end FormalRV.QParamSpec.CorpusArithResourceModAdd
