/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro — ★★★★★
  **THE PARAMETRIC RESOURCE COLUMNS OF `FormalRV/Arithmetic/Cuccaro/cuccaro.prog`.**

  ★ WHAT THIS FILE ADDS.  `CorpusArithResource.lean` closed the three ALL-LITERAL cuccaro rows
  (`ccMAJ`, `ccUMA`, `ccMAJinv`) — bodies that are a fixed list of primitives, so `Circ.cost?`
  folds to a numeral and the proof is `rfl`.  Every remaining cuccaro gadget is PARAMETRIC: its
  cost is a function of `n`/`bits`/`cst`/`N` and no `rfl` can see it.  This file closes five of
  them, at ABSTRACT parameters.

  ⚠⚠ **§8 USED TO RECORD THE OTHER FIFTEEN AS BLOCKED ON A MISSING `unrollHead` RULE.  THAT WAS
  WRONG** — the rule exists, two of the rows were already proved elsewhere, and all fifteen are now
  discharged in `CorpusArithResourceCuccaroChain.lean`.  §8 is kept, corrected, as the record of
  how the refusal survived two sessions.

  ★★ **NO NEW LOOP INDUCTION IS WRITTEN HERE.**  Three shapes occur in this `.prog` and all three
  are reachable from the consolidated rail:

    | `.prog` syntax             | elaborate    | rule used                                            |
    |----------------------------|--------------|------------------------------------------------------|
    | `for 0 ≤ b < bits:`        | `unrollAsc`  | `Grover.cost_unrollAsc_sum` + `Grover.sum_bitmask`    |
    | `for n > k ≥ 0:`           | `unrollDown` | `ExE.unrollDown_eq_unrollAsc_rev` ⟶ `cost_unrollAsc_const` |
    | `for 0 ≤ k < n headfirst:` | `unrollHead` | `CorpusArithResourceSmall.cost_unrollHead_const` (§8) |

  ⚠ The DESCENDING loop is handled WITHOUT a descending induction: `ExE_Loops`'s
  `unrollDown_eq_unrollAsc_rev` is a pure list-algebra identity (`unrollDown g n =
  unrollAsc (fun k => g (n-1-k)) n`) that turns the third loop shape into the first, after which
  the ONE ascending cost rule applies unchanged.  That is why §2/§3 below contain no `induction`.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `depth`,
  `toffdepth`, `ops`, `qubits` dispatch to `True`.  The `trivial`s are one per line so that stays
  visible: those keys are DECORATION, not claims.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean, and `touch` does not either
  (lake hashes content).  After editing `cuccaro.prog`, change THIS file or the `rfl`-pinned
  parses below silently keep the OLD text.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResource
import FormalRV.QParam.ExE_Loops
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceCuccaro

open FormalRV.QParamSpec.CorpusArithResource
open FormalRV.QParamSpec.BasisCostAlgebra (popcN popcN_succ sum_bitmask cost_seq cost_add_eq cost_unrollAsc_sum cost_unrollAsc_const)

/-! ## §1 ★★★★★★ `popc` AS A VALUE — the `.prog` define, over an arbitrary `DefEnv`

★ Four of this file's five rows have a `clifford` line written in `popc(bits, cst)`.  `popc` is a
`.prog` `define` (`popc(n, x) = Σ b < n . bit(x, b)`) over a SECOND define (`bit`), so a row that
mentions it needs a value chain before its `specCostOK` can even be stated truthfully.

⚠⚠ THE NUMBER `Grover.sum_bitmask` PRODUCES IS `popcN`, AND THE `.prog` SAYS `popc`.  Those are
two different objects until this section connects them — one is a `Finset` sum in ℕ, the other is
an `SExpr` evaluated in ℂ through a `DefEnv`.  Without the bridge the cost side and the spec side
of every bitmask row would be about different functions, and the row would be a well-typed claim
about nothing.

★ NO NEW `Σ` INDUCTION.  `QParamEval.evalF_sum_nat` is the general rule ("a `Σ` whose body reads
as a ℕ-valued function of the index reads as that function's ℕ sum"); `Rail.bit_value_gen` is the
`bit` define.  All that is new below is `popc`'s own `.app` peel and the `List`/`Finset`
reconciliation the two halves land on. -/

abbrev popcBody : SExpr := SExpr.sum "b" (.var "n") (SExpr.app "bit" [.var "x", .var "b"])

/-- ★ the `define` IS this, in the corpus's own `DefEnv`.  `rfl`, so it is the parse. -/
theorem cuc_popc_lookup : cucGD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem cuc_bit_lookup : cucGD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem popc_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (F : Nat) (c : Ctx) (Ne Xe : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "popc" [Ne, Xe])
      = SExpr.evalF de F
          { c with vars := [("n", SExpr.evalF de F c Ne), ("x", SExpr.evalF de F c Xe)] ++ c.vars }
          popcBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- ★ the `List`-sum `evalF_sum_nat` answers with IS the `Finset`-sum `popcN` the cost rail
    produces.  ⚠ `bitN e k` is `if Nat.testBit e k then 1 else 0` by definition, which is exactly
    `popcN`'s summand — so this is a fold reconciliation and nothing arithmetic. -/
theorem list_range_sum_bitN (cv : Nat) : ∀ m : Nat,
    ((List.range m).map (fun j => bitN cv j)).sum = popcN cv m := by
  intro m
  induction m with
  | zero => rfl
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, popcN_succ]
      rfl

/-- ★★★★★★ **`popc(n, x)` EVALUATES TO `popcN x n`.**  `DefEnv`-general, fuel-general.

⚠ THE FUEL IS `F+2`, NOT `F+1`.  `popc`'s body calls `bit`, so one unit enters `popc` and a second
enters `bit`; a lemma stated at `F+1` would bottom out inside the `Σ` and read `0` at every
summand — a well-typed false claim, silently. -/
theorem popc_value_gen (de : DefEnv)
    (hlkP : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (Ne Xe : SExpr) (nv cv : Nat)
    (hN : SExpr.evalF de (F+1) c Ne = ((nv : ℕ) : ℂ))
    (hX : SExpr.evalF de (F+1) c Xe = ((cv : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c (SExpr.app "popc" [Ne, Xe]) = ((popcN cv nv : ℕ) : ℂ) := by
  rw [popc_unfold_gen de hlkP (F+1) c Ne Xe, hN, hX]
  set c' : Ctx := { c with vars := [("n", ((nv:ℕ):ℂ)), ("x", ((cv:ℕ):ℂ))] ++ c.vars } with hc'
  have hb : toN (SExpr.evalF de (F+1) c' (.var "n")) = nv :=
    valN_toN (valN_var _ _ _ _ _ rfl)
  have hpt : ∀ j, j < nv →
      SExpr.evalF de (F+1) (c'.withVar "b" ((j : ℕ) : ℂ))
          (SExpr.app "bit" [.var "x", .var "b"]) = ((bitN cv j : Nat) : ℂ) := by
    intro j _
    exact bit_value_gen de hlkB F (c'.withVar "b" ((j:ℕ):ℂ)) (.var "x") (.var "b") cv j
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
  show SExpr.evalF de (F+1) c' popcBody = _
  rw [evalF_sum_nat de (F+1) c' "b" (.var "n") (SExpr.app "bit" [.var "x", .var "b"])
        nv (fun j => bitN cv j) hb hpt, list_range_sum_bitN cv nv]

/-- ⚠⚠ ANTI-VACUITY — the chain is REACHABLE over the corpus's own `DefEnv`, and the value it
    lands on really counts bits (`5 = 0b101` over four bits is `2`, not `4` and not `0`). -/
theorem popc_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF cucGD (F+2) c (SExpr.app "popc" [.lit 4, .lit 5]) = ((popcN 5 4 : ℕ) : ℂ) :=
  popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ 4 5
    (valN_lit _ _ _ _) (valN_lit _ _ _ _)

example : popcN 5 4 = 2 := by decide

#print axioms popc_value_gen
#print axioms popc_value_is_satisfiable


/-! ## §2 ★★★★★★ `ccUmaChainRev` — a DESCENDING loop of calls, priced on the ASCENDING rail

★ The cell is a whole gadget call (`ccUMA`), not a primitive: `elabAt` inlines it at the loop
binder and `Circ.cost?` folds the three primitives to `{t := 7, toff := 1, cliff := 2}` — the
number `CorpusArithResource.ccUMA_cost` already pins for the leaf.  So `hg` is `fun _ => rfl` and
the whole parametric column is the ONE ascending loop rule applied once.

⚠ `for n > k ≥ 0` elaborates to `unrollDown`, whose peel changes the SEED, not the tail — an
induction over it would be a genuinely different one.  `ExE.unrollDown_eq_unrollAsc_rev` removes
the need: it is `Circ = Circ`, unconditional, at an abstract cell function. -/

qparmspec_def rUmaRev from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccUmaChainRev"

/-- the stride-2 chain cell, after parameter substitution at `base = BA`.  ⚠ STRIDE **2**: the
    three wires are `base+2k`, `base+2k+1`, `base+2k+2`.  Gidney's family is stride 3. -/
abbrev chainCell (nm : String) (BA : Nat) : Circ :=
  Circ.call nm
    [ (GExpr.lit BA).add ((GExpr.lit 2).mul (GExpr.var "k")),
      ((GExpr.lit BA).add ((GExpr.lit 2).mul (GExpr.var "k"))).add (GExpr.lit 1),
      ((GExpr.lit BA).add ((GExpr.lit 2).mul (GExpr.var "k"))).add (GExpr.lit 2) ]
    MapExpr.idM

/-- §2.1 the parsed block, pinned.  ⚠ ANTI-DRIFT: edit the `.prog` and this `rfl` breaks. -/
theorem ccUmaChainRev_resource_is_the_parse :
    rUmaRev.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.toffdepth, SExpr.var "n"),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

/-- §2.2 ⚠⚠ THE ANTI-VACUITY PIN.  `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so an EMPTY
    `resource` list holds of EVERY cost.  Without this the column below is green and dead. -/
theorem ccUmaChainRev_resource_is_not_empty : rUmaRev.resource ≠ [] := by
  rw [ccUmaChainRev_resource_is_the_parse]; simp

/-- §2.3 ★★★★★ **THE PRICED PARSE**, at ARBITRARY argument EXPRESSIONS. -/
theorem ccUmaChainRev_cost_G (F : Nat) (env : VarEnv) (nE baseE : GExpr) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccUmaChainRev" [nE, baseE] MapExpr.idM))
      = some { t := 7 * (nE.eval env []), toff := nE.eval env [],
               cliff := 2 * (nE.eval env []), rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollDown
      (fun k => elabAt cucG [] (F+6) (("k", k) :: env) (chainCell "ccUMA" (baseE.eval env [])))
      (nE.eval env [])).costN? 0 env [] = _
  rw [FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev,
      cost_unrollAsc_const env [] 0 ({ t := 7, toff := 1, cliff := 2 } : Cost) (fun _ => rfl) _]
  simp only [Option.some.injEq, Cost.mk.injEq]
  omega

theorem ccUmaChainRev_cost (N B F : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccUmaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } :=
  ccUmaChainRev_cost_G F env (GExpr.lit N) (GExpr.lit B)

/-- §2.4 ★★★★★★ **THE COLUMN.** -/
theorem ccUmaChainRev_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK rUmaRev cucGD F c { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccUmaChainRev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := N) (valN_var _ _ _ _ _ hn)
  · exact toI_of_natCast_eq (m := 7*N)
      (valN_mul cucGD F c _ _ 7 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 2*N)
      (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth`     is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`       is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits`    is NOT a `specCostOK` key

/-- §2.5 ⚠⚠ **THE NEGATIVE CONTROL — the column can REFUSE.**  At an ARBITRARY `Cost` whose
    `cliff` differs, so it is about the COLUMN and not about one unlucky number. -/
theorem ccUmaChainRev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 2*N) :
    ¬ specCostOK rUmaRev cucGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 2) (SExpr.var "n")) ∈ rUmaRev.resource := by
    rw [ccUmaChainRev_resource_is_the_parse]; simp
  -- ⚠ the type ascription is what REDUCES `specCostOK`'s `match` on the literal key.
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF cucGD F c (SExpr.mul (SExpr.lit 2) (SExpr.var "n"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2*N)
        (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))] at h2
  exact hk (by exact_mod_cast h2)

/-- §2.6 ⚠ AND THE CONTROL IS INHABITED. -/
theorem ccUmaChainRev_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rUmaRev cucGD F c { cliff := 5 } :=
  ccUmaChainRev_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)

#print axioms ccUmaChainRev_specCostOK
#print axioms ccUmaChainRev_refutes_a_wrong_clifford


/-! ## §3 `ccMajChainInv` — the same descending shape at the `ccMAJinv` leaf -/

qparmspec_def rMajInv from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccMajChainInv"

theorem ccMajChainInv_resource_is_the_parse :
    rMajInv.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.toffdepth, SExpr.var "n"),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

theorem ccMajChainInv_resource_is_not_empty : rMajInv.resource ≠ [] := by
  rw [ccMajChainInv_resource_is_the_parse]; simp

theorem ccMajChainInv_cost_G (F : Nat) (env : VarEnv) (nE baseE : GExpr) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccMajChainInv" [nE, baseE] MapExpr.idM))
      = some { t := 7 * (nE.eval env []), toff := nE.eval env [],
               cliff := 2 * (nE.eval env []), rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollDown
      (fun k => elabAt cucG [] (F+6) (("k", k) :: env) (chainCell "ccMAJinv" (baseE.eval env [])))
      (nE.eval env [])).costN? 0 env [] = _
  rw [FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev,
      cost_unrollAsc_const env [] 0 ({ t := 7, toff := 1, cliff := 2 } : Cost) (fun _ => rfl) _]
  simp only [Option.some.injEq, Cost.mk.injEq]
  omega

theorem ccMajChainInv_cost (N B F : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccMajChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } :=
  ccMajChainInv_cost_G F env (GExpr.lit N) (GExpr.lit B)

theorem ccMajChainInv_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK rMajInv cucGD F c { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccMajChainInv_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := N) (valN_var _ _ _ _ _ hn)
  · exact toI_of_natCast_eq (m := 7*N)
      (valN_mul cucGD F c _ _ 7 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 2*N)
      (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth`     is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`       is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits`    is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccMajChainInv_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 2*N) :
    ¬ specCostOK rMajInv cucGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 2) (SExpr.var "n")) ∈ rMajInv.resource := by
    rw [ccMajChainInv_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF cucGD F c (SExpr.mul (SExpr.lit 2) (SExpr.var "n"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2*N)
        (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))] at h2
  exact hk (by exact_mod_cast h2)

theorem ccMajChainInv_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rMajInv cucGD F c { cliff := 5 } :=
  ccMajChainInv_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)

#print axioms ccMajChainInv_specCostOK


/-! ## §4 ★★★★★★ `ccPrepareConstRead` — THE BITMASK LOOP, i.e. the `popc(bits, cst)` row

★ `elabAt` decides `if (cst >> b) % 2 = 1` at ELABORATION time, so cell `b` is EITHER an `X` OR
`Circ.skip` — a VARYING cell, which is what `cost_unrollAsc_sum` walks.  `sum_bitmask` then turns
its componentwise answer into `popcN cst bits`, and §1 turns the `.prog`'s `popc(bits, cst)` into
the same number.  ⚠ `cost_unrollAsc_const` genuinely does NOT apply: at `cst = 5` cell 0 costs a
Clifford and cell 1 costs nothing. -/

qparmspec_def rPrepC from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccPrepareConstRead"

abbrev prepCell (BA C : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.X (((GExpr.lit BA).add ((GExpr.lit 2).mul (GExpr.var "b"))).add (GExpr.lit 2)))
    Circ.skip

/-- ★ the bitmask cell, priced BY ITS INDEX.  ⚠ the elaborator emits the binder as `0 + k` and
    `Nat.add 0 k` does NOT reduce at symbolic `k`, so `Nat.zero_add` is the first step. -/
theorem prepCell_cost (F BA C : Nat) (env : VarEnv) : ∀ k,
    Circ.cost? env [] (elabAt cucG [] (F+6) (("b", 0+k) :: env) (prepCell BA C))
      = some ({ cliff := if Nat.testBit C k then 1 else 0 } : Cost) := by
  intro k
  rw [Nat.zero_add]
  by_cases h : Nat.testBit C k
  · rw [if_pos h,
      FormalRV.QParam.elab_ite_true cucG [] (F+5) (("b", k) :: env)
        (show (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true from h)
        _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false cucG [] (F+5) (("b", k) :: env)
        (show (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false from
          by simpa using h)
        _ _]
    rfl

theorem ccPrepC_cost_G (F : Nat) (env : VarEnv) (bE baE cE : GExpr) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccPrepareConstRead" [bE, baE, cE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN (cE.eval env []) (bE.eval env []),
               rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cucG [] (F+6) (("b", 0+k) :: env)
        (prepCell (baE.eval env []) (cE.eval env []))) (bE.eval env [])).costN? 0 env [] = _
  rw [cost_unrollAsc_sum env [] 0
        (fun k => ({ cliff := if Nat.testBit (cE.eval env []) k then 1 else 0 } : Cost))
        (prepCell_cost F (baE.eval env []) (cE.eval env []) env) (bE.eval env []),
      sum_bitmask (cE.eval env []) 1 (bE.eval env [])]
  simp

theorem ccPrepareConstRead_resource_is_the_parse :
    rPrepC.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.qubits, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])] := rfl

theorem ccPrepareConstRead_resource_is_not_empty : rPrepC.resource ≠ [] := by
  rw [ccPrepareConstRead_resource_is_the_parse]; simp

theorem ccPrepareConstRead_cost (B BA C F : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccPrepareConstRead" [GExpr.lit B, GExpr.lit BA, GExpr.lit C] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN C B, rot := 0, meas := 0 } :=
  ccPrepC_cost_G F env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit C)

/-- ⚠ THE FUEL IS `F+2` HERE AND ARBITRARY IN §2/§3.  A `resource` line that names a `define`
    needs enough fuel to enter it; `popc` calls `bit`, so two units, and §1 is what says so. -/
theorem ccPrepareConstRead_specCostOK (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ)) :
    specCostOK rPrepC cucGD (F+2) c
      { t := 0, toff := 0, cliff := popcN C B, rot := 0, meas := 0 } := by
  have hpop : SExpr.evalF cucGD (F+2) c (SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])
      = ((popcN C B : ℕ) : ℂ) :=
    popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B C
      (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hc)
  intro key val hmem
  rw [ccPrepareConstRead_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN C B) hpop
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccPrepareConstRead_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN C B) :
    ¬ specCostOK rPrepC cucGD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])
      ∈ rPrepC.resource := by
    rw [ccPrepareConstRead_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF cucGD (F+2) c (SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN C B)
        (popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B C
          (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hc))] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED: at `bits = 4`, `cst = 5` the true `clifford` is `2`, so a
    claimed `5` really is refused. -/
theorem ccPrepareConstRead_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rPrepC cucGD (F+2) c { cliff := 5 } :=
  ccPrepareConstRead_refutes_a_wrong_clifford F c 4 5 hb hc { cliff := 5 } (by decide)

#print axioms ccPrepareConstRead_specCostOK
#print axioms ccPrepareConstRead_refutes_a_wrong_clifford


/-! ## §5 `ccPrepareMaskedConstRead` — the same bitmask loop with a `CX` cell

⚠ THIS GADGET'S HEADER IS `[q: max(base + 2*bits + 1, ctl + 1)]`, and a `max` header is the shape
that blocks `elabAt` at symbolic arguments elsewhere in this campaign.  It does NOT block here:
the header is consumed by PLACEMENT, and this call is at `MapExpr.idM`, so the elaborate is a
closed term at abstract `bits`/`base`/`cst`/`ctl` and the column goes through unchanged.  Worth
recording, because the `max` trap is real for `@ map`-placed calls and this is the boundary. -/

qparmspec_def rPrepM from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccPrepareMaskedConstRead"

abbrev prepMCell (BA C CT : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.lit C) (GExpr.var "b"))
    (Circ.CX (GExpr.lit CT)
      (((GExpr.lit BA).add ((GExpr.lit 2).mul (GExpr.var "b"))).add (GExpr.lit 2)))
    Circ.skip

theorem prepMCell_cost (F BA C CT : Nat) (env : VarEnv) : ∀ k,
    Circ.cost? env [] (elabAt cucG [] (F+6) (("b", 0+k) :: env) (prepMCell BA C CT))
      = some ({ cliff := if Nat.testBit C k then 1 else 0 } : Cost) := by
  intro k
  rw [Nat.zero_add]
  by_cases h : Nat.testBit C k
  · rw [if_pos h,
      FormalRV.QParam.elab_ite_true cucG [] (F+5) (("b", k) :: env)
        (show (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true from h)
        _ _]
    rfl
  · rw [if_neg h,
      FormalRV.QParam.elab_ite_false cucG [] (F+5) (("b", k) :: env)
        (show (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false from
          by simpa using h)
        _ _]
    rfl

theorem ccPrepM_cost_G (F : Nat) (env : VarEnv) (bE baE cE ctE : GExpr) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccPrepareMaskedConstRead" [bE, baE, cE, ctE] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN (cE.eval env []) (bE.eval env []),
               rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt cucG [] (F+6) (("b", 0+k) :: env)
        (prepMCell (baE.eval env []) (cE.eval env []) (ctE.eval env [])))
      (bE.eval env [])).costN? 0 env [] = _
  rw [cost_unrollAsc_sum env [] 0
        (fun k => ({ cliff := if Nat.testBit (cE.eval env []) k then 1 else 0 } : Cost))
        (prepMCell_cost F (baE.eval env []) (cE.eval env []) (ctE.eval env []) env)
        (bE.eval env []),
      sum_bitmask (cE.eval env []) 1 (bE.eval env [])]
  simp

theorem ccPrepareMaskedConstRead_resource_is_the_parse :
    rPrepM.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]),
         (ResKey.qubits,
           SExpr.add (SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"]) (SExpr.lit 1))] := rfl

theorem ccPrepareMaskedConstRead_resource_is_not_empty : rPrepM.resource ≠ [] := by
  rw [ccPrepareMaskedConstRead_resource_is_the_parse]; simp

theorem ccPrepareMaskedConstRead_cost (B BA C CT F : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+8) env
        (Circ.call "ccPrepareMaskedConstRead"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit C, GExpr.lit CT] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN C B, rot := 0, meas := 0 } :=
  ccPrepM_cost_G F env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit C) (GExpr.lit CT)

theorem ccPrepareMaskedConstRead_specCostOK (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ)) :
    specCostOK rPrepM cucGD (F+2) c
      { t := 0, toff := 0, cliff := popcN C B, rot := 0, meas := 0 } := by
  have hpop : SExpr.evalF cucGD (F+2) c (SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])
      = ((popcN C B : ℕ) : ℂ) :=
    popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B C
      (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hc)
  intro key val hmem
  rw [ccPrepareMaskedConstRead_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN C B) hpop
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccPrepareMaskedConstRead_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN C B) :
    ¬ specCostOK rPrepM cucGD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])
      ∈ rPrepM.resource := by
    rw [ccPrepareMaskedConstRead_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF cucGD (F+2) c (SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN C B)
        (popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B C
          (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hc))] at h2
  exact hk (by exact_mod_cast h2)

theorem ccPrepareMaskedConstRead_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rPrepM cucGD (F+2) c { cliff := 5 } :=
  ccPrepareMaskedConstRead_refutes_a_wrong_clifford F c 4 5 hb hc { cliff := 5 } (by decide)

#print axioms ccPrepareMaskedConstRead_specCostOK


/-! ## §6 ★★★★★★ `ccSubConstReverseOnly` — THE COMPOSITE, and the ℕ-SUBTRACTION TRAP

★ The body is two calls in sequence, so the cost is `Grover.cost_seq` over §2 and §4 and nothing
else — no new loop, no new induction.

⚠⚠ **THE `resource` LINE IS WRITTEN IN `2^bits − N` AND `SExpr.sub` IS TRUE SUBTRACTION OVER ℂ,
WHILE THE COST SIDE'S ARGUMENT IS ℕ-MONUS.**  They agree only under `N ≤ 2^bits`, which is exactly
what this gadget's `requires` carries.  `hle` below IS that hypothesis; a version without it would
be FALSE, not merely unprovable, and the failure would be silent — past `2^bits` the ℂ value goes
negative and `toI` cannot match the ℕ a `Cost` field holds. -/

qparmspec_def rSubRev from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccSubConstReverseOnly"

theorem ccSubConstReverseOnly_resource_is_the_parse :
    rSubRev.resource
      = [(ResKey.toffoli, SExpr.var "bits"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "bits")),
         (ResKey.clifford,
           SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))
             (SExpr.app "popc" [SExpr.var "bits",
               SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")])),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))
             (SExpr.app "popc" [SExpr.var "bits",
               SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")])),
         (ResKey.qubits,
           SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits")) (SExpr.lit 1))] := rfl

theorem ccSubConstReverseOnly_resource_is_not_empty : rSubRev.resource ≠ [] := by
  rw [ccSubConstReverseOnly_resource_is_the_parse]; simp

theorem ccSubConstReverseOnly_cost (B BA NN F : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+10) env
        (Circ.call "ccSubConstReverseOnly"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN] MapExpr.idM))
      = some { t := 7*B, toff := B, cliff := 2*B + popcN (2^B - NN) B, rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+8) env
        (Circ.call "ccUmaChainRev" [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
      (elabAt cucG [] (F+8) env
        (Circ.call "ccPrepareConstRead"
          [GExpr.lit B, GExpr.lit BA,
           GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B))
             (GExpr.lit NN)] MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccUmaChainRev_cost B BA F env)
    (ccPrepC_cost_G F env (GExpr.lit B) (GExpr.lit BA)
      (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit NN)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> simp

theorem ccSubConstReverseOnly_specCostOK (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) :
    specCostOK rSubRev cucGD (F+2) c
      { t := 7*B, toff := B, cliff := 2*B + popcN (2^B - NN) B, rot := 0, meas := 0 } := by
  have hsub : SExpr.evalF cucGD (F+1) c
      (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N"))
      = (((2^B - NN : Nat)) : ℂ) :=
    valN_sub cucGD (F+1) c _ _ (2^B) NN
      (valN_pow cucGD (F+1) c _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
      (valN_var _ _ _ _ _ hn) hle
  have hcl : SExpr.evalF cucGD (F+2) c
      (SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))
        (SExpr.app "popc" [SExpr.var "bits",
          SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")]))
      = (((2*B + popcN (2^B - NN) B : Nat)) : ℂ) :=
    valN_add cucGD (F+2) c _ _ (2*B) (popcN (2^B - NN) B)
      (valN_mul cucGD (F+2) c _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
      (popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B (2^B - NN)
        (valN_var _ _ _ _ _ hb) hsub)
  intro key val hmem
  rw [ccSubConstReverseOnly_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := B) (valN_var _ _ _ _ _ hb)
  · exact toI_of_natCast_eq (m := 7*B)
      (valN_mul cucGD (F+2) c _ _ 7 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
  · exact toI_of_natCast_eq (m := 2*B + popcN (2^B - NN) B) hcl
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem ccSubConstReverseOnly_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 2*B + popcN (2^B - NN) B) :
    ¬ specCostOK rSubRev cucGD (F+2) c k := by
  have hsub : SExpr.evalF cucGD (F+1) c
      (SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N"))
      = (((2^B - NN : Nat)) : ℂ) :=
    valN_sub cucGD (F+1) c _ _ (2^B) NN
      (valN_pow cucGD (F+1) c _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
      (valN_var _ _ _ _ _ hn) hle
  have hcl : SExpr.evalF cucGD (F+2) c
      (SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))
        (SExpr.app "popc" [SExpr.var "bits",
          SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")]))
      = (((2*B + popcN (2^B - NN) B : Nat)) : ℂ) :=
    valN_add cucGD (F+2) c _ _ (2*B) (popcN (2^B - NN) B)
      (valN_mul cucGD (F+2) c _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
      (popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B (2^B - NN)
        (valN_var _ _ _ _ _ hb) hsub)
  intro h
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))
        (SExpr.app "popc" [SExpr.var "bits",
          SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")]))
      ∈ rSubRev.resource := by
    rw [ccSubConstReverseOnly_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF cucGD (F+2) c
      (SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))
        (SExpr.app "popc" [SExpr.var "bits",
          SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "bits")) (SExpr.var "N")]))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2*B + popcN (2^B - NN) B) hcl] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ AND THE CONTROL IS INHABITED: at `bits = 4`, `N = 5` the true `clifford` is
    `2·4 + popc(4, 11) = 8 + 3 = 11`, so a claimed `5` really is refused. -/
theorem ccSubConstReverseOnly_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rSubRev cucGD (F+2) c { cliff := 5 } :=
  ccSubConstReverseOnly_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 }
    (by decide)

#print axioms ccSubConstReverseOnly_specCostOK
#print axioms ccSubConstReverseOnly_refutes_a_wrong_clifford


/-! ## §7 ⚠⚠ ANTI-VACUITY — THE PARAMETRIC THEOREMS AGREE WITH THE MEASURED WALK

★ Each `_cost` above is a claim at ABSTRACT parameters.  These instantiate it at concrete ones and
pin the SAME numbers `#eval Circ.cost? …` reports, so the parametric statements are not merely
well-typed: they reproduce the shipped walk's answers.  ⚠ The `cliff` column of §4/§5/§6 is
data-dependent (`popcN`), so the constants are chosen with DIFFERENT popcounts
(`popc(4,0) = 0`, `popc(4,5) = 2`, `popc(4,15) = 4`, `popc(8,170) = 4`) — a single point would not
have separated `popcN` from any other function of `bits`. -/

example : Circ.cost? [] [] (elabAt cucG [] 24 []
    (Circ.call "ccUmaChainRev" [GExpr.lit 5, GExpr.lit 0] MapExpr.idM))
      = some { t := 35, toff := 5, cliff := 10, rot := 0, meas := 0 } :=
  ccUmaChainRev_cost 5 0 16 []

example : Circ.cost? [] [] (elabAt cucG [] 24 []
    (Circ.call "ccMajChainInv" [GExpr.lit 3, GExpr.lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 6, rot := 0, meas := 0 } :=
  ccMajChainInv_cost 3 0 16 []

example : Circ.cost? [] [] (elabAt cucG [] 24 []
    (Circ.call "ccPrepareConstRead" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN 5 4, rot := 0, meas := 0 } :=
  ccPrepareConstRead_cost 4 0 5 16 []

example : popcN 0 4 = 0 ∧ popcN 5 4 = 2 ∧ popcN 15 4 = 4 ∧ popcN 170 8 = 4 := by decide

example : Circ.cost? [] [] (elabAt cucG [] 24 []
    (Circ.call "ccPrepareMaskedConstRead"
      [GExpr.lit 8, GExpr.lit 0, GExpr.lit 170, GExpr.lit 100] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN 170 8, rot := 0, meas := 0 } :=
  ccPrepareMaskedConstRead_cost 8 0 170 100 16 []

example : Circ.cost? [] [] (elabAt cucG [] 26 []
    (Circ.call "ccSubConstReverseOnly" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 2*4 + popcN (2^4 - 5) 4, rot := 0, meas := 0 } :=
  ccSubConstReverseOnly_cost 4 0 5 16 []

example : 2*4 + popcN (2^4 - 5) 4 = 11 := by decide


/-! ## §8 ✅⚠⚠⚠ THE REFUSAL RECORDED HERE WAS WRONG — ALL FOURTEEN ARE CLOSED

**⚠ WHAT THIS SECTION USED TO SAY, AND WHY IT IS KEPT:** *"FOURTEEN of the twenty cuccaro rows are
blocked, and ALL FOURTEEN are blocked by ONE hole"* — a missing `unrollHead` cost rule, said to be
reachable only through `FormalRV.QParam.ExI.cost?_unrollHead`, whose module does not compile on
HEAD.  **Every clause of that is false, and two of the fourteen were ALREADY PROVED on the day it
was written.**  Measured, not argued (2026-08-25):

  * `CorpusArithResourceSmall.cost_unrollHead_const` (`:631`) IS the head-first cost rule.  It is
    derived from `ledger_unrollHead_const` (`:596`) **in that same file**, so it never imports
    `ExI_Adder` and the red edge is irrelevant to it.  The search that missed it looked for a rule
    named after `unrollHead` in `QParam/`, not for one stated over `Cost`.
  * `CorpusArithResourceSmall.ccMajChain_cost` (`:713`) and `ccAdder_cost` (`:736`) are FINISHED
    cost lemmas for two of the fourteen, at abstract `n`, abstract base and abstract fuel.  They
    were written so the five `runway.prog` rows could be stated, and nobody told this lane.
  * ⚠ They are stated over `orwG` — `runway.prog`'s env — and `runway.prog` line 1 is
    `use ../Cuccaro/cuccaro.prog`.  `use` SPLICES TEXTUALLY, so `elabAt` on the `ccMajChain`
    subtree is DEFEQ across the two envs and both transport by `rfl` at symbolic width, base and
    fuel.  The transport is three lines.

**★ ALL FIFTEEN REMAINING ROWS ARE NOW DISCHARGED** in
`FormalRV/Arithmetic/Corpus/CorpusArithResourceCuccaroChain.lean`, with the six-piece column each
and a `#print axioms`.  `cuccaro.prog`'s resource column is COMPLETE: 23 gadgets, 23 columns.
Once `ccMajChain` and `ccAdder` were in hand the other thirteen fell out as `cost_seq`
compositions — exactly what the dependency table below predicted.

⚠⚠ **THE LESSON, WHICH IS THE REASON THIS SECTION SURVIVES AT ALL: A RECORDED REFUSAL IS A
HYPOTHESIS.**  This one was inherited, restated and acted on across two sessions without anyone
grepping for the missing lemma's STATEMENT.  Doing that took under an hour and refuted it.

★★ ONE JUDGEMENT BELOW WAS RIGHT AND STILL STANDS: writing a private `cost_unrollHead` induction
*here* was rejected on purpose, because it would have been a SECOND RAIL for a fact the tree
already proves once.  That was correct reasoning from a false premise — the rule existed, and the
right move was to find it.

⚠ AND THE DESCENDING TWIN IS ALREADY REDUNDANT.  `ExI.cost?_downFrom` sits next to it, but §2/§3
above show a descending loop needs no cost rule of its own: `ExE.unrollDown_eq_unrollAsc_rev`
collapses it onto the ascending rail.  There is no such collapse for `unrollHead`
(`ExE.forRangeH_elaborates_differently` REFUTES the identification at Layer 1), so the head-first
shape is the one that genuinely needs a rule — and `CorpusArithResourceSmall` §3 is where that
rule lives.

**THE FOURTEEN, ALL NOW CLOSED IN `CorpusArithResourceCuccaroChain`.  The dependency table is kept
because it is what made the cascade finite once `ccMajChain` was in hand:**

  | gadget                     | body                                             |
  |----------------------------|--------------------------------------------------|
  | `ccMajChain`               | `headfirst` loop of `ccMAJ`  ← the supposed hole  |
  | `ccAdder`                  | `ccMajChain ⨾ ccUmaChainRev`                      |
  | `ccAddConst`               | `prep ⨾ ccAdder ⨾ prep`                           |
  | `ccSubConst`               | `ccAddConst` at `2^bits − N`                      |
  | `ccCompareConstForward`    | `prep ⨾ ccMajChain`                               |
  | `ccCompareConst`           | `…Forward ⨾ CX ⨾ ccMajChainInv ⨾ prep`            |
  | `ccCondAdd`                | `prepMasked ⨾ ccAdder ⨾ prepMasked`               |
  | `ccCondSub`                | `ccCondAdd` at `2^bits − N`                       |
  | `ccCtrlCompareConst`       | `prepM ⨾ ccMajChain ⨾ CX ⨾ ccMajChainInv ⨾ prepM` |
  | `ccModAddSkeleton`         | `ccAddConst ⨾ ccCompareConst`                     |
  | `ccModAddDirty`            | `… ⨾ ccCondSub`                                   |
  | `ccModAddClean`            | `ccModAddDirty ⨾ ccCompareConst ⨾ X`              |
  | `ccModAddCleanGate`        | guarded `ccModAddClean`                           |
  | `ccCtrlModAddConst`        | guarded 5-call composite                          |
  | `ccBoundedReduce`          | `ccCompareConst ⨾ ccCondSub ⨾ ccCompareConst`     |

★★★ **NONE OF THE FOURTEEN IS REFUTED — every declared block was MEASURED and AGREES.**  Run at
two or more parameter points with `Circ.cost? [] [] (elabAt cucG [] 24 [] (Circ.call … ))`, each
against the `.prog`'s own `resource` line:

  | gadget                  | point                | measured `(t, toff, cliff)`  | declared          |
  |-------------------------|----------------------|------------------------------|-------------------|
  | `ccMajChain`            | `n = 1,2,3,5`        | `(7n, n, 2n)`                | ✓                 |
  | `ccAdder`               | `n = 1,2,3,5`        | `(14n, 2n, 4n)`              | ✓                 |
  | `ccAddConst`            | `(4,cst=5)/(8,170)`  | `(56,8,20)` / `(112,16,40)`  | `4b+2·popc` ✓      |
  | `ccSubConst`            | `(4,N=5)/(8,170)`    | `(56,8,22)` / `(112,16,40)`  | `4b+2·popc(2^b−N)` ✓ |
  | `ccCompareConstForward` | `(4,5)/(8,170)`      | `(28,4,11)` / `(56,8,20)`    | `2b+popc(2^b−N)` ✓ |
  | `ccCompareConst`        | `(4,5)/(8,170)`      | `(56,8,23)` / `(112,16,41)`  | `4b+1+2·popc` ✓    |
  | `ccCondAdd`             | `(4,5)/(8,170)`      | `(56,8,20)` / `(112,16,40)`  | `4b+2·popc(cst)` ✓ |
  | `ccCondSub`             | `(4,5)/(8,170)`      | `(56,8,22)` / `(112,16,40)`  | `4b+2·popc(2^b−N)` ✓ |
  | `ccCtrlCompareConst`    | `(4,5)/(8,170)`      | `(56,8,23)` / `(112,16,41)`  | `4b+1+2·popc` ✓    |

All fourteen were **DEFERRED, not REFUTED**, and that half of the diagnosis held: the numbers in
`cuccaro.prog` are right and the statements are the right shape.  ⚠ These measurements were
`#eval`s, NOT proofs — they are why no `.prog` line was ever touched, and every one of them has
since been re-derived as a theorem in `CorpusArithResourceCuccaroChain` §19, at a SECOND width and
with the popcounts deliberately separated.

★ ONE MORE NON-BLOCKER, RECORDED BECAUSE IT LOOKS LIKE ONE.  Six of the fourteen carry a
`max(...)` gadget header (`ccCompareConst`, `ccCondAdd`, `ccCondSub`, `ccCtrlCompareConst`,
`ccCtrlModAddConst`, `ccBoundedReduce`).  §5 proves that is NOT an obstruction at `MapExpr.idM`:
`ccPrepareMaskedConstRead` has the same `max` header and its column goes through at abstract
`bits`/`base`/`cst`/`ctl`. -/

end FormalRV.QParamSpec.CorpusArithResourceCuccaro
