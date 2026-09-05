/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceMeasParam — ★★★★★
  **THE PARAMETRIC RESOURCE COLUMNS FOR `MeasuredAdder/30_MeasAdder.prog` — SEVEN ROWS
  DISCHARGED, AND THE TWO AGGREGATE ROWS THAT `c9448205` LEFT BEHIND.**

  ## §0a ⚠⚠ WHY THIS FILE IS **NOT** `CorpusArithResourceMeas.lean`

  `FormalRV/Arithmetic/Corpus/CorpusArithResourceMeas.lean` **ALREADY EXISTS AND IS COMMITTED**
  (`f802e3e2`, 176 lines).  It discharges three of the four repaired leaves —
  `gidneyMeasFirstRev`, `gidneyMeasInteriorRev`, `measANDNRelease` — under the names
  `gidneyMeasFirstRev_specCostOK` &c., over its own `prog_env mzG`, and it DEFERS
  `gidneyMeasLastRev` on the `if i ≠ 0` guard.

  Writing this file to that path would DESTROY that committed work.  It goes to a NEW path
  instead.  ★ This file is a strict superset in content: it re-derives those three rows and it
  CLOSES the row that file deferred (§5d `gml_cost`, stated at `i = j+1`, plus
  `gml_cost_at_zero_drops_a_CX` showing the guard is load-bearing).  Whoever lands this should
  either merge the two or delete the older one by consumer count — ⚠ NEITHER FILE IS IMPORTED BY
  ANYTHING, so neither is built by `lake build`; both need an import line to enter the build graph.

  ## §0b ⚠ THE `CZ` DIAGNOSIS IS **NOT** NEW HERE — IT IS ALREADY IN THE `.prog`

  `c9448205` (2026-08-24 19:46) repaired the four leaf rows 7→9, 6→8, 8→10, 5→7 and wrote the
  diagnosis into `30_MeasAdder.prog` itself as a comment block: that the blocks counted `CZ` as ONE
  gate, that the pricer charges THREE via `crzCost 0`, and that `crzCost` has its own filed defect
  `crzCost-undercounts-by-one-rotation`.  §4 below does not DISCOVER that; it MACHINE-CHECKS what
  that comment only asserts in prose, and it does so in a form that rules the alternatives OUT:

    * `the_model_prices_a_CZ_at_three` — a BARE `Circ.CZ`, no `measure`, no `cif`, no gadget, no
      `elabAt`, already prices `{ cliff := 3 }`.  `Circ.CZ a b` is *by definition*
      `.ctrl a (.Rz b (.lit 0))` (`QParam/GateLang.lean:484`), so `costN? 0` takes
      `.ctrl _ b => b.costN? (n+1)` into the `.Rz _ k` arm at `n = 1`, i.e.
      `crzCost 0 = { cliff := 3 }`.
    * `cif_is_a_pass_through` — `.cif _ b => if n == 0 then b.costN? 0 env aenv else none` charges
      the conditioned body EXACTLY ONCE and multiplies nothing.  The measurement branch is
      INNOCENT; `cif_over_three_X_costs_three` is the inhabited instance.
    * `measure_charges_no_clifford` — the `measure` arm contributes `{ meas := 1 }` and no Clifford.
    * `the_declared_clifford_basis_costs_one` — `X` / `CX` / `H` each cost 1, which is exactly the
      basis `Cost.cliff`'s docstring declares (`-- X / CX / H`).  A `CZ` is not in that basis and
      must be expressed in it.

  ## §0c ⚠⚠⚠ THE REPAIR WAS INCOMPLETE — **TWO AGGREGATE ROWS STILL CARRY THE OLD ARITHMETIC**

  `c9448205`'s note reads *"These are the only four gadgets in `FormalRV/Arithmetic/` carrying a
  `CZ`, which is why nothing else moved."*  The premise is true of DIRECT `CZ` occurrences; the
  conclusion does not follow.  Three rows AGGREGATE those `CZ`s and were not updated:

  | row | declared (still) | priced (§6) | gap |
  |---|---|---|---|
  | `gidneyMeasReverse` | `8*n − 3` | `10*n − 3` | `2n` |
  | `gidneyAddMeasured` | `12*n − 6` | `14*n − 6` | `2n` |
  | `measAdder` (program) | `12*n − 6` | inherits the above | `2n` |

  §6 proves the two priceable ones AT ABSTRACT `n = N + 2` (the rows' own `requires 2 ≤ n`) and
  refutes both parametrically — not at a sampled point.  The gap SCALES AS `2n`, one per `CZ`,
  which is the prediction of the `CZ` diagnosis and of no story about `cif`.

  ★ THE ARITHMETIC IS EXHIBITED, NOT ASSERTED: the still-declared number is EXACTLY the sum of the
  four leaves' PRE-repair values (`6 + 8*(n−2) + 7 = 8n − 3`) and the priced number is exactly the
  sum of their REPAIRED values (`8 + 10*(n−2) + 9 = 10n − 3`).  The file is currently INTERNALLY
  INCONSISTENT: its leaves say a measurement gadget costs 8/10/9 Cliffords, its wrapper still sums
  them as 6/8/7.

  ★★ AND ONLY ONE KEY IS WRONG IN EACH.  `*_specCostOK_at_the_priced_cost_less_two_per_CZ` proves
  the parsed block IS satisfied once `clifford` drops by `2n`: `toffoli`, `t`, `rot` and `meas`
  already agree with the pricer.  The repair is two numbers, stated as a theorem so it cannot be
  mistaken for a rewrite of the row.  ⚠ NOTHING HERE EDITS THE `.prog`.

  ⚠ `measAdder` carries the identical shortfall (its body is `gidneyAddMeasured(n, 0) @ id()` and
  it copies the block verbatim) but is NOT statable as a row: it is a `program` block, and
  `prog_env` binds GADGETS only — `#eval` over the bound env returns the twelve gadgets and no
  `measAdder`.  A STATEMENT-SHAPE deferral on top of a refuted number.  (Separately: `measAdder`
  passes `cb = 0` while `gidneyAddMeasured` requires `3*n ≤ cb`, unsatisfiable for `n ≥ 1` — a
  `requires` problem for whoever owns that text, not a resource one.)

  ## §0d WHAT IS DISCHARGED — 7 rows, all six pieces each
  `finalCxCascade` (PARAMETRIC, `cost_unrollAsc_const`), `gidneyForwardProp` (PARAMETRIC,
  `cost_unrollAsc_head_rest`), `gidneyForward` (PARAMETRIC, `cost_seq`), and the four repaired
  leaves.  Plus §6's two priced-but-refuted aggregate rows.

  ⚠⚠ NO NEW LOOP INDUCTION.  Every loop goes through `Grover.cost_unrollAsc_const` or
  `FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest` — both instances of `Core.Ledger.unrollAsc` /
  `unrollAsc_head_rest`, the ONE rail — and every `⨾` through `Grover.cost_seq`.  There is no
  `induction` and no `Nat.rec` anywhere in this file.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas
  (`QParamSpec/QParamMeaning.lean:728`).  `ops`, `qubits`, `depth`, `toffdepth`, `width` dispatch
  to `True`.  The `trivial`s below are one per line so that stays visible: those keys are
  DECORATION, not claims.  In particular `depth` was NOT moved by `c9448205` and NO theorem here
  constrains it.

  ⚠ FUEL MUST BE A NUMERAL wherever a call is inlined; `env` is quantified instead, which is the
  stronger claim.  `finalCxCascade`'s cell is a bare primitive, so §3a survives symbolic fuel
  (`F+8`).  ★ And a `some` from `Circ.cost?` PROVES full descent: `costN?`'s `.call` arm is `none`
  (`GateLang.lean`), so an un-inlined call cannot read as a silent zero.

  ⚠ THE `@ id()` ON A GADGET CALL PARSES TO `MapExpr.gen (GExpr.var "#i")`, **not** `MapExpr.idM`.
  Inside a loop cell you must transcribe `gen`; at the outer call site both elaborate to the same
  circuit.  Getting this wrong yields a term mismatch that reads like a wrong cost.

  ⚠ `Nat.add 0 k` does NOT reduce at symbolic `k`, so every cell pin is stated at `0 + k` — the
  shape `FormalRV.QParam.unrollAsc` actually emits.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Examples.MeasAdder.Resource
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithResourceMeasParam

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

/-! ## §1 THE SOURCE — its own `prog_env`, a re-read of the same text, not a second source. -/

prog_env mmG from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog"
qparmspec_defs mmGD from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog"

/-! ## §2 THE LOOP CELLS -/

/-- `finalCxCascade`'s cell: a bare `CX` at two index expressions. -/
abbrev fccCell : Circ :=
  Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))

/-- `gidneyForwardProp`'s cell: the compile-time branch `if i ≠ 0`. -/
abbrev gfpCell : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "i"))
    (Circ.call "gidneyInterior" [GExpr.var "i"] (MapExpr.gen (GExpr.var "#i")))
    (Circ.call "gidneyFirst" [] (MapExpr.gen (GExpr.var "#i")))

/-- `gidneyMeasReverse`'s cell: an interior reversal whose wire arguments move with the trip index
    and whose COST does not — exactly the constant-cell rule's hypothesis. -/
abbrev gmrCell (N cb : Nat) : Circ :=
  Circ.call "gidneyMeasInteriorRev"
    [GExpr.sub (GExpr.sub (GExpr.lit (N+2)) (GExpr.lit 2)) (GExpr.var "k"),
     GExpr.add (GExpr.add (GExpr.lit cb) (GExpr.lit 1)) (GExpr.var "k")]
    (MapExpr.gen (GExpr.var "#i"))

/-- ★ THE HEAD CELL — at `i = 0` the guard is FALSE and the cell is `gidneyFirst`: 2 Clifford. -/
theorem gfp_head_cell (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 14 (("i", 0+0) :: env) gfpCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

/-- ★ THE REST CELL — at `i = k+1` the guard is TRUE and the cell is `gidneyInterior`: 3 Clifford.
    ⚠ That one extra `CX` between head and rest is the whole content of the `− 1` in `3*m - 1`. -/
theorem gfp_rest_cell (k : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 14 (("i", 0+(k+1)) :: env) gfpCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

/-- the same two cells at the fuel §6's composite descent leaves them at. -/
theorem gfp_head_cell17 (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 17 (("i", 0+0) :: env) gfpCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gfp_rest_cell17 (k : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 17 (("i", 0+(k+1)) :: env) gfpCell).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl


/-! ## §3 ★★★★★ THE THREE STRUCTURAL ROWS — all six pieces each -/

/-! ### §3a `finalCxCascade` — PARAMETRIC, `clifford = n`, one `cost_unrollAsc_const` -/

qparmspec_def fccR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "finalCxCascade"

/-- §3a.1 the parsed block, pinned.  ⚠ ANTI-DRIFT: edit the `.prog` and this `rfl` breaks. -/
theorem fcc_resource_is_the_parse :
    fccR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.depth, SExpr.lit 1),
         (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.var "n"),
         (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "n"))] := rfl

/-- §3a.2 ⚠⚠ THE ANTI-VACUITY PIN.  `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so an EMPTY
    `resource` list holds of EVERY cost — including a wrong one. -/
theorem fcc_resource_is_not_empty : fccR.resource ≠ [] := by
  rw [fcc_resource_is_the_parse]; simp

/-- §3a.3 ★★★★★ THE PRICED PARSE, AT ABSTRACT TRIP COUNT AND SYMBOLIC FUEL. -/
theorem fcc_cost (N F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] (F+8) env
        (Circ.call "finalCxCascade" [GExpr.lit N] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmG [] (F+6) (("i", 0+k) :: env)
            fccCell) N).costN? 0 env [] = _
  rw [FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0 { cliff := 1 } (fun _ => rfl) N]
  simp

/-- §3a.4 ★★★★★★ THE COLUMN. -/
theorem fcc_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK fccR mmGD F c { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [fcc_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth`     is NOT a `specCostOK` key — it dispatches to `True`.
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `width`     is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`       is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits`    is NOT a `specCostOK` key

/-- §3a.5 ⚠⚠ THE NEGATIVE CONTROL — the column can REFUSE.  Stated at an ARBITRARY `Cost` whose
    `cliff` differs, so it is about the COLUMN, not one unlucky number. -/
theorem fcc_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK fccR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ fccR.resource := by
    rw [fcc_resource_is_the_parse]; simp
  -- ⚠ the type ascription is what REDUCES `specCostOK`'s `match` on the literal key.
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mmGD F c (SExpr.var "n")) := h _ _ hmem
  rw [evalF_var_any, hn, ← toI_of_natCast_eq (m := N) rfl] at h2
  exact hk (by exact_mod_cast h2)

/-- §3a.6 ⚠ AND THE CONTROL IS INHABITED (see §7 for the concrete `Ctx`). -/
theorem fcc_refutes_eight_at_three (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK fccR mmGD F c { cliff := 8 } :=
  fcc_refutes_a_wrong_clifford F c 3 hn { cliff := 8 } (by decide)

/-! ### §3b `gidneyForwardProp` — PARAMETRIC, the HEAD/REST loop, stated at `m = M+1`
     (the row's own `requires 1 ≤ m`, in the only form `elabAt` can act on). -/

qparmspec_def gfpR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyForwardProp"

theorem gfp_resource_is_the_parse :
    gfpR.resource
      = [(ResKey.toffoli, SExpr.var "m"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "m")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "m")) (SExpr.lit 1)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "m")) (SExpr.lit 1)),
         (ResKey.toffdepth, SExpr.var "m"), (ResKey.width, SExpr.lit 1),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "m")) (SExpr.lit 1)),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "m")) (SExpr.lit 2))] := rfl

theorem gfp_resource_is_not_empty : gfpR.resource ≠ [] := by
  rw [gfp_resource_is_the_parse]; simp

/-- ★★★★★ THE PRICED PARSE.  `FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest` at §2's two cells — itself an
    instance of `Core.Ledger.unrollAsc_head_rest`, so this is the ONE traversal. -/
theorem gfp_cost (M : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "gidneyForwardProp" [GExpr.lit (M+1)] MapExpr.idM))
      = some { t := 7*M+7, toff := M+1, cliff := 3*M+2, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmG [] 14 (("i", 0+k) :: env) gfpCell)
          (M+1)).costN? 0 env [] = _
  rw [FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest env [] 0
        { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 }
        { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 }
        (g := fun k => FormalRV.QParam.elabAt mmG [] 14 (("i", 0+k) :: env) gfpCell)
        (gfp_head_cell env) (fun k => gfp_rest_cell k env) M]
  simp only [Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★★★ THE COLUMN.  ⚠ `clifford: 3*m - 1` is `SExpr.sub`, TRUE subtraction over ℂ, while
    `Cost.cliff` is ℕ — the arm needs the row's own `1 ≤ m`, DISCHARGED BY THE STATEMENT SHAPE
    (`m = M+1`) rather than assumed. -/
theorem gfp_specCostOK (F : Nat) (c : Ctx) (M : Nat)
    (hm : c.lookupVar "m" = (((M+1 : ℕ)) : ℂ)) :
    specCostOK gfpR mmGD F c { t := 7*M+7, toff := M+1, cliff := 3*M+2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := M+1) ?_
    rw [evalF_var_any]; exact hm
  · refine toI_of_natCast_eq (m := 7*M+7) ?_
    simp only [evalF_mul_any, evalF_lit_any, evalF_var_any, hm]; push_cast; ring
  · refine toI_of_natCast_eq (m := 3*M+2) ?_
    simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hm]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ NEGATIVE CONTROL — at an ARBITRARY `Cost` whose `cliff` is not `3*M+2`. -/
theorem gfp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (M : Nat)
    (hm : c.lookupVar "m" = (((M+1 : ℕ)) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3*M+2) :
    ¬ specCostOK gfpR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "m")) (SExpr.lit 1)) ∈ gfpR.resource := by
    rw [gfp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "m"))
          (SExpr.lit 1))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3*M+2)
        (by simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hm];
            push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

theorem gfp_refutes_nine_at_three (F : Nat) (c : Ctx)
    (hm : c.lookupVar "m" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK gfpR mmGD F c { cliff := 9 } :=
  gfp_refutes_a_wrong_clifford F c 2 (by exact_mod_cast hm) { cliff := 9 } (by decide)

/-! ### §3c `gidneyForward` — PARAMETRIC, `cost_seq` over §3b and one leaf, stated at `n = M+2`
     (the row's own `requires 2 ≤ n`). -/

qparmspec_def gfwdR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyForward"

theorem gfwd_resource_is_the_parse :
    gfwdR.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.toffdepth, SExpr.var "n"), (ResKey.width, SExpr.lit 1),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 4) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.qubits, SExpr.mul (SExpr.lit 3) (SExpr.var "n"))] := rfl

theorem gfwd_resource_is_not_empty : gfwdR.resource ≠ [] := by
  rw [gfwd_resource_is_the_parse]; simp

/-- ★ The two halves the `⨾` composes.  ⚠ `(M+2) − 1` reduces to `M+1` DEFINITIONALLY, which is
    why the inner call's `GExpr.sub` argument meets §3b's literal statement on the nose. -/
theorem gfwd_shape (M : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt mmG [] 18 env
        (Circ.call "gidneyForward" [GExpr.lit (M+2)] MapExpr.idM)
      = Circ.seq
          (FormalRV.QParam.elabAt mmG [] 16 env
            (Circ.call "gidneyForwardProp" [GExpr.lit (M+1)] MapExpr.idM))
          (FormalRV.QParam.elabAt mmG [] 16 env
            (Circ.call "gidneyLast" [GExpr.lit (M+1)] MapExpr.idM)) := rfl

/-- ★ `gidneyLast` at `i = M+1`: the `if i ≠ 0` guard is TRUE, so its extra `CX` is live. -/
theorem gidLast_cost (M : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "gidneyLast" [GExpr.lit (M+1)] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := rfl

/-- ★★★★★ THE PRICED PARSE — `Grover.cost_seq`, nothing new. -/
theorem gfwd_cost (M : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 18 env
        (Circ.call "gidneyForward" [GExpr.lit (M+2)] MapExpr.idM))
      = some { t := 7*M+14, toff := M+2, cliff := 3*M+3, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.elabAt mmG [] 18 env
        (Circ.call "gidneyForward" [GExpr.lit (M+2)] MapExpr.idM)).costN? 0 env [] = _
  rw [gfwd_shape M env,
      FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (gfp_cost M env) (gidLast_cost M env)]
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]

theorem gfwd_specCostOK (F : Nat) (c : Ctx) (M : Nat)
    (hn : c.lookupVar "n" = (((M+2 : ℕ)) : ℂ)) :
    specCostOK gfwdR mmGD F c
      { t := 7*M+14, toff := M+2, cliff := 3*M+3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfwd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := M+2) ?_
    rw [evalF_var_any]; exact hn
  · refine toI_of_natCast_eq (m := 7*M+14) ?_
    simp only [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring
  · -- ⚠ `3*n − 3` over ℂ against a ℕ cost, under the row's own `2 ≤ n`
    refine toI_of_natCast_eq (m := 3*M+3) ?_
    simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

theorem gfwd_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (M : Nat)
    (hn : c.lookupVar "n" = (((M+2 : ℕ)) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3*M+3) :
    ¬ specCostOK gfwdR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 3)) ∈ gfwdR.resource := by
    rw [gfwd_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.sub (SExpr.mul (SExpr.lit 3) (SExpr.var "n"))
          (SExpr.lit 3))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3*M+3)
        (by simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn];
            push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

theorem gfwd_refutes_twelve_at_four (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK gfwdR mmGD F c { cliff := 12 } :=
  gfwd_refutes_a_wrong_clifford F c 2 (by exact_mod_cast hn) { cliff := 12 } (by decide)


/-! ## §4 ⚠⚠⚠ THE DIAGNOSIS, ISOLATED — five facts that name the responsible arm.
    (The verdict itself is already written in the `.prog` by `c9448205`; these MACHINE-CHECK it.) -/

/-- ★★★★★★ FACT 1 — `Circ.CZ` IS A CONTROLLED `Rz`, AND THE MODEL PRICES IT AT THREE.
    No `measure`, no `cif`, no gadget, no `elabAt`.  That is what makes the `cif` hypothesis
    REFUTABLE rather than merely doubtful. -/
theorem the_model_prices_a_CZ_at_three (a b : GExpr) (env : List (String × Nat)) :
    Circ.cost? env [] (Circ.CZ a b) = some { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } :=
  rfl

/-- ★★★ FACT 1b — `X`, `CX`, `H` each cost ONE, which is precisely the basis `Cost.cliff`'s
    docstring declares (`-- X / CX / H`).  A `CZ` is not in that basis, so it is charged its
    expansion INTO it. -/
theorem the_declared_clifford_basis_costs_one (a b : GExpr) (env : List (String × Nat)) :
    Circ.cost? env [] (Circ.X a) = some { cliff := 1 }
    ∧ Circ.cost? env [] (Circ.CX a b) = some { cliff := 1 }
    ∧ Circ.cost? env [] (Circ.H a) = some { cliff := 1 } := ⟨rfl, rfl, rfl⟩

/-- ★★★★★★ FACT 2 — THE `cif` ARM IS A PURE PASS-THROUGH, SO IT IS INNOCENT.  It charges the
    conditioned body EXACTLY ONCE and multiplies nothing. -/
theorem cif_is_a_pass_through (s : GExpr) (b : Circ) (env : List (String × Nat)) :
    Circ.cost? env [] (Circ.cif s b) = Circ.cost? env [] b := rfl

/-- ★★★ FACT 2b — the pass-through, INHABITED on the actual correction shape: three `X`s under a
    `cif` cost three.  Not six, not one. -/
theorem cif_over_three_X_costs_three (s a b d : GExpr) (env : List (String × Nat)) :
    Circ.cost? env [] (Circ.cif s (Circ.seq (Circ.X a) (Circ.seq (Circ.X b) (Circ.X d))))
      = some { cliff := 3 } := rfl

/-- ★★★★ FACT 3 — `measure` CHARGES NO CLIFFORD.  Nothing on the measurement path enters the
    `clifford` gap; the entire gap is FACT 1. -/
theorem measure_charges_no_clifford (q s : GExpr) (env : List (String × Nat)) :
    Circ.cost? env [] (Circ.measure q s) = some { meas := 1 } := rfl


/-! ## §5 ★★★★★★ THE FOUR REPAIRED LEAVES — all six pieces each, plus a regression pin naming the
    PRE-`c9448205` value so a revert cannot pass silently. -/

/-! ### §5a `measANDNRelease` — `clifford 7`, and the 7 is itemised -/

qparmspec_def manrR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "measANDNRelease"

theorem manr_resource_is_the_parse :
    manrR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 7), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 5),
         (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2),
         (ResKey.ops, SExpr.lit 8), (ResKey.qubits, SExpr.lit 3)] := rfl

theorem manr_resource_is_not_empty : manrR.resource ≠ [] := by
  rw [manr_resource_is_the_parse]; simp

/-- ★ AT ARBITRARY PARAMETERS, so this is the ROW and not one instance. -/
theorem manr_cost (r tgt anc s : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "measANDNRelease"
          [GExpr.lit r, GExpr.lit tgt, GExpr.lit anc, GExpr.lit s] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } := rfl

/-- ★★★★★ AND WHERE THE 7 COMES FROM — `H`+`measure`, then the four conditioned gates, itemised.
    The third summand is the `CZ`, the only one that is not 1: `1 + 1 + 3 + 1 + 1`. -/
theorem manr_cost_itemised (r tgt anc s : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "measANDNRelease"
          [GExpr.lit r, GExpr.lit tgt, GExpr.lit anc, GExpr.lit s] MapExpr.idM))
      = some (({ cliff := 1, meas := 1 } : Cost) + { cliff := 1 } + { cliff := 3 }
              + { cliff := 1 } + { cliff := 1 }) := rfl

theorem manr_specCostOK (F : Nat) (c : Ctx) :
    specCostOK manrR mmGD F c { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [manr_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

theorem manr_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 7) :
    ¬ specCostOK manrR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 7) ∈ manrR.resource := by
    rw [manr_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mmGD F c (SExpr.lit 7)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠ THE PRE-REPAIR NUMBER IS REFUTED BY THE BLOCK AS IT NOW READS. -/
theorem manr_refutes_the_pre_repair_five (F : Nat) (c : Ctx) :
    ¬ specCostOK manrR mmGD F c { t := 0, toff := 0, cliff := 5, rot := 0, meas := 1 } :=
  manr_refutes_a_wrong_clifford F c _ (by decide)

/-! ### §5b `gidneyMeasFirstRev` — `clifford 9` -/

qparmspec_def gmfR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyMeasFirstRev"

theorem gmf_resource_is_the_parse :
    gmfR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 9), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 7),
         (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2),
         (ResKey.ops, SExpr.lit 10), (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gmf_resource_is_not_empty : gmfR.resource ≠ [] := by
  rw [gmf_resource_is_the_parse]; simp

theorem gmf_cost (cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "gidneyMeasFirstRev" [GExpr.lit cb] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 9, rot := 0, meas := 1 } := rfl

theorem gmf_specCostOK (F : Nat) (c : Ctx) :
    specCostOK gmfR mmGD F c { t := 0, toff := 0, cliff := 9, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [gmf_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 9) (evalF_lit_any _ _ _ 9)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

theorem gmf_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 9) :
    ¬ specCostOK gmfR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 9) ∈ gmfR.resource := by
    rw [gmf_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mmGD F c (SExpr.lit 9)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 9) (evalF_lit_any _ _ _ 9)] at h2
  exact hk (by exact_mod_cast h2)

theorem gmf_refutes_the_pre_repair_seven (F : Nat) (c : Ctx) :
    ¬ specCostOK gmfR mmGD F c { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } :=
  gmf_refutes_a_wrong_clifford F c _ (by decide)

/-! ### §5c `gidneyMeasInteriorRev` — `clifford 10` -/

qparmspec_def gmiR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyMeasInteriorRev"

theorem gmi_resource_is_the_parse :
    gmiR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 10), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 8),
         (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2),
         (ResKey.ops, SExpr.lit 11), (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gmi_resource_is_not_empty : gmiR.resource ≠ [] := by
  rw [gmi_resource_is_the_parse]; simp

theorem gmi_cost (i cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "gidneyMeasInteriorRev" [GExpr.lit i, GExpr.lit cb] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } := rfl

theorem gmi_specCostOK (F : Nat) (c : Ctx) :
    specCostOK gmiR mmGD F c { t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [gmi_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 10) (evalF_lit_any _ _ _ 10)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

theorem gmi_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 10) :
    ¬ specCostOK gmiR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 10) ∈ gmiR.resource := by
    rw [gmi_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mmGD F c (SExpr.lit 10)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 10) (evalF_lit_any _ _ _ 10)] at h2
  exact hk (by exact_mod_cast h2)

theorem gmi_refutes_the_pre_repair_eight (F : Nat) (c : Ctx) :
    ¬ specCostOK gmiR mmGD F c { t := 0, toff := 0, cliff := 8, rot := 0, meas := 1 } :=
  gmi_refutes_a_wrong_clifford F c _ (by decide)

/-! ### §5d `gidneyMeasLastRev` — `clifford 8`, stated at `i = j+1` (the row's `requires 1 ≤ i`).

★ THIS IS THE ROW `CorpusArithResourceMeas.lean` DEFERRED.  The `if i ≠ 0` guard does not decide
definitionally at symbolic `i`; stating the row at `j+1` — which is what `requires 1 ≤ i` MEANS —
makes it decide, and `gml_cost_at_zero_drops_a_CX` measures why the guard is load-bearing. -/

qparmspec_def gmlR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyMeasLastRev"

theorem gml_resource_is_the_parse :
    gmlR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 8), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 1), (ResKey.depth, SExpr.lit 6),
         (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2),
         (ResKey.ops, SExpr.lit 9), (ResKey.qubits, SExpr.lit 4)] := rfl

theorem gml_resource_is_not_empty : gmlR.resource ≠ [] := by
  rw [gml_resource_is_the_parse]; simp

theorem gml_cost (j cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "gidneyMeasLastRev" [GExpr.lit (j+1), GExpr.lit cb] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 8, rot := 0, meas := 1 } := rfl

/-- ⚠⚠ THE GUARD IS LOAD-BEARING: at `i = 0` the leading `CX` is dropped and the price is 7.  A
    symbolic-`i` statement of this row would be FALSE, not merely unprovable. -/
theorem gml_cost_at_zero_drops_a_CX (cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 16 env
        (Circ.call "gidneyMeasLastRev" [GExpr.lit 0, GExpr.lit cb] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } := rfl

theorem gml_specCostOK (F : Nat) (c : Ctx) :
    specCostOK gmlR mmGD F c { t := 0, toff := 0, cliff := 8, rot := 0, meas := 1 } := by
  intro key val hmem
  rw [gml_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 8) (evalF_lit_any _ _ _ 8)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

theorem gml_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 8) :
    ¬ specCostOK gmlR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 8) ∈ gmlR.resource := by
    rw [gml_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mmGD F c (SExpr.lit 8)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 8) (evalF_lit_any _ _ _ 8)] at h2
  exact hk (by exact_mod_cast h2)

theorem gml_refutes_the_pre_repair_six (F : Nat) (c : Ctx) :
    ¬ specCostOK gmlR mmGD F c { t := 0, toff := 0, cliff := 6, rot := 0, meas := 1 } :=
  gml_refutes_a_wrong_clifford F c _ (by decide)


/-! ## §6 ⚠⚠⚠ THE TWO ROWS THE REPAIR MISSED — refuted AT ABSTRACT `n`, not at a sample -/

/-! ### §6a `gidneyMeasReverse` — declared `8*n − 3`, priced `10*n − 3` -/

qparmspec_def gmrR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyMeasReverse"

theorem gmr_resource_is_the_parse :
    gmrR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "n"),
         (ResKey.depth, SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.toffdepth, SExpr.lit 0), (ResKey.width, SExpr.lit 2),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 9) (SExpr.var "n")) (SExpr.lit 3)),
         (ResKey.qubits, SExpr.mul (SExpr.lit 3) (SExpr.var "n"))] := rfl

theorem gmr_resource_is_not_empty : gmrR.resource ≠ [] := by
  rw [gmr_resource_is_the_parse]; simp

/-- ★ the descent: one leading reversal, `N` interior cells, one closing reversal. -/
theorem gmr_shape (N cb : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt mmG [] 20 env
        (Circ.call "gidneyMeasReverse" [GExpr.lit (N+2), GExpr.lit cb] MapExpr.idM)
      = Circ.seq
          (FormalRV.QParam.elabAt mmG [] 18 env
            (Circ.call "gidneyMeasLastRev"
              [GExpr.sub (GExpr.lit (N+2)) (GExpr.lit 1), GExpr.lit cb]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt mmG [] 16 (("k", 0+k) :: env) (gmrCell N cb)) N)
            (FormalRV.QParam.elabAt mmG [] 17 env
              (Circ.call "gidneyMeasFirstRev"
                [GExpr.sub (GExpr.add (GExpr.lit cb) (GExpr.lit (N+2))) (GExpr.lit 1)]
                (MapExpr.gen (GExpr.var "#i"))))) := rfl

theorem gmr_cell_cost (N cb k : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 16 (("k", 0+k) :: env) (gmrCell N cb)).costN? 0 env []
      = some { t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } := rfl

theorem gmr_last_cost (N cb : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 18 env
      (Circ.call "gidneyMeasLastRev"
        [GExpr.sub (GExpr.lit (N+2)) (GExpr.lit 1), GExpr.lit cb]
        (MapExpr.gen (GExpr.var "#i")))).costN? 0 env []
      = some { t := 0, toff := 0, cliff := 8, rot := 0, meas := 1 } := rfl

theorem gmr_first_cost (N cb : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 17 env
      (Circ.call "gidneyMeasFirstRev"
        [GExpr.sub (GExpr.add (GExpr.lit cb) (GExpr.lit (N+2))) (GExpr.lit 1)]
        (MapExpr.gen (GExpr.var "#i")))).costN? 0 env []
      = some { t := 0, toff := 0, cliff := 9, rot := 0, meas := 1 } := rfl

/-- ★★★★★★ THE PRICE AT ABSTRACT `n = N + 2` — `10*N + 17`, i.e. `10*n − 3`.
    `cost_unrollAsc_const` at the interior cell, `cost_seq` twice.  Nothing is unrolled at a
    number: this is the whole family. -/
theorem gmr_cost (N cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 20 env
        (Circ.call "gidneyMeasReverse" [GExpr.lit (N+2), GExpr.lit cb] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 10*N+17, rot := 0, meas := N+2 } := by
  show (FormalRV.QParam.elabAt mmG [] 20 env
        (Circ.call "gidneyMeasReverse" [GExpr.lit (N+2), GExpr.lit cb] MapExpr.idM)).costN? 0 env []
        = _
  rw [gmr_shape N cb env]
  have hloop := FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0
    ({ t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } : Cost)
    (g := fun k => FormalRV.QParam.elabAt mmG [] 16 (("k", 0+k) :: env) (gmrCell N cb))
    (fun k => gmr_cell_cost N cb k env) N
  rw [FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (gmr_last_cost N cb env)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hloop (gmr_first_cost N cb env))]
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- ⚠⚠⚠ THE ROW IS REFUTED, ∀ `n ≥ 2` — the parsed block REJECTS the cost the model computes for
    the very program the block is attached to.  A theorem, not a failed `rfl`. -/
theorem gmr_refutes_the_priced_cost (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = (((N+2 : ℕ)) : ℂ)) :
    ¬ specCostOK gmrR mmGD F c
        { t := 0, toff := 0, cliff := 10*N+17, rot := 0, meas := N+2 } := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 3)) ∈ gmrR.resource := by
    rw [gmr_resource_is_the_parse]; simp
  have h2 : (((10*N+17 : ℕ)) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n"))
          (SExpr.lit 3))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 8*N+13)
        (by simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn];
            push_cast; ring)] at h2
  exact absurd (by exact_mod_cast h2 : (10*N+17 : ℕ) = 8*N+13) (by omega)

/-- ★★★★★ AND EXACTLY ONE KEY IS WRONG, BY EXACTLY `2n`.  Lower the priced `clifford` by `2*(N+2)`
    and the parsed block is SATISFIED — `toffoli`, `t`, `rot` and `meas` already agree.  This is the
    repair instruction, stated so it cannot be mistaken for a rewrite of the row. -/
theorem gmr_specCostOK_at_the_priced_cost_less_two_per_CZ (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = (((N+2 : ℕ)) : ℂ)) :
    specCostOK gmrR mmGD F c
      { t := 0, toff := 0, cliff := (10*N+17) - 2*(N+2), rot := 0, meas := N+2 } := by
  intro key val hmem
  rw [gmr_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · refine toI_of_natCast_eq (m := (10*N+17) - 2*(N+2)) ?_
    rw [show (10*N+17) - 2*(N+2) = 8*N+13 from by omega]
    simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · refine toI_of_natCast_eq (m := N+2) ?_
    rw [evalF_var_any]; exact hn
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ NEGATIVE CONTROL — the block can still REFUSE, so §6a's refutation is not an artefact of a
    degenerate block. -/
theorem gmr_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = (((N+2 : ℕ)) : ℂ)) (k : Cost) (hk : k.cliff ≠ 8*N+13) :
    ¬ specCostOK gmrR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n")) (SExpr.lit 3)) ∈ gmrR.resource := by
    rw [gmr_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.sub (SExpr.mul (SExpr.lit 8) (SExpr.var "n"))
          (SExpr.lit 3))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 8*N+13)
        (by simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn];
            push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

/-- ★★★★ THE SMOKING GUN, AS ARITHMETIC.  The number still declared is EXACTLY the sum of the four
    leaves' PRE-repair values; the priced number is EXACTLY the sum of their REPAIRED values.  The
    wrapper was derived from the leaves and was not carried along when they moved. -/
theorem gmr_declared_is_the_sum_of_the_PRE_REPAIR_leaves (n : Nat) (hn : 2 ≤ n) :
    6 + 8 * (n - 2) + 7 = 8 * n - 3 := by omega

theorem gmr_priced_is_the_sum_of_the_REPAIRED_leaves (n : Nat) (hn : 2 ≤ n) :
    8 + 10 * (n - 2) + 9 = 10 * n - 3 := by omega

/-! ### §6b `gidneyAddMeasured` — declared `12*n − 6`, priced `14*n − 6`.
    ⚠ This is `measAdder`'s ENTIRE BODY, so the same `2n` shortfall stands on the program row too —
    which cannot be stated here, because a `program` block is not bound by `prog_env`. -/

qparmspec_def gamR from "FormalRV/Examples/MeasAdder/30_MeasAdder.prog" for "gidneyAddMeasured"

theorem gam_resource_is_the_parse :
    gamR.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 6)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "n"),
         (ResKey.depth, SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 5)),
         (ResKey.toffdepth, SExpr.var "n"), (ResKey.width, SExpr.var "n"),
         (ResKey.ops, SExpr.sub (SExpr.mul (SExpr.lit 14) (SExpr.var "n")) (SExpr.lit 6)),
         (ResKey.qubits, SExpr.mul (SExpr.lit 3) (SExpr.var "n"))] := rfl

theorem gam_resource_is_not_empty : gamR.resource ≠ [] := by
  rw [gam_resource_is_the_parse]; simp

/-! ⚠ THE COMPOSITE DESCENT LEAVES ITS THREE CALLS AT THREE DIFFERENT FUELS, and a numeral is
required at each — so §3's rows are restated once at the fuel this descent produces.  These are the
SAME proofs (same cells, same two rules), not second ones. -/

theorem gfp_cost19 (M : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 19 env
        (Circ.call "gidneyForwardProp" [GExpr.lit (M+1)] MapExpr.idM)).costN? 0 env []
      = some { t := 7*M+7, toff := M+1, cliff := 3*M+2, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmG [] 17 (("i", 0+k) :: env) gfpCell)
          (M+1)).costN? 0 env [] = _
  rw [FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest env [] 0
        { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 }
        { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 }
        (g := fun k => FormalRV.QParam.elabAt mmG [] 17 (("i", 0+k) :: env) gfpCell)
        (gfp_head_cell17 env) (fun k => gfp_rest_cell17 k env) M]
  simp only [Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

theorem gidLast_cost19 (M : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 19 env
        (Circ.call "gidneyLast" [GExpr.lit (M+1)] MapExpr.idM)).costN? 0 env []
      = some { t := 7, toff := 1, cliff := 1, rot := 0, meas := 0 } := rfl

theorem gfwd_shape21 (M : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt mmG [] 21 env
        (Circ.call "gidneyForward" [GExpr.lit (M+2)] MapExpr.idM)
      = Circ.seq
          (FormalRV.QParam.elabAt mmG [] 19 env
            (Circ.call "gidneyForwardProp" [GExpr.lit (M+1)] MapExpr.idM))
          (FormalRV.QParam.elabAt mmG [] 19 env
            (Circ.call "gidneyLast" [GExpr.lit (M+1)] MapExpr.idM)) := rfl

theorem gfwd_cost21 (M : Nat) (env : List (String × Nat)) :
    (FormalRV.QParam.elabAt mmG [] 21 env
        (Circ.call "gidneyForward" [GExpr.lit (M+2)] MapExpr.idM)).costN? 0 env []
      = some { t := 7*M+14, toff := M+2, cliff := 3*M+3, rot := 0, meas := 0 } := by
  rw [gfwd_shape21 M env,
      FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (gfp_cost19 M env) (gidLast_cost19 M env)]
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq]

theorem gam_shape (M cb : Nat) (env : List (String × Nat)) :
    FormalRV.QParam.elabAt mmG [] 23 env
        (Circ.call "gidneyAddMeasured" [GExpr.lit (M+2), GExpr.lit cb] MapExpr.idM)
      = Circ.seq
          (FormalRV.QParam.elabAt mmG [] 21 env
            (Circ.call "gidneyForward" [GExpr.lit (M+2)] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt mmG [] 20 env
              (Circ.call "finalCxCascade" [GExpr.lit (M+2)] MapExpr.idM))
            (FormalRV.QParam.elabAt mmG [] 20 env
              (Circ.call "gidneyMeasReverse" [GExpr.lit (M+2), GExpr.lit cb] MapExpr.idM))) := rfl

/-- ★★★★★★ THE PRICE AT ABSTRACT `n = M + 2` — `14*M + 22`, i.e. `14*n − 6`, against the declared
    `12*n − 6`.  Composed from §3a, §6a and the restated §3c: forward propagation `3n − 3`, the
    cascade `n`, the measured reversal `10n − 3`. -/
theorem gam_cost (M cb : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 23 env
        (Circ.call "gidneyAddMeasured" [GExpr.lit (M+2), GExpr.lit cb] MapExpr.idM))
      = some { t := 7*M+14, toff := M+2, cliff := 14*M+22, rot := 0, meas := M+2 } := by
  show (FormalRV.QParam.elabAt mmG [] 23 env
        (Circ.call "gidneyAddMeasured" [GExpr.lit (M+2), GExpr.lit cb] MapExpr.idM)).costN? 0 env []
        = _
  rw [gam_shape M cb env,
      FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (gfwd_cost21 M env)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (by exact fcc_cost (M+2) 12 env : (FormalRV.QParam.elabAt mmG [] 20 env
                (Circ.call "finalCxCascade" [GExpr.lit (M+2)] MapExpr.idM)).costN? 0 env []
              = some { t := 0, toff := 0, cliff := M+2, rot := 0, meas := 0 })
          (by exact gmr_cost M cb env : (FormalRV.QParam.elabAt mmG [] 20 env
                (Circ.call "gidneyMeasReverse" [GExpr.lit (M+2), GExpr.lit cb]
                  MapExpr.idM)).costN? 0 env []
              = some { t := 0, toff := 0, cliff := 10*M+17, rot := 0, meas := M+2 }))]
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ⚠⚠⚠ THE ROW IS REFUTED, ∀ `n ≥ 2`. -/
theorem gam_refutes_the_priced_cost (F : Nat) (c : Ctx) (M : Nat)
    (hn : c.lookupVar "n" = (((M+2 : ℕ)) : ℂ)) :
    ¬ specCostOK gamR mmGD F c
        { t := 7*M+14, toff := M+2, cliff := 14*M+22, rot := 0, meas := M+2 } := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 6)) ∈ gamR.resource := by
    rw [gam_resource_is_the_parse]; simp
  have h2 : (((14*M+22 : ℕ)) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n"))
          (SExpr.lit 6))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 12*M+18)
        (by simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn];
            push_cast; ring)] at h2
  exact absurd (by exact_mod_cast h2 : (14*M+22 : ℕ) = 12*M+18) (by omega)

/-- ★★★★★ AND AGAIN EXACTLY ONE KEY, BY EXACTLY `2n` — `toffoli: n`, `t: 7*n`, `rot: 0` and
    `meas: n` all already agree with the pricer.  Only `clifford` moves. -/
theorem gam_specCostOK_at_the_priced_cost_less_two_per_CZ (F : Nat) (c : Ctx) (M : Nat)
    (hn : c.lookupVar "n" = (((M+2 : ℕ)) : ℂ)) :
    specCostOK gamR mmGD F c
      { t := 7*M+14, toff := M+2, cliff := (14*M+22) - 2*(M+2), rot := 0, meas := M+2 } := by
  intro key val hmem
  rw [gam_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine toI_of_natCast_eq (m := M+2) ?_
    rw [evalF_var_any]; exact hn
  · refine toI_of_natCast_eq (m := 7*M+14) ?_
    simp only [evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring
  · refine toI_of_natCast_eq (m := (14*M+22) - 2*(M+2)) ?_
    rw [show (14*M+22) - 2*(M+2) = 12*M+18 from by omega]
    simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · refine toI_of_natCast_eq (m := M+2) ?_
    rw [evalF_var_any]; exact hn
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

/-- ⚠⚠ NEGATIVE CONTROL. -/
theorem gam_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (M : Nat)
    (hn : c.lookupVar "n" = (((M+2 : ℕ)) : ℂ)) (k : Cost) (hk : k.cliff ≠ 12*M+18) :
    ¬ specCostOK gamR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n")) (SExpr.lit 6)) ∈ gamR.resource := by
    rw [gam_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.sub (SExpr.mul (SExpr.lit 12) (SExpr.var "n"))
          (SExpr.lit 6))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 12*M+18)
        (by simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hn];
            push_cast; ring)] at h2
  exact hk (by exact_mod_cast h2)

/-- ★ THE COMPOSITION, AS ARITHMETIC: `(3n−3) + n + (10n−3) = 14n−6`, while the declared `12n−6` is
    the same three summands with the OLD reversal. -/
theorem gam_priced_is_forward_plus_cascade_plus_reversal (n : Nat) (hn : 2 ≤ n) :
    (3*n - 3) + n + (10*n - 3) = 14*n - 6 := by omega

theorem gam_declared_is_forward_plus_cascade_plus_the_OLD_reversal (n : Nat) (hn : 2 ≤ n) :
    (3*n - 3) + n + (8*n - 3) = 12*n - 6 := by omega


/-! ## §7 ⚠⚠ EVERY NEGATIVE CONTROL, INHABITED AT A CONCRETE `Ctx`.

A control whose hypothesis no context satisfies refuses NOTHING.  Each pair below is stated at the
SAME `c`: the priced cost is PROVABLE and the wrong cost is REFUTABLE, so the column genuinely
DISCRIMINATES.  ⚠ Without both halves at one `c`, "the block can reject" is not established. -/

def cN (v : Nat) : Ctx := { vars := [("n", ((v : ℕ) : ℂ))] }
def cM (v : Nat) : Ctx := { vars := [("m", ((v : ℕ) : ℂ))] }

example : specCostOK fccR mmGD 64 (cN 3) { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } :=
  fcc_specCostOK 64 (cN 3) 3 rfl
example : ¬ specCostOK fccR mmGD 64 (cN 3) { cliff := 8 } :=
  fcc_refutes_eight_at_three 64 (cN 3) rfl

example : specCostOK gfpR mmGD 64 (cM 3) { t := 21, toff := 3, cliff := 8, rot := 0, meas := 0 } :=
  gfp_specCostOK 64 (cM 3) 2 rfl
example : ¬ specCostOK gfpR mmGD 64 (cM 3) { cliff := 9 } :=
  gfp_refutes_nine_at_three 64 (cM 3) rfl

example : specCostOK gfwdR mmGD 64 (cN 4) { t := 28, toff := 4, cliff := 9, rot := 0, meas := 0 } :=
  gfwd_specCostOK 64 (cN 4) 2 rfl
example : ¬ specCostOK gfwdR mmGD 64 (cN 4) { cliff := 12 } :=
  gfwd_refutes_twelve_at_four 64 (cN 4) rfl

example : specCostOK manrR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } :=
  manr_specCostOK 64 (cN 0)
example : ¬ specCostOK manrR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 5, rot := 0, meas := 1 } :=
  manr_refutes_the_pre_repair_five 64 (cN 0)

example : specCostOK gmfR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 9, rot := 0, meas := 1 } :=
  gmf_specCostOK 64 (cN 0)
example : ¬ specCostOK gmfR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 7, rot := 0, meas := 1 } :=
  gmf_refutes_the_pre_repair_seven 64 (cN 0)

example : specCostOK gmiR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 10, rot := 0, meas := 1 } :=
  gmi_specCostOK 64 (cN 0)
example : ¬ specCostOK gmiR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 8, rot := 0, meas := 1 } :=
  gmi_refutes_the_pre_repair_eight 64 (cN 0)

example : specCostOK gmlR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 8, rot := 0, meas := 1 } :=
  gml_specCostOK 64 (cN 0)
example : ¬ specCostOK gmlR mmGD 64 (cN 0) { t := 0, toff := 0, cliff := 6, rot := 0, meas := 1 } :=
  gml_refutes_the_pre_repair_six 64 (cN 0)

/-! ### §7b THE TWO REFUTATIONS AT A CONCRETE `n = 5`, AND THE `False` MADE EXPLICIT. -/

example : ¬ specCostOK gmrR mmGD 64 (cN 5)
    { t := 0, toff := 0, cliff := 47, rot := 0, meas := 5 } :=
  gmr_refutes_the_priced_cost 64 (cN 5) 3 rfl
example : specCostOK gmrR mmGD 64 (cN 5)
    { t := 0, toff := 0, cliff := 37, rot := 0, meas := 5 } :=
  gmr_specCostOK_at_the_priced_cost_less_two_per_CZ 64 (cN 5) 3 rfl

example : ¬ specCostOK gamR mmGD 64 (cN 5)
    { t := 35, toff := 5, cliff := 64, rot := 0, meas := 5 } :=
  gam_refutes_the_priced_cost 64 (cN 5) 3 rfl
example : specCostOK gamR mmGD 64 (cN 5)
    { t := 35, toff := 5, cliff := 54, rot := 0, meas := 5 } :=
  gam_specCostOK_at_the_priced_cost_less_two_per_CZ 64 (cN 5) 3 rfl

/-- ★ THE `False` MADE EXPLICIT: a claim that `gidneyMeasReverse`'s block is discharged at the cost
    the pricer actually computes is CONTRADICTORY. -/
theorem gmr_row_is_genuinely_false
    (hclaim : specCostOK gmrR mmGD 64 (cN 5)
      { t := 0, toff := 0, cliff := 47, rot := 0, meas := 5 }) : False :=
  gmr_refutes_the_priced_cost 64 (cN 5) 3 rfl hclaim

/-- ★ AND THE COST IT IS REFUTED AT IS THE REAL ONE — `gmr_cost` at `N = 3` is `n = 5`, `cliff 47`,
    which is what `#eval Circ.cost?` independently reports at fuel 40. -/
theorem gmr_47_is_the_priced_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 20 env
        (Circ.call "gidneyMeasReverse" [GExpr.lit 5, GExpr.lit 60] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 47, rot := 0, meas := 5 } := gmr_cost 3 60 env

theorem gam_64_is_the_priced_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 23 env
        (Circ.call "gidneyAddMeasured" [GExpr.lit 5, GExpr.lit 60] MapExpr.idM))
      = some { t := 35, toff := 5, cliff := 64, rot := 0, meas := 5 } := gam_cost 3 60 env


/-! ## §8 THE AXIOM GATE — every headline.  `[propext, Classical.choice, Quot.sound]`, or the
    strict subset `[propext]` for the pure-`rfl` facts of §4.  No `sorry`, no `native_decide`. -/

#print axioms fcc_specCostOK
#print axioms fcc_refutes_a_wrong_clifford
#print axioms fcc_refutes_eight_at_three
#print axioms gfp_specCostOK
#print axioms gfp_refutes_a_wrong_clifford
#print axioms gfp_refutes_nine_at_three
#print axioms gfwd_specCostOK
#print axioms gfwd_refutes_a_wrong_clifford
#print axioms gfwd_refutes_twelve_at_four
#print axioms the_model_prices_a_CZ_at_three
#print axioms the_declared_clifford_basis_costs_one
#print axioms cif_is_a_pass_through
#print axioms cif_over_three_X_costs_three
#print axioms measure_charges_no_clifford
#print axioms manr_specCostOK
#print axioms manr_refutes_a_wrong_clifford
#print axioms manr_refutes_the_pre_repair_five
#print axioms gmf_specCostOK
#print axioms gmf_refutes_a_wrong_clifford
#print axioms gmf_refutes_the_pre_repair_seven
#print axioms gmi_specCostOK
#print axioms gmi_refutes_a_wrong_clifford
#print axioms gmi_refutes_the_pre_repair_eight
#print axioms gml_specCostOK
#print axioms gml_refutes_a_wrong_clifford
#print axioms gml_refutes_the_pre_repair_six
#print axioms gmr_cost
#print axioms gmr_refutes_the_priced_cost
#print axioms gmr_specCostOK_at_the_priced_cost_less_two_per_CZ
#print axioms gmr_refutes_a_wrong_clifford
#print axioms gam_cost
#print axioms gam_refutes_the_priced_cost
#print axioms gam_specCostOK_at_the_priced_cost_less_two_per_CZ
#print axioms gam_refutes_a_wrong_clifford
#print axioms gmr_row_is_genuinely_false
#print axioms gmr_47_is_the_priced_cost
#print axioms gam_64_is_the_priced_cost

end FormalRV.QParamSpec.CorpusArithResourceMeasParam
