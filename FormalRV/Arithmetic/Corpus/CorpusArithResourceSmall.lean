import FormalRV.QParamSpec.Basis.CostAlgebra
import FormalRV.QParamSpec.Basis.Rail

/-!
# Resource rows for small arithmetic `.prog` files, and two loop-shape cost rules

This module states parametric resource rows for `ModMult/modmult.prog` (`mmQubitSwap`,
`mmSwapAccMult`), `PowerProductLookup/powerproduct.prog` (`pplConstantWrite`, `pplWordFanout`) and
`ObliviousRunwayAdder/runway.prog` (`orwSegAdd`, `orwLowAdd`, `orwHighAdd`, `orwRunwayAdd2`,
`orwRunwayAddK`), each with its parse pin, `_cost`, `_specCostOK` and `_refutes_a_wrong_clifford`
control. `popc_value_gen` evaluates the `popc` define to `popcN` over any `DefEnv` at fuel `F + 2`;
the two popcount rows go through `cost_call_forRange_sum` and `Finset.sum_range_reflect`,
`mmSwapAccMult` and `orwRunwayAddK` through `cost_unrollAsc_const`, and `mmSwap_cost` closes the
`max(…)`-headed leaf at symbolic `x`, `y`, since `elabAt` and `Circ.cost?` never read the width
header. §3 adds constant-cell ledger rules for the head-first and descending loops
(`ledger_unrollHead_const`, `ledger_downFrom_const`, `cost_unrollHead_const`,
`cost_unrollDown_const`) and prices `cuccaro.prog`'s `ccAdder` at an abstract width
(`ccAdder_cost`). §4 records the refuted old `clifford` line of the aliases `cmaGidneyBackend` and
`mrGidneyBackend` (`cma_clifford_cannot_be_a_function_of_bits_alone`,
`mr_clifford_cannot_be_a_function_of_bits_alone`), whose corrected column is proved in
`CorpusArithResourceModAddChain` §9, and a re-measured list of rows not closed here.

## Conventions

The `[q: …]` width header cannot block a cost proof: `GadgetDef` carries only `name`, `params`,
`body` and `doc`, and the header reaches Lean only on the spec side as `SpecBlock.qWidth`, which
`ctxOf` reads for the record base. This frees the `max(…)`-headed family for the resource column
only; the header still blocks `mmQubitSwap`'s state column (end of §4b). Where a proof is `rfl` the
fuel must be a numeral (`elabAt … (F+4) …` does not reduce, and the failure looks like a wrong
cost); where it goes through a rule, `F + k` works and the parametric rows quantify `F` and `env`.
`specCostOK` constrains toffoli, t, clifford, rot and meas; `ops`, `qubits`, `depth` and `width`
dispatch to `True`, one `trivial` per line.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusArithResourceSmall

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

/-! ## §0 `popc` as a value — the one piece the two `PowerProductLookup` rows needed

`popc(n, x) = Σ b < n . bit(x, b)` is declared by `cuccaro.prog`, `powerproduct.prog` and
`gidney_modadd.prog` alike, and no `DefEnv`-general value chain for it existed: `Rail.lean` §8a
carries `bit`, §8b carries the Σ arm, and `FormalRV/QParamSpec/Basis/CostAlgebra.lean` carries
`popcN` on the ℕ side, but nothing joined them.  This section is that join, stated over an arbitrary
`DefEnv` that declares the two `define`s, in the shape §8a′ uses for `xorN`.

The fuel grows by **two**, and it is not the `gCarry` reason.  Entering `popc` costs one unit;
the `Σ` passes fuel through unchanged (`.sum` is fuel-transparent — only `.app` consumes), and then
each `bit` application costs the second.  `F + 2` is therefore enough at every `n`, unlike a
recursive `define`, whose bound grows with the argument.

Rail material.  It uses nothing but `Rail.lean`'s own `valN_sum`, `bit_value_gen` and
`foldl_range_add_eq_sum` plus `Grover.popcN`; the moment a second corpus wants it, move it to
`Corpus/Rail.lean` §8a″ unchanged. -/

/-- the body `popc` is declared with, in every corpus file that has it. -/
abbrev popcBody : SExpr :=
  SExpr.sum "b" (.var "n") (SExpr.app "bit" [.var "x", .var "b"])

/-- **`popc(n, x)` is `popcN x n`** — over any `DefEnv` declaring `popc` and `bit`. -/
theorem popc_value_gen (de : DefEnv)
    (hlkP : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (N X : SExpr) (nv xv : Nat)
    (hN : ∀ f, SExpr.evalF de f c N = (nv : ℂ))
    (hX : ∀ f, SExpr.evalF de f c X = (xv : ℂ)) :
    SExpr.evalF de (F+2) c (SExpr.app "popc" [N, X]) = ((popcN xv nv : Nat) : ℂ) := by
  rw [evalF_app_any de (F+1) c "popc" "popc" [N, X] _ hlkP]
  simp only [List.map_cons, List.map_nil, hN (F+1), hX (F+1)]
  set c' : Ctx := { c with vars := (["n","x"].zip [((nv:Nat):ℂ), ((xv:Nat):ℂ)]) ++ c.vars } with hc'
  show SExpr.evalF de (F+1) c' popcBody = _
  rw [valN_sum de (F+1) c' "b" (.var "n") _ nv (fun b => bitN xv b)
        (valN_var _ _ _ _ _ (by rw [hc']; rfl))
        (fun b _ => bit_value_gen de hlkB F (c'.withVar "b" ((b:Nat):ℂ)) (.var "x") (.var "b") xv b
          (valN_var _ _ _ _ _ (by rw [hc']; rfl)) (valN_var _ _ _ _ _ (by rfl)))]
  rw [foldl_range_add_eq_sum]
  rfl

/-- Anti-vacuity — the chain computes, and it computes the right thing: `popc(3, 5) = 2`,
    not `3` and not `0`.  A value lemma no instance can meet proves nothing. -/
theorem popc_value_is_satisfiable (de : DefEnv)
    (hlkP : de.find? (fun p => p.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) :
    SExpr.evalF de (F+2) c (SExpr.app "popc" [.lit 3, .lit 5]) = ((2 : Nat) : ℂ) := by
  rw [popc_value_gen de hlkP hlkB F c (.lit 3) (.lit 5) 3 5
        (fun _ => evalF_lit_any _ _ _ _) (fun _ => evalF_lit_any _ _ _ _),
      show popcN 5 3 = 2 from by decide]


/-! ## §1 `ModMult/modmult.prog` — the swap leaf and the swap loop -/

prog_env mmG from "FormalRV/Arithmetic/ModMult/modmult.prog"
qparmspec_defs mmGD from "FormalRV/Arithmetic/ModMult/modmult.prog"

qparmspec_def mmSwapR from "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmQubitSwap"
qparmspec_def mmAccR from "FormalRV/Arithmetic/ModMult/modmult.prog" for "mmSwapAccMult"

/-! ### §1a `mmQubitSwap` — the `max(…)`-headed leaf the handoff carried as deferred -/

/-- §1a.1 the parsed block, pinned.  Anti-drift: edit the `.prog` and this `rfl` breaks. -/
theorem mmSwap_resource_is_the_parse :
    mmSwapR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.depth, SExpr.lit 3), (ResKey.width, SExpr.lit 2),
         (ResKey.qubits, SExpr.lit 2)] := rfl

/-- §1a.2 the anti-vacuity pin.  `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so an empty
    `resource` list holds of every cost.  Without this the column is green and dead. -/
theorem mmSwap_resource_is_not_empty : mmSwapR.resource ≠ [] := by
  rw [mmSwap_resource_is_the_parse]; simp

/-- §1a.3 **the priced parse, at symbolic wires.**  `x` and `y` are quantified: this is the
    row the `max(x, y) + 1` header was supposed to block, and it does not. -/
theorem mmSwap_cost (x y : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] 12 env
        (Circ.call "mmQubitSwap" [GExpr.lit x, GExpr.lit y] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } := rfl

/-- §1a.4 **the column.** -/
theorem mmSwap_specCostOK (F : Nat) (c : Ctx) :
    specCostOK mmSwapR mmGD F c { t := 0, toff := 0, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mmSwap_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `depth`  is not a `specCostOK` key
  · trivial   -- `width`  is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- §1a.5 **the negative control — the column can refuse.**  Everything above shows the parsed
    block is satisfied; none of it shows the block is capable of rejecting one.  Stated at an
    arbitrary `Cost`, so it is about the column and not about one unlucky number. -/
theorem mmSwap_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK mmSwapR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ mmSwapR.resource := by
    rw [mmSwap_resource_is_the_parse]; simp
  -- the type ascription is what reduces `specCostOK`'s `match` on the literal key.
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF mmGD F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

/-- §1a.6 and the control is inhabited. -/
theorem mmSwap_refutes_five (F : Nat) (c : Ctx) :
    ¬ specCostOK mmSwapR mmGD F c { cliff := 5 } :=
  mmSwap_refutes_a_wrong_clifford F c { cliff := 5 } (by decide)

/-! ### §1b `mmSwapAccMult` — `clifford: 3 * bits`, parametric

The cell is a call to `mmQubitSwap`, whose cost is the constant of §1a, so the loop walk is
`Grover.cost_unrollAsc_const` — the same rule `gidFinalCxCascade` uses.  No induction is written. -/

/-- the loop cell, as it stands after `elab_call_idM` substitutes the gadget's one parameter. -/
abbrev mmAccCell (B : Nat) : Circ :=
  Circ.call "mmQubitSwap"
    [GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "k")) (GExpr.lit 3),
     GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit 3))
       (GExpr.var "k")]
    (MapExpr.gen (GExpr.var "#i"))

theorem mmAcc_resource_is_the_parse :
    mmAccR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "bits")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "bits")),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "bits"))] := rfl

theorem mmAcc_resource_is_not_empty : mmAccR.resource ≠ [] := by
  rw [mmAcc_resource_is_the_parse]; simp

/-- **The priced parse at an abstract width.**  One `cost_unrollAsc_const` at the swap
    cell; the loop walk is `Core.Ledger.unrollAsc`, derived once. -/
theorem mmAcc_cost (B F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt mmG [] (F+8) env
        (Circ.call "mmSwapAccMult" [GExpr.lit B] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := 3 * B, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt mmG [] (F+6) (("k", 0+k) :: env)
            (mmAccCell B)) B).costN? 0 env [] = _
  rw [FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0 { cliff := 3 }
    (fun _ => rfl) B]
  simp [Nat.mul_comm]

theorem mmAcc_specCostOK (F : Nat) (c : Ctx) (B : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) :
    specCostOK mmAccR mmGD F c { t := 0, toff := 0, cliff := 3 * B, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [mmAcc_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have h3b : SExpr.evalF mmGD F c (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))
      = (((3 * B : ℕ) : ℕ) : ℂ) :=
    evalF_mul_nat mmGD F c _ _ 3 B (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb)
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 3 * B) h3b
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control, at an arbitrary `Cost` and an arbitrary width. -/
theorem mmAcc_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 3 * B) :
    ¬ specCostOK mmAccR mmGD F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 3) (SExpr.var "bits")) ∈ mmAccR.resource := by
    rw [mmAcc_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF mmGD F c (SExpr.mul (SExpr.lit 3) (SExpr.var "bits"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3 * B)
        (evalF_mul_nat mmGD F c _ _ 3 B (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))] at h2
  exact hk (by exact_mod_cast h2)

/-- And the control is inhabited: at `bits = 4` the cost `{cliff := 11}` really is refused. -/
theorem mmAcc_refutes_eleven_at_four (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) :
    ¬ specCostOK mmAccR mmGD F c { cliff := 11 } :=
  mmAcc_refutes_a_wrong_clifford F c 4 hb { cliff := 11 } (by decide)


/-! ## §2 `PowerProductLookup/powerproduct.prog` — the two popcount rows

These are the `sum_bitmask` family, and they needed one arithmetic step more.  The `.prog`
writes the loop `for 0 ≤ j < W: if (T[…] >> ((W-1)-j)) % 2 = 1: …`, i.e. the cell tests bit
`W-1-j`, descending.  `Grover.sum_bitmask` is stated on the ascending index, so the bridge is
`Finset.sum_range_reflect` — the reflection identity, not a second induction.

**The table appears on both rails and they are different objects.**  The circuit reads it out
of `ArrEnv` (`GExpr.idx` → `List.find?` on `aenv`); the spec reads it out of `Ctx.arrs`
(`SExpr.idx` → `Ctx.lookupArr`).  A row that quantified them independently would be comparing two
unrelated tables, so the row theorems below take both readings and a hypothesis that they agree —
which is the honest statement of "the spec's `T` is the program's `T`". -/

prog_env pplG from "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog"
qparmspec_defs pplGD from "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog"

qparmspec_def pplCWR from "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog"
  for "pplConstantWrite"
qparmspec_def pplWFR from "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog"
  for "pplWordFanout"

/-- the file declares its own `bit` / `popc` (it has no `use`), so §0's chain instantiates. -/
theorem ppl_popc_lookup : pplGD.find? (fun p => p.1 == "popc")
    = some ("popc", { params := ["n","x"], body := popcBody }) := rfl

theorem ppl_bit_lookup : pplGD.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-! ### §2a `pplConstantWrite` -/

/-- the loop cell after parameter substitution — the term `elab_call_idM` hands back. -/
abbrev cwCell (wb ws Wv tv : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.lit tv))
             (GExpr.sub (GExpr.sub (GExpr.lit Wv) (GExpr.lit 1)) (GExpr.var "j")))
    (Circ.X (GExpr.add (GExpr.lit wb)
       (GExpr.mul (GExpr.lit ws)
         (GExpr.sub (GExpr.sub (GExpr.lit Wv) (GExpr.lit 1)) (GExpr.var "j")))))
    Circ.skip

/-- the gadget, its parameter list and its substituted body — the only place this lane
    transcribes its own circuit, and all three are `rfl` at a literal gadget. -/
theorem pplCW_defines : ∃ d, GadgetEnv.find pplG "pplConstantWrite" = some d
    ∧ d.params = ["wordBase", "wordStride", "W", "tOff"]
    ∧ ∀ (wb ws Wv tv : Nat) (eenv : List (String × Nat)) (aenv : ArrEnv),
        d.body.substE (d.params.zip
          ([GExpr.lit wb, GExpr.lit ws, GExpr.lit Wv, GExpr.lit tv].map
            (fun e => GExpr.lit (e.eval eenv aenv))))
          = Circ.forRange "j" (GExpr.lit 0) (GExpr.lit Wv) (cwCell wb ws Wv tv) :=
  ⟨_, rfl, rfl, fun _ _ _ _ _ _ => rfl⟩

theorem pplCW_resource_is_the_parse :
    pplCWR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popc" [SExpr.var "W", SExpr.idx "T" (SExpr.var "tOff")]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "popc" [SExpr.var "W", SExpr.idx "T" (SExpr.var "tOff")])] := rfl

theorem pplCW_resource_is_not_empty : pplCWR.resource ≠ [] := by
  rw [pplCW_resource_is_the_parse]; simp

/-- **The priced parse — `popcN C W`, at abstract `W` and an abstract table.**
    `cost_call_forRange_sum` walks the loop; the cell is a compile-time branch decided by
    `elab_ite_true` / `elab_ite_false`; the reflection is `Finset.sum_range_reflect`. -/
theorem pplCW_cost (wb ws Wv tv F : Nat) (eenv lenv : List (String × Nat)) (aenv : ArrEnv)
    (C : Nat) (hT : ∀ e : List (String × Nat), (GExpr.idx "T" (GExpr.lit tv)).eval e aenv = C) :
    Circ.cost? lenv aenv (FormalRV.QParam.elabAt pplG aenv (F+4) eenv
        (Circ.call "pplConstantWrite"
          [GExpr.lit wb, GExpr.lit ws, GExpr.lit Wv, GExpr.lit tv] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN C Wv, rot := 0, meas := 0 } := by
  obtain ⟨d, hfind, _, hbody⟩ := pplCW_defines
  show (FormalRV.QParam.elabAt pplG aenv (F+2+2) eenv
      (Circ.call "pplConstantWrite"
        [GExpr.lit wb, GExpr.lit ws, GExpr.lit Wv, GExpr.lit tv] MapExpr.idM)).costN? 0 lenv aenv =
        _
  have hcell : ∀ k, (FormalRV.QParam.elabAt pplG aenv (F+2)
      (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) (cwCell wb ws Wv tv)).costN? 0 lenv aenv
      = some ({ cliff := if Nat.testBit C (Wv - 1 - k) then 1 else 0 } : Cost) := by
    intro k
    have hev : (GPred.testBit (GExpr.idx "T" (GExpr.lit tv))
          (GExpr.sub (GExpr.sub (GExpr.lit Wv) (GExpr.lit 1)) (GExpr.var "j"))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = Nat.testBit C (Wv - 1 - k) := by
      show Nat.testBit ((GExpr.idx "T" (GExpr.lit tv)).eval _ aenv) _ = _
      rw [hT]; congr 1; simp [nexpr_eval]
    by_cases hb : Nat.testBit C (Wv - 1 - k)
    · rw [FormalRV.QParam.elab_ite_true pplG aenv (F+1) _ (by rw [hev, hb]) _ _,
          FormalRV.QParam.elab_X, ite_eq_left hb]
      rfl
    · rw [FormalRV.QParam.elab_ite_false pplG aenv (F+1) _ (by rw [hev]; simpa using hb) _ _,
          FormalRV.QParam.elab_skip, ite_eq_right hb]
      rfl
  rw [cost_call_forRange_sum eenv lenv (F+2) hfind _ (m := MapExpr.idM) rfl rfl
        (hbody wb ws Wv tv eenv aenv)
        (fun k => ({ cliff := if Nat.testBit C (Wv - 1 - k) then 1 else 0 } : Cost)) hcell]
  simp only [nexpr_eval, Nat.sub_zero]
  congr 1
  simp only [Cost.mk.injEq]
  exact ⟨by simp, by simp,
         Finset.sum_range_reflect (fun k => if Nat.testBit C k then 1 else 0) Wv,
         by simp, by simp⟩

/-- **The column.**  `popc(W, T[tOff])` on the spec rail meets `popcN C W` on the cost
    rail — the two `popc`s are the same function, by §0. -/
theorem pplCW_specCostOK (F : Nat) (c : Ctx) (Wv tv C : Nat)
    (hW : c.lookupVar "W" = ((Wv : ℕ) : ℂ))
    (ht : c.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hTc : c.lookupArr "T" tv = ((C : ℕ) : ℂ)) :
    specCostOK pplCWR pplGD (F+2) c
      { t := 0, toff := 0, cliff := popcN C Wv, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [pplCW_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hpop : SExpr.evalF pplGD (F+2) c
      (SExpr.app "popc" [SExpr.var "W", SExpr.idx "T" (SExpr.var "tOff")])
      = ((popcN C Wv : ℕ) : ℂ) :=
    popc_value_gen pplGD ppl_popc_lookup ppl_bit_lookup F c _ _ Wv C
      (fun f => valN_var _ _ _ _ _ hW)
      (fun f => by rw [evalF_idx_any, valN_toN (valN_var pplGD f c "tOff" tv ht)]; exact hTc)
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN C Wv) hpop
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key

/-- Negative control at an arbitrary `Cost` and an arbitrary table. -/
theorem pplCW_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (Wv tv C : Nat)
    (hW : c.lookupVar "W" = ((Wv : ℕ) : ℂ))
    (ht : c.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hTc : c.lookupArr "T" tv = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN C Wv) :
    ¬ specCostOK pplCWR pplGD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.app "popc" [SExpr.var "W", SExpr.idx "T" (SExpr.var "tOff")]) ∈ pplCWR.resource := by
    rw [pplCW_resource_is_the_parse]; simp
  have hpop : SExpr.evalF pplGD (F+2) c
      (SExpr.app "popc" [SExpr.var "W", SExpr.idx "T" (SExpr.var "tOff")])
      = ((popcN C Wv : ℕ) : ℂ) :=
    popc_value_gen pplGD ppl_popc_lookup ppl_bit_lookup F c _ _ Wv C
      (fun f => valN_var _ _ _ _ _ hW)
      (fun f => by rw [evalF_idx_any, valN_toN (valN_var pplGD f c "tOff" tv ht)]; exact hTc)
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF pplGD (F+2) c
          (SExpr.app "popc" [SExpr.var "W", SExpr.idx "T" (SExpr.var "tOff")])) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN C Wv) hpop] at h2
  exact hk (by exact_mod_cast h2)

/-- And the control is inhabited: at `W = 3`, `T[tOff] = 5` the popcount is `2`, so a cost
    claiming `3` Cliffords really is refused — the table is data and the column reads it. -/
theorem pplCW_refutes_three_at_five (F : Nat) (c : Ctx) (tv : Nat)
    (hW : c.lookupVar "W" = ((3 : ℕ) : ℂ))
    (ht : c.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hTc : c.lookupArr "T" tv = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK pplCWR pplGD (F+2) c { cliff := 3 } :=
  pplCW_refutes_a_wrong_clifford F c 3 tv 5 hW ht hTc { cliff := 3 } (by decide)

/-! ### §2b `pplWordFanout` — the same shape, controlled, and the table index is `tOff + m` -/

abbrev wfCell (ct wb ws Wv tv mv : Nat) : Circ :=
  Circ.ite (GPred.testBit (GExpr.idx "T" (GExpr.add (GExpr.lit tv) (GExpr.lit mv)))
             (GExpr.sub (GExpr.sub (GExpr.lit Wv) (GExpr.lit 1)) (GExpr.var "j")))
    (Circ.CX (GExpr.lit ct)
      (GExpr.add (GExpr.lit wb)
        (GExpr.mul (GExpr.lit ws)
          (GExpr.sub (GExpr.sub (GExpr.lit Wv) (GExpr.lit 1)) (GExpr.var "j")))))
    Circ.skip

theorem pplWF_defines : ∃ d, GadgetEnv.find pplG "pplWordFanout" = some d
    ∧ d.params = ["ctrl", "wordBase", "wordStride", "W", "tOff", "m"]
    ∧ ∀ (ct wb ws Wv tv mv : Nat) (eenv : List (String × Nat)) (aenv : ArrEnv),
        d.body.substE (d.params.zip
          ([GExpr.lit ct, GExpr.lit wb, GExpr.lit ws, GExpr.lit Wv, GExpr.lit tv,
            GExpr.lit mv].map (fun e => GExpr.lit (e.eval eenv aenv))))
          = Circ.forRange "j" (GExpr.lit 0) (GExpr.lit Wv) (wfCell ct wb ws Wv tv mv) :=
  ⟨_, rfl, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem pplWF_resource_is_the_parse :
    pplWFR.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.app "popc"
           [SExpr.var "W", SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "m"))]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "popc"
           [SExpr.var "W", SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "m"))])] := rfl

theorem pplWF_resource_is_not_empty : pplWFR.resource ≠ [] := by
  rw [pplWF_resource_is_the_parse]; simp

theorem pplWF_cost (ct wb ws Wv tv mv F : Nat) (eenv lenv : List (String × Nat)) (aenv : ArrEnv)
    (C : Nat)
    (hT : ∀ e : List (String × Nat),
      (GExpr.idx "T" (GExpr.add (GExpr.lit tv) (GExpr.lit mv))).eval e aenv = C) :
    Circ.cost? lenv aenv (FormalRV.QParam.elabAt pplG aenv (F+4) eenv
        (Circ.call "pplWordFanout"
          [GExpr.lit ct, GExpr.lit wb, GExpr.lit ws, GExpr.lit Wv, GExpr.lit tv, GExpr.lit mv]
          MapExpr.idM))
      = some { t := 0, toff := 0, cliff := popcN C Wv, rot := 0, meas := 0 } := by
  obtain ⟨d, hfind, _, hbody⟩ := pplWF_defines
  show (FormalRV.QParam.elabAt pplG aenv (F+2+2) eenv
      (Circ.call "pplWordFanout"
        [GExpr.lit ct, GExpr.lit wb, GExpr.lit ws, GExpr.lit Wv, GExpr.lit tv, GExpr.lit mv]
        MapExpr.idM)).costN? 0 lenv aenv = _
  have hcell : ∀ k, (FormalRV.QParam.elabAt pplG aenv (F+2)
      (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
      (wfCell ct wb ws Wv tv mv)).costN? 0 lenv aenv
      = some ({ cliff := if Nat.testBit C (Wv - 1 - k) then 1 else 0 } : Cost) := by
    intro k
    have hev : (GPred.testBit (GExpr.idx "T" (GExpr.add (GExpr.lit tv) (GExpr.lit mv)))
          (GExpr.sub (GExpr.sub (GExpr.lit Wv) (GExpr.lit 1)) (GExpr.var "j"))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = Nat.testBit C (Wv - 1 - k) := by
      show Nat.testBit ((GExpr.idx "T" (GExpr.add (GExpr.lit tv) (GExpr.lit mv))).eval _ aenv) _ = _
      rw [hT]; congr 1; simp [nexpr_eval]
    by_cases hb : Nat.testBit C (Wv - 1 - k)
    · rw [FormalRV.QParam.elab_ite_true pplG aenv (F+1) _ (by rw [hev, hb]) _ _,
          FormalRV.QParam.elab_CX, ite_eq_left hb]
      rfl
    · rw [FormalRV.QParam.elab_ite_false pplG aenv (F+1) _ (by rw [hev]; simpa using hb) _ _,
          FormalRV.QParam.elab_skip, ite_eq_right hb]
      rfl
  rw [cost_call_forRange_sum eenv lenv (F+2) hfind _ (m := MapExpr.idM) rfl rfl
        (hbody ct wb ws Wv tv mv eenv aenv)
        (fun k => ({ cliff := if Nat.testBit C (Wv - 1 - k) then 1 else 0 } : Cost)) hcell]
  simp only [nexpr_eval, Nat.sub_zero]
  congr 1
  simp only [Cost.mk.injEq]
  exact ⟨by simp, by simp,
         Finset.sum_range_reflect (fun k => if Nat.testBit C k then 1 else 0) Wv,
         by simp, by simp⟩

theorem pplWF_specCostOK (F : Nat) (c : Ctx) (Wv tv mv C : Nat)
    (hW : c.lookupVar "W" = ((Wv : ℕ) : ℂ))
    (ht : c.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hm : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (tv + mv) = ((C : ℕ) : ℂ)) :
    specCostOK pplWFR pplGD (F+2) c
      { t := 0, toff := 0, cliff := popcN C Wv, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [pplWF_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hpop : SExpr.evalF pplGD (F+2) c
      (SExpr.app "popc"
        [SExpr.var "W", SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "m"))])
      = ((popcN C Wv : ℕ) : ℂ) :=
    popc_value_gen pplGD ppl_popc_lookup ppl_bit_lookup F c _ _ Wv C
      (fun f => valN_var _ _ _ _ _ hW)
      (fun f => by
        rw [evalF_idx_any,
            valN_toN (evalF_add_nat pplGD f c _ _ tv mv (valN_var _ _ _ _ _ ht)
              (valN_var _ _ _ _ _ hm))]
        exact hTc)
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := popcN C Wv) hpop
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key

/-- Negative control. -/
theorem pplWF_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (Wv tv mv C : Nat)
    (hW : c.lookupVar "W" = ((Wv : ℕ) : ℂ))
    (ht : c.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hm : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (tv + mv) = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ popcN C Wv) :
    ¬ specCostOK pplWFR pplGD (F+2) c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.app "popc"
      [SExpr.var "W", SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "m"))])
      ∈ pplWFR.resource := by
    rw [pplWF_resource_is_the_parse]; simp
  have hpop : SExpr.evalF pplGD (F+2) c
      (SExpr.app "popc"
        [SExpr.var "W", SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "m"))])
      = ((popcN C Wv : ℕ) : ℂ) :=
    popc_value_gen pplGD ppl_popc_lookup ppl_bit_lookup F c _ _ Wv C
      (fun f => valN_var _ _ _ _ _ hW)
      (fun f => by
        rw [evalF_idx_any,
            valN_toN (evalF_add_nat pplGD f c _ _ tv mv (valN_var _ _ _ _ _ ht)
              (valN_var _ _ _ _ _ hm))]
        exact hTc)
  have h2 : ((k.cliff : ℕ) : ℤ)
      = toI (SExpr.evalF pplGD (F+2) c
          (SExpr.app "popc"
            [SExpr.var "W", SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "m"))]))
    := h _ _ hmem
  rw [← toI_of_natCast_eq (m := popcN C Wv) hpop] at h2
  exact hk (by exact_mod_cast h2)

theorem pplWF_refutes_one_at_seven (F : Nat) (c : Ctx) (tv mv : Nat)
    (hW : c.lookupVar "W" = ((3 : ℕ) : ℂ))
    (ht : c.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hm : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hTc : c.lookupArr "T" (tv + mv) = ((7 : ℕ) : ℂ)) :
    ¬ specCostOK pplWFR pplGD (F+2) c { cliff := 1 } :=
  pplWF_refutes_a_wrong_clifford F c 3 tv mv 7 hW ht hm hTc { cliff := 1 } (by decide)


/-! ## §3 The oblivious runway adder — five rows, and the two missing loop shapes

**The cost ledger had one loop shape of three, and that — NOT arithmetic — is what blocked
every Cuccaro-backed row.**  `runway.prog`'s five gadgets all bottom out in `ccAdder`, and
`ccAdder` is `ccMajChain ⨾ ccUmaChainRev` where

    ccMajChain    `for 0 ≤ k < n headfirst`   →  `Circ.forRangeH`     →  `unrollHead`
    ccUmaChainRev `for n > k ≥ 0`             →  `Circ.forRangeDown`  →  `unrollDown`/`downFrom`

`Core.Ledger.unrollAsc` walks neither.  `Audit/CainXu2026/ResourceProof.lean:1229` records the same
wall from the other side: "the descending unroller is `unrollDown`, for which this tree has no cost
rule at all".

**And the fix is a rail addition, not a second rail.**  `Corpus/Rail.lean` §12b already carries
all three shapes for the state column — `toBaseCom_unrollAsc_gate` (:1560),
`toBaseCom_unrollHead_gate` (:1583), `toBaseCom_downFrom_gate` (:1610).  The two rules below are
the missing two thirds of the same trio for the ledger, derived from `L.skip` / `L.seq` in exactly
the style `Ledger.unrollAsc` is, carrier-generic so every future column gets them at once.  They
are not a second copy of the ascending rule: `unrollAsc` is untouched and every existing consumer
is untouched.

Rail material — `FormalRV/QParamSpec/Core/Ledger.lean` §2 owes these two.  They are housed here
only because `Ledger.lean` is imported by every lane and the rebuild cascades; nothing below
depends on where they live.  Move them unchanged.

The constant-cell form is the honest one for these two shapes.  `unrollHead` peels at the front
onto a shifted body and `downFrom` peels onto a changed seed, so a varying-cell rule would have to
carry a two-index recursion `H o (m+1) = mul (F o) (H (o+1) m)` — a shape no caller wants to write.
At a constant cell both collapse, which is every case the corpus has.  Stating the general form
"just in case" would be the vacuity pattern, not generality.

`Ledger` assumes only `one_mul`.  `downFrom` genuinely needs associativity and a right unit —
so they are explicit hypotheses of the theorem rather than new fields of the structure, and the
`Cost` instance discharges both.  Adding them to `Ledger` would exclude `StL` (whose `mul` is
function composition on a non-`Monoid` type) for no gain. -/

universe u

/-- **The head-first loop rule.**  `unrollHead g m` at a constant cell value.
    The induction generalises over `g`, because `unrollHead_succ` hands back a shifted body. -/
theorem ledger_unrollHead_const {M : Type u} (L : FormalRV.QParamSpec.Core.Ledger M)
    (x : M) (G : Nat → M) (h0 : G 0 = L.one) (hs : ∀ m, G (m + 1) = L.mul x (G m)) :
    ∀ (m : Nat) (g : Nat → Circ), (∀ k, k < m → L.P (g k) x) →
      L.P (FormalRV.QParam.unrollHead g m) (G m) := by
  intro m
  induction m with
  | zero => intro g _; rw [h0]; exact L.skip
  | succ p ih =>
      intro g hg
      rw [FormalRV.QParam.unrollHead_succ, hs p]
      exact L.seq (hg 0 (Nat.succ_pos p))
        (ih (fun k => g (k+1)) (fun k hk => hg (k+1) (by omega)))

/-- **The descending loop rule.**  `downFrom g seed m` at a constant cell value.
    The induction generalises over the seed — `downFrom_succ` changes the accumulator, not the
    tail, which is the fact `Elab.lean` records as "the descending shape has no seed-independent
    peel rule". -/
theorem ledger_downFrom_const {M : Type u} (L : FormalRV.QParamSpec.Core.Ledger M)
    (x : M) (G : Nat → M)
    (hassoc : ∀ a b c : M, L.mul (L.mul a b) c = L.mul a (L.mul b c))
    (hone : ∀ a : M, L.mul a L.one = a)
    (h0 : G 0 = L.one) (hs : ∀ m, G (m + 1) = L.mul x (G m)) :
    ∀ (m : Nat) (g : Nat → Circ), (∀ k, k < m → L.P (g k) x) →
      ∀ (seed : Circ) (s : M), L.P seed s →
        L.P (FormalRV.QParam.downFrom g seed m) (L.mul s (G m)) := by
  intro m
  induction m with
  | zero => intro g _ seed s hseed; rw [h0, hone]; exact hseed
  | succ p ih =>
      intro g hg seed s hseed
      rw [FormalRV.QParam.downFrom_succ, hs p, ← hassoc]
      exact ih g (fun k hk => hg k (by omega)) _ _ (L.seq hseed (hg p (Nat.lt_succ_self p)))

/-- the `Cost` instance of the head-first rule — the exact companion of
    `Grover.cost_unrollAsc_const`. -/
theorem cost_unrollHead_const (env : VarEnv) (aenv : ArrEnv) (n : Nat) (c : Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollHead g m).costN? n env aenv
      = some { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
               meas := m * c.meas } := by
  intro m
  exact ledger_unrollHead_const (costLedger n env aenv) c
    (fun m => { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
                meas := m * c.meas })
    (by show ({ t := 0 * c.t, toff := 0 * c.toff, cliff := 0 * c.cliff, rot := 0 * c.rot,
                meas := 0 * c.meas } : Cost) = {}; simp)
    (fun m => by
      show ({ t := (m+1) * c.t, toff := (m+1) * c.toff, cliff := (m+1) * c.cliff,
              rot := (m+1) * c.rot, meas := (m+1) * c.meas } : Cost)
        = c + { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
                meas := m * c.meas }
      simp [cost_add_eq, Nat.succ_mul, Nat.add_comm])
    m g (fun k _ => hg k)

/-- the `Cost` instance of the descending rule.  `unrollDown g m` is
    `downFrom g Circ.skip m`, so the seed contributes `L.one` and `one_mul` clears it. -/
theorem cost_unrollDown_const (env : VarEnv) (aenv : ArrEnv) (n : Nat) (c : Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollDown g m).costN? n env aenv
      = some { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
               meas := m * c.meas } := by
  intro m
  have h := ledger_downFrom_const (costLedger n env aenv) c
    (fun m => { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
                meas := m * c.meas })
    (fun a b d => by show (a + b) + d = a + (b + d); simp [cost_add_eq]; omega)
    (fun a => by show a + ({} : Cost) = a; simp [cost_add_eq])
    (by show ({ t := 0 * c.t, toff := 0 * c.toff, cliff := 0 * c.cliff, rot := 0 * c.rot,
                meas := 0 * c.meas } : Cost) = {}; simp)
    (fun m => by
      show ({ t := (m+1) * c.t, toff := (m+1) * c.toff, cliff := (m+1) * c.cliff,
              rot := (m+1) * c.rot, meas := (m+1) * c.meas } : Cost)
        = c + { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
                meas := m * c.meas }
      simp [cost_add_eq, Nat.succ_mul, Nat.add_comm])
    m g (fun k _ => hg k) Circ.skip ({} : Cost) rfl
  have h' : (FormalRV.QParam.downFrom g Circ.skip m).costN? n env aenv
      = some (({} : Cost) + ({ t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot, meas := m * c.meas } : Cost)) := h
  rw [cost_zero_add] at h'
  exact h'

/-- Anti-vacuity, and it is the point of the whole section: the two new shapes are not the
    ascending one.  At an abstract body the three unrollings are three different circuits — the
    tree already proves `unrollAsc_ne_unrollHead` — so no `unrollAsc` theorem transfers, and these
    two rules are reached by nothing that existed. -/
theorem the_three_shapes_differ (a b : Circ) :
    FormalRV.QParam.unrollHead (fun k => if k = 0 then a else b) 2
      ≠ FormalRV.QParam.unrollAsc (fun k => if k = 0 then a else b) 2 := by
  show (a ⨾ (b ⨾ Circ.skip)) ≠ ((Circ.skip ⨾ a) ⨾ b)
  intro h
  cases h

/-! ### §3a `cuccaro.prog`'s two chains and `ccAdder`, priced at an abstract width

These three are not `runway.prog` rows — they are `cuccaro.prog`'s, and their own `resource`
blocks belong to that lane's column.  They are proved here because the five runway rows cannot be
stated without them, and they are stated parametrically (`N`, `B`, `F`, both environments) so the
Cuccaro lane can quote them rather than re-derive. -/

prog_env orwG from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog"
qparmspec_defs orwGD from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog"

qparmspec_def orwSegR from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog" for "orwSegAdd"
qparmspec_def orwLowR from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog" for "orwLowAdd"
qparmspec_def orwHighR from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog" for "orwHighAdd"
qparmspec_def orwAdd2R from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog"
  for "orwRunwayAdd2"
qparmspec_def orwAddKR from "FormalRV/Arithmetic/ObliviousRunwayAdder/runway.prog"
  for "orwRunwayAddK"

/-- the stride-2 wire triple both chains' cells are written at. -/
abbrev ccTriple (B : Nat) : List GExpr :=
  [GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "k")),
   GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))) (GExpr.lit 1),
   GExpr.add (GExpr.add (GExpr.lit B) (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))) (GExpr.lit 2)]

/-- the head-first chain, priced.  `n` Toffolis, `7n` T, `2n` Clifford — at abstract `n`. -/
theorem ccMajChain_cost (N B F : Nat) (eenv lenv : List (String × Nat)) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (FormalRV.QParam.elabAt orwG aenv (F+8) eenv
        (Circ.call "ccMajChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt orwG aenv (F+6) (("k", 0+k) :: eenv)
            (Circ.call "ccMAJ" (ccTriple B) MapExpr.idM)) N).costN? 0 lenv aenv = _
  rw [cost_unrollHead_const lenv aenv 0 ({ t := 7, toff := 1, cliff := 2 } : Cost)
    (fun _ => rfl) N]
  simp [Nat.mul_comm]

/-- the descending chain, priced. -/
theorem ccUmaChainRev_cost (N B F : Nat) (eenv lenv : List (String × Nat)) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (FormalRV.QParam.elabAt orwG aenv (F+8) eenv
        (Circ.call "ccUmaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollDown
          (fun k => FormalRV.QParam.elabAt orwG aenv (F+6) (("k", k) :: eenv)
            (Circ.call "ccUMA" (ccTriple B) MapExpr.idM)) N).costN? 0 lenv aenv = _
  rw [cost_unrollDown_const lenv aenv 0 ({ t := 7, toff := 1, cliff := 2 } : Cost)
    (fun _ => rfl) N]
  simp [Nat.mul_comm]

/-- **Cuccaro's `n`-bit adder costs `2n` Toffoli / `14n` T / `4n` Clifford**, at abstract
    `n` and abstract base.  One `cost_seq` over the two chains. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : List (String × Nat)) (aenv : ArrEnv) :
    Circ.cost? lenv aenv (FormalRV.QParam.elabAt orwG aenv (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } := by
  show (Circ.seq (FormalRV.QParam.elabAt orwG aenv (F+8) eenv
            (Circ.call "ccMajChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
          (FormalRV.QParam.elabAt orwG aenv (F+8) eenv
            (Circ.call "ccUmaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM))).costN? 0 lenv aenv
        = _
  rw [cost_seq (ccMajChain_cost N B F eenv lenv aenv) (ccUmaChainRev_cost N B F eenv lenv aenv)]
  simp [cost_add_eq]
  omega

/-! ### §3b The five runway rows -/

/-- the three linear values every runway block is built out of, read off the spec `Ctx` once. -/
theorem orw_val_mul_succ (F : Nat) (c : Ctx) (G m : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    SExpr.evalF orwGD F c (SExpr.mul (SExpr.lit m) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
      = ((m * (G+1) : ℕ) : ℂ) :=
  evalF_mul_nat orwGD F c _ _ m (G+1) (evalF_lit_any _ _ _ _)
    (evalF_add_nat orwGD F c _ _ G 1 (valN_var _ _ _ _ _ hgs) (evalF_lit_any _ _ _ _))

theorem orw_val_mul (F : Nat) (c : Ctx) (G m : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    SExpr.evalF orwGD F c (SExpr.mul (SExpr.lit m) (SExpr.var "gSep")) = ((m * G : ℕ) : ℂ) :=
  evalF_mul_nat orwGD F c _ _ m G (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hgs)

/-! #### §3b.1 `orwSegAdd` -/

theorem orwSeg_resource_is_the_parse :
    orwSegR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.clifford, SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 6) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.qubits, SExpr.add
           (SExpr.mul (SExpr.lit 2) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
           (SExpr.lit 1))] := rfl

theorem orwSeg_resource_is_not_empty : orwSegR.resource ≠ [] := by
  rw [orwSeg_resource_is_the_parse]; simp

theorem orwSeg_cost (G J F : Nat) (eenv lenv : List (String × Nat)) :
    Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+10) eenv
        (Circ.call "orwSegAdd" [GExpr.lit G, GExpr.lit J] MapExpr.idM))
      = some { t := 14*(G+1), toff := 2*(G+1), cliff := 4*(G+1), rot := 0, meas := 0 } := by
  show Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+9) eenv
      (Circ.call "ccAdder" [GExpr.lit (G+1), GExpr.lit (J*((2*G)+3))] MapExpr.idM)) = _
  exact ccAdder_cost (G+1) (J*((2*G)+3)) F eenv lenv []

theorem orwSeg_specCostOK (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    specCostOK orwSegR orwGD F c
      { t := 14*(G+1), toff := 2*(G+1), cliff := 4*(G+1), rot := 0, meas := 0 } := by
  intro key val hmem
  rw [orwSeg_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(G+1)) (orw_val_mul_succ F c G 2 hgs)
  · exact toI_of_natCast_eq (m := 14*(G+1)) (orw_val_mul_succ F c G 14 hgs)
  · exact toI_of_natCast_eq (m := 4*(G+1)) (orw_val_mul_succ F c G 4 hgs)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

/-- Negative control. -/
theorem orwSeg_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (kc : Cost) (hk : kc.cliff ≠ 4*(G+1)) :
    ¬ specCostOK orwSegR orwGD F c kc := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
      ∈ orwSegR.resource := by rw [orwSeg_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF orwGD F c
      (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4*(G+1)) (orw_val_mul_succ F c G 4 hgs)] at h2
  exact hk (by exact_mod_cast h2)

theorem orwSeg_refutes_nine_at_two (F : Nat) (c : Ctx)
    (hgs : c.lookupVar "gSep" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK orwSegR orwGD F c { cliff := 9 } :=
  orwSeg_refutes_a_wrong_clifford F c 2 hgs { cliff := 9 } (by decide)

/-! #### §3b.2 `orwLowAdd` -/

theorem orwLow_resource_is_the_parse :
    orwLowR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.clifford, SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 6) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))),
         (ResKey.qubits, SExpr.add
           (SExpr.mul (SExpr.lit 2) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
           (SExpr.lit 1))] := rfl

theorem orwLow_resource_is_not_empty : orwLowR.resource ≠ [] := by
  rw [orwLow_resource_is_the_parse]; simp

theorem orwLow_cost (G F : Nat) (eenv lenv : List (String × Nat)) :
    Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+10) eenv
        (Circ.call "orwLowAdd" [GExpr.lit G] MapExpr.idM))
      = some { t := 14*(G+1), toff := 2*(G+1), cliff := 4*(G+1), rot := 0, meas := 0 } := by
  show Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+9) eenv
      (Circ.call "ccAdder" [GExpr.lit (G+1), GExpr.lit 0] MapExpr.idM)) = _
  exact ccAdder_cost (G+1) 0 F eenv lenv []

theorem orwLow_specCostOK (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    specCostOK orwLowR orwGD F c
      { t := 14*(G+1), toff := 2*(G+1), cliff := 4*(G+1), rot := 0, meas := 0 } := by
  intro key val hmem
  rw [orwLow_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(G+1)) (orw_val_mul_succ F c G 2 hgs)
  · exact toI_of_natCast_eq (m := 14*(G+1)) (orw_val_mul_succ F c G 14 hgs)
  · exact toI_of_natCast_eq (m := 4*(G+1)) (orw_val_mul_succ F c G 4 hgs)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

theorem orwLow_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (kc : Cost) (hk : kc.cliff ≠ 4*(G+1)) :
    ¬ specCostOK orwLowR orwGD F c kc := by
  intro h
  have hmem : (ResKey.clifford,
      SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
      ∈ orwLowR.resource := by rw [orwLow_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF orwGD F c
      (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4*(G+1)) (orw_val_mul_succ F c G 4 hgs)] at h2
  exact hk (by exact_mod_cast h2)

theorem orwLow_refutes_nine_at_two (F : Nat) (c : Ctx)
    (hgs : c.lookupVar "gSep" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK orwLowR orwGD F c { cliff := 9 } :=
  orwLow_refutes_a_wrong_clifford F c 2 hgs { cliff := 9 } (by decide)

/-! #### §3b.3 `orwHighAdd` — the high segment is `gSep` wide, not `gSep + 1` -/

theorem orwHigh_resource_is_the_parse :
    orwHighR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "gSep")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "gSep")),
         (ResKey.clifford, SExpr.mul (SExpr.lit 4) (SExpr.var "gSep")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.lit 6) (SExpr.var "gSep")),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "gSep"))
           (SExpr.lit 1))] := rfl

theorem orwHigh_resource_is_not_empty : orwHighR.resource ≠ [] := by
  rw [orwHigh_resource_is_the_parse]; simp

theorem orwHigh_cost (G F : Nat) (eenv lenv : List (String × Nat)) :
    Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+10) eenv
        (Circ.call "orwHighAdd" [GExpr.lit G] MapExpr.idM))
      = some { t := 14*G, toff := 2*G, cliff := 4*G, rot := 0, meas := 0 } := by
  show Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+9) eenv
      (Circ.call "ccAdder" [GExpr.lit G, GExpr.lit ((2*G)+3)] MapExpr.idM)) = _
  exact ccAdder_cost G ((2*G)+3) F eenv lenv []

theorem orwHigh_specCostOK (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    specCostOK orwHighR orwGD F c
      { t := 14*G, toff := 2*G, cliff := 4*G, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [orwHigh_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*G) (orw_val_mul F c G 2 hgs)
  · exact toI_of_natCast_eq (m := 14*G) (orw_val_mul F c G 14 hgs)
  · exact toI_of_natCast_eq (m := 4*G) (orw_val_mul F c G 4 hgs)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

theorem orwHigh_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (kc : Cost) (hk : kc.cliff ≠ 4*G) :
    ¬ specCostOK orwHighR orwGD F c kc := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.lit 4) (SExpr.var "gSep"))
      ∈ orwHighR.resource := by rw [orwHigh_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF orwGD F c
      (SExpr.mul (SExpr.lit 4) (SExpr.var "gSep"))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4*G) (orw_val_mul F c G 4 hgs)] at h2
  exact hk (by exact_mod_cast h2)

/-- And the two segment rows are genuinely different rows: at `gSep = 2` the low segment
    costs `12` Cliffords and the high one `8`, so `orwHighAdd`'s block refuses the low cost. -/
theorem orwHigh_refutes_the_low_cost (F : Nat) (c : Ctx)
    (hgs : c.lookupVar "gSep" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK orwHighR orwGD F c
        { t := 14*(2+1), toff := 2*(2+1), cliff := 4*(2+1), rot := 0, meas := 0 } :=
  orwHigh_refutes_a_wrong_clifford F c 2 hgs _ (by decide)

/-! #### §3b.4 `orwRunwayAdd2` — the binary composite -/

theorem orwAdd2_resource_is_the_parse :
    orwAdd2R.resource
      = [(ResKey.toffoli, SExpr.add
           (SExpr.mul (SExpr.lit 2) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
           (SExpr.mul (SExpr.lit 2) (SExpr.var "gSep"))),
         (ResKey.t, SExpr.add
           (SExpr.mul (SExpr.lit 14) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
           (SExpr.mul (SExpr.lit 14) (SExpr.var "gSep"))),
         (ResKey.clifford, SExpr.add
           (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
           (SExpr.mul (SExpr.lit 4) (SExpr.var "gSep"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add
           (SExpr.mul (SExpr.lit 6) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
           (SExpr.mul (SExpr.lit 6) (SExpr.var "gSep")))] := rfl

theorem orwAdd2_resource_is_not_empty : orwAdd2R.resource ≠ [] := by
  rw [orwAdd2_resource_is_the_parse]; simp

theorem orwAdd2_cost (G F : Nat) (eenv lenv : List (String × Nat)) :
    Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+11) eenv
        (Circ.call "orwRunwayAdd2" [GExpr.lit G] MapExpr.idM))
      = some { t := 14*(G+1) + 14*G, toff := 2*(G+1) + 2*G, cliff := 4*(G+1) + 4*G,
               rot := 0, meas := 0 } := by
  show (Circ.seq (FormalRV.QParam.elabAt orwG [] (F+10) eenv
            (Circ.call "orwLowAdd" [GExpr.lit G] MapExpr.idM))
          (FormalRV.QParam.elabAt orwG [] (F+10) eenv
            (Circ.call "orwHighAdd" [GExpr.lit G] MapExpr.idM))).costN? 0 lenv [] = _
  rw [cost_seq (orwLow_cost G F eenv lenv) (orwHigh_cost G F eenv lenv)]
  simp [cost_add_eq]

theorem orwAdd2_val (F : Nat) (c : Ctx) (G m : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    SExpr.evalF orwGD F c
      (SExpr.add (SExpr.mul (SExpr.lit m) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
        (SExpr.mul (SExpr.lit m) (SExpr.var "gSep")))
      = (((m*(G+1) + m*G : ℕ)) : ℂ) :=
  evalF_add_nat orwGD F c _ _ (m*(G+1)) (m*G) (orw_val_mul_succ F c G m hgs)
    (orw_val_mul F c G m hgs)

theorem orwAdd2_specCostOK (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) :
    specCostOK orwAdd2R orwGD F c
      { t := 14*(G+1) + 14*G, toff := 2*(G+1) + 2*G, cliff := 4*(G+1) + 4*G,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [orwAdd2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*(G+1) + 2*G) (orwAdd2_val F c G 2 hgs)
  · exact toI_of_natCast_eq (m := 14*(G+1) + 14*G) (orwAdd2_val F c G 14 hgs)
  · exact toI_of_natCast_eq (m := 4*(G+1) + 4*G) (orwAdd2_val F c G 4 hgs)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key

theorem orwAdd2_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (G : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (kc : Cost)
    (hk : kc.cliff ≠ 4*(G+1) + 4*G) :
    ¬ specCostOK orwAdd2R orwGD F c kc := by
  intro h
  have hmem : (ResKey.clifford, SExpr.add
      (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
      (SExpr.mul (SExpr.lit 4) (SExpr.var "gSep"))) ∈ orwAdd2R.resource := by
    rw [orwAdd2_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF orwGD F c
      (SExpr.add (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))
        (SExpr.mul (SExpr.lit 4) (SExpr.var "gSep")))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4*(G+1) + 4*G) (orwAdd2_val F c G 4 hgs)] at h2
  exact hk (by exact_mod_cast h2)

theorem orwAdd2_refutes_twenty_at_two (F : Nat) (c : Ctx)
    (hgs : c.lookupVar "gSep" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK orwAdd2R orwGD F c { cliff := 21 } :=
  orwAdd2_refutes_a_wrong_clifford F c 2 hgs { cliff := 21 } (by decide)

/-! #### §3b.5 `orwRunwayAddK` — `k` segments, the row the indexed tensor was added for

The outer loop is ascending, so it is `Grover.cost_unrollAsc_const` — the one loop rule — over a
cell that is `orwSegAdd` at trip `j`.  The cell's cost does not move with `j`: `j` only shifts
the segment's base, and `Circ.cost?` is placement-blind.  That is why the constant rule applies and
`cost_unrollAsc_sum` is not needed. -/

theorem orwAddK_resource_is_the_parse :
    orwAddKR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.var "k")
           (SExpr.mul (SExpr.lit 2) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))),
         (ResKey.t, SExpr.mul (SExpr.var "k")
           (SExpr.mul (SExpr.lit 14) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))),
         (ResKey.clifford, SExpr.mul (SExpr.var "k")
           (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1)))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.mul (SExpr.var "k")
           (SExpr.mul (SExpr.lit 6) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))))] := rfl

theorem orwAddK_resource_is_not_empty : orwAddKR.resource ≠ [] := by
  rw [orwAddK_resource_is_the_parse]; simp

theorem orwAddK_cost (G K F : Nat) (eenv lenv : List (String × Nat)) :
    Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+14) eenv
        (Circ.call "orwRunwayAddK" [GExpr.lit G, GExpr.lit K] MapExpr.idM))
      = some { t := K*(14*(G+1)), toff := K*(2*(G+1)), cliff := K*(4*(G+1)),
               rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun j => FormalRV.QParam.elabAt orwG [] (F+12) (("j", 0+j) :: eenv)
            (Circ.call "orwSegAdd" [GExpr.lit G, GExpr.var "j"] MapExpr.idM)) K).costN? 0 lenv []
        = _
  rw [cost_unrollAsc_const lenv [] 0
        ({ t := 14*(G+1), toff := 2*(G+1), cliff := 4*(G+1) } : Cost)
        (fun j => by
          show Circ.cost? lenv [] (FormalRV.QParam.elabAt orwG [] (F+12) (("j", 0+j) :: eenv)
            (Circ.call "orwSegAdd" [GExpr.lit G, GExpr.lit (0+j)] MapExpr.idM)) = _
          exact orwSeg_cost G (0+j) (F+2) (("j", 0+j) :: eenv) lenv) K]
  simp

theorem orwAddK_val (F : Nat) (c : Ctx) (G K m : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (hk : c.lookupVar "k" = ((K : ℕ) : ℂ)) :
    SExpr.evalF orwGD F c
      (SExpr.mul (SExpr.var "k")
        (SExpr.mul (SExpr.lit m) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))))
      = (((K * (m*(G+1)) : ℕ)) : ℂ) :=
  evalF_mul_nat orwGD F c _ _ K (m*(G+1)) (valN_var _ _ _ _ _ hk) (orw_val_mul_succ F c G m hgs)

theorem orwAddK_specCostOK (F : Nat) (c : Ctx) (G K : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (hk : c.lookupVar "k" = ((K : ℕ) : ℂ)) :
    specCostOK orwAddKR orwGD F c
      { t := K*(14*(G+1)), toff := K*(2*(G+1)), cliff := K*(4*(G+1)), rot := 0, meas := 0 } := by
  intro key val hmem
  rw [orwAddK_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := K*(2*(G+1))) (orwAddK_val F c G K 2 hgs hk)
  · exact toI_of_natCast_eq (m := K*(14*(G+1))) (orwAddK_val F c G K 14 hgs hk)
  · exact toI_of_natCast_eq (m := K*(4*(G+1))) (orwAddK_val F c G K 4 hgs hk)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `ops` is not a `specCostOK` key

theorem orwAddK_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (G K : Nat)
    (hgs : c.lookupVar "gSep" = ((G : ℕ) : ℂ)) (hk : c.lookupVar "k" = ((K : ℕ) : ℂ))
    (kc : Cost) (hkc : kc.cliff ≠ K*(4*(G+1))) :
    ¬ specCostOK orwAddKR orwGD F c kc := by
  intro h
  have hmem : (ResKey.clifford, SExpr.mul (SExpr.var "k")
      (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))))
      ∈ orwAddKR.resource := by rw [orwAddK_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF orwGD F c
      (SExpr.mul (SExpr.var "k")
        (SExpr.mul (SExpr.lit 4) (SExpr.add (SExpr.var "gSep") (SExpr.lit 1))))) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := K*(4*(G+1))) (orwAddK_val F c G K 4 hgs hk)] at h2
  exact hkc (by exact_mod_cast h2)

/-- And the control is inhabited, at a setting where the `k`-fold really matters: three
    segments of width `3` cost `36` Cliffords, not `12`. -/
theorem orwAddK_refutes_one_segment_at_three (F : Nat) (c : Ctx)
    (hgs : c.lookupVar "gSep" = ((2 : ℕ) : ℂ)) (hk : c.lookupVar "k" = ((3 : ℕ) : ℂ)) :
    ¬ specCostOK orwAddKR orwGD F c { cliff := 12 } :=
  orwAddK_refutes_a_wrong_clifford F c 2 3 hgs hk { cliff := 12 } (by decide)


/-! ## §4 Refusals — what this file could not close, and why

Refuted means the number in the `.prog` is wrong and the measurement says so.  Deferred means the
number is believed right and the statement shape (or a missing rail rule) blocks the proof.  The
two are not the same finding and are not mixed. -/

/-! ### §4a Refuted: the old `clifford` line of `cmaGidneyBackend` and `mrGidneyBackend`

`ControlledModAdd/ctrlmodadd.prog` and `ModAddReg/modaddreg.prog` each carry one gadget, the same
alias of `maCtrlModAddConst` with a byte-identical `resource` block.  The refuted block read

    toffoli: 10 * (bits + 1)     t: 70 * (bits + 1)     clifford: (40 * (bits + 1)) + 3

`Circ.cost?` on the elaborated parse (`bits`, `N`, `cst`, `ctl`, `flag`) gives:

    bits=3 N=5  cst=3   →  toff  42   t 294   cliff 155      declared  40 / 280 / 163
    bits=4 N=7  cst=3   →  toff  52   t 364   cliff 199      declared  50 / 350 / 203
    bits=5 N=13 cst=5   →  toff  62   t 434   cliff 243      declared  60 / 420 / 243
    bits=6 N=63 cst=31  →  toff  72   t 504   cliff 293      declared  70 / 490 / 283
    bits=6 N=32 cst=1   →  toff  72   t 504   cliff 275      declared  70 / 490 / 283
    bits=7 N=21 cst=11  →  toff  82   t 574   cliff 333      declared  80 / 560 / 323

The Toffoli count is `10*bits + 12`, not `10*(bits+1)`: short by two, one Gidney and pair, at every
width, and `t` is `7 ×` that.  The Clifford count depends on the popcounts of `N` and `cst` through
`maPrepMasked` and the constant-prep layers, so at `bits = 6` the same expression would have to
equal both `293` and `275`; no expression in `bits` alone can do that.

Both aliases now carry the callee's cell `ctrlCliff(bits + 1, N, cst)`, as their own margins
require (the alias carries the callee's contract verbatim).  `ctrlCliff` is the exact sum of five
`addCliff`s plus the flag `CX`, and `addCliff(n,c) = (8n - 6) + 2·popc(n,c)` is popcount-sensitive,
so it reproduces all six points above.  The fix changes four keys, and the `clifford`/`ops` half
cannot be made by editing a numeral.

The column and its regression controls are in `Corpus/CorpusArithResourceModAddChain.lean` §9:
`cma_specCostOK` / `mr_specCostOK`, and `cma_refutes_the_old_clifford_at_six_A` / `_B`, which refuse
the old `283` at `N=63, cst=31` (truth `293`, an undercount) and at `N=32, cst=1` (truth `275`, an
overcount).  This section keeps the two measurements, which the spec edit did not change, and a pin
that the repaired cell is a popcount-sensitive `define` call. -/

prog_env cmaG from "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog"
qparmspec_defs cmaGD from "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog"
qparmspec_def cmaR from "FormalRV/Arithmetic/ControlledModAdd/ctrlmodadd.prog"
  for "cmaGidneyBackend"

/-- the corrected parse.  This pin is what went red when the `.prog` was repaired, and that is
    the pin working: a `resource` edit must break a `rfl` here. -/
theorem cma_resource_is_the_parse :
    cmaR.resource
      = [(ResKey.toffoli, SExpr.add
           (SExpr.mul (SExpr.lit 10) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
           (SExpr.lit 2)),
         (ResKey.t, SExpr.add
           (SExpr.mul (SExpr.lit 70) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
           (SExpr.lit 14)),
         (ResKey.clifford, SExpr.app "ctrlCliff"
           [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "ctrlOps"
           [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
            SExpr.var "cst"])] := rfl

/-- **The repair is of the right kind, as a parse.**  The `clifford` cell is an `.app` of a
    `define` taking `N` and `cst` — not a closed form in `bits`.  A future edit that "simplifies"
    it back to an arithmetic expression in `bits` alone breaks this `rfl`, which is precisely the
    regression §4a exists to prevent. -/
theorem cma_clifford_is_a_popcount_sensitive_define :
    ((cmaR.resource.find? (fun p => p.1 == ResKey.clifford)).map (fun p =>
      match p.2 with
      | SExpr.app nm args => (nm, args.length)
      | _                 => ("NOT-AN-APP", 0)))
      = some ("ctrlCliff", 3) := rfl

/-- the two measurements, as `rfl` — the same width, two different moduli, two different
    Clifford counts.  Unchanged by the repair: only the `spec` was edited, never the body. -/
theorem cma_measured_at_six_A :
    Circ.cost? [] [] (FormalRV.QParam.elabAt cmaG [] 40 []
        (Circ.call "cmaGidneyBackend"
          [GExpr.lit 6, GExpr.lit 63, GExpr.lit 31, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
      = some { t := 504, toff := 72, cliff := 293, rot := 0, meas := 0 } := rfl

theorem cma_measured_at_six_B :
    Circ.cost? [] [] (FormalRV.QParam.elabAt cmaG [] 40 []
        (Circ.call "cmaGidneyBackend"
          [GExpr.lit 6, GExpr.lit 32, GExpr.lit 1, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
      = some { t := 504, toff := 72, cliff := 275, rot := 0, meas := 0 } := rfl

/-- **The finding, still machine-checked and now independent of the block's text.**  Two
    `Cost`s that the same gadget really realises at the same `bits` differ in `clifford`.  Any
    `resource` cell that reads only `bits` takes one value in a given `Ctx`, so no such cell can
    accept both — which is why the repair had to introduce `N` and `cst`, and why re-deriving a
    closed form in `bits` can never work.  Stated over the measurements, so it survives every
    future edit of the block. -/
theorem cma_clifford_cannot_be_a_function_of_bits_alone :
    (293 : Nat) ≠ 275
      ∧ Circ.cost? [] [] (FormalRV.QParam.elabAt cmaG [] 40 []
          (Circ.call "cmaGidneyBackend"
            [GExpr.lit 6, GExpr.lit 63, GExpr.lit 31, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
          = some { t := 504, toff := 72, cliff := 293, rot := 0, meas := 0 }
      ∧ Circ.cost? [] [] (FormalRV.QParam.elabAt cmaG [] 40 []
          (Circ.call "cmaGidneyBackend"
            [GExpr.lit 6, GExpr.lit 32, GExpr.lit 1, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
          = some { t := 504, toff := 72, cliff := 275, rot := 0, meas := 0 } :=
  ⟨by decide, cma_measured_at_six_A, cma_measured_at_six_B⟩

prog_env mrG from "FormalRV/Arithmetic/ModAddReg/modaddreg.prog"
qparmspec_defs mrGD from "FormalRV/Arithmetic/ModAddReg/modaddreg.prog"
qparmspec_def mrR from "FormalRV/Arithmetic/ModAddReg/modaddreg.prog" for "mrGidneyBackend"

theorem mr_resource_is_the_parse :
    mrR.resource
      = [(ResKey.toffoli, SExpr.add
           (SExpr.mul (SExpr.lit 10) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
           (SExpr.lit 2)),
         (ResKey.t, SExpr.add
           (SExpr.mul (SExpr.lit 70) (SExpr.add (SExpr.var "bits") (SExpr.lit 1)))
           (SExpr.lit 14)),
         (ResKey.clifford, SExpr.app "ctrlCliff"
           [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N", SExpr.var "cst"]),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.app "ctrlOps"
           [SExpr.add (SExpr.var "bits") (SExpr.lit 1), SExpr.var "N",
            SExpr.var "cst"])] := rfl

theorem mr_clifford_is_a_popcount_sensitive_define :
    ((mrR.resource.find? (fun p => p.1 == ResKey.clifford)).map (fun p =>
      match p.2 with
      | SExpr.app nm args => (nm, args.length)
      | _                 => ("NOT-AN-APP", 0)))
      = some ("ctrlCliff", 3) := rfl

theorem mr_measured_at_six_A :
    Circ.cost? [] [] (FormalRV.QParam.elabAt mrG [] 40 []
        (Circ.call "mrGidneyBackend"
          [GExpr.lit 6, GExpr.lit 63, GExpr.lit 31, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
      = some { t := 504, toff := 72, cliff := 293, rot := 0, meas := 0 } := rfl

theorem mr_measured_at_six_B :
    Circ.cost? [] [] (FormalRV.QParam.elabAt mrG [] 40 []
        (Circ.call "mrGidneyBackend"
          [GExpr.lit 6, GExpr.lit 32, GExpr.lit 1, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
      = some { t := 504, toff := 72, cliff := 275, rot := 0, meas := 0 } := rfl

/-- the same finding for the `ModAddReg` alias — it is a distinct `.prog` row, so it owes its own
    evidence rather than a cross-reference. -/
theorem mr_clifford_cannot_be_a_function_of_bits_alone :
    (293 : Nat) ≠ 275
      ∧ Circ.cost? [] [] (FormalRV.QParam.elabAt mrG [] 40 []
          (Circ.call "mrGidneyBackend"
            [GExpr.lit 6, GExpr.lit 63, GExpr.lit 31, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
          = some { t := 504, toff := 72, cliff := 293, rot := 0, meas := 0 }
      ∧ Circ.cost? [] [] (FormalRV.QParam.elabAt mrG [] 40 []
          (Circ.call "mrGidneyBackend"
            [GExpr.lit 6, GExpr.lit 32, GExpr.lit 1, GExpr.lit 30, GExpr.lit 31] MapExpr.idM))
          = some { t := 504, toff := 72, cliff := 275, rot := 0, meas := 0 } :=
  ⟨by decide, mr_measured_at_six_A, mr_measured_at_six_B⟩

/-! ### §4b Rows not closed here

* `ModularAdder/gidney_modadd.prog`: the seven `gidAdder`-based rows are closed in
  `CorpusArithResourceModAddChain`, and `maModMultConst` / `maModMultInPlace` in
  `CorpusArithResourceModMultFold`.
* `UnaryLookup/unarylookup.prog`, `Windowed/windowed.prog`, `BabbushQROM/babbushqrom.prog`:
  `CorpusArithResourceUnaryLookup`, `CorpusArithResourceUnaryLookupIter`,
  `CorpusArithResourceGrayWalk`, `CorpusArithResourceWindowed` and
  `CorpusArithResourceBabbushQROM`.
* `Adder/transport.prog`'s `adGidneyAt`: `CorpusArithResourceTransport`.  Its body is
  `gidAdder(bits) @ shift(base)`, whose `MapExpr.isId` is `false`, so `elabAt` takes the placed-call
  branch rather than the `idM` branch the other cost lemmas are stated on.
* `ModMult/modmult.prog`'s `mmStep`, `mmConstGate` and `mmInPlace`:
  `CorpusArithResourceModMultStep`.
* `Phaseup/phaseup.prog` and `MeasuredSqrtUnlookup/measuredsqrt.prog`: these gadgets call
  themselves and contain no loop constructor; `CostSelfRec` gives the self-recursion rule, and
  `CorpusArithResourcePhaseup` and `CorpusArithResourceMeasSqrt` price them.
* `ModExp/modexp.prog`'s `mxModMultShor` and `mxModMultFamily` are not priced in Lean.
* `mmQubitSwap`'s state column is not proved: §1 closes only its `resource` block, and the
  `max(x, y) + 1` header blocks `specTriple`, because `ctxOf` reads `qWidth` and `SExpr.max` at
  symbolic `x`, `y` has no closed value.  The statement shape that avoids this quantifies the width
  `W` with `max(x,y)+1 = W` as a hypothesis. -/


/-! ## §5 The gate -/

#print axioms popc_value_gen
#print axioms mmSwap_specCostOK
#print axioms mmAcc_specCostOK
#print axioms pplCW_specCostOK
#print axioms pplWF_specCostOK
#print axioms orwSeg_specCostOK
#print axioms orwLow_specCostOK
#print axioms orwHigh_specCostOK
#print axioms orwAdd2_specCostOK
#print axioms orwAddK_specCostOK
#print axioms mmSwap_refutes_a_wrong_clifford
#print axioms mmAcc_refutes_a_wrong_clifford
#print axioms pplCW_refutes_a_wrong_clifford
#print axioms pplWF_refutes_a_wrong_clifford
#print axioms orwSeg_refutes_a_wrong_clifford
#print axioms orwLow_refutes_a_wrong_clifford
#print axioms orwHigh_refutes_a_wrong_clifford
#print axioms orwAdd2_refutes_a_wrong_clifford
#print axioms orwAddK_refutes_a_wrong_clifford
#print axioms cma_clifford_cannot_be_a_function_of_bits_alone
#print axioms cma_clifford_is_a_popcount_sensitive_define
#print axioms mr_clifford_cannot_be_a_function_of_bits_alone
#print axioms mr_clifford_is_a_popcount_sensitive_define

end FormalRV.QParamSpec.CorpusArithResourceSmall
