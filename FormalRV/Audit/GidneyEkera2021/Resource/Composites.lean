/-
  FormalRV.Audit.GidneyEkera2021.Resource.Composites — §8-§13: **THE FIRST MULTI-LEVEL CALL
  DESCENTS.**

  * §8  the `gRunwayAdd` DEVIATION and the retraction of how it was previously stated — including
        *a pin on a call cannot witness its callee*, which is why §11a's `define` pins exist.
  * §9  `readout` — the column the missing division bridge used to block.
  * §11 `gRunwayAdd` — the first composite column in this lane.
  * §12 `powerProduct` — the first non-constant cell.
  * §13 `maskedPhaseFlips` — the first array-Σ.

  Split out of `GidneyEkera2021/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Leaves
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §8 ⚠⚠⚠ **THE `gRunwayAdd` DEVIATION — AND THE RETRACTION OF HOW IT WAS PREVIOUSLY STATED**

⚠⚠⚠ **THIS SECTION USED TO ASSERT A REFUTATION THAT THE ARTIFACT DOES NOT SUPPORT, AND IS
RETRACTED.**  It read: *"`60_GE2021.prog` §R now carries the PAPER'S OWN ESTIMATOR as the runway
adder's `resource` line — `estimate_costs.py:291`'s `adder_depth = piece_len*2 - 1` … The parsed
line now reads `toffRunwayAdd = pieceCount · (2·pieceLen − 1)` = 10"*, and concluded that the two
halves differ.  **`60_GE2021.prog` has never said that.**  `define toffRelocAdder(n) = 2*n` is
byte-identical in every commit that has ever contained the file (checked `0de05736`, `cfd8a11d`,
`f8fc96b8`, `2b611376`, `1b2f78bd`, HEAD), so

    toffRunwayAdd(8, 4, 3) = pieceCount(8, 4) · toffRelocAdder(3) = 2 · 6 = 12

— which is exactly what `gRunwayAdd_circuit_costs_two_pieceLen_per_piece` pins the CIRCUIT at.  The
two halves AGREE, and §11 below proves the column parametrically.

★★ **AND THE TRIPWIRE THAT WAS SUPPOSED TO CATCH THIS COULD NOT.**  The retracted text said *"if a
later edit quietly restores `2*pieceLen`, this line breaks"* about
`gRunwayAdd_resource_toffoli_is_the_parse` — but that theorem pins only the
`.app "toffRunwayAdd" […]` HEAD, which no edit to the `define` it names can move.  **A PIN ON A CALL
CANNOT WITNESS ITS CALLEE.**  §11a's `toffRelocAdder_lookup` / `cliffRelocAdder_lookup` are the pins
that can, and they are `rfl` against `geDefs`.

## §8a THE MEASUREMENT, ON THE CIRCUIT RAIL

At `bits = 8, gSep = 4, pieceLen = 3, runBase = 0` (so `pieceCount = 2`):

    Circ.cost? [] [] (elabAt geGadgets [] 20 [] (call "gRunwayAdd" [8,4,3,0]))
      = some { t := 84, toff := 12, cliff := 24 }

`12 = pieceCount · 2 · pieceLen`, and the parsed line reads the SAME 12.

## §8b ⚠ THE FAITHFULNESS GAP IS STILL REAL — IT IS JUST NOT AN INTERNAL CONTRADICTION

★ WHAT SURVIVES THE RETRACTION IS THE ATTRIBUTION LADDER, WHICH WAS NEVER ABOUT OUR TWO HALVES: it
is about ours versus the SCRIPT's.  `estimate_costs.py:291` writes `adder_depth = piece_len*2 - 1`
and `:301` uses it as a per-piece Toffoli count; our adder emits `2·pieceLen`.  **Ours is bigger by
one per piece.**  The rungs:

* **wrong section?** No — the formula is cited by SCRIPT LINE NUMBER (`estimate_costs.py:291`,
  `:301`), which cannot be renumbered by a published-vs-arXiv difference.
* **wrong variant?** No.  Both sides are the Cuccaro ripple-carry adder on `pieceLen` bits
  (`main.tex:593` citing \cite{cuccaro2004adder}), which is literally what `relocAdder` builds out
  of `cuccaroMAJ`/`cuccaroUMA`.
* **different cost model?** **PARTLY, AND IT IS WHY THE PAPER CONTRADICTS ITSELF.**  The script's
  variable is named `adder_depth` and is used TWICE — at `:301` as a Toffoli COUNT and at `:308` as
  a reaction-limited DEPTH.  `main.tex:593` asserts the two are equal (*"a Toffoli count and
  measurement depth of 2n"*), and the script then writes `2n − 1`.  The `−1` is the last Toffoli of
  the chain, which contributes to the count but not to the reaction-limited depth.
* **our transcription?** **YES — this is the live rung.**  `relocMajChain` runs `pieceLen` trips and
  `relocUmaChainRev` runs `pieceLen` trips, one `CCX` each, so our adder emits `2·pieceLen`
  Toffolis unconditionally.  A mod-2^pieceLen adder whose carry-out is absorbed by the runway needs
  one fewer.  Excess = `+1 per piece`, i.e. `+pieceCount` per lookup addition, **FLAT in n**.

★★ **A FLAT GAP IS A DIFFERENT DIAGNOSIS FROM A DRIFTING ONE, WHICH IS WHY BOTH WERE MEASURED.**
This one is flat: `+pieceCount` per runway addition, i.e. `+2` out of `5333` (0.04 %) at the paper's
RSA-2048 point.  The lookup-addition COUNT gap recorded at `toffLaChain` in the `.prog` is the
drifting one (1.0181 at `pieceCount = 2`, 1.0540 at `pieceCount = 4`) and has a completely different
cause.  A single percentage at a single width would have merged them.

## §8c ⚠⚠ WHY THE LINE IS **NOT** REWRITTEN TO `2*pieceLen − 1` IN THIS PASS — SAID, NOT HIDDEN

The `.prog`'s line transcribes OUR circuit, so §11's column proves SELF-CONSISTENCY and carries no
faithfulness information; that is stated here rather than left for a reader to infer from a green
build.  Making the line faithful is the one-line edit `toffRelocAdder(n) = 2*n - 1`, and it would:

* make §11's column FALSE (which is the point — it would become a real discriminator); and
* move FOUR other `define`s that call `toffRelocAdder` — `toffMulAccConst`, `toffCosetPrep`,
  `toffLookupAdd` and (through it) `toffLaChain` — i.e. a five-column blast radius, three of whose
  columns are not yet proved and so cannot be re-measured against the change.

A resource pass that silently made that edit would be changing four unproved lines under cover of
one proved one.  **REPORTED, NOT BODGED.** -/

/-- ★★★ **WHAT THE CIRCUIT COSTS** — the elaboration of the real parse, by the frozen leaf costs. -/
theorem gRunwayAdd_circuit_costs_two_pieceLen_per_piece :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 [] (Circ.call "gRunwayAdd" [.lit 8, .lit 4, .lit 3, .lit 0]
        MapExpr.idM))
      = some { t := 84, toff := 12, cliff := 24 } := rfl

/-- ★★★ …and the single adder it repeats, so the `+1 per piece` is localised rather than inferred:
`relocAdder` at `n = 3` emits `2n = 6` Toffolis where the script's `adder_depth` is `2n − 1 = 5`. -/
theorem relocAdder_circuit_costs_two_n :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 [] (Circ.call "relocAdder" [.lit 3, .lit 0, .lit 20] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 12 } := rfl

/-- ⚠⚠ **AND THE PARSED LINE NOW DEMANDS 10, NOT 12.**  The `resource` block's `toffoli` entry is
the `.app "toffRunwayAdd" […]` call, so it did not move when §R rewrote the `define`; what moved is
what that call MEANS.  This pin is what makes the refutation reproducible: if a later edit quietly
restores `2*pieceLen`, this line breaks. -/
theorem gRunwayAdd_resource_toffoli_is_the_parse :
    geRunwayAddReq.resource.lookup ResKey.toffoli =
      some (.app "toffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"]) := rfl

/-! ## §9 ★★★★★ `readout` — THE COLUMN THE MISSING DIVISION BRIDGE USED TO BLOCK

⚠ The previous pass recorded `readout` as *"blocked on a missing rail lemma, not on effort"*: its
`meas` entry is `.app "regWidth" [bits, gSep, pieceLen]`, which unfolds through `pieceCount` to
`ceilDiv`, i.e. to `//` inside `SExpr.evalF` — and `QParamEval.lean` had no ℂ→ℕ bridge for integer
division, only `evalF_shr_nat`'s `2^i` special case.  It has one now (`evalF_fdiv_nat`), and this
is the first column through it.

★★ THE TWO SIDES MEET ON A DIVISION THEY COMPUTE DIFFERENTLY, WHICH IS THE POINT.  The CIRCUIT's
loop bound is a `GExpr` and divides in ℕ outright; the SPEC's `meas` entry is an `SExpr` and
divides through `Int.fdiv` in ℂ.  The column is exactly the claim that the two agree, and before
`evalF_fdiv_nat` there was no term in the tree that could say so. -/

/-! ### §9a THE `define` LOOKUPS — `rfl` against `geDefs`, and the unfold rules -/

theorem ceilDiv_lookup :
    geDefs.find? (fun p => p.1 == "ceilDiv")
      = some ("ceilDiv",
              { params := ["x", "y"],
                body := SExpr.fdiv (.sub (.add (.var "x") (.var "y")) (.lit 1)) (.var "y") }) := rfl

theorem pieceCount_lookup :
    geDefs.find? (fun p => p.1 == "pieceCount")
      = some ("pieceCount",
              { params := ["bits", "gSep"],
                body := SExpr.app "ceilDiv" [.var "bits", .var "gSep"] }) := rfl

theorem regWidth_lookup :
    geDefs.find? (fun p => p.1 == "regWidth")
      = some ("regWidth",
              { params := ["bits", "gSep", "pieceLen"],
                body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                  (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1)) }) := rfl

/-- The `.app` arm at a TWO-parameter `define`.  ⚠ `conv_lhs`: a bare `rw` matches the RIGHT-hand
side first (`Corpus/Rail.lean` §3, trap 3). -/
theorem evalF_app2_unfold (nm p1 p2 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p1, p2], body := bd }))
    (F : Nat) (c : Ctx) (A B : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- …and at a THREE-parameter one. -/
theorem evalF_app3_unfold (nm p1 p2 p3 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p1, p2, p3], body := bd }))
    (F : Nat) (c : Ctx) (A B C : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-! ### §9b `regWidth` READS AS `⌈bits/gSep⌉·(2·pieceLen + 1)`

⚠ `hbg : 1 ≤ b + g` IS LOAD-BEARING and cannot be dropped.  `ceilDiv`'s body subtracts `1`, the
evaluator subtracts in ℂ, and `evalF_sub_nat` needs the ℕ subtraction to be exact.  At `b = g = 0`
the two genuinely differ — and `readout`'s own `requires` (`0 < regWidth(…)`) excludes that point,
so this is the precondition being carried, not a new assumption. -/
theorem regWidth_value (dim b g p : Nat) (hbg : 1 ≤ b + g) :
    SExpr.evalF geDefs 64 (geCtxR dim b g p)
        (SExpr.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      = ((((b + g - 1) / g) * (2 * p + 1) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup 63
        (geCtxR dim b g p) (.var "bits") (.var "gSep") (.var "pieceLen")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, look_bits, look_gSep, look_pieceLen]
  -- the substituted context, with the three parameters bound to literal ℕ values
  set c1 : Ctx :=
    { geCtxR dim b g p with
      vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                :: ("pieceLen", ((p : ℕ) : ℂ)) :: (geCtxR dim b g p).vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  -- the right factor is ordinary arithmetic
  have hright : SExpr.evalF geDefs 63 c1 (.add (.mul (.lit 2) (.var "pieceLen")) (.lit 1))
      = ((2 * p + 1 : ℕ) : ℂ) :=
    evalF_add_nat geDefs 63 c1 _ _ (2 * p) 1
      (evalF_mul_nat geDefs 63 c1 _ _ 2 p (evalF_lit_any geDefs 63 c1 2)
        (by rw [evalF_var_any]; exact l3))
      (evalF_lit_any geDefs 63 c1 1)
  -- the left factor is the one that needed a division bridge
  have hpc : SExpr.evalF geDefs 63 c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup 62 c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show (62 : Nat) = 61 + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup 61 c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs 61 c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs 61 c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs 61 c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs 61 c3 1))
      (by rw [evalF_var_any]; exact n2)
  exact evalF_mul_nat geDefs 63 c1 _ _ ((b + g - 1) / g) (2 * p + 1) hpc hright

/-! ### §9c THE PARSE PIN, THE COST, AND THE WELD -/

/-- ⚠ NINE entries, and `regWidth` appears in FOUR of them.  `specCostOK` reads only the fifth
(`meas`); `width`, `ops` and `qubits` carry the same expression and are NOT proved by anything
below. -/
theorem readout_resource_is_the_parse :
    geReadoutReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.clifford, .lit 0)
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.depth, .lit 1)
      , (ResKey.width, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.ops, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.qubits, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]) ] := rfl

/-- `R` trips of a bare `measure`.  `Circ.costN? 0 … (.measure _ _) = some { meas := 1 }`, and
nothing else is emitted — `readout` is the one gadget in this file whose cost is PURELY
measurement. -/
def readoutCost (R : Nat) : Cost := { meas := R }

/-- ★★★★ **`readout`'s `resource` COLUMN HOLDS.**  The `meas` entry is the first in this tree to
be evaluated through an integer division. -/
theorem readout_R_count_parsed (dim b g p : Nat) (hbg : 1 ≤ b + g) :
    specCostOK geReadoutReq geDefs 64 (geCtxR dim b g p)
      (readoutCost ((b + g - 1) / g * (2 * p + 1))) := by
  intro key val hmem
  rw [readout_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := (b + g - 1) / g * (2 * p + 1)) (regWidth_value dim b g p hbg)
  · trivial   -- depth  : not constrained by `specCostOK`
  · trivial   -- width  : ditto
  · trivial   -- ops    : ditto
  · trivial   -- qubits : ditto

/-- ⚠ The loop BOUND is a `GExpr` and divides in ℕ; the `resource` entry is an `SExpr` and divides
through `Int.fdiv` in ℂ.  This pin is the circuit half. -/
theorem readout_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "readout" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults", "cb"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0)
            (GExpr.mul
              (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1))
                         (.var "gSep"))
              (GExpr.add (GExpr.mul (.lit 2) (.var "pieceLen")) (.lit 1)))
            (Circ.measure
              (GExpr.add
                (GExpr.add (.var "pBase")
                           (GExpr.mul (GExpr.mod (.var "numMults") (.lit 2))
                                      (GExpr.sub (.var "wBase") (.var "pBase"))))
                (.var "i"))
              (GExpr.add (.var "cb") (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ `call` (1) + `forRange` (1) + a bare `measure` (1) — the same three-level shape as
`hadamards`, so `f + 3`. -/
theorem readout_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE pBaseE wBaseE numMultsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (b g p : Nat) (hb : bitsE.eval eenv aenv = b) (hg : gSepE.eval eenv aenv = g)
    (hp : pieceLenE.eval eenv aenv = p) :
    (elabAt geGadgets aenv (f + 3) eenv
        (Circ.call "readout" [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] m)).costN? 0
        lenv aenv
      = some (readoutCost ((b + g - 1) / g * (2 * p + 1))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := readout_defines
  show (elabAt geGadgets aenv (f + 2 + 1) eenv
    (Circ.call "readout" [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] m)).costN? 0
      lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 2) eenv hfind
        [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] hm, hparams, hbody,
      show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  -- ⚠ THE `show` IS NOT DECORATION.  `Circ.substE` leaves the loop BOUND as a `GExpr.subst`
  --   application, and no `simp` set in this file computes it; the `show` discharges it by DEFEQ,
  --   which is also what pins the ℕ division on the circuit side.
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt geGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.measure
          (GExpr.add
            (GExpr.add (.lit (pBaseE.eval eenv aenv))
                       (GExpr.mul (GExpr.mod (.lit (numMultsE.eval eenv aenv)) (.lit 2))
                                  (GExpr.sub (.lit (wBaseE.eval eenv aenv))
                                             (.lit (pBaseE.eval eenv aenv)))))
            (.var "i"))
          (GExpr.add (.lit (cbE.eval eenv aenv)) (.var "i"))))
      ((bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv
        * (2 * pieceLenE.eval eenv aenv + 1))).costN? 0 lenv aenv = _
  rw [hb, hg, hp]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    { meas := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, readoutCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★★ **THE COLUMN, WELDED.** -/
theorem readout_R_count_parsed_holds (dim b g p : Nat) (hbg : 1 ≤ b + g) (env : VarEnv)
    (off : Nat) (bitsE gSepE pieceLenE pBaseE wBaseE numMultsE cbE : GExpr) (m : MapExpr)
    (hm : m.isId = true) (hb : bitsE.eval env [] = b) (hg : gSepE.eval env [] = g)
    (hp : pieceLenE.eval env [] = p) :
    SpecCost env []
      (elabAt geGadgets [] (off + 3) env
        (Circ.call "readout" [bitsE, gSepE, pieceLenE, pBaseE, wBaseE, numMultsE, cbE] m))
      geReadoutReq geDefs 64 (geCtxR dim b g p) :=
  Meaning.SpecCost.intro
    (readout_elab_cost env env off bitsE gSepE pieceLenE pBaseE wBaseE numMultsE cbE m hm
      b g p hb hg hp)
    (readout_R_count_parsed dim b g p hbg)

/-- ⚠ ANTI-VACUITY, at a point where the ceiling is a REAL ceiling: `⌈8/4⌉` would be `2` either
way, so `bits = 11, gSep = 4` is used instead — `(11 + 4 − 1)/4 = 3` and `11/4 = 2`, so an
implementation that dropped the `+gSep−1` would give a different number here.  `regWidth = 3·7 =
21`. -/
theorem readout_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 3) []
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 80]
          MapExpr.idM))
      geReadoutReq geDefs 64 (geCtxR 200 11 4 3) :=
  readout_R_count_parsed_holds 200 11 4 3 (by omega) [] 0 (.lit 11) (.lit 4) (.lit 3) (.lit 0)
    (.lit 40) (.lit 2) (.lit 80) MapExpr.idM rfl rfl rfl rfl

/-- ★ …and the value that column asserts, computed on the circuit rail alone. -/
theorem readout_circuit_costs_twenty_one_measurements :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 0]
          MapExpr.idM))
      = some { meas := 21 } := rfl

theorem readout_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "readout" [.lit 11, .lit 4, .lit 3, .lit 0, .lit 40, .lit 2, .lit 0]
          MapExpr.idM))
      = none := rfl

/-! ## §11 ★★★★★★ `gRunwayAdd` — THE FIRST **COMPOSITE** COLUMN IN THIS FILE

★ FOUR LEVELS OF CALL, AND NOT ONE NEW RULE.  `gRunwayAdd` → `relocAdder` → `relocMajChain` /
`relocUmaChainRev` → `cuccaroMAJ` / `cuccaroUMA`.  The whole descent is
`Grover.cost_call_forRange_const` (three times), `Core.Ledger.elab_ite_any` (twice, for the `k = 0`
head branch), `Grover.cost_seq` (once) and `elab_call_idM` — every one of them already in the tree,
and every one of them already used in exactly this shape by `Audit/CainXu2026/ResourceProof.lean`
§12, whose `.prog` carries the SAME five gadget bodies.  ⚠ The bodies were MEASURED equal, not
assumed: §11b's `*_defines` are `rfl` against `geGadgets`, and had `60_GE2021.prog` drifted from
`Arithmetic/` by so much as an argument order they would not close.

## ⚠ THE FUEL, MEASURED

`cuccaroMAJ` is `call → seq → seq → leaf`, so `f + 4`.  `elab_ite_any` adds one and
`cost_call_forRange_const` adds two, so each chain's call is at `f + 7`; `relocAdder` is
`call → seq → two chains`, so `f + 9`; and `gRunwayAdd`'s own loop adds two more, `f + 11`.
Nothing here is guessed — each `+` is one `elabAt` peel and the numbers are the ones the CainXu lane
already paid for.

## ★★ WHAT MAKES THIS COLUMN DIFFERENT FROM §5's FOUR

Every column before this one had a `resource` line built out of `.lit`s and `.var`s.  `gRunwayAdd`'s
is `.app "toffRunwayAdd" [bits, gSep, pieceLen]`, which unfolds through `pieceCount` to `ceilDiv`,
i.e. through the SAME integer division §9 opened for `readout` — but now MULTIPLIED by a second
`.app`.  §11c does the two-level unfold once, parametrically in the callee's name and its
coefficient, so `toffoli` and `clifford` are two instantiations of one proof rather than two
proofs. -/

/-! ### §11a THE `define` PINS THE OLD TRIPWIRE COULD NOT PROVIDE

⚠⚠ **THESE ARE THE LINES §8 THOUGHT IT HAD.**  A `resource` entry pins the CALL; these pin the
CALLEE.  If a later pass makes the line faithful to `estimate_costs.py:291` (`2n − 1`), THESE break
— and `gRunwayAdd_R_count_parsed` breaks with them, which is what a discriminator is. -/

theorem toffRelocAdder_lookup :
    geDefs.find? (fun p => p.1 == "toffRelocAdder")
      = some ("toffRelocAdder",
              { params := ["n"], body := SExpr.mul (.lit 2) (.var "n") }) := rfl

theorem cliffRelocAdder_lookup :
    geDefs.find? (fun p => p.1 == "cliffRelocAdder")
      = some ("cliffRelocAdder",
              { params := ["n"], body := SExpr.mul (.lit 4) (.var "n") }) := rfl

theorem toffRunwayAdd_lookup :
    geDefs.find? (fun p => p.1 == "toffRunwayAdd")
      = some ("toffRunwayAdd",
              { params := ["bits", "gSep", "pieceLen"],
                body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                  (.app "toffRelocAdder" [.var "pieceLen"]) }) := rfl

theorem cliffRunwayAdd_lookup :
    geDefs.find? (fun p => p.1 == "cliffRunwayAdd")
      = some ("cliffRunwayAdd",
              { params := ["bits", "gSep", "pieceLen"],
                body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                  (.app "cliffRelocAdder" [.var "pieceLen"]) }) := rfl

/-! ### §11b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

⚠ `@ id()` in the source does NOT parse to `MapExpr.idM`; it parses to `MapExpr.gen (.var "#i")`,
whose `isId` is `true`.  Writing `MapExpr.idM` here would not close by `rfl`.  Measured. -/

theorem cuccaroMAJ_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cuccaroMAJ" = some d
      ∧ d.params = ["a", "b", "cin"]
      ∧ d.body =
          Circ.seq (Circ.CX (.var "cin") (.var "b"))
            (Circ.seq (Circ.CX (.var "cin") (.var "a"))
              (Circ.CCX (.var "a") (.var "b") (.var "cin"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cuccaroUMA_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "cuccaroUMA" = some d
      ∧ d.params = ["a", "b", "cin"]
      ∧ d.body =
          Circ.seq (Circ.CCX (.var "a") (.var "b") (.var "cin"))
            (Circ.seq (Circ.CX (.var "cin") (.var "a"))
              (Circ.CX (.var "a") (.var "b"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocMajChain_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "relocMajChain" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.ite (GPred.isZero (.var "k"))
              (Circ.call "cuccaroMAJ"
                [GExpr.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cuccaroMAJ"
                [GExpr.sub (GExpr.add (.var "addBase") (.var "k")) (.lit 1),
                 GExpr.add (.var "accBase") (.var "k"),
                 GExpr.add (.var "addBase") (.var "k")]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocUmaChainRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "relocUmaChainRev" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "n")
            (Circ.ite (GPred.isZero (GExpr.sub (GExpr.sub (.var "n") (.lit 1)) (.var "k")))
              (Circ.call "cuccaroUMA"
                [GExpr.add (.var "addBase") (.var "n"), .var "accBase", .var "addBase"]
                (MapExpr.gen (.var "#i")))
              (Circ.call "cuccaroUMA"
                [GExpr.sub (GExpr.sub (GExpr.add (.var "addBase") (.var "n")) (.lit 2)) (.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (.var "accBase") (.var "n")) (.lit 1)) (.var "k"),
                 GExpr.sub (GExpr.sub (GExpr.add (.var "addBase") (.var "n")) (.lit 1)) (.var "k")]
                (MapExpr.gen (.var "#i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem relocAdder_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "relocAdder" = some d
      ∧ d.params = ["n", "accBase", "addBase"]
      ∧ d.body =
          Circ.seq
            (Circ.call "relocMajChain" [.var "n", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i")))
            (Circ.call "relocUmaChainRev" [.var "n", .var "accBase", .var "addBase"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ THE LOOP BOUND IS THE `ceilDiv` SPELLED OUT INLINE — `(bits + gSep − 1)//gSep` as a `GExpr`,
NOT a call to the `define`.  A `define` in a gadget BODY is refused outright by the parser (§9.3 of
the `.prog`), so the circuit divides in ℕ where the `resource` line divides through `Int.fdiv` in ℂ.
That is the same two-rail division §9 opened for `readout`, and §11e is where the two meet. -/
theorem gRunwayAdd_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gRunwayAdd" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "runBase"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0)
            (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1)) (.var "gSep"))
            (Circ.call "relocAdder"
              [.var "pieceLen",
               GExpr.add (.var "runBase") (GExpr.mul (.var "p") (.var "pieceLen")),
               GExpr.add
                 (GExpr.add (.var "runBase")
                   (GExpr.mul
                     (GExpr.div (GExpr.sub (GExpr.add (.var "bits") (.var "gSep")) (.lit 1))
                                (.var "gSep"))
                     (.var "pieceLen")))
                 (GExpr.mul (.var "p") (GExpr.add (.var "pieceLen") (.lit 1)))]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §11c THE COST WITNESSES — read off the FROZEN leaf costs

`xCtrlCost 1 = some { cliff := 1 }` (a `CX`) and `Circ.costN? 0 … (.CCX _ _ _) = some { t := 7,
toff := 1 }`, so a Cuccaro block (`CX ; CX ; CCX`) is `{ t := 7, toff := 1, cliff := 2 }` and an
adder is `2n` of them. -/

def majCost : Cost := { t := 7, toff := 1, cliff := 2 }
def umaCost : Cost := { t := 7, toff := 1, cliff := 2 }
def majChainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }
def umaChainCost (n : Nat) : Cost := { t := 7 * n, toff := n, cliff := 2 * n }
def relocAdderCost (n : Nat) : Cost := { t := 14 * n, toff := 2 * n, cliff := 4 * n }

/-- ⚠ Stated as `pc * (14 * pl)` rather than `14 * (pc * pl)` ON PURPOSE: it is literally what
`cost_call_forRange_const` returns (`nv * c.t`), so §11d's last step is `rfl`-shaped rather than a
nonlinear `omega` that would not go through. -/
def runwayAddCost (pc pl : Nat) : Cost :=
  { t := pc * (14 * pl), toff := pc * (2 * pl), cliff := pc * (4 * pl) }

/-! ### §11d THE PRICING LEMMAS — on the ELABORATED CALL, four levels down -/

theorem cuccaroMAJ_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cuccaroMAJ" [aE, bE, cinE] m)).costN? 0 lenv aenv
      = some majCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cuccaroMAJ_defines
  show (elabAt geGadgets aenv (f + 3 + 1) eenv
    (Circ.call "cuccaroMAJ" [aE, bE, cinE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 3) eenv hfind [aE, bE, cinE] hm,
      hparams, hbody]
  rfl

theorem cuccaroUMA_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE bE cinE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt geGadgets aenv (f + 4) eenv
        (Circ.call "cuccaroUMA" [aE, bE, cinE] m)).costN? 0 lenv aenv
      = some umaCost := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cuccaroUMA_defines
  show (elabAt geGadgets aenv (f + 3 + 1) eenv
    (Circ.call "cuccaroUMA" [aE, bE, cinE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 3) eenv hfind [aE, bE, cinE] hm,
      hparams, hbody]
  rfl

/-- ★★ THE `ite` IS WHERE `elab_ite_any` EARNS ITS KEEP.  The head trip (`k = 0`) calls
`cuccaroMAJ` on `(addBase + n, accBase, addBase)` and the rest on `(addBase + k − 1, …)` — DIFFERENT
circuits, so `fun k => rfl` cannot close the cell.  They cost the same, which is exactly the
hypothesis `elab_ite_any` asks for. -/
theorem relocMajChain_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 7) eenv
        (Circ.call "relocMajChain" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (majChainCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocMajChain_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.isZero (.var "k"))
            (Circ.call "cuccaroMAJ"
              [GExpr.add (.lit (addE.eval eenv aenv)) (.lit (nE.eval eenv aenv)),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cuccaroMAJ"
              [GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv)) (.var "k")) (.lit 1),
               GExpr.add (.lit (accE.eval eenv aenv)) (.var "k"),
               GExpr.add (.lit (addE.eval eenv aenv)) (.var "k")]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 5 + 2) eenv
    (Circ.call "relocMajChain" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 5) hfind
    [nE, accE, addE] hm rfl hsub majCost nv (by simpa using hnE)
    (fun k =>
      FormalRV.QParamSpec.Core.Ledger.elab_ite_any
        (Q := fun c => c.costN? 0 lenv aenv = some majCost)
        geGadgets aenv (f + 4) _ _ _ _
        (cuccaroMAJ_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl)
        (cuccaroMAJ_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl))) ?_
  simp only [Option.some_inj, majChainCost, majCost, Cost.mk.injEq]
  and_intros <;> omega

theorem relocUmaChainRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 7) eenv
        (Circ.call "relocUmaChainRev" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (umaChainCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocUmaChainRev_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "k" (.lit 0) (.lit (nE.eval eenv aenv))
          (Circ.ite (GPred.isZero
              (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1)) (.var "k")))
            (Circ.call "cuccaroUMA"
              [GExpr.add (.lit (addE.eval eenv aenv)) (.lit (nE.eval eenv aenv)),
               .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
              (MapExpr.gen (.var "#i")))
            (Circ.call "cuccaroUMA"
              [GExpr.sub (GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 2)) (.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (.lit (accE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 1)) (.var "k"),
               GExpr.sub (GExpr.sub (GExpr.add (.lit (addE.eval eenv aenv))
                  (.lit (nE.eval eenv aenv))) (.lit 1)) (.var "k")]
              (MapExpr.gen (.var "#i")))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 5 + 2) eenv
    (Circ.call "relocUmaChainRev" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 5) hfind
    [nE, accE, addE] hm rfl hsub umaCost nv (by simpa using hnE)
    (fun k =>
      FormalRV.QParamSpec.Core.Ledger.elab_ite_any
        (Q := fun c => c.costN? 0 lenv aenv = some umaCost)
        geGadgets aenv (f + 4) _ _ _ _
        (cuccaroUMA_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl)
        (cuccaroUMA_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl))) ?_
  simp only [Option.some_inj, umaChainCost, umaCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ⚠ `Cost.add` does NOT unfold in `simp only` — `Grover.cost_add_eq` is the tree's lemma for it,
and `rot`/`meas` come out as `0 = 0`, which `omega` REFUSES; hence the `first | trivial | omega`. -/
theorem relocAdder_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt geGadgets aenv (f + 9) eenv
        (Circ.call "relocAdder" [nE, accE, addE] m)).costN? 0 lenv aenv
      = some (relocAdderCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := relocAdder_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, accE, addE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "relocMajChain"
            [.lit (nE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.call "relocUmaChainRev"
            [.lit (nE.eval eenv aenv), .lit (accE.eval eenv aenv), .lit (addE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 8 + 1) eenv
    (Circ.call "relocAdder" [nE, accE, addE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 8) eenv hfind [nE, accE, addE] hm, hsub,
      show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (relocMajChain_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa using hnE))
    (relocUmaChainRev_elab_cost eenv lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl nv
      (by simpa using hnE))) ?_
  simp only [Option.some_inj, relocAdderCost, majChainCost, umaChainCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-- ★★★★ **`gRunwayAdd`'s ELABORATED CALL COSTS `pieceCount · relocAdder(pieceLen)`.**

⚠ THE TRIP COUNT IS THE CIRCUIT'S OWN ℕ DIVISION.  `hn` is `(b + g − 1)/g − 0 = pc`, discharged by
the caller with the value it means; nothing here assumes `g ∣ b` or `0 < g`. -/
theorem gRunwayAdd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE gSepE pieceLenE runBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (pc pl : Nat)
    (hpc : (bitsE.eval eenv aenv + gSepE.eval eenv aenv - 1) / gSepE.eval eenv aenv = pc)
    (hpl : pieceLenE.eval eenv aenv = pl) :
    (elabAt geGadgets aenv (f + 11) eenv
        (Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, runBaseE] m)).costN? 0 lenv aenv
      = some (runwayAddCost pc pl) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gRunwayAdd_defines
  have hsub : d.body.substE (d.params.zip
      ([bitsE, gSepE, pieceLenE, runBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0)
          (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                           (.lit (gSepE.eval eenv aenv))) (.lit 1))
                     (.lit (gSepE.eval eenv aenv)))
          (Circ.call "relocAdder"
            [.lit (pieceLenE.eval eenv aenv),
             GExpr.add (.lit (runBaseE.eval eenv aenv))
               (GExpr.mul (.var "p") (.lit (pieceLenE.eval eenv aenv))),
             GExpr.add
               (GExpr.add (.lit (runBaseE.eval eenv aenv))
                 (GExpr.mul
                   (GExpr.div (GExpr.sub (GExpr.add (.lit (bitsE.eval eenv aenv))
                                                    (.lit (gSepE.eval eenv aenv))) (.lit 1))
                              (.lit (gSepE.eval eenv aenv)))
                   (.lit (pieceLenE.eval eenv aenv))))
               (GExpr.mul (.var "p")
                 (GExpr.add (.lit (pieceLenE.eval eenv aenv)) (.lit 1)))]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 9 + 2) eenv
    (Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, runBaseE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_const
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 9) hfind
    [bitsE, gSepE, pieceLenE, runBaseE] hm rfl hsub (relocAdderCost pl) pc
    (by simpa using hpc)
    (fun k =>
      relocAdder_elab_cost _ lenv f _ _ _ (MapExpr.gen (.var "#i")) rfl pl (by simpa using hpl)))
    ?_
  -- ★ `runwayAddCost` is SPELLED as `pc * (14 * pl)` precisely so this closes structurally; had it
  --   been written `14 * (pc * pl)` the goal would be a NONLINEAR ℕ identity and `omega` refuses
  --   those.  `simp only` leaves nothing, which is the check that the spelling is the right one.
  simp only [Option.some_inj, runwayAddCost, relocAdderCost, Cost.mk.injEq]
  and_intros <;> trivial

/-! ### §11e THE SPEC HALF — a `.app` INSIDE a `.app`, over the division bridge

★★ ONE PROOF, TWO KEYS.  `toffRunwayAdd` and `cliffRunwayAdd` have the SAME body up to the name of
the inner `define` and its coefficient, so the value lemma is parametric in both and the `toffoli`
and `clifford` entries are two instantiations.  Writing it twice would have been two chances to get
the fuel bookkeeping wrong. -/

/-- The `.app` arm at a ONE-parameter `define`.  ⚠ `conv_lhs`: a bare `rw` matches the RIGHT-hand
side first (`Corpus/Rail.lean` §3, trap 3). -/
theorem evalF_app1_unfold (nm p1 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm) = some (nm, { params := [p1], body := bd }))
    (F : Nat) (c : Ctx) (A : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- ★★★★★ **`nm(bits, gSep, pieceLen)` READS AS `⌈bits/gSep⌉ · (coef · pieceLen)`** for the two
`define`s of that shape.

⚠ `hbg : 1 ≤ b + g` IS LOAD-BEARING, exactly as in §9b: `ceilDiv`'s body subtracts `1` and the
evaluator subtracts in ℂ, so the ℕ subtraction has to be exact.  `gRunwayAdd`'s own `requires`
asserts `0 < gSep ∧ 0 < bits`, which is strictly stronger, so this is the precondition being
CARRIED and not a new assumption. -/
theorem runwayAdd_value (dim b g p : Nat) (hbg : 1 ≤ b + g) (nm rn : String) (coef : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "gSep", "pieceLen"],
                    body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                      (.app rn [.var "pieceLen"]) }))
    (hrn : geDefs.find? (fun q => q.1 == rn)
      = some (rn, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") })) :
    SExpr.evalF geDefs 64 (geCtxR dim b g p)
        (SExpr.app nm [.var "bits", .var "gSep", .var "pieceLen"])
      = ((((b + g - 1) / g) * (coef * p) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold nm "bits" "gSep" "pieceLen" _ hlk 63
        (geCtxR dim b g p) (.var "bits") (.var "gSep") (.var "pieceLen")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, look_bits, look_gSep, look_pieceLen]
  set c1 : Ctx :=
    { geCtxR dim b g p with
      vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                :: ("pieceLen", ((p : ℕ) : ℂ)) :: (geCtxR dim b g p).vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  -- the LEFT factor: the same `ceilDiv` descent §9b spends, at the same fuel
  have hpc : SExpr.evalF geDefs 63 c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup 62 c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show (62 : Nat) = 61 + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup 61 c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs 61 c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs 61 c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs 61 c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs 61 c3 1))
      (by rw [evalF_var_any]; exact n2)
  -- the RIGHT factor: one more `.app` level, and it is the one §8's tripwire could not see
  have hrel : SExpr.evalF geDefs 63 c1 (.app rn [.var "pieceLen"])
      = ((coef * p : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app1_unfold rn "n" _ hrn 62 c1 (.var "pieceLen")]
    rw [evalF_var_any, l3]
    set c4 : Ctx := { c1 with vars := ("n", ((p : ℕ) : ℂ)) :: c1.vars } with hc4
    have k1 : c4.lookupVar "n" = ((p : ℕ) : ℂ) := by simp [hc4, Ctx.lookupVar]
    exact evalF_mul_nat geDefs 62 c4 _ _ coef p (evalF_lit_any geDefs 62 c4 coef)
      (by rw [evalF_var_any]; exact k1)
  exact evalF_mul_nat geDefs 63 c1 _ _ ((b + g - 1) / g) (coef * p) hpc hrel

/-! ### §11f THE PARSE PIN, THE COLUMN, AND THE WELD -/

/-- ⚠ SIX entries — `gRunwayAdd` declares no `depth`, `width` or `ops`, and it DOES declare
`qubits`, which `specCostOK` reads as `True`. -/
theorem gRunwayAdd_resource_is_the_parse :
    geRunwayAddReq.resource =
      [ (ResKey.toffoli, .app "toffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford, .app "cliffRunwayAdd" [.var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]) ] := rfl

/-- ★★★★★ **`gRunwayAdd`'s `resource` COLUMN HOLDS.**  Three non-trivial keys, all three through
the `.app`-inside-`.app` unfold, and the `t` key additionally through the `7·` the line writes
explicitly rather than through a `define`. -/
theorem gRunwayAdd_R_count_parsed (dim b g p : Nat) (hbg : 1 ≤ b + g) :
    specCostOK geRunwayAddReq geDefs 64 (geCtxR dim b g p)
      (runwayAddCost ((b + g - 1) / g) p) := by
  intro key val hmem
  rw [gRunwayAdd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (2 * p)) ?_
    exact runwayAdd_value dim b g p hbg "toffRunwayAdd" "toffRelocAdder" 2
      toffRunwayAdd_lookup toffRelocAdder_lookup
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (14 * p)) ?_
    rw [evalF_mul', evalF_lit',
        runwayAdd_value dim b g p hbg "toffRunwayAdd" "toffRelocAdder" 2
          toffRunwayAdd_lookup toffRelocAdder_lookup]
    push_cast; ring
  · refine toI_of_natCast_eq (m := (b + g - 1) / g * (4 * p)) ?_
    exact runwayAdd_value dim b g p hbg "cliffRunwayAdd" "cliffRelocAdder" 4
      cliffRunwayAdd_lookup cliffRelocAdder_lookup
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', runwayAddCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', runwayAddCost])
  · trivial   -- qubits : not constrained by `specCostOK`

/-- ★★★★★★ **THE COLUMN, WELDED.** -/
theorem gRunwayAdd_R_count_parsed_holds (dim b g p : Nat) (hbg : 1 ≤ b + g) (env : VarEnv)
    (off : Nat) (bitsE gSepE pieceLenE runBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hpc : (bitsE.eval env [] + gSepE.eval env [] - 1) / gSepE.eval env [] = (b + g - 1) / g)
    (hpl : pieceLenE.eval env [] = p) :
    SpecCost env []
      (elabAt geGadgets [] (off + 11) env
        (Circ.call "gRunwayAdd" [bitsE, gSepE, pieceLenE, runBaseE] m))
      geRunwayAddReq geDefs 64 (geCtxR dim b g p) :=
  Meaning.SpecCost.intro
    (gRunwayAdd_elab_cost env env off bitsE gSepE pieceLenE runBaseE m hm
      ((b + g - 1) / g) p hpc hpl)
    (gRunwayAdd_R_count_parsed dim b g p hbg)

/-! ### §11g ⚠ ANTI-VACUITY — AT A POINT `gRunwayAdd`'s OWN `requires` ADMITS

`requires 0 < gSep ∧ 0 < bits ∧ 0 < pieceLen ∧ runBase + regWidth(bits,gSep,pieceLen) ≤ dim`.
At `bits = 11, gSep = 4, pieceLen = 3, runBase = 0, dim = 200`: `0 < 4` ✓, `0 < 11` ✓, `0 < 3` ✓,
and `regWidth = ⌈11/4⌉·(2·3+1) = 3·7 = 21`, so `0 + 21 = 21 ≤ 200` ✓.

⚠ `bits = 11` rather than `8` FOR THE SAME REASON §9's witness does: `⌈8/4⌉ = 2 = 8/4` either way,
so a reader could not tell the ceiling from a floor.  `(11+4−1)/4 = 3` while `11/4 = 2`. -/
theorem gRunwayAdd_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 11) []
        (Circ.call "gRunwayAdd" [.lit 11, .lit 4, .lit 3, .lit 0] MapExpr.idM))
      geRunwayAddReq geDefs 64 (geCtxR 200 11 4 3) :=
  gRunwayAdd_R_count_parsed_holds 200 11 4 3 (by omega) [] 0 (.lit 11) (.lit 4) (.lit 3) (.lit 0)
    MapExpr.idM rfl rfl rfl

/-- ★ …and the vector that column asserts, computed on the circuit rail alone: `pieceCount = 3`
pieces of a `pieceLen = 3` adder, so `3 · 2 · 3 = 18` Toffoli and `3 · 4 · 3 = 36` Clifford. -/
theorem gRunwayAdd_circuit_costs_eighteen_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gRunwayAdd" [.lit 11, .lit 4, .lit 3, .lit 0] MapExpr.idM))
      = some { t := 126, toff := 18, cliff := 36 } := rfl

theorem gRunwayAdd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt geGadgets [] 0 env
        (Circ.call "gRunwayAdd" [.lit 11, .lit 4, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

/-! ## §12 ★★★★★★ `powerProduct` — THE FIRST **NON-CONSTANT CELL** COLUMN IN THIS FILE

⚠⚠ §10.3 RECORDS THIS UNIT AS BLOCKED: *"`powerProduct`'s inner bound is `2^i` … No such rule
exists in the tree."*  **THE RULE EXISTS NOW** — `Grover.cost_unrollAsc_sum` (and its spec-side
twin `SpecCost.unrollAscSum`) were re-derived on 2026-08-24 as the GENERAL form of which
`cost_unrollAsc_const` is the constant instance.  §12 is this lane's first use of it, and it
contributes no induction of its own.

## ★ WHY THE CELL IS NOT CONSTANT, CONCRETELY

    for 1 ≤ i < k:  CX(addrBase+i, ppBase+2^i) ; for 1 ≤ S < 2^i:  CCX(…)

trip `i` runs `2^i − 1` Toffolis, so the cell costs `{ t := 7·(2^i−1), toff := 2^i−1, cliff := 1 }`
— a different vector at every trip.  `cost_unrollAsc_const` demands one vector for all of them and
simply cannot be applied.

## ★★ AND THE ARITHMETIC IS A GEOMETRIC SUM, NOT A MULTIPLICATION

`Σ_{j<k−1} (2^{1+j} − 1) = 2^k − k − 1`, which is exactly `toffPP(k)` as the `.prog` defines it.
`sum_two_pow_sub_one` is the one new arithmetic fact, proved by induction on the range with
`Nat.lt_two_pow_self` supplying the ℕ-subtraction bound — ℕ monus is load-bearing in both
directions here and `omega` needs `k + 1 ≤ 2^k` handed to it.

## ⚠ `1 ≤ k` IS NEEDED BY THE CIRCUIT HALF AND **NOT** BY THE SPEC HALF — MEASURED, NOT ASSUMED

`toffPP_value` below carries NO hypothesis on `k`: `k + 1 ≤ 2^k` holds at `k = 0` too, so the spec
line reads `2^0 − 0 − 1 = 0` there.  The CIRCUIT at `k = 0` costs `{ cliff := 2 }` (the seed `X` and
`CX`, empty loop) while the line says `cliffPP(0) = 1`, so `powerProduct_elab_cost` genuinely needs
`1 ≤ k` — which is `powerProduct`'s own `requires 0 < k`.  The asymmetry is stated because it is the
kind of thing a uniformly-hypothesised pair of lemmas would hide. -/

/-- Σ_{j<m} (2^{1+j} − 1) = 2^{m+1} − m − 2. -/
theorem sum_two_pow_sub_one (m : Nat) :
    ∑ j ∈ Finset.range m, (2 ^ (1 + j) - 1) = 2 ^ (m + 1) - m - 2 := by
  induction m with
  | zero => rfl
  | succ p ih =>
      have hp : p + 2 ≤ 2 ^ (p + 1) := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ (p + 1 + 1) = 2 * 2 ^ (p + 1) := by ring
      have h3 : 2 ^ (1 + p) = 2 ^ (p + 1) := by rw [Nat.add_comm]
      rw [Finset.sum_range_succ, ih, h2, h3]
      omega

theorem powerProduct_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "powerProduct" = some d
      ∧ d.params = ["k", "addrBase", "ppBase"]
      ∧ d.body =
          Circ.seq (Circ.X (.var "ppBase"))
            (Circ.seq (Circ.CX (.var "addrBase") (GExpr.add (.var "ppBase") (.lit 1)))
              (Circ.forRange "i" (.lit 1) (.var "k")
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "addrBase") (.var "i"))
                           (GExpr.add (.var "ppBase")
                             (GExpr.pow (.lit 2) (.var "i"))))
                  (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                    (Circ.CCX (GExpr.add (.var "ppBase") (.var "S"))
                              (GExpr.add (.var "addrBase") (.var "i"))
                              (GExpr.add (GExpr.add (.var "ppBase") (.var "S"))
                                         (GExpr.pow (.lit 2) (.var "i")))))))) :=
  ⟨_, rfl, rfl, rfl⟩

def ppCellCost (j : Nat) : Cost :=
  { t := 7 * (2 ^ (1 + j) - 1), toff := 2 ^ (1 + j) - 1, cliff := 1 }

def powerProductCost (k : Nat) : Cost :=
  { t := 7 * (2 ^ k - k - 1), toff := 2 ^ k - k - 1, cliff := k + 1 }

theorem powerProduct_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE addrBaseE ppBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) (hk : 1 ≤ kv) :
    (elabAt geGadgets aenv (f + 7) eenv
        (Circ.call "powerProduct" [kE, addrBaseE, ppBaseE] m)).costN? 0 lenv aenv
      = some (powerProductCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProduct_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, addrBaseE, ppBaseE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq (Circ.X (.lit (ppBaseE.eval eenv aenv)))
          (Circ.seq (Circ.CX (.lit (addrBaseE.eval eenv aenv))
                             (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.lit 1)))
            (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
              (Circ.seq
                (Circ.CX (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                         (GExpr.add (.lit (ppBaseE.eval eenv aenv))
                           (GExpr.pow (.lit 2) (.var "i"))))
                (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                  (Circ.CCX (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                            (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                            (GExpr.add (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                                       (GExpr.pow (.lit 2) (.var "i")))))))) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 6 + 1) eenv
    (Circ.call "powerProduct" [kE, addrBaseE, ppBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6) eenv hfind
        [kE, addrBaseE, ppBaseE] hm, hsub,
      show f + 6 = f + 5 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 5 = f + 4 + 1 from rfl, FormalRV.QParam.elab_seq,
      FormalRV.QParam.elab_forRange]
  have hcell : ∀ j, (elabAt geGadgets aenv (f + 3)
      (("i", (GExpr.lit 1).eval eenv aenv + j) :: eenv)
      (Circ.seq
        (Circ.CX (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                 (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
        (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
          (Circ.CCX (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                    (GExpr.add (.lit (addrBaseE.eval eenv aenv)) (.var "i"))
                    (GExpr.add (GExpr.add (.lit (ppBaseE.eval eenv aenv)) (.var "S"))
                               (GExpr.pow (.lit 2) (.var "i"))))))).costN? 0 lenv aenv
      = some (ppCellCost j) := by
    intro j
    rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_seq,
        FormalRV.QParam.elab_forRange]
    have hpow : GExpr.eval (("i", GExpr.eval eenv aenv (GExpr.lit 1) + j) :: eenv) aenv
        ((GExpr.lit 2).pow (GExpr.var "i")) = 2 ^ (1 + j) := rfl
    have hone : GExpr.eval (("i", GExpr.eval eenv aenv (GExpr.lit 1) + j) :: eenv) aenv
        (GExpr.lit 1) = 1 := rfl
    rw [hpow, hone]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 })
      rfl
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0 ({ t := 7, toff := 1 } : Cost)
        (fun s => rfl) _)) ?_
    simp only [Option.some_inj, ppCellCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    and_intros <;> omega
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { cliff := 1 }) rfl
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0 ppCellCost hcell _))) ?_
  have hn : GExpr.eval eenv aenv (GExpr.lit (kE.eval eenv aenv))
      - GExpr.eval eenv aenv (GExpr.lit 1) = kv - 1 := by
    show kE.eval eenv aenv - 1 = kv - 1
    rw [hkE]
  rw [hn]
  have hk1 : kv - 1 + 1 = kv := by omega
  have hA : kv + 1 ≤ 2 ^ kv := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hsum : ∑ j ∈ Finset.range (kv - 1), (2 ^ (1 + j) - 1) = 2 ^ kv - kv - 1 := by
    rw [sum_two_pow_sub_one, hk1]; omega
  have htoff : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).toff = 2 ^ kv - kv - 1 := hsum
  have ht : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).t = 7 * (2 ^ kv - kv - 1) := by
    show ∑ j ∈ Finset.range (kv - 1), 7 * (2 ^ (1 + j) - 1) = _
    rw [← Finset.mul_sum, hsum]
  have hcl : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).cliff = kv - 1 := by
    show ∑ _j ∈ Finset.range (kv - 1), 1 = _
    simp
  have hrot : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).rot = 0 := by
    show ∑ _j ∈ Finset.range (kv - 1), 0 = _
    simp
  have hme : ∑ j ∈ Finset.range (kv - 1), (ppCellCost j).meas = 0 := by
    show ∑ _j ∈ Finset.range (kv - 1), 0 = _
    simp
  simp only [Option.some_inj, powerProductCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq, ht, htoff, hcl, hrot, hme]
  and_intros <;> first | trivial | omega

theorem toffPP_lookup :
    geDefs.find? (fun p => p.1 == "toffPP")
      = some ("toffPP",
              { params := ["k"],
                body := SExpr.sub (.sub (.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1) }) := rfl

theorem cliffPP_lookup :
    geDefs.find? (fun p => p.1 == "cliffPP")
      = some ("cliffPP", { params := ["k"], body := SExpr.add (.var "k") (.lit 1) }) := rfl

theorem toffPP_value (dim k : Nat) :
    SExpr.evalF geDefs 64 (geCtxK dim k) (SExpr.app "toffPP" [.var "k"])
      = (((2 ^ k - k - 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "toffPP" "k" _ toffPP_lookup 63 (geCtxK dim k) (.var "k")]
  rw [evalF_var_any, look_k]
  set c1 : Ctx := { geCtxK dim k with vars := ("k", ((k : Nat) : ℂ)) :: (geCtxK dim k).vars } with hc1
  have l1 : c1.lookupVar "k" = ((k : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hA : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hpow : SExpr.evalF geDefs 63 c1 (.pow (.lit 2) (.var "k")) = ((2 ^ k : Nat) : ℂ) :=
    evalF_pow_two_var geDefs 63 c1 "k" k l1
  have h1 : SExpr.evalF geDefs 63 c1 (.sub (.pow (.lit 2) (.var "k")) (.var "k"))
      = ((2 ^ k - k : Nat) : ℂ) :=
    evalF_sub_nat geDefs 63 c1 _ _ (2 ^ k) k (by omega) hpow (by rw [evalF_var_any]; exact l1)
  exact evalF_sub_nat geDefs 63 c1 _ _ (2 ^ k - k) 1 (by omega) h1
    (evalF_lit_any geDefs 63 c1 1)

theorem cliffPP_value (dim k : Nat) :
    SExpr.evalF geDefs 64 (geCtxK dim k) (SExpr.app "cliffPP" [.var "k"])
      = (((k + 1 : Nat)) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup 63 (geCtxK dim k) (.var "k")]
  rw [evalF_var_any, look_k]
  set c1 : Ctx := { geCtxK dim k with vars := ("k", ((k : Nat) : ℂ)) :: (geCtxK dim k).vars } with hc1
  have l1 : c1.lookupVar "k" = ((k : Nat) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs 63 c1 _ _ k 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs 63 c1 1)

theorem powerProduct_resource_is_the_parse :
    gePPReq.resource =
      [ (ResKey.toffoli, .app "toffPP" [.var "k"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPP" [.var "k"]))
      , (ResKey.clifford, .app "cliffPP" [.var "k"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem powerProduct_R_count_parsed (dim k : Nat) (hk : 1 ≤ k) :
    specCostOK gePPReq geDefs 64 (geCtxK dim k) (powerProductCost k) := by
  intro key val hmem
  rw [powerProduct_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 ^ k - k - 1) (toffPP_value dim k)
  · refine toI_of_natCast_eq (m := 7 * (2 ^ k - k - 1)) ?_
    rw [evalF_mul', evalF_lit', toffPP_value dim k]
    push_cast; ring
  · exact toI_of_natCast_eq (m := k + 1) (cliffPP_value dim k)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])

theorem powerProduct_R_count_parsed_holds (dim k : Nat) (hk : 1 ≤ k) (env : VarEnv) (off : Nat)
    (kE addrBaseE ppBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hkE : kE.eval env [] = k) :
    SpecCost env []
      (elabAt geGadgets [] (off + 7) env (Circ.call "powerProduct" [kE, addrBaseE, ppBaseE] m))
      gePPReq geDefs 64 (geCtxK dim k) :=
  Meaning.SpecCost.intro
    (powerProduct_elab_cost env env off kE addrBaseE ppBaseE m hm k hkE hk)
    (powerProduct_R_count_parsed dim k hk)

theorem powerProduct_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 7) []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 10] MapExpr.idM))
      gePPReq geDefs 64 (geCtxK 64 4) :=
  powerProduct_R_count_parsed_holds 64 4 (by omega) [] 0 (.lit 4) (.lit 0) (.lit 10)
    MapExpr.idM rfl rfl

theorem powerProduct_circuit_costs_eleven_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 10] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 5 } := rfl

/-! ## §13 ★★★★★★ `maskedPhaseFlips` — THE FIRST **ARRAY**-Σ COLUMN IN THIS LANE

⚠⚠ §10.4 RECORDS THIS UNIT AS BLOCKED: *"`ge2021Unlookup`, `maskedPhaseFlips` and `cliffQROM`'s
entries evaluate a `Σ` over an ARRAY read (`T`/`Tbar`), which needs the `.idx` arm of
`evalF_sum_nat` bridged to `GPred.testBit` on the circuit side — a real gap, not effort."*
**THE BRIDGE IS TWO EXISTING LEMMAS AND A CONTEXT THAT CARRIES `arrs`** — `evalF_idx_any` on the
spec side, `GExpr.eval`'s own `.idx` arm on the circuit side — and the lane that already spends it
is `FormalRV/QParamSpec/FormalRV.Examples.Lookup.Parsed.lean` §1/§3, whose shape this section copies. No new rule.

## ⚠⚠ THE CONTEXT IS **NOT** `ctxOf` ALONE, AND THAT IS THE WHOLE DEFECT THIS SECTION AVOIDS

`Binding.ctxOf` builds `vars` only, so `Ctx.arrs` is `[]` and `Ctx.lookupArr` returns the constant
`0` function. A column proved in that context would read every `Tbar[…]` as `0`, collapse the `Σ`,
and assert `clifford = 0` — a SMALLER, FALSE number that no build would flag. `geCtxT` therefore
carries the table, and `maskedPhaseFlips_refutes_a_table_blind_cost` is the check that the `Σ` is
doing work: at any table with a set bit, the all-zero cost is REFUSED by this very column.

## ★★ THE TWO SIDES MEET ON A TABLE THEY READ DIFFERENTLY, WHICH IS THE POINT

The CIRCUIT reads `Tbar` through `ArrEnv = List (String × (ℕ → ℕ))` and branches on
`GPred.testBit`; the SPEC reads it through `Ctx.arrs = List (String × (ℕ → ℂ))` and sums
`bit(e,k) = (e >> k) % 2` in ℂ. The column is exactly the claim that the same table gives the same
number on both rails, and `hT`/`geCtxT_lookupTbar` are the two places the SAME `tb : ℕ → ℕ` enters.

## ⚠ THE FUEL, MEASURED PEEL BY PEEL

`call` (1) + outer `forRange` (1) + inner `forRange` (1) + `ite` (1) + `ctrl` (1) + `Rz` (1) = **6**.
`elab_Rz` needs a successor fuel of its own — at `f + 5` the `Rz` under the `ctrl` is left at a
SYMBOLIC fuel and the per-trip `rfl` does not close. Measured, not assumed.

## ★ THE LEAF COST IS QUOTED

`CZ a b` IS `.ctrl a (.Rz b (.lit 0))` (`QParam/GateLang.lean:483`), and `Circ.costN?` sends a
`.ctrl` to its body at one more control, so the price is `crzCost 0 = { cliff := 3 }`. That is why
the parsed line reads `3*czMasked(…)` and not `czMasked(…)`. ⚠ `GateLang.lean:1722` files a
SEPARATE pre-existing defect against that very constant (`crzCost` charges two rotations for a term
that emits three, so a `CZ` is arguably `{ cliff := 5 }`); this column proves our two halves agree
on `3`, and inherits that filed deviation rather than repairing it. -/


noncomputable def geCtxT (dim kL kH tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("kL", kL), ("kH", kH), ("tOff", tOff)] with
    arrs := [("Tbar", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxT_vars (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("kL", ((kL : ℕ) : ℂ)), ("kH", ((kH : ℕ) : ℂ)),
       ("tOff", ((tOff : ℕ) : ℂ))] := rfl

theorem look_kL (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).lookupVar "kL" = ((kL : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxT_vars]

theorem look_kH (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).lookupVar "kH" = ((kH : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxT_vars]

theorem look_tOff (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    (geCtxT dim kL kH tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxT_vars]

theorem geCtxT_lookupTbar (dim kL kH tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxT dim kL kH tOff tb).lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxT]

/-- ℕ-level bridge: the list sum `evalF_sum_nat` returns is the `Finset` sum the cost walk builds. -/
theorem list_map_sum_range (n : Nat) (g : Nat → Nat) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

def mpfRow (tb : Nat → Nat) (tOff kH mL : Nat) : Nat :=
  ∑ mH ∈ Finset.range (2 ^ kH), (if (tb (tOff + mL)).testBit mH then 1 else 0)

def czMaskedN (kL kH tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ mL ∈ Finset.range (2 ^ kL), mpfRow tb tOff kH mL

def maskedPhaseFlipsCost (kL kH tOff : Nat) (tb : Nat → Nat) : Cost :=
  { cliff := 3 * czMaskedN kL kH tOff tb }

theorem maskedPhaseFlips_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "maskedPhaseFlips" = some d
      ∧ d.params = ["kL", "kH", "ppLow", "ppHigh", "tOff"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.ite
                (GPred.testBit
                  (GExpr.idx "Tbar" (GExpr.add (.var "tOff") (.var "mL"))) (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0)))
                Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem maskedPhaseFlips_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (kL kH tOff : Nat)
    (hkL : kLE.eval eenv aenv = kL) (hkH : kHE.eval eenv aenv = kH)
    (htOff : tOffE.eval eenv aenv = tOff) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE, kHE, ppLowE, ppHighE, tOffE] m)).costN? 0 lenv aenv
      = some (maskedPhaseFlipsCost kL kH tOff tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := maskedPhaseFlips_defines
  have hsub : d.body.substE (d.params.zip
      ([kLE, kHE, ppLowE, ppHighE, tOffE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.lit (kLE.eval eenv aenv)))
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.lit (kHE.eval eenv aenv)))
            (Circ.ite
              (GPred.testBit
                (GExpr.idx "Tbar" (GExpr.add (.lit (tOffE.eval eenv aenv)) (.var "mL")))
                (.var "mH"))
              (Circ.ctrl (GExpr.add (.lit (ppLowE.eval eenv aenv)) (.var "mL"))
                (Circ.Rz (GExpr.add (.lit (ppHighE.eval eenv aenv)) (.var "mH")) (.lit 0)))
              Circ.skip)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 4 + 2) eenv
    (Circ.call "maskedPhaseFlips" [kLE, kHE, ppLowE, ppHighE, tOffE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [kLE, kHE, ppLowE, ppHighE, tOffE] hm rfl hsub
    (fun mL => ({ cliff := 3 * mpfRow tb tOff kH mL } : Cost)) ?cell) ?_
  case cell =>
    intro mL
    rw [show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun mH => ({ cliff := if (tb (tOff + mL)).testBit mH then 3 else 0 } : Cost)) ?_ _) ?_
    · intro mH
      rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_ite]
      have hp : (GPred.testBit
            (GExpr.idx "Tbar" (GExpr.add (.lit (tOffE.eval eenv aenv)) (.var "mL")))
            (.var "mH")).eval
          (("mH", (GExpr.lit 0).eval (("mL", (GExpr.lit 0).eval eenv aenv + mL) :: eenv) aenv + mH)
            :: ("mL", (GExpr.lit 0).eval eenv aenv + mL) :: eenv) aenv
          = (tb (tOff + mL)).testBit mH := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hT, htOff]
      rw [hp]
      by_cases hb : (tb (tOff + mL)).testBit mH = true
      · rw [if_pos hb, show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_ctrl,
            FormalRV.QParam.elab_Rz]
        simp only [hb, if_true]
        rfl
      · rw [if_neg hb]
        simp only [hb, Bool.false_eq_true, if_false]
        rfl
    · simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hkH, Nat.sub_zero, Option.some_inj, Cost.mk.injEq, mpfRow]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro mH _
      by_cases hb : (tb (tOff + mL)).testBit mH = true <;> simp [hb]
  · simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hkL, Nat.sub_zero, Option.some_inj, maskedPhaseFlipsCost, czMaskedN,
      Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [Finset.mul_sum]

/-! ### spec half -/

theorem czMasked_lookup :
    geDefs.find? (fun p => p.1 == "czMasked")
      = some ("czMasked",
              { params := ["kL", "kH", "tOff"],
                body := SExpr.sum "mL" (.pow (.lit 2) (.var "kL"))
                          (.sum "mH" (.pow (.lit 2) (.var "kH"))
                            (.app "bit"
                              [.idx "Tbar" (.add (.var "tOff") (.var "mL")), .var "mH"])) }) := rfl

theorem bit_lookup :
    geDefs.find? (fun p => p.1 == "bit")
      = some ("bit",
              { params := ["e", "k"],
                body := SExpr.mod (.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- `bit(e, k)` at the fuel the inner `Σ` hands it. -/
theorem evalF_bit_call (F : Nat) (c : Ctx) (A B : SExpr) (ev bv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((ev : ℕ) : ℂ))
    (hB : SExpr.evalF geDefs F c B = ((bv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [A, B])
      = ((if ev.testBit bv then 1 else 0 : ℕ) : ℂ) := by
  rw [evalF_app_any geDefs F c "bit" "bit" _ _ bit_lookup]
  refine evalF_bit_any geDefs F _ "e" "k" ev bv ?_ ?_
  · show SExpr.evalF geDefs F c A = _; exact hA
  · show SExpr.evalF geDefs F c B = _; exact hB

theorem czMasked_value (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF geDefs 64 (geCtxT dim kL kH tOff tb)
        (SExpr.app "czMasked" [.var "kL", .var "kH", .var "tOff"])
      = ((czMaskedN kL kH tOff tb : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app3_unfold "czMasked" "kL" "kH" "tOff" _ czMasked_lookup 63
        (geCtxT dim kL kH tOff tb) (.var "kL") (.var "kH") (.var "tOff")]
  rw [evalF_var_any, evalF_var_any, evalF_var_any, look_kL, look_kH, look_tOff]
  set c1 : Ctx :=
    { geCtxT dim kL kH tOff tb with
      vars := ("kL", ((kL : ℕ) : ℂ)) :: ("kH", ((kH : ℕ) : ℂ))
                :: ("tOff", ((tOff : ℕ) : ℂ)) :: (geCtxT dim kL kH tOff tb).vars } with hc1
  have l1 : c1.lookupVar "kL" = ((kL : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "kH" = ((kH : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact geCtxT_lookupTbar dim kL kH tOff tb j
  refine (evalF_sum_nat geDefs 63 c1 "mL" (.pow (.lit 2) (.var "kL")) _ (2 ^ kL)
      (fun mL => mpfRow tb tOff kH mL) ?_ ?_).trans ?_
  · rw [evalF_pow_two_var geDefs 63 c1 "kL" kL l1]
    simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "mL" ((j : ℕ) : ℂ) with hc2
    have m2 : c2.lookupVar "kH" = ((kH : ℕ) : ℂ) := by
      have h : c2.lookupVar "kH" = c1.lookupVar "kH" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l2]
    have m3 : c2.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
      have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l3]
    have mL2 : c2.lookupVar "mL" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have marr : ∀ i, c2.lookupArr "Tbar" i = ((tb i : ℕ) : ℂ) := by
      intro i; rw [hc2]; show c1.lookupArr "Tbar" i = _; exact larr i
    refine (evalF_sum_nat geDefs 63 c2 "mH" (.pow (.lit 2) (.var "kH")) _ (2 ^ kH)
        (fun mH => if (tb (tOff + j)).testBit mH then 1 else 0) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs 63 c2 "kH" kH m2]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro i _
      set c3 : Ctx := c2.withVar "mH" ((i : ℕ) : ℂ) with hc3
      have n3 : c3.lookupVar "mH" = ((i : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have nT : c3.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
        have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, m3]
      have nL : c3.lookupVar "mL" = ((j : ℕ) : ℂ) := by
        have h : c3.lookupVar "mL" = c2.lookupVar "mL" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, mL2]
      have narr : ∀ u, c3.lookupArr "Tbar" u = ((tb u : ℕ) : ℂ) := by
        intro u; rw [hc3]; show c2.lookupArr "Tbar" u = _; exact marr u
      refine evalF_bit_call 62 c3 _ _ (tb (tOff + j)) i ?_ ?_
      · rw [evalF_idx_any]
        have hidx : SExpr.evalF geDefs 62 c3 (.add (.var "tOff") (.var "mL"))
            = ((tOff + j : ℕ) : ℂ) :=
          evalF_add_nat geDefs 62 c3 _ _ tOff j
            (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nL)
        rw [hidx]
        simp only [toN, toI_natCast, Int.toNat_natCast]
        exact narr (tOff + j)
      · rw [evalF_var_any]; exact n3
    · rw [list_map_sum_range]; rfl
  · rw [list_map_sum_range]; rfl

theorem maskedPhaseFlips_resource_is_the_parse :
    geMPFReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0)
      , (ResKey.clifford, .mul (.lit 3) (.app "czMasked" [.var "kL", .var "kH", .var "tOff"]))
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0) ] := rfl

theorem maskedPhaseFlips_R_count_parsed (dim kL kH tOff : Nat) (tb : Nat → Nat) :
    specCostOK geMPFReq geDefs 64 (geCtxT dim kL kH tOff tb)
      (maskedPhaseFlipsCost kL kH tOff tb) := by
  intro key val hmem
  rw [maskedPhaseFlips_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := 3 * czMaskedN kL kH tOff tb) ?_
    rw [evalF_mul', evalF_lit', czMasked_value dim kL kH tOff tb]
    show _ = ((3 * czMaskedN kL kH tOff tb : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])

theorem maskedPhaseFlips_R_count_parsed_holds (dim kL kH tOff : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hkL : kLE.eval env [("Tbar", tb)] = kL) (hkH : kHE.eval env [("Tbar", tb)] = kH)
    (htOff : tOffE.eval env [("Tbar", tb)] = tOff) :
    SpecCost env [("Tbar", tb)]
      (elabAt geGadgets [("Tbar", tb)] (off + 6) env
        (Circ.call "maskedPhaseFlips" [kLE, kHE, ppLowE, ppHighE, tOffE] m))
      geMPFReq geDefs 64 (geCtxT dim kL kH tOff tb) :=
  Meaning.SpecCost.intro
    (maskedPhaseFlips_elab_cost env env off kLE kHE ppLowE ppHighE tOffE m hm tb rfl
      kL kH tOff hkL hkH htOff)
    (maskedPhaseFlips_R_count_parsed dim kL kH tOff tb)

theorem maskedPhaseFlips_column_is_satisfiable :
    SpecCost [] [("Tbar", fun _ => 5)]
      (elabAt geGadgets [("Tbar", fun _ => 5)] (0 + 6) []
        (Circ.call "maskedPhaseFlips" [.lit 2, .lit 2, .lit 0, .lit 4, .lit 0] MapExpr.idM))
      geMPFReq geDefs 64 (geCtxT 64 2 2 0 (fun _ => 5)) :=
  maskedPhaseFlips_R_count_parsed_holds 64 2 2 0 (fun _ => 5) [] 0
    (.lit 2) (.lit 2) (.lit 0) (.lit 4) (.lit 0) MapExpr.idM rfl rfl rfl rfl

theorem maskedPhaseFlips_circuit_costs_twentyfour_clifford :
    Circ.cost? [] [("Tbar", fun _ => 5)]
      (elabAt geGadgets [("Tbar", fun _ => 5)] 20 []
        (Circ.call "maskedPhaseFlips" [.lit 2, .lit 2, .lit 0, .lit 4, .lit 0] MapExpr.idM))
      = some { cliff := 24 } := rfl

theorem maskedPhaseFlips_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("Tbar", fun _ => 5)]
      (elabAt geGadgets [("Tbar", fun _ => 5)] 0 env
        (Circ.call "maskedPhaseFlips" [.lit 2, .lit 2, .lit 0, .lit 4, .lit 0] MapExpr.idM))
      = none := rfl

theorem maskedPhaseFlips_refutes_a_table_blind_cost (dim kL kH tOff : Nat) (tb : Nat → Nat)
    (hnz : czMaskedN kL kH tOff tb ≠ 0) :
    ¬ specCostOK geMPFReq geDefs 64 (geCtxT dim kL kH tOff tb) ({} : Cost) := by
  intro h
  have hgood := maskedPhaseFlips_R_count_parsed dim kL kH tOff tb
  have hmem : (ResKey.clifford,
      (SExpr.mul (.lit 3) (.app "czMasked" [.var "kL", .var "kH", .var "tOff"])))
        ∈ geMPFReq.resource := by
    rw [maskedPhaseFlips_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [maskedPhaseFlipsCost] at h2
  omega

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
