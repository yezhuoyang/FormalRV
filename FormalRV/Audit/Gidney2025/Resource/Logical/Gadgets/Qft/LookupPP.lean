import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft.QftMeasure

/-!
# Gidney2025 resource proof: `lookupPP`

The cost model of `lookupPP`, measured and exact: `powerProduct(k)` costs `k + 1` Cliffords and
`2^k − k − 1` Toffolis, `powerProductRelease(k)` `5·(2^k − k − 1) + k + 1` Cliffords and
`2^k − k − 1` measurements, and the only table term is `cxTable` (`lookupPP_cliffPPTotal_at_four_widths`,
`lookupPP_cxTable_is_the_only_table_term`); `ctxOf` has no array channel, which would make the
column hollow. Then the column, the first with a real table on both channels: the geometric sums
(`ppGeomFwd`, `ppGeomRev`, `lookupPPCost`), the rule for a `for` over a body
(`cost_forRange_body_sum`), the AND-tree and its measurement-based uncompute at abstract width
(`gPowerProduct_elab_cost`, `gPowerProductRelease_elab_cost`), the circuit half with the table on
the `ArrEnv` channel (`gLookupPP_elab_cost`), the spec half in a context that carries the table
(`gCtxPP`, `toffLk_evalF`, `cliffLk_evalF`), the weld (`gLookupPP_R_count_parsed_holds`) and the
controls.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §19 **`lookupPP` — THE COST MODEL IS MEASURED AND EXACT.  THE BLOCKER IS THE ARRAY
CHANNEL, AND IT WOULD MAKE THE COLUMN *HOLLOW*, NOT FALSE.**

**DATED 2026-08-25.  RE-MEASURE BEFORE QUOTING.**

`lookupPP` is the gate for seven of the twelve columns still open (`gLoop1`, `gLoop3Step`,
`gLoop4Step`, `gUnloop3Step` and the three loops over them), so it is the next one to close and
this section is what the next agent should start from.  **The obstacle is NOT a missing loop
rule and NOT the arithmetic.**  Both are measured below and both come out exact:

    powerProduct(k)         cliff = k + 1                 toff = 2^k − k − 1 = toffLk(k)
    powerProductRelease(k)  cliff = 5·(2^k − k − 1) + k+1 meas = 2^k − k − 1
    ⇒ lookupPP(a) cliff    = cliffPPTotal(a) + cxTable(a, W, tOff)   = cliffLk(a, W, tOff)

with `cliffPPTotal(k) = 5·(2^k − k − 1) + 2k + 2` — the artifact's own `define`, matched at four
widths in `lookupPP_cliffPPTotal_at_four_widths` below with **no table**, and at three widths WITH
a table in `lookupPP_cxTable_is_the_only_table_term`.

**WHAT ACTUALLY BLOCKS IT: `ctxOf` HAS NO ARRAY CHANNEL.**  `cxTable(a, W, tOff)` is
`Σ s < 2^a . popCountBelow(W, Tanf[tOff + s])` — the ONLY `resource` term in this file that reads
an ARRAY.  The spec side reads it through `Ctx.lookupArr`, the circuit side through the
elaborator's `ArrEnv`, and `ctxOf` (`QParamBinding.lean:140`) builds a `Ctx` with
`arrs := []` — there is no argument by which a table can enter.  `ctxOf_has_no_array_channel`
below is that, as a theorem.

**AND THAT IS WHY A COLUMN PROVED AT A `ctxOf` CONTEXT WOULD BE GREEN AND WORTHLESS.**  With
`arrs = []` the spec's `Tanf[·]` reads `0`, so `cxTable` reads `0`; with `aenv = []` the circuit's
`GExpr.idx "Tanf" _` also reads `0`, so `Nat.testBit 0 j` is false and **not one CX of the table
fires**.  Both sides agree — on the empty table.  `lookupPP_table_is_load_bearing` measures the
gap that agreement hides: at `a = 3, W = 5, tOff = 0` a real table costs **40** Cliffords where the
empty one costs **28**, and `Σ_{s<8} popCount(s,5) = 12` is exactly the difference.

⇒ THE NEXT AGENT SHOULD NOT PROVE `lookupPP` AT `ctxOf`.  Either extend `ctxOf` with an array
argument (rail work, `QParamBinding.lean`, not this file's to edit), or state the column at
`{ ctxOf … with arrs := [("Tanf", …)] }` **paired with the matching `ArrEnv`**, and ship a control
that the two channels carry the same table.  A column that does neither is the
`green-and-dead` pattern with extra steps. -/

/-- `powerProduct`'s cliffords are `k+1` and its Toffolis are `toffLk(k) = 2^k − k − 1`, at four
    widths.  MEASURED ON THE ELABORATE, not asserted from the `.prog` text. -/
theorem powerProduct_cost_at_four_widths :
    Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 1, .lit 0, .lit 100] MapExpr.idM))
      = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 2, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 3 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 3, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 5 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `powerProductRelease`'s cell is `H ⨾ measure ⨾ when c[…]: (ctrl Rz(_,0) ⨾ X)` — `1 + 3 + 1`
    Cliffords, the `3` being `crzCost 0`, the frozen leaf price `256e8a20` corrected.  So the
    release is `5·(2^k − k − 1) + k + 1` Cliffords and `2^k − k − 1` measurements. -/
theorem powerProductRelease_cost_at_four_widths :
    Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 1, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 2, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 8, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 3, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 24, meas := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 4, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 60, meas := 11 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`lookupPP` MINUS ITS TABLE IS `cliffPPTotal`, EXACTLY, AT FOUR WIDTHS**:
    `4, 11, 28, 65` against `5·(2^k−k−1) + 2k + 2 = 4, 11, 28, 65`.  THIS IS THE MEASUREMENT
    THAT SAYS THE ARITHMETIC IS NOT THE BLOCKER. -/
theorem lookupPP_cliffPPTotal_at_four_widths :
    (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 1, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { cliff := 4 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 2, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 7, toff := 1, cliff := 11, meas := 1 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 28, toff := 4, cliff := 28, meas := 4 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 4, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 77, toff := 11, cliff := 65, meas := 11 })
  ∧ (∀ k ∈ [1, 2, 3, 4], 5 * (2 ^ k - k - 1) + 2 * k + 2
        = [4, 11, 28, 65][[1, 2, 3, 4].idxOf k]!) :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- **`ctxOf` CANNOT CARRY A TABLE.**  Every `Ctx` this file builds has `arrs = []`, so every
    array read in a `resource` line reads `0`.  Stated at two of this file's own contexts so a
    change to `ctxOf` moves this line. -/
theorem ctxOf_has_no_array_channel (dim D cl md w g : Nat) :
    (gCtxD dim D cl md).arrs = [] ∧ (gCtxQ dim w g).arrs = []
  ∧ (gCtxD dim D cl md).lookupArr "Tanf" 7 = 0
  ∧ (gCtxQ dim w g).lookupArr "Tanf" 7 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **THE TABLE IS LOAD-BEARING, AND THE EMPTY ONE HIDES IT.**  At `a = 3, W = 5, tOff = 0`
    with `Tanf i = i`, `lookupPP` costs `40` Cliffords; with no table at all it costs `28`.  The
    `12` between them is `Σ_{s<8} popCount(s, 5)` — `cxTable(3, 5, 0)`, to the unit.  ⇒ a column
    proved with `aenv = []` and `arrs = []` would be TRUE and would test NOTHING. -/
theorem lookupPP_table_is_load_bearing :
    Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 40, meas := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 28, meas := 4 }
  ∧ (∑ s ∈ Finset.range 8, popCount s 5) = 12
  ∧ 28 + (∑ s ∈ Finset.range 8, popCount s 5) = 40 :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- …and the same at two more widths, so the `12` is not a coincidence of one table:
    `Σ_{s<2} popCount(s,5) = 1` and `Σ_{s<4} popCount(s,5) = 4`, against `5 − 4` and `15 − 11`. -/
theorem lookupPP_cxTable_is_the_only_table_term :
    Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 1, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { cliff := 5 }
  ∧ Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 2, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 7, toff := 1, cliff := 15, meas := 1 }
  ∧ (∑ s ∈ Finset.range 2, popCount s 5) = 1
  ∧ (∑ s ∈ Finset.range 4, popCount s 5) = 4 :=
  ⟨rfl, rfl, by decide, by decide⟩


/-! ## §20 **`lookupPP` — THE FOURTEENTH COLUMN, AND THE FIRST WITH A REAL TABLE ON BOTH
CHANNELS.  §19's BLOCKER IS DISSOLVED WITHOUT TOUCHING `ctxOf`.**

**2026-08-25.**  §19 above measured this gadget's cost model exactly and named the obstacle:
`Binding.ctxOf` builds `arrs := []`, so a column proved at a plain `ctxOf` context reads
`Tanf[·] = 0` on the SPEC side; with `aenv = []` the CIRCUIT's `GExpr.idx` reads `0` too, and the
two agree ON THE EMPTY TABLE.  `lookupPP_table_is_load_bearing` measured the `12` Cliffords that
agreement hides.

**THE ROUTE TAKEN IS THE SECOND ONE §19 NAMES**, and it needs no rail edit: the column is stated
at `{ ctxOf … with arrs := [("Tanf", …)] }` PAIRED with the matching `ArrEnv`, both generated from
ONE `tb : ℕ → ℕ`.  `gLookupPP_channels_carry_one_table` is the control that the ℂ-valued spec
channel and the ℕ-valued circuit channel carry the SAME table — two obligations, deliberately not
one — and `gLookupPP_column_is_not_table_blind` is the numeric proof that the claim MOVES with the
table (`40` against `28` at `a = 3, W = 5, tOff = 0`).

**NOTHING IN §19's MEASUREMENT IS RETRACTED.**  The arithmetic came out exactly as §19 said it
would; what §19 did not see is that the `arrs` field is writable AT THE LANE, so `ctxOf`'s hole
never had to be filled to state the column honestly.  A `ctxOf`-only column would still have been
green and worthless; that verdict stands, and §19's numbers stay as the evidence for it.

`powerProduct` and `powerProductRelease` are proved at **ABSTRACT** width here, not at the four
literal widths §19 pinned — each is a NESTED loop whose INNER bound is `2^i`, priced by §15a's
BOUNDED rule twice over with the geometric sums `ppGeomFwd` / `ppGeomRev` in between.  **No new
induction**: `cost_unrollAsc_sum_bdd` carries both levels, and §12b's `gMaskCell` /
`gSum_testBit_eq_popCount` are the table loop's cell and sum unchanged.

`specCostOK` constrains FIVE keys and **all five are proved here** (`toffoli` / `t` / `clifford` /
`rot` / `meas`).  `depth` / `width` / `ops` / `qubits` are not constrained by `specCostOK` at all.

FAITHFULNESS: `lookupPP`'s `clifford` line is the ONLY `resource` term in `Gidney2025.prog`
that reads an ARRAY.  Gidney 2025 publishes Toffolis and qubits only (`tbl:logical-costs`), so the
`clifford` agreement here is an INTERNAL-CONSISTENCY theorem — circuit against our own line — and
must not be described as paper agreement.  The `toffoli` line `toffLk(a) = 2^a − a − 1` IS the
paper's unary-iteration lookup Toffoli count. -/


qparmspec_def gLkReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "lookupPP"

/-! ### §20a THE ARITHMETIC — two geometric sums, both with a ℕ-monus side condition -/

theorem pp_lt_two_pow (m : Nat) : m < 2 ^ m := Nat.lt_two_pow_self

theorem ppGeomFwd : ∀ m : Nat, ∑ u ∈ Finset.range m, (2 ^ (u + 1) - 1) = 2 ^ (m + 1) - 2 - m := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      have h1 : p + 1 < 2 ^ (p + 1) := pp_lt_two_pow (p + 1)
      have h2 : 2 ^ (p + 1 + 1) = 2 ^ (p + 1) + 2 ^ (p + 1) := by ring
      rw [Finset.sum_range_succ, ih]
      omega

theorem ppGeomRev : ∀ n : Nat, ∑ j ∈ Finset.range n, (2 ^ j - 1) = 2 ^ n - 1 - n := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      have h1 : p < 2 ^ p := pp_lt_two_pow p
      have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
      rw [Finset.sum_range_succ, ih]
      omega

/-! ### §20b THE COST WITNESSES -/

def ppCost (k : Nat) : Cost :=
  { t := 7 * (2 ^ k - k - 1), toff := 2 ^ k - k - 1, cliff := k + 1 }

def ppRelCost (k : Nat) : Cost :=
  { cliff := 5 * (2 ^ k - k - 1) + k + 1, meas := 2 ^ k - k - 1 }

def cxTableN (a W tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ s ∈ Finset.range (2 ^ a), popCount (tb (tOff + s)) W

def lookupPPCost (a W tOff : Nat) (tb : Nat → Nat) : Cost :=
  { t := 7 * (2 ^ a - a - 1), toff := 2 ^ a - a - 1
  , cliff := 5 * (2 ^ a - a - 1) + 2 * a + 2 + cxTableN a W tOff tb
  , meas := 2 ^ a - a - 1 }

/-! ### §20c THE REUSABLE `for`-OVER-A-BODY RULE -/

theorem cost_forRange_body_sum {aenv : ArrEnv} (lenv : VarEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (cell : Circ) (x : Nat → Cost) (nv : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval env aenv + k) :: env) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 1) env (Circ.forRange v lo hi cell)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  rw [FormalRV.QParam.elab_forRange gGadgets aenv f env v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ### §20d THE LEAF PRICES AT THE ELABORATE -/

theorem cost_elab_X {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.X q)).costN? 0 lenv aenv = some { cliff := 1 } := rfl

theorem cost_elab_CX {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (a b : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.CX a b)).costN? 0 lenv aenv
      = some { cliff := 1 } := rfl

theorem cost_elab_CCX {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (a b c : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.CCX a b c)).costN? 0 lenv aenv
      = some { t := 7, toff := 1 } := rfl

/-- the release cell — `H ⨾ measure ⨾ when c[…]: (ctrl Rz(_,0) ⨾ X)` — is `5` Cliffords and one
    measurement, at ANY wire expressions.  The `3` inside is `crzCost 0`, the frozen leaf price. -/
theorem cost_elab_release_cell {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat)
    (e1 e2 e3 e4 e5 e6 e7 : GExpr) :
    (elabAt gGadgets aenv (f + 6) env
        (Circ.seq (Circ.H e1)
          (Circ.seq (Circ.measure e2 e3)
            (Circ.cif e4
              (Circ.seq (Circ.ctrl e5 (Circ.Rz e6 (.lit 0))) (Circ.X e7)))))).costN? 0 lenv aenv
      = some { cliff := 5, meas := 1 } := rfl

/-! ### §20e `powerProduct` — THE AND-TREE, AT ABSTRACT WIDTH -/

theorem gPowerProduct_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProduct" = some d
      ∧ d.params = ["k", "addrBase", "ppBase"]
      ∧ d.body =
          Circ.seq (Circ.X (.var "ppBase"))
            (Circ.seq (Circ.CX (.var "addrBase") (GExpr.add (.var "ppBase") (.lit 1)))
              (Circ.forRange "i" (.lit 1) (.var "k")
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "addrBase") (.var "i"))
                    (GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "i"))))
                  (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                    (Circ.CCX (GExpr.add (.var "ppBase") (.var "S"))
                      (GExpr.add (.var "addrBase") (.var "i"))
                      (GExpr.add (GExpr.add (.var "ppBase") (.var "S"))
                        (GExpr.pow (.lit 2) (.var "i")))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- outer trip `u` of `powerProduct` binds `i = 1 + u`: one `CX` and `2^(u+1) − 1` Toffolis. -/
def ppTrip (u : Nat) : Cost :=
  { t := (2 ^ (u + 1) - 1) * 7, toff := 2 ^ (u + 1) - 1, cliff := 1 }

set_option maxHeartbeats 1000000 in
theorem gPowerProduct_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE abE pbE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) (hk : 1 ≤ kv) :
    (elabAt gGadgets aenv (f + 7) eenv
        (Circ.call "powerProduct" [kE, abE, pbE] m)).costN? 0 lenv aenv
      = some (ppCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPowerProduct_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, abE, pbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq (Circ.X (.lit (pbE.eval eenv aenv)))
          (Circ.seq (Circ.CX (.lit (abE.eval eenv aenv))
              (GExpr.add (.lit (pbE.eval eenv aenv)) (.lit 1)))
            (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
              (Circ.seq
                (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
                  (GExpr.add (.lit (pbE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
                (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                  (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
                    (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                      (GExpr.pow (.lit 2) (.var "i")))))))) := by
    rw [hparams, hbody]; rfl
  rw [show f + 7 = (f + 6) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 6) eenv hfind [kE, abE, pbE] hm (by decide),
      hsub,
      show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_seq]
  -- the outer loop, trip by trip
  have houter : (elabAt gGadgets aenv (f + 4) eenv
      (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
        (Circ.seq
          (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
            (GExpr.add (.lit (pbE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
          (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
            (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
              (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
              (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                (GExpr.pow (.lit 2) (.var "i")))))))).costN? 0 lenv aenv
      = some { t     := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).t
             , toff  := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).toff
             , cliff := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).cliff
             , rot   := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).rot
             , meas  := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).meas } := by
    refine cost_forRange_body_sum lenv (f + 3) eenv "i" (.lit 1) (.lit (kE.eval eenv aenv)) _
      ppTrip (kv - 1) (by simp [nexpr_eval, hkE]) ?_
    intro u _
    -- the inner loop is a CONSTANT-cell `for` of `2^(1+u) − 1` trips
    have hbind : ((GExpr.pow (.lit 2) (.var "i")).eval
        (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) aenv)
          - ((GExpr.lit 1).eval (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) aenv)
        = 2 ^ (u + 1) - 1 := by
      simp [nexpr_eval, Nat.add_comm]
    have hinner := cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) "S" (.lit 1)
      (GExpr.pow (.lit 2) (.var "i"))
      (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
        (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
        (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
          (GExpr.pow (.lit 2) (.var "i"))))
      (fun _ => { t := 7, toff := 1 }) (2 ^ (u + 1) - 1) hbind
      (fun k _ => cost_elab_CCX lenv _ f _ _ _)
    rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_seq]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_elab_CX lenv _ (f + 1) _ _) hinner) ?_
    congr 1
    simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppTrip, Cost.mk.injEq,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (cost_elab_X lenv eenv (f + 4) _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (cost_elab_CX lenv eenv (f + 3) _ _) houter)) ?_
  have hsum : ∑ u ∈ Finset.range (kv - 1), (2 ^ (u + 1) - 1) = 2 ^ kv - kv - 1 := by
    have h := ppGeomFwd (kv - 1)
    have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
    rw [show kv - 1 + 1 = kv from by omega] at h
    omega
  congr 1
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppCost, ppTrip, Cost.mk.injEq,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul, hsum]
  refine ⟨by omega, by omega, by omega, by simp, by simp⟩

/-! ### §20f `powerProductRelease` — THE MEASUREMENT-BASED UNCOMPUTE, AT ABSTRACT WIDTH

The body is written ONCE, as a function of its four argument expressions, so the parse pin
(`_defines`, at the parameter VARIABLES) and the substitution lemma (at LITERALS) are the same
term and cannot drift apart. -/

/-- the parsed body of `powerProductRelease`, as a function of `k / addrBase / ppBase / cb`. -/
def ppRelBody (K AB PB CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) K
      (Circ.forRange "S" (.lit 1)
        (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))
        (Circ.seq
          (Circ.H (GExpr.add (GExpr.add PB (.var "S"))
            (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))))
          (Circ.seq
            (Circ.measure
              (GExpr.add (GExpr.add PB (.var "S"))
                (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i"))))
              (GExpr.add
                (GExpr.sub
                  (GExpr.add CB
                    (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                      (GExpr.pow (.lit 2) (GExpr.sub K (.var "i")))))
                  (.var "i"))
                (GExpr.sub (.var "S") (.lit 1))))
            (Circ.cif
              (GExpr.add
                (GExpr.sub
                  (GExpr.add CB
                    (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                      (GExpr.pow (.lit 2) (GExpr.sub K (.var "i")))))
                  (.var "i"))
                (GExpr.sub (.var "S") (.lit 1)))
              (Circ.seq
                (Circ.ctrl (GExpr.add PB (.var "S"))
                  (Circ.Rz (GExpr.sub (GExpr.sub (GExpr.add AB K) (.lit 1)) (.var "i")) (.lit 0)))
                (Circ.X (GExpr.add (GExpr.add PB (.var "S"))
                  (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))))))))))
    (Circ.seq
      (Circ.forRange "i" (.lit 0) K
        (Circ.CX (GExpr.add AB (.var "i")) (GExpr.add PB (GExpr.pow (.lit 2) (.var "i")))))
      (Circ.X PB))

theorem gPowerProductRelease_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProductRelease" = some d
      ∧ d.params = ["k", "addrBase", "ppBase", "cb"]
      ∧ d.body = ppRelBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- outer trip `u`: `2^(k−1−u) − 1` release cells, each `5` Cliffords and one measurement. -/
def ppRelTrip (k u : Nat) : Cost :=
  { cliff := (2 ^ (k - 1 - u) - 1) * 5, meas := (2 ^ (k - 1 - u) - 1) * 1 }

/-- `Σ_{u<k} (2^(k−1−u) − 1) = 2^k − 1 − k` — the reflected geometric sum. -/
theorem ppRelSum (k : Nat) : ∑ u ∈ Finset.range k, (2 ^ (k - 1 - u) - 1) = 2 ^ k - 1 - k := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) k, ppGeomRev k]

set_option maxHeartbeats 1000000 in
theorem gPowerProductRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE abE pbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt gGadgets aenv (f + 13) eenv
        (Circ.call "powerProductRelease" [kE, abE, pbE, cbE] m)).costN? 0 lenv aenv
      = some (ppRelCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPowerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, abE, pbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = ppRelBody (.lit (kE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 13 = (f + 12) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 12) eenv hfind [kE, abE, pbE, cbE] hm
        (by decide),
      hsub, ppRelBody,
      show f + 12 = (f + 11) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = (f + 10) + 1 from rfl]
  -- the RELEASE loop
  have hrel : (elabAt gGadgets aenv ((f + 10) + 1) eenv
      (Circ.forRange "i" (.lit 0) (.lit (kE.eval eenv aenv))
        (Circ.forRange "S" (.lit 1)
          (GExpr.pow (.lit 2)
            (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i")))
          (Circ.seq
            (Circ.H (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
              (GExpr.pow (.lit 2)
                (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i")))))
            (Circ.seq
              (Circ.measure
                (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                  (GExpr.pow (.lit 2)
                    (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i"))))
                (GExpr.add
                  (GExpr.sub
                    (GExpr.add (.lit (cbE.eval eenv aenv))
                      (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                        (GExpr.pow (.lit 2)
                          (GExpr.sub (.lit (kE.eval eenv aenv)) (.var "i")))))
                    (.var "i"))
                  (GExpr.sub (.var "S") (.lit 1))))
              (Circ.cif
                (GExpr.add
                  (GExpr.sub
                    (GExpr.add (.lit (cbE.eval eenv aenv))
                      (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                        (GExpr.pow (.lit 2)
                          (GExpr.sub (.lit (kE.eval eenv aenv)) (.var "i")))))
                    (.var "i"))
                  (GExpr.sub (.var "S") (.lit 1)))
                (Circ.seq
                  (Circ.ctrl (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (Circ.Rz (GExpr.sub (GExpr.sub
                      (GExpr.add (.lit (abE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
                      (.lit 1)) (.var "i")) (.lit 0)))
                  (Circ.X (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (GExpr.pow (.lit 2)
                      (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1))
                        (.var "i")))))))))))).costN? 0 lenv aenv
      = some { t     := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).t
             , toff  := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).toff
             , cliff := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).cliff
             , rot   := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).rot
             , meas  := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).meas } := by
    refine cost_forRange_body_sum lenv (f + 10) eenv "i" (.lit 0) (.lit (kE.eval eenv aenv)) _
      (ppRelTrip kv) kv (by simp [nexpr_eval, hkE]) ?_
    intro u _
    have hbind : ((GExpr.pow (.lit 2)
          (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i"))).eval
            (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) aenv)
          - ((GExpr.lit 1).eval (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) aenv)
        = 2 ^ (kv - 1 - u) - 1 := by
      simp [nexpr_eval, hkE]
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 9)
      (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) "S" (.lit 1) _ _
      (fun _ => ({ cliff := 5, meas := 1 } : Cost)) (2 ^ (kv - 1 - u) - 1) hbind
      (fun j _ => cost_elab_release_cell lenv _ (f + 3) _ _ _ _ _ _ _)) ?_
    congr 1
    simp only [ppRelTrip, Cost.mk.injEq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp
  -- the two un-copy pieces
  have hcx : (elabAt gGadgets aenv (f + 10) eenv
      (Circ.forRange "i" (.lit 0) (.lit (kE.eval eenv aenv))
        (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
          (GExpr.add (.lit (pbE.eval eenv aenv))
            (GExpr.pow (.lit 2) (.var "i")))))).costN? 0 lenv aenv
      = some { cliff := kv } := by
    refine Eq.trans (cost_forRange_body_sum lenv (f + 9) eenv "i" (.lit 0)
      (.lit (kE.eval eenv aenv)) _ (fun _ => ({ cliff := 1 } : Cost)) kv
      (by simp [nexpr_eval, hkE]) (fun j _ => cost_elab_CX lenv _ (f + 8) _ _)) ?_
    congr 1
    simp
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hrel
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hcx (cost_elab_X lenv eenv (f + 9) _))) ?_
  congr 1
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppRelCost, ppRelTrip, Cost.mk.injEq,
    ← Finset.sum_mul, ppRelSum kv]
  have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
  refine ⟨by simp, by simp, by omega, by simp, by omega⟩

/-! ### §20g `lookupPP` — THE CIRCUIT HALF, WITH THE TABLE ON THE `ArrEnv` CHANNEL -/

/-- the parsed body of `lookupPP`, written once as a function of its eight arguments. -/
def lookupPPBody (A W AB PB PosB PosS TOff CB : GExpr) : Circ :=
  Circ.seq (Circ.call "powerProduct" [A, AB, PB] MapExpr.idM)
    (Circ.seq
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) A)
        (Circ.forRange "jOut" (.lit 0) W
          (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add TOff (.var "S"))) (.var "jOut"))
            (Circ.CX (GExpr.add PB (.var "S"))
              (GExpr.add PosB (GExpr.mul PosS (.var "jOut"))))
            Circ.skip)))
      (Circ.call "powerProductRelease" [A, AB, PB, CB] MapExpr.idM))

theorem gLookupPP_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "lookupPP" = some d
      ∧ d.params = ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff", "cb"]
      ∧ d.body = lookupPPBody (.var "a") (.var "W") (.var "addrBase") (.var "ppBase")
          (.var "posBase") (.var "posStride") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- **THE TABLE `for`, AT ABSTRACT WIDTH AND AT A REAL TABLE.**  Trip `S` fires one `CX` per set
    bit of `Tanf[tOff+S]` below `W`; §12b's `gMaskCell` is exactly that cell and
    `gSum_testBit_eq_popCount` exactly that sum. -/
theorem gLookupPP_table_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv pbv posbv possv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
          (Circ.forRange "jOut" (.lit 0) (.lit Wv)
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S"))) (.var "jOut"))
              (Circ.CX (GExpr.add (.lit pbv) (.var "S"))
                (GExpr.add (.lit posbv) (GExpr.mul (.lit possv) (.var "jOut"))))
              Circ.skip)))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 2) eenv "S" (.lit 0)
    (GExpr.pow (.lit 2) (.lit av)) _
    (fun s => ({ cliff := popCount (tb (tv + s)) Wv } : Cost)) (2 ^ av)
    (by simp [nexpr_eval]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "jOut" (.lit 0) (.lit Wv) _
      (gMaskCell (tb (tv + s))) Wv (by simp [nexpr_eval]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, nexpr_eval, haenv, hb]
        rw [show f + 1 = f + 1 from rfl, FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq,
            gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => exact cost_elab_CX lenv _ g _ _
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, nexpr_eval, haenv, hb]
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using gSum_testBit_eq_popCount (tb (tv + s)) Wv
  · congr 1
    simp [cxTableN]

set_option maxHeartbeats 1000000 in
theorem gLookupPP_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE WE abE pbE posbE possE tE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (av Wv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (haE : aE.eval eenv aenv = av) (hWE : WE.eval eenv aenv = Wv)
    (htE : tE.eval eenv aenv = tv) (ha : 1 ≤ av) :
    (elabAt gGadgets aenv (f + 16) eenv
        (Circ.call "lookupPP" [aE, WE, abE, pbE, posbE, possE, tE, cbE] m)).costN? 0 lenv aenv
      = some (lookupPPCost av Wv tv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLookupPP_defines
  have hsub : d.body.substE (d.params.zip
      ([aE, WE, abE, pbE, posbE, possE, tE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = lookupPPBody (.lit (aE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (posbE.eval eenv aenv))
          (.lit (possE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 16 = (f + 15) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 15) eenv hfind
        [aE, WE, abE, pbE, posbE, possE, tE, cbE] hm (by decide),
      hsub, lookupPPBody,
      show f + 15 = (f + 14) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = (f + 13) + 1 from rfl]
  have hpp := gPowerProduct_elab_cost (aenv := aenv) eenv lenv (f + 7)
    (.lit (aE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
    MapExpr.idM rfl av (by simpa using haE) ha
  have htab := gLookupPP_table_cost (aenv := aenv) eenv lenv (f + 10) av Wv tv
    (pbE.eval eenv aenv) (posbE.eval eenv aenv) (possE.eval eenv aenv) tb haenv
  have hrel := gPowerProductRelease_elab_cost (aenv := aenv) eenv lenv f
    (.lit (aE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) MapExpr.idM rfl av (by simpa using haE)
  rw [haE, hWE, htE] at *
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hpp
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq htab hrel)) ?_
  congr 1
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppCost, ppRelCost, lookupPPCost,
    Cost.mk.injEq]
  refine ⟨by omega, by omega, by omega, trivial, by omega⟩

/-! ### §20h THE SPEC HALF — AND THE CONTEXT THAT CARRIES THE TABLE

§19 named the blocker: `Binding.ctxOf` builds `arrs := []`, so a column proved at a plain
`ctxOf` context reads `Tanf[·] = 0` and asserts a SMALLER number.  This context is `ctxOf` PLUS the
table, and `gLookupPP_column_carries_one_table` below is the control that the SPEC channel
(`Ctx.arrs`, ℂ-valued) and the CIRCUIT channel (`ArrEnv`, ℕ-valued) carry the SAME `tb`. -/

noncomputable def gCtxPP (dim a W tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("a", a), ("W", W), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxPP_vars (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("a", ((a : ℕ) : ℂ)), ("W", ((W : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxPP_arr (dim a W tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxPP dim a W tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxPP]

theorem look_ppA (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "a" = ((a : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem look_ppW (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "W" = ((W : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem look_ppT (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem toN_of_natCast (n : Nat) : toN (((n : ℕ) : ℂ)) = n := by simp [toN, toI_natCast]

theorem gCxTable_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cxTable") = some ("cxTable", d)
      ∧ d.params = ["a", "W", "tOff"]
      ∧ d.body = SExpr.sum "s" (SExpr.pow (.lit 2) (.var "a"))
          (SExpr.app "popCountBelow"
            [.var "W", SExpr.idx "Tanf" (SExpr.add (.var "tOff") (.var "s"))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffLk_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffLk") = some ("toffLk", d)
      ∧ d.params = ["a"]
      ∧ d.body = SExpr.sub (SExpr.sub (SExpr.pow (.lit 2) (.var "a")) (.var "a")) (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffPPTotal_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffPPTotal") = some ("cliffPPTotal", d)
      ∧ d.params = ["k"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.mul (.lit 5)
              (SExpr.sub (SExpr.sub (SExpr.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1)))
            (SExpr.mul (.lit 2) (.var "k")))
          (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffLk_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffLk") = some ("cliffLk", d)
      ∧ d.params = ["a", "W", "tOff"]
      ∧ d.body = SExpr.add (SExpr.app "cliffPPTotal" [.var "a"])
          (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **`cxTable(a, W, tOff)` READS THE TABLE.**  The ONE `resource` term in this file that
    consults an array; `harr` is the only place the lane's `tb` enters the SPEC side. -/
theorem cxTable_app_value (F : Nat) (c : Ctx) (AE WE TE : SExpr) (av Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 2) c AE = ((av : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 2) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cxTable" [AE, WE, TE])
      = ((cxTableN av Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCxTable_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 2) c d [AE, WE, TE] with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hA]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 2) c "cxTable" "cxTable" [AE, WE, TE] d "s"
    _ _ (2 ^ av) (fun s => popCount (tb (tv + s)) Wv) hfind hbody ?_ ?_) ?_
  · rw [← hc1, evalF_pow_nat gDefs (F + 2) c1 _ _ 2 av (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, hva])]
    exact toN_of_natCast _
  · intro i _
    have hsW : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hvW]; simp [Ctx.lookupVar]
    have hsT : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hvT]; simp [Ctx.lookupVar]
    have hss : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "s" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hsarr : ∀ j, (c1.withVar "s" ((i : ℕ) : ℂ)).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) :=
      fun j => harr1 j
    rw [← hc1, show F + 2 = F + 2 from rfl]
    refine gPopCountBelow_app_value F _ (.var "W")
      (SExpr.idx "Tanf" (SExpr.add (.var "tOff") (.var "s"))) Wv (tb (tv + i))
      (by rw [evalF_var_any, hsW]) ?_
    rw [evalF_idx_any, evalF_add_nat gDefs (F + 1) _ _ _ tv i
        (by rw [evalF_var_any, hsT]) (by rw [evalF_var_any, hss]),
      show toN (((tv + i : ℕ) : ℂ)) = tv + i from toN_of_natCast _]
    exact hsarr (tv + i)
  · rw [cxTableN]

/-- `toffLk(a) = 2^a − a − 1`, with the two ℕ-monus side conditions discharged from `a < 2^a`. -/
theorem toffLk_evalF (dim a W tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxPP dim a W tOff tb) (.app "toffLk" [.var "a"])
      = ((2 ^ a - a - 1 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffLk_lookup
  have h1 : a < 2 ^ a := pp_lt_two_pow a
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxPP dim a W tOff tb) "toffLk" "toffLk" [SExpr.var "a"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { gCtxPP dim a W tOff tb with vars :=
      (["a"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs 63 (gCtxPP dim a W tOff tb) e)))
        ++ (gCtxPP dim a W tOff tb).vars } with hc1
  have hva : c1.lookupVar "a" = ((a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  rw [evalF_sub_nat gDefs 63 c1 _ _ (2 ^ a - a) 1 (by omega)
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ a) a (by omega)
        (evalF_pow_nat gDefs 63 c1 _ _ 2 a (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hva]))
        (by rw [evalF_var_any, hva]))
      (evalF_lit_any _ _ _ _)]

/-- **`cliffLk(a, W, tOff)` = `cliffPPTotal(a) + cxTable(a, W, tOff)`, AT A REAL TABLE.** -/
theorem cliffLk_evalF (dim a W tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxPP dim a W tOff tb)
        (.app "cliffLk" [.var "a", .var "W", .var "tOff"])
      = (((lookupPPCost a W tOff tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffLk_lookup
  obtain ⟨dp, hfindp, hparamsp, hbodyp⟩ := gCliffPPTotal_lookup
  have h1 : a < 2 ^ a := pp_lt_two_pow a
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxPP dim a W tOff tb) "cliffLk" "cliffLk"
        [SExpr.var "a", SExpr.var "W", SExpr.var "tOff"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxPP dim a W tOff tb with vars :=
      (["a", "W", "tOff"].zip ([SExpr.var "a", SExpr.var "W", SExpr.var "tOff"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxPP dim a W tOff tb) e)))
        ++ (gCtxPP dim a W tOff tb).vars } with hc1
  have hva : c1.lookupVar "a" = ((a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have hvW : c1.lookupVar "W" = ((W : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have hvT : c1.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact gCtxPP_arr dim a W tOff tb
  -- the table half
  have hcx : SExpr.evalF gDefs 63 c1 (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"])
      = ((cxTableN a W tOff tb : ℕ) : ℂ) :=
    cxTable_app_value 60 c1 _ _ _ a W tOff tb harr1
      (by rw [evalF_var_any, hva]) (by rw [evalF_var_any, hvW]) (by rw [evalF_var_any, hvT])
  -- the table-free half
  have hpp : SExpr.evalF gDefs 63 c1 (SExpr.app "cliffPPTotal" [.var "a"])
      = ((5 * (2 ^ a - a - 1) + 2 * a + 2 : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app_any gDefs 62 c1 "cliffPPTotal" "cliffPPTotal" [SExpr.var "a"] dp hfindp,
        hparamsp, hbodyp]
    set c2 : Ctx := { c1 with vars :=
        (["k"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs 62 c1 e))) ++ c1.vars }
      with hc2
    have hvk : c2.lookupVar "k" = ((a : ℕ) : ℂ) := by
      have hstep : c2.lookupVar "k" = SExpr.evalF gDefs 62 c1 (SExpr.var "a") := rfl
      rw [hstep, evalF_var_any, hva]
    rw [evalF_add_nat gDefs 62 c2 _ _ (5 * (2 ^ a - a - 1) + 2 * a) 2
        (evalF_add_nat gDefs 62 c2 _ _ (5 * (2 ^ a - a - 1)) (2 * a)
          (evalF_mul_nat gDefs 62 c2 _ _ 5 (2 ^ a - a - 1) (evalF_lit_any _ _ _ _)
            (evalF_sub_nat gDefs 62 c2 _ _ (2 ^ a - a) 1 (by omega)
              (evalF_sub_nat gDefs 62 c2 _ _ (2 ^ a) a (by omega)
                (evalF_pow_nat gDefs 62 c2 _ _ 2 a (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hvk]))
                (by rw [evalF_var_any, hvk]))
              (evalF_lit_any _ _ _ _)))
          (evalF_mul_nat gDefs 62 c2 _ _ 2 a (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hvk])))
        (evalF_lit_any _ _ _ _)]
  rw [evalF_add_nat gDefs 63 c1 _ _ (5 * (2 ^ a - a - 1) + 2 * a + 2) (cxTableN a W tOff tb)
      hpp hcx]
  rw [lookupPPCost]

/-! ### §20i **THE FOURTEENTH COLUMN, WELDED** -/

theorem gLookupPP_resource_is_the_parse :
    gLkReq.resource =
      [ (ResKey.toffoli, .app "toffLk" [.var "a"])
      , (ResKey.t, .mul (.lit 7) (.app "toffLk" [.var "a"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffLk" [.var "a"])
      , (ResKey.clifford, .app "cliffLk" [.var "a", .var "W", .var "tOff"]) ] := rfl

theorem gLookupPP_R_count_parsed (dim a W tOff : Nat) (tb : Nat → Nat) :
    specCostOK gLkReq gDefs 64 (gCtxPP dim a W tOff tb) (lookupPPCost a W tOff tb) := by
  intro key val hmem
  rw [gLookupPP_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).toff) (toffLk_evalF dim a W tOff tb)
  · refine toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 (2 ^ a - a - 1) (evalF_lit_any _ _ _ _)
      (toffLk_evalF dim a W tOff tb)]
    rfl
  · refine toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).rot) ?_
    rw [evalF_lit_any]
    rfl
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).meas) (toffLk_evalF dim a W tOff tb)
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).cliff)
      (cliffLk_evalF dim a W tOff tb)

/-- **`lookupPP`'s COLUMN HOLDS** — all five constrained keys, at a REAL table carried on
    BOTH channels.  `haenv` is the circuit's obligation, `gCtxPP`'s `arrs` the spec's; they are the
    same `tb` by construction and `gLookupPP_channels_carry_one_table` says so as a theorem. -/
theorem gLookupPP_R_count_parsed_holds (dim av Wv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (aE WE abE pbE posbE possE tE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (haE : aE.eval env [("Tanf", tb)] = av) (hWE : WE.eval env [("Tanf", tb)] = Wv)
    (htE : tE.eval env [("Tanf", tb)] = tv) (ha : 1 ≤ av) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 16) env
        (Circ.call "lookupPP" [aE, WE, abE, pbE, posbE, possE, tE, cbE] m))
      gLkReq gDefs 64 (gCtxPP dim av Wv tv tb) :=
  Meaning.SpecCost.intro
    (gLookupPP_elab_cost env env off aE WE abE pbE posbE possE tE cbE m hm av Wv tv tb
      haenv haE hWE htE ha)
    (gLookupPP_R_count_parsed dim av Wv tv tb)

/-! ### §20j THE CONTROLS — the two channels, the table's weight, and the refusal -/

/-- **ONE TABLE, TWO CHANNELS.**  `Ctx.arrs` is ℂ-valued and read by `SExpr.evalF`; `ArrEnv` is
    ℕ-valued and read by `GExpr.eval`.  This says the column's two obligations are about the SAME
    `tb` — the check §19 asked for, as a theorem rather than a convention. -/
theorem gLookupPP_channels_carry_one_table (dim a W tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxPP dim a W tOff tb).lookupArr "Tanf" j
      = (((GExpr.idx "Tanf" (.lit j)).eval [] [("Tanf", tb)] : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxPP, nexpr_eval]

/-- **THE EMPTY TABLE IS A DIFFERENT NUMBER, AND THIS COLUMN IS NOT PROVED AT IT.**  §19's
    `lookupPP_table_is_load_bearing` measured `40` vs `28` on the CIRCUIT; this is the same gap on
    the SPEC side of the very cost this column asserts.  A column proved at `arrs = []` would have
    claimed `28` — true of the empty table, and false of every real one. -/
theorem gLookupPP_column_is_not_table_blind :
    (lookupPPCost 3 5 0 (fun i => i)).cliff = 40
  ∧ (lookupPPCost 3 5 0 (fun _ => 0)).cliff = 28
  ∧ (lookupPPCost 3 5 0 (fun i => i)).cliff ≠ (lookupPPCost 3 5 0 (fun _ => 0)).cliff := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lookupPPCost, cxTableN] <;> decide

/-- ANTI-VACUITY, **INSIDE `lookupPP`'s OWN `requires`**, every conjunct checked numerically at
    `a = 3, W = 5, addrBase = 5, ppBase = 8, posBase = 0, posStride = 1, tOff = 0, cb = 0,
    dim = 128`:
      `0 < a`                              → `0 < 3`            ✓
      `0 < W`                              → `0 < 5`            ✓
      `0 < posStride`                      → `0 < 1`            ✓
      `posBase + posStride·W ≤ addrBase`   → `0 + 1·5 = 5 ≤ 5`  ✓
      `addrBase + a ≤ ppBase`              → `5 + 3 = 8 ≤ 8`    ✓
      `ppBase + 2^a ≤ dim`                 → `8 + 8 = 16 ≤ 128` ✓
      `cb + 2^a − a − 1 ≤ dim`             → `0 + 4 = 4 ≤ 128`  ✓
    and the cost is NONZERO in four of the five keys — `gLookupPP_witness_cost_is_nonzero`. -/
theorem gLookupPP_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 16) []
        (Circ.call "lookupPP"
          [.lit 3, .lit 5, .lit 5, .lit 8, .lit 0, .lit 1, .lit 0, .lit 0] MapExpr.idM))
      gLkReq gDefs 64 (gCtxPP 128 3 5 0 (fun i => i)) :=
  gLookupPP_R_count_parsed_holds 128 3 5 0 (fun i => i) [] 0
    (.lit 3) (.lit 5) (.lit 5) (.lit 8) (.lit 0) (.lit 1) (.lit 0) (.lit 0) MapExpr.idM rfl
    rfl rfl rfl rfl (by norm_num)

/-- …and the witness prices to the number §19 MEASURED on the elaborate, to the unit. -/
theorem gLookupPP_witness_cost_is_nonzero :
    lookupPPCost 3 5 0 (fun i => i) = { t := 28, toff := 4, cliff := 40, meas := 4 } := by
  simp only [lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by norm_num, by norm_num, by decide, by norm_num⟩

theorem gLookupPP_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "lookupPP"
        [.lit 3, .lit 5, .lit 5, .lit 8, .lit 0, .lit 1, .lit 0, .lit 0] MapExpr.idM) = none :=
  rfl

end FormalRV.Audit.Gidney2025.ResourceProof
