/-
  FormalRV.Audit.Gidney2025.Resource.Gradient — §8-§11.

  * §8  `gGradientPrep` — the sixth column, the first with a PIECEWISE cell; §8a is the closed
        form of the sum of `rzCost j` over `j < g`.
  * §9  ⚠⚠⚠ THE ONE DEFECT THAT BLOCKED THE OTHER NINETEEN COLUMNS, **AS A THEOREM** rather
        than as a paragraph — the file's own record that the blocker was measured, not assumed.
  * §10 the adder-chain ledger, against `gGadgets`.
  * §11 ⚠ THE OPEN COLUMNS, RE-MEASURED 2026-08-25 — §7's table is stale, this one is dated.

  Split out of `Gidney2025/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS ACROSS THE LANE, AND FROM NOTHING
  ELSE.  Seventeen of them are spent across what are now module boundaries (`qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33), and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE — inside one 17,101-line file they
  were invisible.  Every statement and every proof is unchanged.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Leaves
open FormalRV.QParamSpec.BasisCostAlgebra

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

/-! ## §8 ★★★★★ `gGradientPrep` — THE SIXTH COLUMN, AND THE FIRST WITH A **PIECEWISE** CELL

★ This is the column §7 listed as blocked on "A (the `Rz`-index split)".  Blocker A is shut
(`Grover.cost_unrollAsc_sum`), and the split is handled where it belongs: not by a new loop rule,
but by evaluating the ONE sum `Σ_{j<g} rzCost j` in closed form.  `rzCost` is a FOUR-WAY match on
the index (`0 ↦ Z`, `1 ↦ S`, `2 ↦ T`, `≥3 ↦ rot`), so the cell cost is not merely varying — but the
loop rule does not care, and the arithmetic is ordinary ℕ induction on `g`.

⚠ THE LOOP RUNS THE INDICES BACKWARDS.  Trip `k` emits `Rz(_, g − k − 1)`, so the sum is over
`rzCost (g − 1 − k)`; `Finset.sum_range_reflect` is the whole of that step, and it is why the
answer is symmetric in the four cases even though the circuit is not.

★★ AND THIS IS THE COLUMN WHOSE `rot:` LINE WAS WRONG AND WAS FIXED (`cbb0902d`, `max(0, g−3)`).
The proof below is the third independent witness the artifact's own note asks for: the previous two
were a `#eval` of the elaborate and the top-level program block's agreeing line, and neither was a
theorem at abstract `g`.  ⇒ if `rot:` ever goes back to `max(0, g−2)`, `gGradientPrep_R_count_parsed`
stops closing. -/

qparmspec_def gGradPrepReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gGradientPrep"

/-- ⚠ A SECOND CONTEXT, AND IT HAD TO BE ONE.  `g` is a GADGET parameter, not a file-level `params`
    name, so it is not among the five `gCtx` binds — extending `gCtx` would have moved five `rfl`
    pins for one gadget's benefit.  Same `ctxOf gTopReq` door, same `rbase` argument as §2. -/
noncomputable def gCtxG (dim g : Nat) : Ctx := ctxOf gTopReq dim [("g", g)]

theorem gCtxG_vars (dim g : Nat) :
    (gCtxG dim g).vars = [ ("dim", ((dim : ℕ) : ℂ)), ("g", ((g : ℕ) : ℂ)) ] := rfl

theorem look_g (dim g : Nat) : (gCtxG dim g).lookupVar "g" = ((g : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxG_vars]

/-- ★ NINE keys — the widest block in this file, and the `t:`/`rot:`/`clifford:` arms are the
    three shapes (`iteCmp`, `max`, `min`) none of the five columns above exercised. -/
theorem gGradientPrep_resource_is_the_parse :
    gGradPrepReq.resource =
      [ (ResKey.toffoli, .lit 0)
      , (ResKey.t, .iteCmp CmpOp.le (.lit 3) (.var "g") (.lit 1) (.lit 0))
      , (ResKey.rot, .max (.lit 0) (.sub (.var "g") (.lit 3)))
      , (ResKey.meas, .lit 0)
      , (ResKey.clifford, .add (.var "g") (.min (.var "g") (.lit 2)))
      , (ResKey.depth, .lit 2)
      , (ResKey.width, .var "g")
      , (ResKey.ops, .mul (.lit 2) (.var "g"))
      , (ResKey.qubits, .var "g") ] := rfl

/-- `g` Hadamards, then one `Rz` at each index `0 … g−1`: two Cliffords (`Z`,`S`) where they
    exist, one `T` from index `2`, and `g − 3` genuine rotations. -/
def gradPrepCost (g : Nat) : Cost :=
  { t := if 3 ≤ g then 1 else 0, cliff := g + min g 2, rot := g - 3 }

/-! ### §8a THE CLOSED FORM OF `Σ_{j<g} rzCost j`

⚠ Ordinary ℕ induction, NOT a new cost rule: the loop rule (`cost_unrollAsc_sum`) has already run
by the time these are used, and what is left is a fold over `Finset.range`. -/

theorem rzSum_cliff : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).cliff = min g 2
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_cliff n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

theorem rzSum_t : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).t = if 3 ≤ g then 1 else 0
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_t n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

theorem rzSum_rot : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).rot = g - 3
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_rot n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | k + 3 => simp [rzCost]

theorem rzSum_toff : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).toff = 0
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_toff n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

theorem rzSum_meas : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).meas = 0
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_meas n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

/-- ★ THE REFLECTION.  The loop emits index `g − k − 1` on trip `k`, so every componentwise sum
    below is the same sum read the other way round. -/
theorem rz_reflect (F : Cost → Nat) (g : Nat) :
    ∑ k ∈ Finset.range g, F (rzCost (g - k - 1)) = ∑ j ∈ Finset.range g, F (rzCost j) := by
  have h := Finset.sum_range_reflect (fun j => F (rzCost j)) g
  simpa [Nat.sub_sub, Nat.add_comm] using h

/-! ### §8b THE SPEC HALF -/

/-- ★★★★ **`gGradientPrep`'s `resource` COLUMN HOLDS** — nine keys, five constrained, and all
    three of `iteCmp`/`max`/`min` carry content rather than being waved through as `lit 0`. -/
theorem gGradientPrep_R_count_parsed (dim g : Nat) :
    specCostOK gGradPrepReq gDefs 64 (gCtxG dim g) (gradPrepCost g) := by
  intro key val hmem
  rw [gGradientPrep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · -- t : the `if 3 ≤ g` split
    refine toI_of_natCast_eq (m := if 3 ≤ g then 1 else 0) ?_
    rw [evalF_iteCmp', evalF_lit', evalF_var', look_g, evalF_lit', evalF_lit']
    by_cases h : 3 ≤ g <;> simp [cmpHolds, h]
  · -- rot : `max(0, g − 3)`, evaluated in ℂ and read back through `toI`
    refine toI_of_natCast_eq (m := g - 3) ?_
    rw [evalF_max_any, evalF_lit_any, evalF_sub_any, evalF_var_any, evalF_lit_any, look_g]
    by_cases h : 3 ≤ g
    · have hre : ((0 : ℕ) : ℂ).re ≤ (((g : ℕ) : ℂ) - ((3 : ℕ) : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re]
        have h3 : ((3 : ℕ) : ℝ) ≤ ((g : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h3 ⊢
        linarith
      rw [if_pos hre, show ((g : ℕ) : ℂ) = (((g - 3 : ℕ) : ℕ) : ℂ) + ((3 : ℕ) : ℂ) by
            rw [← Nat.cast_add]; congr 1; omega]
      ring
    · have hre : ¬ ((0 : ℕ) : ℂ).re ≤ (((g : ℕ) : ℂ) - ((3 : ℕ) : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re, not_le]
        have h3 : ((g : ℕ) : ℝ) < ((3 : ℕ) : ℝ) := by exact_mod_cast (by omega : g < 3)
        push_cast at h3 ⊢
        linarith
      rw [if_neg hre, show (g - 3 : ℕ) = 0 from by omega]
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · -- clifford : `g + min(g, 2)`
    refine toI_of_natCast_eq (m := g + min g 2) ?_
    rw [evalF_add', evalF_min_any, evalF_var_any, evalF_lit_any, look_g]
    by_cases h : g ≤ 2
    · have hre : ((g : ℕ) : ℂ).re ≤ ((2 : ℕ) : ℂ).re := by
        simp only [Complex.natCast_re]; exact_mod_cast h
      rw [if_pos hre, Nat.min_eq_left h]
      push_cast; ring
    · have hre : ¬ ((g : ℕ) : ℂ).re ≤ ((2 : ℕ) : ℂ).re := by
        simp only [Complex.natCast_re, not_le]
        exact_mod_cast (by omega : 2 < g)
      rw [if_neg hre, Nat.min_eq_right (by omega : 2 ≤ g)]
      push_cast; ring
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

/-! ### §8c THE CIRCUIT HALF -/

theorem gGradientPrep_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gGradientPrep" = some d
      ∧ d.params = ["g", "gradBase"]
      ∧ d.body =
          (Circ.forRange "i" (.lit 0) (.var "g")
             (Circ.H (GExpr.add (GExpr.add (.var "gradBase")
                                           (GExpr.mul (.lit 3) (.var "i"))) (.lit 1)))
            ⨾ Circ.forRange "i" (.lit 0) (.var "g")
                (Circ.Rz (GExpr.add (GExpr.add (.var "gradBase")
                                               (GExpr.mul (.lit 3) (.var "i"))) (.lit 1))
                         (GExpr.sub (GExpr.sub (.var "g") (.var "i")) (.lit 1)))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- ★★★★ **THE GRADIENT STATE COSTS `{ cliff := g + min(g,2), t := [3 ≤ g], rot := g − 3 }`.**
    ⚠ Only the `g` argument is constrained; `gradBase` cannot move the vector because `Circ.costN?`
    prices by CONSTRUCTOR and never by wire — the same measured fact §6b records. -/
theorem gGradientPrep_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (gE gradBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (gv : Nat)
    (hgE : gE.eval eenv aenv = gv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.call "gGradientPrep" [gE, gradBaseE] m)).costN? 0 lenv aenv
      = some (gradPrepCost gv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gGradientPrep_defines
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1) eenv hfind
        [gE, gradBaseE] hm, hparams, hbody]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_forRange, hgE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0 ({ cliff := 1 } : Cost)
      (fun k => rfl) gv)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun k => rzCost (gv - k - 1)) (fun k => ?_) gv)) ?_
  · rw [FormalRV.QParam.elab_Rz]
    show some (rzCost _) = some (rzCost (gv - k - 1))
    congr 2
    simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, gradPrepCost,
      Cost.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [rz_reflect (fun c => c.t) gv, rzSum_t gv]; simp
    · rw [rz_reflect (fun c => c.toff) gv, rzSum_toff gv]; simp
    · rw [rz_reflect (fun c => c.cliff) gv, rzSum_cliff gv]; simp
    · rw [rz_reflect (fun c => c.rot) gv, rzSum_rot gv]; simp
    · rw [rz_reflect (fun c => c.meas) gv, rzSum_meas gv]; simp

/-! ### §8d THE COLUMN, WELDED -/

theorem gGradientPrep_R_count_parsed_holds (dim g : Nat) (env : VarEnv) (off : Nat)
    (gE gradBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (hgE : gE.eval env [] = g) :
    SpecCost env []
      (elabAt gGadgets [] (off + 4) env (Circ.call "gGradientPrep" [gE, gradBaseE] m))
      gGradPrepReq gDefs 64 (gCtxG dim g) :=
  Meaning.SpecCost.intro
    (gGradientPrep_elab_cost env env off gE gradBaseE m hm g hgE)
    (gGradientPrep_R_count_parsed dim g)

/-- ⚠ ANTI-VACUITY at a NONZERO `g` past the piecewise boundary (`g = 5`: two Cliffords, one `T`,
    two genuine rotations — every one of the four `rzCost` arms is live). -/
theorem gGradientPrep_column_is_satisfiable :
    SpecCost [("g", 5)] []
      (elabAt gGadgets [] (0 + 4) [("g", 5)]
        (Circ.call "gGradientPrep" [.var "g", .lit 0] MapExpr.idM))
      gGradPrepReq gDefs 64 (gCtxG 128 5) :=
  gGradientPrep_R_count_parsed_holds 128 5 [("g", 5)] 0 (.var "g") (.lit 0) MapExpr.idM rfl rfl

theorem gGradientPrep_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env (Circ.call "gGradientPrep" [.var "g", .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE FOUR-WAY SPLIT IS REAL, MEASURED ON THE ELABORATE.  At `g = 2` there is no `T` and no
    rotation; at `g = 5` there are both.  A cost walk that filed every `Rz` under one key would
    make these two vectors proportional, and every line above would still be green. -/
theorem gradPrep_split_is_visible :
    Circ.cost? [] []
        (elabAt gGadgets [] 4 [] (Circ.call "gGradientPrep" [.lit 2, .lit 0] MapExpr.idM))
      = some { cliff := 4 }
    ∧ Circ.cost? [] []
        (elabAt gGadgets [] 4 [] (Circ.call "gGradientPrep" [.lit 5, .lit 0] MapExpr.idM))
      = some { t := 1, cliff := 7, rot := 2 } := by
  constructor <;> rfl

/-! ## §9 ⚠⚠⚠ **THE ONE DEFECT THAT BLOCKS THE OTHER NINETEEN COLUMNS, AS A THEOREM**

**2026-08-25 — MEASURED, THEN PROVED.  IT IS NOT TWENTY BLOCKERS.  IT IS ONE, AND IT IS OURS.**

§7 lists the twenty open columns against three blockers (A varying cell, B worst-case ruling,
C the `Σ`-fold).  All three are now shut or ruled, so this file went looking for the next column
and MEASURED the circuit against the parse before writing a line of proof.  What came back was a
single arithmetic fact repeated in every unit that contains a measured-AND release:

    **our cost walk charges each release TWO Cliffords more than the artifact's `cliff*` `define`s
    do, because `Circ.ctrl q (Circ.Rz t 0)` — a `CZ` — is `crzCost 0 = { cliff := 3 }`
    (`GateLang.lean:1707`, `CZ = H·CX·H`), and every `cliff*` line here was written pricing a `CZ`
    at ONE.**

Measured on the elaborate at the shipped parse (`scripts/ProbeG25Cost.lean`), gap = 2 × releases,
at every width, with no drift — so it is a per-release CONSTANT, not a wrong exponent:

| unit | releases | ours | the `define` | gap |
|---|---|---|---|---|
| `gidneyAddNoCarry(n)` | `n−1` | `14n−15` | `cliffAdd(n) = 12n−13` | `2(n−1)` |
| `gidneyAddMeasured(n)` | `n` | `14n−6` | `cliffAddConst(W,d)`'s `12W−6` | `2n` |
| `gidneyCompare(n)` | `n` | `13n−3` | `cliffCmp(n) = 11n−3` | `2n` |
| `gidneyModAddBack(bits,p)` | `bits` | `cliffBack+2·bits` | `cliffBack = 2·pc+12·bits+2` | `2·bits` |
| `conditionalAddPNC(W,p)` | `W−1` | `+2(W−1)` | `cliffCondAdd = 2·pc+12W−13` | `2(W−1)` |
| `powerProductRelease(k)` | `2^k−k−1` | `5·rel+k+1` | `cliffPPTotal`'s `3·rel` | `2·rel` |

★★ **AND IT IS RUNG 4, NOT RUNG 1–3 — THIS IS OUR TRANSCRIPTION, AND THE PAPER PUBLISHES NO SUCH
NUMBER AT ALL.**  Checked, not assumed.  `main.tex:989` — *"Essentially all work performed by the
algorithm is addition, lookup, and 'phaseup' operations"* — and the three bullets that follow
(`:993`, `:996`, `:998`) give each one a **Toffoli cost and an ancilla cost, and nothing else**.
The paper's own cost table (`tbl:logical-costs`, `main.tex:1051`) has columns
*Additions | Lookups | Phaseups | Toffolis*: **there is no Clifford column in Gidney 2025.**
⇒ the `cliff*` `define`s have no counterpart to be faithful to; they are ours end to end.  And the
keys that DO transcribe a published number — `toffoli`, `t`, `meas` (and `rot`, which is `0`) —
agree EXACTLY at every width on all six units above.  **The divergence is confined to the one key
the paper never states.**  That is the cleanest possible reading of rung 4: not a wrong section,
not a wrong variant, not the author's different cost model — our own arithmetic, in a column we
added.
★ AND THE TREE HAS ALREADY RULED ON THIS EXACT QUESTION IN ITS OTHER LANE: `MeasAdder.lean` §4
records the `8n−6 → 14n−6` correction, whose whole content is the same `+6` per release
(`MeasAdderResource.release_elab_cost` = `{ cliff := 7, meas := 1 }`).  `Gidney2025.prog` is on
the wrong side of a ruling this repository already made.

⚠ **THE FIX IS MECHANICAL AND IS NOT MINE TO MAKE** — the artifact is ACCEPTED and this agent does
not edit it.  For the owner: `cliffAdd(n) = 14n−13−2` → `14n−15`; `cliffCmp(n) = 13n−3`;
`cliffBack(bits,p) = 2·popCountBelow(bits+1,p) + 14·bits + 2`; `cliffCondAdd(W,p)` and
`cliffAddConstNC(W,d)` → `2·pc + 14W − 15`; `cliffAddConst(W,d) → 2·pc + 14W − 6`;
`cliffPPTotal(k) = 5·(2^k − k − 1) + 2k + 2`.  Every one of the nineteen remaining columns runs
through at least one of those six names, which is why ONE edit unblocks the lane and no proof
below it can close first.

⚠⚠ **DO NOT "FIX" THIS BY CHANGING `crzCost`.**  `crzCost 0 = 3` is the tree's frozen leaf price
and five columns above are welded to it.  The line that is wrong is the one in the artifact.

★ WHAT FOLLOWS IS THE DIAGNOSTIC ITSELF, WELDED: the subject is the same `elabAt gGadgets …
Circ.call` these columns use, the spec side is the same `gDefs`, and the conclusion is a REFUTATION
of `SpecCost` rather than an assertion about it.  A spec-driven method is supposed to produce
exactly this when the implementation and the line disagree. -/

qparmspec_def gCmpReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gidneyCompare"

/-- ★ FIVE keys, and `clifford` is an `.app` — the first column in this file whose spec side goes
    through a `define` rather than an inline expression. -/
theorem gidneyCompare_resource_is_the_parse :
    gCmpReq.resource =
      [ (ResKey.toffoli, .var "n")
      , (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .var "n")
      , (ResKey.clifford, .app "cliffCmp" [.var "n"]) ] := rfl

/-- ⚠⚠ **A PIN ON A CALL CANNOT WITNESS ITS CALLEE** — the `resource` pin above only fixes the
    `.app` HEAD.  This is the `rfl` against the real `DefEnv` that says what `cliffCmp` IS. -/
theorem cliffCmp_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCmp") = some ("cliffCmp", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (.mul (.lit 11) (.var "n")) (.lit 3) :=
  ⟨_, rfl, rfl, rfl⟩

/-- The repaired comparator costs `11n - 3` Cliffords. The spec evaluates in integers;
the natural-number cost agrees when the subtraction does not truncate. -/
theorem cliffCmp_evalF (dim n maskBits W width : Nat) :
    toI (SExpr.evalF gDefs 64 (gCtx dim n maskBits W width) (.app "cliffCmp" [.var "n"]))
      = 11 * (n : ℤ) - 3 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cliffCmp_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtx dim n maskBits W width) "cliffCmp" "cliffCmp"
        [SExpr.var "n"] d hfind, hparams, hbody]
  rw [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_lit_any, evalF_var_any]
  rw [show (Ctx.lookupVar
        { gCtx dim n maskBits W width with
          vars := (["n"].zip ([SExpr.var "n"].map
                    (fun a => SExpr.evalF gDefs 63 (gCtx dim n maskBits W width) a)))
                  ++ (gCtx dim n maskBits W width).vars } "n")
      = ((n : ℕ) : ℂ) from by
        simp [Ctx.lookupVar, evalF_var_any, gCtx, ctxOf, natEnv]]
  rw [show ((11 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((3 : ℕ) : ℂ) = (((11 * (n : ℤ) - 3 : ℤ)) : ℂ) from by
        push_cast; ring]
  exact toI_intCast _

/-! ### §9a THE MEASURED TABLE — on the ELABORATE, at the shipped parse

⚠ These are `rfl` against `Circ.cost?` of `elabAt gGadgets`, not against a hand-built composite.
★ `toffoli`, `t`, `meas` and `rot` are RIGHT at every width — `n`, `7n`, `n`, `0` — which is what
does not establish the state semantics. The comparator circuit was repaired on 2026-09-11. -/

set_option maxHeartbeats 1000000 in
theorem gidneyCompare_measured_costs :
    Circ.cost? [] []
        (elabAt gGadgets [] 40 [] (Circ.call "gidneyCompare" [.lit 2, .lit 0] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 19, meas := 2 }
  ∧ Circ.cost? [] []
        (elabAt gGadgets [] 40 [] (Circ.call "gidneyCompare" [.lit 4, .lit 0] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 41, meas := 4 }
  ∧ Circ.cost? [] []
        (elabAt gGadgets [] 40 [] (Circ.call "gidneyCompare" [.lit 6, .lit 0] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 63, meas := 6 } :=
  ⟨rfl, rfl, rfl⟩

/-- ★★ **THE GAP IS `2 × meas` AT EVERY WIDTH — FLAT.**  `23−19 = 4 = 2·2`, `49−41 = 8 = 2·4`,
    `75−63 = 12 = 2·6`.  A per-release constant, not a drifting exponent: that is the arithmetic
    signature of a leaf price differing by a fixed amount, and it is why the fix is six `define`
    lines and not a re-derivation. -/
theorem gidneyCompare_gap_is_two_per_release :
    (23 : ℤ) - (11 * 2 - 3) = 2 * 2
  ∧ (49 : ℤ) - (11 * 4 - 3) = 2 * 4
  ∧ (75 : ℤ) - (11 * 6 - 3) = 2 * 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### §9b ⚠⚠⚠ THE REFUTATION, WELDED

★ THE SUBJECT IS THE SAME OBJECT THE FIVE GREEN COLUMNS USE — `elabAt gGadgets [] fuel env
(Circ.call "gidneyCompare" …)` — and the conclusion is `¬ SpecCost`.  It is stated at the same
`gCmpReq`/`gDefs`/`gCtx` triple `gidneyCompare_R_count_parsed_holds` WOULD have been stated at, so
it is not a claim about a look-alike. -/

/-! ### §9c ✅ **THE DEFECT WAS FIXED, AND THIS SECTION IS THE BEFORE/AFTER**

**2026-08-25 — the six `cliff*` `define`s named above were corrected in `Gidney2025.prog`.**
§9b used to hold `gidneyCompare_column_is_refuted_at_width_4 : ¬ SpecCost …`, welded at the same
`gCmpReq`/`gDefs`/`gCtx` triple the real column uses.  **That theorem is now FALSE, which is the
point** — it was a statement about a defective artifact, and the artifact is no longer defective.
It has been replaced by the positive fact it predicted, at the same three widths.

★ **THE TRIPWIRE FIRED EXACTLY AS DESIGNED.** Correcting the `.prog` broke `cliffCmp_lookup` — the
`rfl` pin against the real `DefEnv` — and NOTHING ELSE in the file. That is what a callee pin is
for: `gidneyCompare_resource_is_the_parse` pins only the `.app "cliffCmp" […]` HEAD and would have
sailed through the edit unmoved, silently certifying the old number.
⚠ **AND THE PARSE STILL ACCEPTS** — `Gidney2025.prog` is 53 gadgets / 25 specs before and after;
this was a `define` right-hand side, not a structural change.

★ RETAINED AS HISTORY: `gidneyCompare_gap_is_two_per_release` is stated in bare numerals
(`23 − (11·2 − 3) = 2·2`, …) so it records what the OLD line said and stays true forever. -/

/-- The current parsed definition agrees with the repaired circuit at widths 2, 4 and 6: 
19, 41 and 63 Cliffords respectively. -/
theorem gidneyCompare_clifford_key_agrees (dim maskBits W width : Nat) :
    toI (SExpr.evalF gDefs 64 (gCtx dim 2 maskBits W width) (.app "cliffCmp" [.var "n"])) = 19
  ∧ toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) (.app "cliffCmp" [.var "n"])) = 41
  ∧ toI (SExpr.evalF gDefs 64 (gCtx dim 6 maskBits W width) (.app "cliffCmp" [.var "n"])) = 63 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cliffCmp_evalF dim 2 maskBits W width]; norm_num
  · rw [cliffCmp_evalF dim 4 maskBits W width]; norm_num
  · rw [cliffCmp_evalF dim 6 maskBits W width]; norm_num

/-- ⚠ ANTI-VACUITY FOR THE REFUTATION ITSELF.  A `¬ SpecCost` is worthless if `SpecCost` is
    unsatisfiable at this triple for a boring reason — e.g. the circuit refusing to price.  It does
    price (`gidneyCompare_measured_costs`), and the SAME shape at the SAME width is INHABITED once
    the `clifford` key is the measured one: `specCostOK` holds of the four keys the artifact got
    right, exhibited here on the artifact's own `resource` list minus its one wrong entry. -/
theorem gidneyCompare_four_of_five_keys_hold (dim maskBits W width : Nat) :
    ∀ key val, (key, val) ∈
        [ (ResKey.toffoli, SExpr.var "n"), (ResKey.t, SExpr.mul (.lit 7) (.var "n"))
        , (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "n") ] →
      (match key with
       | .toffoli  => ((4 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | .t        => ((28 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | .rot      => ((0 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | .meas     => ((4 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | _         => True) := by
  intro key val hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 4) (by simp only [evalF_var', look_n])
  · refine toI_of_natCast_eq (m := 28) ?_
    simp only [evalF_mul', evalF_lit', evalF_var', look_n]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 4) (by simp only [evalF_var', look_n])

/-! ## §10 ★★★★★ THE ADDER-CHAIN LEDGER, AGAINST `gGadgets`

§7's table says `gLoop2Step`, `gUnloop2Step`, `gidneyCompare` and `gidneyModAddBack` "need no new
rule, only `MeasAdderResource.lean`'s chain re-stated against `gGadgets` instead of `genv`" — and
warns that it is a RE-DERIVATION, not a copy.  It was right to warn.  Three differences, each of
which would have failed a copied `rfl`:

 1. **`gidneyForwardProp`'s parameter is `nSeg` here and `m` there.**
 2. **`gidneyMeasReverse`'s interior loop is guarded by `max(0, n−2)`**, which parses to
    `GExpr.ifLt 0 (n−2) (n−2) 0` — a node MeasAdder's pin does not contain.
 3. **THE `⨾` ASSOCIATIVITY IS THE OTHER WAY.**  `Gidney2025.prog` parses `a; b; c` as
    `a ⨾ (b ⨾ c)`; `MeasAdderLegacy.prog`'s pins are `(a ⨾ b) ⨾ c`.  Cost is blind to it
    (`Grover.cost_seq` composes either), but every `*_defines` pin below had to be transcribed
    from THIS parse — which is why they were `#eval`'d off `gGadgets` first
    (`scripts/ProbeG25Adder.lean`) rather than copied from the sibling lane.

★ Every rule used is IMPORTED: `Grover.cost_seq`, `cost_unrollAsc_const`,
`Core.Ledger.elab_ite_pos`.  No new induction, no new loop walk.

⚠ THE FUEL BUDGETS ARE FORCED BY THE BODIES, not chosen: `1 + depth(body)` for a leaf.  They
coincide with `MeasAdderResource` §R2's because the two parses have the same DEPTH even where they
differ in associativity — which is a fact about `⨾` nesting, and is why (3) above costs nothing. -/

/-! ### §10a THE LEAVES -/

theorem gidneyFirst_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyFirst" = some d
      ∧ d.params = ([] : List String)
      ∧ d.body =
          Circ.seq
            (Circ.CCX (.lit 0) (.lit 1) (.lit 2))
            (Circ.seq (Circ.CX (.lit 2) (.lit 3)) (Circ.CX (.lit 2) (.lit 4))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyInterior_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyInterior" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          Circ.seq
            (Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              (Circ.seq
                (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                         (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))))
                (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                         (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1)))
                                    (.lit 1))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyLast_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyLast" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          Circ.seq
            (Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gFinalCxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "finalCxCascade" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                     (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyFirst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 4) eenv (Circ.call "gidneyFirst" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 2 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1) eenv hfind args hm, hbody]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX,
    FormalRV.QParam.elab_CX]
  rfl

theorem gidneyInterior_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 5) eenv (Circ.call "gidneyInterior" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 3 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  rw [show f + 5 = f + 1 + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1 + 1) eenv hfind args hm, hbody]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX,
    FormalRV.QParam.elab_CX]
  rfl

/-- ⚠ THE INCOMING-CARRY `CX` SITS BEHIND A TRUNCATION GUARD, so the hypothesis IS the guard —
    stated, not assumed.  At `i = 0` the cost is `cliff 0`, and that degeneracy is visible here
    rather than papered over, exactly as `MeasAdderResource` §R2 keeps it. -/
theorem gidneyLast_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt gGadgets aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1) eenv hfind [iE] hm,
      hparams, hbody]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := { t := 7, toff := 1 }) rfl
    (FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
      (Q := fun c => Circ.costN? 0 lenv aenv c = some ({ cliff := 1 } : Cost))
      gGadgets aenv (f + 1) eenv _ _ ?_ rfl)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem gFinalCxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m)).costN? 0 lenv aenv
      = some { cliff := nv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gFinalCxCascade_defines
  rw [show f + 3 = f + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1) eenv hfind [nE] hm, hparams, hbody]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange, hnE]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    ({ cliff := 1 } : Cost) (fun k => rfl) nv) ?_
  simp

/-! ### §10b THE RELEASE, AND THE THREE REVERSAL CELLS

★ `{ cliff := 7, meas := 1 }` — `H` 1, `measure` 1 `meas`, and the `cif` body `X`+`CZ`+`X`+`X`
= 1+3+1+1.  **THE `3` IS §9's WHOLE SUBJECT** (`crzCost 0 = { cliff := 3 }`, `CZ = H·CX·H`): the
artifact's `cliff*` lines used to be written as though it were `1`, and this lemma is the reason
the corrected `14n−15` / `13n−3` family is the right one. -/

theorem gRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr) :
    (elabAt gGadgets aenv (f + 8) eenv
        (Circ.seq (Circ.H c)
          (Circ.seq (Circ.measure c s)
            (Circ.cif s
              (Circ.seq (Circ.X t)
                (Circ.seq (Circ.ctrl r (Circ.Rz t (.lit 0)))
                  (Circ.seq (Circ.X t) (Circ.X c)))))))).costN? 0 lenv aenv
      = some { cliff := 7, meas := 1 } := by
  rw [show f + 8 = f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X, FormalRV.QParam.elab_ctrl,
    FormalRV.QParam.elab_Rz]
  rfl

theorem gidneyMeasLastRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasLastRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              Circ.skip)
            (Circ.seq (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              (Circ.seq
                (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)) (.var "cb"))
                (Circ.cif (.var "cb")
                  (Circ.seq (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                    (Circ.seq
                      (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                        (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)) (.lit 0)))
                      (Circ.seq
                        (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                        (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasInteriorRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasInteriorRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))) (.lit 1)))
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                       (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))))
              (Circ.seq
                (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                         (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
                (Circ.seq (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
                  (Circ.seq
                    (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)) (.var "cb"))
                    (Circ.cif (.var "cb")
                      (Circ.seq (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                        (Circ.seq
                          (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                            (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                     (.lit 0)))
                          (Circ.seq
                            (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                            (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i"))
                                               (.lit 2))))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasFirstRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasFirstRev" = some d
      ∧ d.params = ["cb"]
      ∧ d.body =
          Circ.seq (Circ.CX (.lit 2) (.lit 4))
            (Circ.seq (Circ.CX (.lit 2) (.lit 3))
              (Circ.seq (Circ.H (.lit 2))
                (Circ.seq (Circ.measure (.lit 2) (.var "cb"))
                  (Circ.cif (.var "cb")
                    (Circ.seq (Circ.X (.lit 1))
                      (Circ.seq (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0)))
                        (Circ.seq (Circ.X (.lit 1)) (Circ.X (.lit 2))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasLastRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt gGadgets aenv (f + 10) eenv
        (Circ.call "gidneyMeasLastRev" [iE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 8, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  rw [show f + 10 = f + 9 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody,
      show f + 9 = f + 8 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
      (Q := fun c => Circ.costN? 0 lenv aenv c = some ({ cliff := 1 } : Cost))
      gGadgets aenv (f + 7) eenv _ _ ?_ rfl)
    (gRelease_elab_cost eenv lenv f _ _ _ _)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem gidneyMeasInteriorRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 12) eenv
        (Circ.call "gidneyMeasInteriorRev" args m)).costN? 0 lenv aenv
      = some { cliff := 10, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  rw [show f + 12 = f + 11 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 11) eenv hfind args hm, hbody,
      show f + 11 = f + 8 + 1 + 1 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (gRelease_elab_cost eenv lenv f _ _ _ _)))) ?_
  rfl

theorem gidneyMeasFirstRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 11) eenv
        (Circ.call "gidneyMeasFirstRev" args m)).costN? 0 lenv aenv
      = some { cliff := 9, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  rw [show f + 11 = f + 10 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 10) eenv hfind args hm, hbody,
      show f + 10 = f + 8 + 1 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (gRelease_elab_cost eenv lenv f _ _ _ _))) ?_
  rfl

/-- ⚠ ANTI-VACUITY FOR §10b, AND IT SEPARATES THE THREE CELLS.  `8`, `10`, `9` — if the walk were
    charging a release by anything coarser than its constructors these would collapse together and
    every composite below would still be green.  Measured on the elaborate. -/
theorem gidney_release_cells_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 12 []
        (Circ.call "gidneyMeasLastRev" [.lit 3, .lit 0] MapExpr.idM))
      = some { cliff := 8, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 12 []
        (Circ.call "gidneyMeasInteriorRev" [.lit 3, .lit 0] MapExpr.idM))
      = some { cliff := 10, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 12 []
        (Circ.call "gidneyMeasFirstRev" [.lit 0] MapExpr.idM))
      = some { cliff := 9, meas := 1 } :=
  ⟨rfl, rfl, rfl⟩

/-! ### §10c THE THREE LOOPS, AND THE `max(0, n−2)` GUARD

⚠ `gidneyForwardProp` is the one loop in the chain whose FIRST cell differs from the rest
(`gidneyFirst` at `i = 0`, `gidneyInterior` after), which is what
`FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest` exists for — imported, not re-derived.

⚠⚠ **THE GUARD `max(0, n−2)` IS THE IDENTITY ON `n−2` AND THE PROOF SAYS SO.**  It parses to
`GExpr.ifLt 0 (n−2) (n−2) 0`, so its value is `if 0 < n−2 then n−2 else 0` — and on the `else`
branch `n−2` IS `0` in ℕ.  The artifact's guard is defensive, not semantic; the trip count is
unmoved.  Stated rather than absorbed, because a guard that DID move the count would change the
column and this is the line that would fail. -/

theorem gidneyForwardProp_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyForwardProp" = some d
      ∧ d.params = ["nSeg"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "nSeg")
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
              (Circ.call "gidneyFirst" [] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyForward_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyForward" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyForwardProp" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM)
            (Circ.call "gidneyLast" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasReverse_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasReverse" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyMeasLastRev"
              [GExpr.sub (.var "n") (.lit 1), .var "cb"] MapExpr.idM)
            (Circ.seq
              (Circ.forRange "k" (.lit 0)
                (GExpr.ifLt (.lit 0) (GExpr.sub (.var "n") (.lit 2))
                            (GExpr.sub (.var "n") (.lit 2)) (.lit 0))
                (Circ.call "gidneyMeasInteriorRev"
                  [GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k"),
                   GExpr.add (GExpr.add (.var "cb") (.lit 1)) (.var "k")] MapExpr.idM))
              (Circ.call "gidneyMeasFirstRev"
                [GExpr.sub (GExpr.add (.var "cb") (.var "n")) (.lit 1)] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **THE FORWARD PROPAGATION LOOP**, at an ABSTRACT trip count `j + 1`.  `1 ≤ nSeg` is not
    tidiness: at zero trips the `ite` on the binder never fires and there is no `gidneyFirst` to
    charge. -/
theorem gidneyForwardProp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    (elabAt gGadgets aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+1), toff := j+1, cliff := 3 * j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  rw [show f + 8 = f + 7 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
      show f + 7 = f + 6 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [hmE, Nat.sub_zero]
  refine Eq.trans (FormalRV.Examples.MeasAdder.Spec.cost_unrollAsc_head_rest lenv aenv 0
    { t := 7, toff := 1, cliff := 2 } { t := 7, toff := 1, cliff := 3 } ?_ ?_ j) ?_
  · exact FormalRV.QParamSpec.Core.Ledger.elab_ite_neg
      (Q := fun c => Circ.costN? 0 lenv aenv c
              = some ({ t := 7, toff := 1, cliff := 2 } : Cost))
      gGadgets aenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_cost (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    exact FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
      (Q := fun c => Circ.costN? 0 lenv aenv c
              = some ({ t := 7, toff := 1, cliff := 3 } : Cost))
      gGadgets aenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_cost (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl)
  · simp only [Option.some_inj, Cost.mk.injEq]
    and_intros <;> omega

theorem gidneyForward_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+2), toff := j+2, cliff := 3 * j + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  rw [show f + 10 = f + 9 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
      show f + 9 = f + 8 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyForwardProp_elab_cost eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_cost eenv lenv (f+4) _ _ rfl ?_)) ?_
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-- ★★★ **THE MEASURED REVERSAL COSTS `{ cliff := 10j + 17, meas := j + 2 }`** at `n = j + 2` —
    i.e. `10n − 3` Cliffords and `n` measurements.  ⚠ THIS IS WHERE THE `max(0, n−2)` GUARD IS
    DISCHARGED: `rw [hnE]` turns the trip count into `if 0 < j + 2 − 2 then j + 2 − 2 else 0`, and
    the `split <;> omega` below is the whole of the argument that it is `j`. -/
theorem gidneyMeasReverse_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 16) eenv
        (Circ.call "gidneyMeasReverse" [nE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 10 * j + 17, meas := j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  rw [show f + 16 = f + 15 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 15) eenv hfind [nE, cbE] hm,
      hparams, hbody, show f + 15 = f + 14 + 1 from rfl]
  have hloop :
      (elabAt gGadgets aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0)
          (GExpr.ifLt (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
                      (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.lit 0))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1))
                       (.var "k")] MapExpr.idM))).costN? 0 lenv aenv
        = some { cliff := 10 * j, meas := j } := by
    rw [show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_forRange]
    show (FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets aenv (f+12) (("k", (0:Nat) + k) :: eenv) _)
        ((if 0 < nE.eval eenv aenv - 2 then nE.eval eenv aenv - 2 else 0) - 0)).costN? 0 lenv aenv
          = _
    rw [hnE, show ((if 0 < j + 2 - 2 then j + 2 - 2 else 0) - 0) = j from by split <;> omega]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
      ({ cliff := 10, meas := 1 } : Cost) (fun k => ?_) j) ?_
    · exact gidneyMeasInteriorRev_elab_cost _ lenv f _ _ rfl
    · simp only [Option.some_inj, Cost.mk.injEq]
      and_intros <;> omega
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyMeasLastRev_elab_cost eenv lenv (f+4) _ _ _ rfl ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hloop
      (gidneyMeasFirstRev_elab_cost eenv lenv (f+2) _ _ rfl))) ?_
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §10d `gidneyCompare`, ON THE ELABORATE, AT ABSTRACT WIDTH -/

/-- The actual comparator's descending AND-release cell, with parameter guards. -/
def compareReleaseCirc (n cb k : GExpr) : Circ :=
  let i := GExpr.sub (.sub n (.lit 1)) k
  let carry := GExpr.add (.mul (.lit 3) i) (.lit 2)
  let read := GExpr.mul (.lit 3) i
  let target := GExpr.add read (.lit 1)
  .seq
    (.ite (.nonzero k)
      (.seq (.CX carry (.add (.mul (.lit 3) (.sub n k)) (.lit 1)))
        (.CX carry (.mul (.lit 3) (.sub n k)))) .skip)
    (.seq
      (.ite (.nonzero i)
        (.CX (.add (.mul (.lit 3) (.sub (.sub n (.lit 2)) k)) (.lit 2)) carry) .skip)
      (.seq (.H carry) (.seq (.measure carry (.add cb k))
        (.cif (.add cb k) (.seq (.ctrl read (.Rz target (.lit 0))) (.X carry))))))

theorem gidneyCompare_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyCompare" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyForward" [.var "n"] MapExpr.idM)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "n") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)))
              (Circ.seq
                (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)) (.lit 0))
                (Circ.seq
                  (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "n") (.lit 1)))
                                      (.lit 2))
                           (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)))
                  (.forRange "k" (.lit 0) (.var "n")
                    (compareReleaseCirc (.var "n") (.var "cb") (.var "k")))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ The `Z` in the middle is `Circ.Rz _ (.lit 0)` — `rzCost 0 = { cliff := 1 }`, a Clifford and
    NOT a rotation, which is why `rot` stays `0` on a gadget that contains an `Rz`. -/
def compareCost (n : Nat) : Cost :=
  { t := 7 * n, toff := n, cliff := 11 * n - 3, meas := n }

set_option maxHeartbeats 1000000 in
theorem compareRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (n cb k : GExpr) :
    (elabAt gGadgets aenv (f + 10) eenv (compareReleaseCirc n cb k)).costN? 0 lenv aenv =
      some { cliff := (if k.eval eenv aenv = 0 then 0 else 2) +
        (if n.eval eenv aenv - 1 - k.eval eenv aenv = 0 then 0 else 1) + 5, meas := 1 } := by
  rw [show f + 10 = f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [compareReleaseCirc, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_ite,
    FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X, FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz,
    FormalRV.QParam.elab_CX, FormalRV.QParam.elab_skip, GPred.eval, nexpr_eval]
  split <;> split <;>
    simp_all [Circ.costN?, nexpr_eval, crzCost, xCtrlCost, hCtrlCost, cost_add_eq]

theorem compareReverse_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f j cb : Nat) :
    (elabAt gGadgets aenv (f + 11) eenv
      (.forRange "k" (.lit 0) (.lit (j + 2))
        (compareReleaseCirc (.lit (j + 2)) (.lit cb) (.var "k")))).costN? 0 lenv aenv =
      some { cliff := 8 * j + 13, meas := j + 2 } := by
  rw [show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_forRange]
  simp only [nexpr_eval, Nat.zero_add, Nat.sub_zero]
  rw [cost_unrollAsc_sum lenv aenv 0
    (fun k ↦ { cliff := (if k = 0 then 0 else 2) +
      (if j + 2 - 1 - k = 0 then 0 else 1) + 5, meas := 1 })
    (fun k ↦ compareRelease_elab_cost (("k", k) :: eenv) lenv f _ _ _) (j + 2)]
  have hfirst : (∑ k ∈ Finset.range (j + 2), if k = 0 then (0 : Nat) else 2) =
      2 * (j + 1) := by
    rw [Finset.sum_range_succ']
    simp
    omega
  have hlast : (∑ k ∈ Finset.range (j + 2), if j + 2 - 1 - k = 0 then (0 : Nat) else 1) =
      j + 1 := by
    rw [Finset.sum_range_succ]
    have hp : ∀ k ∈ Finset.range (j + 1),
        (if j + 2 - 1 - k = 0 then (0 : Nat) else 1) = 1 := by
      intro k hk
      rw [if_neg (by simp only [Finset.mem_range] at hk; omega)]
    simp only [Finset.sum_congr rfl hp]
    simp
  simp only [Finset.sum_add_distrib, hfirst, hlast, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_one, Option.some.injEq, Cost.mk.injEq]
  and_intros <;> first | rfl | omega | trivial

theorem gidneyCompare_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 21) eenv
        (Circ.call "gidneyCompare" [nE, cbE] m)).costN? 0 lenv aenv
      = some (compareCost (j + 2)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyCompare_defines
  rw [show f + 21 = f + 20 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 20) eenv hfind [nE, cbE] hm,
      hparams, hbody, show f + 20 = f + 19 + 1 from rfl,
      show f + 19 = f + 18 + 1 from rfl, show f + 18 = f + 17 + 1 from rfl,
      show f + 17 = f + 16 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gidneyForward_elab_cost eenv lenv (f+9) _ _ rfl j hnE)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
          (by
            convert compareReverse_elab_cost (aenv := aenv) eenv lenv (f + 5) j
              (cbE.eval eenv aenv) using 1
            simp [Circ.substE, compareReleaseCirc, FormalRV.Symbolic.NExpr.subst, GPred.subst, hnE,
                ← FormalRV.QParam.elabAt_eq_instantiate, Nat.add_assoc]))))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, compareCost, Cost.mk.injEq]
  and_intros <;> first | omega | trivial

/-! ### §10e ★★★★★★ **THE SEVENTH COLUMN — `gidneyCompare`, WELDED**

The earlier resource repair raised the count to fit the old circuit. The 2026-09-11 coherent
counterexample exposed a circuit error: the comparator used the adder's AND-NOT release.
The corrected AND release removes two X gates per carry, restoring `11n - 3`. The resource proof
below checks that changed implementation; the coherent Block remains a separate obligation. -/

theorem gidneyCompare_R_count_parsed (dim n maskBits W width : Nat) (hn : 1 ≤ n) :
    specCostOK gCmpReq gDefs 64 (gCtx dim n maskBits W width) (compareCost n) := by
  intro key val hmem
  rw [gidneyCompare_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n])
  · refine toI_of_natCast_eq (m := 7 * n) ?_
    simp only [evalF_mul', evalF_lit', evalF_var', look_n]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n])
  · -- clifford : through the `define`, and the ℕ-monus needs `1 ≤ n`
    rw [cliffCmp_evalF dim n maskBits W width]
    show ((11 * n - 3 : ℕ) : ℤ) = 11 * (n : ℤ) - 3
    omega

/-- All five parsed resource keys hold for the actual comparator at width at least two.
This is a resource theorem; it does not discharge the coherent state contract. -/
theorem gidneyCompare_R_count_parsed_holds (dim maskBits W width : Nat) (env : VarEnv) (off j : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hnE : nE.eval env [] = j + 2) :
    SpecCost env []
      (elabAt gGadgets [] (off + 21) env (Circ.call "gidneyCompare" [nE, cbE] m))
      gCmpReq gDefs 64 (gCtx dim (j + 2) maskBits W width) :=
  Meaning.SpecCost.intro
    (gidneyCompare_elab_cost env env off nE cbE m hm j hnE)
    (gidneyCompare_R_count_parsed dim (j + 2) maskBits W width (by omega))

/-- A nontrivial witness for the resource column at width four. This does not witness the
semantic guard: its `cb=0` allocation would overlap the data. -/
theorem gidneyCompare_column_is_satisfiable :
    SpecCost [("n", 4)] []
      (elabAt gGadgets [] (0 + 21) [("n", 4)]
        (Circ.call "gidneyCompare" [.var "n", .lit 0] MapExpr.idM))
      gCmpReq gDefs 64 (gCtx 128 4 5 6 7) :=
  gidneyCompare_R_count_parsed_holds 128 5 6 7 [("n", 4)] 0 2 (.var "n") (.lit 0)
    MapExpr.idM rfl rfl

theorem gidneyCompare_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env (Circ.call "gidneyCompare" [.var "n", .lit 0] MapExpr.idM))
      = none := rfl

#verify_clean gidneyCompare_defines
#verify_clean compareRelease_elab_cost
#verify_clean compareReverse_elab_cost
#verify_clean gidneyCompare_elab_cost
#verify_clean cliffCmp_evalF
#verify_clean gidneyCompare_measured_costs
#verify_clean gidneyCompare_R_count_parsed_holds
#verify_clean gidneyCompare_column_is_satisfiable

/-! ## §11 ⚠ **THE OPEN COLUMNS, RE-MEASURED 2026-08-25 — §7's TABLE IS STALE, THIS ONE IS DATED**

§7 was retracted once for grouping blockers by SYMPTOM and going stale when its own fixes arrived.
Its own advice is *"date them, and re-measure before quoting one as current"*, so this note does
that rather than editing it: **§7's table predates §9's finding AND §9's fix, and every "C" entry
in it now needs re-measuring, not quoting.**

**⚠ 2026-08-25, LATER THE SAME DAY — THIS COUNT MOVED AND THE TABLE BELOW IS NOW HISTORY.**
The three units this section calls "ordinary proof work now" were DONE in §12 and §14.
**10 of 25 columns are welded** — `cxCascade`, `scatterBand`, `mxDescending`, `mzDescending`,
`ventCorrectAt` (§5/§6), `gGradientPrep` (§8), `gidneyCompare` (§10e), **`gidneyModAddBack` (§12f),
`gLoop2Step` and `gUnloop2Step` (§14e)**.  Everything below stays because the MEASUREMENTS and the
`requires` warning are still the record of how they were unblocked — but its "what each still
needs" list is DISCHARGED, not pending.  ⚠ The remaining fifteen paragraph is still current.

★★ **THREE MORE HAVE NO REMAINING DIVERGENCE — ALL FIVE KEYS AGREE, MEASURED** (✅ ALL THREE NOW
PROVED — §12f, §14e)
(`scripts/ProbeG25Step2.lean`, inside each block's own `requires`, against the corrected
`cliff*` defines).  They are ordinary proof work now, not blocked on anything:

| unit | args | circuit `Circ.cost?` | parsed `resource` |
|---|---|---|---|
| `gLoop2Step` | `n=4,cl=3,md=5` | `t 49 toff 7 cliff 106 meas 7` | `14n−7 / 2n−1 / cliffL2Step = 106 / 2n−1` |
| `gLoop2Step` | `n=6` | `t 77 toff 11 cliff 162 meas 11` | `162` |
| `gUnloop2Step` | `n=4,cl=3,md=5` | `t 49 toff 7 cliff 104 meas 7` | `cliffU2Step = 104` |
| `gUnloop2Step` | `n=6` | `t 77 toff 11 cliff 160 meas 11` | `160` |
| `gidneyModAddBack` | `bits=3,p=5` | `t 21 toff 3 cliff 48 meas 4` | `7·bits / bits / cliffBack = 48 / bits+1` |
| `gidneyModAddBack` | `bits=5,p=21` | `t 35 toff 5 cliff 78 meas 6` | `78` |

⚠⚠ **AND THE FIRST MEASUREMENT OF THESE THREE WAS TAKEN OUTSIDE THEIR OWN `requires` AND WAS
MISLEADING.**  `cl = 2, modulus = 7` violates `modulus < 2^cl`, and at those parameters
`2^n − md·2^(n−cl)` goes NEGATIVE, which ℕ-monus silently clamps to `0` — making `cliffU2Step`
disagree with the circuit by 2 for a reason that has nothing to do with the circuit.
★ **MEASURE INSIDE THE `requires`.**  A `resource` line is only a claim where the block's own
precondition holds, and a spec function evaluated outside it is not evidence of anything.

★ WHAT EACH OF THE THREE STILL NEEDED (✅ ALL DONE — §12 and §14; kept because the ROUTE it names
is the route that was taken, and one item on it turned out to be incomplete: it did not see that
the SPEC half needed an `evalF_pow_nat` that `QParamEval` does not ship — see §14's header):
 * `gidneyModAddBack` — the circuit half needs `prepMaskedP`'s loop, whose cell is a BIT TEST on a
   constant (`GPred.testBit p j`), i.e. a popcount cell: `Grover.cost_unrollAsc_sum` plus the
   POPCOUNT BRIDGE the rail already carries.  The spec half needs `popCountBelow` through
   `SExpr.evalF`'s `.sum` arm.  Both halves then compose over §10's leaves.
 * `gLoop2Step` / `gUnloop2Step` — the same two pieces, plus `Circ.embed` (their bodies are
   `@ shift(dlogBase)` calls).  ⚠ `Circ.costN?`'s `.embed` arm is TRANSPARENT
   (`GateLang.lean:2019`), which is why they price at all; do not assume it, it is measured above.

⚠ `gidneyAddNoCarry`'s own loop — which all three go through — is the one shape §10 does NOT
cover: its LAST cell differs (trip `n−2` is `gidneyMeasFirstRev`, trips below it are
`gidneyMeasInteriorRev`), and `cost_unrollAsc_head_rest` sees a differing HEAD, not a differing
tail.  `cost_unrollAsc_sum` at `x k := if n−2−k ≠ 0 then {cliff 10, meas 1} else {cliff 9, meas 1}`
plus one `Finset.sum_range_succ` peel is the route; **that is arithmetic, not a missing rule.**

⚠ THE REMAINING FIFTEEN (`lookupPP`, `gQftMeasure`, `gLoop1`…`gUnloop3`, `gOnePrime`,
`gApproxModexp`, `tailAfterPrimes`, `gidney2025`) are UNMEASURED against the corrected defines as
of this note.  They all run through `cliffLk`/`cliffPPTotal` or `cliffAdd`, all of which moved in
`256e8a20`, so **§7's "blocked on C" verdict on them is exactly the stale kind of claim this
section exists to stop being quoted.  Re-measure first.**

⚠ SEPARATELY AND STILL OPEN, none of them touched by any column above:
 * `Gidney2025.prog:996` writes `ell+1` slots no `when` reads, and `measU3` charges for them —
   dead and over-counted (`mzDescending` has no `H`, so its band being unread is FORCED).
 * the vents are AIMED wrong (`main.tex:1304-1313`, adjudicated CONFIRMED) — PHASE-ONLY, zero
   Toffolis, invisible to every column here and to our phase-blind `specTriple`.
 * `gidneyModAddBack`'s narrowing is an OPEN FINDING, not a fix: exhaustive enumeration shows
   narrowing `conditionalAddPNC(bits+1, …)` to `bits` changes the wraparound bit `b[bits]` on every
   wrapping input.  It is a SEMANTIC choice, not a one-Toffoli saving. -/

end FormalRV.Audit.Gidney2025.ResourceProof
