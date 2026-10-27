import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.NestedLoop

/-!
# Gidney2025 resource proof: the vent ledger

One record-parity grid per phaseup, the ledger family (`toffVent`, `czVent`, `cliffVent`) that
separates `gLoop3Step` from its two twins, built once at arbitrary widths and an arbitrary table.
A `CZ` prices as three Cliffords, and `gParityGrid_cost` charges three a cell. The two inlined
blocks of `gLoop4Step`, each as its own theorem (`backInline_elab_cost`, `cmpBlock_elab_cost`),
and the circuit half of `gLoop4Step` (`gLoop4Step_defines`, `l4StepCost`, `gLoop4Step_elab_cost`).
-/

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

/-! ## §25 The vent ledger — one record-parity grid per phaseup

**THE PRE-FLIGHT WAS RUN FIRST** (`scripts/lean_checks/ProbeSpecPreflight.lean`, owner's standing
instruction), on the three columns this section serves:

  `gLoop4Step`   `--pin W4=2,ell=2,j=0,f=2,trunc=2000000,P=1`  → **AGREES** at `w4 = 2,3,4,5`
  `gLoop4`       `--pin W4=2,ell=2,f=21,trunc=2000000,P=1`     → **AGREES** at `w4 = 2,3,4,5`
  `gUnloop3Step` `--pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3`   → **AGREES** at `w3 = 2,3,4,5`

all five keys compared separately, **0 DIVERGES**, every point GROUND and fuel-stable.

ONE FAMILY, THREE COLUMNS.  §22's header names `toffVent`/`czVent`/`cliffVent` as the one ledger
family this file did not carry, and it is exactly what separates `gLoop3Step` (vent-free) from its
two twins.  It is built ONCE here, at arbitrary widths and an arbitrary table.

**A CZ IS THREE CLIFFORDS, AND THE ARTIFACT'S `czParity` COUNTS CZ GATES, NOT CLIFFORDS.**
A phaseup cell emits `Circ.ctrl _ (Circ.Rz _ 0)`; MEASURED on the elaborate, one such gate prices
to `{ cliff := 3 }` (`scripts/ProbeG25Cz.lean`).  `cliffVent`/`cliffL4Step`/`cliffU3Step` all carry
the `3 *` in the artifact, and `gParityGrid_cost` below charges three a cell, so the two sides
multiply by three in the same place.  (Until 2026-10-09 each phaseup was one `maskedPhaseFlips`
pass per output bit, priced by a per-bit band of table cubes; the grid replaced it at every site.) -/

/-- `cliffPPTotal(k)` — the power-product bracket, opened AND released. -/
def cliffPPTotalN (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2

/-- `toffVent(n)` — the two half-brackets' Toffolis (and, identically, their measurements). -/
def toffVentN (n : Nat) : Nat := (2 ^ (n / 2) - n / 2 - 1) + (2 ^ (n - n / 2) - (n - n / 2) - 1)

/-- `Circ.cif` is TRANSPARENT to the cost walk, as a theorem on the elaborate — the classical
    guard never reaches the tally.  §17a's `cif_fan_cost` uses this fact through `rfl` on a leaf
    body; a CALL body needs it as a lemma. -/
theorem cost_cif_body {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e : GExpr) (b : Circ)
    (c : Cost) (h : (elabAt gGadgets aenv f env b).costN? 0 lenv aenv = some c) :
    (elabAt gGadgets aenv (f + 1) env (Circ.cif e b)).costN? 0 lenv aenv = some c := by
  rw [FormalRV.QParam.elab_cif]; exact h

/-! **ONE RECORD-PARITY GRID** (2026-10-09, `docs/design/GIDNEY2025_PHASEUP_PARITY.md`).  A phaseup
is one grid: cell `(mL, mH)` is `when ⊕ i < W . (c[…] ∧ bit): CZ(…)`.  The kept parity costs its CZ
ONCE (`costN?_cifPar`), whatever the records and the mask: three Cliffords a cell. -/
set_option maxHeartbeats 1000000 in
theorem gParityGrid_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kLE kHE nE recE loE hiE : GExpr) (q : GPred) (kLv kHv : Nat)
    (hkL : kLE.eval eenv aenv = kLv)
    (hkH : ∀ s : Nat, kHE.eval (("mL", s) :: eenv) aenv = kHv)
    (hkeep : FormalRV.QParam.parKeeps "i" (Circ.ctrl loE (Circ.Rz hiE (.lit 0))) = true) :
    (elabAt gGadgets aenv (f + 5) eenv
        (Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) kLE)
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) kHE)
            (Circ.cifPar "i" nE recE q (Circ.ctrl loE (Circ.Rz hiE (.lit 0))))))).costN? 0 lenv aenv
      = some { cliff := 3 * (2 ^ kLv * 2 ^ kHv) } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 4) eenv "mL" (.lit 0)
    (GExpr.pow (.lit 2) kLE) _ (fun _ => ({ cliff := 3 * 2 ^ kHv } : Cost)) (2 ^ kLv)
    (by simp [nexpr_eval, hkL]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum lenv (f + 3) _ "mH" (.lit 0)
      (GExpr.pow (.lit 2) kHE) _ (fun _ => ({ cliff := 3 } : Cost)) (2 ^ kHv)
      (by simp [nexpr_eval, hkH s]) ?_) ?_
    · intro j _
      rw [show f + 3 = (f + 2) + 1 from rfl,
        FormalRV.QParam.elab_cifPar_keep gGadgets aenv (f + 2) _ hkeep,
        FormalRV.QParamSpec.CostEnvCongr.costN?_cifPar]
      rfl
    · congr 1
      simp only [Cost.mk.injEq]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simp [Finset.sum_const, Finset.card_range, mul_comm]
  · congr 1
    simp only [Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    simp [Finset.sum_const, Finset.card_range]
    ring

/-! ### §25b The two inlined blocks of `gLoop4Step`, each as its own theorem

**A `_` FOR AN INLINED BODY DOES NOT ELABORATE.**  `cost_embed`/`cost_cif_body` determine their
body `b` by unifying their CONCLUSION with the goal, so an argument that is itself a `cost_seq`
chain leaves `elabAt f env ?b =?= ?A ⨾ ?B` unsolvable.  MEASURED: written inline, both blocks below
fail with an application type mismatch naming exactly that metavariable.  Stated as theorems with
the constructors spelled out, they elaborate — and the first of them says, as a theorem rather than
as a remark, that the artifact's INLINED `gidneyModAddBack` costs what the CALL costs. -/

/-- **THE INLINED `gidneyModAddBack` COSTS EXACTLY `backCost`.**  `CX ⨾ conditionalAddPNC(j+2)
    ⨾ H ⨾ measure ⨾ when: X` — the callee's body verbatim, with its measurement at the caller's
    own next free slot.  `Circ.costN?` prices by CONSTRUCTOR and never by slot, so the vector is
    `gidneyModAddBack`'s unchanged.

    **I DELETED THIS ON 2026-09-01 AS "DEAD" AND THAT WAS WRONG — RESTORED THE SAME DAY.**
    `gLoop4Step`'s chain no longer uses it (the artifact flattened that block, so the five
    statements are spine links and the chain carries five cells inline).  But `Tail.lean`'s
    `gUnloop3Step` still does, and my grep for callers was truncated by a `head`.  A lemma with one
    remaining caller is not duplication. -/
theorem backInline_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (src tgt aW aflag ap acb slot : GExpr) (j pv : Nat)
    (hWE : aW.eval eenv aenv = j + 2) (hpE : ap.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.seq (Circ.CX src tgt)
          (Circ.seq (Circ.call "conditionalAddPNC" [aW, aflag, ap, acb] MapExpr.idM)
            (Circ.seq (Circ.H tgt)
              (Circ.seq (Circ.measure tgt slot)
                (Circ.cif slot (Circ.X tgt))))))).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  rw [show f + 25 = f + 21 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 3) aW aflag ap acb MapExpr.idM rfl j pv
        hWE hpE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show (elabAt gGadgets aenv (f + 21) eenv
              (Circ.cif slot (Circ.X tgt))).costN? 0 lenv aenv
            = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, backCost, condAddCost,
    Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
  and_intros <;> first | omega | trivial

/-- the `when c[wrapflag]:` block — a second `lookupPP` at the OTHER cube, `gidneyCompare` under
    an `@ shift`, and the `mxDescending` that releases it.  The guard is charged NOTHING and the
    body is charged IN FULL: `Circ.costN?` prices a `cif` by its body, which is what makes the
    `resource` line a WORST-CASE bound and not an expectation. -/
-- **FUEL RESTATED AS A BOUNDED VARIABLE, 2026-09-01 — THIS IS WHAT REMOVES THE FLOOR.**
--
-- It used to read `(f : Nat) … (elabAt … (f + 24) …)`.  That form can only be applied at a fuel
-- LITERALLY of the shape `f + 24`, so a caller whose spine hands this cell `f + 20` would have to
-- pass `f - 4` — which ℕ truncates, so it cannot.  That single obstruction is what forced
-- `gLoop4Step_elab_cost` to RAISE its own fuel by four, and the raise is what made the concrete
-- instantiations downstream explode (200 k → 1 M → 4 M heartbeats, still climbing).
--
-- `(F : Nat) (hF : 24 ≤ F)` says the same thing without the arithmetic straitjacket: the lemma
--   holds at EVERY sufficient fuel, and `omega` discharges the bound at each use.  The proof is
--   unchanged — one `obtain` recovers the old shape.
theorem cmpBlock_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (F : Nat) (hF : 24 ≤ F)
    (lkA lkW lkAb lkPb lkPos lkPs lkT lkCb obase cmpN cmpCb mxW mxB mxS mxCb : GExpr)
    (av Wv tv j : Nat) (tanf : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (haE : lkA.eval eenv aenv = av) (hWE : lkW.eval eenv aenv = Wv)
    (htE : lkT.eval eenv aenv = tv) (ha : 1 ≤ av)
    (hcN : cmpN.eval eenv aenv = j + 2) (hmx : mxW.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv F eenv
        (Circ.seq
          (Circ.call "lookupPP" [lkA, lkW, lkAb, lkPb, lkPos, lkPs, lkT, lkCb] MapExpr.idM)
          (Circ.seq (Circ.embed obase (Circ.call "gidneyCompare" [cmpN, cmpCb] MapExpr.idM))
            (Circ.call "mxDescending" [mxW, mxB, mxS, mxCb] MapExpr.idM)))).costN? 0 lenv aenv
      = some (lookupPPCost av Wv tv tanf + (compareCost (j + 2) + mxDescCost (j + 2))) := by
  -- recover the old literal shape from the bound; the rest of the proof is untouched
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 24 := ⟨F - 24, by omega⟩
  rw [show f + 24 = f + 22 + 1 + 1 from by omega]
  exact FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 7) lkA lkW lkAb lkPb lkPos lkPs lkT lkCb MapExpr.idM rfl
      av Wv tv tanf hanf haE hWE htE ha)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_embed eenv lenv (f + 21) obase _ _
        (gidneyCompare_elab_cost eenv lenv f cmpN cmpCb MapExpr.idM rfl j hcN))
      (mxDescending_elab_cost eenv lenv (f + 15) mxW mxB mxS mxCb MapExpr.idM rfl (j + 2) hmx))

/-! ### §25c `gLoop4Step` — the eighteenth column, and the first with a vent

THIRTEEN STATEMENTS, EVERY ONE OF THEM ALREADY PRICED: `cxCascade` ×2 (§6b), `lookupPP` ×2
(§20), `gidneyModAddSub` (§22a), `mxDescending` ×2 (§6b), the INLINED `gidneyModAddBack` (§25b),
the `when` block (§25b), `powerProduct` ×2 and `powerProductRelease` ×2 (§20), and the two vent
bands of §25a.

THE FUEL FLOOR IS COMPUTED FROM THE PARSE, NOT RAISED UNTIL IT STOPPED MOVING.  The body is a
13-statement `⨾` spine, so statement `i` (0-based) elaborates at `F₀ − 1 − i` and the last at
`F₀ − 12`.  The deepest demand is the `when` block at `i = 5`: `1` for the `cif`, then §25b's `24`
⇒ `F₀ − 6 ≥ 25`, i.e. `F₀ ≥ 31`; the call itself is one more.  Hence `f + 32`.
A CALL PEEL IS A LEVEL OF ITS OWN ON TOP OF THE `.seq`. -/

-- **RE-SIGNED 2026-09-01 — THE ARTIFACT'S SYNTAX MOVED AND THIS PIN DID NOT.**
--
-- `Gidney2025.prog` used to write five of these statements as a BLOCK:
--     @ shift(accBase):
--       CX(3*f+1, 3*(f+1)+2)
--       conditionalAddPNC(...) @ id()
--       ...
-- which parses as ONE `Circ.embed` wrapped around a five-statement `seq`.  It now writes them at
-- top level with ABSOLUTE wire indices, and only `conditionalAddPNC` carries `@ shift(accBase)`.
--
-- THE CIRCUIT AND THE COST ARE UNCHANGED — this is a re-bracketing, which is why `l4StepCost`
--    and the `.prog`'s own `cliffL4Step` are untouched.  What changed is the TERM: those five
--    statements are no longer a subterm, they are five links of the top-level spine.
-- The break was LATENT: a `.prog` edit does not invalidate the olean that parses it, so this
--   stayed green as a REPLAY until a rebuild was forced.
-- Transcribed from the compiler's own printout of the parse, not hand-written.  Note the
--   parentheses: `⨾` is `infixr:25`, BELOW `=` at 50, so without them it swallows the equation.
theorem gLoop4Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4Step" = some d
      ∧ d.params = ["w4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase", "j",
                    "tOff", "cb"]
      ∧ d.body =
          (          Circ.call "cxCascade"
              [GExpr.var "w4", GExpr.lit 3,
                ((GExpr.var "resBase").add ((GExpr.lit 3).mul ((GExpr.var "j").mul (GExpr.var "w4")))).add
                  (GExpr.lit 1),
                GExpr.lit 1, GExpr.var "addrBase"]
              (MapExpr.gen (GExpr.var "#i")) ⨾
            Circ.call "lookupPP"
                [GExpr.var "w4", (GExpr.var "f").add (GExpr.lit 1), GExpr.var "addrBase", GExpr.var "ppBase",
                  GExpr.var "accBase", GExpr.lit 3, GExpr.var "tOff", GExpr.var "cb"]
                (MapExpr.gen (GExpr.var "#i")) ⨾
              Circ.embed (GExpr.var "accBase")
                  (Circ.call "gidneyModAddSub"
                    [GExpr.var "f",
                      (((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).sub
                        (GExpr.lit 1)]
                    (MapExpr.gen (GExpr.var "#i"))) ⨾
                Circ.call "mxDescending"
                    [(GExpr.var "f").add (GExpr.lit 1), GExpr.var "accBase", GExpr.lit 3,
                      ((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).sub
                            (GExpr.lit 1)).add
                        (GExpr.var "f")]
                    (MapExpr.gen (GExpr.var "#i")) ⨾
                  Circ.CX (((GExpr.var "accBase").add ((GExpr.lit 3).mul (GExpr.var "f"))).add (GExpr.lit 1))
                      (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                        (GExpr.lit 2)) ⨾
                    Circ.embed (GExpr.var "accBase")
                        (Circ.call "conditionalAddPNC"
                          [(GExpr.var "f").add (GExpr.lit 1),
                            ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1))).add (GExpr.lit 2),
                            GExpr.var "trunc",
                            (((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                              ((GExpr.lit 2).mul (GExpr.var "f"))]
                          (MapExpr.gen (GExpr.var "#i"))) ⨾
                      Circ.H
                          (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                            (GExpr.lit 2)) ⨾
                        Circ.measure
                            (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                              (GExpr.lit 2))
                            (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                  ((GExpr.lit 2).mul (GExpr.var "f"))).add
                              (GExpr.var "f")) ⨾
                          Circ.cif
                              (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                    ((GExpr.lit 2).mul (GExpr.var "f"))).add
                                (GExpr.var "f"))
                              (Circ.X
                                (((GExpr.var "accBase").add ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                                  (GExpr.lit 2))) ⨾
                            Circ.cif
                                (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                      ((GExpr.lit 2).mul (GExpr.var "f"))).add
                                  (GExpr.var "f"))
                                (Circ.call "lookupPP"
                                    [GExpr.var "w4", (GExpr.var "f").add (GExpr.lit 1), GExpr.var "addrBase",
                                      GExpr.var "ppBase", GExpr.var "accBase", GExpr.lit 3,
                                      (GExpr.var "tOff").add ((GExpr.lit 2).pow (GExpr.var "w4")),
                                      ((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                                                (GExpr.var "w4")).add
                                            ((GExpr.lit 3).mul (GExpr.var "f"))).add
                                        (GExpr.lit 1)]
                                    (MapExpr.gen (GExpr.var "#i")) ⨾
                                  Circ.embed (GExpr.var "accBase")
                                      (Circ.call "gidneyCompare"
                                        [(GExpr.var "f").add (GExpr.lit 1),
                                          ((GExpr.var "cb").add
                                                ((GExpr.lit 2).mul
                                                  (((GExpr.lit 2).pow (GExpr.var "w4")).sub (GExpr.var "w4")))).add
                                            ((GExpr.lit 3).mul (GExpr.var "f"))]
                                        (MapExpr.gen (GExpr.var "#i"))) ⨾
                                    Circ.call "mxDescending"
                                      [(GExpr.var "f").add (GExpr.lit 1), GExpr.var "accBase", GExpr.lit 3,
                                        (((GExpr.var "cb").add
                                                  ((GExpr.lit 2).mul
                                                    (((GExpr.lit 2).pow (GExpr.var "w4")).sub (GExpr.var "w4")))).add
                                              ((GExpr.lit 4).mul (GExpr.var "f"))).add
                                          (GExpr.lit 1)]
                                      (MapExpr.gen (GExpr.var "#i"))) ⨾
                              Circ.call "powerProduct"
                                  [(GExpr.var "w4").div (GExpr.lit 2), GExpr.var "addrBase", GExpr.var "ppBase"]
                                  (MapExpr.gen (GExpr.var "#i")) ⨾
                                Circ.call "powerProduct"
                                    [(GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                      (GExpr.var "addrBase").add ((GExpr.var "w4").div (GExpr.lit 2)),
                                      (GExpr.var "ppBase").add ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2)))]
                                    (MapExpr.gen (GExpr.var "#i")) ⨾
                                  (Circ.forRange "mL" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))) (Circ.forRange "mH" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "w4") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (Circ.cifPar "i" (GExpr.add (GExpr.var "f") (GExpr.lit 1)) (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var "w4")) (GExpr.lit 1)) (GExpr.var "f")) (GExpr.var "i")) (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (GExpr.add (GExpr.mul (GExpr.var "tOff") (GExpr.lit 4096)) (GExpr.mul (GExpr.var "i") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))))) (GExpr.var "mL"))) (GExpr.var "mH")) (Circ.ctrl (GExpr.add (GExpr.var "ppBase") (GExpr.var "mL")) (Circ.Rz (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (GExpr.var "mH")) (GExpr.lit 0)))))) ⨾
                                  (Circ.forRange "mL" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))) (Circ.forRange "mH" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "w4") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (Circ.cifPar "i" (GExpr.add (GExpr.var "f") (GExpr.lit 1)) (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")) (GExpr.var "w4")))) (GExpr.mul (GExpr.lit 4) (GExpr.var "f"))) (GExpr.lit 1)) (GExpr.var "i")) (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (GExpr.add (GExpr.mul (GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.lit 4096)) (GExpr.mul (GExpr.var "i") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))))) (GExpr.var "mL"))) (GExpr.var "mH")) (Circ.ctrl (GExpr.add (GExpr.var "ppBase") (GExpr.var "mL")) (Circ.Rz (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (GExpr.var "mH")) (GExpr.lit 0)))))) ⨾
                                      Circ.call "powerProductRelease"
                                          [(GExpr.var "w4").div (GExpr.lit 2), GExpr.var "addrBase", GExpr.var "ppBase",
                                            (((GExpr.var "cb").add
                                                      ((GExpr.lit 2).mul
                                                        (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                          (GExpr.var "w4")))).add
                                                  ((GExpr.lit 5).mul (GExpr.var "f"))).add
                                              (GExpr.lit 2)]
                                          (MapExpr.gen (GExpr.var "#i")) ⨾
                                        Circ.call "powerProductRelease"
                                            [(GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                              (GExpr.var "addrBase").add ((GExpr.var "w4").div (GExpr.lit 2)),
                                              (GExpr.var "ppBase").add
                                                ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2))),
                                              ((((((GExpr.var "cb").add
                                                                    ((GExpr.lit 2).mul
                                                                      (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                                        (GExpr.var "w4")))).add
                                                                ((GExpr.lit 5).mul (GExpr.var "f"))).add
                                                            (GExpr.lit 2)).add
                                                        ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2)))).sub
                                                    ((GExpr.var "w4").div (GExpr.lit 2))).sub
                                                (GExpr.lit 1)]
                                            (MapExpr.gen (GExpr.var "#i")) ⨾
                                          Circ.call "cxCascade"
                                            [GExpr.var "w4", GExpr.lit 3,
                                              ((GExpr.var "resBase").add
                                                    ((GExpr.lit 3).mul ((GExpr.var "j").mul (GExpr.var "w4")))).add
                                                (GExpr.lit 1),
                                              GExpr.lit 1, GExpr.var "addrBase"]
                                            (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- the step's vector, written at `f = e + 1` so that every field is ADDITIVE — `1 ≤ f` is the
    block's own `requires`, and writing `e + 1` is what discharges `gidneyAddNoCarry`'s `n = j + 2`
    and `conditionalAddPNC`'s `W = j + 2` without a monus anywhere. -/
def l4StepCost (w4 e tv trv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * (2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4)
  , toff  := 2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4
  , cliff := 2 * w4 + (lookupPPCost w4 (e + 2) tv tanf).cliff + (14 * e + 13) + 2 * (e + 2)
             + (2 * popCount trv (e + 2) + 14 * (e + 1) + 2)
             + (lookupPPCost w4 (e + 2) (tv + 2 ^ w4) tanf).cliff + (11 * e + 19) + 2 * (e + 2)
             + (cliffPPTotalN (w4 / 2) + cliffPPTotalN (w4 - w4 / 2)
                + 3 * (2 ^ (w4 / 2) * 2 ^ (w4 - w4 / 2)))
             + 3 * (2 ^ (w4 / 2) * 2 ^ (w4 - w4 / 2))
  , meas  := 2 * (2 ^ w4 - w4 - 1) + 5 * (e + 1) + 4 + toffVentN w4 }

set_option maxHeartbeats 4000000 in
theorem gLoop4Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE fE trE rbE abE adE pbE jE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w4v e tv trv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w4v) (hfE : fE.eval eenv aenv = e + 1)
    (htrE : trE.eval eenv aenv = trv) (htE : tE.eval eenv aenv = tv)
    (hw : 2 ≤ w4v)
    -- THE FOUR EXTRA SPINE LINKS, PAID AS A SIDE CONDITION RATHER THAN AS DEPTH.
    -- The deepest cell (`cmpBlock_elab_cost`) needs fuel ≥ 24 and the lengthened spine hands it
    -- `f + 20`, so `4 ≤ f` is exactly what makes that sufficient.  Raising the theorem's fuel to
    -- `f + 36` instead would ALSO work and is what I tried first — but it deepens elaboration for
    -- every caller, and the concrete instantiations downstream then failed to converge at four
    -- million heartbeats.  A bound costs nothing at elaboration time.
    (hf : 4 ≤ f) :
    -- `cmpBlock_elab_cost` is what made this necessary: it was written `lemma eenv lenv f`, so it
    --   could be applied only at a fuel literally of shape `f + 24`, and `f - 4` is not expressible
    --   in ℕ.  It now takes a BOUNDED fuel (`F` with `24 ≤ F`), which turns "four more depth" into
    --   "four more slack" — a hypothesis instead of a deeper elaboration.
    (elabAt gGadgets aenv (f + 32) eenv
        (Circ.call "gLoop4Step" [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE]
          mm)).costN? 0 lenv aenv
      = some (l4StepCost w4v e tv trv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop4Step_defines
  rw [show f + 32 = f + 31 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 31) eenv hfind
        [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE] hm,
      hparams, hbody,
      -- SIXTEEN ones, not twelve: seventeen spine links now.  The BASE drops four (f+19 → f+15)
      --   so the TOTAL is unchanged, and every cell below takes an offset four lower.
      show f + 31 = f + 15 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
        from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 23) _ _ _ _ _ MapExpr.idM rfl w4v ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 9) _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w4v (e + 2) tv tanf hanf ?_ ?_ ?_ (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 23) _ _ _
      (gidneyModAddSub_elab_cost eenv lenv (f + 5) _ _ MapExpr.idM rfl e ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (mxDescending_elab_cost eenv lenv (f + 16) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    -- **EXPANDED 2026-09-01 — THE FIVE STATEMENTS ARE NO LONGER A SUBTERM.**
    -- They used to sit inside one `@ shift(accBase):` block, i.e. one `Circ.embed` around a
    -- five-statement `seq`, so `backInline_elab_cost` could cover them as ONE cell.  The artifact
    -- now writes them at top level, so they are five links of the SPINE and the chain must have
    -- five cells.  Same circuit, same total — only the bracketing moved.
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 24) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv (f + 3) _ _ _ _ MapExpr.idM rfl e trv ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_cif_body lenv eenv (f + 20) _ _ _
      -- the bounded fuel in use: the spine hands this cell `f + 20`, which the old `f + 24`
      --   form could not accept without `f - 4`.  `omega` discharges `24 ≤ f + 20 + 4`.
      (cmpBlock_elab_cost eenv lenv (f + 20) (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        w4v (e + 2) (tv + 2 ^ w4v) e tanf hanf ?_ ?_ ?_ (by omega) ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 13) _ _ _ MapExpr.idM rfl (w4v / 2) ?_ (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 12) _ _ _ MapExpr.idM rfl (w4v - w4v / 2) ?_
      (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gParityGrid_cost eenv lenv (f + 13) _ _ _ _ _ _ _ (w4v / 2) (w4v - w4v / 2) ?_ ?_ ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gParityGrid_cost eenv lenv (f + 12) _ _ _ _ _ _ _ (w4v / 2) (w4v - w4v / 2) ?_ ?_ ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 3) _ _ _ _ MapExpr.idM rfl (w4v / 2) ?_)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 2) _ _ _ _ MapExpr.idM rfl
      (w4v - w4v / 2) ?_)
    (cxCascade_elab_cost eenv lenv (f + 12) _ _ _ _ _ MapExpr.idM rfl w4v ?_)
    )))))))))))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using hfE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv
    simpa using htrE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.add (.lit (tE.eval eenv aenv))
        (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv)))).eval _ aenv = tv + 2 ^ w4v
    simp only [nexpr_eval, htE, hwE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [nexpr_eval, hwE]
  · show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [nexpr_eval, hwE]
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [nexpr_eval, hwE]
  · intro s
    show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [nexpr_eval, hwE]
  · rfl
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [nexpr_eval, hwE]
  · intro s
    show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [nexpr_eval, hwE]
  · rfl
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [nexpr_eval, hwE]
  · show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [nexpr_eval, hwE]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · have hlk : w4v < 2 ^ w4v := pp_lt_two_pow w4v
    -- `condAddCost` IS NEW IN THIS SET (2026-09-01).  While the five statements were covered by
    --   `backInline_elab_cost` the sum mentioned only `backCost`; the expanded chain names the
    --   conditional adder's own vector, so it has to be unfolded here too or `omega` sees an atom.
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l4StepCost, cxCascadeCost,
      mxDescCost, backCost, condAddCost, compareCost, lookupPPCost, ppCost, ppRelCost,
      cliffPPTotalN, toffVentN, Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
    and_intros <;> first | omega | trivial

end FormalRV.Audit.Gidney2025.ResourceProof
