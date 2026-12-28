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

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §25 The vent ledger — one record-parity grid per phaseup

**The spec pre-flight** (`scripts/lean_checks/ProbeSpecPreflight.lean`) on the three columns this
section serves:

  `gLoop4Step`   `--pin W4=2,ell=2,j=0,f=2,trunc=2000000,P=1`  → **agrees** at `w4 = 2,3,4,5`
  `gLoop4`       `--pin W4=2,ell=2,f=21,trunc=2000000,P=1`     → **agrees** at `w4 = 2,3,4,5`
  `gUnloop3Step` `--pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3`   → **agrees** at `w3 = 2,3,4,5`

all five keys compared separately, **0 diverges**, every point ground and fuel-stable.

One family, three columns.  §22's header names `toffVent`/`czVent`/`cliffVent` as one ledger
family, and it is exactly what separates `gLoop3Step` (vent-free) from its two twins.  It is
built once here, at arbitrary widths and an arbitrary table.

**A CZ is three Cliffords, and the artifact's `czParity` counts CZ gates, not Cliffords.**
A phaseup cell emits `Circ.ctrl _ (Circ.Rz _ 0)`; measured on the elaborate, one such gate prices
to `{ cliff := 3 }`.  `cliffVent`/`cliffL4Step`/`cliffU3Step` all carry
the `3 *` in the artifact, and `gParityGrid_cost` below charges three a cell, so the two sides
multiply by three in the same place. -/

/-- `cliffPPTotal(k)` — the power-product bracket, opened and released. -/
def cliffPPTotalN (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2

/-- `toffVent(n)` — the two half-brackets' Toffolis (and, identically, their measurements). -/
def toffVentN (n : Nat) : Nat := (2 ^ (n / 2) - n / 2 - 1) + (2 ^ (n - n / 2) - (n - n / 2) - 1)

/-- `Circ.cif` is transparent to the cost walk, as a theorem on the elaborate — the classical
    guard never reaches the tally.  §17a's `cif_fan_cost` uses this fact through `rfl` on a leaf
    body; a call body needs it as a lemma. -/
theorem cost_cif_body {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e : GExpr) (b : Circ)
    (c : Cost) (h : (elabAt gGadgets aenv f env b).costN? 0 lenv aenv = some c) :
    (elabAt gGadgets aenv (f + 1) env (Circ.cif e b)).costN? 0 lenv aenv = some c := by
  rw [FormalRV.QParam.elab_cif]; exact h

/-! **One record-parity grid** (`docs/design/GIDNEY2025_PHASEUP_PARITY.md`).  A phaseup
is one grid: cell `(mL, mH)` is `when ⊕ i < W . (c[…] ∧ bit): CZ(…)`.  The kept parity costs its CZ
once (`costN?_cifPar`), whatever the records and the mask: three Cliffords a cell. -/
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

**A `_` for an inlined body does not elaborate.**  `cost_embed`/`cost_cif_body` determine their
body `b` by unifying their conclusion with the goal, so an argument that is itself a `cost_seq`
chain leaves `elabAt f env ?b =?= ?A ⨾ ?B` unsolvable.  Measured: written inline, both blocks below
fail with an application type mismatch naming exactly that metavariable.  Stated as theorems with
the constructors spelled out, they elaborate — and the first of them says, as a theorem rather than
as a remark, that the artifact's inlined `gidneyModAddBack` costs what the call costs. -/

/-- **The inlined `gidneyModAddBack` costs exactly `backCost`.**  `CX ⨾ conditionalAddPNC(j+2)
    ⨾ H ⨾ measure ⨾ when: X` — the callee's body verbatim, with its measurement at the caller's
    own next free slot.  `Circ.costN?` prices by constructor and never by slot, so the vector is
    `gidneyModAddBack`'s unchanged.

    `gLoop4Step`'s chain does not use it: the artifact writes those five statements at top level,
    so they are spine links and the chain carries five cells inline. -/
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
  simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, backCost,
    condAddCost, Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
  and_intros <;> first | omega | trivial

/-- the `when c[wrapflag]:` block — a second `lookupPP` at the other cube, `gidneyCompare` under
    an `@ shift`, and the `mxDescending` that releases it.  The guard is charged nothing and the
    body is charged in full: `Circ.costN?` prices a `cif` by its body, which is what makes the
    `resource` line a worst-case bound and not an expectation. -/
-- The fuel is a bounded variable, `(F : Nat) (hF : 24 ≤ F)`, not a literal `f + 24`: a form
-- `(elabAt … (f + 24) …)` applies only at a fuel literally of that shape, so a caller whose spine
-- hands this cell `f + 20` would have to pass `f - 4`, which ℕ truncates.  The bounded form holds
-- at every sufficient fuel, `omega` discharges the bound at each use, and one `obtain` recovers the
-- literal shape inside the proof.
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

Thirteen statements, every one of them already priced: `cxCascade` ×2 (§6b), `lookupPP` ×2
(§20), `gidneyModAddSub` (§22a), `mxDescending` ×2 (§6b), the inlined `gidneyModAddBack` (§25b),
the `when` block (§25b), `powerProduct` ×2 and `powerProductRelease` ×2 (§20), and the two vent
bands of §25a.

The fuel floor is computed from the parse, not raised until it stopped moving.  The body is a
13-statement `⨾` spine, so statement `i` (0-based) elaborates at `F₀ − 1 − i` and the last at
`F₀ − 12`.  The deepest demand is the `when` block at `i = 5`: `1` for the `cif`, then §25b's `24`
⇒ `F₀ − 6 ≥ 25`, i.e. `F₀ ≥ 31`; the call itself is one more.  Hence `f + 32`.
A call peel is a level of its own on top of the `.seq`. -/

-- `Gidney2025.prog` writes the five statements of the inlined `gidneyModAddBack` at top level
-- with absolute wire indices, and only `conditionalAddPNC` carries `@ shift(accBase)`, so they are
-- five links of the top-level spine rather than one `Circ.embed` subterm.
-- Transcribed from the compiler's own printout of the parse, not hand-written.  Note the
--   parentheses: `⨾` is `infixr:25`, below `=` at 50, so without them it swallows the equation.
theorem gLoop4Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4Step" = some d
      ∧ d.params = ["w4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase", "j",
                    "tOff", "cb"]
      ∧ d.body =
          (          Circ.call "cxCascade"
              [GExpr.var "w4", GExpr.lit 3,
                ((GExpr.var "resBase").add
                ((GExpr.lit 3).mul ((GExpr.var "j").mul (GExpr.var "w4")))).add
                  (GExpr.lit 1),
                GExpr.lit 1, GExpr.var "addrBase"]
              (MapExpr.gen (GExpr.var "#i")) ⨾
            Circ.call "lookupPP"
                [GExpr.var "w4", (GExpr.var "f").add (GExpr.lit 1), GExpr.var "addrBase",
                GExpr.var "ppBase",
                  GExpr.var "accBase", GExpr.lit 3, GExpr.var "tOff", GExpr.var "cb"]
                (MapExpr.gen (GExpr.var "#i")) ⨾
              Circ.embed (GExpr.var "accBase")
                  (Circ.call "gidneyModAddSub"
                    [GExpr.var "f",
                      (((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                      (GExpr.var "w4")).sub (GExpr.lit 1)]
                    (MapExpr.gen (GExpr.var "#i"))) ⨾
                Circ.call "mxDescending"
                    [(GExpr.var "f").add (GExpr.lit 1), GExpr.var "accBase", GExpr.lit 3,
                      ((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                      (GExpr.var "w4")).sub (GExpr.lit 1)).add
                        (GExpr.var "f")]
                    (MapExpr.gen (GExpr.var "#i")) ⨾
                  Circ.CX (((GExpr.var "accBase").add ((GExpr.lit 3).mul (GExpr.var "f"))).add
                  (GExpr.lit 1))
                      (((GExpr.var "accBase").add
                      ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                        (GExpr.lit 2)) ⨾
                    Circ.embed (GExpr.var "accBase")
                        (Circ.call "conditionalAddPNC"
                          [(GExpr.var "f").add (GExpr.lit 1),
                            ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1))).add
                            (GExpr.lit 2), GExpr.var "trunc",
                            (((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                            (GExpr.var "w4")).add ((GExpr.lit 2).mul (GExpr.var "f"))]
                          (MapExpr.gen (GExpr.var "#i"))) ⨾
                      Circ.H
                          (((GExpr.var "accBase").add
                          ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                            (GExpr.lit 2)) ⨾
                        Circ.measure
                            (((GExpr.var "accBase").add
                            ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                              (GExpr.lit 2))
                            (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                            (GExpr.var "w4")).add ((GExpr.lit 2).mul (GExpr.var "f"))).add
                              (GExpr.var "f")) ⨾
                          Circ.cif
                              (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                              (GExpr.var "w4")).add ((GExpr.lit 2).mul (GExpr.var "f"))).add
                                (GExpr.var "f"))
                              (Circ.X
                                (((GExpr.var "accBase").add
                                ((GExpr.lit 3).mul ((GExpr.var "f").add (GExpr.lit 1)))).add
                                  (GExpr.lit 2))) ⨾
                            Circ.cif
                                (((((GExpr.var "cb").add ((GExpr.lit 2).pow (GExpr.var "w4"))).sub
                                (GExpr.var "w4")).add ((GExpr.lit 2).mul (GExpr.var "f"))).add
                                  (GExpr.var "f"))
                                (Circ.call "lookupPP"
                                    [GExpr.var "w4", (GExpr.var "f").add (GExpr.lit 1),
                                    GExpr.var "addrBase",
                                      GExpr.var "ppBase", GExpr.var "accBase", GExpr.lit 3,
                                      (GExpr.var "tOff").add ((GExpr.lit 2).pow (GExpr.var "w4")),
                                      ((((GExpr.var "cb").add ((GExpr.lit 2).pow
                                      (GExpr.var "w4"))).sub (GExpr.var "w4")).add
                                            ((GExpr.lit 3).mul (GExpr.var "f"))).add
                                        (GExpr.lit 1)]
                                    (MapExpr.gen (GExpr.var "#i")) ⨾
                                  Circ.embed (GExpr.var "accBase")
                                      (Circ.call "gidneyCompare"
                                        [(GExpr.var "f").add (GExpr.lit 1),
                                          ((GExpr.var "cb").add
                                                ((GExpr.lit 2).mul
                                                  (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                  (GExpr.var "w4")))).add
                                            ((GExpr.lit 3).mul (GExpr.var "f"))]
                                        (MapExpr.gen (GExpr.var "#i"))) ⨾
                                    Circ.call "mxDescending"
                                      [(GExpr.var "f").add (GExpr.lit 1), GExpr.var "accBase",
                                      GExpr.lit 3, (((GExpr.var "cb").add
                                                  ((GExpr.lit 2).mul
                                                    (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                    (GExpr.var "w4")))).add
                                              ((GExpr.lit 4).mul (GExpr.var "f"))).add
                                          (GExpr.lit 1)]
                                      (MapExpr.gen (GExpr.var "#i"))) ⨾
                              Circ.call "powerProduct"
                                  [(GExpr.var "w4").div (GExpr.lit 2), GExpr.var "addrBase",
                                  GExpr.var "ppBase"] (MapExpr.gen (GExpr.var "#i")) ⨾
                                Circ.call "powerProduct"
                                    [(GExpr.var "w4").sub ((GExpr.var "w4").div (GExpr.lit 2)),
                                      (GExpr.var "addrBase").add
                                      ((GExpr.var "w4").div (GExpr.lit 2)),
                                      (GExpr.var "ppBase").add
                                      ((GExpr.lit 2).pow ((GExpr.var "w4").div (GExpr.lit 2)))]
                                    (MapExpr.gen (GExpr.var "#i")) ⨾
                                  (Circ.forRange "mL" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))) (Circ.forRange "mH" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "w4") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (Circ.cifPar "i" (GExpr.add (GExpr.var "f") (GExpr.lit 1)) (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var "w4")) (GExpr.lit 1)) (GExpr.var "f")) (GExpr.var "i")) (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (GExpr.add (GExpr.mul (GExpr.var "tOff") (GExpr.lit 4096)) (GExpr.mul (GExpr.var "i") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))))) (GExpr.var "mL"))) (GExpr.var "mH")) (Circ.ctrl (GExpr.add (GExpr.var "ppBase") (GExpr.var "mL")) (Circ.Rz (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (GExpr.var "mH")) (GExpr.lit 0)))))) ⨾
                                  (Circ.forRange "mL" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))) (Circ.forRange "mH" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.sub (GExpr.var "w4") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (Circ.cifPar "i" (GExpr.add (GExpr.var "f") (GExpr.lit 1)) (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")) (GExpr.var "w4")))) (GExpr.mul (GExpr.lit 4) (GExpr.var "f"))) (GExpr.lit 1)) (GExpr.var "i")) (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (GExpr.add (GExpr.mul (GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.lit 4096)) (GExpr.mul (GExpr.var "i") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))))) (GExpr.var "mL"))) (GExpr.var "mH")) (Circ.ctrl (GExpr.add (GExpr.var "ppBase") (GExpr.var "mL")) (Circ.Rz (GExpr.add (GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2)))) (GExpr.var "mH")) (GExpr.lit 0)))))) ⨾
                                      Circ.call "powerProductRelease"
                                          [(GExpr.var "w4").div (GExpr.lit 2), GExpr.var "addrBase",
                                          GExpr.var "ppBase", (((GExpr.var "cb").add
                                                      ((GExpr.lit 2).mul
                                                        (((GExpr.lit 2).pow (GExpr.var "w4")).sub
                                                          (GExpr.var "w4")))).add
                                                  ((GExpr.lit 5).mul (GExpr.var "f"))).add
                                              (GExpr.lit 2)]
                                          (MapExpr.gen (GExpr.var "#i")) ⨾
                                        Circ.call "powerProductRelease"
                                            [(GExpr.var "w4").sub ((GExpr.var "w4").div
                                            (GExpr.lit 2)),
                                              (GExpr.var "addrBase").add
                                              ((GExpr.var "w4").div (GExpr.lit 2)),
                                              (GExpr.var "ppBase").add
                                                ((GExpr.lit 2).pow ((GExpr.var "w4").div
                                                (GExpr.lit 2))),
                                              ((((((GExpr.var "cb").add
                                                                    ((GExpr.lit 2).mul
                                                                      (((GExpr.lit 2).pow (GExpr.var
                                                                      "w4")).sub
                                                                        (GExpr.var "w4")))).add
                                                                ((GExpr.lit 5).mul (GExpr.var
                                                                "f"))).add
                                                            (GExpr.lit 2)).add
                                                        ((GExpr.lit 2).pow ((GExpr.var "w4").div
                                                        (GExpr.lit 2)))).sub
                                                    ((GExpr.var "w4").div (GExpr.lit 2))).sub
                                                (GExpr.lit 1)]
                                            (MapExpr.gen (GExpr.var "#i")) ⨾
                                          Circ.call "cxCascade"
                                            [GExpr.var "w4", GExpr.lit 3,
                                              ((GExpr.var "resBase").add
                                                    ((GExpr.lit 3).mul ((GExpr.var "j").mul
                                                    (GExpr.var "w4")))).add
                                                (GExpr.lit 1),
                                              GExpr.lit 1, GExpr.var "addrBase"]
                                            (MapExpr.gen (GExpr.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- the step's vector, written at `f = e + 1` so that every field is additive — `1 ≤ f` is the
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
    -- The four extra spine links, paid as a side condition rather than as depth.
    -- The deepest cell (`cmpBlock_elab_cost`) needs fuel ≥ 24 and the lengthened spine hands it
    -- `f + 20`, so `4 ≤ f` is exactly what makes that sufficient.  Raising the theorem's fuel to
    -- `f + 36` instead would also work and is what I tried first — but it deepens elaboration for
    -- every caller, and the concrete instantiations downstream then failed to converge at four
    -- million heartbeats.  A bound costs nothing at elaboration time.
    (hf : 4 ≤ f) :
    -- `cmpBlock_elab_cost` is what made this necessary: it was written `lemma eenv lenv f`, so it
    --   could be applied only at a fuel literally of shape `f + 24`, and `f - 4` is not expressible
    --   in ℕ.  It now takes a bounded fuel (`F` with `24 ≤ F`), which turns "four more depth" into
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
      -- Sixteen ones, not twelve: seventeen spine links now.  The base drops four (f+19 → f+15)
      --   so the total is unchanged, and every cell below takes an offset four lower.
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
    -- The five statements of the inlined `gidneyModAddBack` are five links of the spine, so the
    -- chain has five cells here rather than one `backInline_elab_cost` cell.
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_embed eenv lenv (f + 24) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv (f + 3) _ _ _ _ MapExpr.idM rfl e trv ?_ ?_))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (cost_cif_body lenv eenv (f + 20) _ _ _
      -- the bounded fuel in use: the spine hands this cell `f + 20`, and `omega` discharges
      --   `24 ≤ f + 20 + 4`.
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
    simpa using! hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using! hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using! htE
  · show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using! hfE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [nexpr_eval, hfE]
  · show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv
    simpa using! htrE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using! hwE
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
    simpa using! hwE
  · have hlk : w4v < 2 ^ w4v := (Nat.lt_two_pow_self (n := w4v))
    -- The chain names the conditional adder's own vector, so `condAddCost` is unfolded here too;
    --   otherwise `omega` sees an atom.
    simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l4StepCost,
      cxCascadeCost,
      mxDescCost, condAddCost, compareCost, lookupPPCost, ppCost, ppRelCost,
      cliffPPTotalN, toffVentN, Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
    and_intros <;> first | omega | trivial

end FormalRV.Audit.Gidney2025.ResourceProof
