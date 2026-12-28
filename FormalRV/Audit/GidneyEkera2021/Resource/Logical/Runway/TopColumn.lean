import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.ModExpColumn
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwProg
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.TopColumn
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Names
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Row

/-!
# Runway resource column of `ge2021Ideal` at every parameter point

This module proves the resource column of the runway program `ge2021Ideal` at every parameter point
meeting the arithmetic side conditions (`rw_top_R_count_parsed_holds`). The circuit half: the parsed
program lowers to its eight statements and each statement's call prices by its gadget's pricing
lemma, so the program prices to `rwTopCost` (`rw_top_elab_cost`). The spec half: the parsed top
`resource` line, with the runway preparations, `toffLaChain`, `cliffLaChain`, `measLaChain`, the
ideal-read ladders and the two measurement bands, evaluates to `rwTopCost`
(`rw_top_R_count_parsed`).

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.TopColumn`.
-/

set_option autoImplicit false

/-! ## Resource column: `ge2021Ideal` with runways, for every parameter

The parsed program lowers to its eight statements (`rwProg_elab`), and each statement's call
prices by its gadget's pricing lemma, so the circuit half holds at every parameter point. The spec
half evaluates the parsed `resource` line: the runway preparations, `toffLaChain`, `cliffLaChain`,
`measLaChain`, the ideal-read ladders and the two measurement bands. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.SharedGadgets.ResourceProof (hadamardsCost cosetPrepLowCost measLaChainN
  toffLookupAddN)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (holdCtrlCost idealIQFTCost expMeasCost
  readoutCost)
open FormalRV.QParamSpec.GenvCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

/-! ### The whole program's cost -/

/-- the eight statements' costs, in the program's nesting; the exponent is `nA + nL` wires -/
def rwTopCost (bits cm N Ninv G L we wm Wv nm nwm tsz nA nL : Nat) (tT : Nat → Nat) : Cost :=
  prepRwCost bits cm N Ninv 1 G + (prepRwCost bits cm N Ninv 0 G + (hadamardsCost (nA + nL) +
    (holdCtrlCost + (modExpRwCost we wm Wv bits G L nm nwm tsz tT +
      (idealIQFTCost 1 nA (nA + nL) +
        (expMeasCost (nA + nL) + readoutCost ((bits + G - 1) / G * (L + 1))))))))

/-- the resource and the semantic readings of the one source are one gadget table -/
private theorem gadgets_eq : ResourceProof.geGadgets = SemanticProof.geGadgets := rfl

/-- the circuit half: the parsed program prices to `rwTopCost` at every parameter -/
theorem rw_top_elab_cost (fuel : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (tT : Nat → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ v "wExp" + v "wMul") :
    (elabAt ResourceProof.geGadgets aenv (fuel + 6 * (v "wExp" + v "wMul") + 50) env
        newProg).costN? 0 lenv aenv
      = some (rwTopCost (v "bits") (v "cm") (v "N") (v "Ninv") (v "gSep") (v "pieceLen")
          (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul") (v "tSize") (v "nA")
          (v "ehL") tT) := by
  have hev := hargs
  simp only [nexpr_eval] at hev
  set W6 := 6 * (v "wExp" + v "wMul") with hW6
  rw [show fuel + W6 + 50 = (fuel + W6 + 42) + 8 by omega, gadgets_eq, rwProg_elab,
    ← gadgets_eq]
  -- statements 1-2: the runway preparations
  have e0 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 7) env
      topSt0R).costN? 0 lenv aenv =
      some (prepRwCost (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "gSep")) := by
    rw [show fuel + W6 + 42 + 7 = (fuel + W6 + 48) + 1 by omega, topSt0R,
      call_args_any ResourceProof.geGadgets "gePrepareRunways" ⟨_,
          rfl⟩ rfl _ aenv env topA0R topId rfl
      [v "bits", v "cm", v "N", v "Ninv", 1, v "gSep", v "pBase", v "outBase", v "addBase"]
      (by simp (disch := decide) only [topA0R, List.map, hev, nexpr_eval]),
      show fuel + W6 + 48 + 1 = fuel + W6 + 27 + 22 by omega]
    simpa [nexpr_eval] using! gePrepareRunways_elab_cost (aenv := aenv) env lenv (fuel + W6 + 27)
      _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
  have e1 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 6) env
      topSt1R).costN? 0 lenv aenv =
      some (prepRwCost (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "gSep")) := by
    rw [show fuel + W6 + 42 + 6 = (fuel + W6 + 47) + 1 by omega, topSt1R,
      call_args_any ResourceProof.geGadgets "gePrepareRunways" ⟨_,
          rfl⟩ rfl _ aenv env topA1R topId rfl
      [v "bits", v "cm", v "N", v "Ninv", 0, v "gSep", v "wBase", v "outBase", v "addBase"]
      (by simp (disch := decide) only [topA1R, List.map, hev, nexpr_eval]),
      show fuel + W6 + 47 + 1 = fuel + W6 + 26 + 22 by omega]
    simpa [nexpr_eval] using! gePrepareRunways_elab_cost (aenv := aenv) env lenv (fuel + W6 + 26)
      _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
  -- statement 3: the Hadamards
  have e2 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 5) env
      topSt2).costN? 0 lenv aenv =
      some (hadamardsCost (v "nA" + v "ehL")) := by
    rw [show fuel + W6 + 42 + 5 = (fuel + W6 + 46) + 1 by omega, topSt2,
      call_args_any ResourceProof.geGadgets "hadamards" ⟨_, rfl⟩ rfl _ aenv env topA2 topId rfl
      [v "expWire", v "nA" + v "ehL"]
      (by simp (disch := decide) only [topA2, topNE, List.map, hev, nexpr_eval]),
      show fuel + W6 + 46 + 1 = fuel + W6 + 44 + 3 by omega]
    exact ResourceProof.hadamards_elab_cost env lenv (fuel + W6 + 44) _ _ MapExpr.idM rfl _ (by
        simp [nexpr_eval])
  -- statement 4: `X(ctrl)`
  have e3 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 4) env
      topSt3).costN? 0 lenv aenv =
      some holdCtrlCost := by
    rw [show fuel + W6 + 42 + 4 = (fuel + W6 + 45) + 1 by omega, topSt3, FormalRV.QParam.elab_X]
    rfl
  -- statement 5: the modular exponentiation
  have e4 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 3) env
      topSt4).costN? 0 lenv aenv =
      some (modExpRwCost (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep") (v "pieceLen")
        (v "numMults") (v "numWinMul") (v "tSize") tT) := by
    rw [show fuel + W6 + 42 + 3 = (fuel + W6 + 44) + 1 by omega, topSt4,
      call_args_any ResourceProof.geGadgets "gModExpIdealLoaded" ⟨_,
          rfl⟩ rfl _ aenv env topA4 topId rfl
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase",
        v "outBase", v "addrZone", v "expWire", v "numMults", v "numWin", v "numWinMul",
        v "tSize", v "ctrl", v "ctrl" + 1, v "nA"]
      (by simp (disch := decide) only [topA4, List.map, hev, nexpr_eval, topCB])]
    have h := gModExpIdealLoaded_rw_elab_cost (aenv := aenv) env lenv (fuel + 13)
      (.lit (v "wExp")) (.lit (v "wMul")) (.lit (v "W")) (.lit (v "bits")) (.lit (v "gSep"))
      (.lit (v "pieceLen")) (.lit (v "pBase")) (.lit (v "wBase")) (.lit (v "outBase"))
      (.lit (v "addrZone")) (.lit (v "expWire")) (.lit (v "numMults")) (.lit (v "numWin"))
      (.lit (v "numWinMul")) (.lit (v "tSize")) (.lit (v "ctrl")) (.lit (v "ctrl" + 1))
      (.lit (v "nA")) MapExpr.idM rfl tT hTT (by simpa [nexpr_eval] using hw2)
    simp only [nexpr_eval] at h
    rw [show fuel + W6 + 44 + 1 = fuel + 13 + 6 * (v "wExp" + v "wMul") + 32 by omega]
    exact h
  -- statement 6: the inverse QFT
  have e5 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 2) env
      topSt5).costN? 0 lenv aenv =
      some (idealIQFTCost 1 (v "nA") (v "nA" + v "ehL")) := by
    rw [show fuel + W6 + 42 + 2 = (fuel + W6 + 43) + 1 by omega, topSt5,
      call_args_any ResourceProof.geGadgets "gIdealIQFT" ⟨_, rfl⟩ rfl _ aenv env topA5 topId rfl
      [v "expWire", v "nA" + v "ehL", v "nA"]
      (by simp (disch := decide) only [topA5, topNE, List.map, hev, nexpr_eval]),
      show fuel + W6 + 43 + 1 = fuel + W6 + 36 + 8 by omega]
    exact ResourceProof.gIdealIQFT_elab_cost env lenv (fuel + W6 + 36) _ _ _ MapExpr.idM rfl
      _ _ rfl rfl
  -- statements 7-8: the two measuring bands
  have e6 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 1) env
      topSt6).costN? 0 lenv aenv =
      some (expMeasCost (v "nA" + v "ehL")) := by
    rw [topSt6, call_args_any ResourceProof.geGadgets "gExpAllMeasure" ⟨_, rfl⟩ rfl _ aenv env
        topA6 topId rfl
      [1, v "expWire", v "nA" + v "ehL", v "ctrl" + 1 + topMR v]
      (by
        simp (disch := decide) only [topA6, topNE, List.map, hev, nexpr_eval, topCB]
        rw [topRecE_value env aenv v hargs]),
      show fuel + W6 + 42 + 1 = fuel + W6 + 37 + 6 by omega]
    exact ResourceProof.gExpAllMeasure_elab_cost env lenv (fuel + W6 + 37) _ _ _ _ MapExpr.idM
      rfl _ (by simp [nexpr_eval])
  have e7 : (elabAt ResourceProof.geGadgets aenv (fuel + W6 + 42 + 1) env
      topSt7).costN? 0 lenv aenv =
      some (readoutCost ((v "bits" + v "gSep" - 1) / v "gSep" * (v "pieceLen" + 1))) := by
    rw [topSt7, call_args_any ResourceProof.geGadgets "readout" ⟨_, rfl⟩ rfl _ aenv env topA7 topId
        rfl
      [v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase", v "numMults",
        v "ctrl" + 1 + topMR v + (v "nA" + v "ehL")]
      (by
        simp (disch := decide) only [topA7, List.map, hev, nexpr_eval, topCB]
        rw [topRecE_value env aenv v hargs]
        simp only [List.cons.injEq, and_true, true_and, topMR]
        omega),
      show fuel + W6 + 42 + 1 = fuel + W6 + 40 + 3 by omega]
    exact ResourceProof.readout_elab_cost env lenv (fuel + W6 + 40) _ _ _ _ _ _ _ MapExpr.idM rfl
      _ _ _ rfl rfl rfl
  exact cost_seq e0 (cost_seq e1 (cost_seq e2 (cost_seq e3 (cost_seq e4 (cost_seq e5
    (cost_seq e6 e7))))))

/-! ### The preparation defines, in any context -/

def cliffPrepN (b cm G N Ninv kv : Nat) : Nat :=
  (cosetPrepLowCost (b + cm) cm N Ninv kv).cliff + (insAllCost b cm G).cliff

theorem toffPrep_value (c : Ctx) (b cm G : Nat) (hb : 0 < b) (hG : 0 < G)
    (hbv : c.lookupVar "bits" = (b : ℂ)) (hcv : c.lookupVar "cm" = (cm : ℂ))
    (hgv : c.lookupVar "gSep" = (G : ℂ)) :
    SExpr.evalF ResourceProof.geDefs 64 c (.app "toffPrepRunways" [.var "bits", .var "cm", .var
        "gSep"]) =
      ((toffPrepN b cm G : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl, evalF_app_any ResourceProof.geDefs 63 c _ _ _ _
      res_toffPrep_lookup]
  simp only [List.map_cons, List.map_nil, valN_var _ _ _ _ _ hbv, valN_var _ _ _ _ _ hcv,
    valN_var _ _ _ _ _ hgv, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
    List.nil_append]
  obtain ⟨l2b, l2c, l2g⟩ := insCtx_vars c b cm G
  set c2 : Ctx := { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
    ("gSep", ((G : ℕ) : ℂ)) :: c.vars } with hc2
  have g2 : ∀ (s : String) (x : Nat), c2.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c2 (.var s) = ((x : ℕ) : ℂ) :=
    fun s x h f ↦ valN_var _ _ _ _ _ h
  have gb := g2 "bits" b (by simp [c2, Ctx.lookupVar])
  have gc := g2 "cm" cm (by simp [c2, Ctx.lookupVar])
  unfold prepTBody toffPrepN
  refine evalF_add_nat _ _ _ _ _ _ _ ?_
    (toffIns_value 59 c2 _ _ _ b cm G hG hb (l2b _) (l2c _) (l2g _))
  rw [ResourceProof.toffCosetPrep_value 59 c2 (.add (.var "bits") (.var "cm")) (.var "cm")
      (b + cm) cm (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (gb f) (gc f)) gc]

theorem cliffPrep_value (c : Ctx) (b cm G N Ninv kv : Nat) (K : SExpr) (hb : 0 < b) (hG : 0 < G)
    (hle : Ninv ≤ 2 ^ (b + cm)) (hbv : c.lookupVar "bits" = (b : ℂ))
    (hcv : c.lookupVar "cm" = (cm : ℂ)) (hgv : c.lookupVar "gSep" = (G : ℂ))
    (hnv : c.lookupVar "N" = (N : ℂ)) (hiv : c.lookupVar "Ninv" = (Ninv : ℂ))
    (hK : SExpr.evalF ResourceProof.geDefs 63 c K = (kv : ℂ)) :
    SExpr.evalF ResourceProof.geDefs 64 c (.app "cliffPrepRunways" [.var "bits", .var "cm", .var
        "gSep",
      .var "N", .var "Ninv", K]) = ((cliffPrepN b cm G N Ninv kv : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl, evalF_app_any ResourceProof.geDefs 63 c _ _ _ _
      res_cliffPrep_lookup]
  simp only [List.map_cons, List.map_nil, valN_var _ _ _ _ _ hbv, valN_var _ _ _ _ _ hcv,
    valN_var _ _ _ _ _ hgv, valN_var _ _ _ _ _ hnv, valN_var _ _ _ _ _ hiv, hK,
    List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
  set c3 : Ctx := { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ)) ::
    ("gSep", ((G : ℕ) : ℂ)) :: ("N", ((N : ℕ) : ℂ)) :: ("Ninv", ((Ninv : ℕ) : ℂ)) ::
    ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc3
  have s3 : ∀ (s : String) (x : Nat), c3.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c3 (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have g3 : ∀ (s : String) (x : Nat), c3.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c3 (.var s) = ((x : ℕ) : ℂ) :=
    fun s x h f ↦ valN_var _ _ _ _ _ h
  unfold prepCBody cliffPrepN
  refine evalF_add_nat _ _ _ _ _ _ _ ?_
    (cliffIns_value 59 c3 _ _ _ b cm G hG hb (s3 "bits" b (by simp [c3, Ctx.lookupVar]) _)
      (s3 "cm" cm (by simp [c3, Ctx.lookupVar]) _) (s3 "gSep" G (by simp [c3, Ctx.lookupVar]) _))
  rw [ResourceProof.cliffCosetPrep_value 57 c3 (.add (.var "bits") (.var "cm")) (.var "cm")
      (.var "N") (.var "Ninv") (.var "k") (b + cm) cm N Ninv kv hle
      (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (g3 "bits" b (by simp [c3, Ctx.lookupVar]) f)
        (g3 "cm" cm (by simp [c3, Ctx.lookupVar]) f))
      (g3 "cm" cm (by simp [c3, Ctx.lookupVar])) (g3 "N" N (by simp [c3, Ctx.lookupVar]))
      (g3 "Ninv" Ninv (by simp [c3, Ctx.lookupVar])) (g3 "k" kv (by simp [c3, Ctx.lookupVar]))]
  simp only [cosetPrepLowCost]

/-! ### The top `resource` line -/

theorem rwTop_resource_is_the_parse :
    newTop.resource =
      [ (ResKey.toffoli, .add (.mul (.lit 2) (.app "toffPrepRunways" [.var "bits", .var "cm",
          .var "gSep"])) (.app "toffLaChain" [.var "wExp", .var "wMul", .var "bits", .var "gSep",
          .var "pieceLen", .var "numMults", .var "numWinMul"]))
      , (ResKey.t, .add (.mul (.lit 7) (.add (.mul (.lit 2) (.app "toffPrepRunways" [.var "bits",
          .var "cm", .var "gSep"])) (.app "toffLaChain" [.var "wExp", .var "wMul", .var "bits",
          .var "gSep", .var "pieceLen", .var "numMults", .var "numWinMul"])))
          (.sum "p" (.add (.var "nA") (.var "ehL"))
            (.app "tIdealRead" [.lit 1, .var "nA", .var "p"])))
      , (ResKey.clifford, .add (.add (.add (.add (.add (.add (.add (.add
          (.app "cliffPrepRunways" [.var "bits", .var "cm", .var "gSep", .var "N", .var "Ninv",
            .lit 1])
          (.app "cliffPrepRunways" [.var "bits", .var "cm", .var "gSep", .var "N", .var "Ninv",
            .lit 0])) (.var "nA")) (.var "ehL")) (.lit 1))
          (.app "cliffLaChain" [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep",
            .var "pieceLen", .var "numMults", .var "numWinMul", .var "tSize"]))
          (.sum "p" (.add (.var "nA") (.var "ehL"))
            (.app "cliffIdealRead" [.lit 1, .var "nA", .var "p"])))
          (.var "nA")) (.var "ehL"))
      , (ResKey.rot, .sum "p" (.add (.var "nA") (.var "ehL"))
          (.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      , (ResKey.meas, .add (.add (.add (.app "measLaChain" [.var "wExp", .var "wMul", .var "W",
          .var "numMults", .var "numWinMul"]) (.var "nA")) (.var "ehL"))
          (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.qubits, .add (.add (.add (.add (.mul (.lit 2) (.app "regWidth" [.var "bits",
          .var "gSep", .var "pieceLen"])) (.app "outWidth" [.var "bits", .var "gSep",
          .var "pieceLen"])) (.app "zoneStride" [.var "wExp", .var "wMul"]))
          (.mul (.var "numMults") (.var "wExp"))) (.lit 1)) ] := rfl

/-! ### The top column -/

theorem rwTopCost_fields (bits cm N Ninv G L we wm Wv nm nwm tsz nA nL : Nat)
    (tT tB : Nat → Nat) (hnw : (nwm - 1) * wm ≤ vwWidthN ((bits + G - 1) / G) G L) :
    let c := rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT
    let TL := 2 * nm * (nwm * toffLookupAddN (we + wm) bits G L +
      2 * ((bits + G - 1) / G - 1) * (2 * (L - G + 1)))
    c.toff = 2 * toffPrepN bits cm G + TL ∧
      c.t = 7 * (2 * toffPrepN bits cm G + TL) +
        ∑ p ∈ Finset.range (nA + nL), ResourceProof.tIdealReadN 1 nA p ∧
      c.cliff = cliffPrepN bits cm G N Ninv 1 + cliffPrepN bits cm G N Ninv 0 + nA + nL + 1 +
        ∑ m ∈ Finset.range nm, pairCliffN we wm Wv bits G L m nwm tsz tT +
        ∑ p ∈ Finset.range (nA + nL), ResourceProof.cliffIdealReadN 1 nA p + nA + nL ∧
      c.rot = ∑ p ∈ Finset.range (nA + nL), ResourceProof.rotIdealReadN 1 nA p ∧
      c.meas = measLaChainN we wm Wv nm nwm + nA + nL +
        (bits + G - 1) / G * (L + 1) := by
  intro c TL
  obtain ⟨f1, f2, f3, f4, f5⟩ := modExpRwCost_fields we wm Wv bits G L nm nwm tsz tT tB hnw
  simp only [c, TL, rwTopCost, prepRwCost, cosetPrepLowCost, insAllCost, hadamardsCost,
    holdCtrlCost, idealIQFTCost, ResourceProof.idealReadCost, expMeasCost, readoutCost,
    cost_add_eq, cliffPrepN, toffPrepN, ResourceProof.tIdealReadN, ResourceProof.rotIdealReadN,
    ResourceProof.cliffIdealReadN]
  rw [f1, f2, f3, f4, f5]
  refine ⟨by ring, ?_, by ring, by ring, by ring⟩
  have h14 : ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 14 * rsInsW bits cm G k =
      7 * ∑ k ∈ Finset.range ((bits + G - 1) / G - 1), 2 * rsInsW bits cm G k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  rw [h14]; ring

noncomputable def rsCtxTop (dim bits cm N Ninv we wm Wv G L nm nwm tsz nA nL : Nat)
    (tT tB : Nat → Nat) : Ctx :=
  { ctxOf newTop dim [("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("wExp", we),
                     ("wMul", wm), ("W", Wv), ("gSep", G), ("pieceLen", L), ("numMults", nm),
                     ("numWinMul", nwm), ("tSize", tsz), ("nA", nA), ("ehL", nL)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

/-- the spec half: the parsed top `resource` line evaluates to `rwTopCost` -/
theorem rw_top_R_count_parsed (dim bits cm N Ninv we wm Wv G L nm nwm tsz nA nL : Nat)
    (tT tB : Nat → Nat) (hb : 0 < bits) (hG : 0 < G) (hGL : G ≤ L)
    (hle : Ninv ≤ 2 ^ (bits + cm)) (hnw : (nwm - 1) * wm ≤ vwWidthN ((bits + G - 1) / G) G L) :
    specCostOK newTop ResourceProof.geDefs 64 (rsCtxTop dim bits cm N Ninv we wm Wv G L nm nwm tsz
        nA nL tT tB)
      (rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT) := by
  set c := rsCtxTop dim bits cm N Ninv we wm Wv G L nm nwm tsz nA nL tT tB with hc
  have look : ∀ (s : String) (x : Nat), (s, x) ∈ [("bits", bits), ("cm", cm), ("N", N),
      ("Ninv", Ninv), ("wExp", we), ("wMul", wm), ("W", Wv), ("gSep", G), ("pieceLen", L),
      ("numMults", nm), ("numWinMul", nwm), ("tSize", tsz), ("nA", nA), ("ehL", nL)] →
      c.lookupVar s = (x : ℂ) := by
    intro s x hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩ <;>
      simp [hc, rsCtxTop, Ctx.lookupVar, ctxOf, natEnv]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxTop, Ctx.lookupArr]
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxTop, Ctx.lookupArr]
  have xs := fun (s : String) (x : Nat) (h : c.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f c s x h
  have xg := fun (s : String) (x : Nat) (h : c.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f c s x h
  -- the defines
  have htp := toffPrep_value c bits cm G hb hG (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp))
  have hcp1 := cliffPrep_value c bits cm G N Ninv 1 (.lit 1) hb hG hle (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (evalF_lit_any _ _ _ _)
  have hcp0 := cliffPrep_value c bits cm G N Ninv 0 (.lit 0) hb hG hle (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (evalF_lit_any _ _ _ _)
  have htl := toffLaChain_rw_value c we wm bits G L nm nwm hb hG hGL (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp))
  have hcl := cliffLaChain_rw_value c we wm Wv bits G L nm nwm tsz tT tB hb hG hGL hnw
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) harrT harrB
  have hml : SExpr.evalF ResourceProof.geDefs 64 c (.app "measLaChain" [.var "wExp", .var "wMul",
      .var "W",
      .var "numMults", .var "numWinMul"]) = ((measLaChainN we wm Wv nm nwm : ℕ) : ℂ) := by
    exact ResourceProof.measLaChain_value 59 c _ _ _ _ _ we wm Wv nm nwm
      (xg _ _ (look _ _ (by simp))) (xg _ _ (look _ _ (by simp))) (xg _ _ (look _ _ (by simp)))
      (xg _ _ (look _ _ (by simp))) (xg _ _ (look _ _ (by simp)))
  have hrw := slotWidth_value ResourceProof.geDefs "regWidth" ResourceProof.regWidth_lookup
    ResourceProof.pieceCount_lookup ResourceProof.ceilDiv_lookup
    61 c _ _ _ bits G L (xs _ _ (look "bits" bits (by simp)) _)
    (xs _ _ (look "gSep" G (by simp)) _) (xs _ _ (look "pieceLen" L (by simp)) _) hG
  -- the three readout ladders
  have lna := xg _ _ (look "nA" nA (by simp))
  have lnl := xg _ _ (look "ehL" nL (by simp))
  have hsum : ∀ (nmv : String) (gg : Nat → Nat),
      (∀ (mv : Nat), SExpr.evalF ResourceProof.geDefs 64 (c.withVar "p" ((mv : ℕ) : ℂ))
        (SExpr.app nmv [.lit 1, .var "nA", .var "p"]) = ((gg mv : ℕ) : ℂ)) →
      SExpr.evalF ResourceProof.geDefs 64 c
          (.sum "p" (.add (.var "nA") (.var "ehL")) (.app nmv [.lit 1, .var "nA", .var "p"]))
        = ((∑ mv ∈ Finset.range (nA + nL), gg mv : ℕ) : ℂ) := by
    intro nmv gg hcell
    exact ResourceProof.geSumF 64 c "p" (.add (.var "nA") (.var "ehL")) _ (nA + nL) gg
      (by rw [evalF_add_nat _ _ _ _ _ _ _ (lna 64) (lnl 64)]; simp only [toN, toI_natCast,
        Int.toNat_natCast])
      (fun j _ ↦ hcell j)
  have l1 : ∀ (c' : Ctx) f, SExpr.evalF ResourceProof.geDefs f c' (.lit 1) = ((1 : ℕ) : ℂ) :=
    fun c' f ↦ evalF_lit_any ResourceProof.geDefs f c' 1
  have hST := hsum "tIdealRead" (fun mv ↦ ResourceProof.tIdealReadN 1 nA mv) (fun mv ↦
    ResourceProof.tIdealRead_value 61 _ _ _ _ 1 nA mv (l1 _)
      (ResourceProof.geUnder c "p" "nA" _ nA (by decide) lna) (ResourceProof.geSelfV c "p" mv))
  have hSR := hsum "rotIdealRead" (fun mv ↦ ResourceProof.rotIdealReadN 1 nA mv) (fun mv ↦
    ResourceProof.rotIdealRead_value 61 _ _ _ _ 1 nA mv (l1 _)
      (ResourceProof.geUnder c "p" "nA" _ nA (by decide) lna) (ResourceProof.geSelfV c "p" mv))
  have hSC := hsum "cliffIdealRead" (fun mv ↦ ResourceProof.cliffIdealReadN 1 nA mv) (fun mv ↦
    ResourceProof.cliffIdealRead_value 61 _ _ _ _ 1 nA mv (l1 _)
      (ResourceProof.geUnder c "p" "nA" _ nA (by decide) lna) (ResourceProof.geSelfV c "p" mv))
  have hcore := evalF_add_nat ResourceProof.geDefs 64 c _ _ _ _
    (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) htp) htl
  obtain ⟨f1, f2, f3, f4, f5⟩ := rwTopCost_fields bits cm N Ninv G L we wm Wv nm nwm tsz nA nL
    tT tB hnw
  intro key val hmem
  rw [rwTop_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · show ((rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT).toff : ℤ) = _
    rw [f1]; exact toI_of_natCast_eq hcore
  · show ((rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT).t : ℤ) = _
    rw [f2]
    exact toI_of_natCast_eq (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) hcore) hST)
  · show ((rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT).cliff : ℤ) = _
    rw [f3]
    exact toI_of_natCast_eq (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcp1 hcp0)
          (lna 64)) (lnl 64)) (evalF_lit_any _ _ _ _)) hcl) hSC) (lna 64)) (lnl 64))
  · show ((rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT).rot : ℤ) = _
    rw [f4]; exact toI_of_natCast_eq hSR
  · show ((rwTopCost bits cm N Ninv G L we wm Wv nm nwm tsz nA nL tT).meas : ℤ) = _
    rw [f5]
    exact toI_of_natCast_eq (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ hml (lna 64)) (lnl 64)) hrw)
  · trivial

/-- the `ge2021Ideal` resource column: the parsed program prices to its parsed
`resource` line, at every parameter point meeting the arithmetic side conditions -/
theorem rw_top_R_count_parsed_holds (dim fuel : Nat) (env : VarEnv) (v : String → Nat)
    (tT tB : Nat → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env [("T", tT), ("Tbar", tB)] = v name)
    (hw2 : 2 ≤ v "wExp" + v "wMul") (hb : 0 < v "bits") (hG : 0 < v "gSep")
    (hGL : v "gSep" ≤ v "pieceLen") (hle : v "Ninv" ≤ 2 ^ (v "bits" + v "cm"))
    (hnw : (v "numWinMul" - 1) * v "wMul" ≤
      vwWidthN ((v "bits" + v "gSep" - 1) / v "gSep") (v "gSep") (v "pieceLen")) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt ResourceProof.geGadgets [("T", tT), ("Tbar", tB)] (fuel + 6 * (v "wExp" + v "wMul") +
          50) env
        newProg)
      newTop ResourceProof.geDefs 64 (rsCtxTop dim (v "bits") (v "cm") (v "N") (v "Ninv") (v "wExp")
          (v "wMul")
        (v "W") (v "gSep") (v "pieceLen") (v "numMults") (v "numWinMul") (v "tSize") (v "nA")
        (v "ehL") tT tB) :=
  Meaning.SpecCost.intro (rw_top_elab_cost fuel env env _ v tT hargs rfl hw2)
    (rw_top_R_count_parsed dim _ _ _ _ _ _ _ _ _ _ _ _ _ _ tT tB hb hG hGL hle hnw)

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_top_elab_cost
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_top_R_count_parsed
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_top_R_count_parsed_holds
