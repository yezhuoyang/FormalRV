import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.PrepareColumns
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.CopyFoldedRow
import FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.CopyFoldedColumn
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Maj

/-!
# Runway resource column: copying a window of the folded register

This module proves the resource column of `geCopyFoldedWindow`
(`geCopyFoldedWindow_R_count_parsed_holds`): three loops of `CX`, one per wire family (main bits,
the top piece, the runway carries), whose trip counts add to the number of the window's positions
below `vwWidth` (`cfTrips_eq`, `geCopyFoldedWindow_elab_cost`). The source's
`min(wMul, vwWidth − k·wMul)` subtracts without truncation, so the column holds on the windows the
callers use, `k·wMul ≤ vwWidth`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Resource.Logical.Runway.CopyFoldedColumn`.
-/

set_option autoImplicit false

/-! ## Resource column: copying a window of the folded register

Three loops of `CX`, one per wire family (main bits, the top piece, the runway carries); their trip
counts add to the number of the window's positions below `vwWidth`. The source's
`min(wMul, vwWidth − k·wMul)` subtracts without truncation, so the column holds on the windows the
callers use, `k·wMul ≤ vwWidth`. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_unrollAsc_const)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.SharedGadgets.WordContract

qparmspec_def rsCopyW from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geCopyFoldedWindow"

abbrev cfB1 (B G : GExpr) : GExpr := .mul (.sub (pcE B G) (.lit 1)) G
abbrev cfB2 (B G L : GExpr) : GExpr := .add (cfB1 B G) L
abbrev cfB3 (B G L : GExpr) : GExpr := .add (.mul (.sub (pcE B G) (.lit 1)) (.add G (.lit 1))) L
abbrev cfLo (K W : GExpr) : GExpr := .mul K W
abbrev cfHi (K W : GExpr) : GExpr := .mul (.add K (.lit 1)) W
abbrev gmin (a b : GExpr) : GExpr := .ifLt a b a b
abbrev gmax (a b : GExpr) : GExpr := .ifLt a b b a

/-- `gmin` evaluates to the minimum of its operands. -/
theorem gmin_eval (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (gmin a b).eval env aenv = min (a.eval env aenv) (b.eval env aenv) :=
  (min_def_lt _ _).symm

/-- `gmax` evaluates to the maximum of its operands. -/
theorem gmax_eval (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (gmax a b).eval env aenv = max (a.eval env aenv) (b.eval env aenv) :=
  (max_def_lt _ _).symm

abbrev cfTgt (A K W : GExpr) : GExpr := .sub (.add A (.var "v")) (cfLo K W)

abbrev cfBody (B G L R W K A : GExpr) : Circ :=
  Circ.seq (Circ.forRange "v" (cfLo K W) (gmin (cfHi K W) (cfB1 B G))
      (Circ.CX (.add (.add R (.mul (.div (.var "v") G) L)) (.mod (.var "v") G)) (cfTgt A K W)))
    (Circ.seq (Circ.forRange "v" (gmax (cfLo K W) (cfB1 B G)) (gmin (cfHi K W) (cfB2 B G L))
        (Circ.CX (.sub (.add (.add R (.mul (.sub (pcE B G) (.lit 1)) L)) (.var "v")) (cfB1 B G))
          (cfTgt A K W)))
      (Circ.forRange "v" (gmax (cfLo K W) (cfB2 B G L)) (gmin (cfHi K W) (cfB3 B G L))
        (Circ.CX (.add (.add R (.mul (pcE B G) L)) (.sub (.sub (.var "v") (cfB1 B G)) L))
          (cfTgt A K W))))

theorem geCopyFoldedWindow_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "geCopyFoldedWindow" = some d
      ∧ d.params = ["bits", "gSep", "pieceLen", "R", "wMul", "k", "addrBase"]
      ∧ d.body = cfBody (.var "bits") (.var "gSep") (.var "pieceLen") (.var "R") (.var "wMul")
          (.var "k") (.var "addrBase") :=
  ⟨_, rfl, rfl, rfl⟩

def cfCost (P G L W k : Nat) : Cost := { cliff := cfTrips P G L W k }

def cfResCost (P G L W k : Nat) : Cost := { cliff := min W (vwWidthN P G L - k * W) }

theorem geCopyFoldedWindow_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE gE lE rE wE kE aE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt ResourceProof.geGadgets aenv (f + 5) eenv
        (Circ.call "geCopyFoldedWindow" [bE, gE, lE, rE, wE, kE, aE] m)).costN? 0 lenv aenv
      = some (cfCost ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv)
          (gE.eval eenv aenv) (lE.eval eenv aenv) (wE.eval eenv aenv) (kE.eval eenv aenv)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := geCopyFoldedWindow_defines
  have hsub : d.body.substE (d.params.zip
      ([bE, gE, lE, rE, wE, kE, aE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = cfBody (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (lE.eval eenv aenv))
          (.lit (rE.eval eenv aenv)) (.lit (wE.eval eenv aenv)) (.lit (kE.eval eenv aenv))
          (.lit (aE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt ResourceProof.geGadgets aenv (f + 4 + 1) eenv
    (Circ.call "geCopyFoldedWindow" [bE, gE, lE, rE, wE, kE, aE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + 4) eenv hfind
      [bE, gE, lE, rE, wE, kE, aE] hm, hsub, show f + 4 = f + 3 + 1 from rfl,
    FormalRV.QParam.elab_seq, show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_seq, show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_forRange,
    FormalRV.QParam.elab_forRange]
  refine Eq.trans (cost_seq
    (cost_unrollAsc_const lenv aenv 0 ({ cliff := 1 } : Cost) (fun _ ↦ rfl) _)
    (cost_seq (cost_unrollAsc_const lenv aenv 0 ({ cliff := 1 } : Cost) (fun _ ↦ rfl) _)
      (cost_unrollAsc_const lenv aenv 0 ({ cliff := 1 } : Cost) (fun _ ↦ rfl) _))) ?_
  simp only [Option.some_inj, cost_add_eq, cfCost, Cost.mk.injEq, cfTrips, gmin_eval, gmax_eval]
  simp only [nexpr_eval]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simp only [Nat.mul_one]

theorem rsCopyW_resource_is_the_parse :
    rsCopyW.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.clifford, .min (.var "wMul") (.sub (.app "vwWidth"
          [.var "bits", .var "gSep", .var "pieceLen"]) (.mul (.var "k") (.var "wMul")))) ] := rfl

theorem geCopyFoldedWindow_R_count_parsed (dim bits G L W k : Nat) (hb : 0 < bits) (hG : 0 < G)
    (hk : k * W ≤ vwWidthN ((bits + G - 1) / G) G L) :
    specCostOK rsCopyW ResourceProof.geDefs 64
      (ctxOf rsCopyW dim [("bits", bits), ("gSep", G), ("pieceLen", L), ("wMul", W), ("k", k)])
      (cfResCost ((bits + G - 1) / G) G L W k) := by
  set c := ctxOf rsCopyW dim [("bits", bits), ("gSep", G), ("pieceLen", L), ("wMul", W),
    ("k", k)]
  have lv : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have lb := lv "bits" bits (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lg := lv "gSep" G (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have ll := lv "pieceLen" L (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lw := lv "wMul" W (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have lk := lv "k" k (by simp [c, Ctx.lookupVar, ctxOf, natEnv])
  have hvw := vwWidth_value 60 c _ _ _ bits G L hb hG (lb _) (lg _) (ll _)
  intro key val hmem
  rw [rsCopyW_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq (FormalRV.QParamSpec.evalF_min_nat _ _ _ _ _ _ _ (lw 64)
      (valN_sub _ _ _ _ _ _ _ hvw (evalF_mul_nat _ _ _ _ _ _ _ (lk 64) (lw 64)) hk))

/-- the `geCopyFoldedWindow` column, on the windows the callers use -/
theorem geCopyFoldedWindow_R_count_parsed_holds (dim bits G L W k : Nat) (hb : 0 < bits)
    (hG : 0 < G) (hk : k * W ≤ vwWidthN ((bits + G - 1) / G) G L) (env : VarEnv)
    (aenv : ArrEnv) (off : Nat) (bE gE lE rE wE kE aE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bE.eval env aenv = bits) (hgE : gE.eval env aenv = G) (hlE : lE.eval env aenv = L)
    (hwE : wE.eval env aenv = W) (hkE : kE.eval env aenv = k) :
    SpecCost env aenv (elabAt ResourceProof.geGadgets aenv (off + 5) env
        (Circ.call "geCopyFoldedWindow" [bE, gE, lE, rE, wE, kE, aE] m))
      rsCopyW ResourceProof.geDefs 64 (ctxOf rsCopyW dim [("bits", bits), ("gSep", G), ("pieceLen",
          L),
        ("wMul", W), ("k", k)]) := by
  have h := geCopyFoldedWindow_elab_cost env env off bE gE lE rE wE kE aE m hm (aenv := aenv)
  rw [hbE, hgE, hlE, hwE, hkE] at h
  simp only [cfCost, cfTrips_eq hk] at h
  exact Meaning.SpecCost.intro h (geCopyFoldedWindow_R_count_parsed dim bits G L W k hb hG hk)

theorem geCopyFoldedWindow_circuit_costs :
    Circ.cost? [] [] (elabAt ResourceProof.geGadgets [] 20 []
      (Circ.call "geCopyFoldedWindow" [.lit 9, .lit 3, .lit 5, .lit 0, .lit 4, .lit 3, .lit 60]
        MapExpr.idM)) = some { cliff := 1 } := rfl

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.geCopyFoldedWindow_R_count_parsed_holds
