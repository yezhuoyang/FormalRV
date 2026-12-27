import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareAddNoCarry

/-!
# Placement of the parsed adder's cell assertions

This module places the parsed carry-free adder's cell assertions at a data offset: data move, physical
records stay fixed. `placeCell` keeps the quantum footprint below `3*n` and the absolute record band above
it (`data_placement`, `records_fixed`, `input_placement`); `requires_of_layout` keeps the source guard
admission explicit; `source_contract` interprets the adder's basis writers and places their cells; and
`call_lower` reuses the parsed lowering at the caller's data offset. The channel and arithmetic are the
shifted versions of the standalone proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarryPlacement

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets)
open HoareAddNoCarry ConstAdders

/-- The adder's quantum footprint is below `3*n`; its absolute record band is above it. -/
def placeCell (off n : Nat) (p : Nat × Bool) : Nat × Bool :=
  (if p.1 < 3 * n then off + p.1 else p.1, p.2)

theorem data_placement (off n a b : Nat) :
    (dataCells n a b).map (placeCell off n) = dataCellsAt off n a b := by
  apply List.map_congr_left
  intro p hp
  simp [placeCell, dataCells_bound n a b p hp]

theorem records_fixed (off n cb : Nat) (hcb : 3 * n ≤ cb) :
    (zeroBandCells cb (n - 1)).map (placeCell off n) = zeroBandCells cb (n - 1) := by
  conv_rhs => rw [← List.map_id (zeroBandCells cb (n - 1))]
  apply List.map_congr_left
  intro p hp
  obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  simp [placeCell, show ¬ cb + i < 3 * n by omega]

theorem input_placement (off n cb a b : Nat) (hcb : 3 * n ≤ cb) :
    (inputCells n cb a b).map (placeCell off n) = inputCellsAt off n cb a b := by
  rw [inputCells, List.map_append, data_placement, records_fixed off n cb hcb]
  rfl

/-- Source guard admission remains explicit, independently of the placement's separation check;
the placed row's guard reads the data base `base`. -/
theorem requires_of_layout (F dim n cb base : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hbase : c.lookupVar "base" = (base : ℂ))
    (hn2 : 2 ≤ n) (hsep : base + 3 * n ≤ cb) (hfit : cb + (n - 1) ≤ dim) :
    SProp'.holds gDefs F c row.requires := by
  refine ⟨holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) hn2,
    holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hbase)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn)))
      (valN_var _ _ _ _ _ hcb) hsep,
    holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb)
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hn) (evalF_lit_any _ _ _ _) (by omega)))
      (valN_var _ _ _ _ _ hd) hfit⟩

/-- Interpret the adder's basis writers `input`/`output`, then place their cells. This is a
canonical Triple, with fresh records and all arithmetic requirements retained from the
standalone contract, read at the shifted lowered body; the parsed row itself is the unplaced
coherent row of `HoareAddNoCarryRow` and is not restated here. -/
theorem source_contract (F dim off n cb a b : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = (n : ℂ)) (hcb : c.lookupVar "cb" = (cb : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (ha : c.lookupVar "a" = (a : ℂ)) (hb : c.lookupVar "b" = (b : ℂ))
    (hn2 : 2 ≤ n) (hsep : off + 3 * n ≤ cb) (hfit : cb + (n - 1) ≤ dim)
    (ha' : a < 2 ^ n) (hb' : b < 2 ^ n) :
    SProp'.holds gDefs F (c.withVar "base" (off : ℂ)) row.requires ∧
    Triple (satCells dim ((writerCells gDefs F c input).map (placeCell off n)))
      (addNoCarryComAt dim off n cb)
      (satCells dim ((writerCells gDefs F c output).map (placeCell off n))) := by
  refine ⟨requires_of_layout F dim n cb off _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hn)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hcb)
    (by simpa [Ctx.withVar, Ctx.lookupVar] using! hd) (by simp [Ctx.withVar, Ctx.lookupVar]) hn2
    hsep hfit, ?_⟩
  rw [input_cells F n cb a b c hn hcb ha hb (by omega),
    output_cells F n a b c hn ha hb, input_placement off n cb a b (by omega),
    data_placement]
  obtain ⟨J, rfl⟩ : ∃ J, n = J + 2 := ⟨n - 2, by omega⟩
  exact cells_contract_at dim off J cb a b hsep (by simpa using! hfit) ha' hb'

/-- Argument evaluation reuses the existing parsed lowering at the caller's data offset. -/
theorem call_lower (dim off n cb G : Nat) (env : VarEnv) (aenv : ArrEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [n, cb]) :
    (elabAt gGadgets aenv (G + 20) env (.call "gidneyAddNoCarry" args .idM)).toBaseCom
      aenv dim env off = some (addNoCarryComAt dim off n cb) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [.lit n, .lit cb] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using! congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "gidneyAddNoCarry" = some d := ⟨_, rfl⟩
  have hc : elabAt gGadgets aenv (G + 20) env (.call "gidneyAddNoCarry" args .idM) =
      elabAt gGadgets aenv (G + 20) env (.call "gidneyAddNoCarry" [.lit n, .lit cb] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 19) env hd args rfl,
      elab_call_idM gGadgets aenv (G + 19) env hd [.lit n, .lit cb] rfl, hlit]
    rfl
  rw [hc]
  exact MeasAdderShared.g_addNoCarry_lower dim off n cb G env env aenv

#verify_clean records_fixed
#verify_clean source_contract
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareAddNoCarryPlacement
