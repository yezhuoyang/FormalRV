import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.Semantic.Shared.Lookup.UnaryQROM

/-!
# The lookup, lowered

`jcQROM` is the unary-iteration lookup of `Shared/Lookup/UnaryQROM`: its address bit `i` is the
exponent window's bit `i` below the window width `we` and the source register's bit `i - we` above
it (`jcAw`, the gadget's `(1 - (1 - we//d))·(eB + d - 1) + (1 - we//d)·(sB + d - 1 - we)`), its
ancillas are `[ancB, ancB + d)`, and its leaf writes the entry's `W` bits into `[tB, tB + W)`
ascending (`wordLeaf`).  `qrom_lower`: at every depth and enough fuel, the call lowers to
`qromCom (jcAw eB we sB) ancB (wordLeaf T W tB) cbRec` with `T b = T[tOff + b]`, its records
threaded through the recursion (`cbRec`, SegCoh's `recBand`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open FormalRV.Audit.Shared.UnaryQROM (qromCom wordLeaf splitCom cbRec)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)

/-- The wire of address bit `i`: the exponent window below `we`, the source register above. -/
def jcAw (eB we sB i : Nat) : Nat := if i < we then eB + i else sB + (i - we)

/-- the gadget's address expression at depth `d + 1` is `jcAw` at bit `d` -/
theorem jcAw_eval (eB we sB d : Nat) :
    (1 - (1 - we / (d + 1))) * (eB + d) + (1 - we / (d + 1)) * (sB + d - we) = jcAw eB we sB d := by
  unfold jcAw
  by_cases h : d < we
  · have h1 : 1 ≤ we / (d + 1) := (Nat.one_le_div_iff (by omega)).mpr (by omega)
    rw [ite_eq_left h, show 1 - we / (d + 1) = 0 by omega]
    omega
  · rw [ite_eq_right h, Nat.div_eq_of_lt (by omega)]
    omega

/-- the same at any nonzero depth `d`, as the admission obligations state it -/
theorem jcAw_eval_pos (eB we sB d : Nat) (h : d ≠ 0) :
    (1 - (1 - we / d)) * (eB + d - 1) + (1 - we / d) * (sB + d - 1 - we) =
      jcAw eB we sB (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h
  rw [show eB + (k + 1) - 1 = eB + k by omega, show sB + (k + 1) - 1 - we = sB + k - we by omega,
    show k + 1 - 1 = k by omega]
  exact jcAw_eval eB we sB k

/-- the table's entries at offset `tOff` -/
def jcEntry (aenv : ArrEnv) (tOff b : Nat) : Nat := FormalRV.Symbolic.tableOf aenv "T" (tOff + b)

section Lower

variable (aenv : ArrEnv) (env venv : VarEnv) (dim : Nat)

/-- a call's arguments enter the body as the literals of their values -/
theorem call_lits {n : String} {g : GadgetDef} (hfind : GadgetEnv.find jcGadgets n = some g)
    (args : List GExpr) (vals : List Nat) {M M' : MapExpr}
    (hM : M.isId = true) (hM' : M'.isId = true) (hargs : args.map (fun e ↦ e.eval env aenv) = vals)
    (f : Nat) (hr : isRev n = false) :
    elabAt jcGadgets aenv (f + 1) env (.call n args M) =
      elabAt jcGadgets aenv (f + 1) env (.call n (vals.map GExpr.lit) M') := by
  rw [FormalRV.QParam.elab_call_idM jcGadgets aenv f env hfind args hM hr,
    FormalRV.QParam.elab_call_idM jcGadgets aenv f env hfind _ hM' hr, ← hargs, List.map_map,
    List.map_map]
  rfl

/-- the simp set that lowers an elaborated gate node -/
macro "gate_simp" : tactic => `(tactic| simp [elabAt, Circ.instantiate, Circ.toBaseCom,
  FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst])

/-- the leaf: `for j < W: if T[tOff + base] bit j: CX(ctl, tB + j)` -/
theorem leaf_lower (W tB ctl base tOff F : Nat) :
    (elabAt jcGadgets aenv (F + 10) env
      (Circ.forRange "j" (FormalRV.Symbolic.NExpr.lit 0) (GExpr.lit W)
        (Circ.ite (GPred.testBit (FormalRV.Symbolic.NExpr.idx "T" ((GExpr.lit tOff).add
            (GExpr.lit base))) (FormalRV.Symbolic.NExpr.var "j"))
          (Circ.CX (GExpr.lit ctl) ((GExpr.lit tB).add (FormalRV.Symbolic.NExpr.var "j")))
          Circ.skip))).toBaseCom aenv dim venv 0 =
      some (wordLeaf (dim := dim) (jcEntry aenv tOff) W tB ctl base) := by
  rw [show F + 10 = (F + 9) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [FormalRV.Symbolic.NExpr.eval, Nat.sub_zero]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  rw [show F + 9 = (F + 8) + 1 by rfl, FormalRV.QParam.elab_ite]
  simp only [GPred.eval, FormalRV.Symbolic.NExpr.eval_idx, jcEntry]
  by_cases hb : (FormalRV.Symbolic.tableOf aenv "T" (tOff + base)).testBit k = true
  · simp [hb, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval,
      FormalRV.Symbolic.ScalarEnv.get]
  · simp [hb, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval,
      FormalRV.Symbolic.ScalarEnv.get]

/-- **`jcQROM` lowers to the shared unary-iteration lookup**, at every depth `d` and fuel at
least `12 d + 12`. -/
theorem qrom_lower (W eB we sB ancB tB tOff : Nat) : ∀ (d ctl base cb F : Nat),
    (elabAt jcGadgets aenv (F + 12 * d + 12) env (.call "jcQROM"
      ([d, W, eB, we, sB, ancB, tB, ctl, base, tOff, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
        aenv dim venv 0 =
      some (qromCom (jcAw eB we sB) ancB (wordLeaf (jcEntry aenv tOff) W tB) cbRec d ctl base cb)
  | 0, ctl, base, cb, F => by
      rw [show F + 12 * 0 + 12 = (F + 11) + 1 by ring,
        FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
      simp only [Circ.substE]
      rw [show F + 11 = (F + 10) + 1 by rfl, FormalRV.QParam.elab_ite]
      simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval]
      exact leaf_lower aenv env venv dim W tB ctl base tOff F
  | d + 1, ctl, base, cb, F => by
      rw [show F + 12 * (d + 1) + 12 = (F + 12 * d + 23) + 1 by ring,
        FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
      simp only [Circ.substE]
      rw [show F + 12 * d + 23 = (F + 12 * d + 22) + 1 by rfl, FormalRV.QParam.elab_ite]
      simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
        List.find?]
      have haw := jcAw_eval eB we sB d
      simp only [qromCom]
      rw [show F + 12 * d + 22 = (F + 12 * d + 21) + 1 by rfl, FormalRV.QParam.elab_seq]
      refine toBaseCom_seq aenv venv 0 _ _ _ _ (by gate_simp; rw [haw]) ?_
      rw [show F + 12 * d + 21 = (F + 12 * d + 20) + 1 by rfl, FormalRV.QParam.elab_seq]
      refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
      · rw [show F + 12 * d + 20 = (F + 12 * d + 19) + 1 by rfl,
          call_lits aenv env rfl _ [d, W, eB, we, sB, ancB, tB, ancB + d, base + 2 ^ d, tOff, cb]
            (M' := MapExpr.idM) (by rfl) rfl (by simp [FormalRV.Symbolic.NExpr.eval]) _ rfl,
          show F + 12 * d + 19 + 1 = (F + 8) + 12 * d + 12 by ring]
        exact qrom_lower W eB we sB ancB tB tOff d _ _ _ _
      rw [show F + 12 * d + 20 = (F + 12 * d + 19) + 1 by rfl, FormalRV.QParam.elab_seq]
      refine toBaseCom_seq aenv venv 0 _ _ _ _ (by gate_simp) ?_
      rw [show F + 12 * d + 19 = (F + 12 * d + 18) + 1 by rfl, FormalRV.QParam.elab_seq]
      refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
      · rw [show F + 12 * d + 18 = (F + 12 * d + 17) + 1 by rfl,
          call_lits aenv env rfl _ [d, W, eB, we, sB, ancB, tB, ancB + d, base, tOff, cb + 2 ^ d - 1]
            (M' := MapExpr.idM) (by rfl) rfl (by simp [FormalRV.Symbolic.NExpr.eval]) _ rfl,
          show F + 12 * d + 17 + 1 = (F + 6) + 12 * d + 12 by ring]
        exact qrom_lower W eB we sB ancB tB tOff d _ _ _ _
      rw [show F + 12 * d + 18 = (F + 12 * d + 17) + 1 by rfl, FormalRV.QParam.elab_seq]
      refine toBaseCom_seq aenv venv 0 _ _ _ _ (by gate_simp) ?_
      simp [elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval,
        FormalRV.Examples.Lookup.SegCohGeneric.blockComg,
        FormalRV.Examples.Lookup.SegCohGeneric.bodyComg, haw, cbRec]

/-- **`jcLookup` lowers to the shared split lookup**: depth `D = wq - 1`, the address's top bit
on the source register's top wire `sB + hq - 1`. -/
theorem lookup_lower (D hq W eB we sB ancB tB tOff cb F : Nat) :
    (elabAt jcGadgets aenv (F + 12 * D + 32) env (.call "jcLookup"
      ([D + 1, hq, W, eB, we, sB, ancB, tB, tOff, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
        aenv dim venv 0 =
      some (splitCom (jcAw eB we sB) ancB (wordLeaf (jcEntry aenv tOff) W tB) cbRec D (sB + hq - 1)
        cb) := by
  rw [show F + 12 * D + 32 = (F + 12 * D + 31) + 1 by ring,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  simp only [splitCom]
  rw [show F + 12 * D + 31 = (F + 12 * D + 30) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 12 * D + 30 = (F + 12 * D + 29) + 1 by rfl,
      call_lits aenv env rfl _ [D, W, eB, we, sB, ancB, tB, sB + hq - 1, 2 ^ D, tOff, cb]
        (M' := MapExpr.idM) (by rfl) rfl
        (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, List.find?]) _ rfl,
      show F + 12 * D + 29 + 1 = (F + 18) + 12 * D + 12 by ring]
    exact qrom_lower aenv env venv dim W eB we sB ancB tB tOff D _ _ _ _
  rw [show F + 12 * D + 30 = (F + 12 * D + 29) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by gate_simp) ?_
  rw [show F + 12 * D + 29 = (F + 12 * D + 28) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ (by gate_simp)
  rw [show F + 12 * D + 28 = (F + 12 * D + 27) + 1 by rfl,
    call_lits aenv env rfl _ [D, W, eB, we, sB, ancB, tB, sB + hq - 1, 0, tOff, cb + 2 ^ D - 1]
      (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, List.find?]) _ rfl,
    show F + 12 * D + 27 + 1 = (F + 16) + 12 * D + 12 by ring]
  exact qrom_lower aenv env venv dim W eB we sB ancB tB tOff D _ _ _ _

end Lower

#verify_clean qrom_lower
#verify_clean lookup_lower

end FormalRV.Audit.Jacinto2026.Driver
