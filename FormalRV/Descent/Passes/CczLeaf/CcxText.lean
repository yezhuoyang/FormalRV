import FormalRV.Descent.Passes.CczLeaf.Text

/-!
# The S-CCX template at one parameter point: its text

`Allocation.ccxTelAt` is the P6 text of rule S-CCX (OCaml `Ppmc.ccx_tel`): the `|CCZ>` template
with the target coupled through `X_t`, its frames `X_t`, and the fix-ups `CNOT(b,t)`, `CNOT(a,t)`
written joint quarter first, `CZ(a,b)` as before.  It instantiates to `ccxList` (`inst_ccx`), and
the scoper renames its twelve sites to the next twelve fresh ones (`scopeL_ccx`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (next next_eval axis_data axis_joint axis_anc)

/-- `CNOT(u, t)` as an instruction list. -/
def cnotList (s m : Nat → GExpr) (u t : GExpr) : List QParamPPMAST :=
  NamedQuarterAllocation.instructions (s 0) (m 0) (m 1)
    ⟨false, .lit 2, [⟨u, .z, .q⟩, ⟨t, .x, .q⟩]⟩ ++
    (NamedQuarterAllocation.instructions (s 1) (m 2) (m 3) ⟨true, .lit 2, [⟨u, .z, .q⟩]⟩ ++
      NamedQuarterAllocation.instructions (s 2) (m 4) (m 5) ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩)

/-- The S-CCX template as an instruction list: sites `s 0 … s 11`, keys `m 0 … m 23`. -/
def ccxList (s m : Nat → GExpr) (a b t : GExpr) : List QParamPPMAST :=
  [ .prepMagic .cczState (s 0)
  , .measP [⟨a, .z, .q⟩, ⟨s 0, .z, .anc⟩] ⟨m 0, .m⟩
  , .measP [⟨b, .z, .q⟩, ⟨s 1, .z, .anc⟩] ⟨m 1, .m⟩
  , .measP [⟨t, .x, .q⟩, ⟨s 2, .z, .anc⟩] ⟨m 2, .m⟩
  , .measP [⟨s 0, .x, .anc⟩] ⟨m 3, .m⟩
  , .measP [⟨s 1, .x, .anc⟩] ⟨m 4, .m⟩
  , .measP [⟨s 2, .x, .anc⟩] ⟨m 5, .m⟩
  , .cond ⟨m 3, .m⟩ (.frameP [⟨a, .z, .q⟩])
  , .cond ⟨m 4, .m⟩ (.frameP [⟨b, .z, .q⟩])
  , .cond ⟨m 5, .m⟩ (.frameP [⟨t, .x, .q⟩])
  , .cond ⟨m 0, .m⟩ (QParamPPMAST.seqAll (cnotList (fun i ↦ s (3 + i)) (fun i ↦ m (6 + i)) b t))
  , .cond ⟨m 1, .m⟩ (QParamPPMAST.seqAll (cnotList (fun i ↦ s (6 + i)) (fun i ↦ m (12 + i)) a t))
  , .cond ⟨m 2, .m⟩ (QParamPPMAST.seqAll (czList (fun i ↦ s (9 + i)) (fun i ↦ m (18 + i)) a b))
  , .cond ⟨m 0, .m⟩ (.cond ⟨m 1, .m⟩ (.frameP [⟨t, .x, .q⟩]))
  , .cond ⟨m 0, .m⟩ (.cond ⟨m 2, .m⟩ (.frameP [⟨b, .z, .q⟩]))
  , .cond ⟨m 1, .m⟩ (.cond ⟨m 2, .m⟩ (.frameP [⟨a, .z, .q⟩])) ]

/-- **The S-CCX template at a parameter point** is the instruction list at the evaluated
site, record base and operands. -/
theorem inst_ccx (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (f : Nat)
    (s mb a b t : GExpr) :
    inst genv ae (f + 24) env (ccxTelAt s mb a b t) =
      some (ccxList (litFrom (s.eval env ae)) (litFrom (mb.eval env ae))
        (litE env ae a) (litE env ae b) (litE env ae t)) := by
  simp [ccxTelAt, cnotQuartersAt, czQuartersAt, quarterAt, mAt, QParamPPMAST.seqAll, inst, litE,
    litF, litC, ccxList, cnotList, czList, litFrom, NamedQuarterAllocation.instructions,
    FormalRV.Symbolic.NExpr.eval, Nat.add_assoc]

/-- **The scoper on the ground S-CCX template**: its twelve sites become the next twelve
fresh ones; nothing else changes. -/
theorem scopeL_ccx (genv : PPMGadgetEnv) (F bb A : Nat) (am : AMap) (m : Nat → GExpr)
    (a b t : GExpr) :
    scopeL genv (F + 24) (.lit bb) am (ccxList (litFrom A) m a b t) =
      some (ccxList (litFrom bb) m a b t, .lit (bb + 12), []) := by
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  simp [ccxList, cnotList, czList, NamedQuarterAllocation.instructions, scopeL, inlineAt,
    QParamPPMAST.seqAll, axis, factor, litFrom, addIndex_lit, hy, Nat.add_assoc]

end FormalRV.Descent.Passes
