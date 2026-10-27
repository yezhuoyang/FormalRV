import FormalRV.Descent.Passes.Ground.GroundLeaf

/-!
# The `|CCZ>` template at one parameter point: its text

The P6 text `cczTelAt` instantiates to a flat instruction list (`inst_ccz`); the scoper renames its
twelve sites to the next twelve fresh ones and changes nothing else (`scopeL_ccz`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax (next next_eval axis_data axis_joint axis_anc)

/-- `CZ(u, v)` as three quarter gadgets, as an instruction list: sites `s 0, s 1, s 2`, keys
`m 0 … m 5`. -/
def czList (s m : Nat → GExpr) (u v : GExpr) : List QParamPPMAST :=
  NamedQuarterAllocation.instructions (s 0) (m 0) (m 1) ⟨true, .lit 2, [⟨u, .z, .q⟩]⟩ ++
    (NamedQuarterAllocation.instructions (s 1) (m 2) (m 3) ⟨true, .lit 2, [⟨v, .z, .q⟩]⟩ ++
      NamedQuarterAllocation.instructions (s 2) (m 4) (m 5)
        ⟨false, .lit 2, [⟨u, .z, .q⟩, ⟨v, .z, .q⟩]⟩)

/-- The `|CCZ>` template as an instruction list: sites `s 0 … s 11`, keys `m 0 … m 23`. -/
def cczList (s m : Nat → GExpr) (a b c : GExpr) : List QParamPPMAST :=
  [ .prepMagic .cczState (s 0)
  , .measP [⟨a, .z, .q⟩, ⟨s 0, .z, .anc⟩] ⟨m 0, .m⟩
  , .measP [⟨b, .z, .q⟩, ⟨s 1, .z, .anc⟩] ⟨m 1, .m⟩
  , .measP [⟨c, .z, .q⟩, ⟨s 2, .z, .anc⟩] ⟨m 2, .m⟩
  , .measP [⟨s 0, .x, .anc⟩] ⟨m 3, .m⟩
  , .measP [⟨s 1, .x, .anc⟩] ⟨m 4, .m⟩
  , .measP [⟨s 2, .x, .anc⟩] ⟨m 5, .m⟩
  , .cond ⟨m 3, .m⟩ (.frameP [⟨a, .z, .q⟩])
  , .cond ⟨m 4, .m⟩ (.frameP [⟨b, .z, .q⟩])
  , .cond ⟨m 5, .m⟩ (.frameP [⟨c, .z, .q⟩])
  , .cond ⟨m 0, .m⟩ (QParamPPMAST.seqAll (czList (fun i ↦ s (3 + i)) (fun i ↦ m (6 + i)) b c))
  , .cond ⟨m 1, .m⟩ (QParamPPMAST.seqAll (czList (fun i ↦ s (6 + i)) (fun i ↦ m (12 + i)) a c))
  , .cond ⟨m 2, .m⟩ (QParamPPMAST.seqAll (czList (fun i ↦ s (9 + i)) (fun i ↦ m (18 + i)) a b))
  , .cond ⟨m 0, .m⟩ (.cond ⟨m 1, .m⟩ (.frameP [⟨c, .z, .q⟩]))
  , .cond ⟨m 0, .m⟩ (.cond ⟨m 2, .m⟩ (.frameP [⟨b, .z, .q⟩]))
  , .cond ⟨m 1, .m⟩ (.cond ⟨m 2, .m⟩ (.frameP [⟨a, .z, .q⟩])) ]

/-- Literal sites and keys from a base. -/
def litFrom (k : Nat) : Nat → GExpr := fun i ↦ .lit (k + i)

/-- ★ **The `|CCZ>` template at a parameter point** is the instruction list at the evaluated
site, record base and operands. -/
theorem inst_ccz (genv : PPMGadgetEnv) (ae : ArrEnv) (env : VarEnv) (f : Nat)
    (s mb a b c : GExpr) :
    inst genv ae (f + 24) env (cczTelAt s mb a b c) =
      some (cczList (litFrom (s.eval env ae)) (litFrom (mb.eval env ae))
        (litE env ae a) (litE env ae b) (litE env ae c)) := by
  simp [cczTelAt, czQuartersAt, quarterAt, mAt, QParamPPMAST.seqAll, inst, litE, litF, litC,
    cczList, czList, litFrom, NamedQuarterAllocation.instructions,
    FormalRV.Symbolic.NExpr.eval, Nat.add_assoc]

/-- ★ **The scoper on the ground `|CCZ>` template**: its twelve sites become the next twelve
fresh ones; nothing else changes. -/
theorem scopeL_ccz (genv : PPMGadgetEnv) (F bb A : Nat) (am : AMap) (m : Nat → GExpr)
    (a b c : GExpr) :
    scopeL genv (F + 24) (.lit bb) am (cczList (litFrom A) m a b c) =
      some (cczList (litFrom bb) m a b c, .lit (bb + 12), []) := by
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  simp [cczList, czList, NamedQuarterAllocation.instructions, scopeL, inlineAt,
    QParamPPMAST.seqAll, axis, factor, litFrom, addIndex_lit, hy, Nat.add_assoc]

end FormalRV.Descent.Passes
