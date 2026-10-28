import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedSequences

/-!
# Checked reassociation of scoped target statements

This module reassociates already scoped target statements. `Shape` records a checked reassociation
(with `Shape.reverse`), `Shape.allocated` shows that every rule preserves both returned allocator
components and the represented channel by inverting the real allocator, and `join`, `normalize` and
`relate` compute shapes. Loop, branch and placement nodes are opaque atoms here: their bodies and layouts
are not normalized.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatedAssociation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation

inductive Shape : QParamPPMAST → QParamPPMAST → Type where
  | refl (p : QParamPPMAST) : Shape p p
  | app {a b x y : QParamPPMAST} : Shape a x → Shape b y → Shape (.app a b) (.app x y)
  | assoc (a b c : QParamPPMAST) : Shape (.app (.app a b) c) (.app a (.app b c))
  | unassoc (a b c : QParamPPMAST) : Shape (.app a (.app b c)) (.app (.app a b) c)
  | dropLeft (a : QParamPPMAST) : Shape (.app .nop a) a
  | addLeft (a : QParamPPMAST) : Shape a (.app .nop a)
  | dropRight (a : QParamPPMAST) : Shape (.app a .nop) a
  | addRight (a : QParamPPMAST) : Shape a (.app a .nop)
  | trans {a b c : QParamPPMAST} : Shape a b → Shape b c → Shape a c

def Shape.reverse {a b : QParamPPMAST} : Shape a b → Shape b a
  | .refl a => .refl a
  | .app x y => .app x.reverse y.reverse
  | .assoc a b c => .unassoc a b c
  | .unassoc a b c => .assoc a b c
  | .dropLeft a => .addLeft a
  | .addLeft a => .dropLeft a
  | .dropRight a => .addRight a
  | .addRight a => .dropRight a
  | .trans x y => .trans y.reverse x.reverse

theorem Shape.allocated {a b : QParamPPMAST} (s : Shape a b)
    {cfg : Placement} {before after : Cursor} {ae : ArrEnv} {dim : Nat} {env : VarEnv}
    {C : BaseCom dim} (h : AllocatedAs cfg before after ae dim env a C) :
    AllocatedAs cfg before after ae dim env b C := by
  induction s generalizing before after C with
  | refl => exact h
  | app x y ihx ihy =>
    obtain ⟨middle, A, B, ha, hb, he⟩ := h.app_inv
    exact ((ihx ha).app (ihy hb)).congr he
  | assoc => exact h.app_assoc
  | unassoc a b c =>
    obtain ⟨s1, A, BC, ha, hbc, he⟩ := h.app_inv
    obtain ⟨s2, B, D, hb, hc, hebc⟩ := hbc.app_inv
    apply ((ha.app hb).app hc).congr
    intro ρ
    rw [he, c_eval_useq, hebc]
    rfl
  | dropLeft =>
    obtain ⟨middle, A, B, ha, hb, he⟩ := h.app_inv
    obtain ⟨hs, hA⟩ := ha.nop_inv
    subst middle
    exact hb.congr (fun ρ ↦ by rw [he, c_eval_useq, hA])
  | addLeft =>
    exact ((AllocatedAs.nop cfg before ae dim env).app h).congr (fun _ ↦ rfl)
  | dropRight =>
    obtain ⟨middle, A, B, ha, hb, he⟩ := h.app_inv
    obtain ⟨hs, hB⟩ := hb.nop_inv
    subst after
    exact ha.congr (fun ρ ↦ by rw [he, c_eval_useq, hB])
  | addRight =>
    exact (h.app (AllocatedAs.nop cfg after ae dim env)).congr (fun _ ↦ rfl)
  | trans x y ihx ihy => exact ihy (ihx h)

structure Result (src : QParamPPMAST) where
  out : QParamPPMAST
  shape : Shape src out

def join (a b : QParamPPMAST) : Result (.app a b) :=
  match a with
  | .nop => ⟨b, .dropLeft b⟩
  | .app x y =>
      let tail := join y b
      let head := join x tail.out
      ⟨head.out, .trans (.assoc x y b)
        (.trans (.app (.refl x) tail.shape) head.shape)⟩
  | a => match b with
      | .nop => ⟨a, .dropRight a⟩
      | b => ⟨.app a b, .refl _⟩

def normalize : (src : QParamPPMAST) → Result src
  | .app a b =>
      let x := normalize a
      let y := normalize b
      let z := join x.out y.out
      ⟨z.out, .trans (.app x.shape y.shape) z.shape⟩
  | p => ⟨p, .refl p⟩

/-- Equality compares syntax only. No body, address or record-control rewrite is permitted. -/
def relate (a b : QParamPPMAST) : Option (Shape a b) :=
  if he : a = b then some (by cases he; exact .refl a)
  else
    let x := normalize a
    let y := normalize b
    if he : x.out = y.out then
      some (.trans x.shape (by rw [he]; exact y.shape.reverse))
    else none

#verify_clean Shape.reverse
#verify_clean Shape.allocated
#verify_clean join
#verify_clean normalize
#verify_clean relate

end FormalRV.QParamSpecPPM.AllocatedAssociation
