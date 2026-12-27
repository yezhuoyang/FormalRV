import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct

/-!
# `powerProduct` in GE2021's parse: the `ppSpec` value chain and the lowering

This module ties the shared model of `powerProduct`
(`SharedGadgets/Semantic/Arithmetic/PhaseProducts/PowerProduct`) to `GE2021.prog`: the parsed `ppSpec` define
is `ppSpecBody` (`ge_ppSpec_lookup`) and evaluates to the model (`ge_ppFactor_value`, `ge_ppSpec_value`), and the
body lowers to the shared commands at GE2021's gadget table (`pp_inner_lower`, `pp_outer_lower`, `pp_lower`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ### §6b The value chain — `ppSpec` evaluates to `ppProd`

This ties the shared `ppSpec` model (§6, in `SharedGadgets/Semantic/Arithmetic/PhaseProducts/PowerProduct`)
to `GE2021.prog`: the `rfl` pin below is the artifact's own `define`, and the theorem after it says the parser's
`Π` arm computes the model.

Fuel `F + 2`: the `Π` body contains `bit(…)` applications, and `.app` is the one fuel-consuming
arm.  `valN_prod` reads the body at the same fuel it is handed, so the `bit`s must still have one
level left — `bit_value_gen` concludes at `F+1` from arguments at `F`. -/

/-- The pin.  If `GE2021.prog` re-spells `ppSpec`, this breaks before any row does. -/
theorem ge_ppSpec_lookup : geDefs.find? (fun p => p.1 == "ppSpec")
    = some ("ppSpec", { params := ["k", "a", "S"], body := ppSpecBody }) := rfl

/-- one factor of the `Π`, evaluated. -/
theorem ge_ppFactor_value (F : Nat) (c : Ctx) (a S j : Nat)
    (ha : SExpr.evalF geDefs F c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs F c (SExpr.var "S") = (S : ℂ))
    (hj : SExpr.evalF geDefs F c (SExpr.var "j") = (j : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
          ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))
      = ((ppFactor a S j : Nat) : ℂ) := by
  have hbS : SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [.var "S", .var "j"])
      = ((bitN S j : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c _ _ S j hS hj
  have hba : SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [.var "a", .var "j"])
      = ((bitN a j : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c _ _ a j ha hj
  refine evalF_add_nat geDefs (F + 1) c _ _ (1 - bitN S j) (bitN S j * bitN a j) ?_ ?_
  · exact valN_sub geDefs (F + 1) c _ _ 1 (bitN S j) (evalF_lit_any _ _ _ _) hbS
      (by have := bitN_lt_two S j; omega)
  · exact evalF_mul_nat geDefs (F + 1) c _ _ _ _ hbS hba

/-- **`ppSpec(k, a, S)` is `ppProd a S k`** — the `Π` arm, `bit`, and the ℕ-subtraction
side condition, all discharged.  `valN_sub`'s `hle` is where `bitN ≤ 1` is spent: ℂ subtraction
is honest and ℕ subtraction is monus, and they agree only because the factor is a bit. -/
theorem ge_ppSpec_value (F : Nat) (c : Ctx) (k a S : Nat)
    (hk : SExpr.evalF geDefs (F + 1) c (SExpr.var "k") = (k : ℂ))
    (ha : SExpr.evalF geDefs (F + 1) c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs (F + 1) c (SExpr.var "S") = (S : ℂ)) :
    SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = ((ppProd a S k : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = SExpr.evalF geDefs (F + 1)
          { c with vars := [("k", SExpr.evalF geDefs (F + 1) c (SExpr.var "k")),
                            ("a", SExpr.evalF geDefs (F + 1) c (SExpr.var "a")),
                            ("S", SExpr.evalF geDefs (F + 1) c (SExpr.var "S"))] ++ c.vars }
          ppSpecBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_ppSpec_lookup]
    rfl
  rw [hunf, hk, ha, hS]
  set c' : Ctx := { c with vars := [("k", ((k : Nat) : ℂ)), ("a", ((a : Nat) : ℂ)),
                                    ("S", ((S : Nat) : ℂ))] ++ c.vars } with hc'
  have hkc : SExpr.evalF geDefs (F + 1) c' (SExpr.var "k") = (k : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hc']; simp [Ctx.lookupVar])
  rw [ppSpecBody,
      valN_prod geDefs (F + 1) c' "j" (.var "k") _ k (fun j => ppFactor a S j) hkc ?_,
      foldl_ppFactor]
  intro j _hj
  refine ge_ppFactor_value F (c'.withVar "j" ((j : Nat) : ℂ)) a S j ?_ ?_ ?_
  · refine valN_var _ _ _ _ _ ?_; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  · refine valN_var _ _ _ _ _ ?_; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  · refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]

/-! ### §6f The lowering — two nested `toBaseCom_unrollAsc`, and the re-indexing made explicit -/

/-- **The inner loop lowers.**

Two environments, and they are not the same one.  `elabAt` reads `eenv` (which `elab_forRange`
extends with the loop binder); `toBaseCom` reads `venv` and is never extended.  Writing one `env`
for both is right only at the top level and wrong one loop in — the shape this lemma is used at.

`elab_forRange` also re-indexes `for 1 ≤ S < 2^i` from zero: trip `s` carries binder value
`1 + s` and the trip count is `2^i - 1`.  Both appear below. -/
theorem pp_inner_lower {aenv : ArrEnv} (dim addrBase ppBase i gf : Nat) (eenv venv : VarEnv)
    (hi0 : (GExpr.var "i").eval eenv aenv = i)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("S", x) :: eenv) aenv = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("S", x) :: eenv) aenv = ppBase)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) aenv = i) :
    (elabAt geGadgets aenv (gf + 2) eenv
        (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
          (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
            ((GExpr.var "addrBase").add (.var "i"))
            (((GExpr.var "ppBase").add (.var "S")).add ((GExpr.lit 2).pow (.var "i")))))).toBaseCom
        aenv dim venv 0
      = some ((List.range (2 ^ i - 1)).foldl
          (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase i s)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow (GExpr.var "i")).eval eenv aenv - (GExpr.lit 1).eval eenv aenv
      = 2 ^ i - 1 := by
    show 2 ^ ((GExpr.var "i").eval eenv aenv) - 1 = _
    rw [hi0]
  rw [hcnt]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun s => ppInnerCom dim addrBase ppBase i s) (fun s => ?_) (2 ^ i - 1)
  rw [FormalRV.QParam.elab_CCX]
  have h1 : (GExpr.lit 1).eval eenv aenv = 1 := rfl
  have hS : ∀ x : Nat, (GExpr.var "S").eval (("S", x) :: eenv) aenv = x := by
    intro x; simp [nexpr_eval]
  rw [h1]
  show (some (Com.embedU (BaseUCom.CCX
      (0 + ((GExpr.var "ppBase").eval _ aenv + (GExpr.var "S").eval _ aenv))
      (0 + ((GExpr.var "addrBase").eval _ aenv + (GExpr.var "i").eval _ aenv))
      (0 + (((GExpr.var "ppBase").eval _ aenv + (GExpr.var "S").eval _ aenv)
            + 2 ^ ((GExpr.var "i").eval _ aenv))))) : Option (BaseCom dim)) = _
  rw [hpb (1 + s), hab (1 + s), hi (1 + s), hS (1 + s)]
  simp only [Nat.zero_add]
  rfl

/-- **The outer loop lowers.**  Same re-indexing one level up, and the same two-environment
discipline: the cells elaborate at `("i", 1 + t) :: env` and lower at `env`. -/
theorem pp_outer_lower {aenv : ArrEnv} (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) aenv = ppBase)
    (hk : (GExpr.var "k").eval env aenv = k) (venv : VarEnv := env) :
    (elabAt geGadgets aenv (gf + 4) env
        (Circ.forRange "i" (.lit 1) (.var "k")
          (Circ.seq
            (Circ.CX ((GExpr.var "addrBase").add (.var "i"))
              ((GExpr.var "ppBase").add ((GExpr.lit 2).pow (.var "i"))))
            (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
              (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
                ((GExpr.var "addrBase").add (.var "i"))
                (((GExpr.var "ppBase").add (.var "S")).add
                  ((GExpr.lit 2).pow (.var "i")))))))).toBaseCom aenv dim venv 0
      = some ((List.range (k - 1)).foldl
          (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : (GExpr.var "k").eval env aenv - (GExpr.lit 1).eval env aenv = k - 1 := by rw [hk]; rfl
  rw [hcnt]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun t => ppOuterCom dim addrBase ppBase t) (fun t => ?_) (k - 1)
  have h1 : (GExpr.lit 1).eval env aenv = 1 := rfl
  have hiv : (GExpr.var "i").eval (("i", 1 + t) :: env) aenv = 1 + t := by simp [nexpr_eval]
  rw [h1, FormalRV.QParam.elab_seq]
  -- `ppOuterCom` is a `def` and does not unfold for unification; `refine` cannot see the
  --   `Com.useq` it must match until it does.
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq (dim := dim) aenv venv 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_CX]
    show (some (Com.embedU (BaseUCom.CNOT
        (0 + ((GExpr.var "addrBase").eval _ aenv + (GExpr.var "i").eval _ aenv))
        (0 + ((GExpr.var "ppBase").eval _ aenv + 2 ^ ((GExpr.var "i").eval _ aenv)))))
        : Option (BaseCom dim)) = _
    rw [hab (1 + t), hpb (1 + t), hiv]
    simp only [Nat.zero_add]
  · exact pp_inner_lower (aenv := aenv) dim addrBase ppBase (1 + t) gf (("i", 1 + t) :: env) venv hiv
      (fun x => by simpa [nexpr_eval] using! hab (1 + t))
      (fun x => by simpa [nexpr_eval] using! hpb (1 + t))
      (fun x => by simp [nexpr_eval])

/-- **The whole body lowers** — prefix, then the outer fold.
The body is right-nested: `seq X (seq CX loop)`, so the lowering is `useq X (useq CX fold)` and
not `useq (useq X CX) fold`. -/
theorem pp_lower {aenv : ArrEnv} (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    (hab0 : (GExpr.var "addrBase").eval env aenv = addrBase)
    (hpb0 : (GExpr.var "ppBase").eval env aenv = ppBase)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) aenv = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) aenv = ppBase)
    (hk : (GExpr.var "k").eval env aenv = k) (venv : VarEnv := env) :
    (elabAt geGadgets aenv (gf + 6) env ppLoop).toBaseCom aenv dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.X ppBase))
          (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
            ((List.range (k - 1)).foldl
              (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip))) := by
  rw [ppLoop, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq (dim := dim) aenv venv 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_X]
    show (some (Com.embedU (BaseUCom.X (0 + (GExpr.var "ppBase").eval env aenv)))
        : Option (BaseCom dim)) = _
    rw [hpb0]; simp only [Nat.zero_add]
  · rw [FormalRV.QParam.elab_seq]
    refine toBaseCom_seq (dim := dim) aenv venv 0 _ _ _ _ ?_ ?_
    · rw [FormalRV.QParam.elab_CX]
      have h1 : (GExpr.lit 1).eval env aenv = 1 := rfl
      show (some (Com.embedU (BaseUCom.CNOT
          (0 + (GExpr.var "addrBase").eval env aenv)
          (0 + ((GExpr.var "ppBase").eval env aenv + (GExpr.lit 1).eval env aenv))))
          : Option (BaseCom dim)) = _
      rw [hab0, hpb0, h1]; simp only [Nat.zero_add]
    · exact pp_outer_lower (aenv := aenv) dim addrBase ppBase k gf env hab hpb hk venv

end FormalRV.Audit.GidneyEkera2021.SemanticProof
