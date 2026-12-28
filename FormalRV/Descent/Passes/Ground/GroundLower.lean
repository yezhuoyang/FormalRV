import FormalRV.Descent.Passes.Ground.GroundSource
import FormalRV.Descent.Passes.SourceSubst

/-!
# Lowering relations: what the ground chain asks of "the source executes to"

The ground chain compares a compiled fragment with a command the source executes to.  It reads
that relation only through the laws of `Lowers`: every execution `GAt` is one (`of_gat`); it is
closed under the source's constructors (`seq`, `embed`, `ite`, `cif`, the three loops, an
identity-placed `call`); sources equal up to association and `skip` units have related commands
(`congr`); and on the three parity leaves it is the execution itself (`leaf_X`, `leaf_CX`,
`leaf_cRz`).  `GAt gs ae dim` is such a relation (`lowersGAt`), and with it every packet of the
chain is the statement about the source's own execution.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)

/-- **A lowering relation** `L env off c C`: at the parameter point `env` and offset `off` the
source `c` is compared with the command `C`.  The gadget and array environments are read off the
relation. -/
class Lowers (gs : outParam GadgetEnv) (ae : outParam ArrEnv) (dim : Nat)
    (L : VarEnv → Nat → Circ → BaseCom dim → Prop) : Prop where
  of_gat : ∀ {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim},
    GAt gs ae dim env off c C → L env off c C
  seq : ∀ {env : VarEnv} {off : Nat} {a b : Circ} {A B : BaseCom dim},
    L env off a A → L env off b B → L env off (.seq a b) (Com.useq A B)
  embed : ∀ {env : VarEnv} {off : Nat} {o : GExpr} {b : Circ} {C : BaseCom dim},
    L env (off + o.eval env ae) b C → L env off (.embed o b) C
  ite : ∀ {env : VarEnv} {off : Nat} {p : GPred} {a b : Circ} {C : BaseCom dim},
    L env off (if p.eval env ae then a else b) C → L env off (.ite p a b) C
  cif : ∀ {env : VarEnv} {off : Nat} {k : GExpr} {b : Circ} {B : BaseCom dim},
    L env off b B → L env off (.cif k b) (Com.meas (k.eval env ae) B Com.cskip)
  forRange : ∀ {env : VarEnv} {off : Nat} {v : String} {lo hi : GExpr} {b : Circ}
    (X : Nat → BaseCom dim),
    (∀ k < hi.eval env ae - lo.eval env ae, L ((v, lo.eval env ae + k) :: env) off b (X k)) →
      L env off (.forRange v lo hi b)
        ((List.range (hi.eval env ae - lo.eval env ae)).foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip)
  forRangeH : ∀ {env : VarEnv} {off : Nat} {v : String} {lo hi : GExpr} {b : Circ}
    (X : Nat → BaseCom dim),
    (∀ k < hi.eval env ae - lo.eval env ae, L ((v, lo.eval env ae + k) :: env) off b (X k)) →
      L env off (.forRangeH v lo hi b)
        ((List.range (hi.eval env ae - lo.eval env ae)).foldr
          (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
  forRangeDown : ∀ {env : VarEnv} {off : Nat} {v : String} {hi : GExpr} {b : Circ}
    (X : Nat → BaseCom dim),
    (∀ k < hi.eval env ae, L ((v, k) :: env) off b (X k)) →
      L env off (.forRangeDown v hi b)
        ((List.range (hi.eval env ae)).reverse.foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip)
  congr : ∀ {c c' : Circ}, SrcEquiv c c' → ∀ (env : VarEnv) (off : Nat) (C : BaseCom dim),
    L env off c C → ∃ C', L env off c' C' ∧ Related C C'
  call : GadgetsOK gs → ∀ {n : String} {args : List GExpr} {d : GadgetDef},
    gs.find n = some d → isRev n = false → ∀ (env : VarEnv) (off : Nat) (C : BaseCom dim),
      L (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off d.body C →
        L env off (.call n args MapExpr.idM) C
  leaf_X : ∀ {env : VarEnv} {off : Nat} {q : GExpr} {C : BaseCom dim},
    L env off (.X q) C → GAt gs ae dim env off (.X q) C
  leaf_CX : ∀ {env : VarEnv} {off : Nat} {a t : GExpr} {C : BaseCom dim},
    L env off (.CX a t) C → GAt gs ae dim env off (.CX a t) C
  leaf_cRz : ∀ {env : VarEnv} {off : Nat} {a t : GExpr} {C : BaseCom dim},
    L env off (.ctrl a (.Rz t (.lit 0))) C → GAt gs ae dim env off (.ctrl a (.Rz t (.lit 0))) C

/-- **The source's execution is a lowering relation.** -/
instance lowersGAt (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) :
    Lowers gs ae dim (GAt gs ae dim) where
  of_gat h := h
  seq ha hb := ha.seq hb
  embed h := GAt.embed_iff.mpr h
  ite h := GAt.ite_iff.mpr h
  cif h := GAt.cif_iff.mpr ⟨_, h, rfl⟩
  forRange X h := GAt.forRange_iff.mpr ⟨X, h, rfl⟩
  forRangeH X h := GAt.forRangeH_iff.mpr ⟨X, h, rfl⟩
  forRangeDown X h := GAt.forRangeDown_iff.mpr ⟨X, h, rfl⟩
  congr hx env off C h := (SrcEquiv.sound hx).1 env off C h
  call hgs _ _ _ hd hr env off C h := (GAt.call_iff gs ae dim hgs hd hr env off C).mpr h
  leaf_X h := h
  leaf_CX h := h
  leaf_cRz h := h

end FormalRV.Descent.Passes
