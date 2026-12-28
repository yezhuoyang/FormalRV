import FormalRV.QParamPPM.Ast
import FormalRV.Core.Symbolic.Canon

/-!
# Canonical spelling of symbolic expressions in a `.qppm` file

This module is the Lean emitter's simplification pass: it re-spells every symbolic expression of a
`QppmFile` in the verified normal form `NExpr.canon`, the traversal the OCaml compiler performs
through its `nexpr_canon` service. `GExpr.canonOrSelf` canonicalizes one expression and keeps its
value (`GExpr.canonOrSelf_eval`), the `mapExprs` functions walk the AST, and `QppmFile.canonExprs`
applies the pass to a file before rendering. Spec blocks and `define` lines stay as written, and a
placement keeps its shape, so that only the offset of a shift map is canonicalized.
-/

namespace FormalRV.QParamPPM

open FormalRV.QParam.GateLang
open FormalRV.Descent (GateS)

/-- The canonical spelling when the bridge covers the expression, the expression itself otherwise
(a `recBand`, or a shape `GExpr.toN` refuses, is printed unchanged). -/
def GExpr.canonOrSelf (e : GExpr) : GExpr :=
  match FormalRV.Core.Symbolic.NExpr.canon e with
  | some e' => e'
  | none => e

/-- The pass preserves values: `canonOrSelf` means the same thing in every environment. -/
theorem GExpr.canonOrSelf_eval (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (GExpr.canonOrSelf e).eval env aenv = e.eval env aenv := by
  unfold GExpr.canonOrSelf
  cases h : FormalRV.Core.Symbolic.NExpr.canon e with
  | none => rfl
  | some e' => exact FormalRV.Core.Symbolic.NExpr.canon_eval env aenv e e' h

/-- Map `f` over the offset of a placement, keeping the `#i` shape `Render.mapOf` recognises. -/
def MapExpr.mapOffset (f : GExpr → GExpr) : MapExpr → MapExpr
  | .gen (.add a (.var v)) => .gen (.add (f a) (.var v))
  | .gen e => .gen e
  | .table es => .table (es.map f)

def GPred.mapExprs (f : GExpr → GExpr) : GPred → GPred
  | .testBit c n => .testBit (f c) (f n)
  | .isZero e => .isZero (f e)
  | .nonzero e => .nonzero (f e)

def PFactorS.mapExprs (f : GExpr → GExpr) (p : PFactorS) : PFactorS :=
  ⟨f p.qubit, p.kind, p.reg⟩

def CSite.mapExprs (f : GExpr → GExpr) (s : CSite) : CSite := ⟨f s.idx, s.reg⟩

def RotSym.mapExprs (f : GExpr → GExpr) (r : RotSym) : RotSym :=
  ⟨r.neg, f r.exp, r.axis.map (PFactorS.mapExprs f)⟩

/-- Apply `f` to every index expression of a body — the arms of `substEWithAvoid`, one for one,
with no binder hygiene needed because `f` introduces no names. -/
def QParamPPMAST.mapExprs (f : GExpr → GExpr) : QParamPPMAST → QParamPPMAST
  | .nop => .nop
  | .gate g => .gate (match g with
      | .I => .I
      | .X q => .X (f q)
      | .CX a b => .CX (f a) (f b)
      | .CCX a b c => .CCX (f a) (f b) (f c))
  | .rot r => .rot (RotSym.mapExprs f r)
  | .meas q c => .meas (f q) (f c)
  | .measP P d => .measP (P.map (PFactorS.mapExprs f)) (CSite.mapExprs f d)
  | .frameP P => .frameP (P.map (PFactorS.mapExprs f))
  | .frameC r => .frameC (RotSym.mapExprs f r)
  | .cond c b => .cond (CSite.mapExprs f c) (QParamPPMAST.mapExprs f b)
  | .app a b => .app (QParamPPMAST.mapExprs f a) (QParamPPMAST.mapExprs f b)
  | .embed o b => .embed (f o) (QParamPPMAST.mapExprs f b)
  | .ite p x y => .ite (GPred.mapExprs f p) (QParamPPMAST.mapExprs f x) (QParamPPMAST.mapExprs f y)
  | .forRange v l h b => .forRange v (f l) (f h) (QParamPPMAST.mapExprs f b)
  | .forRangeH v l h b => .forRangeH v (f l) (f h) (QParamPPMAST.mapExprs f b)
  | .forRangeDown v h b => .forRangeDown v (f h) (QParamPPMAST.mapExprs f b)
  | .call nm as m => .call nm (as.map f) (MapExpr.mapOffset f m)
  | .prepMagic sp d => .prepMagic sp (f d)
  | .ppmRot ng ax e m al ah cl ch =>
      .ppmRot ng (ax.map (PFactorS.mapExprs f)) (f e) (f m) (f al) (f ah) (f cl) (f ch)
  | .parityC v n s q d =>
      .parityC v (f n) (CSite.mapExprs f s) (GPred.mapExprs f q) (CSite.mapExprs f d)
  | .prepAutoCcz d => .prepAutoCcz (f d)
  | .condNot c b => .condNot (CSite.mapExprs f c) (QParamPPMAST.mapExprs f b)

def PPMGadget.mapExprs (f : GExpr → GExpr) (g : PPMGadget) : PPMGadget :=
  { g with body := g.body.mapExprs f }

/-- Every index expression of the file: the unit header, each gadget body and the program.  Spec
blocks and `define` lines are text and stay as written. -/
def QppmFile.mapExprs (f : GExpr → GExpr) (file : QppmFile) : QppmFile :=
  { file with
    qubits := f file.qubits
    cwidth := f file.cwidth
    gadgets := file.gadgets.map (PPMGadget.mapExprs f)
    prog := file.prog.mapExprs f }

/-- The pass: the file with every index expression in the shared canonical spelling. -/
def QppmFile.canonExprs (file : QppmFile) : QppmFile :=
  file.mapExprs GExpr.canonOrSelf

end FormalRV.QParamPPM
