/-
  FormalRV/QParamPPM/CanonExprs.lean — THE SIMPLIFICATION PASS, LEAN SIDE.

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.7: every emitter re-spells the symbolic
  expressions it prints in the one verified normal form.  The OCaml compiler does it through
  `Qppm_ast.map_exprs` and the `nexpr_canon` service; this module is the same traversal for the
  Lean emitter (`scripts/emitters/EmitQppmExamples.lean`), over the Lean `.qppm` AST, with `NExpr.canon`
  (`Core/Symbolic/Canon.lean`, proved value-preserving by `NExpr.canon_eval`).

  ★ ADDITIVE.  Nothing here changes an existing definition; the emitter calls `QppmFile.canonExprs`
  once, before `Render.renderFile`.  Spec blocks and `define` lines are TEXT in `QppmFile` and are
  left as the author wrote them (the same rule the OCaml compiler follows).

  ⚠ A PLACEMENT KEEPS ITS SHAPE.  `Render.mapOf` prints `.gen (.add a (.var #i))` as `@ shift(a)`;
  re-spelling the whole map body could move `#i` and change the printed form, so only the offset
  `a` is canonicalised and a map of any other shape is printed as it is.
-/
import FormalRV.QParamPPM.Ast
import FormalRV.Core.Symbolic.Canon

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent (GateS)

/-- The canonical spelling when the bridge covers the expression, the expression itself otherwise
(a `recBand`, or a shape `GExpr.toN` refuses, is printed unchanged). -/
def GExpr.canonOrSelf (e : GExpr) : GExpr :=
  match FormalRV.Symbolic.NExpr.canon e with
  | some e' => e'
  | none => e

/-- ★★ The pass preserves values: `canonOrSelf` means the same thing in every environment. -/
theorem GExpr.canonOrSelf_eval (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (GExpr.canonOrSelf e).eval env aenv = e.eval env aenv := by
  unfold GExpr.canonOrSelf
  cases h : FormalRV.Symbolic.NExpr.canon e with
  | none => rfl
  | some e' => exact FormalRV.Symbolic.NExpr.canon_eval env aenv e e' h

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

/-- THE PASS: the file with every index expression in the shared canonical spelling. -/
def QppmFile.canonExprs (file : QppmFile) : QppmFile :=
  file.mapExprs GExpr.canonOrSelf

end FormalRV.QParamPPM
