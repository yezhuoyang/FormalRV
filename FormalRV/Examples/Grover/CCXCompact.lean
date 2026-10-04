import FormalRV.QParamSpecPPM.PrimitiveRuns.CCXCompilerCertificate

/-! The compact preparation/record schedule of the actual scoped CCX implementation.
Unlike the source emitter's reserved T slots, this schedule numbers preparations in
execution order: positive T consumes two, negative T consumes three. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FormalRV.Examples.Grover.CCXCompact
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation

def qz (t : GExpr) : RotSym := ⟨false,.lit 2,[⟨t,.z,.q⟩]⟩
def qx (t : GExpr) : RotSym := ⟨false,.lit 2,[⟨t,.x,.q⟩]⟩
def fz (t : GExpr) : RotSym := ⟨false,.lit 1,[⟨t,.z,.q⟩]⟩
def tz (neg : Bool) (xs : List GExpr) : RotSym := ⟨neg,.lit 3,xs.map (fun x => ⟨x,.z,.q⟩)⟩

def rotations (a b t : GExpr) : List RotSym :=
  [qz t,qx t,fz t,tz false [a],tz false [b],tz false [t],
    tz true [a,b],tz true [a,t],tz true [b,t],tz false [a,b,t],qx t,qz t]

theorem merge_eq (a b t : GExpr) :
    RotMerge.mergeCliffords (CCXCompilerCertificate.distinct a b t)
      (CCXCompilerCertificate.rotations a b t) = rotations a b t := by
  simp [RotMerge.mergeCliffords,RotMerge.mergeRotsAtDepth,RotMerge.mergeRotsAux,
    RotMerge.mergeableAt,RotMerge.findPartner,CCXCompilerCertificate.rotations,
    gateRotsSym,hRotsSym,cczRotsSym,closedE,nexpr_eval,
    PauliAlgebra.commutesDExact,PauliAlgebra.commutesD?,
    PauliAlgebra.factorAntiD?,PauliAlgebra.sameWireD?,rotations,qz,qx,fz,tz]

def layout (a b t : GExpr) : List (RotSym × Nat × Nat) :=
  [(qz t,0,0),(qx t,1,3),(fz t,2,6),
   (tz false [a],2,6),(tz false [b],4,12),(tz false [t],6,18),
   (tz true [a,b],8,24),(tz true [a,t],11,33),(tz true [b,t],14,42),
   (tz false [a,b,t],17,51),(qx t,19,57),(qz t,20,60)]

def cursor (st : Cursor) (i : Nat) : Cursor := ⟨.add st.base (.lit i),st.cmap⟩
def item (st : Cursor) (site : GExpr) (x : RotSym × Nat × Nat) : Item :=
  ⟨x.1,.add site (.lit x.2.1),cursor st x.2.2⟩
def items (cfg : Placement) (st : Cursor) (site a b t : GExpr) : List Item :=
  (layout a b t).map (item st site)

theorem rotation_pin (cfg : Placement) (st : Cursor) (site a b t : GExpr) :
    (items cfg st site a b t).map Item.rotation = rotations a b t := rfl

noncomputable def command (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b t : GExpr) : BaseCom dim :=
  ExactRunComposition.commandFrom (stages cfg env ae dim (items cfg st site a b t)) Com.cskip
noncomputable def junk (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b t : GExpr) : DensityMat dim → DensityMat dim :=
  ExactRunComposition.junkFrom (stages cfg env ae dim (items cfg st site a b t)) id
noncomputable def clean (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b t : GExpr) : List Nat :=
  ExactRunComposition.cleanPool (stages cfg env ae dim (items cfg st site a b t))

#verify_clean merge_eq
#verify_clean rotation_pin
end FormalRV.Examples.Grover.CCXCompact
