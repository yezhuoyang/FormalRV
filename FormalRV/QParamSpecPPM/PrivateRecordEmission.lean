import FormalRV.QParamSpecPPM.SSAReservation
import FormalRV.QParamPPM.ScopedCalls

/-! Materialize local private-outcome names in the existing PPM syntax. This is an untrusted
syntax producer: the existing compiler certificate checks its actual allocated circuit, and
SSA/access admission checks its emitted addresses. Renaming alone certifies neither property.
Calls must already be scoped; parametric loops and measured controls remain in the output. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrivateRecordEmission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamPPM.ScopedCalls (addIndex mulIndex)

abbrev Bindings := List (GExpr × GExpr)

def read (names : Bindings) (c : CSite) : Option CSite :=
  match c.reg with
  | .c => some c
  | .m => do
    let (_, fresh) ← names.find? (fun e ↦ e.1 == c.idx)
    some ⟨fresh, .m⟩

def renameAt (base : GExpr) (names : Bindings) :
    QParamPPMAST → Option (QParamPPMAST × GExpr × Bindings)
  | .nop => some (.nop, base, names)
  | .meas q r => some (.meas q r, base, names)
  | .prepMagic s q => some (.prepMagic s q, base, names)
  | .frameP ps => some (.frameP ps, base, names)
  | .measP ps r => match r.reg with
    | .c => some (.measP ps r, base, names)
    | .m => some (.measP ps ⟨base, .m⟩, addIndex base (.lit 1), (r.idx, base) :: names)
  | .app a b => do
    let (a', next, names') ← renameAt base names a
    let (b', last, names'') ← renameAt next names' b
    some (.app a' b', last, names'')
  | .cond c b => do
    let c' ← read names c
    let (b', next, _) ← renameAt base names b
    some (.cond c' b', next, names)
  | .embed off b => do
    let (b', next, names') ← renameAt base names b
    some (.embed off b', next, names')
  | .ite c a b => do
    let (a', next, _) ← renameAt base names a
    let (b', last, _) ← renameAt next names b
    some (.ite c a' b', last, names)
  | .forRange v lo hi b => do
    let pitch ← loopFootprint v hi (SSAReservation.width .m b)
    if !loopLayoutOK v lo base pitch then none else do
      let inside := addIndex base (mulIndex (loopOrdinal v lo) pitch)
      let (b', _, _) ← renameAt inside [] b
      some (.forRange v lo hi b', addIndex base (mulIndex (.sub hi lo) pitch), names)
  | .forRangeH v lo hi b => do
    let pitch ← loopFootprint v hi (SSAReservation.width .m b)
    if !loopLayoutOK v lo base pitch then none else do
      let inside := addIndex base (mulIndex (loopOrdinal v lo) pitch)
      let (b', _, _) ← renameAt inside [] b
      some (.forRangeH v lo hi b', addIndex base (mulIndex (.sub hi lo) pitch), names)
  | .forRangeDown v hi b => do
    let pitch ← loopFootprint v hi (SSAReservation.width .m b)
    if !loopLayoutOK v (.lit 0) base pitch then none else do
      let inside := addIndex base (mulIndex (.var v) pitch)
      let (b', _, _) ← renameAt inside [] b
      some (.forRangeDown v hi b', addIndex base (mulIndex hi pitch), names)
  | _ => none

def materialize (p : QParamPPMAST) : Option QParamPPMAST := (renameAt (.lit 0) [] p).map Prod.fst

#verify_clean read
#verify_clean renameAt
#verify_clean materialize

end FormalRV.QParamSpecPPM.PrivateRecordEmission
