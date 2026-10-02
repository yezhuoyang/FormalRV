import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

namespace RefuteFuel

/-! THE FUEL SWEEP IS NON-MONOTONE: 19 → some, 20 → none, 21 → some.  WHAT DOES 19 READ? -/
#eval (List.range 12).map (fun i =>
  let f := 14 + i
  (f, Circ.cost? [] [] (elabAt cxGadgets [] f []
        (Circ.call "qclaRunwayAdd" [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22]
          MapExpr.idM))))

/-! …and for mulInPlaceConst / cosetPrepFromZero, whose columns are stated at off+17 / off+20. -/
#eval (List.range 14).map (fun i =>
  let f := 10 + i
  (f, Circ.cost? [] [] (elabAt cxGadgets [] f []
        (Circ.call "mulInPlaceConst" [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8]
          MapExpr.idM))))

#eval (List.range 14).map (fun i =>
  let f := 12 + i
  (f, Circ.cost? [] [] (elabAt cxGadgets [] f []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))))

/-! A THIRD, LARGER WIDTH for the runway: is 24 peels still enough?  (columns are at off+24, and
    the proof is generic, but if the CIRCUIT needed more fuel at a wider width the numeric control
    would be the degenerate one.) -/
#eval (List.range 8).map (fun i =>
  let f := 20 + i
  (f, Circ.cost? [] [] (elabAt cxGadgets [] f []
        (Circ.call "qclaRunwayAdd" [.lit 12, .lit 4, .lit 7, .lit 2, .lit 0, .lit 45]
          MapExpr.idM))))

end RefuteFuel
