-- TRACK C structural probe on the SHIPPED objects.
-- CLAIM: program-side (B) `gRunwayAdd` and analysis-side (A) plain Cuccaro are the SAME
-- PARAMETRIC FAMILY at different `gSep`. gRunwayAdd's trip count IS the paper's
-- piece_count = ceil(bits/gSep) (estimate_costs.py:164), so at gSep >= bits it is
-- ONE Cuccaro piece = A's shape.
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Shor.Program.GidneyWeld

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GE2021Paper

private def A : ArrEnv := []
private def V (s : String) : GExpr := GExpr.var s
private def L (n : Nat) : GExpr := GExpr.lit n

private def RA (bits gSep pieceLen : Nat) : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env A 200000
    [("bits", bits), ("gSep", gSep), ("pieceLen", pieceLen)]
    (Circ.call "gRunwayAdd" [V "bits", V "gSep", V "pieceLen", L 0])

private def CU (pieceLen : Nat) : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env A 200000 [("n", pieceLen)]
    (Circ.call "cuccaroAdder" [V "n", L 0])

private def toff (c : Circ) : Nat := (Circ.cost [] A c).toff
private def nwires (c : Circ) : Nat := ((Circ.wires [] A c).eraseDups).length

-- ANTI-VACUITY: exports NON-EMPTY (Circ.instantiate at 0 fuel returns the input unchanged).
#eval s!"NONEMPTY: RA(12,12,4) wires={nwires (RA 12 12 4)} toff={toff (RA 12 12 4)} hasCall={RA 12 12 4 |>.hasCall} | CU(4) wires={nwires (CU 4)} toff={toff (CU 4)}"

-- flatten to the canonical instruction list (the repo's own weld notion of circuit identity)
private def F (c : Circ) : List FormalRV.Shor.Program.GidneyWeld.Instr :=
  FormalRV.Shor.Program.GidneyWeld.flatC A [] c

-- CHECK S1: at gSep >= bits, gRunwayAdd IS one Cuccaro piece (A's shape).
#eval s!"S1  RA(12,12,4)==CU(4) : {decide (F (RA 12 12 4) == F (CU 4))} len={(F (RA 12 12 4)).length}"
#eval s!"S1  RA(16,16,5)==CU(5) : {decide (F (RA 16 16 5) == F (CU 5))} len={(F (RA 16 16 5)).length}"
#eval s!"S1  RA(10,99,4)==CU(4) : {decide (F (RA 10 99 4) == F (CU 4))} len={(F (RA 10 99 4)).length}"

-- NEGATIVE CONTROL S1-neg: at gSep < bits it must NOT collapse (runways PRESENT).
#eval s!"S1-neg RA(12,6,4)==CU(4) : {decide (F (RA 12 6 4) == F (CU 4))} len={(F (RA 12 6 4)).length}  (must be false)"
#eval s!"S1-neg RA(12,4,4)==CU(4) : {decide (F (RA 12 4 4) == F (CU 4))} len={(F (RA 12 4 4)).length}  (must be false)"

-- CHECK S2: toff(RA bits gSep pieceLen) == ceil(bits/gSep) * toff(CU pieceLen)
#eval
  let t := toff (CU 4)
  String.intercalate "\n"
    ([(12,12),(12,6),(12,4),(12,3),(12,2),(16,16),(16,8),(16,4)].map (fun bg =>
      let b := bg.1; let g := bg.2
      let pc := (b + g - 1) / g
      s!"S2 bits={b} gSep={g} piece_count={pc} toff={toff (RA b g 4)} expect={pc*t} ok={decide (toff (RA b g 4) == pc*t)}"))
