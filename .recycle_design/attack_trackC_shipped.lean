-- ADVERSARIAL PROBE: does the census's "runway-free collapse" hold at the SHIPPED
-- parameter point?  fullEnvG binds bits=6, gSep=3, pieceLen=4 (GE2021Paper.lean:1235).
-- piece_count = ceil(6/3) = 2, so the SHIPPED B has an INTERIOR RUNWAY.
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
private def F (c : Circ) : List FormalRV.Shor.Program.GidneyWeld.Instr :=
  FormalRV.Shor.Program.GidneyWeld.flatC A [] c

-- READ THE SHIPPED ENV, do not assume it.
private def envOf (k : String) : Nat :=
  ((fullEnvG.find? (fun p => p.1 == k)).map (·.2)).getD 0

#eval s!"SHIPPED fullEnvG: bits={envOf \"bits\"} gSep={envOf \"gSep\"} pieceLen={envOf \"pieceLen\"} => piece_count={(envOf \"bits\" + envOf \"gSep\" - 1) / envOf \"gSep\"}"

-- ANTI-VACUITY: the shipped-point export must be NON-EMPTY.
#eval s!"NONEMPTY shipped RA(6,3,4): wires={nwires (RA 6 3 4)} toff={toff (RA 6 3 4)} hasCall={(RA 6 3 4).hasCall} instrs={(F (RA 6 3 4)).length}"

-- ★ THE ATTACK: at the SHIPPED point, does B collapse to a plain Cuccaro adder?
#eval s!"ATTACK  shipped RA(6,3,4) == CU(4) : {decide (F (RA 6 3 4) == F (CU 4))}  (census's claim needs TRUE)"
#eval s!"ATTACK  shipped RA(6,3,4) == CU(6) : {decide (F (RA 6 3 4) == F (CU 6))}"
#eval s!"ATTACK  shipped RA(6,3,4) == CU(9) : {decide (F (RA 6 3 4) == F (CU 9))}"
#eval s!"ATTACK  lens: RA(6,3,4)={(F (RA 6 3 4)).length} CU(4)={(F (CU 4)).length} CU(6)={(F (CU 6)).length} CU(9)={(F (CU 9)).length}"

-- POSITIVE CONTROL: the census's own tested point DOES collapse (so the test discriminates).
#eval s!"POS-CTL RA(12,12,4) == CU(4) : {decide (F (RA 12 12 4) == F (CU 4))}  (must be TRUE)"

-- Is the SHIPPED point runway-free by the paper's piece_count law?
#eval s!"SHIPPED piece_count law: toff(RA 6 3 4)={toff (RA 6 3 4)} vs 1*toff(CU 4)={toff (CU 4)} vs 2*toff(CU 4)={2 * toff (CU 4)}"

-- Does the SHIPPED full program actually exercise gRunwayAdd at gSep < bits?
-- Count the wires the shipped gRunwayAdd touches vs a single piece.
#eval s!"SHIPPED wire span: RA(6,3,4) wires={nwires (RA 6 3 4)}  CU(4) wires={nwires (CU 4)}"
