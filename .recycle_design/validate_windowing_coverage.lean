/-
  TRACK B validator — window COVERAGE of the multiply-add's multiplicand.

  Paper: main.tex:700-703 — "The multiply-add then needs to perform a sequence of additions
  controlled by the n main register qubits, the O(lg n) coset padding qubits, and the n/gsep
  reduced runway qubits.  Using windowed arithmetic, these additions are done in groups of size
  gmul with each group handled by one lookup addition."
  Script: estimate_costs.py:170 — `mul_in_bits = params.n + params.deviation_padding + 2`
          estimate_costs.py:165 — `piece_len = runway_sep + deviation_padding`  ⇒ gpad = pieceLen - gSep
          estimate_costs.py:164 — `piece_count = ceil(n / runway_sep)`

  So, in the repo's names:
      mulInBits(bits,gSep,pieceLen) = bits + (pieceLen - gSep) + ceil(bits/gSep)
      COVERAGE   : numWin * wMul >= mulInBits
      TIGHTNESS  : numWin = ceil(mulInBits / wMul)      (repo convention: exact tiling)
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.Program.GE2021QCLA
import FormalRV.Audit.CainXu2026.CainXuPPMProtocol

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GidneyWeld (flatC)
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args

def mulInBitsOf (bits gSep pieceLen : Nat) : Nat :=
  bits + (pieceLen - gSep) + ((bits + gSep - 1) / gSep)

-- CHECK against the script's own number at RSA-2048: n=2048, gsep=1024, pieceLen=1024+36.
#eval s!"script cross-check: mulInBits 2048 1024 1060 = {mulInBitsOf 2048 1024 1060} (estimate_costs.py:170 = 2086)"

/-- Which wires of the SOURCE (multiplicand) register does one multiply-add read as address bits?
    m=0, pass=0 ⇒ src = pBase (band [0, cosetWidth)), tgt = wBase. -/
def srcReads (e : VarEnv) : List Nat :=
  let c := Circ.instantiate env arrs 60000 e (gc "gMultiplyAddRwLoaded"
    [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 0, v "numWin", v "tSize", v "ctrl", v "cb"])
  let pB := (e.find? (fun p => p.1 == "pBase")).elim 0 (·.2)
  let wB := (e.find? (fun p => p.1 == "wBase")).elim 0 (·.2)
  ((Circ.wires e arrs c).eraseDups.filter (fun q => pB ≤ q && q < wB)).mergeSort (· ≤ ·)

def envOfK (e : VarEnv) (k : String) : Nat := (e.find? (fun p => p.1 == k)).elim 0 (·.2)

/-- The coverage predicate ON THE SHIPPED OBJECT. -/
def coverageOK (e : VarEnv) : Bool :=
  let mib := mulInBitsOf (envOfK e "bits") (envOfK e "gSep") (envOfK e "pieceLen")
  srcReads e == (List.range mib).map (fun i => envOfK e "pBase" + i)

def coverageReport (nm : String) (e : VarEnv) : String :=
  let mib := mulInBitsOf (envOfK e "bits") (envOfK e "gSep") (envOfK e "pieceLen")
  let rd := srcReads e
  s!"{nm}: wMul={envOfK e "wMul"} numWin={envOfK e "numWin"} product={envOfK e "wMul" * envOfK e "numWin"} mulInBits={mib} reads={rd} OK={coverageOK e}"

def envA : VarEnv := fullEnvG

def envB : VarEnv :=
  [ ("w",3), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",3), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

-- NEGATIVE CONTROLS: perturb the tiling; the check must BREAK.
def envB_under : VarEnv := envB.map (fun p => if p.1 == "numWin" then ("numWin", 2) else p)
def envB_over  : VarEnv := envB.map (fun p => if p.1 == "numWin" then ("numWin", 4) else p)
def envC : VarEnv := (envB.map (fun p => if p.1 == "wMul" then ("wMul", 1) else p)).map
                       (fun p => if p.1 == "numWin" then ("numWin", 9) else p)

#eval coverageReport "A  SHIPPED fullEnvG      " envA
#eval coverageReport "B  PROPOSED wMul=3,nW=3  " envB
#eval coverageReport "B- CONTROL  wMul=3,nW=2  " envB_under
#eval coverageReport "B+ CONTROL  wMul=3,nW=4  " envB_over
#eval coverageReport "C  alt      wMul=1,nW=9  " envC

/-- The DEAD-KEY control: does the shipped env's `w` change the circuit at all? -/
def deadWControl (e : VarEnv) : String :=
  let mk (wv : Nat) := flatC arrs (e.map (fun p => if p.1 == "w" then ("w", wv) else p))
    (Circ.instantiate env arrs 60000 (e.map (fun p => if p.1 == "w" then ("w", wv) else p))
      ge2021FullShor)
  s!"w=3 vs w=999 identical circuit? {mk 3 == mk 999} (len {(mk 3).length})"

#eval deadWControl envA
#eval deadWControl envB

/-! ## RE-LOWERING (Task 3) -/

def instAt (e : VarEnv) : Circ := Circ.instantiate env arrs 60000 e ge2021FullShor

def instQCLAAt (e : VarEnv) : Circ :=
  Circ.instantiate (FormalRV.Shor.Program.GE2021QCLA.qclaEnv
    FormalRV.Shor.Program.GE2021QCLA.fullLg FormalRV.Shor.Program.GE2021QCLA.fullAncBase)
    arrs 60000 e ge2021FullShorQCLAtermAlias
where
  ge2021FullShorQCLAtermAlias : Circ := FormalRV.Shor.Program.GE2021QCLA.ge2021FullShorQCLA

def qclaReport (nm : String) (e : VarEnv) : String :=
  let cOld := Circ.cost e arrs (instAt e)
  let cNew := Circ.cost e arrs (instQCLAAt e)
  let wOld := Circ.wireBound e arrs (instAt e)
  let wNew := Circ.wireBound e arrs (instQCLAAt e)
  s!"{nm}: ripple toff={cOld.toff} cliff={cOld.cliff} wires={wOld} | QCLA toff={cNew.toff} cliff={cNew.cliff} wires={wNew} | dToff={cNew.toff - cOld.toff} runwayCalls={(cNew.toff - cOld.toff) / 24}"

#eval qclaReport "A fullEnvG" envA
#eval qclaReport "B proposed" envB

open FormalRV.Audit.CainXu2026.CainXuPPMProtocol FormalRV.PPM.Prog in
def ppmReport (nm : String) (e : VarEnv) : String :=
  let c := instQCLAAt e
  let lp := circuitToCainXuLProg 1160 1000000 2000000 c
  let ws := (toffLayers 1160 (toffTriples c)).map (·.length)
  s!"{nm}: stmts={lp.length} timedLayers={timedLayers lp} magic={magicRequests lp} toff={(Circ.cost e arrs c).toff} wf={LProg.wf lp} | toffLayers={ws.length} narrow<5={(ws.filter (· < 5)).length} wide>=5={(ws.filter (· ≥ 5)).length} maxW={ws.foldl max 0} paperTimed={paperTimedLayers ws} avgW100={(Circ.cost e arrs c).toff * 100 / ws.length}"

#eval ppmReport "A fullEnvG" envA
#eval ppmReport "B proposed" envB
