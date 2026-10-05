/-
  scripts/probes/ProbeCainXuDraperGap.lean — SCRATCH PROBE.

  ★★★ **OURS − DRAPER, AT EVERY WIDTH, ON THE CIRCUIT RAIL.**

  Rail: `Circ.cost? [] [] (elabAt cxGadgets [] 400 [] <the CALL>)` — the elaboration of the real
  parse of `CainXu2026.prog`, priced by the frozen leaf costs (`xCtrlCost 2 = {t:=7, toff:=1}`).

  ⚠ THE POSITIVE TEST IS A MATCHING CLOSED FORM AT EVERY WIDTH.  A flat ratio at one width is not
  evidence; the table below prints the SET of gaps over the whole sweep, so a growing gap (wrong
  variant) and a flat gap (transcription) are distinguishable at a glance.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

def w (n : Nat) : Nat := (List.range 64).foldl (fun a i => a + (n >>> i) % 2) 0
def lg (n : Nat) : Nat := Nat.log 2 n

/-- Draper `oop-qcla-sec`, log-adder.tex:521-523. -/
def draperOopToff (n : Nat) : Int := 5*n - 3*(w n) - 3*(lg n) - 1
def draperOopCliff (n : Nat) : Int := 3*n - 1
/-- Draper `mod-2n-sec`, log-adder.tex:654-655. -/
def draperIpToff (n : Nat) : Int := 10*n - 6*(w (n-1)) - 6*(lg (n-1)) - 12
def draperIpCliff (n : Nat) : Int := 6*n - 7
/-- Draper `reversible-carry-status-sec` composite, eq. `oneway-size`, log-adder.tex:423-426. -/
def draperCarryToff (n : Nat) : Int := 4*n - 3*(w n) - 3*(lg n) - 1
/-- ⚠ NO PAPER ANCHOR — Draper builds no controlled adder.  This is OUR `.prog` line, restated. -/
def oursCtrlToff (n : Nat) : Int := 2*n + draperIpToff n
def oursCtrlCliff (n : Nat) : Int := 2*n + draperIpCliff n

def price (nm : String) (args : List GExpr) : Option Cost :=
  Circ.cost? [] [] (elabAt cxGadgets [] 400 [] (Circ.call nm args MapExpr.idM))

def dedup (l : List Int) : List Int := l.foldl (fun a x => if a.contains x then a else a ++ [x]) []

/-- Report the SET of `(ours − reference)` gaps over `ns`, plus the widths where it is nonzero. -/
def sweep (label : String) (ns : List Nat)
    (mk : Nat → List GExpr) (proj : Cost → Nat) (ref : Nat → Int) : IO Unit := do
  let mut gaps : List Int := []
  let mut bad : List Nat := []
  let mut refused : List Nat := []
  for n in ns do
    match price (label.splitOn " " |>.headD "") (mk n) with
    | none => refused := refused ++ [n]
    | some c =>
      let g : Int := (proj c : Int) - ref n
      gaps := gaps ++ [g]
      if g ≠ 0 then bad := bad ++ [n]
  let verdict := if refused ≠ [] then "REFUSED-TO-PRICE" else if bad.isEmpty then "EXACT" else "GAP"
  IO.println s!"  {label}: gaps={dedup gaps}  nonzero-at={bad}  refused={refused}  → {verdict}"

def main : IO Unit := do
  let big := (List.range 62).map (· + 3)          -- n = 3 .. 64, the domain `2 < n` admits
  let oop := (List.range 63).map (· + 2)          -- n = 2 .. 64, the domain `1 < n` admits
  let all := (List.range 64).map (· + 1)          -- n = 1 .. 64
  IO.println "══ qclaCarry (Draper eq. `oneway-size`, :423-426) ══"
  sweep "qclaCarry toffoli" all
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.toff) draperCarryToff
  sweep "qclaCarry clifford" all
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.cliff) (fun _ => 0)
  IO.println "══ qclaOutOfPlace (Draper `oop-qcla-sec`, :521-523) ══"
  sweep "qclaOutOfPlace toffoli" oop
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.toff) draperOopToff
  sweep "qclaOutOfPlace clifford" oop
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.cliff) draperOopCliff
  IO.println "══ qclaInPlace (Draper `mod-2n-sec`, :654-655) ══"
  sweep "qclaInPlace toffoli" big
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.toff) draperIpToff
  sweep "qclaInPlace clifford" big
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.cliff) draperIpCliff
  IO.println "══ qclaCtrlInPlace (⚠ NO PAPER ANCHOR — against our own `.prog` line) ══"
  sweep "qclaCtrlInPlace toffoli" big
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit 1, .lit (n+1), .lit 1, .lit (2*n+1),
               .lit (3*n+2), .lit (4*n+2), .lit (5*n+2)])
    (·.toff) oursCtrlToff
  sweep "qclaCtrlInPlace clifford" big
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit 1, .lit (n+1), .lit 1, .lit (2*n+1),
               .lit (3*n+2), .lit (4*n+2), .lit (5*n+2)])
    (·.cliff) oursCtrlCliff
  IO.println "══ t = 7·toffoli, the frozen cost model (rung 3) ══"
  sweep "qclaInPlace t" big
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.t) (fun n => 7 * draperIpToff n)
  IO.println "══ ⚠ NEGATIVE CONTROL — the sweep must FIRE on the OLD closed form ══"
  sweep "qclaInPlace toffoli" big
    (fun n => [.lit n, .lit (lg n), .lit 0, .lit n, .lit 1, .lit (2*n), .lit (4*n+1)])
    (·.toff) (fun n => 10*n - 6*(w n) - 6*(lg n) - 2)
