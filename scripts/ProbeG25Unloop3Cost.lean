/-
  scripts/ProbeG25Unloop3Cost.lean — SCRATCH PROBE for §30j's table-not-blind control.
  ⚠⚠ MEASURE THE FOUR CORNERS, DO NOT GUESS THEM.  §29d records a RETRACTION: two of its four
  single-table numbers were written "by analogy" with `gLoop4Step`'s pattern and BOTH were wrong,
  and one of the wrong ones was the value of the OTHER corner — a control that is still a true
  conjunction of `decide`s and still a lie about which table does what.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.Audit.Gidney2025.ResourceProof

/-- the same synthetic tables §29d uses, so the two controls are comparable. -/
def tanfP : Nat → Nat := fun j => (7 * j + 3) % 8
def tbarP : Nat → Nat := fun j => (7 * j + 8) % 8
def zeroT : Nat → Nat := fun _ => 0

/-- the pre-flight's own first kept point at `W3a = 3`:
    `w3=2 W3a=3 W3b=2 ell=2 (e=1) modulus=3 tOff=4096 ventC=2`. -/
def at3 (ta tb : Nat → Nat) : FormalRV.Shor.Program.GateLang.Cost :=
  u3Total 2 3 2 1 3 4096 2 ta tb

def main : IO Unit := do
  IO.println s!"── the four table-INDEPENDENT keys (must match the pre-flight: 126/882/164/0)"
  IO.println s!"   toff = {(at3 tanfP tbarP).toff}"
  IO.println s!"   t    = {(at3 tanfP tbarP).t}"
  IO.println s!"   meas = {(at3 tanfP tbarP).meas}"
  IO.println s!"   rot  = {(at3 tanfP tbarP).rot}"
  IO.println s!"── the FOUR CLIFFORD CORNERS"
  IO.println s!"   Tanf, Tbar   cliff = {(at3 tanfP tbarP).cliff}"
  IO.println s!"   Tanf, 0      cliff = {(at3 tanfP zeroT).cliff}"
  IO.println s!"   0,    Tbar   cliff = {(at3 zeroT tbarP).cliff}"
  IO.println s!"   0,    0      cliff = {(at3 zeroT zeroT).cliff}"
  IO.println s!"── and at W3a = 4 (2 rounds), the table-free keys (pre-flight: 250/1750/320/0)"
  let c4 := u3Total 2 4 2 1 3 4096 2 tanfP tbarP
  IO.println s!"   toff = {c4.toff}  t = {c4.t}  meas = {c4.meas}  rot = {c4.rot}"
