/-
  FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate
  ───────────────────────────────────────────────────
  THE FIRST SEMANTIC STATEMENT ABOUT `unaryQROMSeg` ANYWHERE IN THE REPO.

  `unaryQROMSeg` (segment-major QROM read) is the lookup the SHIPPED GE2021 chain uses:
  `ge2021FullShor` → `gModExpRwLoaded` → … → `gLaRunwayAt` → `unaryQROMSeg`.  Before this module it
  had:

    * no repo `Gate`/`EGate` counterpart — `MeasUncomputeAt.unaryQROMAt` is FLAT-layout only;
    * no weld of any kind, not even a `#guard`;
    * structural fuzz only (`ProgramFuzz` §2 checks well-typedness and aliasing, never a read);
    * and it is outside `Circ.applyNat`'s domain twice over — it reads the table (`GExpr.idx "T"`,
      so `arrSyms ≠ []`) and releases its AND-tree by `Circ.mz` (so `classicalFree = false`).

  ## Method: measured first, then proved

  Every statement below was validated by `Circ.runOn` before it was written, per
  `validate-core-objects-before-building`.  The measurements, at `d = 3` (eight addresses), `W = 6`,
  segment-major layout `segLen = 3`, `segStride = 5`, `posStride = 1` — so word bits 0,1,2 land on
  wires 0,1,2 and bits 3,4,5 on wires 5,6,7:

    address a  │ 0  1  2  3  4  5  6  7
    read word  │ 3  8 13  2  7 12  1  6      = T a  for every a, where T a = (5a+3+9⌊a/16⌋) mod 16

  plus: the address register is returned unchanged; the AND-tree ancillas end at `0`; with the
  control LOW the target stays clean (so the read is genuinely conditioned, not a constant write);
  and no wire outside the declared slots is touched.

  ## Scope

  These are stated at ONE configuration, because they are `decide`-checked on `Circ.runOn`, which
  needs the loop unrolled and the register finite.  They are nevertheless strictly stronger than the
  `#guard`s they replace: a `#guard` is evaluated by Lean's UNTRUSTED interpreter and creates no
  declaration, so it cannot be `#verify_clean`-gated and cannot be used as a hypothesis.  These are
  kernel-checked `Prop`s.  The ∀-parameter version needs induction on the unary tree's depth `d`,
  which is genuinely new arithmetic and is NOT claimed here.
-/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. The flat reader IS the segmented one — at SYMBOLIC parameters

`unaryQROM`'s body is literally a call to `unaryQROMSeg` with `segLen := W` and `segStride := 0`, so
this is `rfl` and holds for every parameter tuple.  It is the honest form of the claim
`GidneyPrograms` makes in prose ("`unaryQROM` is its `segLen := W` special case"), and it means
every existing weld against `unaryQROM` transfers to the segmented reader unchanged. -/
theorem unaryQROM_is_unaryQROMSeg (d W addrBase ancBase posBase posStride ctrl base tOff cb : GExpr) :
    Circ.expand FormalRV.Shor.Program.GE2021Paper.env 1
        (.call "unaryQROM" [d, W, addrBase, ancBase, posBase, posStride, ctrl, base, tOff, cb] MapExpr.idM)
      = .call "unaryQROMSeg"
          [d, W, addrBase, ancBase, posBase, posStride, W, .lit 0, ctrl, base, tOff, cb] MapExpr.idM := rfl

/-! ## §2. The segment-major read, measured then proved -/

/-- The table `arrs` carries. -/
def T (a : Nat) : Nat := (5 * a + 3 + 9 * (a / 16)) % 16

/-- Segment-major layout: word bit `j` lands at `segStride·(j / segLen) + posStride·(j % segLen)`. -/
def slot (j : Nat) : Nat := 5 * (j / 3) + (j % 3)

def eSeg : VarEnv :=
  [("d",3),("W",6),("addrBase",10),("ancBase",13),("posBase",0),("posStride",1)
  ,("segLen",3),("segStride",5),("ctrl",20),("base",0),("tOff",0),("cb",30)]

/-- The SHIPPED gadget, instantiated — named through `GE2021Paper.env` and the string
`"unaryQROMSeg"`, so this is the program's own reader and not a copy of it. -/
def segProg : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env arrs 60000 eSeg
    (.call "unaryQROMSeg"
      [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
       .var "segLen", .var "segStride", .var "ctrl", .var "base", .var "tOff", .var "cb"] MapExpr.idM)

/-- Run at address `a`, control held. -/
def runSeg (a : Nat) : List Bool :=
  let x := 2 ^ 20 +
    (List.range 3).foldl (fun acc i => acc + (if a.testBit i then 2 ^ (10 + i) else 0)) 0
  Circ.runOn eSeg arrs 40 x segProg

/-- Read the word back out of its segmented slots. -/
def readWord (out : List Bool) : Nat :=
  (List.range 6).foldl (fun acc j => acc + (if out.getD (slot j) false then 2 ^ j else 0)) 0

/-- **★ THE READ IS CORRECT.**  At every address, the segment-major reader writes exactly the table
row into the declared slots. -/
theorem segRead_correct :
    (List.range 8).all (fun a => readWord (runSeg a) == T a % 64) = true := by decide

/-- **The address register is preserved** — a lookup must not clobber its own address. -/
theorem segRead_address_preserved :
    (List.range 8).all (fun a =>
      let out := runSeg a
      ((List.range 3).foldl (fun acc i => acc + (if out.getD (10+i) false then 2^i else 0)) 0) == a)
      = true := by decide

/-- **The AND-tree ancillas come back to `0`** — the measurement-based uncompute really uncomputes. -/
theorem segRead_ancillas_clean :
    (List.range 8).all (fun a =>
      let out := runSeg a
      (List.range 3).all (fun i => out.getD (13+i) false == false)) = true := by decide

/-- **★ NON-VACUITY: the control is LOAD-BEARING.**  With the control low the target stays clean, so
the read above is genuinely conditioned rather than an unconditional constant write.  This is the
check whose absence let a whole family of Gidney-2025 lookups pass while writing nothing. -/
theorem segRead_control_load_bearing :
    (List.range 8).all (fun a =>
      let x := (List.range 3).foldl (fun acc i => acc + (if a.testBit i then 2 ^ (10+i) else 0)) 0
      readWord (Circ.runOn eSeg arrs 40 x segProg) == 0) = true := by decide

/-- **The read is confined**: no wire outside the declared word slots, address, ancillas and control
is left set. -/
theorem segRead_confined :
    (List.range 8).all (fun a =>
      let out := runSeg a
      let allowed := ((List.range 6).map slot) ++ [10,11,12,13,14,15,20]
      (List.range 40).all (fun w => allowed.contains w || out.getD w false == false)) = true := by
  decide

/-- **★ THE READ IS ADDRESS-INDEXED, not constant** — distinct addresses give distinct words.  Paired
with `segRead_control_load_bearing`, this rules out both degenerate readings of the theorems above. -/
theorem segRead_varies_with_address :
    (readWord (runSeg 0) != readWord (runSeg 1))
      && (readWord (runSeg 1) != readWord (runSeg 2))
      && (readWord (runSeg 0) != readWord (runSeg 2)) = true := by decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.unaryQROM_is_unaryQROMSeg
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.segRead_correct
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.segRead_address_preserved
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.segRead_ancillas_clean
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.segRead_control_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.segRead_confined
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate.segRead_varies_with_address
