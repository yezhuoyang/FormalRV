import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.PointWitness
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.PaperPointRequires

/-!
# The GidneyEkera2021Fixed point, at which GE2021's parsed `requires` holds

GidneyEkera2021Fixed runs GE2021's program (`Compilation.ArtifactIsGE`) at another point of its parameters:
`bits = 2048`, `wExp = wMul = 3`, `gSep = 256` (eight carry-runway pieces of `pieceLen = 300`),
`cm = 44`, and Ekerå–Håstad's `ehM = 1023`, `ehL = 1003`, `ehA = 2^1030`, `ehR0 = 2^1006`,
`ehB = 8`, GE2021's. The kernel checks the arithmetic clauses of the decoded `requires` at the list
(`point_checks`), and GE2021's `PointWitness.requires_holds_of` gives the parsed top `requires` in
the list's witness context (`requires_at_point`). With it GE2021's source row holds at the point
(`source_row_at_point`): changing the windows, the runway spacing and the padding keeps the program
correct, with the recoverable outcome at least `0.99`. `layout_at_point` is the layout premises'
satisfiability.

These are the numbers of the VM's point, `Resource/Inputs/GE2021Fixed.inputs`, one for one: the same
register bases (`ge2021Layout` with the adder band beside the address zone, as GE2021's execution
inputs place it), the same `recSlots`, the same modulus. `N = p * q`, `g = 5` and `ehD` are the
certified witness `FormalRV.Shor.Witness.RSA2048` (RSA-2048-shaped, not the RSA challenge modulus;
the listing reads the modulus only through the tables' bounds); `g⁻¹ mod N` is GE2021's
witness's. The exact part of the printed success bound at these Ekerå–Håstad numbers is GE2021's
(`PaperPointRequires.success_bound_at_point`, the same `ehL`, `ehM`, `ehA`, `ehR0`, `ehB`).
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.GidneyEkera2021Fixed.PointRequires

open FormalRV.QParamSpec.QParamSpec
open GEFullStatePilot (newDefs newTop)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (measLaChainN)
open FormalRV.Audit.GidneyEkera2021.PointWitness (numericOK ctxOf ctxROf envOf aenvOf requires_holds_of
  source_row_of layout_of)
open FormalRV.Shor.Witness (paramOf)

/-- `N⁻¹ mod 2^(bits + cm)`, `cm = 44` -/
def Ninv : Nat :=
  336539813462230408058941629087464097427501600354537147116458039667097664352760126035223572439136453479306513733430058399827370929706443051786323958939154378642008425589123080186108197226082370494762423532881183266107713625910190675884443597795091632252162348814305063766976420188859066320829717899142572815563747378332918518577553410175570709430098594949785462345367911495908651252720419374597268073201140200641278285924395656414432099031715052081367798058694845334995641026926346385557071852336294426642531121698778732587601160013111839266327205182057602837911233514208258103047332970486601782223972391612515013544420380399124433

/-- the record slots the `requires` asks for -/
def recSlots : Nat :=
  measLaChainN 3 3 2048 1010 700 + 2026 + 1003 + 8 * (300 + 1)

/-- every parameter of `ge2021Ideal` that its `requires` reads, at the GidneyEkera2021Fixed point -/
def params : List (String × Nat) :=
  [("dim", 10282 + 1 + recSlots + 2 * 2 ^ 64 + 1),
    ("bits", 2048),
    ("cm", 44),
    ("N", FormalRV.Shor.Witness.RSA2048.N),
    ("Ninv", Ninv),
    ("g", FormalRV.Shor.Witness.RSA2048.g),
    ("gInv", FormalRV.Audit.GidneyEkera2021.PaperPointRequires.gInv),
    ("pBase", 0),
    ("wBase", 2408),
    ("outBase", 4816),
    ("addBase", 6908),
    ("wExp", 3),
    ("wMul", 3),
    ("W", 2048),
    ("gSep", 256),
    ("pieceLen", 300),
    ("addrZone", 7224),
    ("expWire", 7252),
    ("numMults", 1010),
    ("numWinMul", 700),
    ("tSize", 64),
    ("ctrl", 10282),
    ("nA", FormalRV.Shor.Witness.RSA2048.nA),
    ("ehM", FormalRV.Shor.Witness.RSA2048.ehM),
    ("ehL", FormalRV.Shor.Witness.RSA2048.ehL),
    ("ehD", FormalRV.Shor.Witness.RSA2048.ehD),
    ("recSlots", recSlots),
    ("ehA", 2 ^ 1030),
    ("ehR0", 2 ^ 1006),
    ("ehB", 8)]

/-- ★ **The arithmetic clauses of GE2021's decoded `requires` hold at the GidneyEkera2021Fixed point.** -/
theorem point_checks : numericOK params = true := by decide +kernel

/-- ★★ **GE2021's parsed top `requires` holds at the GidneyEkera2021Fixed point.** -/
theorem requires_at_point (F : Nat) : SProp'.holds newDefs (F + 6) (ctxOf params) newTop.requires :=
  requires_holds_of params (by simp [paramOf, params]) (by simp [paramOf, params])
    (by simp [paramOf, params]) (by simp [paramOf, params]) (by simp [paramOf, params])
    (by simp [paramOf, params]) point_checks F

/-- ★★★ **The source program is correct at the GidneyEkera2021Fixed point**: GE2021's parsed program, at these
windows, runways and padding, lowers to a command that meets its parsed `assumes`/`ensures` and
reads a recoverable outcome with probability at least `1 − ehTail(1003, 1023, 2^1030, 2^1006) −
2^{−8} ≥ 0.99` (GE2021's `rw_top_semantic`, through `PointWitness.source_row_of`). -/
theorem source_row_at_point (F fuel : Nat) :
    ∃ B : FormalRV.Framework.BaseCom (paramOf params "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets (aenvOf params)
          (fuel + 6 * (paramOf params "wExp" + paramOf params "wMul") + 50) (envOf params)
          GEFullStatePilot.newProg).toBaseCom (aenvOf params) (paramOf params "dim") [] 0 = some B ∧
      FormalRV.QParamSpec.Hoare.SemanticAt newTop newDefs (F + 6) (ctxROf params)
        (paramOf params "dim") B :=
  source_row_of params (by simp [paramOf, params]) (by simp [paramOf, params])
    (by simp [paramOf, params]) (by simp [paramOf, params]) (by simp [paramOf, params])
    (by simp [paramOf, params]) point_checks F fuel

/-- The layout premises of GE2021's `artifact_meets_printed_spec` are satisfiable at the point. -/
theorem layout_at_point :
    ∃ D Bmax Rmax ab mb ma : Nat, paramOf params "ctrl" + 1 + paramOf params "recSlots" ≤ D ∧
      D ≤ ab ∧ ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧ ma < paramOf params "dim" ∧ Bmax = 2 ^ 64 ∧
      Rmax = 2 ^ 64 :=
  layout_of params (by simp [paramOf, params])

end FormalRV.Audit.GidneyEkera2021Fixed.PointRequires

#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.PointRequires.point_checks
#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.PointRequires.requires_at_point
#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.PointRequires.source_row_at_point
#verify_clean FormalRV.Audit.GidneyEkera2021Fixed.PointRequires.layout_at_point
