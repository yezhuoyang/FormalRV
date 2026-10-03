import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Descent.Passes.AdmitContractPlaced

/-!
# Gidney2025 admission contracts

One `Contract` per gadget of `Gidney2025.prog`: a precondition on its formals and its
placement offset, and a rank that bounds its call depth.  `Q` is the quantum width (every gate and
measured qubit lies below it) and `D` the data width (every record lies in `[Q, D)`).

Two kinds of gadget:
* the adder family (`gidney*`, `prepMaskedP`, `prepConst`, `conditionalAddPNC`,
  `addConstNoCarry`) is written at base `0` and placed by `@ shift(base)`; its preconditions are
  stated relative to the placement offset `o` (gate wires `o + q`), while its records stay
  unshifted (a measurement writes the record it names);
* every other gadget names absolute wires and is called identity-placed from offset `0`; its
  precondition fixes `o = 0`.

Gadgets the program never reaches get `False`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

/-- The value a name has in an environment. -/
abbrev val (env : VarEnv) (x : String) : Nat := FormalRV.Symbolic.ScalarEnv.get env x

/-- Two wire intervals `[a, a + n)` and `[b, b + m)` are disjoint. -/
def Disj (a n b m : Nat) : Prop := a + n ≤ b ∨ b + m ≤ a

/-! ## Record widths, as the source writes them -/

/-- The first loop's records per window. -/
def r1W (w1 D : Nat) : Nat := 2 ^ w1 - w1 + 2 * D - 2

/-- The tail's release records per window. -/
def r2W (w1 : Nat) : Nat := 2 ^ (w1 / 2) + 2 ^ (w1 - w1 / 2) - w1 - 2

/-- The second loop's records (and its reversal's). -/
def l2W (D cl : Nat) : Nat := (D - cl) * (D + cl - 2)

/-- One step of the third loop. -/
def y3W (w3 ell : Nat) : Nat := 2 ^ (2 * w3) - 2 * w3 + 3 * ell

/-- One round of the third loop. -/
def x3W (w3 W3b ell : Nat) : Nat := W3b * (2 ^ (2 * w3) - 2 * w3 + 3 * ell) + ell + 1

/-- The third loop. -/
def l3W (w3 W3a W3b ell : Nat) : Nat :=
  2 ^ (2 * w3) - 2 * w3 - 1 + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 + 3 * ell) + ell + 1) +
    ell + 1

/-- One step of the fourth loop. -/
def r4W (w4 f : Nat) : Nat :=
  2 * (2 ^ w4 - w4) + 5 * f + 2 ^ (w4 / 2) + 2 ^ (w4 - w4 / 2) - w4

/-- One step of the reverse third loop. -/
def ruW (w3 ell : Nat) : Nat :=
  2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * ell + 5 + 2 * (2 ^ w3 - w3 - 1)

/-- The reverse third loop. -/
def u3W (w3 W3a W3b ell : Nat) : Nat :=
  (W3a - 2) * (2 * W3b * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * ell + 5 +
    2 * (2 ^ w3 - w3 - 1))) + 2 * ell + 2 + 2 * (2 ^ w3 - w3 - 1)

/-! ## Preconditions -/

variable (Q D : Nat)

def preCascade (n cs cb ts tb : Nat) : Prop :=
  ∀ i < n, cb + cs * i < Q ∧ tb + ts * i < Q ∧ cb + cs * i ≠ tb + ts * i

def prePP (k ab pp : Nat) : Prop := 1 ≤ k ∧ pp + 2 ^ k ≤ Q ∧ ab + k ≤ Q ∧ Disj ab k pp (2 ^ k)

def prePPR (k ab pp cb : Nat) : Prop :=
  pp + 2 ^ k ≤ Q ∧ ab + k ≤ Q ∧ Disj ab k pp (2 ^ k) ∧ Q ≤ cb ∧ cb + (2 ^ k - k - 1) ≤ D

def preFlips (kL kH lo hi : Nat) : Prop :=
  lo + 2 ^ kL ≤ Q ∧ hi + 2 ^ kH ≤ Q ∧ Disj lo (2 ^ kL) hi (2 ^ kH)

/-- A strided measured band: `W` wires `base + stride·k`, records `[cb, cb + W)`. -/
def preBand (W base stride cb : Nat) : Prop :=
  (∀ k < W, base + stride * k < Q) ∧ Q ≤ cb ∧ cb + W ≤ D

def preLookupPP (a W ab pp pb ps cb : Nat) : Prop :=
  prePP Q a ab pp ∧ (∀ j < W, pb + ps * j < Q ∧ Disj (pb + ps * j) 1 pp (2 ^ a)) ∧ Q ≤ cb ∧
    cb + (2 ^ a - a - 1) ≤ D

def preQftMeasure (base w gb g cb : Nat) : Prop :=
  1 ≤ w ∧ 1 ≤ g ∧ base + w ≤ Q ∧ gb + 3 * g ≤ Q ∧ Disj base w gb (3 * g) ∧ Q ≤ cb ∧
    cb + w + (w - 1) * (g - 1) ≤ D

/-- The first loop's layout: exponent below the dlog register, then address and phase products. -/
def preL1 (W1 w1 m Dn eb db ab pp cb : Nat) : Prop :=
  2 ≤ w1 ∧ 1 ≤ Dn ∧ eb + m ≤ db ∧ db + 3 * Dn ≤ ab ∧ ab + w1 ≤ pp ∧ pp + 2 ^ w1 ≤ Q ∧
    Q ≤ cb ∧ cb + W1 * r1W w1 Dn ≤ D

def preL2Step (n db cb : Nat) : Prop :=
  1 ≤ n ∧ db + 3 * (n + 1) ≤ Q ∧ Q ≤ cb ∧ cb + 2 * n - 1 ≤ D

def preL2 (Dn cl db cb : Nat) : Prop :=
  2 ≤ cl ∧ cl ≤ Dn ∧ db + 3 * Dn ≤ Q ∧ Q ≤ cb ∧ cb + l2W Dn cl ≤ D

/-- A third-loop step's layout: its dlog window `j`, its residue window `k`, the help register,
the address and the phase products. -/
def preStep3 (w3 ell db rb hb ab pp j k : Nat) : Prop :=
  1 ≤ w3 ∧ 1 ≤ ell ∧ db + 3 * (j * w3) + 3 * w3 ≤ rb ∧ rb + 3 * (k * w3) + 3 * w3 ≤ hb ∧
    hb + 3 * (ell + 2) ≤ ab ∧ ab + 2 * w3 ≤ pp ∧ pp + 2 ^ (2 * w3) ≤ Q

/-- The third loop's layout. -/
def preL3 (w3 W3a W3b ell db rb hb ab pp : Nat) : Prop :=
  1 ≤ w3 ∧ 1 ≤ ell ∧ db + 3 * (W3a * w3) ≤ rb ∧ rb + 3 * (W3b * w3) ≤ hb ∧ rb + 3 * (ell + 2) ≤ hb ∧
    hb + 3 * (ell + 2) ≤ ab ∧ ab + 2 * w3 ≤ pp ∧ pp + 2 ^ (2 * w3) ≤ Q

/-- The fourth loop's layout, at window `j` of `W4`. -/
def preL4 (w4 f acc rb ab pp j : Nat) : Prop :=
  2 ≤ w4 ∧ 1 ≤ f ∧ acc + 3 * (f + 2) ≤ rb ∧ rb + 3 * (j * w4) + 3 * w4 ≤ ab ∧ ab + w4 ≤ pp ∧
    pp + 2 ^ w4 ≤ Q

/-- The fourth loop's layout, all `W4` windows. -/
def preL4All (w4 W4 f acc rb ab pp : Nat) : Prop :=
  2 ≤ w4 ∧ 1 ≤ f ∧ acc + 3 * (f + 2) ≤ rb ∧ rb + 3 * (W4 * w4) ≤ ab ∧ ab + w4 ≤ pp ∧
    pp + 2 ^ w4 ≤ Q

/-- The program's register layout, read from the (global) environment. -/
def Lay (e : VarEnv) : Prop :=
  2 ≤ val e "w1" ∧ 2 ≤ val e "w3" ∧ 2 ≤ val e "w4" ∧ 2 ≤ val e "ell" ∧ 1 ≤ val e "f" ∧ 2 ≤ val e "cl" ∧
    val e "cl" ≤ val e "D" ∧ 2 ≤ val e "W3a" ∧ val e "W3a" * val e "w3" ≤ val e "D" ∧
    val e "expBase" + val e "m" ≤ val e "dlogBase" ∧
    val e "dlogBase" + 3 * (val e "D" + 2) ≤ val e "accBase" ∧
    val e "accBase" + 3 * (val e "f" + 2) ≤ val e "resBase" ∧
    val e "resBase" + 3 * (val e "W3b" * val e "w3") ≤ val e "helpBase" ∧
    val e "resBase" + 3 * (val e "ell" + 2) ≤ val e "helpBase" ∧
    val e "resBase" + 3 * (val e "W4" * val e "w4") ≤ val e "addrBase" ∧
    val e "helpBase" + 3 * (val e "ell" + 2) ≤ val e "addrBase" ∧
    val e "addrBase" + val e "w1" ≤ val e "ppBase" ∧
    val e "addrBase" + 2 * val e "w3" ≤ val e "ppBase" ∧
    val e "addrBase" + val e "w4" ≤ val e "ppBase" ∧
    val e "ppBase" + 2 ^ val e "w1" ≤ Q ∧ val e "ppBase" + 2 ^ (2 * val e "w3") ≤ Q ∧
    val e "ppBase" + 2 ^ val e "w4" ≤ Q

/-- One prime's record width, read from the environment. -/
def pWE (e : VarEnv) : Nat :=
  val e "W1" * r1W (val e "w1") (val e "D") + l2W (val e "D") (val e "cl") +
    l3W (val e "w3") (val e "W3a") (val e "W3b") (val e "ell") +
    val e "W4" * r4W (val e "w4") (val e "f") +
    u3W (val e "w3") (val e "W3a") (val e "W3b") (val e "ell") + l2W (val e "D") (val e "cl")

/-- The tail's record width. -/
def tailE (e : VarEnv) : Nat :=
  val e "W1" * r1W (val e "w1") (val e "D") + val e "D" + val e "W1" * r2W (val e "w1")

/-- One prime's saved third-loop records. -/
def rsE (e : VarEnv) : Nat := (val e "W3a" - 2) * val e "W3b" + 2

/-! ## The contract table -/

/-- ★ **The Gidney2025 contracts.**  Gadgets the program never calls get `False`. -/
def K : String → Contract
  -- the adder family, placed by shifts
  | "gidneyFirst" => ⟨fun _ o ↦ o + 5 ≤ Q, fun _ ↦ 0⟩
  | "gidneyInterior" => ⟨fun e o ↦ 1 ≤ val e "i" ∧ o + 3 * val e "i" + 5 ≤ Q, fun _ ↦ 0⟩
  | "gidneyLast" => ⟨fun e o ↦ o + 3 * val e "i" + 3 ≤ Q, fun _ ↦ 0⟩
  | "finalCxCascade" => ⟨fun e o ↦ o + 3 * val e "n" ≤ Q, fun _ ↦ 0⟩
  | "gidneyMeasInteriorRev" =>
      ⟨fun e o ↦ 1 ≤ val e "i" ∧ o + 3 * val e "i" + 5 ≤ Q ∧ Q ≤ val e "cb" ∧ val e "cb" < D,
        fun _ ↦ 0⟩
  | "gidneyMeasFirstRev" =>
      ⟨fun e o ↦ o + 5 ≤ Q ∧ Q ≤ val e "cb" ∧ val e "cb" < D, fun _ ↦ 0⟩
  | "prepMaskedP" =>
      ⟨fun e o ↦ 3 * val e "W" ≤ val e "flag" ∧ o + val e "flag" < Q, fun _ ↦ 0⟩
  | "prepConst" => ⟨fun e o ↦ o + 3 * val e "W" ≤ Q, fun _ ↦ 0⟩
  | "gidneyForwardProp" => ⟨fun e o ↦ o + 3 * val e "nSeg" + 2 ≤ Q, fun _ ↦ 1⟩
  | "gidneyForward" => ⟨fun e o ↦ 1 ≤ val e "n" ∧ o + 3 * val e "n" ≤ Q, fun _ ↦ 2⟩
  | "gidneyAddNoCarry" =>
      ⟨fun e o ↦ 1 ≤ val e "n" ∧ o + 3 * val e "n" ≤ Q ∧ Q ≤ val e "cb" ∧
        val e "cb" + (val e "n" - 1) ≤ D, fun _ ↦ 2⟩
  | "gidneyCompare" =>
      ⟨fun e o ↦ 1 ≤ val e "n" ∧ o + 3 * val e "n" + 3 ≤ Q ∧ Q ≤ val e "cb" ∧
        val e "cb" + val e "n" ≤ D, fun _ ↦ 3⟩
  | "conditionalAddPNC" =>
      ⟨fun e o ↦ 1 ≤ val e "W" ∧ 3 * val e "W" ≤ val e "flag" ∧ o + val e "flag" < Q ∧
        Q ≤ val e "cb" ∧ val e "cb" + (val e "W" - 1) ≤ D, fun _ ↦ 3⟩
  | "addConstNoCarry" =>
      ⟨fun e o ↦ 1 ≤ val e "W" ∧ o + 3 * val e "W" ≤ Q ∧ Q ≤ val e "cb" ∧
        val e "cb" + (val e "W" - 1) ≤ D, fun _ ↦ 3⟩
  | "gidneyModAddSub" =>
      ⟨fun e o ↦ o + 3 * (val e "bits" + 1) ≤ Q ∧ Q ≤ val e "cb" ∧
        val e "cb" + val e "bits" ≤ D, fun _ ↦ 3⟩
  | "gidneyModAddBackRec" =>
      ⟨fun e o ↦ o + 3 * val e "bits" + 6 ≤ Q ∧ Q ≤ val e "cb" ∧ val e "cb" + val e "bits" ≤ D ∧
        val e "cb" + val e "rOff" < D, fun _ ↦ 4⟩
  -- the absolute gadgets, identity-placed at offset 0
  | "cxCascade" =>
      ⟨fun e o ↦ o = 0 ∧ preCascade Q (val e "n") (val e "cStride") (val e "cBase")
        (val e "tStride") (val e "tBase"), fun _ ↦ 0⟩
  | "accYSwapG" =>
      ⟨fun e o ↦ o = 0 ∧ preCascade Q (val e "bits") (val e "aStride") (val e "aBase")
        (val e "yStride") (val e "yBase"), fun _ ↦ 1⟩
  | "powerProduct" =>
      ⟨fun e o ↦ o = 0 ∧ prePP Q (val e "k") (val e "addrBase") (val e "ppBase"), fun _ ↦ 0⟩
  | "powerProductRelease" =>
      ⟨fun e o ↦ o = 0 ∧ prePPR Q D (val e "k") (val e "addrBase") (val e "ppBase") (val e "cb"),
        fun _ ↦ 0⟩
  | "maskedPhaseFlips" =>
      ⟨fun e o ↦ o = 0 ∧ preFlips Q (val e "kL") (val e "kH") (val e "ppLow") (val e "ppHigh"),
        fun _ ↦ 0⟩
  | "mxDescending" | "mzDescending" =>
      ⟨fun e o ↦ o = 0 ∧ preBand Q D (val e "W") (val e "base") (val e "stride") (val e "cb"),
        fun _ ↦ 0⟩
  | "ventCorrectAt" =>
      ⟨fun e o ↦ o = 0 ∧ ∀ b < val e "width", val e "mBase" + val e "stride" * b < D ∧
        val e "tgtBase" + val e "tgtStride" * b < Q, fun _ ↦ 0⟩
  | "gQftStage" =>
      ⟨fun e o ↦ o = 0 ∧ val e "base" + val e "k" < Q ∧ Q ≤ val e "mb" ∧ val e "mb" < D,
        fun _ ↦ 0⟩
  | "gGradientPrep" => ⟨fun e o ↦ o = 0 ∧ val e "gradBase" + 3 * val e "g" ≤ Q, fun _ ↦ 0⟩
  | "scatterBand" =>
      ⟨fun e o ↦ o = 0 ∧ val e "accBase" + 3 * val e "maskBits" + 2 ≤ Q, fun _ ↦ 0⟩
  | "lookupPP" =>
      ⟨fun e o ↦ o = 0 ∧ preLookupPP Q D (val e "a") (val e "W") (val e "addrBase")
        (val e "ppBase") (val e "posBase") (val e "posStride") (val e "cb"), fun _ ↦ 1⟩
  | "gQftMeasure" =>
      ⟨fun e o ↦ o = 0 ∧ preQftMeasure Q D (val e "base") (val e "w") (val e "gradBase")
        (val e "g") (val e "cb"), fun _ ↦ 3⟩
  | "gLoop1" =>
      ⟨fun e o ↦ o = 0 ∧ preL1 Q D (val e "W1") (val e "w1") (val e "m") (val e "D")
        (val e "expBase") (val e "dlogBase") (val e "addrBase") (val e "ppBase") (val e "cb"),
        fun _ ↦ 3⟩
  | "gLoop2Step" | "gUnloop2Step" =>
      ⟨fun e o ↦ o = 0 ∧ preL2Step Q D (val e "n") (val e "dlogBase") (val e "cb"), fun _ ↦ 4⟩
  | "gLoop2" | "gUnloop2" =>
      ⟨fun e o ↦ o = 0 ∧ preL2 Q D (val e "D") (val e "cl") (val e "dlogBase") (val e "cb"),
        fun _ ↦ 5⟩
  | "gLoop3Step" =>
      ⟨fun e o ↦ o = 0 ∧ preStep3 Q (val e "w3") (val e "ell") (val e "dlogBase")
        (val e "resBase") (val e "helpBase") (val e "addrBase") (val e "ppBase") (val e "j")
        (val e "k") ∧ Q ≤ val e "cb" ∧ val e "cb" + y3W (val e "w3") (val e "ell") ≤ D ∧
        val e "rslot" < D, fun _ ↦ 5⟩
  | "gLoop3" =>
      ⟨fun e o ↦ o = 0 ∧ preL3 Q (val e "w3") (val e "W3a") (val e "W3b") (val e "ell")
        (val e "dlogBase") (val e "resBase") (val e "helpBase") (val e "addrBase")
        (val e "ppBase") ∧ 2 ≤ val e "W3a" ∧ Q ≤ val e "cb" ∧
        val e "cb" + l3W (val e "w3") (val e "W3a") (val e "W3b") (val e "ell") ≤ D ∧
        val e "recBase" + (val e "W3a" - 2) * val e "W3b" ≤ D, fun _ ↦ 6⟩
  | "gLoop4Step" =>
      ⟨fun e o ↦ o = 0 ∧ preL4 Q (val e "w4") (val e "f") (val e "accBase") (val e "resBase")
        (val e "addrBase") (val e "ppBase") (val e "j") ∧ Q ≤ val e "cb" ∧
        val e "cb" + r4W (val e "w4") (val e "f") ≤ D, fun _ ↦ 4⟩
  | "gLoop4" =>
      ⟨fun e o ↦ o = 0 ∧ preL4All Q (val e "w4") (val e "W4") (val e "f") (val e "accBase")
        (val e "resBase") (val e "addrBase") (val e "ppBase") ∧ Q ≤ val e "cb" ∧
        val e "cb" + val e "W4" * r4W (val e "w4") (val e "f") ≤ D, fun _ ↦ 5⟩
  | "gUnloop3Step" =>
      ⟨fun e o ↦ o = 0 ∧ preStep3 Q (val e "w3") (val e "ell") (val e "dlogBase")
        (val e "resBase") (val e "helpBase") (val e "addrBase") (val e "ppBase") (val e "j")
        (val e "k") ∧ Q ≤ val e "cb" ∧ val e "cb" + ruW (val e "w3") (val e "ell") ≤ D ∧
        val e "cb" + val e "rOff" < D, fun _ ↦ 4⟩
  | "gUnloop3HalfA" | "gUnloop3HalfB" =>
      ⟨fun e o ↦ o = 0 ∧ preL3 Q (val e "w3") (val e "W3a") (val e "W3b") (val e "ell")
        (val e "dlogBase") (val e "resBase") (val e "helpBase") (val e "addrBase")
        (val e "ppBase") ∧ val e "u2" + 3 ≤ val e "W3a" ∧ Q ≤ val e "cb" ∧
        val e "cb" + val e "W3b" * ruW (val e "w3") (val e "ell") ≤ D ∧
        val e "recBase" + (val e "W3a" - 2) * val e "W3b" < D, fun _ ↦ 5⟩
  | "gUnloop3Round" =>
      ⟨fun e o ↦ o = 0 ∧ preL3 Q (val e "w3") (val e "W3a") (val e "W3b") (val e "ell")
        (val e "dlogBase") (val e "resBase") (val e "helpBase") (val e "addrBase")
        (val e "ppBase") ∧ val e "u2" + 3 ≤ val e "W3a" ∧ Q ≤ val e "cb" ∧
        val e "cb" + 2 * val e "W3b" * ruW (val e "w3") (val e "ell") ≤ D ∧
        val e "recBase" + (val e "W3a" - 2) * val e "W3b" < D, fun _ ↦ 6⟩
  | "gUnloop3Rounds" =>
      ⟨fun e o ↦ o = 0 ∧ preL3 Q (val e "w3") (val e "W3a") (val e "W3b") (val e "ell")
        (val e "dlogBase") (val e "resBase") (val e "helpBase") (val e "addrBase")
        (val e "ppBase") ∧ Q ≤ val e "cb" ∧
        val e "cb" + (val e "W3a" - 2) * (2 * val e "W3b" * ruW (val e "w3") (val e "ell")) ≤ D ∧
        val e "recBase" + (val e "W3a" - 2) * val e "W3b" < D, fun _ ↦ 7⟩
  | "gUnloop3" =>
      ⟨fun e o ↦ o = 0 ∧ preL3 Q (val e "w3") (val e "W3a") (val e "W3b") (val e "ell")
        (val e "dlogBase") (val e "resBase") (val e "helpBase") (val e "addrBase")
        (val e "ppBase") ∧ 2 ≤ val e "W3a" ∧ Q ≤ val e "cb" ∧
        val e "cb" + u3W (val e "w3") (val e "W3a") (val e "W3b") (val e "ell") ≤ D ∧
        val e "recBase" + (val e "W3a" - 2) * val e "W3b" < D, fun _ ↦ 8⟩
  | "tailAfterPrimes" =>
      ⟨fun e o ↦ o = 0 ∧ Lay Q e ∧ Q ≤ val e "cb" ∧ val e "cb" + tailE e ≤ D, fun _ ↦ 4⟩
  | "gOnePrime" =>
      ⟨fun e o ↦ o = 0 ∧ Lay Q e ∧ Q ≤ val e "cb" ∧ val e "cb" + pWE e ≤ D ∧
        val e "recBase" + val e "i" * rsE e + (val e "W3a" - 2) * val e "W3b" < D, fun _ ↦ 9⟩
  | "gPrimes" =>
      ⟨fun e o ↦ o = 0 ∧ Lay Q e ∧ Q ≤ val e "cb" ∧ val e "cb" + val e "P" * pWE e ≤ D ∧
        val e "recBase" + val e "P" * rsE e ≤ D, fun _ ↦ 10⟩
  | "gApproxModexp" =>
      ⟨fun e o ↦ o = 0 ∧ Lay Q e ∧ val e "accBase" + 3 * val e "maskBits" + 2 ≤ Q ∧
        Q ≤ val e "cb" ∧ val e "cb" + val e "P" * pWE e + tailE e ≤ D ∧
        val e "recBase" + val e "P" * rsE e ≤ D, fun _ ↦ 11⟩
  | _ => ⟨fun _ _ ↦ False, fun _ ↦ 0⟩

variable (ae : ArrEnv)

/-! ## The obligations -/

/-- ★ **A gadget meets its contract**: its body is admitted under its precondition, every call
in it discharged by the callee's contract below the gadget's rank, either placement. -/
def GadgetOK (g : String) : Prop :=
  ∀ d, GadgetEnv.find g25SourceGadgets g = some d → ∀ R, dict d.body = some R → ∀ env off,
    (K Q D g).pre env off →
      AdmitL (CallKP g25SourceGadgets ae (K Q D) ((K Q D g).rank env)) (SynthOK D ae) D ae env
        off R

/-- ★ **An identity-placed call site from the callee's formals.** -/
theorem callKP_id {g : String} (ps : List String)
    (hps : ∀ d, GadgetEnv.find g25SourceGadgets g = some d → d.params = ps)
    (hex : ∃ d, GadgetEnv.find g25SourceGadgets g = some d) (hrev : isRev g = false)
    {as : List GExpr} (hlen : ps.length = as.length) {r : Nat} {env : VarEnv} {off : Nat}
    (hpre : (K Q D g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off)
    (hr : (K Q D g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallKP g25SourceGadgets ae (K Q D) r g as (.gen (.var "#i")) env off := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], ?_, Or.inl ⟨rfl, ?_⟩⟩
  · simpa only [calleeEnv, hp] using hr
  · simpa only [calleeEnv, hp] using hpre

/-- ★ **A shift-placed call site from the callee's formals**: the callee's precondition at the
caller's offset plus the shift. -/
theorem callKP_shift {g : String} (ps : List String)
    (hps : ∀ d, GadgetEnv.find g25SourceGadgets g = some d → d.params = ps)
    (hex : ∃ d, GadgetEnv.find g25SourceGadgets g = some d) (hrev : isRev g = false)
    {as : List GExpr} (hlen : ps.length = as.length) {r : Nat} {env : VarEnv} {off : Nat}
    (o : GExpr)
    (hpre : (K Q D g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) (off + o.eval env ae))
    (hr : (K Q D g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallKP g25SourceGadgets ae (K Q D) r g as (.gen (.add o (.var "#i"))) env off := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], ?_, Or.inr ⟨o, by simp [shiftOf, idxVar], ?_⟩⟩
  · simpa only [calleeEnv, hp] using hr
  · simpa only [calleeEnv, hp] using hpre

theorem params_of {g : String} {ps : List String}
    (h : (GadgetEnv.find g25SourceGadgets g).map (·.params) = some ps) :
    ∀ d, GadgetEnv.find g25SourceGadgets g = some d → d.params = ps := by
  intro d hd
  rw [hd] at h
  simpa using h

/-! ## Proof tactics -/

open FormalRV.Audit.Gidney2025.Compilation

set_option hygiene false in
/-- Unfold a gadget: find it, compute its IR, and read its precondition. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [g25SourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, preCascade, prePP, prePPR,
      preFlips, preBand, preLookupPP, preQftMeasure, preL1, preL2Step, preL2, preStep3, preL3,
      preL4, preL4All, Lay, pWE, tailE, rsE, Disj, r1W, r2W, l2W, y3W, x3W, l3W, r4W, ruW,
      u3W] at hpre ⊢))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

set_option hygiene false in
/-- A call site by the callee's contract, either placement, the callee's formals computed by
evaluation. -/
scoped macro "callk" : tactic => `(tactic| (
  first
    | refine callKP_id Q D ae _ (params_of rfl) ⟨_, rfl⟩ (by decide) rfl ?_ ?_
    | refine callKP_shift Q D ae _ (params_of rfl) ⟨_, rfl⟩ (by decide) rfl _ ?_ ?_
  all_goals (simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preCascade, prePP,
      prePPR, preFlips, preBand, preLookupPP, preQftMeasure, preL1, preL2Step, preL2, preStep3,
      preL3, preL4, preL4All, Lay, pWE, tailE, rsE, Disj, r1W, r2W, l2W, y3W, x3W, l3W, r4W, ruW,
      u3W] <;>
    try simp)))

/-- Split the obligations: conjunctions, binders, leaf runs by the run and backend checks, and
arithmetic by `omega` (with every power of two known positive).  Call sites are left open. -/
scoped macro "obl" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try (pow_pos; omega))))

/-- `obl`, then every remaining call site by its callee's contract. -/
scoped macro "auto_adm" : tactic => `(tactic| (obl; all_goals (try (callk; all_goals obl))))

#verify_clean callKP_id
#verify_clean callKP_shift
#verify_clean params_of

end FormalRV.Audit.Gidney2025.Compilation.Admission
