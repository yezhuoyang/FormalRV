import FormalRV.Audit.Jacinto2026.Semantic.Composition.Top
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.PaperPointRequires
import FormalRV.Shor.Witness.RSA2048
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.Witness.Context

/-!
# The monolithic point at which Jacinto's parsed `requires` holds

At the monolithic column (`bits = 2048`, `w_e = w_m = 5`, `c_pad = 28`, so `jL = 2076`), with
Ekerå–Håstad's `ehM = 1023`, `ehL = 1003` and `ehB = 3` (the largest the runway guard admits at
`c_pad = 28`), the parsed `requires` of `jacinto2026` holds (`requires_holds`), so the source row
`Driver.jc_top_semantic` is not vacuous at the paper's numbers: `source_row_at_point` is the row
at this point, conditional on the contracts there, and `source_row_at_point_full` the row with both
contracts discharged.

The register layout is the stored resource point's
([Inputs/monolithic.inputs](../../Resource/Inputs/monolithic.inputs)): the exponent window at 0,
the registers at 5 and 2081, the carries at 4157 and the lookup output at 6232, 8280 logical
qubits. `N = p * q`, `g = 5`, the primality of `p` and `q`, the period guard and the offset sum are
the certified witness `FormalRV.Shor.Witness.RSA2048`; `g⁻¹ mod N` is GE2021's. The lookup table
is the decoder of `FormalRV.Shor.Witness.Tables` (no entry is computed), the coset tables are their
defining formulas. The witness is RSA-2048-shaped; it is not a particular RSA challenge modulus
(the resource point's `N` is the challenge number, which the resource VM reads by bound only).
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Jacinto2026.PaperPointRequires

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Jacinto2026.Driver (JcReq JcReqRest jc_requires_of_req JcContracts
  JcCosetContracts)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)
open FormalRV.Shor.Witness (decodeTable decodeTable_clause paramOf witnessCtx witnessCtx_var)

/-- the records of the two coset initialisers, each `cm·(2·jL)` -/
def initRec : Nat := 28 * (2 * 2076)

/-- the records of one window's multiplication, `2·numWinMul·stepRec` -/
def windowRecords : Nat := 2 * 416 * 5206

/-- the readout's first record, after the initialisers' and the windows' records -/
def readBase : Nat := 2 * initRec + 606 * windowRecords

/-- the record slots the `requires` asks for -/
def recSlots : Nat := readBase + 2026 + 1003

/-- every parameter of `jacinto2026` that its `requires` reads -/
def params : List (String × Nat) :=
  [("dim", 8280 + recSlots), ("bits", 2048), ("cm", 28), ("jL", 2076), ("W", 2048),
    ("wExp", 5), ("wMul", 5), ("tSize", 1024), ("N", FormalRV.Shor.Witness.RSA2048.N),
    ("g", FormalRV.Shor.Witness.RSA2048.g),
    ("gInv", FormalRV.Audit.GidneyEkera2021.PaperPointRequires.gInv),
    ("nA", FormalRV.Shor.Witness.RSA2048.nA), ("ehM", FormalRV.Shor.Witness.RSA2048.ehM),
    ("ehL", FormalRV.Shor.Witness.RSA2048.ehL), ("ehD", FormalRV.Shor.Witness.RSA2048.ehD),
    ("numMults", 606), ("numWin", 606), ("numWinMul", 416), ("numFullExp", 605),
    ("numFullMul", 415), ("ehB", 3), ("stepRec", 5206), ("initRec", initRec),
    ("windowRecords", windowRecords), ("readBase", readBase), ("recSlots", recSlots),
    ("expWire", 0), ("aBase", 5), ("bBase", 2081), ("cBase", 4157), ("tBase", 6232),
    ("ehA", 2 ^ 1030), ("ehR0", 2 ^ 1006)]

def v (s : String) : Nat := paramOf params s

/-- the table formula the table clause reads, at one runway piece -/
def tableF : Nat → Nat → Nat → Nat → Nat :=
  GERunway.tableRwN ((v "bits" + v "bits" - 1) / v "bits") (v "N") (v "g") (v "gInv") (v "wExp")
    (v "wMul") (v "bits") (v "jL") (v "nA") (v "nA" + v "ehL")

/-- the lookup table: entry `((2m + pass)·numWinMul + k)·tSize + a` is `tableF m pass k a` -/
def T : Nat → Nat := decodeTable (v "numWinMul") (v "tSize") tableF

/-- the coset round constants, `2^r·N mod 2^jL` -/
def KC (r : Nat) : Nat := 2 ^ r * v "N" % 2 ^ v "jL"

/-- their complements, `2^jL − KC[r]` -/
def KCbar (r : Nat) : Nat := 2 ^ v "jL" - KC r

/-- The three tables, as the context's arrays. -/
noncomputable def arrs : List (String × (Nat → ℂ)) :=
  [("T", fun j ↦ (T j : ℂ)), ("KC", fun j ↦ (KC j : ℂ)), ("KCbar", fun j ↦ (KCbar j : ℂ))]

/-- The witness's context: the parameters and the three tables. -/
noncomputable def context : Ctx := witnessCtx params arrs

section
open FormalRV.Shor.Witness.RSA2048

theorem v_eq : v "dim" = 8280 + recSlots ∧ v "bits" = 2048 ∧ v "cm" = 28 ∧ v "jL" = 2076 ∧
    v "W" = 2048 ∧ v "wExp" = 5 ∧ v "wMul" = 5 ∧ v "tSize" = 1024 ∧ v "N" = N ∧ v "g" = g ∧
    v "gInv" = FormalRV.Audit.GidneyEkera2021.PaperPointRequires.gInv ∧ v "nA" = nA ∧
    v "ehM" = ehM ∧ v "ehL" = ehL ∧ v "ehD" = ehD ∧ v "numMults" = 606 ∧ v "numWin" = 606 ∧
    v "numWinMul" = 416 ∧ v "numFullExp" = 605 ∧ v "numFullMul" = 415 ∧ v "ehB" = 3 ∧
    v "stepRec" = 5206 ∧ v "initRec" = initRec ∧ v "windowRecords" = windowRecords ∧
    v "readBase" = readBase ∧ v "recSlots" = recSlots ∧ v "expWire" = 0 ∧ v "aBase" = 5 ∧
    v "bBase" = 2081 ∧ v "cBase" = 4157 ∧ v "tBase" = 6232 ∧ v "ehA" = 2 ^ 1030 ∧
    v "ehR0" = 2 ^ 1006 := by
  simp [v, paramOf, params]

/-! ### The point meets the decoded `requires` -/

theorem req : JcReq v T := by
  obtain ⟨vdim, vbits, vcm, vjL, vW, vwE, vwM, vts, vN, vg, vgInv, vnA, vehM, vehL, vehD, vnM,
    vnWin, vnW, vnFE, vnFM, vehB, vstep, viR, vwr, vrb, vrs, vxw, vaB, vbB, vcB, vtB, vehA,
    vehR0⟩ := v_eq
  obtain ⟨hD, hS, hlo, hhi, hodd, -, hpq⟩ := size_clauses
  refine
    { bits := ?_, wExp := ?_, wMul := ?_, cm0 := ?_, cmb := ?_, jL := ?_, ts := ?_, ehM := ?_,
      ehL := ?_, nA := ?_, nM := ?_, nWc := ?_, nFE := ?_, budget := ?_, initRec := ?_, wr := ?_,
      rb := ?_, recS := ?_, xa := ?_, ab := ?_, bc := ?_, tc := ?_, fit := ?_, odd := ?_,
      Nbits := ?_, g1 := ?_, gN := ?_, ginv := ?_, ehL1 := ?_, ehM2 := ?_, ehD := ?_, nA5 := ?_,
      ehA := ?_, ehR0 := ?_, ehR0M := ?_, guard := ?guard, factors := ?factors
      table := decodeTable_clause (v "numMults") (v "numWinMul") (v "tSize") tableF, nFM := ?_,
      stepRec := ?_ }
  case guard =>
    rw [vnA, vehD, vehL, vg, vN]
    exact period_guard
  case factors =>
    exact ⟨p, q, p_prime, q_prime, Nat.ne_of_lt hpq, by rw [vN]; rfl, by rw [vehD, vehM]; exact hS⟩
  all_goals simp only [vdim, vbits, vcm, vjL, vwE, vwM, vts, vN, vg, vgInv, vnA, vehM, vehL,
    vehD, vnM, vnW, vnFE, vnFM, vehB, vstep, viR, vwr, vrb, vrs, vxw, vaB, vbB, vcB, vtB, vehA,
    vehR0]
  all_goals decide +kernel

theorem req_rest : JcReqRest v KC KCbar := by
  obtain ⟨-, vbits, -, -, vW, -, -, -, vN, -, vgInv, -, -, -, -, vnM, vnWin, -⟩ := v_eq
  refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  all_goals simp only [vbits, vW, vN, vgInv, vnM, vnWin]
  all_goals decide +kernel

/-- ★ **The parsed `requires` of `jacinto2026` holds at the monolithic point.** -/
theorem requires_holds (F : Nat) : SProp'.holds jcDefs (F + 6) context jcTop.requires :=
  jc_requires_of_req F context v T KC KCbar (witnessCtx_var params arrs) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) req req_rest

/-- The context with the records after the quantum register, at `tBase + bits = 8280`. -/
noncomputable def contextR : Ctx := { context with rbase := 8280 }

/-- The program's scalar environment at the point. -/
def env : FormalRV.Shor.Program.GateLang.VarEnv := params

/-- The program's arrays at the point: the three tables. -/
def aenv : FormalRV.Shor.Program.GateLang.ArrEnv := [("T", T), ("KC", KC), ("KCbar", KCbar)]

/-- ★★ **The source row of `jacinto2026` at the monolithic point**: if the coset initialiser and
the windowed multiplication meet their contracts there, the parsed program lowers to a command
that meets `assumes`/`ensures` and reads a recoverable outcome with probability at least
`1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−3}`. -/
theorem source_row_at_point (F fuel f0 : Nat) (hcon : JcContracts (v "dim") aenv v T f0) :
    ∃ B : FormalRV.Framework.BaseCom (v "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.Jacinto2026.Semantic.jcGadgets aenv
          (fuel + f0 + 13) env
          FormalRV.Audit.Jacinto2026.Semantic.jcProgram).toBaseCom aenv (v "dim") [] 0 = some B ∧
      FormalRV.QParamSpec.Hoare.SemanticAt jcTop jcDefs (F + 6) contextR (v "dim") B := by
  have hreq : SProp'.holds jcDefs (F + 6) contextR jcTop.requires :=
    jc_requires_of_req F contextR v T KC KCbar (witnessCtx_var params arrs) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) req req_rest
  obtain ⟨-, vbits, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, vtB, -⟩ := v_eq
  refine FormalRV.Audit.Jacinto2026.Driver.jc_top_semantic F fuel f0 env [] aenv contextR v T
    (witnessCtx_var params arrs) (fun name _ ↦ rfl) ⟨.add (.var "tBase") (.var "bits"), rfl, ?_⟩
    (fun _ ↦ rfl) hreq hcon
  show 8280 = toN (SExpr.evalF jcDefs (F + 6) contextR (.add (.var "tBase") (.var "bits")))
  rw [evalF_add_any, evalF_var_any, evalF_var_any,
    show contextR.lookupVar "tBase" = (v "tBase" : ℂ) from witnessCtx_var params arrs "tBase",
    show contextR.lookupVar "bits" = (v "bits" : ℂ) from witnessCtx_var params arrs "bits", vtB,
    vbits, ← Nat.cast_add, FormalRV.QParamSpec.BasisRail.toN_cast]

/-- the program's table array at the point is `T` -/
theorem aenv_T (r : Nat) : FormalRV.Symbolic.tableOf aenv "T" r = T r := rfl

/-- ★★ **The source row at the monolithic point, from the coset initialiser's contract alone**: the
windowed multiplication's contract is discharged there (`MulContract.jc_mult_contract`). -/
theorem source_row_at_point_of_cosets (F fuel f0 : Nat)
    (hc : JcCosetContracts (v "dim") aenv v f0) :
    ∃ B : FormalRV.Framework.BaseCom (v "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.Jacinto2026.Semantic.jcGadgets aenv
          (fuel + (f0 + 184) + 13) env
          FormalRV.Audit.Jacinto2026.Semantic.jcProgram).toBaseCom aenv (v "dim") [] 0 = some B ∧
      FormalRV.QParamSpec.Hoare.SemanticAt jcTop jcDefs (F + 6) contextR (v "dim") B :=
  source_row_at_point F fuel (f0 + 184)
    (FormalRV.Audit.Jacinto2026.Driver.jc_contracts_of_cosets req aenv_T hc)

/-- ★★★ **The source row of `jacinto2026` at the monolithic point, unconditional**: both new
gadgets' contracts are discharged there (`MulContract.jc_mult_contract`,
`CosetContract.jc_coset_contracts`, the coset tables being their defining formulas), so the parsed
program lowers to a command that meets `assumes`/`ensures` and reads a recoverable outcome with
probability at least `1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−3}`. -/
theorem source_row_at_point_full (F fuel : Nat) :
    ∃ B : FormalRV.Framework.BaseCom (v "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.Jacinto2026.Semantic.jcGadgets aenv
          (fuel + (40 + 184) + 13) env
          FormalRV.Audit.Jacinto2026.Semantic.jcProgram).toBaseCom aenv (v "dim") [] 0 = some B ∧
      FormalRV.QParamSpec.Hoare.SemanticAt jcTop jcDefs (F + 6) contextR (v "dim") B :=
  source_row_at_point_of_cosets F fuel 40
    (FormalRV.Audit.Jacinto2026.Driver.jc_coset_contracts req aenv (fun r hr ↦ req_rest.kc r hr)
      (fun r hr ↦ req_rest.kcbar r hr))

/-- ★ **The bound at the point is at least `0.87`**: `1 − ehTail(1003, 1023, 2^1030, 2^1006) −
2^{−3}`, the noiseless source bound; the deviation term `2^{−3}` is the largest `ehB` the runway
guard admits at `c_pad = 28`. -/
theorem bound_at_point :
    (87 / 100 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 3 := by
  simp only [FormalRV.Shor.EkeraHastad.Recover.ehTail]
  norm_num

/-- `ehB = 3` is the largest the runway guard admits at `c_pad = 28`. -/
theorem guard_at_point : 4 ^ (3 + 1) * (2 * 606 * (416 + 2)) ≤ 2 ^ 28 ∧
    ¬ 4 ^ (4 + 1) * (2 * 606 * (416 + 2)) ≤ 2 ^ 28 := by decide

end

end FormalRV.Audit.Jacinto2026.PaperPointRequires

#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.requires_holds
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.source_row_at_point
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.source_row_at_point_of_cosets
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.source_row_at_point_full
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.bound_at_point
#verify_clean FormalRV.Audit.Jacinto2026.PaperPointRequires.guard_at_point
