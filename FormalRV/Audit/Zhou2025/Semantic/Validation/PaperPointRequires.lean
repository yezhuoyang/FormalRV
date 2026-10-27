import FormalRV.Audit.Zhou2025.Semantic.Composition.Top
import FormalRV.Audit.GidneyEkera2021.Semantic.Validation.PaperPointRequires
import FormalRV.Shor.Witness.RSA2048
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.Witness.Context

/-!
# The Table II point at which Zhou's parsed `requires` holds

At Table II (`bits = 2048`, `wExp = 3`, `wMul = 4`, `gSep = 96`, `cm = 43`), with Ekerå–Håstad's
`ehM = 1023`, `ehL = 1003` and `ehB = 7`, the parsed `requires` of `zhou2025` holds
(`requires_holds`), so the source row `Driver.zh_top_semantic` and the success theorems of
`Compilation.StochasticSuccess` are not vacuous at the paper's numbers: `source_row_at_point` is the
source row at this point, the records at `ctrl + 1` and the program's environments built from the
same parameter list.

`N = p * q`, `g = 5`, the primality of `p` and `q`, the period guard and the offset sum
`2(ehD + 2^ehM + 1) = p + q` are the certified witness `FormalRV.Shor.Witness.RSA2048`; `g⁻¹ mod N`
is GE2021's (`GidneyEkera2021.PaperPointRequires.gInv`, the same witness). The two arrays are the
decoders of `FormalRV.Shor.Witness.Tables`: the table and phase clauses hold for every index at
once, and no entry is computed. The register bases are the tightest the `requires` allows with
disjoint registers, zones, window wires and preparation band. The padding guard's coset floor at
this modulus is `J0 = 7402` (`Compilation.guard_at_point`). The witness is RSA-2048-shaped; it is
not a particular RSA challenge modulus.
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Zhou2025.PaperPointRequires

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.Zhou2025.Compilation (zhP ZhSrcReq zh_requires_of_req)
open FormalRV.Audit.Zhou2025.Semantic (zhDefs zhTop)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (measLookupAddN)
open FormalRV.Shor.Witness (decodeTable decodePhase decodeTable_clause decodePhase_clause paramOf
  witnessCtx witnessCtx_var)

/-- `N⁻¹ mod 2^(bits + cm)`, `cm = 43` -/
def Ninv : Nat :=
  52276421859718085086499757116115172175920658832628833940783063778915326703882701700829800527526186074647565296791629207687771117374316744564164351670065652424365538051777834997416403839675812685084974524567707184027826972762371945432293124208981359440193633996052294151346051709858652749853497016518838939242889362133717023571608699771721685588354689576917890782037171414714718993797450876852890859669759083120377426611903790764661817451868428262848812063819503558724496550429286508477190328359456985638465149440241342846804661021431399080126698017165254921620879228186658986532716558095699653304895795472760579562709240300715985

/-- the records of one window's multiplication, `2·numWinMul·measLookupAdd(wExp + wMul, W)` -/
def windowRecords : Nat := 2 * 544 * measLookupAddN 7 2048

/-- the readout's first record, after the windows' multiplication records -/
def readBase : Nat := 1010 * windowRecords

/-- the record slots the `requires` asks for -/
def recSlots : Nat := readBase + 2026 + 1003

/- `dim` is `ctrl + 1 + recSlots + 2·2^64 + 1`: above the data region the lowered artifact gets a
pool of `2^64` sites and then `2^64` record slots (`room_at_point`), as at GE2021's point. -/
/-- every parameter of `zhou2025` that its `requires` reads -/
def params : List (String × Nat) :=
  [("dim", 11373 + 1 + recSlots + 2 * 2 ^ 64 + 1), ("bits", 2048), ("cm", 43),
    ("N", FormalRV.Shor.Witness.RSA2048.N), ("Ninv", Ninv), ("g", FormalRV.Shor.Witness.RSA2048.g),
    ("gInv", FormalRV.Audit.GidneyEkera2021.PaperPointRequires.gInv), ("pBase", 0),
    ("wBase", 3080), ("outBase", 6160), ("addBase", 9281), ("wExp", 3), ("wMul", 4), ("W", 2048),
    ("gSep", 96), ("pieceLen", 139), ("addrZone", 9240), ("expWire", 9278), ("numMults", 1010),
    ("numWin", 1010), ("numWinMul", 544), ("tSize", 128), ("ctrl", 11373),
    ("nA", FormalRV.Shor.Witness.RSA2048.nA), ("ehM", FormalRV.Shor.Witness.RSA2048.ehM),
    ("ehL", FormalRV.Shor.Witness.RSA2048.ehL), ("ehD", FormalRV.Shor.Witness.RSA2048.ehD),
    ("windowRecords", windowRecords), ("readBase", readBase), ("recSlots", recSlots),
    ("ehA", 2 ^ 1030), ("ehR0", 2 ^ 1006), ("ehB", 7)]

def v (s : String) : Nat := paramOf params s

/-- the table formula the table clause reads -/
def tableF : Nat → Nat → Nat → Nat → Nat :=
  GERunway.tableRwN (zhP v) (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
    (v "pieceLen") (v "nA") (v "nA" + v "ehL")

/-- the lookup table: entry `((2m + pass)·numWinMul + k)·tSize + a` is `tableF m pass k a` -/
def T : Nat → Nat := decodeTable (v "numWinMul") (v "tSize") tableF

/-- the packed phase word the phase clause reads -/
def phaseF (b i lo : Nat) : Nat :=
  FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking.phaseWordN ((v "wExp" + v "wMul") / 2)
    ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo

/-- the phase table: entry `(b·tSize)·(W·2^h) + i·2^h + lo` is `phaseF b i lo` -/
def tb : Nat → Nat := decodePhase (v "tSize") (v "W") ((v "wExp" + v "wMul") / 2) phaseF

/-- The two tables, as the context's arrays. -/
noncomputable def arrs : List (String × (Nat → ℂ)) :=
  [("T", fun j ↦ (T j : ℂ)), ("Tbar", fun j ↦ (tb j : ℂ))]

/-- The witness's context: the parameters and the two tables. -/
noncomputable def context : Ctx := witnessCtx params arrs

section
open FormalRV.Shor.Witness.RSA2048

theorem v_eq : v "dim" = 11373 + 1 + recSlots + 2 * 2 ^ 64 + 1 ∧
    v "bits" = 2048 ∧ v "cm" = 43 ∧ v "N" = N ∧ v "Ninv" = Ninv ∧ v "g" = g ∧
    v "gInv" = FormalRV.Audit.GidneyEkera2021.PaperPointRequires.gInv ∧ v "pBase" = 0 ∧
    v "wBase" = 3080 ∧ v "outBase" = 6160 ∧ v "addBase" = 9281 ∧ v "wExp" = 3 ∧ v "wMul" = 4 ∧
    v "W" = 2048 ∧ v "gSep" = 96 ∧ v "pieceLen" = 139 ∧ v "addrZone" = 9240 ∧
    v "expWire" = 9278 ∧ v "numMults" = 1010 ∧ v "numWin" = 1010 ∧ v "numWinMul" = 544 ∧
    v "tSize" = 128 ∧ v "ctrl" = 11373 ∧ v "nA" = nA ∧ v "ehM" = ehM ∧ v "ehL" = ehL ∧
    v "ehD" = ehD ∧ v "windowRecords" = windowRecords ∧ v "readBase" = readBase ∧
    v "recSlots" = recSlots ∧ v "ehA" = 2 ^ 1030 ∧ v "ehR0" = 2 ^ 1006 ∧ v "ehB" = 7 := by
  simp [v, paramOf, params]

theorem zhP_eq : zhP v = 22 := by
  simp only [zhP, v_eq]

/-! ### The point meets the decoded `requires` -/

theorem req : ZhSrcReq v T tb := by
  obtain ⟨vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vob, vadd, vwE, vwM, vW, vG, vL,
    vaz, vxw, vnM, vnWin, vnW, vts, vctrl, vnA, vehM, vehL, vehD, vwr, vrb, vrs, vehA, vehR0,
    vehB⟩ := v_eq
  have hP := zhP_eq
  obtain ⟨hD, hS, hlo, hhi, hodd, -, hpq⟩ := size_clauses
  have hts : 0 < v "tSize" := by rw [vts]; decide
  refine
    { toZhReq := ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      ts := ?_, numWin := ?_, nWc := ?_, budget := ?_, odd := ?_, Nbits := ?_, inv := ?_,
      Ninv := ?_, g1 := ?_, gN := ?_, ginv := ?_, ehL1 := ?_, ehM2 := ?_, ehD := ?_, nA5 := ?_,
      ehA := ?_, ehR0 := ?_, ehR0M := ?_
      guard := ?guard, factors := ?factors
      table := decodeTable_clause (v "numMults") (v "numWinMul") (v "tSize") tableF
      phase := decodePhase_clause (2 * v "numMults" * v "numWinMul") (v "W")
        ((v "wExp" + v "wMul") / 2) (v "tSize") hts phaseF }
  case guard =>
    rw [vnA, vehD, vehL, vg, vN]
    exact period_guard
  case factors =>
    exact ⟨p, q, p_prime, q_prime, Nat.ne_of_lt hpq, by rw [vN]; rfl, by rw [vehD, vehM]; exact hS⟩
  all_goals simp only [vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vob, vadd, vwE, vwM, vW,
    vG, vL, vaz, vxw, vnM, vnWin, vnW, vts, vctrl, vnA, vehM, vehL, vehD, vwr, vrb, vrs, vehA,
    vehR0, vehB, hP]
  all_goals decide +kernel

/-- ★ **The parsed `requires` of `zhou2025` holds at the Table II point.** -/
theorem requires_holds (F : Nat) : SProp'.holds zhDefs (F + 6) context zhTop.requires := by
  obtain ⟨-, -, -, vN, -, -, vgInv, -⟩ := v_eq
  exact zh_requires_of_req F context v T tb (witnessCtx_var params arrs) (fun _ ↦ rfl) (fun _ ↦ rfl)
    req
    (by rw [vgInv]; decide +kernel) (by rw [vgInv, vN]; decide +kernel)

/-- The context with the records at `ctrl + 1`, the program's declared quantum width. -/
noncomputable def contextR : Ctx := { context with rbase := 11374 }

/-- The program's scalar environment at the point. -/
def env : FormalRV.Shor.Program.GateLang.VarEnv := params

/-- The program's arrays at the point: the two tables. -/
def aenv : FormalRV.Shor.Program.GateLang.ArrEnv := [("T", T), ("Tbar", tb)]

/-- ★★ **The source row of `zhou2025` at the Table II point**: the parsed program lowers to a
command that meets `assumes`/`ensures` and reads a recoverable outcome with probability at least
`1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−7}`. -/
theorem source_row_at_point (F fuel : Nat) :
    ∃ B : FormalRV.Framework.BaseCom (v "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.Zhou2025.Semantic.zhGadgets aenv
          (fuel + 6 * (v "wExp" + v "wMul") + 60) env
          FormalRV.Audit.Zhou2025.Semantic.zhProgram).toBaseCom aenv (v "dim") [] 0 = some B ∧
      FormalRV.QParamSpec.Hoare.SemanticAt zhTop zhDefs (F + 6) contextR (v "dim") B := by
  obtain ⟨-, -, -, vN, -, -, vgInv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, vctrl, -⟩ := v_eq
  have hreq : SProp'.holds zhDefs (F + 6) contextR zhTop.requires :=
    zh_requires_of_req F contextR v T tb (witnessCtx_var params arrs) (fun _ ↦ rfl) (fun _ ↦ rfl) req
      (by rw [vgInv]; decide +kernel) (by rw [vgInv, vN]; decide +kernel)
  refine FormalRV.Audit.Zhou2025.Driver.zh_top_semantic F fuel env [] aenv contextR v T tb
    (witnessCtx_var params arrs) (fun name _ ↦ rfl) ⟨.add (.var "ctrl") (.lit 1), rfl, ?_⟩
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hreq
  show 11374 = toN (SExpr.evalF zhDefs (F + 6) contextR (.add (.var "ctrl") (.lit 1)))
  rw [evalF_add_any, evalF_var_any, evalF_lit_any, show contextR.lookupVar "ctrl" = (v "ctrl" : ℂ)
    from witnessCtx_var params arrs "ctrl", vctrl, ← Nat.cast_add, FormalRV.QParamSpec.BasisRail.toN_cast]

/-- ★ The machine-layout premises of the compilation's theorems are jointly satisfiable at this
point (`Witness.layout_of_room`): `2·2^64` wires lie between the end of the data region,
`ctrl + 1 + recSlots`, and `dim`.  Not shown here: that the artifact's computed footprint fits the
pool (it is not evaluated at the paper point). -/
theorem room_at_point : v "ctrl" + 1 + v "recSlots" + 2 * 2 ^ 64 < v "dim" := by
  have hd : v "dim" = 11373 + 1 + recSlots + 2 * 2 ^ 64 + 1 := v_eq.1
  have hc : v "ctrl" + 1 + v "recSlots" = 11373 + 1 + recSlots := by simp [v, paramOf, params]
  omega

end

end FormalRV.Audit.Zhou2025.PaperPointRequires

#verify_clean FormalRV.Audit.Zhou2025.PaperPointRequires.requires_holds
#verify_clean FormalRV.Audit.Zhou2025.PaperPointRequires.room_at_point
#verify_clean FormalRV.Audit.Zhou2025.PaperPointRequires.source_row_at_point
