import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact
import FormalRV.Shor.Witness.RSA2048
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.EkeraHastad.Recover

/-!
# GE2021 runway source: the RSA-2048 paper point satisfies the top `requires`

This module exhibits the RSA-2048 paper point of the runway source at which the parsed top
`requires` holds, so the runway top row `Runway.rw_top_semantic` and its success bound
`1 - ehTail - 1/2^ehB` are not vacuous at the paper's numbers: `bits = 2048`, `gSep = 1024`,
`cm = 38` (as in the paper's `estimate_costs.py`), `wExp = wMul = 5`, Ekerå's offset reduction at
`ehM = 1023`, `ehL = 1003`, and `ehB = 8`. Its main results are `req`, `requires_holds`,
`success_bound_at_point` and `layout_satisfiable`.

## The witness

`N = p * q`, `g = 5`, the primality of `p` and `q`, the period guard and the offset sum
`2(ehD + 2^ehM + 1) = p + q` are the certified witness `FormalRV.Shor.Witness.RSA2048`. The two
arrays are the decoders of `FormalRV.Shor.Witness.Tables`: the table clause and the phase clause
hold for every index at once, and no entry is computed. The register bases are the tightest the
`requires` allows with disjoint registers. `Runway.rw_requires_of_req` checks every number against
the parsed clauses. The witness is RSA-2048-shaped; it is not a particular RSA challenge modulus.

## The success bound

At this point the exact part of the printed success bound is at least `99/100`
(`success_bound_at_point`): `1 - ehTail(1003, 1023, 2^1030, 2^1006) - 1/2^8 ≥ 0.99`. With it,
`Compilation.success_probability_value` would read `Pr[ ehRecoverable(…) ] ≥ 0.99 - E - L` here, but
that theorem is not instantiated at this point: its layout premises are satisfiable here
(`layout_satisfiable`), and its footprint premise (the artifact fits the pool) is not evaluated.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.GidneyEkera2021.PaperPointRequires

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.SharedGadgets.Runway (RwTopReq rwP tableRwN)
open FormalRV.Audit.GidneyEkera2021.Runway (rw_requires_of_req)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs newTop)
open FormalRV.Audit.SharedGadgets.ResourceProof (measLaChainN)
open FormalRV.Shor.Witness (decodeTable decodePhase decodeTable_clause decodePhase_clause
  mod_lt_pow)

/-- `N⁻¹ mod 2^(bits + cm)` -/
def Ninv : Nat :=
  7860266921825534622055714620591902605361136719830660007083848796386836446245604148580773666337081792669604603566874646415958646697422009060701913034270538952858836874067640436683311123049788027322873117018726546202844683208025268799144612711151629313323522305700298898903806635014838129388462503608880521067755297102591789976929838771120275613082204362407332725266743277028167078340737049080331920055480783507736667344326936756885210955017393291205220502120231406182130225976620902683458840238076135481579841274844875699805208053981330301032868772650825559700511370995784124577307743659621195661290077325923949253066874660339665

/-- `g⁻¹ mod N` -/
def gInv : Nat :=
  3576992703290697955378536661710362728396995337124276129579614906960353750863305995048099864062457417650908853787560478252688606038149031204623168409977527259392002238233990580588071464396773523134363735903504230551811921384846204941660455393338856506167808916465062702271791708923075099889140289952639085424889295786505749125267619132555465140922633120102291876733578485946427637304983208986380112234906597484293525078484819976140769350193130258759522668847687043395297109579078444001337656202629206899500927447794486328530084022510440249549150747638925831017827298459983606547320186098896573955700398142640702285066

/-- the record slots the `requires` asks for -/
def recSlots : Nat :=
  measLaChainN 5 5 2048 606 418 + 2026 + 1003 + 2 * (1062 + 1)

/- `dim` is `ctrl + 1 + recSlots + 2·2^64 + 1`: above the data region `[0, ctrl + 1 + recSlots)`
the lowered artifact gets a pool of `2^64` sites and then `2^64` record slots
(`layout_satisfiable`). The parsed `requires` only bounds `dim` from below; with `dim` at the data
region's end the layout premises of `Compilation.artifact_meets_spec_e2e` would be contradictory. -/
/-- every parameter of `ge2021Ideal` that its `requires` reads -/
def params : List (String × Nat) :=
  [("dim", 46607 + 1 + recSlots + 2 * 2 ^ 64 + 1), ("bits", 2048), ("cm", 38),
    ("N", FormalRV.Shor.Witness.RSA2048.N), ("Ninv", Ninv), ("g", FormalRV.Shor.Witness.RSA2048.g),
    ("gInv", gInv), ("pBase", 0), ("wBase", 2126), ("outBase", 4252),
    ("addBase", 6378), ("wExp", 5), ("wMul", 5), ("W", 2048), ("gSep", 1024),
    ("pieceLen", 1062), ("addrZone", 8465), ("expWire", 43577),
    ("numMults", 606), ("numWinMul", 418), ("tSize", 1024), ("ctrl", 46607),
    ("nA", FormalRV.Shor.Witness.RSA2048.nA), ("ehM", FormalRV.Shor.Witness.RSA2048.ehM),
    ("ehL", FormalRV.Shor.Witness.RSA2048.ehL), ("ehD", FormalRV.Shor.Witness.RSA2048.ehD),
    ("recSlots", recSlots), ("ehA", 2 ^ 1030), ("ehR0", 2 ^ 1006), ("ehB", 8)]

def v (s : String) : Nat := ((params.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0

/-- the table formula the table clause reads -/
def tableF : Nat → Nat → Nat → Nat → Nat :=
  tableRwN (rwP v) (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep") (v "pieceLen")
    (v "nA") (v "nA" + v "ehL")

/-- the lookup table: entry `((2m + pass)·numWinMul + k)·tSize + a` is `tableF m pass k a` -/
def T : Nat → Nat := decodeTable (v "numWinMul") (v "tSize") tableF

/-- the packed phase word the phase clause reads -/
def phaseF (b i lo : Nat) : Nat :=
  SharedGadgets.HoarePhaseTablePacking.phaseWordN ((v "wExp" + v "wMul") / 2)
    ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo

/-- the phase table: entry `(b·tSize)·(W·2^h) + i·2^h + lo` is `phaseF b i lo` -/
def tb : Nat → Nat := decodePhase (v "tSize") (v "W") ((v "wExp" + v "wMul") / 2) phaseF

noncomputable def context : Ctx :=
  { vars := natEnv params, arrs := [("T", fun j ↦ (T j : ℂ)), ("Tbar", fun j ↦ (tb j : ℂ))] }

theorem context_var (s : String) : context.lookupVar s = (v s : ℂ) := by
  simp only [context, Ctx.lookupVar, natEnv, v, List.find?_map, Option.map_map]
  cases h : params.find? (fun p ↦ p.1 == s) <;> simp [h, Function.comp_def]

theorem context_T (j : Nat) : context.lookupArr "T" j = (T j : ℂ) := rfl

theorem context_Tbar (j : Nat) : context.lookupArr "Tbar" j = (tb j : ℂ) := rfl

section
open FormalRV.Shor.Witness.RSA2048

theorem v_eq : v "dim" = 46607 + 1 + recSlots + 2 * 2 ^ 64 + 1 ∧
    v "bits" = 2048 ∧ v "cm" = 38 ∧ v "N" = N ∧
    v "Ninv" = Ninv ∧ v "g" = g ∧ v "gInv" = gInv ∧ v "pBase" = 0 ∧ v "wBase" = 2126 ∧
    v "outBase" = 4252 ∧ v "addBase" = 6378 ∧ v "wExp" = 5 ∧ v "wMul" = 5 ∧
    v "W" = 2048 ∧ v "gSep" = 1024 ∧ v "pieceLen" = 1062 ∧ v "addrZone" = 8465 ∧
    v "expWire" = 43577 ∧ v "numMults" = 606 ∧ v "numWinMul" = 418 ∧
    v "tSize" = 1024 ∧ v "ctrl" = 46607 ∧ v "nA" = nA ∧ v "ehM" = ehM ∧ v "ehL" = ehL ∧
    v "ehD" = ehD ∧ v "recSlots" = recSlots ∧ v "ehA" = 2 ^ 1030 ∧ v "ehR0" = 2 ^ 1006 ∧
    v "ehB" = 8 := by
  simp [v, params]

theorem rwP_eq : rwP v = 2 := by
  simp only [rwP, v_eq]

/-! ### The point meets the decoded `requires` -/

theorem req : RwTopReq v T tb := by
  obtain ⟨vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vob, vadd, vwE, vwM, vW, vG, vL,
    vaz, vxw, vnM, vnW, vts, vctrl, vnA, vehM, vehL, vehD, vrs, vehA, vehR0, vehB⟩ := v_eq
  have hP := rwP_eq
  obtain ⟨hD, hS, hlo, hhi, hodd, -, hpq⟩ := size_clauses
  have hN0 : 0 < v "N" := by rw [vN]; exact lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hNW : v "N" < 2 ^ v "W" := by rw [vN, vW]; exact hhi
  have hts : 0 < v "tSize" := by rw [vts]; decide
  refine
    { wE := ?_, nM := ?_, nA := ?_, cm := ?_, cmG := ?_, piece := ?_,
      budget := ?_, wrap := ?_, odd := ?_, Nbits := ?_, inv := ?_, Ninv := ?_, g1 := ?_,
      gN := ?_, ginv := ?_, wM := ?_, ts := ?_, nW := ?_,
      tbound := fun j _ ↦ by
        unfold T decodeTable tableF tableRwN
        exact mod_lt_pow hN0 hNW,
      table := decodeTable_clause (v "numMults") (v "numWinMul") (v "tSize") tableF,
      phase := decodePhase_clause (2 * v "numMults" * v "numWinMul") (v "W")
        ((v "wExp" + v "wMul") / 2) (v "tSize") hts phaseF,
      nWc := ?_, ehL := ?_, ehM := ?_, ehD := ?_, nA5 := ?_, ehA := ?_,
      ehR0 := ?_, ehR0M := ?_, nAeq := ?_, nMc := ?_,
      guard := ?guard, factors := ?factors, recS := ?_, fitR := ?_, pw := ?_, wo := ?_,
      oz := ?_, zx := ?_, xc := ?_, oa := ?_, ac := ?_, cd := ?_, bits := ?_, W0 := ?_,
      WP := ?_ }
  case guard =>
    rw [vnA, vehD, vehL, vg, vN]
    exact period_guard
  case factors =>
    exact ⟨p, q, p_prime, q_prime, Nat.ne_of_lt hpq, by rw [vN]; rfl, by rw [vehD, vehM]; exact hS⟩
  all_goals simp only [vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vob, vadd, vwE,
    vwM, vW, vG, vL, vaz, vxw, vnM, vnW, vts, vctrl, vnA, vehM, vehL, vehD, vrs, vehA, vehR0,
    vehB, hP]
  all_goals decide +kernel

/-- the exact part of the printed success bound at this point: `1 - ehTail - 1/2^ehB ≥ 99/100` -/
theorem success_bound_at_point :
    (99 / 100 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA")
      (v "ehR0") - 1 / 2 ^ v "ehB" := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, vehM, vehL, -, -,
    vehA, vehR0, vehB⟩ := v_eq
  rw [vehM, vehL, vehA, vehR0, vehB]
  simp only [ehM, ehL, FormalRV.Shor.EkeraHastad.Recover.ehTail]
  norm_num

/-- the parsed top `requires` of the runway source holds at the RSA-2048 paper point -/
theorem requires_holds (F : Nat) : SProp'.holds newDefs (F + 6) context newTop.requires := by
  obtain ⟨-, -, -, vN, -, -, vgInv, -, -, -, -, -, -, vW, -⟩ := v_eq
  exact rw_requires_of_req F context v T tb context_var context_T context_Tbar req
    (by rw [vgInv]; decide +kernel) (by rw [vgInv, vN]; decide +kernel)
    (by rw [vN, vW]; exact size_clauses.2.2.2.1)

/-- The machine-layout premises of `Compilation.artifact_meets_spec_e2e` and
`Compilation.artifact_meets_printed_spec` are jointly satisfiable at this point: the data region
ends at `ctrl + 1 + recSlots`, then a pool of `2^64` sites and `2^64` record slots fit below `dim`.
Not shown here: that the artifact's computed footprint fits that pool (it is not evaluated at the
paper point), and those two theorems are not instantiated at this point. -/
theorem layout_satisfiable :
    ∃ D Bmax Rmax ab mb ma : Nat, v "ctrl" + 1 + v "recSlots" ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧
      mb + Rmax ≤ ma ∧ ma < v "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 := by
  have hd : v "dim" = 46607 + 1 + recSlots + 2 * 2 ^ 64 + 1 := v_eq.1
  have hc : v "ctrl" + 1 + v "recSlots" = 46607 + 1 + recSlots := by simp [v, params]
  exact ⟨46607 + 1 + recSlots, 2 ^ 64, 2 ^ 64, 46607 + 1 + recSlots, 46607 + 1 + recSlots + 2 ^ 64,
    46607 + 1 + recSlots + 2 ^ 64 + 2 ^ 64, hc.le, le_rfl, le_rfl, le_rfl, by rw [hd]; omega, rfl, rfl⟩

end

end FormalRV.Audit.GidneyEkera2021.PaperPointRequires

#verify_clean FormalRV.Audit.GidneyEkera2021.PaperPointRequires.layout_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.PaperPointRequires.requires_holds
#verify_clean FormalRV.Audit.GidneyEkera2021.PaperPointRequires.success_bound_at_point
