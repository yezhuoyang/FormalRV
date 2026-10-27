import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.RequiresExact
import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Names
import FormalRV.Shor.Witness.RSA2048
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.EkeraHastad.Recover

/-!
# Cain–Xu RSA-2048 paper point: the top `requires` holds

The RSA-2048 paper point of `CainXu2026.prog`, at which the parsed top `requires` holds, so
`CxTop.cx_top_semantic` and the printed success bound `1 - ehTail - 1/2^ehB` are not vacuous at
the paper's numbers:
- Ekerå's offset reduction at `ehM = 1023`, `ehL = 1003`, `nA = 2026`; straddling windows
  `wExp = wMul = 5`, `numMults = 606`;
- the coset padding `cm = 38` and one full-width piece `gSep = pieceLen = bits`, which the
  `requires` ties by `N*2^cm ≤ 2^bits`, so `bits = 2086` and `numWinMul = 418`
  (`2·606·418 = 506,616` lookup-additions). The paper states no padding; its RSA-2048 run reuses
  GE2021's circuit, whose padding is `⌈lg(n²·n_e)⌉ + 4 = 38`;
- `ehB = 8`, the largest the padding budget `4^(ehB+1)·506,616 ≤ 2^38` allows;
- table word `W = 2048`.

`N = p * q`, `g = 5`, the primality of `p` and `q`, the period guard and the offset sum
`2(ehD + 2^ehM + 1) = p + q` are the certified witness `FormalRV.Shor.Witness.RSA2048`. The two
arrays are the decoders of `FormalRV.Shor.Witness.Tables`: the table clause and the phase clause
hold for every index at once, and no entry is computed. The register bases are the tightest the
`requires` allows with disjoint registers. `RequiresExact.cx_requires_of_req` checks every number
against the parsed clauses. The witness is RSA-2048-shaped; it is not a particular RSA challenge
modulus.

At this point the exact part of the printed success bound is at least `99/100`
(`success_bound_at_point`): `1 - ehTail(1003, 1023, 2^1030, 2^1006) - 1/2^8 ≥ 0.99`, as for GE2021.
-/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.CainXu2026.PaperPointRequires

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding (natEnv)
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)
open FormalRV.Audit.CainXu2026.RequiresExact (CxTopReq cxP cx_requires_of_req)
open FormalRV.Audit.CainXu2026.HoareStraddledRecoverBound (tableValueSN)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (phaseWordN)
open FormalRV.Shor.Witness (decodeTable decodePhase decodeTable_clause decodePhase_clause
  mod_lt_pow)

/-- `N⁻¹ mod 2^bits` -/
def Ninv : Nat :=
  78602669218255346220557146205919026053611367198306600070838487963868 * 10 ^ 560 +
  36446245604148580773666337081792669604603566874646415958646697422009060701913034 * 10 ^ 480 +
  27053895285883687406764043668331112304978802732287311701872654620284468320802526 * 10 ^ 400 +
  87991446127111516293133235223057002988989038066350148381293884625036088805210677 * 10 ^ 320 +
  55297102591789976929838771120275613082204362407332725266743277028167078340737049 * 10 ^ 240 +
  8033192005548078350773666734432693675688521095501739329120522050212023140618213 * 10 ^ 160 +
  2259766209026834588402380761354815798412748448756998052080539813303010328687726 * 10 ^ 80 +
  50825559700511370995784124577307743659621195661290077325923949253066874660339665

/-- `g⁻¹ mod N` -/
def gInv : Nat :=
  35769927032906979553785366617103627283969953371242761295 * 10 ^ 560 +
  79614906960353750863305995048099864062457417650908853787560478252688606038149031 * 10 ^ 480 +
  20462316840997752725939200223823399058058807146439677352313436373590350423055181 * 10 ^ 400 +
  19213848462049416604553933388565061678089164650627022717917089230750998891402899 * 10 ^ 320 +
  52639085424889295786505749125267619132555465140922633120102291876733578485946427 * 10 ^ 240 +
  63730498320898638011223490659748429352507848481997614076935019313025875952266884 * 10 ^ 160 +
  76870433952971095790784440013376562026292068995009274477944863285300840225104402 * 10 ^ 80 +
  49549150747638925831017827298459983606547320186098896573955700398142640702285066

/-- the record slots the `requires` asks for -/
def recSlots : Nat :=
  ResourceProof.measLaChainN 5 5 2048 606 418 + 2026 + 1003 +
    ResourceProof.regWidthN 2086 2086 2086

/- `dim` is `ctrlWire + 1 + recSlots + 2·2^64 + 1`: above the data region `[0, ctrlWire + 1 + recSlots)`
the lowered artifact gets a pool of `2^64` sites and then `2^64` record slots (`layout_satisfiable`).
The parsed `requires` only bound `dim` from below. Until 2026-10-10 `dim` was the data region's end,
which made the layout premises of `Compilation.artifact_meets_spec_e2e` contradictory. -/
/-- every parameter of `cainxu2026` that its `requires` reads -/
def params : List (String × Nat) :=
  [("dim", 57864 + 1 + recSlots + 2 * 2 ^ 64 + 1), ("bits", 2086), ("cm", 38),
    ("N", FormalRV.Shor.Witness.RSA2048.N), ("Ninv", Ninv), ("g", FormalRV.Shor.Witness.RSA2048.g),
    ("gInv", gInv), ("pBase", 0), ("wBase", 4173), ("accBase", 47631),
    ("addBase", 49717), ("wExp", 5), ("wMul", 5), ("W", 2048), ("gSep", 2086),
    ("pieceLen", 2086), ("lgPiece", 11), ("addrZone", 12519),
    ("ancZone", 8346), ("expWire", 51804), ("recBase", 54834),
    ("numMults", 606), ("numWinMul", 418), ("tSize", 1024),
    ("ctrlWire", 57864), ("nA", FormalRV.Shor.Witness.RSA2048.nA), ("recSlots", recSlots),
    ("ehM", FormalRV.Shor.Witness.RSA2048.ehM), ("ehL", FormalRV.Shor.Witness.RSA2048.ehL),
    ("ehD", FormalRV.Shor.Witness.RSA2048.ehD), ("ehA", 2 ^ 1030), ("ehR0", 2 ^ 1006),
    ("ehB", 8)]

def v (s : String) : Nat := ((params.find? (fun p ↦ p.1 == s)).map (·.2)).getD 0

/-- the table formula the table clause reads -/
def tableF : Nat → Nat → Nat → Nat → Nat :=
  tableValueSN (v "bits") (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
    (v "pieceLen") (v "nA") (v "nA" + v "ehL")

/-- the lookup table: entry `((2m + pass)·numWinMul + k)·tSize + a` is `tableF m pass k a` -/
def T : Nat → Nat := decodeTable (v "numWinMul") (v "tSize") tableF

/-- the packed phase word the phase clause reads -/
def phaseF (b i lo : Nat) : Nat :=
  phaseWordN ((v "wExp" + v "wMul") / 2) ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
    (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo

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

theorem v_eq : v "dim" = 57864 + 1 + recSlots + 2 * 2 ^ 64 + 1 ∧
    v "bits" = 2086 ∧ v "cm" = 38 ∧ v "N" = N ∧
    v "Ninv" = Ninv ∧ v "g" = g ∧ v "gInv" = gInv ∧ v "pBase" = 0 ∧ v "wBase" = 4173 ∧
    v "accBase" = 47631 ∧ v "addBase" = 49717 ∧ v "wExp" = 5 ∧ v "wMul" = 5 ∧
    v "W" = 2048 ∧ v "gSep" = 2086 ∧ v "pieceLen" = 2086 ∧ v "lgPiece" = 11 ∧
    v "addrZone" = 12519 ∧ v "ancZone" = 8346 ∧ v "expWire" = 51804 ∧
    v "recBase" = 54834 ∧ v "numMults" = 606 ∧ v "numWinMul" = 418 ∧
    v "tSize" = 1024 ∧ v "ctrlWire" = 57864 ∧ v "nA" = nA ∧ v "recSlots" = recSlots ∧
    v "ehM" = ehM ∧ v "ehL" = ehL ∧ v "ehD" = ehD ∧ v "ehA" = 2 ^ 1030 ∧ v "ehR0" = 2 ^ 1006 ∧
    v "ehB" = 8 := by
  simp [v, params]

/-! ### The point meets the decoded `requires` -/

theorem req : CxTopReq v T tb := by
  obtain ⟨vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vacc, vadd, vwE, vwM, vW, vG, vL,
    vlg, vaz, vanz, vxw, vrb, vnM, vnW, vts, vctrl, vnA, vrs, vehM, vehL, vehD, vehA, vehR0,
    vehB⟩ := v_eq
  obtain ⟨hD, hS, hlo, hhi, hodd, -, hpq⟩ := size_clauses
  have hN0 : 0 < v "N" := by rw [vN]; exact lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hNW : v "N" < 2 ^ v "W" := by rw [vN, vW]; exact hhi
  have hts : 0 < v "tSize" := by rw [vts]; decide
  refine
    { wE := ?_, wM := ?_, nM := ?_, nW := ?_, nA0 := ?_, cm := ?_, cmb := ?_, pad := ?_,
      budget := ?_, gS := ?_, pl2 := ?_, gpl := ?_, lg1 := ?_, lg2 := ?_, odd := ?_,
      Nbits := ?_, inv := ?_, Ninv := ?_, g1 := ?_, gN := ?_, gi0 := ?_, giN := ?_,
      ginv := ?_, ts := ?_, W0 := ?_, NW := hNW,
      tbound := fun j _ ↦ by
        unfold T decodeTable tableF tableValueSN
        exact mod_lt_pow hN0 hNW,
      table := decodeTable_clause (v "numMults") (v "numWinMul") (v "tSize") tableF,
      phase := decodePhase_clause (2 * v "numMults" * v "numWinMul") (v "W")
        ((v "wExp" + v "wMul") / 2) (v "tSize") hts phaseF,
      WP := ?_, cover := ?_, nwr := ?_, fit := ?_, nWc := ?_, recS := ?_, fitR := ?_, ehL := ?_,
      ehM := ?_, ehD := ?_, nA5 := ?_, ehA := ?_, ehR0 := ?_, ehR0M := ?_, nAeq := ?_,
      nMc := ?_, guard := ?guard, factors := ?factors, pw := ?_, wa := ?_, az := ?_, zs := ?_,
      sa := ?_, ax := ?_, xr := ?_, rc := ?_, cd := ?_, gb := ?_, pb := ?_ }
  case guard =>
    rw [vnA, vehD, vehL, vg, vN]
    exact period_guard
  case factors =>
    exact ⟨p, q, p_prime, q_prime, Nat.ne_of_lt hpq, by rw [vN]; rfl, by rw [vehD, vehM]; exact hS⟩
  all_goals simp only [vdim, vbits, vcm, vN, vNinv, vg, vgInv, vpB, vwB, vacc, vadd, vwE, vwM,
    vW, vG, vL, vlg, vaz, vanz, vxw, vrb, vnM, vnW, vts, vctrl, vnA, vrs, vehM, vehL, vehD, vehA,
    vehR0, vehB, cxP]
  all_goals decide +kernel

/-- the exact part of the printed success bound at this point: `1 - ehTail - 1/2^ehB ≥ 99/100` -/
theorem success_bound_at_point :
    (99 / 100 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA")
      (v "ehR0") - 1 / 2 ^ v "ehB" := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, vehM,
    vehL, -, vehA, vehR0, vehB⟩ := v_eq
  rw [vehM, vehL, vehA, vehR0, vehB]
  simp only [ehM, ehL, FormalRV.Shor.EkeraHastad.Recover.ehTail]
  norm_num

/-- the parsed top `requires` of `cainxu2026` holds at the RSA-2048 paper point -/
theorem requires_holds (F : Nat) : SProp'.holds cxDefs (F + 6) context cxTopReq.requires :=
  cx_requires_of_req F context v T tb context_var context_T context_Tbar req

/-- the same, in the form `CxTop.cx_top_semantic` takes it -/
theorem top_requires_holds (F : Nat) :
    SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) context FormalRV.Audit.CainXu2026.CxTop.sTop.requires :=
  (FormalRV.Audit.CainXu2026.CxTop.top_req_iff (F + 6) context).mpr (requires_holds F)

/-- The machine-layout premises of `Compilation.artifact_meets_spec_e2e` and
`Compilation.artifact_meets_printed_spec` are jointly satisfiable at this point: the data region
ends at `ctrlWire + 1 + recSlots`, then a pool of `2^64` sites and `2^64` record slots fit below `dim`.
Not shown here: that the artifact's computed footprint fits that pool (it is not evaluated at the
paper point), and those two theorems are not instantiated at this point. -/
theorem layout_satisfiable :
    ∃ D Bmax Rmax ab mb ma : Nat, v "ctrlWire" + 1 + v "recSlots" ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧
      mb + Rmax ≤ ma ∧ ma < v "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 := by
  have hd : v "dim" = 57864 + 1 + recSlots + 2 * 2 ^ 64 + 1 := v_eq.1
  have hc : v "ctrlWire" + 1 + v "recSlots" = 57864 + 1 + recSlots := by simp [v, params]
  exact ⟨57864 + 1 + recSlots, 2 ^ 64, 2 ^ 64, 57864 + 1 + recSlots, 57864 + 1 + recSlots + 2 ^ 64,
    57864 + 1 + recSlots + 2 ^ 64 + 2 ^ 64, hc.le, le_rfl, le_rfl, le_rfl, by rw [hd]; omega, rfl, rfl⟩

end

end FormalRV.Audit.CainXu2026.PaperPointRequires

#verify_clean FormalRV.Audit.CainXu2026.PaperPointRequires.layout_satisfiable
#verify_clean FormalRV.Audit.CainXu2026.PaperPointRequires.requires_holds
#verify_clean FormalRV.Audit.CainXu2026.PaperPointRequires.top_requires_holds
#verify_clean FormalRV.Audit.CainXu2026.PaperPointRequires.success_bound_at_point
