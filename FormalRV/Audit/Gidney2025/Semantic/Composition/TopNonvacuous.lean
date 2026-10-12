import FormalRV.Audit.Gidney2025.Semantic.Composition.TopRow4
import FormalRV.Audit.Gidney2025.Resource.Logical.Witnesses.ResourceWitnessAdmissible

/-!
★★★ The top row is not vacuous. At the admissible witness of `ResourceWitnessAdmissible`
(`cl = 18`, disjoint table regions, constructed tables, the instance tables `admTables`) every
section hypothesis of `TopRow4` holds
and the parsed `gidney2025` `requires` holds at the row's own fuel, so `top_row`, `top_lowering`
and `top_outcomes_iff` apply to an actual context. The `requires` has 65 conjuncts: the last one,
that the primes are a residue system (finding S12 of
docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md), holds at the witness because its six primes are
distinct (`ResourceWitnessConjuncts.adm_crtUnits`).

What `top_outcomes_iff` states at this context: the parsed `outcomes` column is the bound
`1/8 ≤ progMass`, the mass of the readout words `M` with
`EHGoodPair (mx - my) my ehLogD (M % 2^mx) (M / 2^mx) ∧ M % 2^mx ≠ 0` (`TopDist.goodM`): the
good-pair test at the two record words as recorded, which are the measured frequencies (finding
S14; until 2026-10-11 the program applied `wordRev` to them).

Not covered: `top_outcomes_of_assumption2` takes three more hypotheses, each named in its
signature, and nothing here shows any of them at this witness.
* `Assumption2 u` is the paper's Assumption 2 (main.tex l.785-792), stated on the instance's ideal
  masked state read by the exact Fourier transform (`TopAssumption2`). The paper supports it
  numerically and does not prove it; this audit does not prove it either.
* `ReadoutGap u` is not an assumption of the paper: it is theorem T7 of the S2 repair
  (docs/design/GIDNEY2025_S2_REPAIR.md), the program's banded readout against the exact
  transform, a statement still to be proved here.
* `SuccessMargin u` is a numeric inequality on the instance's parameters; it is proved at the
  RSA-2048 point (`PaperPointEndToEnd.paper_point_margin`) and has not been evaluated at this
  six-prime witness (`maskBits = 1`, `gradBits = 4`), where it need not hold.
No hypothesis is a bound on the program's own mass: T1-T6 of the repair derive the program's mass
from the ideal masked state's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.TopFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open WitnessPoint (admCtx)
open WitnessTablesAt (tanfW tbarW)
open ResourceWitnessAdmissible (gAdmCtx gAdmArr)

/-- the witness program environment: the column's twenty-four names, `dim`, and the layout -/
def witnessEnv : VarEnv :=
  [ ("dim", 103929), ("m", 4), ("maskBits", 1), ("P", 6), ("W1", 2), ("w1", 2), ("D", 21)
  , ("cl", 18), ("w3", 2), ("W3a", 9), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 9)
  , ("f", 24), ("trunc", 730295), ("primeStride", 8192), ("offL1", 0), ("offL3a", 1024)
  , ("offL3b", 2048), ("offL3c", 1024), ("offL4", 7168), ("mx", 3), ("my", 1)
  , ("gradBits", 4), ("gradBase", 16), ("expBase", 12), ("dlogBase", 16), ("accBase", 85)
  , ("resBase", 163), ("helpBase", 217), ("addrBase", 271), ("ppBase", 279), ("top", 295)
  , ("cb", 103276), ("recBase", 103581), ("recTop", 103929), ("ehLogD", 3)
  , ("modN", 765770679491), ("shT", 20), ("baseG", 2), ("baseH", 478606674682) ]

/-- the witness values, read the way the program reads its environment -/
def uW (s : String) : Nat := (GExpr.var s).eval witnessEnv []

theorem find_natEnv (e : List (String × Nat)) (s : String) :
    (((natEnv e).find? (fun p => p.1 == s)).map (·.2)).getD 0 =
      ((((e.find? (fun p => p.1 == s)).map (·.2)).getD 0 : Nat) : ℂ) := by
  induction e with
  | nil => simp [natEnv]
  | cons p e ih =>
    by_cases h : (p.1 == s) = true
    · simp [natEnv, List.find?_cons, h]
    · simp only [natEnv, List.map_cons, List.find?_cons, h] at ih ⊢
      exact ih

theorem witness_vars : gAdmCtx.vars = natEnv witnessEnv := rfl

theorem witness_values (s : String) : gAdmCtx.lookupVar s = (uW s : ℂ) := by
  show (((gAdmCtx.vars).find? (fun p => p.1 == s)).map (·.2)).getD 0 = _
  rw [witness_vars, find_natEnv]
  rfl

theorem trow_is_gAdmTopReq : trow = WitnessPoint.gAdmTopReq := rfl

theorem witness_fuel : 400 ≤ topFuel 0 uW := by
  unfold topFuel ApproxFramed.aFuel PrimesFramed.pFuel OnePrimeFramed.ovh OnePrimeFramed.o5
  have h1 : uA uW "W3a" = 9 := rfl
  have h2 : uA uW "W3b" = 8 := rfl
  have h3 : uA uW "w3" = 2 := rfl
  have h4 : uA uW "ell" = 16 := rfl
  rw [h1, h2, h3, h4]
  norm_num [AnfFold.anfFuel]
  omega

/-- ★★★ **THE TOP ROW'S PREMISES ARE JOINTLY SATISFIABLE.** Every section hypothesis of `TopRow4`
and the parsed top `requires` at the row's fuel hold at one concrete context. -/
theorem top_premises_satisfiable :
    ∃ (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat),
      (∀ s, c.lookupVar s = (u s : ℂ)) ∧ c.recBase = u "top" ∧
      (∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)) ∧
      (∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) ∧ T.At c ∧
      (∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ)) ∧
      (∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ)) ∧
      aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb) ∧
      (∀ s, (GExpr.var s).eval env aenv = u s) ∧
      SProp'.holds gDefs (topFuel 0 u) c trow.requires := by
  refine ⟨gAdmCtx, WitnessPoint.admTables, uW, gAdmArr, witnessEnv, tbarW, witness_values, rfl,
    fun n => WitnessPoint.adm_Tanf tanfW tbarW n, fun n => WitnessPoint.adm_Tbar tanfW tbarW n,
    ResourceWitnessAdmissible.gAdmCtx_tables,
    fun n => WitnessPoint.adm_Pmod tanfW tbarW n, fun n => WitnessPoint.adm_Pm1 tanfW tbarW n,
    rfl, fun _ => rfl, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, topFuel 0 uW = G + 400 := ⟨topFuel 0 uW - 400, by
    have := witness_fuel; omega⟩
  rw [hG, trow_is_gAdmTopReq]
  exact ResourceWitnessAdmissible.gidney2025_admissible_point_satisfies_its_parsed_requires G

#verify_clean witness_values
#verify_clean witness_fuel
#verify_clean top_premises_satisfiable

end FormalRV.Audit.Gidney2025.TopFramed
