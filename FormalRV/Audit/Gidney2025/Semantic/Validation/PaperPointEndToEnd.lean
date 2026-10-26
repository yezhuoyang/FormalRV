import FormalRV.Audit.Gidney2025.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopNonvacuous
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointMaskedState

/-!
# The two compilation theorems at the RSA-2048 paper point

`Compilation.artifact_meets_spec_e2e` (`EndToEnd`) and `Compilation.artifact_meets_printed_spec`
(`PrintedSpec`) are stated at every context meeting the parsed top `requires`.  This module
instantiates both at the paper point of the generalized `Gidney2025.prog`
(`PaperPointTables.pctx`, the certified residue-system tables `TR`). The point's `dim` leaves room
above the record register for the artifact's pool, and `paper_point_layout_satisfiable` shows the
layout premises can all hold. Two premises are still not discharged at the point: that the
artifact's computed footprint fits that pool; and the paper's Assumption 2, `Assumption2 uP`,
stated on the instance's ideal masked state (`Composition/TopAssumption2`; the paper does not
prove it; see `Semantic/README.md` and docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md, S1 and
S2). The readout gap of theorem T7 is proved from the `requires`
(`Composition/TopReadoutGap.readoutGap_of_top`) and the instance's numeric margin is proved
(`paper_point_margin`); under `Assumption2 uP` alone the program's success mass at the
point is at least `13/100` (`paper_point_success_mass`).

* `uP`, `aenvP`, `PaperPointTables.params`: the point's values
  (`Resource/Inputs/Instance/rsa2048.inputs`), its program array environment (`Tanf`, `Tbar`,
  `Pmod`, `Pm1`) and its program variable environment.
* `paper_point_requires_at_top_fuel`: the parsed `requires` at the top row's own fuel
  `topFuel F uP` (`≥ 44000`, `topFuel_ge`), from `PaperPointRequires`.
* `paper_point_meets_spec_e2e`: `artifact_meets_spec_e2e` at `pctx`, every fuel `F`.
* `PrintedSpec` additionally reads three context tables, `synthEps`, `synthBits`, `tSynth`, that
  `pctx` does not carry (there `lookupArr` gives `0`, below `ctDepthEps 33 > 0`).  `pctxS` is
  `pctx` with these three tables appended, each equal to the certified per-depth value
  (`ctDepthEps`, `ctDepthL`, `ctDepthT`); `requires_transport` moves the parsed `requires` from
  `pctx` to `pctxS` by an array congruence (§1: no name of the three is read by the `requires` or by
  any `define`, checked by the kernel).  `PrintedSpec`'s instantiation fuel `hfuel` is the nesting
  fuel at which `EndToEnd` exhibits the artifact's ground instance.
* `paper_point_meets_printed_spec`: `artifact_meets_printed_spec` at `pctxS`, at every fuel above
  that nesting fuel.

The hypotheses left open are the paper's Assumption 2 (`Assumption2 uP`) and the machine layout
`D Bmax Rmax ab mb ma` with its inequalities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.PaperPointEndToEnd

open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr (FreshOff FreshOff.appL FreshOff.appR FreshOff.consR)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025.PaperPointTables (TR prR tanfR tbarR pctx params pa_Tanf pa_Tbar
  pa_Pmod pa_Pm1 tables_at)
open FormalRV.Audit.Gidney2025.PaperPointRequires (paper_point_satisfies_parsed_requires
  paper_point_tables)

/-! ## §1  Array congruence

`QParamCtxCongr` transports along contexts with EQUAL `arrs`.  Here two contexts may differ at the
arrays named in `A`, provided the expression reads none of them (`arK`, the names under `.idx`). -/

mutual
/-- the array names an expression reads -/
def arK : SExpr → List String
  | .var _ => []
  | .lit _ => []
  | .neg a => arK a
  | .add a b => arK a ++ arK b
  | .sub a b => arK a ++ arK b
  | .mul a b => arK a ++ arK b
  | .div a b => arK a ++ arK b
  | .fdiv a b => arK a ++ arK b
  | .mod a b => arK a ++ arK b
  | .pow a b => arK a ++ arK b
  | .shr a b => arK a ++ arK b
  | .max a b => arK a ++ arK b
  | .min a b => arK a ++ arK b
  | .xor a b => arK a ++ arK b
  | .sum _ b bd => arK b ++ arK bd
  | .prod _ b bd => arK b ++ arK bd
  | .sqrt a => arK a
  | .log2 a => arK a
  | .exp a => arK a
  | .sin a => arK a
  | .cos a => arK a
  | .pi => []
  | .isqrt a => arK a
  | .ilog2 a => arK a
  | .floorE a => arK a
  | .omega a b => arK a ++ arK b
  | .iota => []
  | .idx nm a => nm :: arK a
  | .amp _ a => arK a
  | .app _ as => arKL as
  | .appFun _ as x => arKL as ++ arK x
  | .bandRead _ lo hi st => arK lo ++ arK hi ++ arK st
  | .iteCmp _ l r a b => arK l ++ arK r ++ arK a ++ arK b
/-- …of a list of expressions -/
def arKL : List SExpr → List String
  | [] => []
  | a :: as => arK a ++ arKL as
end

/-- the array names a proposition reads -/
def spArK : SProp' → List String
  | .tt => []
  | .ff => []
  | .cmp _ a b => arK a ++ arK b
  | .not p => spArK p
  | .and l r => spArK l ++ spArK r
  | .or l r => spArK l ++ spArK r
  | .imp l r => spArK l ++ spArK r
  | .iff l r => spArK l ++ spArK r
  | .allLt _ b p => arK b ++ spArK p
  | .exLt _ b p => arK b ++ spArK p
  | .allAmp _ p => spArK p

theorem arKL_mem {x : SExpr} {as : List SExpr} (hx : x ∈ as) : ∀ s ∈ arK x, s ∈ arKL as := by
  induction as with
  | nil => simp at hx
  | cons a t ih =>
    intro s hs
    simp only [arKL, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Or.inl hs
    · exact Or.inr (ih h s hs)

theorem fresh_of_mem {A : List String} {x : SExpr} {as : List SExpr}
    (hf : FreshOff A (arKL as)) (hx : x ∈ as) : FreshOff A (arK x) :=
  fun s hs hm ↦ hf s hs (arKL_mem hx s hm)

/-- two contexts agreeing everywhere but at the arrays named in `A` -/
structure ArrAg (A : List String) (c1 c2 : Ctx) : Prop where
  vars : c1.vars = c2.vars
  arr : ∀ nm, nm ∉ A → c1.lookupArr nm = c2.lookupArr nm
  amps : c1.amps = c2.amps
  regs : c1.regs = c2.regs
  rbase : c1.rbase = c2.rbase

theorem ArrAg.prependVars {A : List String} {c1 c2 : Ctx} (h : ArrAg A c1 c2)
    (pre : List (String × ℂ)) :
    ArrAg A { c1 with vars := pre ++ c1.vars } { c2 with vars := pre ++ c2.vars } :=
  ⟨by simp only [h.vars], h.arr, h.amps, h.regs, h.rbase⟩

theorem ArrAg.withVar {A : List String} {c1 c2 : Ctx} (h : ArrAg A c1 c2) (s : String) (v : ℂ) :
    ArrAg A (c1.withVar s v) (c2.withVar s v) :=
  ⟨by simp only [Ctx.withVar, h.vars], h.arr, h.amps, h.regs, h.rbase⟩

theorem ArrAg.withAmp {A : List String} {c1 c2 : Ctx} (h : ArrAg A c1 c2) (a : String)
    (g : ℕ → ℂ) :
    ArrAg A { c1 with amps := (a, g) :: c1.amps } { c2 with amps := (a, g) :: c2.amps } :=
  ⟨h.vars, h.arr, by simp only [h.amps], h.regs, h.rbase⟩

/-- one fuel level, with the two fuel-consuming arms supplied -/
theorem evalA_step (de : DefEnv) (A : List String) (fuel : Nat)
    (happ : ∀ (nm : String) (as : List SExpr), FreshOff A (arKL as) →
      ∀ c1 c2 : Ctx, ArrAg A c1 c2 →
        SExpr.evalF de fuel c1 (.app nm as) = SExpr.evalF de fuel c2 (.app nm as))
    (happF : ∀ (nm : String) (as : List SExpr) (x : SExpr), FreshOff A (arKL as ++ arK x) →
      ∀ c1 c2 : Ctx, ArrAg A c1 c2 →
        SExpr.evalF de fuel c1 (.appFun nm as x) = SExpr.evalF de fuel c2 (.appFun nm as x)) :
    ∀ e : SExpr, FreshOff A (arK e) → ∀ c1 c2 : Ctx, ArrAg A c1 c2 →
      SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro _ c1 c2 h
      simp only [SExpr.evalF, Ctx.lookupVar, h.vars]
  | lit n => intro _ _ _ _; simp only [SExpr.evalF]
  | pi => intro _ _ _ _; simp only [SExpr.evalF]
  | iota => intro _ _ _ _; simp only [SExpr.evalF]
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
  | isqrt a ih | ilog2 a ih | floorE a ih =>
      intro hf c1 c2 h
      simp only [arK] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
      intro hf c1 c2 h
      simp only [arK] at hf
      simp only [SExpr.evalF, iha hf.appL c1 c2 h, ihb hf.appR c1 c2 h]
  | idx nm i ih =>
      intro hf c1 c2 h
      simp only [arK] at hf
      have hnm : nm ∉ A := fun hm ↦ hf nm hm List.mem_cons_self
      simp only [SExpr.evalF, ih hf.consR c1 c2 h, h.arr nm hnm]
  | amp nm i ih =>
      intro hf c1 c2 h
      simp only [arK] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h, Ctx.lookupAmp, h.amps]
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro hf c1 c2 h
      simp only [arK] at hf
      simp only [SExpr.evalF, ihlo hf.appL.appL c1 c2 h, ihhi hf.appL.appR c1 c2 h,
        ihst hf.appR c1 c2 h, h.regs]
  | iteCmp op l r a b ihl ihr iha ihb =>
      intro hf c1 c2 h
      simp only [arK] at hf
      simp only [SExpr.evalF, ihl hf.appL.appL.appL c1 c2 h, ihr hf.appL.appL.appR c1 c2 h,
        iha hf.appL.appR c1 c2 h, ihb hf.appR c1 c2 h]
  | sum v bd bo ihbd ihbo =>
      intro hf c1 c2 h
      simp only [arK] at hf
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z ↦ ihbo hf.appR _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf.appL c1 c2 h, hbo]
  | prod v bd bo ihbd ihbo =>
      intro hf c1 c2 h
      simp only [arK] at hf
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z ↦ ihbo hf.appR _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf.appL c1 c2 h, hbo]
  | app f as _ =>
      intro hf
      simp only [arK] at hf
      exact happ f as hf
  | appFun f as x _ _ =>
      intro hf
      simp only [arK] at hf
      exact happF f as x hf

/-- ★ `SExpr.evalF` crosses a disagreement at arrays that neither the expression nor any
`define` reads. -/
theorem evalA_off (de : DefEnv) (A : List String) (hde : ∀ p ∈ de, FreshOff A (arK p.2.body)) :
    ∀ (fuel : Nat) (e : SExpr), FreshOff A (arK e) →
      ∀ c1 c2 : Ctx, ArrAg A c1 c2 → SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro fuel
  induction fuel with
  | zero =>
      refine evalA_step de A 0 ?_ ?_
      · intro nm as _ c1 c2 _; simp only [SExpr.evalF]
      · intro nm as x _ c1 c2 _; simp only [SExpr.evalF]
  | succ f ihf =>
      refine evalA_step de A (f + 1) ?_ ?_
      · intro nm as hf c1 c2 h
        have hvals : as.map (fun a => SExpr.evalF de f c1 a)
            = as.map (fun a => SExpr.evalF de f c2 a) :=
          List.map_congr_left (fun a ha => ihf a (fresh_of_mem hf ha) c1 c2 h)
        simp only [SExpr.evalF]
        cases hfind : List.find? (fun p => p.1 == nm) de with
        | none => rfl
        | some pd =>
            obtain ⟨nm', d⟩ := pd
            exact ihf d.body (hde _ (List.mem_of_find?_eq_some hfind)) _ _
              (by rw [hvals]; exact h.prependVars _)
      · intro nm as x hf c1 c2 h
        have hvals : as.map (fun a => SExpr.evalF de f c1 a)
            = as.map (fun a => SExpr.evalF de f c2 a) :=
          List.map_congr_left (fun a ha => ihf a (fresh_of_mem hf.appL ha) c1 c2 h)
        have hx : SExpr.evalF de f c1 x = SExpr.evalF de f c2 x := ihf x hf.appR c1 c2 h
        simp only [SExpr.evalF]
        cases hfind : List.find? (fun p => p.1 == nm) de with
        | none => rfl
        | some pd =>
            obtain ⟨nm', d⟩ := pd
            exact ihf d.body (hde _ (List.mem_of_find?_eq_some hfind)) _ _
              (by rw [hvals, hx]; exact h.prependVars _)

/-- ★ `SProp'.holds` crosses the same disagreement. -/
theorem holdsA_congr (de : DefEnv) (A : List String) (hde : ∀ p ∈ de, FreshOff A (arK p.2.body))
    (fuel : Nat) : ∀ (p : SProp'), FreshOff A (spArK p) → ∀ c1 c2 : Ctx, ArrAg A c1 c2 →
      (SProp'.holds de fuel c1 p ↔ SProp'.holds de fuel c2 p) := by
  intro p
  induction p with
  | tt => intro _ _ _ _; exact Iff.rfl
  | ff => intro _ _ _ _; exact Iff.rfl
  | cmp op l r =>
      intro hp c1 c2 h
      simp only [spArK] at hp
      simp only [SProp'.holds, evalA_off de A hde fuel l hp.appL c1 c2 h,
        evalA_off de A hde fuel r hp.appR c1 c2 h]
  | not q ih =>
      intro hp c1 c2 h
      simp only [spArK] at hp
      simp only [SProp'.holds, ih hp c1 c2 h]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
      intro hp c1 c2 h
      simp only [spArK] at hp
      simp only [SProp'.holds, ihl hp.appL c1 c2 h, ihr hp.appR c1 c2 h]
  | allLt v bd bo ih =>
      intro hp c1 c2 h
      simp only [spArK] at hp
      have hbo : ∀ z : ℂ, (SProp'.holds de fuel (c1.withVar v z) bo
          ↔ SProp'.holds de fuel (c2.withVar v z) bo) := fun z ↦ ih hp.appR _ _ (h.withVar v z)
      simp only [SProp'.holds, evalA_off de A hde fuel bd hp.appL c1 c2 h, hbo]
  | exLt v bd bo ih =>
      intro hp c1 c2 h
      simp only [spArK] at hp
      have hbo : ∀ z : ℂ, (SProp'.holds de fuel (c1.withVar v z) bo
          ↔ SProp'.holds de fuel (c2.withVar v z) bo) := fun z ↦ ih hp.appR _ _ (h.withVar v z)
      simp only [SProp'.holds, evalA_off de A hde fuel bd hp.appL c1 c2 h, hbo]
  | allAmp a bo ih =>
      intro hp c1 c2 h
      simp only [spArK] at hp
      have hbo : ∀ g : ℕ → ℂ, (SProp'.holds de fuel { c1 with amps := (a, g) :: c1.amps } bo
          ↔ SProp'.holds de fuel { c2 with amps := (a, g) :: c2.amps } bo) :=
        fun g ↦ ih hp _ _ (h.withAmp a g)
      simp only [SProp'.holds, hbo]

/-! ## §2  The point's program environments -/

/-- the point's values, read the way the program reads its environment -/
def uP (s : String) : Nat := (GExpr.var s).eval params []

/-- the point's program arrays -/
noncomputable def aenvP : ArrEnv :=
  [ ("Tanf", tanfR), ("Tbar", tbarR), ("Pmod", prR), ("Pm1", fun k => prR k - 1) ]

theorem uP_recTop : uP "recTop" = 1056339811 := rfl
theorem uP_dim : uP "dim" = 36893488148475443044 := rfl

/-- ★ **The layout premises of the two paper-point theorems are jointly satisfiable.** The data
region is the program's own `[0, recTop)`; above it a pool of `2^64` ancilla sites and then `2^64`
record slots fit below `dim`. (Before 2026-10-10 the point had `dim = recTop`, which made the
premises `recTop ≤ D ≤ ab`, `ab + Bmax ≤ mb`, `mb + Rmax ≤ ma`, `ma < dim` contradictory, so both
theorems held vacuously.) Not shown here: that the artifact's computed footprint fits the pool
(`sites ≤ Bmax`, `r ≤ Rmax`; the footprint is not evaluated at the paper point), nor
`Assumption2 uP`. -/
theorem paper_point_layout_satisfiable :
    ∃ D Bmax Rmax ab mb ma : Nat, uP "recTop" ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧
      ma < uP "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 :=
  ⟨uP "recTop", 2 ^ 64, 2 ^ 64, uP "recTop", uP "recTop" + 2 ^ 64, uP "recTop" + 2 ^ 64 + 2 ^ 64,
    le_rfl, le_rfl, le_rfl, le_rfl, by rw [uP_recTop, uP_dim]; norm_num, rfl, rfl⟩
theorem uP_top : uP "top" = 1695 := rfl
theorem uP_P : uP "P" = 21696 := rfl
theorem uP_modN : uP "modN" = FormalRV.Shor.Witness.RSA2048.N := rfl

theorem pctx_vars : pctx.vars = FormalRV.QParamSpec.QParamSpec.Binding.natEnv params := rfl

theorem hu_P : ∀ s, pctx.lookupVar s = (uP s : ℂ) := by
  intro s
  show (((pctx.vars).find? (fun p => p.1 == s)).map (·.2)).getD 0 = _
  rw [pctx_vars, find_natEnv]
  rfl

theorem hrb_P : pctx.recBase = uP "top" := rfl

theorem ht_P : ∀ n, pctx.lookupArr "Tanf" n = (arrAt aenvP "Tanf" n : ℂ) := fun n ↦ by
  rw [pa_Tanf]; rfl

theorem hb_P : ∀ n, pctx.lookupArr "Tbar" n = (tbarR n : ℂ) := pa_Tbar

theorem hPmA_P : ∀ n, pctx.lookupArr "Pmod" n = (arrAt aenvP "Pmod" n : ℂ) := fun n ↦ by
  rw [pa_Pmod]; rfl

theorem hPm1A_P : ∀ n, pctx.lookupArr "Pm1" n = (arrAt aenvP "Pm1" n : ℂ) := fun n ↦ by
  rw [pa_Pm1]; rfl

theorem hT_P : aenvP.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tbarR) := rfl

theorem hv_P : ∀ s, (GExpr.var s).eval params aenvP = uP s := fun _ ↦ rfl

/-! ## §3  The top row's fuel -/

theorem topFuel_ge (F : Nat) : F + 44000 ≤ topFuel F uP := by
  unfold topFuel ApproxFramed.aFuel PrimesFramed.pFuel OnePrimeFramed.ovh OnePrimeFramed.o5
  have h0 : uA uP "P" = 21696 := rfl
  have h1 : uA uP "W3a" = 7 := rfl
  have h2 : uA uP "W3b" = 7 := rfl
  have h3 : uA uP "w3" = 3 := rfl
  have h4 : uA uP "ell" = 21 := rfl
  rw [h0, h1, h2, h3, h4]
  norm_num [AnfFold.anfFuel]
  omega

/-- ★ **The parsed top `requires` holds at the paper point at the top row's own fuel.** -/
theorem paper_point_requires_at_top_fuel (F : Nat) :
    SProp'.holds gDefs (topFuel F uP) pctx trow.requires := by
  obtain ⟨G, hG⟩ : ∃ G, topFuel F uP = G + 44000 :=
    ⟨topFuel F uP - 44000, by have := topFuel_ge F; omega⟩
  have h := paper_point_satisfies_parsed_requires G
  rw [WitnessPoint.gAdmDefs_is_gDefs, ← trow_is_gAdmTopReq] at h
  rw [hG]
  exact h

/-! ## §3b  The success margin and the success mass at the paper point -/

/-- the truncated modulus at the point: `N >> 2015` -/
theorem tModN_uP : tModN uP = 4753864465 := by
  unfold tModN
  rw [uP_modN, show uP "shT" = 2015 from rfl]
  exact FormalRV.Audit.Gidney2025.PaperPointTables.mtrunc_value

/-- the deviation budget at the point -/
theorem accDelta_uP : accDelta uP = 168516 := by
  unfold accDelta
  rw [uP_P, show uP "W4" = 5 from rfl, show uP "trunc" = 4753864465 from rfl,
    show uP "f" = 33 from rfl]
  exact devDelta_paper_point

/-- ★★ **The losses at the RSA-2048 point, in numbers.** With `maskBits = 28`,
`N >> 2015 = 4753864465`, `accDelta = 168516`, `mx + my = 1280` and `gradBits = 32`:
`√(13/100) ≤ 0.3606`, the readout gap `2π·1280/2^32 ≤ 3·10^-6`, the masked-state distance
`√(2·168516/2^28) ≤ 71/2000 = 0.0355`, and their sum `0.396103` is below
`√((1 − 2^28/4753864465)/6) ≈ 0.39655`. -/
theorem paper_point_margin_13 :
    Real.sqrt (13 / 100) + readoutEta uP +
        Real.sqrt (2 * (accDelta uP : ℝ) / (2 : ℝ) ^ uP "maskBits") ≤
      Real.sqrt ((1 - maskShare uP) * (1 / 6)) := by
  have h1 : Real.sqrt (13 / 100) ≤ 3606 / 10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h2 : readoutEta uP ≤ 3 / 10 ^ 6 := by
    unfold readoutEta
    rw [show uP "mx" = 1152 from rfl, show uP "my" = 128 from rfl,
      show uP "gradBits" = 32 from rfl, div_le_iff₀ (by positivity)]
    have hpi := Real.pi_le_four
    push_cast
    nlinarith
  have h3 : Real.sqrt (2 * (accDelta uP : ℝ) / (2 : ℝ) ^ uP "maskBits") ≤ 71 / 2000 := by
    rw [accDelta_uP, show uP "maskBits" = 28 from rfl]
    exact_mod_cast FormalRV.Audit.Gidney2025.PaperPointMaskedState.paper_point_sqrt_loss
  have h4 : (3606 / 10000 + 3 / 10 ^ 6 + 71 / 2000 : ℝ) ≤
      Real.sqrt ((1 - maskShare uP) * (1 / 6)) := by
    rw [Real.le_sqrt' (by norm_num)]
    unfold maskShare
    rw [tModN_uP, show uP "maskBits" = 28 from rfl]
    norm_num
  linarith

/-- ★★ **The instance's margin holds at the RSA-2048 point.** -/
theorem paper_point_margin : SuccessMargin uP := by
  have h := paper_point_margin_13
  have h8 : Real.sqrt (1 / 8) ≤ Real.sqrt (13 / 100) := Real.sqrt_le_sqrt (by norm_num)
  unfold SuccessMargin
  linarith

/-- ★★★ **The success mass at the RSA-2048 point, in numbers.** Under the paper's Assumption 2
(`Assumption2 uP`) alone (the readout gap of theorem T7 is `readoutGap_of_top`), the
program's good-pair mass at the paper point is at least `13/100`:
`(√((1 − S)/6) − 3·10^-6 − 71/2000)² ≥ 0.3606² ≥ 0.13`, with `S = 2^28/4753864465`, the readout
gap at most `3·10^-6` and the masked-state distance of T5 at most `71/2000`. -/
theorem paper_point_success_mass (hA2 : Assumption2 uP) :
    (13 / 100 : ℝ) ≤ progMass TR uP :=
  progMass_ge_of_margin (topFuel 0 uP) pctx TR uP hu_P hrb_P paper_point_tables
    (paper_point_requires_at_top_fuel 0) (residue_fuel_le (0 + 1) uP) hA2
    (readoutGap_of_top (topFuel 0 uP) pctx uP hu_P (paper_point_requires_at_top_fuel 0)
      (le_trans (show 1 ≤ 2 * uP "P" + uP "W1" + uP "w1" + 14 by omega)
        (residue_fuel_le (0 + 1) uP))) (13 / 100)
    paper_point_margin_13

#verify_clean paper_point_margin_13
#verify_clean paper_point_margin
#verify_clean paper_point_success_mass

/-! ## §4  `EndToEnd` at the paper point -/

/-- ★★★★★★★ **`artifact_meets_spec_e2e` AT THE RSA-2048 PAPER POINT.**  At the context `pctx`
(`rsa2048.inputs`, `N = RSA2048.N`, `P = 21696` certified primes, the tables `TR`), at every fuel,
under the paper's Assumption 2 and on any machine layout whose data region covers the record
register: the artifact's footprint is computed, and whenever it fits, the artifact meets the top
row's contract within the certified synthesis budget. -/
theorem paper_point_meets_spec_e2e
    (F : Nat) (hA2 : Assumption2 uP)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : uP "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uP "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP ab mb ma params
      g25Artifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP ab mb ma params
      g25Artifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (uP "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP (uP "dim") ab mb ma params
        g25Artifact.prog = some actual ∧
      inst g25Artifact.gadgets aenvP f params g25Artifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenvP) Gp ∧
      ApproxSemanticAt trow gDefs (topFuel F uP) pctx (uP "dim") D (pool ma mb (mb + r)) ε
        actual :=
  artifact_meets_spec_e2e F pctx TR uP aenvP params tbarR hu_P hrb_P ht_P hb_P paper_point_tables
    hPmA_P hPm1A_P hT_P hv_P (paper_point_requires_at_top_fuel F) hA2 paper_point_margin D Bmax Rmax ab mb ma
    hdata hD hA hR hM

/-! ## §5  `PrintedSpec` at the paper point -/

/-- the three synthesis tables `PrintedSpec` reads, at the certified per-depth values -/
noncomputable def synthArrs : List (String × (ℕ → ℂ)) :=
  [ ("synthEps", fun k => ((ctDepthEps k : ℝ) : ℂ))
  , ("synthBits", fun d => ((ctDepthL d : ℕ) : ℂ))
  , ("tSynth", fun d => ((ctDepthT d : ℕ) : ℂ)) ]

/-- ★ the paper-point context with the synthesis tables -/
noncomputable def pctxS : Ctx := { pctx with arrs := pctx.arrs ++ synthArrs }

/-- the names of the synthesis tables -/
def synthNames : List String := ["synthEps", "synthBits", "tSynth"]

theorem pctxS_agree : ArrAg synthNames pctx pctxS := by
  refine ⟨rfl, fun nm hnm ↦ ?_, rfl, rfl, rfl⟩
  simp only [synthNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
  obtain ⟨h1, h2, h3⟩ := hnm
  have hnone : synthArrs.find? (fun p => p.1 == nm) = none := by
    simp only [synthArrs, List.find?_cons, List.find?_nil]
    have e1 : ("synthEps" == nm) = false := by simpa [beq_iff_eq] using Ne.symm h1
    have e2 : ("synthBits" == nm) = false := by simpa [beq_iff_eq] using Ne.symm h2
    have e3 : ("tSynth" == nm) = false := by simpa [beq_iff_eq] using Ne.symm h3
    simp only [e1, e2, e3]
  show ((pctx.arrs.find? (fun p => p.1 == nm)).map (·.2)).getD (fun _ => 0) =
    (((pctx.arrs ++ synthArrs).find? (fun p => p.1 == nm)).map (·.2)).getD (fun _ => 0)
  rw [List.find?_append, hnone]
  cases pctx.arrs.find? (fun p => p.1 == nm) <;> rfl

theorem defs_fresh_K :
    gDefs.all (fun p ↦ freshB synthNames (arK p.2.body)) = true := by
  qppm_kernel_rfl

theorem requires_fresh_K : freshB synthNames (spArK trow.requires) = true := by
  qppm_kernel_rfl

/-- ★ the parsed `requires` reads no synthesis table, so it transports from `pctx` to `pctxS` -/
theorem requires_transport (fuel : Nat) :
    SProp'.holds gDefs fuel pctx trow.requires ↔ SProp'.holds gDefs fuel pctxS trow.requires :=
  holdsA_congr gDefs synthNames
    (fun p hp ↦ freshOff_of (List.all_eq_true.mp defs_fresh_K p hp)) fuel trow.requires
    (freshOff_of requires_fresh_K) pctx pctxS pctxS_agree

theorem synthEps_at (k : Nat) : pctxS.lookupArr "synthEps" k = ((ctDepthEps k : ℝ) : ℂ) := by
  simp [Ctx.lookupArr, pctxS, pctx, PointContext.pointCtx, synthArrs]

theorem synthBits_at (d : Nat) : pctxS.lookupArr "synthBits" d = ((ctDepthL d : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, pctxS, pctx, PointContext.pointCtx, synthArrs]

theorem tSynth_at (d : Nat) : pctxS.lookupArr "tSynth" d = ((ctDepthT d : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, pctxS, pctx, PointContext.pointCtx, synthArrs]

theorem hu_S : ∀ s, pctxS.lookupVar s = (uP s : ℂ) := hu_P
theorem hrb_S : pctxS.recBase = uP "top" := rfl

theorem arr_S (nm : String) (h : nm ∉ synthNames) : pctxS.lookupArr nm = pctx.lookupArr nm :=
  (pctxS_agree.arr nm h).symm

theorem tables_S : TR.At pctxS := by
  obtain ⟨h1, h2, h3⟩ := paper_point_tables
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [arr_S "Pmod" (by decide)]; exact h1 n
  · rw [arr_S "Gpr" (by decide)]; exact h2 n
  · rw [arr_S "DLW" (by decide)]; exact h3 n

/-- the artifact instantiates at the paper point, at some nesting fuel -/
theorem paper_point_instantiates (D Bmax Rmax ab mb ma : Nat)
    (hdata : uP "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uP "dim")
    (hA2 : Assumption2 uP) :
    ∃ f G, inst g25Artifact.gadgets aenvP f params g25Artifact.prog = some G := by
  obtain ⟨f, F', sites, r, h⟩ :=
    (paper_point_meets_spec_e2e 0 hA2 D Bmax Rmax ab mb ma hdata hD hA hR hM).1
  obtain ⟨Gp, -, -, -, -, -, -, -, hi, -⟩ := groundFit_some h
  exact ⟨f, Gp, hi⟩

/-- ★★★★★★★ **`artifact_meets_printed_spec` AT THE RSA-2048 PAPER POINT.**  At the paper-point
context with the certified synthesis tables (`pctxS`), under the paper's Assumption 2 and on any
machine layout whose data region covers the record register, at every fuel above the nesting fuel
at which the artifact instantiates: the footprint is computed, and whenever it fits, the ideal
artifact denotes a channel and every located realisation, with at most `V` idle locations, on a
machine meeting the file's `noise` specification meets the printed row, with `pL`, `pT`, `pI`,
`N_L`, `N_T` and `N_I = V` bound as that specification defines them. -/
theorem paper_point_meets_printed_spec
    (hA2 : Assumption2 uP)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : uP "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uP "dim") :
    ∃ F₀, ∀ F, F₀ ≤ F →
    (∃ f F' sites r, groundFit (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP ab mb ma params
      g25Artifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP ab mb ma params
      g25Artifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (uP "dim"),
      groundDenote (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP (uP "dim") ab mb ma params
        g25Artifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (uP "dim") → Square (uP "dim")),
      LocatedGround rs (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP (uP "dim") ab mb ma params
        g25Artifact.prog N V →
      LocatedRow g25Row g25Row_defs (topFuel F uP)
        (withLoc pctxS rs.pL rs.pT rs.pI
          (SExpr.evalF g25Noise.defs (topFuel F uP) pctxS g25Noise.nL)
          (SExpr.evalF g25Noise.defs (topFuel F uP) pctxS g25Noise.nT) (V : ℂ))
        (uP "dim") D (pool ma mb (mb + r)) g25Row_traceNormError N := by
  obtain ⟨f₀, G₀, hf₀⟩ := paper_point_instantiates D Bmax Rmax ab mb ma hdata hD hA hR hM hA2
  refine ⟨f₀, fun F hF ↦ ?_⟩
  have hreq : SProp'.holds g25Row_defs (topFuel F uP) pctxS g25Row.requires := by
    rw [row_defs, row_clauses.1]
    exact (requires_transport _).mp (paper_point_requires_at_top_fuel F)
  exact artifact_meets_printed_spec F pctxS TR uP aenvP params tbarR hu_S hrb_S
    (fun n ↦ by rw [arr_S "Tanf" (by decide)]; exact ht_P n)
    (fun n ↦ by rw [arr_S "Tbar" (by decide)]; exact hb_P n) tables_S
    (fun n ↦ by rw [arr_S "Pmod" (by decide)]; exact hPmA_P n)
    (fun n ↦ by rw [arr_S "Pm1" (by decide)]; exact hPm1A_P n) hT_P hv_P hreq hA2 paper_point_margin
    (fun k ↦ by rw [synthEps_at, Complex.ofReal_re])
    (fun d ↦ by rw [synthBits_at, Complex.natCast_re])
    (fun d ↦ by rw [tSynth_at, Complex.natCast_re])
    ⟨f₀, G₀, hf₀, hF.trans (by have := topFuel_ge F; omega)⟩
    D Bmax Rmax ab mb ma hdata hD hA hR hM

#verify_clean paper_point_layout_satisfiable
#verify_clean paper_point_requires_at_top_fuel
#verify_clean requires_transport
#verify_clean paper_point_meets_spec_e2e
#verify_clean paper_point_meets_printed_spec

end FormalRV.Audit.Gidney2025.PaperPointEndToEnd
