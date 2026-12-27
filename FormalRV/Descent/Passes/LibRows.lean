import FormalRV.Descent.Passes.GadgetRowGiven
import FormalRV.Descent.Passes.Admit.AdmitContractPlaced
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import FormalRV.Descent.Passes.Budget.RequestBudget

/-!
# Every gadget row of a library at once

`GadgetRowGiven.gadget_row_located_given` proves ONE gadget's printed located row from its source
row.  Its mechanical inputs — the compiled call, its printed count expressions, the count tables,
freshness, the zero synthesis budget, the transport of the row, the define-table congruence, the
callee's formals — are computations.  This module states them for a whole library as ONE kernel
check (`LibFacts`, evaluated over the list of the artifact's gadget rows), and proves the printed
row of EVERY gadget of the list from its source row (`lib_row_located`).

The gadget rows (`gadgetRows`) are read off the parsed files: the alignment `plan` of the
artifact's blocks with the source's (SpecText), the source rows, and the artifact's parsed rows.
`transportAll … = some arts` (the P8 check) makes each listed artifact row the transport of its
source row (`gadgetRow_spec`).

What stays a hypothesis, per gadget and parameter point (each is the model or a checkable
condition):

* `hsrc`: the gadget's SOURCE row holds of the elaborated source call, in the source's `define`
  table (`SourceSemanticAt`: `SemanticAt`, or its record-conditioned form for a `given` row) —
  the paper's semantic obligation, which this theorem makes the only semantic premise;
* `hpre`: the gadget's admission contract precondition at the call (its wire/record layout), as the
  paper's contract table `K` defines it, and the library's contract proof `hK` (`LibKP`);
* `hdata`: the outcome records lie in the data window (`OutcomesOnData`; trivial with no
  `outcomes`);
* `hc`, `hwL`, `hwT`, `hfuel`: the row's context agrees with the call's environment on the count
  tables, the Clifford+T step tables, and a fuel at which the call instantiates (as for the
  program row);
* `hbud`, ONLY for a row with a nonzero printed synthesis budget `E_g`: the instantiated call's
  certified synthesis error is at most `E_g` (the zero-budget rows get it from `LibFacts`);
* the layout `D ≤ ab`, `ab + Bmax ≤ mb`, `mb + Rmax ≤ ma < dim` and, in the conclusion, the fit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Descent.Passes.LibRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT ctDepthEps ctEps_le_depth)
open FormalRV.Descent.Passes.GadgetRow FormalRV.Descent.Passes.DefCongrExt FormalRV.Descent.Passes.GadgetRowGiven
open scoped ComplexOrder

variable {dim : Nat}

/-! ## The gadget rows of an artifact -/

/-- A parsed row as a block (no `resource` column, no declared width). -/
def blockOf (r : Row) : SpecBlock :=
  { unit := r.unit, binders := r.binders, requires := r.requires, assumes := r.assumes,
    ensures := r.ensures, outcomes := r.outcomes, resource := [], given := r.given }

theorem ofBlock_blockOf (r : Row) (h : r.bound = none) : Row.ofBlock (blockOf r) none = r := by
  cases r
  simp only at h
  subst h
  rfl

/-- **One gadget row**: the gadget, its formals, its source row, the synthesis budget it is
transported with, and the artifact's parsed row. -/
structure GRow where
  g : String
  xs : List String
  src : Row
  E : Option SExpr
  art : Row

/-- The gadget row of one aligned block, if the block is a gadget's with a source row. -/
def gadgetRow? (fs : List (String × List String)) (src : List Row) (s : Step)
    (a : String × Option Row) : Option GRow :=
  match s.slot, a.2 with
  | .gadget i, some r' =>
    match src[i]?, fs.lookup a.1 with
    | some r, some xs => some ⟨a.1, xs, r, s.budget, r'⟩
    | _, _ => none
  | _, _ => none

/-- **The artifact's gadget rows**, from the parsed files and their alignment. -/
def gadgetRows (fs : List (String × List String)) (src : List Row) (plan : List Step)
    (arts : List (String × Option Row)) : List GRow :=
  (plan.zip arts).filterMap fun p ↦ gadgetRow? fs src p.1 p.2

theorem transportAll_zip {L : Option SExpr} {fs : List (String × List String)} {src : List Row} :
    ∀ {plan : List Step} {arts : List (String × Option Row)},
      transportAll L fs src plan = some arts →
      ∀ p ∈ plan.zip arts, transportStep L fs src p.1 = some p.2
  | [], arts, _, p, hp => by simp at hp
  | s :: rest, arts, h, p, hp => by
    unfold transportAll at h
    cases ha : transportStep L fs src s with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      cases hr : transportAll L fs src rest with
      | none => rw [hr] at h; simp at h
      | some arts' =>
        rw [hr] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ha
        · exact transportAll_zip hr p hp

/-- **A listed artifact row is the transport of its source row**, with the gadget's own term. -/
theorem gadgetRow_spec {L : Option SExpr} {fs : List (String × List String)} {src : List Row}
    {s : Step} {a : String × Option Row} {d : GRow} (ht : transportStep L fs src s = some a)
    (hd : gadgetRow? fs src s a = some d) :
    d.g = d.src.unit ∧
      transportRow d.src d.src.unit d.E (some (gadgetLterm d.src.unit d.xs)) = some d.art := by
  obtain ⟨u, ro⟩ := a
  unfold gadgetRow? at hd
  unfold transportStep at ht
  cases hs : s.slot with
  | program i => rw [hs] at hd; cases hd
  | «bare» v => rw [hs] at hd; cases hd
  | gadget i =>
    rw [hs] at hd ht
    cases ro with
    | none => cases hd
    | some r' =>
      simp only at hd
      cases hsi : src[i]? with
      | none => rw [hsi] at hd; cases hd
      | some r =>
        cases hfl : fs.lookup u with
        | none => rw [hsi, hfl] at hd; cases hd
        | some xs =>
          rw [hsi, hfl] at hd
          simp only [Option.some.injEq] at hd
          subst hd
          simp only [hsi, Option.bind_some] at ht
          cases hfl2 : fs.lookup r.unit with
          | none => rw [hfl2] at ht; cases ht
          | some xs2 =>
            rw [hfl2] at ht
            simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq,
              Option.some.injEq] at ht
            obtain ⟨r'', htr, hu, hr''⟩ := ht
            subst hu
            subst hr''
            rw [hfl] at hfl2
            cases hfl2
            exact ⟨rfl, htr⟩

theorem mem_gadgetRows {fs : List (String × List String)} {src : List Row} {plan : List Step}
    {arts : List (String × Option Row)} {d : GRow} (hd : d ∈ gadgetRows fs src plan arts) :
    ∃ p ∈ plan.zip arts, gadgetRow? fs src p.1 p.2 = some d :=
  List.mem_filterMap.mp hd

/-! ## The computed facts -/

/-- A count function's name (`LocRowSurface.countDefines` reads exactly these). -/
def isCnt (n : String) : Bool := n.startsWith "NL_" || n.startsWith "NT_"

/-- Not a count function's name. -/
def notCnt (n : String) : Bool := !(n.startsWith "NL_") && !(n.startsWith "NT_")

theorem ne_of_cnt {a b : String} (ha : isCnt a = true) (hb : notCnt b = true) : a ≠ b := by
  intro e
  subst e
  simp only [isCnt, notCnt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ha hb
  rcases ha with h | h
  · rw [hb.1] at h; cases h
  · rw [hb.2] at h; cases h

/-- Every name a body of the table calls. -/
def bodyApps (de : DefEnv) : List String := de.flatMap fun p ↦ apK p.2.body

/-- The names a source row reaches: its state assertions, outcomes and `given` clause. -/
def srcApps (r : Row) : List String := rowApK (blockOf r) ++ givenApK r.given

/-- **The gadget's ground program**: its call at its formals. -/
def cgOf (g : String) (xs : List String) : Circ := .call g (xs.map GExpr.var) .idM

theorem dict_cgOf (g : String) (xs : List String) :
    dict (cgOf g xs) = some [.call g (xs.map GExpr.var) .idM] := rfl

/-- The callee's environment of the gadget's call: its formals bound to the call's arguments. -/
def callEnv (ae : ArrEnv) (env : VarEnv) (xs : List String) : VarEnv :=
  xs.zip ((xs.map GExpr.var).map (fun e ↦ e.eval env ae)) ++ env

/-- The per-row checks: the call compiles shift-free and is not a reverse twin, the source row
carries no bound, no clause of it (nor the formals, nor the budget) reads a name of the noise
specification, and it calls no count function. -/
def rowChecks (d : GRow) : Bool :=
  rawShiftFree (cgOf d.g d.xs) && (!isRev d.g && (d.src.bound.isNone &&
    (freshB locNames (stateVarsK d.src.assumes) && (freshB locNames (stateVarsK d.src.ensures) &&
    (freshB locNames (outcomesVarsK d.src.outcomes) && (freshB locNames (givenVarsK d.src.given) &&
    (freshB locNames d.xs && (freshB locNames ((d.E.map svK).getD []) &&
    (srcApps d.src).all notCnt))))))))

/-- The compiled call's printed count expressions and its parameter check, under the compile
function `comp` (`compileK`, or `compileKW ccz tof` with the window rules). -/
def countsBy (comp : Circ → Option QParamPPMAST) (cS cA : List String) (d : GRow) :
    Option (Except String SExpr × Except String SExpr × Bool) :=
  (comp (cgOf d.g d.xs)).map fun T ↦
    ((renderLin .L (printed T)).map Lin.toExpr, (renderLin .T (printed T)).map Lin.toExpr,
      pOK cS cA (printed T))

/-- `countsBy` under the pass chain without window rules. -/
abbrev countsOf (cS cA : List String) (d : GRow) := countsBy compileK cS cA d

/-- …as the row names them: `NL_g(xs)`, `NT_g(xs)`. -/
def countsExpected (d : GRow) : Option (Except String SExpr × Except String SExpr × Bool) :=
  some (.ok (.app ("NL_" ++ countIdent d.g) (d.xs.map SExpr.var)),
    .ok (.app ("NT_" ++ countIdent d.g) (d.xs.map SExpr.var)), true)

/-- The rows printed with no synthesis budget. -/
def quietRows (rows : List GRow) : List GRow := rows.filter fun d ↦ d.E.isNone

/-- The symbolic synthesis request of a compiled call, under the compile function `comp`. -/
def requestBy (comp : Circ → Option QParamPPMAST) (art : PPMGadgetEnv) (quiet : List String)
    (d : GRow) : Option (Option ReqE) :=
  (comp (cgOf d.g d.xs)).map fun T ↦ (reqOf art quiet 64 (printed T)).map ReqE.norm

/-- `requestBy` under the pass chain without window rules. -/
abbrev requestOf (art : PPMGadgetEnv) (quiet : List String) (d : GRow) :=
  requestBy compileK art quiet d

/-- **The library's computed facts** (one kernel evaluation each, over the whole list):
the count tables against the row table `srcDefs ++ cnt`, the quiet library, freshness of the
table, the count functions' names, the per-row checks, the callee formals, the printed counts and
the zero budget of every row printed without one, under the compile function `comp`. -/
structure LibFactsBy (comp : Circ → Option QParamPPMAST) (gs : GadgetEnv) (art : PPMGadgetEnv)
    (srcDefs cnt : DefEnv) (cS cA quiet : List String) (rows : List GRow) : Prop where
  tableL : tableOKB .L art (srcDefs ++ cnt) cS cA = true
  tableT : tableOKB .T art (srcDefs ++ cnt) cS cA = true
  quietLib : LibRotFree art quiet = true
  defsFresh : defsFreshK (srcDefs ++ cnt) locNames = true
  cntNames : cnt.all (fun p ↦ isCnt p.1) = true
  bodyNames : (bodyApps srcDefs).all notCnt = true
  checks : rows.all rowChecks = true
  params : rows.map (fun d ↦ (gs.find d.g).map (·.params)) = rows.map (fun d ↦ some d.xs)
  counts : rows.map (countsBy comp cS cA) = rows.map countsExpected
  zeroBudget : (quietRows rows).map (requestBy comp art quiet) =
    (quietRows rows).map (fun _ ↦ some (some .zero))

/-- `LibFactsBy` under the pass chain without window rules. -/
abbrev LibFacts (gs : GadgetEnv) (art : PPMGadgetEnv) (srcDefs cnt : DefEnv)
    (cS cA quiet : List String) (rows : List GRow) : Prop :=
  LibFactsBy compileK gs art srcDefs cnt cS cA quiet rows

theorem map_eq_mem {α β : Type} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ a ∈ l, f a = g a
  | [], _, a, ha => by cases ha
  | x :: xs, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact map_eq_mem h.2 a ha

/-- Every listed gadget's call compiles. -/
theorem lib_compiles {comp : Circ → Option QParamPPMAST} {gs : GadgetEnv} {art : PPMGadgetEnv}
    {srcDefs cnt : DefEnv} {cS cA quiet : List String} {rows : List GRow}
    (hF : LibFactsBy comp gs art srcDefs cnt cS cA quiet rows) :
    ∀ d ∈ rows, ∃ Tg, comp (cgOf d.g d.xs) = some Tg := by
  intro d hd
  have h := map_eq_mem hF.counts d hd
  unfold countsBy countsExpected at h
  cases hc : comp (cgOf d.g d.xs) with
  | none => rw [hc] at h; cases h
  | some T => exact ⟨T, rfl⟩

/-! ## The define-table congruence, for every row at once -/

theorem cnt_find_none {cnt : DefEnv} (hc : cnt.all (fun p ↦ isCnt p.1) = true) {nm : String}
    (hn : notCnt nm = true) : cnt.find? (fun p ↦ p.1 == nm) = none := by
  rw [List.find?_eq_none]
  intro p hp hpe
  have h1 : isCnt p.1 = true := List.all_eq_true.mp hc p hp
  exact ne_of_cnt h1 hn (by simpa using! hpe)

theorem closed_bodyApps (de : DefEnv) (T : List String) : DefClosedOn de (bodyApps de ++ T) := by
  intro nm _ p hp x hx
  have hm : p ∈ de := List.mem_of_find?_eq_some hp
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hm, ?_⟩)
  rw [apK_eq]; exact hx

theorem agree_cnt {de cnt : DefEnv} (hc : cnt.all (fun p ↦ isCnt p.1) = true) {S : List String}
    (hS : S.all notCnt = true) : DefAgreeOn de (de ++ cnt) S :=
  defAgreeOn_append de cnt S fun nm hnm ↦ Or.inr (by
    rw [cnt_find_none hc (List.all_eq_true.mp hS nm hnm)]; rfl)

/-! ## The theorem -/

/-- **Every gadget row of the library meets its printed located row, conditional on its
source row.**

For a source library `gs` compiled gadget by gadget to `L` (`printedLib L = art`, the artifact's
library), the parsed source rows `src`, the artifact's parsed rows `arts` and their alignment `plan`
with `transportAll … = some arts` (P8), and the library's computed facts `hF`: for EVERY gadget
row `d` of the list `gadgetRows fs src plan arts`, at every parameter point where

* the gadget's source row holds of its elaborated source call, in the source's `define` table
  (`hsrc`, `SourceSemanticAt`),
* the call meets its admission contract (`hpre`, the precondition of `K d.g`; `hK` the library's
  contract proof) and the layout is `D ≤ ab`, `ab + Bmax ≤ mb`, `mb + Rmax ≤ ma < dim`,
* the outcome records are data (`hdata`), the context agrees with the call's environment on the
  count tables (`hc`) and holds the Clifford+T step tables (`hwL`, `hwT`), the row is read at a fuel
  at which the call instantiates (`hfuel`), and — for a row with a nonzero printed budget only — the
  call's synthesis error is at most the printed `E_g` (`hbud`),

the call's footprint is computed, and at every fuel where it fits, every located realisation `N`
with at most `V` idle locations meets the ARTIFACT'S PARSED ROW for the gadget,
`ensures … within ||Tr_anc(.)||_1 <= E_g + 2 * (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)` and the
relaxed outcomes, read in the source's `define`s followed by the count functions, with `pL`, `pT`,
`pI`, `N_I = V` bound (`LocatedRowGiven`; `NoisyRow` when the row has no `given`).  Every Toffoli
form but `.andOpen` (`hand`). -/
theorem lib_row_located_with
    (ccz : Bool) (tof : TofForm)
    {gs : GadgetEnv} {L art : PPMGadgetEnv} (hgs : GadgetsOK gs) (hlib : LibCompiledW ccz tof gs L)
    (hart : printedLib L = art)
    {srcDefs cnt : DefEnv} {cS cA quiet : List String}
    {fs : List (String × List String)} {src : List Row} {plan : List Step}
    {arts : List (String × Option Row)} {Lp : Option SExpr}
    (htr : transportAll Lp fs src plan = some arts)
    (hF : LibFactsBy (compileKW ccz tof) gs art srcDefs cnt cS cA quiet
      (gadgetRows fs src plan arts))
    {K : String → Contract} {ae : ArrEnv} {D : Nat} (hK : LibKP gs (SynthOK D ae) D ae K)
    {d : GRow} (hd : d ∈ gadgetRows fs src plan arts)
    {Bmax Rmax ab mb ma F : Nat} {env : VarEnv} {c : Ctx}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hpre : (K d.g).pre (callEnv ae env d.xs) 0)
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 (cgOf d.g d.xs) Cs →
      SourceSemanticAt (blockOf d.src) srcDefs F c dim Cs)
    (hdata : OutcomesOnData srcDefs F c D d.src.outcomes)
    (hc : AgreeOff cS cA env ae c)
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (Tg : QParamPPMAST) (hTg : compileKW ccz tof (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst art ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    (hbud : d.E.isSome = true → ∀ f Gp, inst art ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue (srcDefs ++ cnt) F c d.E)
    (hand : tof ≠ .andOpen := by decide) :
    (∃ f F' sites r, groundFit (ctPolicy ae) art f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) art f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) art f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRowGiven (blockOf d.art) (srcDefs ++ cnt) F
        (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D (pool ma mb (mb + r)) d.art.bound N := by
  -- the row is the transport of its source row
  obtain ⟨p, hp, hgp⟩ := mem_gadgetRows hd
  obtain ⟨hgu, htrans⟩ := gadgetRow_spec (transportAll_zip htr p hp) hgp
  -- the per-row checks
  have hchk := List.all_eq_true.mp hF.checks d hd
  simp only [rowChecks, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hchk
  obtain ⟨hsh, hrev, hbn, hfa, hfe, hfo, hfg, hfx, hfE, happs⟩ := hchk
  -- the define-table congruence: source table to the row table
  set S : List String := bodyApps srcDefs ++ srcApps d.src with hS
  have hSn : S.all notCnt = true := by
    rw [hS, List.all_append, hF.bodyNames, happs]; rfl
  have hag : DefAgreeOn srcDefs (srcDefs ++ cnt) S := agree_cnt hF.cntNames hSn
  have hcl : DefClosedOn srcDefs S := closed_bodyApps srcDefs _
  have hrowS : ∀ x ∈ rowAppsOf (blockOf d.src) ++ givenAppsOf (blockOf d.src).given, x ∈ S := by
    intro x hx
    refine List.mem_append_right _ ?_
    simpa [srcApps, rowApK_eq, givenApK_eq, blockOf] using! hx
  have hsrc' : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 (cgOf d.g d.xs) Cs →
      SourceSemanticAt (blockOf d.src) (srcDefs ++ cnt) F c dim Cs := fun Cs hCs ↦
    sourceSemanticAt_defEnv_congr srcDefs (srcDefs ++ cnt) S hag hcl F c _ Cs hrowS (hsrc Cs hCs)
  have hdata' : OutcomesOnData (srcDefs ++ cnt) F c D (blockOf d.src).outcomes := by
    refine (outcomesOnData_defEnv_congr srcDefs (srcDefs ++ cnt) S hag hcl F c D _ ?_).mp hdata
    intro x hx
    exact hrowS x (List.mem_append_left _ (by
      simp only [rowAppsOf, blockOf]; exact List.mem_append_right _ hx))
  -- admission, from the contract
  have hpar := map_eq_mem hF.params d hd
  obtain ⟨dd, hdd, hpar'⟩ := Option.map_eq_some_iff.mp hpar
  have hce : calleeEnv ae dd (d.xs.map GExpr.var) env = callEnv ae env d.xs := by
    simp only [calleeEnv, callEnv, hpar']
  have hadm : ∀ R, dict (cgOf d.g d.xs) = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae ((K d.g).rank (callEnv ae env d.xs) + 1))
        (SynthOK D ae) D ae env 0 R := by
    intro R hR
    rw [dict_cgOf, Option.some.injEq] at hR
    subst hR
    refine ⟨callKP_admit hK _ d.g _ .idM env 0 ⟨dd, hdd, hrev, by simp [hpar'], ?_, ?_⟩, trivial⟩
    · rw [hce]; omega
    · exact Or.inl ⟨rfl, by rw [hce]; exact hpre⟩
  -- the printed counts
  have hcnt := map_eq_mem hF.counts d hd
  simp only [countsBy, countsExpected, hTg, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hcnt
  obtain ⟨cL, cT, cp⟩ := hcnt
  cases hrL : renderLin .L (printed Tg) with
  | error e => rw [hrL] at cL; cases cL
  | ok lL =>
  cases hrT : renderLin .T (printed Tg) with
  | error e => rw [hrT] at cT; cases cT
  | ok lT =>
  rw [hrL] at cL; rw [hrT] at cT
  simp only [Except.map, Except.ok.injEq] at cL cT
  have hTL : TableOK .L (printedLib L) (srcDefs ++ cnt) cS cA := by
    rw [hart]; exact tableOK_of hF.tableL
  have hTT : TableOK .T (printedLib L) (srcDefs ++ cnt) cS cA := by
    rw [hart]; exact tableOK_of hF.tableT
  -- the synthesis budget
  have hbud' : ∀ f Gp, inst (printedLib L) ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue (srcDefs ++ cnt) F c d.E := by
    intro f Gp hGp
    rw [hart] at hGp
    cases hE : d.E with
    | some e =>
      have := hbud (by rw [hE]; rfl) f Gp hGp
      rwa [hE] at this
    | none =>
      have hmem : d ∈ quietRows (gadgetRows fs src plan arts) :=
        List.mem_filter.mpr ⟨hd, by simp [hE]⟩
      have hq := map_eq_mem hF.zeroBudget d hmem
      simp only [requestBy, hTg, Option.map_some, Option.some.injEq] at hq
      have := budget_of_reqOf (ctEps ae) hF.quietLib ctDepthEps
        (fun q e he ↦ ctEps_le_depth ae q e he) hGp hq
      simpa [ReqE.eval, boundValue] using! this
  -- freshness
  have hfE' : FreshOff locNames ((d.E.map SExpr.varsOf).getD []) := by
    have e : d.E.map svK = d.E.map SExpr.varsOf := by
      cases d.E with
      | none => rfl
      | some x => simp [svK_eq]
    rw [← e]; exact freshOff_of hfE
  have hfg' : FreshOff locNames (givenVarsOf (blockOf d.src).given) := by
    show FreshOff locNames (givenVarsOf d.src.given)
    rw [← givenVarsK_eq]; exact freshOff_of hfg
  -- the transported row
  have hrow : transportRow (Row.ofBlock (blockOf d.src) none) d.g d.E
      (some (gadgetLterm d.g d.xs)) = some d.art := by
    rw [ofBlock_blockOf d.src hbn, hgu]; exact htrans
  have hfuel' : ∃ f₀ G₀, inst (printedLib L) ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F := by
    rw [hart]; exact hfuel
  have H := gadget_row_located_given_with ccz tof hgs hlib hTg hsh hD hA hR hM _ hadm hsrc' hdata'
    (defEnvFresh_ofK hF.defsFresh) (stateFresh_ofK hfa) (stateFresh_ofK hfe)
    (outcomesFresh_ofK hfo) hfg' hTL hTT hrL hrT cp hc hwL hwT hfuel' hrow cL cT
    (freshOff_of hfx) hfE' hbud' (blockOf d.art) rfl rfl rfl rfl hand
  rw [hart] at H
  exact H

/-- `lib_row_located_with` without the window rules (`S-CCZ`, `S-CCX` off). -/
theorem lib_row_located
    {gs : GadgetEnv} {L art : PPMGadgetEnv} (hgs : GadgetsOK gs) (hlib : LibCompiled gs L)
    (hart : printedLib L = art)
    {srcDefs cnt : DefEnv} {cS cA quiet : List String}
    {fs : List (String × List String)} {src : List Row} {plan : List Step}
    {arts : List (String × Option Row)} {Lp : Option SExpr}
    (htr : transportAll Lp fs src plan = some arts)
    (hF : LibFacts gs art srcDefs cnt cS cA quiet (gadgetRows fs src plan arts))
    {K : String → Contract} {ae : ArrEnv} {D : Nat} (hK : LibKP gs (SynthOK D ae) D ae K)
    {d : GRow} (hd : d ∈ gadgetRows fs src plan arts)
    {Bmax Rmax ab mb ma F : Nat} {env : VarEnv} {c : Ctx}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hpre : (K d.g).pre (callEnv ae env d.xs) 0)
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 (cgOf d.g d.xs) Cs →
      SourceSemanticAt (blockOf d.src) srcDefs F c dim Cs)
    (hdata : OutcomesOnData srcDefs F c D d.src.outcomes)
    (hc : AgreeOff cS cA env ae c)
    (hwL : ∀ k, (ctDepthL k : ℝ) ≤ (c.lookupArr "synthBits" k).re)
    (hwT : ∀ k, (ctDepthT k : ℝ) ≤ (c.lookupArr "tSynth" k).re)
    (Tg : QParamPPMAST) (hTg : compileK (cgOf d.g d.xs) = some Tg)
    (hfuel : ∃ f₀ G₀, inst art ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    (hbud : d.E.isSome = true → ∀ f Gp, inst art ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue (srcDefs ++ cnt) F c d.E) :
    (∃ f F' sites r, groundFit (ctPolicy ae) art f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) art f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) art f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRowGiven (blockOf d.art) (srcDefs ++ cnt) F
        (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D (pool ma mb (mb + r)) d.art.bound N :=
  lib_row_located_with false .off hgs ((libCompiledW_false gs L).2 hlib) hart htr
    (by rw [compileKW_false_eq]; exact hF) hK hd hD hA hR hM hpre hsrc hdata hc hwL hwT Tg
    ((compileKW_false _).trans hTg) hfuel hbud

/-! ## Corollaries for the paper instances -/

theorem libKP_of_libK {gs : GadgetEnv} {admS : Circ → VarEnv → Nat → Prop} {D : Nat} {ae : ArrEnv}
    {K : String → Contract} (h : LibK gs admS D ae K) : LibKP gs admS D ae K :=
  fun g d hd R hR env off hpre ↦
    AdmitL.mono (fun _ _ _ _ _ hc ↦ CallKP.of_callK hc) env off R (h g d hd R hR env off hpre)

/-- A listed artifact row has its source row's `given` clause. -/
theorem gadgetRow_given {comp : Circ → Option QParamPPMAST} {gs : GadgetEnv}
    {art : PPMGadgetEnv} {srcDefs cnt : DefEnv}
    {cS cA quiet : List String} {fs : List (String × List String)} {src : List Row}
    {plan : List Step} {arts : List (String × Option Row)} {Lp : Option SExpr}
    (htr : transportAll Lp fs src plan = some arts)
    (hF : LibFactsBy comp gs art srcDefs cnt cS cA quiet (gadgetRows fs src plan arts))
    {d : GRow} (hd : d ∈ gadgetRows fs src plan arts) : d.art.given = d.src.given := by
  obtain ⟨p, hp, hgp⟩ := mem_gadgetRows hd
  obtain ⟨-, htrans⟩ := gadgetRow_spec (transportAll_zip htr p hp) hgp
  have hchk := List.all_eq_true.mp hF.checks d hd
  simp only [rowChecks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hchk
  have := transportRow_given (src := blockOf d.src)
    (by rw [ofBlock_blockOf d.src hchk.2.2.1]; exact htrans)
  exact this

/-- No listed row is record-conditioned when the list of such rows is empty. -/
theorem given_none_of {rows : List GRow}
    (h : (rows.filter (·.src.given.isSome)).map (·.g) = []) {d : GRow} (hd : d ∈ rows) :
    d.src.given = none := by
  have h2 := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) d hd
  simpa using! h2

#verify_clean gadgetRow_spec
#verify_clean gadgetRow_given
#verify_clean lib_compiles
#verify_clean lib_row_located

end FormalRV.Descent.Passes.LibRows
