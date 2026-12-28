import FormalRV.QParamSpec.GenvCongr
import FormalRV.Descent.Passes.SpecTransport
import FormalRV.Descent.Passes.Noise.NoisyCongr

/-!
# The located row's clauses under a larger definition table

A printed gadget row reads its count functions `NL_g`, `NT_g` from the noise block, so it is read in
a definition table holding the artifact's `define`s and the count functions.  The source row was
proved in the `define` table alone.  `DefEnvCongr`/`GenvCongr`/`DefEnvHoldsCongr` move expressions,
propositions, kets and `Block` between two tables that agree on the names a row can reach; this
module adds what `SemanticAt` and `OutcomesOnData` also read: record equations (`cregHolds`), state
assertions, outcome bounds (band reads and events) and the outcome records' extent.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Descent.Passes.DefCongrExt

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare
open FormalRV.Descent.Passes

variable {dim : Nat}

/-! ## What the clauses call -/

def cregAppsOf (cs : List (Band × SExpr)) : List String :=
  cs.flatMap (fun p ↦ Band.appsOf p.1 ++ SExpr.appsOf p.2)

def stateAppsOf : Option Assertion → List String
  | none => []
  | some a => Assertion.appsOf a ++ cregAppsOf a.creg

def bandsAppsOf (bs : List (SExpr × SExpr)) : List String :=
  bs.flatMap (fun b ↦ SExpr.appsOf b.1 ++ SExpr.appsOf b.2)

def outcomesAppsOf : Outcomes → List String
  | .none => []
  | .prCmp band val _ bound => Band.appsOf band ++ SExpr.appsOf val ++ SExpr.appsOf bound
  | .prPred pr _ bound => SProp'.appsOf pr ++ bandsAppsOf pr.cBands ++ SExpr.appsOf bound
  | .and l r => outcomesAppsOf l ++ outcomesAppsOf r

/-- Every name a row's state assertions and outcomes call. -/
def rowAppsOf (b : SpecBlock) : List String :=
  stateAppsOf b.assumes ++ stateAppsOf b.ensures ++ outcomesAppsOf b.outcomes

/-! ## The congruences -/

variable (de1 de2 : DefEnv) (S : List String) (hag : DefAgreeOn de1 de2 S)
  (hcl : DefClosedOn de1 S)

include hag hcl in
theorem cregHolds_defEnv_congr (fuel : Nat) (c : Ctx) (ρ : DensityMat dim)
    (cs : List (Band × SExpr)) (hcs : ∀ x ∈ cregAppsOf cs, x ∈ S) :
    cregHolds de1 fuel c dim ρ cs ↔ cregHolds de2 fuel c dim ρ cs := by
  unfold cregHolds
  refine forall_congr' (fun p ↦ imp_congr_right (fun hp ↦ ?_))
  have hv : ∀ x ∈ Band.appsOf p.1 ++ SExpr.appsOf p.2, x ∈ S :=
    fun x hx ↦ hcs x (List.mem_flatMap.mpr ⟨p, hp, hx⟩)
  rw [band_wires_defEnv_congr de1 de2 S hag hcl fuel c p.1 (memL hv),
    evalF_defEnv_congr de1 de2 S hag hcl fuel p.2 (memR hv) c]

include hag hcl in
theorem stateAssertionHolds_defEnv_congr (fuel : Nat) (c : Ctx) (a : Option Assertion)
    (ha : ∀ x ∈ stateAppsOf a, x ∈ S) (ρ : DensityMat dim) :
    StateAssertionHolds de1 fuel c dim a ρ ↔ StateAssertionHolds de2 fuel c dim a ρ := by
  cases a with
  | none => simp [StateAssertionHolds]
  | some post =>
    simp only [stateAppsOf] at ha
    simp only [StateAssertionHolds]
    refine and_congr ?_ (cregHolds_defEnv_congr de1 de2 S hag hcl fuel c ρ post.creg (memR ha))
    exact CxGenvCongr.assertionHolds_defEnv_congr de1 de2 S hag hcl fuel dim c (some post)
      (by simpa using memL ha) ρ

include hag hcl in
theorem eventWidth_defEnv_congr (fuel : Nat) (c : Ctx) (pr : SProp')
    (hp : ∀ x ∈ bandsAppsOf pr.cBands, x ∈ S) :
    eventWidth de1 fuel c pr = eventWidth de2 fuel c pr := by
  unfold eventWidth
  congr 1
  refine List.map_congr_left (fun b hb ↦ ?_)
  have hv : ∀ x ∈ SExpr.appsOf b.2, x ∈ S := fun x hx ↦
    hp x (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ hx⟩)
  rw [evalF_defEnv_congr de1 de2 S hag hcl fuel b.2 hv c]

include hag hcl in
theorem eventProb_defEnv_congr (fuel : Nat) (c : Ctx) (pr : SProp')
    (hp : ∀ x ∈ SProp'.appsOf pr ++ bandsAppsOf pr.cBands, x ∈ S) (ρ : DensityMat dim) :
    eventProb de1 fuel c dim ρ pr = eventProb de2 fuel c dim ρ pr := by
  unfold eventProb eventProbAtWidth
  rw [eventWidth_defEnv_congr de1 de2 S hag hcl fuel c pr (memR hp)]
  congr 1
  refine List.map_congr_left (fun v _ ↦ ?_)
  have hh := holds_defEnv_congr de1 de2 S hag hcl fuel pr (memL hp)
    { c with regs := fun k ↦ Nat.testBit v k }
  by_cases hq : SProp'.holds de1 fuel { c with regs := fun k ↦ Nat.testBit v k } pr
  · rw [ite_eq_left hq, ite_eq_left (hh.mp hq)]
  · rw [ite_eq_right hq, ite_eq_right (fun h2 ↦ hq (hh.mpr h2))]

include hag hcl in
theorem outcomesHolds_defEnv_congr (fuel : Nat) (c : Ctx) (ρ : DensityMat dim) :
    ∀ o : Outcomes, (∀ x ∈ outcomesAppsOf o, x ∈ S) →
      (outcomesHolds de1 fuel c dim ρ o ↔ outcomesHolds de2 fuel c dim ρ o)
  | .none, _ => Iff.rfl
  | .prCmp band val op bound, ho => by
      simp only [outcomesAppsOf] at ho
      simp only [outcomesHolds, band_wires_defEnv_congr de1 de2 S hag hcl fuel c band
        (memL (memL ho)), evalF_defEnv_congr de1 de2 S hag hcl fuel val (memR (memL ho)) c,
        evalF_defEnv_congr de1 de2 S hag hcl fuel bound (memR ho) c]
  | .prPred pr op bound, ho => by
      simp only [outcomesAppsOf] at ho
      simp only [outcomesHolds, eventProb_defEnv_congr de1 de2 S hag hcl fuel c pr (memL ho) ρ,
        evalF_defEnv_congr de1 de2 S hag hcl fuel bound (memR ho) c]
  | .and l r, ho => by
      simp only [outcomesAppsOf] at ho
      simp only [outcomesHolds, outcomesHolds_defEnv_congr fuel c ρ l (memL ho),
        outcomesHolds_defEnv_congr fuel c ρ r (memR ho)]

include hag hcl in
theorem outcomesOnData_defEnv_congr (fuel : Nat) (c : Ctx) (D : Nat) :
    ∀ o : Outcomes, (∀ x ∈ outcomesAppsOf o, x ∈ S) →
      (OutcomesOnData de1 fuel c D o ↔ OutcomesOnData de2 fuel c D o)
  | .none, _ => Iff.rfl
  | .prCmp band val op bound, ho => by
      simp only [outcomesAppsOf] at ho
      simp only [OutcomesOnData, band_wires_defEnv_congr de1 de2 S hag hcl fuel c band
        (memL (memL ho))]
  | .prPred pr op bound, ho => by
      simp only [outcomesAppsOf] at ho
      simp only [OutcomesOnData, eventWidth_defEnv_congr de1 de2 S hag hcl fuel c pr
        (memR (memL ho))]
  | .and l r, ho => by
      simp only [outcomesAppsOf] at ho
      simp only [OutcomesOnData, outcomesOnData_defEnv_congr fuel c D l (memL ho),
        outcomesOnData_defEnv_congr fuel c D r (memR ho)]

include hag hcl in
/-- **A source row's semantic contract moves to a larger table** that agrees on the names
the row reaches. -/
theorem semanticAt_defEnv_congr (fuel : Nat) (c : Ctx) (b : SpecBlock) (C : BaseCom dim)
    (hb : ∀ x ∈ rowAppsOf b, x ∈ S) :
    SemanticAt b de1 fuel c dim C → SemanticAt b de2 fuel c dim C := by
  simp only [rowAppsOf] at hb
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun ρ hρ ↦ ?_⟩
  have ha := stateAssertionHolds_defEnv_congr (dim := dim) de1 de2 S hag hcl fuel c b.assumes
    (memL (memL hb))
  have he := stateAssertionHolds_defEnv_congr (dim := dim) de1 de2 S hag hcl fuel c b.ensures
    (memR (memL hb))
  obtain ⟨hv, hpost⟩ := h3 ρ ⟨hρ.1, (ha ρ).mpr hρ.2⟩
  exact ⟨hv, (he _).mp hpost.1,
    (outcomesHolds_defEnv_congr de1 de2 S hag hcl fuel c _ b.outcomes (memR hb)).mp hpost.2⟩

/-! ## The tables of an artifact: `define`s, then the count functions -/

/-- `DefAgreeOn de (de ++ ex) S` holds when every name of `S` the first table does not define, the
second does not define either. -/
theorem defAgreeOn_append (de ex : DefEnv) (S : List String)
    (h : ∀ nm ∈ S, (de.find? (fun p ↦ p.1 == nm)).isSome ∨
      (ex.find? (fun p ↦ p.1 == nm)).isNone) :
    DefAgreeOn de (de ++ ex) S := by
  intro nm hnm
  rw [List.find?_append]
  cases hd : de.find? (fun p ↦ p.1 == nm) with
  | some d => rfl
  | none =>
    rcases h nm hnm with h1 | h1
    · simp [hd] at h1
    · simp only [Option.isNone_iff_eq_none] at h1
      simp [h1]

/-- `defAgreeOn_append`'s side condition, computed. -/
def agreeAppendB (de ex : DefEnv) (S : List String) : Bool :=
  S.all fun nm ↦ (de.find? (fun p ↦ p.1 == nm)).isSome || (ex.find? (fun p ↦ p.1 == nm)).isNone

theorem defAgreeOn_append_of (de ex : DefEnv) (S : List String) (h : agreeAppendB de ex S = true) :
    DefAgreeOn de (de ++ ex) S := by
  refine defAgreeOn_append de ex S (fun nm hnm ↦ ?_)
  have := List.all_eq_true.mp h nm hnm
  simpa using this

/-- `DefClosedOn`, computed. -/
def closedB (de : DefEnv) (S : List String) : Bool :=
  S.all fun nm ↦ match de.find? (fun p ↦ p.1 == nm) with
    | none => true
    | some d => (SExpr.appsOf d.2.body).all (fun x ↦ S.contains x)

theorem defClosedOn_of (de : DefEnv) (S : List String) (h : closedB de S = true) :
    DefClosedOn de S := by
  intro nm hnm d hd x hx
  have h1 := List.all_eq_true.mp h nm hnm
  simp only [hd] at h1
  have h2 := List.all_eq_true.mp h1 x hx
  simpa using h2

/-- "every name of a list is in `S`", computed. -/
def withinB (S xs : List String) : Bool := xs.all (fun x ↦ S.contains x)

theorem within_of {S xs : List String} (h : withinB S xs = true) : ∀ x ∈ xs, x ∈ S := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-! ## The called names, by a recursion the kernel evaluates

`SExpr.appsOf` recurses through `List.map`, which compiles by well-founded recursion, and the
kernel does not unfold it (as `NoisyCongr.svK` explains for `varsOf`).  `apK` is the same function
by mutual structural recursion, so closure and scope checks reduce by `rfl`. -/

mutual
def apK : SExpr → List String
  | .var _ => []
  | .lit _ => []
  | .neg a => apK a
  | .sqrt a => apK a
  | .log2 a => apK a
  | .exp a => apK a
  | .sin a => apK a
  | .cos a => apK a
  | .isqrt a => apK a
  | .ilog2 a => apK a
  | .floorE a => apK a
  | .add a b => apK a ++ apK b
  | .sub a b => apK a ++ apK b
  | .mul a b => apK a ++ apK b
  | .div a b => apK a ++ apK b
  | .fdiv a b => apK a ++ apK b
  | .mod a b => apK a ++ apK b
  | .pow a b => apK a ++ apK b
  | .shr a b => apK a ++ apK b
  | .max a b => apK a ++ apK b
  | .min a b => apK a ++ apK b
  | .xor a b => apK a ++ apK b
  | .omega a b => apK a ++ apK b
  | .sum _ bd bo => apK bd ++ apK bo
  | .prod _ bd bo => apK bd ++ apK bo
  | .pi => []
  | .iota => []
  | .idx _ i => apK i
  | .amp _ i => apK i
  | .app nm as => nm :: apKL as
  | .appFun nm as x => nm :: (apKL as ++ apK x)
  | .bandRead _ lo hi st => apK lo ++ apK hi ++ apK st
  | .iteCmp _ l r a b => apK l ++ apK r ++ apK a ++ apK b
def apKL : List SExpr → List String
  | [] => []
  | a :: as => apK a ++ apKL as
end

theorem apK_eq (e : SExpr) : apK e = SExpr.appsOf e := by
  induction e using SExpr.rec
    (motive_2 := fun as ↦ apKL as = (as.map SExpr.appsOf).flatten) with
  | nil => rfl
  | cons a as iha ihas => simp [apKL, iha, ihas]
  | _ => simp_all [apK, SExpr.appsOf]

def bandApK : Band → List String
  | .range _ lo hi => apK lo ++ apK hi
  | .strided _ lo hi s => apK lo ++ (apK hi ++ apK s)
  | .one _ e => apK e
  | .mapped _ _ n p => apK n ++ apK p

theorem bandApK_eq (b : Band) : bandApK b = Band.appsOf b := by
  cases b <;> simp [bandApK, Band.appsOf, apK_eq]

def writerApK : Writer → List String
  | .ketE e b => apK e ++ bandApK b
  | .ketConst _ b => bandApK b
  | .ketPlus b => bandApK b
  | .ketMinus b => bandApK b
  | .tensor l r => writerApK l ++ writerApK r

theorem writerApK_eq (w : Writer) : writerApK w = Writer.appsOf w := by
  induction w with
  | tensor l r ihl ihr => simp [writerApK, Writer.appsOf, ihl, ihr]
  | _ => simp [writerApK, Writer.appsOf, apK_eq, bandApK_eq]

def ketApK : Ket → List String
  | .w x => writerApK x
  | .smul e k => apK e ++ ketApK k
  | .sum _ bd k => apK bd ++ ketApK k
  | .tensorIx _ bd k => apK bd ++ ketApK k
  | .add l r => ketApK l ++ ketApK r
  | .ampAt _ i => apK i

theorem ketApK_eq (k : Ket) : ketApK k = Ket.appsOf k := by
  induction k with
  | smul e k ih => simp [ketApK, Ket.appsOf, apK_eq, ih]
  | sum v bd k ih => simp [ketApK, Ket.appsOf, apK_eq, ih]
  | tensorIx v bd k ih => simp [ketApK, Ket.appsOf, apK_eq, ih]
  | add l r ihl ihr => simp [ketApK, Ket.appsOf, ihl, ihr]
  | _ => simp [ketApK, Ket.appsOf, apK_eq, writerApK_eq]

def spApK : SProp' → List String
  | .tt => []
  | .ff => []
  | .cmp _ a b => apK a ++ apK b
  | .not p => spApK p
  | .and p q => spApK p ++ spApK q
  | .or p q => spApK p ++ spApK q
  | .imp p q => spApK p ++ spApK q
  | .iff p q => spApK p ++ spApK q
  | .allLt _ b p => apK b ++ spApK p
  | .exLt _ b p => apK b ++ spApK p
  | .allAmp _ p => spApK p

theorem spApK_eq (p : SProp') : spApK p = SProp'.appsOf p := by
  induction p with
  | not p ih => simp [spApK, SProp'.appsOf, ih]
  | and p q ihp ihq => simp [spApK, SProp'.appsOf, ihp, ihq]
  | or p q ihp ihq => simp [spApK, SProp'.appsOf, ihp, ihq]
  | imp p q ihp ihq => simp [spApK, SProp'.appsOf, ihp, ihq]
  | iff p q ihp ihq => simp [spApK, SProp'.appsOf, ihp, ihq]
  | allLt v b p ih => simp [spApK, SProp'.appsOf, apK_eq, ih]
  | exLt v b p ih => simp [spApK, SProp'.appsOf, apK_eq, ih]
  | allAmp v p ih => simp [spApK, SProp'.appsOf, ih]
  | _ => simp [spApK, SProp'.appsOf, apK_eq]

def cregApK (cs : List (Band × SExpr)) : List String :=
  cs.flatMap (fun p ↦ bandApK p.1 ++ apK p.2)

def stateApK : Option Assertion → List String
  | none => []
  | some a => ketApK a.ket ++ cregApK a.creg

def bandsApK (bs : List (SExpr × SExpr)) : List String :=
  bs.flatMap (fun b ↦ apK b.1 ++ apK b.2)

def outcomesApK : Outcomes → List String
  | .none => []
  | .prCmp band val _ bound => bandApK band ++ apK val ++ apK bound
  | .prPred pr _ bound => spApK pr ++ bandsApK (spcbK pr) ++ apK bound
  | .and l r => outcomesApK l ++ outcomesApK r

def rowApK (b : SpecBlock) : List String :=
  stateApK b.assumes ++ stateApK b.ensures ++ outcomesApK b.outcomes

theorem stateApK_eq (a : Option Assertion) : stateApK a = stateAppsOf a := by
  cases a with
  | none => rfl
  | some a => simp [stateApK, stateAppsOf, Assertion.appsOf, ketApK_eq, cregApK, cregAppsOf,
      bandApK_eq, apK_eq]

theorem outcomesApK_eq (o : Outcomes) : outcomesApK o = outcomesAppsOf o := by
  induction o with
  | and l r ihl ihr => simp [outcomesApK, outcomesAppsOf, ihl, ihr]
  | _ => simp [outcomesApK, outcomesAppsOf, bandApK_eq, apK_eq, spApK_eq, spcbK_eq, bandsApK,
      bandsAppsOf]

theorem rowApK_eq (b : SpecBlock) : rowApK b = rowAppsOf b := by
  simp [rowApK, rowAppsOf, stateApK_eq, outcomesApK_eq]

def bindersApK : List (String × Option SExpr) → List String
  | [] => []
  | (_, some bd) :: bs => apK bd ++ bindersApK bs
  | (_, none) :: bs => bindersApK bs

theorem bindersApK_eq : ∀ bs, bindersApK bs = bindersAppsOf bs
  | [] => rfl
  | (_, some bd) :: bs => by simp [bindersApK, bindersAppsOf, apK_eq, bindersApK_eq bs]
  | (_, none) :: bs => by simp [bindersApK, bindersAppsOf, bindersApK_eq bs]

/-- `DefClosedOn`, computed by the kernel. -/
def closedK (de : DefEnv) (S : List String) : Bool :=
  S.all fun nm ↦ match de.find? (fun p ↦ p.1 == nm) with
    | none => true
    | some d => (apK d.2.body).all (fun x ↦ S.contains x)

theorem defClosedOn_ofK (de : DefEnv) (S : List String) (h : closedK de S = true) :
    DefClosedOn de S := by
  intro nm hnm d hd x hx
  have h1 := List.all_eq_true.mp h nm hnm
  simp only [hd] at h1
  rw [← apK_eq] at hx
  have h2 := List.all_eq_true.mp h1 x hx
  simpa using h2

#verify_clean apK_eq
#verify_clean rowApK_eq
#verify_clean defClosedOn_ofK
#verify_clean stateAssertionHolds_defEnv_congr
#verify_clean outcomesHolds_defEnv_congr
#verify_clean outcomesOnData_defEnv_congr
#verify_clean semanticAt_defEnv_congr
#verify_clean defAgreeOn_append_of
#verify_clean defClosedOn_of

end FormalRV.Descent.Passes.DefCongrExt
