import FormalRV.Descent.Passes.Noise.NoisySpec
import FormalRV.QParamSpec.QParam.QParamCtxCongr

/-!
# A row read with the noise rates in its context

A row printed for the noisy machine names the rates `pL`, `pT`; its context binds them on top of
the context the pass chain's row is read in.  Its other clauses do not read them, so they mean the
same in both contexts: the state assertions (`stateAssertionHolds_congr`) and the outcome bounds
(`outcomesHolds_congr`), under the existing freshness discipline (`FreshOff`, `DefEnvFresh`).
`noisyRow_ext` is `noisyRow_of` across that change of context.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.Hoare
open scoped ComplexOrder

variable {dim : Nat}

/-! ## What the clauses read -/

/-- The names a record equation list reads. -/
def cregVarsOf (cs : List (Band × SExpr)) : List String :=
  cs.flatMap (fun p ↦ p.1.varsOf ++ p.2.varsOf)

/-- The names a state assertion reads: its ket and its record equations. -/
def stateVarsOf : Option Assertion → List String
  | none => []
  | some a => a.varsOf ++ cregVarsOf a.creg

/-- The names an outcome clause reads, including its event bands' extents. -/
def outcomesVarsOf : Outcomes → List String
  | .none => []
  | .prCmp band val _ bound => band.varsOf ++ val.varsOf ++ bound.varsOf
  | .prPred pr _ bound =>
      pr.varsOf ++ pr.cBands.flatMap (fun b ↦ b.1.varsOf ++ b.2.varsOf) ++ bound.varsOf
  | .and l r => outcomesVarsOf l ++ outcomesVarsOf r

/-- `FreshOff`, computed. -/
def freshB (S vs : List String) : Bool := S.all (fun s ↦ !vs.contains s)

theorem freshOff_of {S vs : List String} (h : freshB S vs = true) : FreshOff S vs := by
  intro s hs hm
  have := List.all_eq_true.mp h s hs
  have hc : vs.contains s = true := List.contains_iff_mem.mpr hm
  rw [hc] at this
  exact absurd this (by decide)

/-- `DefEnvFresh`, computed. -/
def defsFreshB (de : DefEnv) (S : List String) : Bool := de.all (fun p ↦ freshB S p.2.body.varsOf)

theorem defEnvFresh_of {de : DefEnv} {S : List String} (h : defsFreshB de S = true) :
    DefEnvFresh de S :=
  fun p hp ↦ freshOff_of (List.all_eq_true.mp h p hp)

/-! ## The names, by a recursion the kernel evaluates

`SExpr.varsOf` recurses through `List.map` on a call's arguments, which compiles by well-founded
recursion, and the kernel does not unfold it.  `svK` is the same function by mutual structural
recursion (as `SpecSyntaxEquality.exprBeq` is), so a freshness check reduces by `rfl`. -/

mutual
def svK : SExpr → List String
  | .var s => [s]
  | .lit _ => []
  | .neg a => svK a
  | .sqrt a => svK a
  | .log2 a => svK a
  | .exp a => svK a
  | .sin a => svK a
  | .cos a => svK a
  | .isqrt a => svK a
  | .ilog2 a => svK a
  | .floorE a => svK a
  | .add a b => svK a ++ svK b
  | .sub a b => svK a ++ svK b
  | .mul a b => svK a ++ svK b
  | .div a b => svK a ++ svK b
  | .fdiv a b => svK a ++ svK b
  | .mod a b => svK a ++ svK b
  | .pow a b => svK a ++ svK b
  | .shr a b => svK a ++ svK b
  | .max a b => svK a ++ svK b
  | .min a b => svK a ++ svK b
  | .xor a b => svK a ++ svK b
  | .omega a b => svK a ++ svK b
  | .sum v bd bo => v :: (svK bd ++ svK bo)
  | .prod v bd bo => v :: (svK bd ++ svK bo)
  | .pi => []
  | .iota => []
  | .idx _ i => svK i
  | .amp _ i => svK i
  | .app _ as => svKL as
  | .appFun _ as x => svKL as ++ svK x
  | .bandRead _ lo hi st => svK lo ++ svK hi ++ svK st
  | .iteCmp _ l r a b => svK l ++ svK r ++ svK a ++ svK b
def svKL : List SExpr → List String
  | [] => []
  | a :: as => svK a ++ svKL as
end

theorem svK_eq (e : SExpr) : svK e = e.varsOf := by
  induction e using SExpr.rec
    (motive_2 := fun as ↦ svKL as = (as.map SExpr.varsOf).flatten) with
  | nil => rfl
  | cons a as iha ihas => simp [svKL, iha, ihas]
  | _ => simp_all [svK, SExpr.varsOf]

def bandK : Band → List String
  | .range _ lo hi => svK lo ++ svK hi
  | .strided _ lo hi s => svK lo ++ svK hi ++ svK s
  | .one _ e => svK e
  | .mapped _ v n p => v :: (svK n ++ svK p)

theorem bandK_eq (b : Band) : bandK b = b.varsOf := by
  cases b <;> simp [bandK, Band.varsOf, svK_eq]

def writerK : Writer → List String
  | .ketE e b => svK e ++ bandK b
  | .ketConst _ b => bandK b
  | .ketPlus b => bandK b
  | .ketMinus b => bandK b
  | .tensor l r => writerK l ++ writerK r

theorem writerK_eq (w : Writer) : writerK w = w.varsOf := by
  induction w with
  | tensor l r ihl ihr => simp [writerK, Writer.varsOf, ihl, ihr]
  | _ => simp [writerK, Writer.varsOf, svK_eq, bandK_eq]

def ketK : Ket → List String
  | .w x => writerK x
  | .smul e k => svK e ++ ketK k
  | .sum v bd k => v :: (svK bd ++ ketK k)
  | .tensorIx v bd k => v :: (svK bd ++ ketK k)
  | .add l r => ketK l ++ ketK r
  | .ampAt _ i => svK i

theorem ketK_eq (k : Ket) : ketK k = k.varsOf := by
  induction k with
  | w x => simp [ketK, Ket.varsOf, writerK_eq]
  | smul e k ih => simp [ketK, Ket.varsOf, svK_eq, ih]
  | sum v bd k ih => simp [ketK, Ket.varsOf, svK_eq, ih]
  | tensorIx v bd k ih => simp [ketK, Ket.varsOf, svK_eq, ih]
  | add l r ihl ihr => simp [ketK, Ket.varsOf, ihl, ihr]
  | ampAt n i => simp [ketK, Ket.varsOf, svK_eq]

def spK : SProp' → List String
  | .tt => []
  | .ff => []
  | .cmp _ l r => svK l ++ svK r
  | .not p => spK p
  | .and l r => spK l ++ spK r
  | .or l r => spK l ++ spK r
  | .imp l r => spK l ++ spK r
  | .iff l r => spK l ++ spK r
  | .allLt v bd bo => v :: (svK bd ++ spK bo)
  | .exLt v bd bo => v :: (svK bd ++ spK bo)
  | .allAmp a bo => a :: spK bo

theorem spK_eq (p : SProp') : spK p = p.varsOf := by
  induction p with
  | not p ih => simp [spK, SProp'.varsOf, ih]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
      simp [spK, SProp'.varsOf, ihl, ihr]
  | allLt v bd bo ih | exLt v bd bo ih => simp [spK, SProp'.varsOf, svK_eq, ih]
  | allAmp a bo ih => simp [spK, SProp'.varsOf, ih]
  | _ => simp [spK, SProp'.varsOf, svK_eq]

def stateVarsK : Option Assertion → List String
  | none => []
  | some a => ketK a.ket ++ a.creg.flatMap (fun p ↦ bandK p.1 ++ svK p.2)

theorem stateVarsK_eq (a : Option Assertion) : stateVarsK a = stateVarsOf a := by
  cases a with
  | none => rfl
  | some a => simp [stateVarsK, stateVarsOf, Assertion.varsOf, cregVarsOf, ketK_eq, bandK_eq,
      svK_eq]

mutual
def cbK : SExpr → List (SExpr × SExpr)
  | .bandRead sp lo hi _ => if sp == .c then [(lo, hi)] else []
  | .neg a => cbK a
  | .sqrt a => cbK a
  | .log2 a => cbK a
  | .exp a => cbK a
  | .sin a => cbK a
  | .cos a => cbK a
  | .isqrt a => cbK a
  | .ilog2 a => cbK a
  | .floorE a => cbK a
  | .add a b => cbK a ++ cbK b
  | .sub a b => cbK a ++ cbK b
  | .mul a b => cbK a ++ cbK b
  | .div a b => cbK a ++ cbK b
  | .fdiv a b => cbK a ++ cbK b
  | .mod a b => cbK a ++ cbK b
  | .pow a b => cbK a ++ cbK b
  | .shr a b => cbK a ++ cbK b
  | .max a b => cbK a ++ cbK b
  | .min a b => cbK a ++ cbK b
  | .xor a b => cbK a ++ cbK b
  | .sum _ b bd => cbK b ++ cbK bd
  | .prod _ b bd => cbK b ++ cbK bd
  | .amp _ a => cbK a
  | .idx _ a => cbK a
  | .app _ as => cbKL as
  | .appFun _ as x => cbKL as ++ cbK x
  | .iteCmp _ a b t e => cbK a ++ cbK b ++ cbK t ++ cbK e
  | .var _ => []
  | .lit _ => []
  | .omega _ _ => []
  | .pi => []
  | .iota => []
def cbKL : List SExpr → List (SExpr × SExpr)
  | [] => []
  | a :: as => cbK a ++ cbKL as
end

theorem cbK_eq (e : SExpr) : cbK e = e.cBands := by
  induction e using SExpr.rec
    (motive_2 := fun as ↦ cbKL as = (as.map SExpr.cBands).flatten) with
  | nil => rfl
  | cons a as iha ihas => simp [cbKL, iha, ihas]
  | _ => simp_all [cbK, SExpr.cBands]

def spcbK : SProp' → List (SExpr × SExpr)
  | .cmp _ a b => cbK a ++ cbK b
  | .not p => spcbK p
  | .and p q => spcbK p ++ spcbK q
  | .or p q => spcbK p ++ spcbK q
  | .imp p q => spcbK p ++ spcbK q
  | .iff p q => spcbK p ++ spcbK q
  | .allLt _ b p => cbK b ++ spcbK p
  | .exLt _ b p => cbK b ++ spcbK p
  | .allAmp _ p => spcbK p
  | .tt => []
  | .ff => []

theorem spcbK_eq (p : SProp') : spcbK p = p.cBands := by
  induction p with
  | not p ih => simp [spcbK, SProp'.cBands, ih]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
      simp [spcbK, SProp'.cBands, ihl, ihr]
  | allLt v bd bo ih | exLt v bd bo ih => simp [spcbK, SProp'.cBands, cbK_eq, ih]
  | allAmp a bo ih => simp [spcbK, SProp'.cBands, ih]
  | _ => simp [spcbK, SProp'.cBands, cbK_eq]

def outcomesVarsK : Outcomes → List String
  | .none => []
  | .prCmp band val _ bound => bandK band ++ svK val ++ svK bound
  | .prPred pr _ bound =>
      spK pr ++ (spcbK pr).flatMap (fun b ↦ svK b.1 ++ svK b.2) ++ svK bound
  | .and l r => outcomesVarsK l ++ outcomesVarsK r

theorem outcomesVarsK_eq (o : Outcomes) : outcomesVarsK o = outcomesVarsOf o := by
  induction o with
  | and l r ihl ihr => simp [outcomesVarsK, outcomesVarsOf, ihl, ihr]
  | _ => simp [outcomesVarsK, outcomesVarsOf, bandK_eq, svK_eq, spK_eq, spcbK_eq]

/-- `DefEnvFresh`, computed by the kernel. -/
def defsFreshK (de : DefEnv) (S : List String) : Bool := de.all (fun p ↦ freshB S (svK p.2.body))

theorem defEnvFresh_ofK {de : DefEnv} {S : List String} (h : defsFreshK de S = true) :
    DefEnvFresh de S :=
  fun p hp ↦ by
    have := List.all_eq_true.mp h p hp
    rw [svK_eq] at this
    exact freshOff_of this

theorem stateFresh_ofK {S : List String} {a : Option Assertion}
    (h : freshB S (stateVarsK a) = true) : FreshOff S (stateVarsOf a) := by
  rw [← stateVarsK_eq]; exact freshOff_of h

theorem outcomesFresh_ofK {S : List String} {o : Outcomes}
    (h : freshB S (outcomesVarsK o) = true) : FreshOff S (outcomesVarsOf o) := by
  rw [← outcomesVarsK_eq]; exact freshOff_of h

/-! ## Congruence -/

theorem cregHolds_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat)
    (cs : List (Band × SExpr)) (hcs : FreshOff S (cregVarsOf cs)) (c1 c2 : Ctx)
    (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    cregHolds de fuel c1 dim ρ cs ↔ cregHolds de fuel c2 dim ρ cs := by
  unfold cregHolds
  refine forall_congr' (fun p ↦ imp_congr_right (fun hp ↦ ?_))
  have hv : FreshOff S (p.1.varsOf ++ p.2.varsOf) := by
    intro s hs hm
    exact hcs s hs (List.mem_flatMap.mpr ⟨p, hp, hm⟩)
  rw [band_wires_congr de S hde fuel p.1 hv.appL c1 c2 h,
    evalF_congr_off de S hde fuel p.2 hv.appR c1 c2 h]

theorem stateAssertionHolds_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S)
    (fuel : Nat) (a : Option Assertion) (ha : FreshOff S (stateVarsOf a)) (c1 c2 : Ctx)
    (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    StateAssertionHolds de fuel c1 dim a ρ ↔ StateAssertionHolds de fuel c2 dim a ρ := by
  cases a with
  | none => simp [StateAssertionHolds]
  | some post =>
    simp only [stateVarsOf] at ha
    have hk : FreshOff S (Ket.varsOf post.ket) := ha.appL
    simp only [StateAssertionHolds, AssertionHolds, postHolds]
    refine and_congr ?_ (cregHolds_congr de S hde fuel post.creg ha.appR c1 c2 h ρ)
    cases hw : Assertion.asWriter post with
    | some w =>
      have hkw : post.ket = Ket.w w := asWriter_spec hw
      have hwv : FreshOff S (Writer.varsOf w) := by
        rw [hkw] at hk; simpa [Ket.varsOf] using! hk
      exact satisfiesWriter_congr de S hde fuel dim w hwv c1 c2 h ρ
    | none => exact satisfiesKetStab_congr de S hde fuel dim post.ket hk c1 c2 h ρ

theorem eventProb_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat)
    (pr : SProp') (hp : FreshOff S (pr.varsOf ++ pr.cBands.flatMap (fun b ↦ b.1.varsOf ++
      b.2.varsOf))) (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    eventProb de fuel c1 dim ρ pr = eventProb de fuel c2 dim ρ pr := by
  have hw : eventWidth de fuel c1 pr = eventWidth de fuel c2 pr := by
    unfold eventWidth
    congr 1
    refine List.map_congr_left (fun b hb ↦ ?_)
    have hv : FreshOff S b.2.varsOf := by
      intro s hs hm
      exact hp s hs (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb,
        List.mem_append_right _ hm⟩))
    rw [evalF_congr_off de S hde fuel b.2 hv c1 c2 h]
  unfold eventProb eventProbAtWidth
  rw [hw]
  have hb : c1.recBase = c2.recBase := by simp [Ctx.recBase, h.rbase]
  congr 1
  refine List.map_congr_left (fun v _ ↦ ?_)
  have hr : CtxAgreeOff S { c1 with regs := fun k ↦ Nat.testBit v k }
      { c2 with regs := fun k ↦ Nat.testBit v k } :=
    ⟨fun s hs ↦ by simpa [Ctx.lookupVar] using! h.vars s hs, by simpa using! h.arrs,
      by simpa using! h.amps, rfl, by simpa using! h.rbase⟩
  have hh := holds_congr de S hde fuel pr hp.appL _ _ hr
  simp only [hb]
  by_cases hq : SProp'.holds de fuel { c1 with regs := fun k ↦ Nat.testBit v k } pr
  · rw [ite_eq_left hq, ite_eq_left (hh.mp hq)]
  · rw [ite_eq_right hq, ite_eq_right (fun h2 ↦ hq (hh.mpr h2))]

theorem outcomesHolds_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S)
    (fuel : Nat) (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    ∀ o : Outcomes, FreshOff S (outcomesVarsOf o) →
      (outcomesHolds de fuel c1 dim ρ o ↔ outcomesHolds de fuel c2 dim ρ o)
  | .none, _ => Iff.rfl
  | .prCmp band val op bound, ho => by
      simp only [outcomesVarsOf] at ho
      simp only [outcomesHolds, band_wires_congr de S hde fuel band ho.appL.appL c1 c2 h,
        evalF_congr_off de S hde fuel val ho.appL.appR c1 c2 h,
        evalF_congr_off de S hde fuel bound ho.appR c1 c2 h]
  | .prPred pr op bound, ho => by
      simp only [outcomesVarsOf] at ho
      simp only [outcomesHolds, eventProb_congr de S hde fuel pr ho.appL c1 c2 h,
        evalF_congr_off de S hde fuel bound ho.appR c1 c2 h]
  | .and l r, ho => by
      simp only [outcomesVarsOf] at ho
      simp only [outcomesHolds, outcomesHolds_congr de S hde fuel c1 c2 h ρ l ho.appL,
        outcomesHolds_congr de S hde fuel c1 c2 h ρ r ho.appR]

theorem eventWidth_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat)
    (pr : SProp') (hp : FreshOff S (pr.cBands.flatMap (fun b ↦ b.1.varsOf ++ b.2.varsOf)))
    (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) :
    eventWidth de fuel c1 pr = eventWidth de fuel c2 pr := by
  unfold eventWidth
  congr 1
  refine List.map_congr_left (fun b hb ↦ ?_)
  have hv : FreshOff S b.2.varsOf := by
    intro s hs hm
    exact hp s hs (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ hm⟩)
  rw [evalF_congr_off de S hde fuel b.2 hv c1 c2 h]

theorem outcomesOnData_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S)
    (fuel : Nat) (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) (D : Nat) :
    ∀ o : Outcomes, FreshOff S (outcomesVarsOf o) →
      (OutcomesOnData de fuel c1 D o ↔ OutcomesOnData de fuel c2 D o)
  | .none, _ => Iff.rfl
  | .prCmp band val op bound, ho => by
      simp only [outcomesVarsOf] at ho
      simp only [OutcomesOnData, band_wires_congr de S hde fuel band ho.appL.appL c1 c2 h]
  | .prPred pr op bound, ho => by
      simp only [outcomesVarsOf] at ho
      have hb : c1.recBase = c2.recBase := by simp [Ctx.recBase, h.rbase]
      simp only [OutcomesOnData, hb, eventWidth_congr de S hde fuel pr ho.appL.appR c1 c2 h]
  | .and l r, ho => by
      simp only [outcomesVarsOf] at ho
      simp only [OutcomesOnData, outcomesOnData_congr de S hde fuel c1 c2 h D l ho.appL,
        outcomesOnData_congr de S hde fuel c1 c2 h D r ho.appR]

/-! ## The noisy row, read with the rates -/

/-- **The noisy row in a context that adds names the source row does not read.**  The pass
chain's contract `h` is read in `c`; the printed row in `c'`, which agrees with `c` off `S`. -/
theorem noisyRow_ext {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c c' : Ctx} {D : Nat}
    {pool : List Nat} {ε lam : ℝ} {C : BaseCom dim} {N : Square dim → Square dim}
    {Et : Option SExpr} {E L : SExpr} (S : List String) (hde : DefEnvFresh de S)
    (hagree : CtxAgreeOff S c' c)
    (hfa : FreshOff S (stateVarsOf src.assumes)) (hfe : FreshOff S (stateVarsOf src.ensures))
    (hfo : FreshOff S (outcomesVarsOf src.outcomes))
    (h : ApproxSemanticAt src de fuel c dim D pool ε C) (cN : Chan N)
    (hN : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ lam * ρ.trace.re)
    (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (ho : row.outcomes = widen L (widen E src.outcomes)) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c' D src.outcomes)
    (hEt : ε + lam ≤ boundValue de fuel c' Et) (hE : ε ≤ (SExpr.evalF de fuel c' E).re)
    (hL : lam ≤ (SExpr.evalF de fuel c' L).re) :
    NoisyRow row de fuel c' dim D pool Et N := by
  refine ⟨ha ▸ h.1, he ▸ h.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [ha] at hassm
  have hassm' := (stateAssertionHolds_congr de S hde fuel _ hfa c' c hagree ρ).mp hassm
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv hassm' hcl
  have hens := (stateAssertionHolds_congr de S hde fuel _ hfe c' c hagree σ).mpr hpost.1
  have hout := (outcomesHolds_congr de S hde fuel c' c hagree σ _ hfo).mpr hpost.2
  have hclose' : DClose D (ε + lam) (N ρ) σ := fun O hO ↦ by
    have e : N ρ - σ = (N ρ - c_eval C ρ) + (c_eval C ρ - σ) := by abel
    have b1 := hN ρ hv.1 O hO.1
    rw [hv.2, Complex.one_re, mul_one] at b1
    rw [e, Matrix.mul_add, Matrix.trace_add]
    calc _ ≤ ‖(O * (N ρ - c_eval C ρ)).trace‖ + ‖(O * (c_eval C ρ - σ)).trace‖ := norm_add_le _ _
      _ ≤ lam + ε := add_le_add b1 (hclose O hO)
      _ = ε + lam := add_comm _ _
  have hH : (N ρ - σ).IsHermitian := (cN.psd ρ hv.1).isHermitian.sub hσ.1.isHermitian
  refine ⟨⟨σ, hσ, he ▸ hens, ((dClose_iff_traceNormLe hH (ε + lam)).mp hclose').mono hEt⟩, ?_⟩
  rw [ho]
  exact widen_widen_holds de fuel c' E L hE hL _ _ hne
    (outcomes_transport de fuel c' hdim hclose' _ hd hout)

#verify_clean noisyRow_ext

end FormalRV.Descent.Passes
