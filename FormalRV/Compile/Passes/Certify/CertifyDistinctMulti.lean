import FormalRV.Compile.Passes.Certify.CertifyDistinctSeg
import FormalRV.Compile.Passes.Certify.CertifyM
import FormalRV.Compile.Passes.EndToEnd.EndToEndMultiPad

/-!
# The syntactic model test for the registers `multiFamily` and `multiFamilyPad`

`distinctBM(P)` reads the target and the segments only; `distinctBM(P)_sound`: it implies
`codeLogicalB` for the register's table of codes.  `compile_sound_certified_distinctM(Pad)` and the
hygienic ones are `compile_sound_certifiedM(Pad)` with the model obligation decided by the test.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State GroundFactor FanOK FCallOK)
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation (checkCode)
open FormalRV.Compile.TranslationValidation (factorsCommute)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)

/-! ## §1. The segments `Seg` as a `SegLay` -/

theorem segFind_mem : ∀ (segs : List Seg) (F : String) (nb kb : Nat) (s : Seg),
    segFind segs F = some (nb, kb, s) → s ∈ segs
  | [], F, nb, kb, s, h => by simp [segFind] at h
  | t :: r, F, nb, kb, s, h => by
      unfold segFind at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact List.mem_cons_self ..
      · obtain ⟨⟨a, b, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨-, -, rfl⟩ := hh
        exact List.mem_cons_of_mem _ (segFind_mem r F a b s' hs)

theorem segFind_apart : ∀ (segs : List Seg) (F F' : String) (nb nb' kb kb' : Nat) (s s' : Seg),
    F ≠ F' → segFind segs F = some (nb, kb, s) → segFind segs F' = some (nb', kb', s') →
      nb + s.code.n * s.count ≤ nb' ∨ nb' + s'.code.n * s'.count ≤ nb
  | [], F, F', nb, nb', kb, kb', s, s', _, h, _ => by simp [segFind] at h
  | t :: r, F, F', nb, nb', kb, kb', s, s', hne, h, h' => by
      unfold segFind at h h'
      by_cases hF : t.name = F <;> by_cases hF' : t.name = F'
      · exact absurd (hF.symm.trans hF') hne
      · rw [ite_eq_left hF] at h
        rw [ite_eq_right hF'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨⟨a, b, s2⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h'
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, -, rfl⟩ := hh
        left; omega
      · rw [ite_eq_right hF] at h
        rw [ite_eq_left hF'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, -, rfl⟩ := h'
        obtain ⟨⟨a, b, s2⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, -, rfl⟩ := hh
        right; omega
      · rw [ite_eq_right hF] at h
        rw [ite_eq_right hF'] at h'
        obtain ⟨⟨a, b, s2⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨a', b', s2'⟩, hs', hh'⟩ := Option.map_eq_some_iff.mp h'
        simp only [Prod.mk.injEq] at hh hh'
        obtain ⟨rfl, -, rfl⟩ := hh
        obtain ⟨rfl, -, rfl⟩ := hh'
        rcases segFind_apart r F F' a a' b b' s2 s2' hne hs hs' with h1 | h1
        · left; omega
        · right; omega

/-- The segments as a `SegLay`. -/
def segLay (data : List Seg) (hn : ∀ s ∈ data, s.name ≠ "LogicalAncilla")
    (hc : ∀ s ∈ data, checkCode s.code = true) : SegLay where
  find F := (segFind data F).map fun x ↦ (x.1, x.2.2.code, x.2.2.count)
  total := segsN data
  bound := by
    intro F nb code count h
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact (segFind_bound data F a b s hs).1
  apart := by
    intro F F' nb nb' code code' count count' hne h h'
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨a', b', s'⟩, hs', hh'⟩ := Option.map_eq_some_iff.mp h'
    simp only [Prod.mk.injEq] at hh hh'
    obtain ⟨rfl, rfl, rfl⟩ := hh
    obtain ⟨rfl, rfl, rfl⟩ := hh'
    exact segFind_apart data F F' _ _ _ _ _ _ hne hs hs'
  names := by
    intro F nb code count h
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    rw [← (segFind_bound data F a b s hs).2.2]
    exact hn s (segFind_mem data F a b s hs)
  checked := by
    intro F nb code count h
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact hc s (segFind_mem data F a b s hs)

/-- The logical qubits per block of a family, from the segments. -/
def segK (data : List Seg) (anc : CodeBlock) (F : String) : Nat :=
  if F = "LogicalAncilla" then anc.k else ((segFind data F).map (·.2.2.code.k)).getD 0

/-- The number of blocks of a family, from the segments. -/
def segCount (data : List Seg) (ca : Nat) (F : String) : Nat :=
  if F = "LogicalAncilla" then ca else ((segFind data F).map (·.2.2.count)).getD 0

/-- **The syntactic test for `multiFamily`**: every factor's logical index is below its family's `k`
and its block below the family's count; two factors on one block commute by the symplectic table. -/
def distinctBM (data : List Seg) (anc : CodeBlock) (ca : Nat) (t : List GroundFactor) : Bool :=
  t.all (fun f ↦ decide (f.2.2.1 < segK data anc f.1 ∧ f.2.1 < segCount data ca f.1)) &&
    decide (t.Pairwise fun f g ↦ address f = address g → factorsCommute f g)

/-- **`distinctBM` decides the stabilizer model of the register.** -/
theorem distinctBM_sound (data : List Seg) {anc : CodeBlock}
    (hn : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hc : ∀ s ∈ data, checkCode s.code = true)
    (hanc : checkCode anc = true) (ca : Nat) (t : List GroundFactor)
    (h : distinctBM data anc ca t = true) :
    codeLogicalB (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc) t = true := by
  have e1 : multiCode data anc = (segLay data hn hc).code anc := by
    funext F
    simp only [multiCode, SegLay.code, segLay, Option.map_map]
    rfl
  have e2 : multiPlace data anc = (segLay data hn hc).place anc := by
    funext a i
    simp only [multiPlace, SegLay.place, segLay]
    cases segFind data a.1 <;> rfl
  have hk : ∀ F, (segLay data hn hc).k anc F = segK data anc F := by
    intro F
    simp only [SegLay.k, SegLay.code, segK, segLay, Option.map_map]
    split <;> (cases segFind data F <;> rfl)
  have hcnt : ∀ F, (segLay data hn hc).count ca F = segCount data ca F := by
    intro F
    simp only [SegLay.count, segCount, segLay, Option.map_map]
    split <;> (cases segFind data F <;> rfl)
  have hd : distinctBS (segLay data hn hc) anc ca t = distinctBM data anc ca t := by
    simp only [distinctBS, distinctBM, hk, hcnt]
  rw [e1, e2]
  exact distinctBS_sound (segLay data hn hc) anc ca hanc t (by rw [hd]; exact h)

/-! ## End to end, with the syntactic test: multiFamily -/

/-- **A validated program on a register of several certified codes implements its source**, with the
model obligation decided syntactically: as `compile_sound_certifiedM`, where the printed body's
targets need only pass `distinctBM`. -/
theorem compile_sound_certified_distinctM (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgram (data.map (·.name)) πm (multiCk data anc) L sel μ gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCk data anc) L sel μ gs p env aenv ≤ fuel)
    (hops : operandsBP (segLayout data) (segsK data) (segsK data + anc.k * ca)
    (data.map (·.name)) πm (multiCk data anc) L sel μ gs p env aenv fuel = true)
    (hinfam : famsB L sel (segLayout data) (segsK data) μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p) = true)
    (hq : qokB (distinctBM data anc ca)
      (encDeliverB (segsK data + anc.k * ca) (segsK data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
      (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
        (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsK data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsK data) (segsK data + anc.k * ca)) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (segsK data) (segsK data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
          (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamily data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamily data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_certifiedM data ancCert ca hnames hk hR hvalid fuel env aenv hfuel hops hinfam
    (qokB_mono (fun t h ↦ distinctBM_sound data hnames (fun s _ ↦ s.cert.checked)
    ancCert.checked ca t h) (fun _ _ h ↦ h) hq) hfan R src r y

/-- **Certified end to end through R1's hygiene, by a syntactic model test.** -/
theorem compile_sound_certified_distinct_hygienicM (data : List Seg) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienic (data.map (·.name)) πm (multiCk data anc) L sel μ h gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCk data anc) L sel μ (hygienic h gs p).1
      (hygienic h gs p).2 env aenv ≤ fuel)
    (hops : operandsBP (segLayout data) (segsK data) (segsK data + anc.k * ca)
    (data.map (·.name)) πm
      (multiCk data anc) L sel μ (hygienic h gs p).1 (hygienic h gs p).2 env aenv fuel = true)
    (hinfam : famsB L sel (segLayout data) (segsK data) μ (desugared (hygienic h gs p).1) fuel
    .global []
      (.lit 0) { env := env, aenv := aenv, base := 0 } (desugar (hygienic h gs p).2) = true)
    (hq : qokB (distinctBM data anc ca)
      (encDeliverB (segsK data + anc.k * ca) (segsK data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
      (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
        (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k))
        (wireOf (segLayout data) (segsK data) (segsK data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsK data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsK data) (segsK data + anc.k * ca)) gs fuel
          { env := env, aenv := aenv } p
          ⟨(dataWiring (segsK data) (segsK data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCode data anc) (segsN data + anc.n * ca) (multiPlace data anc)
          (Layout.encDeliver (multiV data ancCert ca).matrix (segsK data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamily data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamily data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_certified_hygienicM data ancCert ca hnames hk hR hvalid fuel env aenv hfuel
    hops hinfam
    (qokB_mono (fun t h ↦ distinctBM_sound data hnames (fun s _ ↦ s.cert.checked)
    ancCert.checked ca t h) (fun _ _ h ↦ h) hq) hfan R src r y


/-! ## §2. The segments `SegP` as a `SegLay` -/

theorem segFindP_mem : ∀ (segs : List SegP) (F : String) (nb kb : Nat) (s : SegP),
    segFindP segs F = some (nb, kb, s) → s ∈ segs
  | [], F, nb, kb, s, h => by simp [segFindP] at h
  | t :: r, F, nb, kb, s, h => by
      unfold segFindP at h
      split_ifs at h with hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact List.mem_cons_self ..
      · obtain ⟨⟨a, b, s'⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨-, -, rfl⟩ := hh
        exact List.mem_cons_of_mem _ (segFindP_mem r F a b s' hs)

theorem segFindP_apart : ∀ (segs : List SegP) (F F' : String) (nb nb' kb kb' : Nat) (s s' : SegP),
    F ≠ F' → segFindP segs F = some (nb, kb, s) → segFindP segs F' = some (nb', kb', s') →
      nb + s.code.n * s.count ≤ nb' ∨ nb' + s'.code.n * s'.count ≤ nb
  | [], F, F', nb, nb', kb, kb', s, s', _, h, _ => by simp [segFindP] at h
  | t :: r, F, F', nb, nb', kb, kb', s, s', hne, h, h' => by
      unfold segFindP at h h'
      by_cases hF : t.name = F <;> by_cases hF' : t.name = F'
      · exact absurd (hF.symm.trans hF') hne
      · rw [ite_eq_left hF] at h
        rw [ite_eq_right hF'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨⟨a, b, s2⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h'
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, -, rfl⟩ := hh
        left; omega
      · rw [ite_eq_right hF] at h
        rw [ite_eq_left hF'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, -, rfl⟩ := h'
        obtain ⟨⟨a, b, s2⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, -, rfl⟩ := hh
        right; omega
      · rw [ite_eq_right hF] at h
        rw [ite_eq_right hF'] at h'
        obtain ⟨⟨a, b, s2⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨a', b', s2'⟩, hs', hh'⟩ := Option.map_eq_some_iff.mp h'
        simp only [Prod.mk.injEq] at hh hh'
        obtain ⟨rfl, -, rfl⟩ := hh
        obtain ⟨rfl, -, rfl⟩ := hh'
        rcases segFindP_apart r F F' a a' b b' s2 s2' hne hs hs' with h1 | h1
        · left; omega
        · right; omega

/-- The segments as a `SegLay`. -/
def segLayPad (data : List SegP) (hn : ∀ s ∈ data, s.name ≠ "LogicalAncilla")
    (hc : ∀ s ∈ data, checkCode s.code = true) : SegLay where
  find F := (segFindP data F).map fun x ↦ (x.1, x.2.2.code, x.2.2.count)
  total := segsNP data
  bound := by
    intro F nb code count h
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact (segFindP_bound data F a b s hs).1
  apart := by
    intro F F' nb nb' code code' count count' hne h h'
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨a', b', s'⟩, hs', hh'⟩ := Option.map_eq_some_iff.mp h'
    simp only [Prod.mk.injEq] at hh hh'
    obtain ⟨rfl, rfl, rfl⟩ := hh
    obtain ⟨rfl, rfl, rfl⟩ := hh'
    exact segFindP_apart data F F' _ _ _ _ _ _ hne hs hs'
  names := by
    intro F nb code count h
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    rw [← (segFindP_bound data F a b s hs).2.2]
    exact hn s (segFindP_mem data F a b s hs)
  checked := by
    intro F nb code count h
    obtain ⟨⟨a, b, s⟩, hs, hh⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl⟩ := hh
    exact hc s (segFindP_mem data F a b s hs)

/-- The logical qubits per block of a family, from the segments. -/
def segKPad (data : List SegP) (anc : CodeBlock) (F : String) : Nat :=
  if F = "LogicalAncilla" then anc.k else ((segFindP data F).map (·.2.2.code.k)).getD 0

/-- The number of blocks of a family, from the segments. -/
def segCountPad (data : List SegP) (ca : Nat) (F : String) : Nat :=
  if F = "LogicalAncilla" then ca else ((segFindP data F).map (·.2.2.count)).getD 0

/-- **The syntactic test for `multiFamilyPad`**: every factor's logical index is below its family's
`k` and its block below the family's count; two factors on one block commute by the symplectic
table. -/
def distinctBMPad (data : List SegP) (anc : CodeBlock) (ca : Nat) (t : List GroundFactor) : Bool :=
  t.all (fun f ↦ decide (f.2.2.1 < segKPad data anc f.1 ∧ f.2.1 < segCountPad data ca f.1)) &&
    decide (t.Pairwise fun f g ↦ address f = address g → factorsCommute f g)

/-- **`distinctBMPad` decides the stabilizer model of the register.** -/
theorem distinctBMPad_sound (data : List SegP) {anc : CodeBlock}
    (hn : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hc : ∀ s ∈ data, checkCode s.code = true)
    (hanc : checkCode anc = true) (ca : Nat) (t : List GroundFactor)
    (h : distinctBMPad data anc ca t = true) :
    codeLogicalB (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc) t =
    true := by
  have e1 : multiCodeP data anc = (segLayPad data hn hc).code anc := by
    funext F
    simp only [multiCodeP, SegLay.code, segLayPad, Option.map_map]
    rfl
  have e2 : multiPlaceP data anc = (segLayPad data hn hc).place anc := by
    funext a i
    simp only [multiPlaceP, SegLay.place, segLayPad]
    cases segFindP data a.1 <;> rfl
  have hk : ∀ F, (segLayPad data hn hc).k anc F = segKPad data anc F := by
    intro F
    simp only [SegLay.k, SegLay.code, segKPad, segLayPad, Option.map_map]
    split <;> (cases segFindP data F <;> rfl)
  have hcnt : ∀ F, (segLayPad data hn hc).count ca F = segCountPad data ca F := by
    intro F
    simp only [SegLay.count, segCountPad, segLayPad, Option.map_map]
    split <;> (cases segFindP data F <;> rfl)
  have hd : distinctBS (segLayPad data hn hc) anc ca t = distinctBMPad data anc ca t := by
    simp only [distinctBS, distinctBMPad, hk, hcnt]
  rw [e1, e2]
  exact distinctBS_sound (segLayPad data hn hc) anc ca hanc t (by rw [hd]; exact h)

/-! ## End to end, with the syntactic test: multiFamilyPad -/

/-- **A validated program on a register of several certified codes implements its source**, with the
model obligation decided syntactically: as `compile_sound_certifiedMPad`, where the printed body's
targets need only pass `distinctBMPad`. -/
theorem compile_sound_certified_distinctMPad (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {gs : PPMGadgetEnv} {p : QParamPPMAST} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateProgram (data.map (·.name)) πm (multiCkP data anc) L sel μ gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCkP data anc) L sel μ gs p env aenv ≤ fuel)
    (hops : operandsBP (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca)
    (data.map (·.name)) πm (multiCkP data anc) L sel μ gs p env aenv fuel = true)
    (hinfam : famsB L sel (segLayoutP data) (segsKP data) μ (desugared gs) fuel .global [] (.lit 0)
      { env := env, aenv := aenv, base := 0 } (desugar p) = true)
    (hq : qokB (distinctBMPad data anc ca)
      (encDeliverB (segsKP data + anc.k * ca) (segsKP data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca)
      (multiPlaceP data anc) (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
        (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsKP data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsKP data) (segsKP data + anc.k * ca)) gs
      fuel { env := env, aenv := aenv } p
          ⟨(dataWiring (segsKP data) (segsKP data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
          (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamilyPad data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamilyPad data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_certifiedMPad data ancCert ca hnames hk hR hvalid fuel env aenv hfuel hops hinfam
    (qokB_mono (fun t h ↦ distinctBMPad_sound data hnames (fun s _ ↦ s.cert.checked)
    ancCert.checked ca t h) (fun _ _ h ↦ h) hq) hfan R src r y

/-- **Certified end to end through R1's hygiene, by a syntactic model test.** -/
theorem compile_sound_certified_distinct_hygienicMPad (data : List SegP) {anc : CodeBlock}
    (ancCert : CertifiedCodeBlock.Certificate anc) (ca : Nat)
    (hnames : ∀ s ∈ data, s.name ≠ "LogicalAncilla") (hk : 0 < anc.k)
    {πm : ProtocolM} (hR : 0 < πm.floor) {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    {h : Hygiene.Header} {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : FormalRV.QParamQEC.Syntax.Prog}
    (hvalid : validateHygienic (data.map (·.name)) πm (multiCkP data anc) L sel μ h gs p qgs body =
    true) (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel (data.map (·.name)) πm (multiCkP data anc) L sel μ (hygienic h gs p).1
      (hygienic h gs p).2 env aenv ≤ fuel)
    (hops : operandsBP (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca)
    (data.map (·.name)) πm
      (multiCkP data anc) L sel μ (hygienic h gs p).1 (hygienic h gs p).2 env aenv fuel = true)
    (hinfam : famsB L sel (segLayoutP data) (segsKP data) μ (desugared (hygienic h gs p).1) fuel
    .global []
      (.lit 0) { env := env, aenv := aenv, base := 0 } (desugar (hygienic h gs p).2) = true)
    (hq : qokB (distinctBMPad data anc ca)
      (encDeliverB (segsKP data + anc.k * ca) (segsKP data) anc.k) qgs fuel
      (qenv { env := env, aenv := aenv, base := 0 }) body = true)
    (hfan : FanOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca)
      (multiPlaceP data anc) (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
      (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k)
      (FCallOK (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
        (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k))
        (wireOf (segLayoutP data) (segsKP data) (segsKP data + anc.k * ca) anc.k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) body)
    (R : Density (segsKP data + anc.k * ca)) (src : FormalRV.QParamPPM.CReg → Nat → Bool)
    (r y : Nat → Bool) :
    ∃ Γ' S T, eval (CanonicalPreparation.sourceLeaf (segsKP data) (segsKP data + anc.k * ca)) gs
      fuel { env := env, aenv := aenv } p
          ⟨(dataWiring (segsKP data) (segsKP data + anc.k * ca)).view R, src⟩ = .ok S ∧
      run (codeModelM (multiCodeP data anc) (segsNP data + anc.n * ca) (multiPlaceP data anc)
          (Layout.encDeliver (multiVP data ancCert ca) (segsKP data) anc.k)) qgs fuel
          (qenv { env := env, aenv := aenv, base := 0 }) body
          ⟨encoded (multiFamilyPad data ancCert ca) R, r, y, .idle, src⟩ = .ok T ∧
      Sim (multiFamilyPad data ancCert ca) (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T :=
  compile_sound_certified_hygienicMPad data ancCert ca hnames hk hR hvalid fuel env aenv hfuel
    hops hinfam
    (qokB_mono (fun t h ↦ distinctBMPad_sound data hnames (fun s _ ↦ s.cert.checked)
    ancCert.checked ca t h) (fun _ _ h ↦ h) hq) hfan R src r y

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean distinctBM_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certified_distinctM
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certified_distinct_hygienicM
open FormalRV.Compile.Passes.LayoutM in
#verify_clean distinctBMPad_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certified_distinctMPad
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_certified_distinct_hygienicMPad
