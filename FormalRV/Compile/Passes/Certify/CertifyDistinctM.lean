import FormalRV.Compile.Passes.Certify.CertifyM
import FormalRV.Compile.Passes.Certify.CertifyDistinct
import FormalRV.Compile.Register.AddressedActionComplete

/-!
# The declared codes represent every compatible target: a family table

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §4 (Stage F), for
`FormalRV/Compile/Passes/CertifyDistinct.lean`.

`CertifyM.compile_sound_certifiedM` decides the model obligation of the printed program with
`codeLogicalB`: at the parameter point every target is interpreted in the table of codes and its
signed-support certificate (`quantumCheck`) is computed, which costs a dense Pauli string over the
whole register for each target.  This module proves, once for every table of codes that `checkCode`
accepts, that a syntactic test on the target suffices.

* `codeLogicalB_of_layoutM`: if every factor's family has a checked code with the factor's logical
  index below its `k`, the placement lays the used blocks out in range, injectively and apart from
  each other (`ValidM`), and two factors on one block commute by the symplectic table
  (`factorsCommute`), then `codeLogicalB` accepts the target.  Factors on distinct blocks have
  disjoint supports, whatever their codes.
* `SegLay`: the placement of homogeneous segments (one code, `count` blocks, a physical offset)
  and an ancilla register past them; `distinctBS`, the test that reads only the target and the
  segment table: every factor's logical index is below its family's `k` and its block below the
  family's count; two factors on one block commute.  `distinctBS_sound`.
* `distinctBM`, `distinctBMP`: the test for `multiFamily` and `multiFamilyPad`;
  `compile_sound_certified_distinctM(Pad)` and the hygienic ones: the end-to-end theorems with the
  model obligation `qokB (distinctBM ...)`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State GroundFactor Delivery enter)
open FormalRV.QParamQEC.Syntax (CodeBlock Gadget Prog Stmt)
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Compile.CodeInterpretation (checkCode denseOper_real)
open FormalRV.Compile.TranslationValidation (factorsCommute)
open FormalRV.Framework.PauliSem (PauliString)

/-! ## §1. Compatible targets are represented, for a table of codes -/

/-- A placement lays the blocks a target uses out validly for a table of codes: every factor's
family has a checked code with the factor's logical index below its `k`; the used blocks lie in
range, are injective in the physical index, and distinct blocks are apart. -/
structure ValidM (T : CodeTable) (width : Nat) (place : Placement) (t : List GroundFactor) :
    Prop where
  code : ∀ f ∈ t, ∃ code, T f.1 = some code ∧ checkCode code = true ∧ f.2.2.1 < code.k
  bounded : ∀ a ∈ addresses t, ∀ code, T a.1 = some code → ∀ i < code.n, place a i < width
  injective : ∀ a ∈ addresses t, ∀ code, T a.1 = some code → ∀ i < code.n, ∀ j < code.n,
    place a i = place a j → i = j
  separate : ∀ a ∈ addresses t, ∀ b ∈ addresses t, a ≠ b → ∀ ca cb, T a.1 = some ca →
    T b.1 = some cb → ∀ i < ca.n, ∀ j < cb.n, place a i ≠ place b j

theorem mem_addressesM {t : List GroundFactor} {a : Address} (ha : a ∈ addresses t) :
    ∃ f ∈ t, address f = a := by
  simpa only [addresses, List.mem_eraseDups, List.mem_map] using ha

theorem address_mem {t : List GroundFactor} {f : GroundFactor} (hf : f ∈ t) :
    address f ∈ addresses t := by
  simp only [addresses, List.mem_eraseDups]
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

/-- The layout of one block is valid: the inventory of the single factor `f`. -/
theorem validOne {T : CodeTable} {width : Nat} {place : Placement} {t : List GroundFactor}
    (hv : ValidM T width place t) {f : GroundFactor} (hf : f ∈ t) {code : CodeBlock}
    (hT : T f.1 = some code) : FormalRV.Compile.VirtualLayout.Valid width code.n place [f] := by
  have hone : ∀ a ∈ addresses [f], a = address f := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := mem_addressesM ha
    simp only [List.mem_singleton] at hg
    rw [hg]
  constructor
  · intro a ha i hi
    have e := hone a ha
    subst e
    exact hv.bounded _ (address_mem hf) code hT i hi
  · intro a ha b hb i hi j hj heq
    have e := hone a ha
    have e' := hone b hb
    subst e
    subst e'
    exact ⟨rfl, hv.injective _ (address_mem hf) code hT i hi j hj heq⟩

/-- **The table of codes represents every compatible target.** -/
theorem codeLogicalB_of_layoutM {T : CodeTable} {width : Nat} {place : Placement}
    {t : List GroundFactor} (hv : ValidM T width place t)
    (compatible : t.Pairwise fun f g ↦ address f = address g → factorsCommute f g) :
    codeLogicalB T width place t = true := by
  obtain ⟨wd, hwdef⟩ : ∃ wd : GroundFactor → PauliString, ∀ f, wd f =
      (addressedFactorM T width place f).getD (PauliString.identity width) := ⟨_, fun _ ↦ rfl⟩
  -- the word of a factor in its family's code
  have hword : ∀ f ∈ t, ∀ code, T f.1 = some code → addressedFactorM T width place f =
      addressedFactor code width place f := by
    intro f _ code hT
    simp only [addressedFactorM, addressedFactor, hT, Option.bind_some]
  have hwd : ∀ f ∈ t, ∀ code, T f.1 = some code → checkCode code = true → f.2.2.1 < code.k →
      addressedFactorM T width place f = some (FormalRV.Compile.AddressedActionComplete.word
        code width place f) ∧
      wd f = FormalRV.Compile.AddressedActionComplete.word code width place f := by
    intro f hf code hT hc hl
    have h1 := hword f hf code hT
    have h2 := FormalRV.Compile.AddressedActionComplete.word_selected code hc f hl
      (width := width) (place := place)
    refine ⟨by rw [h1]; exact h2, ?_⟩
    rw [hwdef, h1, h2, Option.getD_some]
  have hmapM : ∀ fs : List GroundFactor, (∀ f ∈ fs, ∃ p, addressedFactorM T width place f = some p) →
      fs.mapM (addressedFactorM T width place) = some (fs.map wd) := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons f fs ih =>
        intro h
        obtain ⟨p, hp⟩ := h f (List.mem_cons_self ..)
        have hwp : wd f = p := by rw [hwdef, hp, Option.getD_some]
        rw [List.mapM_cons, hp, ih (fun g hg ↦ h g (List.mem_cons_of_mem _ hg)), List.map_cons, hwp]
        rfl
  have hex : ∀ f ∈ t, ∃ p, addressedFactorM T width place f = some p := by
    intro f hf
    obtain ⟨code, hT, hc, hl⟩ := hv.code f hf
    exact ⟨_, (hwd f hf code hT hc hl).1⟩
  have hI : interpretM T width place t = some ⟨t.map wd, parentPaulisM T width place t⟩ := by
    simp only [interpretM, hmapM t hex, Option.map_some]
  unfold codeLogicalB
  rw [hI]
  simp only [quantumCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  -- the facts on two blocks that are apart
  have apart : ∀ f ∈ t, ∀ a ∈ addresses t, a ≠ address f → ∀ (cf ca : CodeBlock) (p q : PauliString),
      T f.1 = some cf → T a.1 = some ca → ((ambient width cf.n (place (address f)) p).commutes
        (ambient width ca.n (place a) q)) = true := by
    intro f hf a ha hne cf ca p q hTf hTa
    exact FormalRV.Compile.AmbientCommutation.different_blocks p q
      (fun i hi j hj ↦ hv.separate (address f) (address_mem hf) a ha (Ne.symm hne) cf ca hTf hTa i hi j hj)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
    obtain ⟨code, hT, hc, hl⟩ := hv.code f hf
    rw [(hwd f hf code hT hc hl).2]
    exact FormalRV.Compile.AddressedActionComplete.word_real code hc f hl
  · apply List.pairwise_map.mpr
    apply compatible.imp_of_mem
    intro f g hf hg allowed
    obtain ⟨cf, hTf, hcf, hlf⟩ := hv.code f hf
    obtain ⟨cg, hTg, hcg, hlg⟩ := hv.code g hg
    by_cases same : address f = address g
    · have hfg : g.1 = f.1 := (congrArg Prod.fst same).symm
      have hTg' : T g.1 = some cf := by rw [hfg]; exact hTf
      have hcc : cg = cf := Option.some.inj (hTg.symm.trans hTg')
      subst hcc
      rw [(hwd f hf cg hTf hcf hlf).2, (hwd g hg cg hTg hcg hlg).2]
      have hlay := validOne hv hf hTf
      exact FormalRV.Compile.AddressedActionComplete.word_commutes cg hcf hlay f g
        (address_mem (t := [f]) (List.mem_singleton_self f))
        (by rw [← same]; exact address_mem (t := [f]) (List.mem_singleton_self f)) hlf hlg (allowed same)
    · obtain ⟨p, hp⟩ := LogicalCommutation.selected_exists cf hcf f.2.2.2 f.2.2.1 hlf
      obtain ⟨q, hq⟩ := LogicalCommutation.selected_exists cg hcg g.2.2.2 g.2.2.1 hlg
      rw [(hwd f hf cf hTf hcf hlf).2, (hwd g hg cg hTg hcg hlg).2,
        FormalRV.Compile.AddressedActionComplete.word_exact cf f p hp,
        FormalRV.Compile.AddressedActionComplete.word_exact cg g q hq]
      exact apart f hf (address g) (address_mem hg) (Ne.symm same) cf cg p q hTf hTg
  · intro g hg
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp hg
    cases hTa : T a.1 with
    | none => simp only [hTa] at hg; cases hg
    | some ca =>
        simp only [hTa] at hg
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hg
        refine ⟨⟨ambient_width .., denseOper_real ca.n row⟩, ?_⟩
        intro p hp
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
        obtain ⟨cf, hTf, hcf, hlf⟩ := hv.code f hf
        rw [(hwd f hf cf hTf hcf hlf).2]
        by_cases same : address f = a
        · subst same
          have hcc : ca = cf := Option.some.inj (hTa.symm.trans hTf)
          subst hcc
          exact FormalRV.Compile.AddressedActionComplete.word_centralizes ca hcf (validOne hv hf hTf) f
            (address_mem (t := [f]) (List.mem_singleton_self f)) hlf (address f)
            (address_mem (t := [f]) (List.mem_singleton_self f)) row hrow
        · obtain ⟨p, hp⟩ := LogicalCommutation.selected_exists cf hcf f.2.2.2 f.2.2.1 hlf
          rw [FormalRV.Compile.AddressedActionComplete.word_exact cf f p hp]
          exact apart f hf a ha (Ne.symm same) cf ca p _ hTf hTa

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean codeLogicalB_of_layoutM
