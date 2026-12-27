import FormalRV.Arithmetic.PowerProductLookup.Fanout
import FormalRV.Arithmetic.PowerProductLookup.RecordRank
import FormalRV.Audit.Pinnacle.Semantic.Bindings.Source
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.QParamSpec.Basis.CostAlgebra
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.Shor.ProgramAdapters.BaseComFold

/-!
# The compact lookup's recorded monomial release

The circuit below is projected from the actual shared `pplCompactLookup` source.
Its release channel preserves arbitrary complex coherences, spectator wires and old
records. The hypothesis that the selected stack cell holds its parents' AND is a
local input invariant; the complete mask traversal must establish it at every release.
This file does not assume or assert correctness of the complete compact lookup.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Pinnacle.Semantic.CompactLookup

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Arithmetic.PowerProductLookup
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.QParamSpec.Hoare
open FormalRV.Audit.Gidney2025.PPRelease (relCell lamCZ)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_cell_pair)
open FormalRV.QParamSpec.Basis (mix mix_add mix_smul)

prog_env compactGadgets from "FormalRV/Arithmetic/PowerProductLookup/powerproduct.prog"

/-- Pinnacle imports this exact shared implementation, including its measured cleanup. -/
theorem pinnacle_compact_lookup_is_shared :
    pnGadgets.find? (fun d ↦ d.name == "pplCompactLookup") =
      compactGadgets.find? (fun d ↦ d.name == "pplCompactLookup") := rfl

/-- The innermost release is selected structurally from the parsed mask traversal. -/
def releaseBody : Option Circ := do
  let d ← compactGadgets.find? (fun d => d.name == "pplCompactLookup")
  match d.body with
  | .seq _ (.forRange _ _ _ (.seq _ (.forRange _ _ _
      (.ite _ (.ite _ (.ite _ body _) _) _)))) => some body
  | _ => none

/-- Expressions are read from the source, including its mask-dependent parent choice. -/
def releaseFields : GExpr × GExpr × GPred × GExpr × GExpr × GExpr :=
  match releaseBody with
  | some (.seq (.H q) (.seq (.measure _ r)
      (.cif _ (.seq (.ite p (.ctrl a (.Rz b _)) (.ctrl c (.Rz _ _))) _)))) =>
      (q, r, p, a, b, c)
  | _ => (.lit 0, .lit 0, .isZero (.lit 0), .lit 0, .lit 0, .lit 0)

/-- This equality checks source presence and all repeated wire/record expressions:
the H, measurement and reset use one stack cell; feedback reads the written record;
both CZ alternatives use the same address parent and a zero phase exponent. -/
theorem release_source_shape :
    releaseBody = some (.seq (.H releaseFields.1)
      (.seq (.measure releaseFields.1 releaseFields.2.1)
        (.cif releaseFields.2.1
          (.seq (.ite releaseFields.2.2.1
            (.ctrl releaseFields.2.2.2.1 (.Rz releaseFields.2.2.2.2.1 (.lit 0)))
            (.ctrl releaseFields.2.2.2.2.2 (.Rz releaseFields.2.2.2.2.1 (.lit 0))))
            (.X releaseFields.1))))) := rfl

private def maskExpr : GExpr :=
  .sub (.var "m") (.sub (.pow (.lit 2) (.var "k")) (.lit 1))

private def degreeExpr (x : GExpr) : GExpr :=
  (List.range' 1 15).foldl
    (fun e i ↦ .add e (.mod (.div x (.lit (2 ^ i))) (.lit 2)))
    (.mod (.div x (.lit 1)) (.lit 2))

private def highestExpr : GExpr :=
  .sub ((List.range' 1 15).foldl
    (fun e i ↦ .add e (.sub (.lit 1) (.div (.lit (2 ^ i))
      (.add (.var "m") (.lit 1)))))
    (.sub (.lit 1) (.div (.lit 1) (.add (.var "m") (.lit 1))))) (.lit 1)

/-- The release uses the completed mask `m-(2^k-1)`, its fixed 16-bit population
count, and its mask-ranked record. These are exact source expressions, not guessed
resource indices. Their bounds and freshness across the whole traversal remain separate. -/
theorem release_index_spelling :
    releaseFields.1 = .sub (.add (.var "stackBase") (degreeExpr maskExpr)) (.lit 2) ∧
    releaseFields.2.1 = .add (.var "cb") (.sub (.sub maskExpr (.lit 2)) highestExpr) ∧
    releaseFields.2.2.1 = .isZero (.sub (degreeExpr maskExpr) (.lit 2)) ∧
    releaseFields.2.2.2.2.1 = .add (.var "addrBase") (.var "k") := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The source's cleanup guards, projected before the release branch. -/
def releaseGuards : Option (GPred × GPred × GPred) := do
  let d ← compactGadgets.find? (fun d ↦ d.name == "pplCompactLookup")
  match d.body with
  | .seq _ (.forRange _ _ _ (.seq _ (.forRange _ _ _
      (.ite p (.ite z (.ite h _ _) _) _)))) => some (p,z,h)
  | _ => none

/-- A release requires the selected mask bit, a completed lower subtree, and at
least two factors. In particular the source's saturating subtraction is explicit. -/
theorem release_guard_spelling :
    releaseGuards = some (.testBit (.var "m") (.var "k"),
      .isZero (.sub (.sub (.pow (.lit 2) (.var "k")) (.lit 1))
        (.mod (.var "m") (.pow (.lit 2) (.var "k")))),
      .nonzero (.sub (degreeExpr maskExpr) (.lit 1))) := rfl

/-- The nontrivial-monomial guard justifies subtracting two from the stack index. -/
theorem release_stack_lower_bound (aenv : ArrEnv) (env : VarEnv)
    (h : (GPred.nonzero (.sub (degreeExpr maskExpr) (.lit 1))).eval env aenv = true) :
    (GExpr.var "stackBase").eval env aenv ≤ releaseFields.1.eval env aenv := by
  rw [release_index_spelling.1]
  change ((degreeExpr maskExpr).eval env aenv - 1 != 0) = true at h
  change (GExpr.var "stackBase").eval env aenv ≤
    (GExpr.var "stackBase").eval env aenv + (degreeExpr maskExpr).eval env aenv - 2
  simp only [bne_iff_ne] at h
  omega

/-- An enabled cleanup really is the completed subtree rooted at bit `k`: its
lower bits are zero, bit `k` remains set, and at least two factors are present. -/
theorem release_completed_mask (aenv : ArrEnv) (env : VarEnv)
    (h : releaseGuards.map (fun ps ↦ ps.1.eval env aenv && ps.2.1.eval env aenv &&
      ps.2.2.eval env aenv) = some true) :
    let m := (GExpr.var "m").eval env aenv
    let k := (GExpr.var "k").eval env aenv
    let s := m - (2 ^ k - 1)
    s % 2 ^ k = 0 ∧ s.testBit k = true ∧ s ≤ m ∧
      2 ≤ (degreeExpr maskExpr).eval env aenv := by
  rw [release_guard_spelling] at h
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true] at h
  let m := (GExpr.var "m").eval env aenv
  let k := (GExpr.var "k").eval env aenv
  have hbit : m.testBit k = true := h.1.1
  have hrem : (2 ^ k - 1) - m % 2 ^ k = 0 := by
    have hz := h.1.2
    change ((2 ^ k - 1) - m % 2 ^ k == 0) = true at hz
    exact beq_iff_eq.mp hz
  have hdegree : 2 ≤ (degreeExpr maskExpr).eval env aenv := by
    have hd := h.2
    change ((degreeExpr maskExpr).eval env aenv - 1 != 0) = true at hd
    simp only [bne_iff_ne] at hd
    omega
  have hp := Nat.two_pow_pos k
  have hmod := Nat.mod_lt m hp
  have hrem' : m % 2 ^ k = 2 ^ k - 1 := by omega
  have heq := Nat.mod_add_div m (2 ^ k)
  have hs : m - (2 ^ k - 1) = 2 ^ k * (m / 2 ^ k) := by omega
  have hdiv : (m - (2 ^ k - 1)) / 2 ^ k = m / 2 ^ k := by
    rw [hs, Nat.mul_div_cancel_left _ hp]
  refine ⟨?_, ?_, Nat.sub_le .., hdegree⟩
  · rw [hs, Nat.mul_mod_right]
  · rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simpa only [Nat.testBit_eq_decide_div_mod_eq] using! hbit

/-- The physical indices of this source cell; only quantum operands receive `off`. -/
def releaseIndices (aenv : ArrEnv) (env : VarEnv) (off : Nat) : Nat × Nat × Nat × Nat :=
  (off + (if releaseFields.2.2.1.eval env aenv
    then releaseFields.2.2.2.1.eval env aenv else releaseFields.2.2.2.2.2.eval env aenv),
   off + releaseFields.2.2.2.2.1.eval env aenv,
   off + releaseFields.1.eval env aenv,
   releaseFields.2.1.eval env aenv)

/-- The actual parsed branch lowers to the existing proved release command. -/
theorem release_source_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    let v := releaseIndices aenv env off
    releaseBody.bind (fun body ↦ body.toBaseCom aenv dim env off) =
      some (relCell dim v.1 v.2.1 v.2.2.1 v.2.2.2 lamCZ) := by
  rw [release_source_shape]
  simp only [Option.bind_some, releaseIndices]
  by_cases hp : releaseFields.2.2.1.eval env aenv = true
  · simp [Circ.toBaseCom, hp, relCell, lamCZ, nexpr_eval, BaseUCom.controlled_Rz]
  · simp [Circ.toBaseCom, hp, relCell, lamCZ, nexpr_eval, BaseUCom.controlled_Rz]

/-- The source cell clears its AND-valued stack wire coherently and produces one
independent fair record. The output word and all other spectators remain intact. -/
theorem release_source_pair (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b q r : Nat) (hv : releaseIndices aenv env off = (a,b,q,r))
    (ha : a < dim) (hb : b < dim) (hq : q < dim) (hr : r < dim)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (har : a ≠ r) (hbr : b ≠ r) (hqr : q ≠ r)
    (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false)
    (hfv : f q = (f a && f b)) (hgv : g q = (g a && g b)) :
    ∃ C : BaseCom dim,
      releaseBody.bind (fun body ↦ body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (outerOf dim f g) = (1 / 2 : ℂ) •
        mix dim [r] (outerOf dim (update f q false) (update g q false)) := by
  refine ⟨relCell dim a b q r lamCZ, ?_, ?_⟩
  · simpa only [hv] using! release_source_lower dim aenv env off
  · rw [release_cell_pair dim a b q r ha hb hq hr hab haq hbq har hbr hqr
      f g hfr hgr hfv hgv]
    exact fresh_record_pair_mix dim r hr (update f q false) (update g q false)
      (by simp [update, Ne.symm hqr, hfr]) (by simp [update, Ne.symm hqr, hgr])

/-- The full finite complex-amplitude family, including its off-diagonal terms,
passes through this parsed source cell. No normalized or injective family is required. -/
theorem release_source_family {ι : Type} (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off a b q r : Nat) (hv : releaseIndices aenv env off = (a,b,q,r))
    (ha : a < dim) (hb : b < dim) (hq : q < dim) (hr : r < dim)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (har : a ≠ r) (hbr : b ≠ r) (hqr : q ≠ r)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hrec : ∀ x ∈ S, F x r = false)
    (hval : ∀ x ∈ S, F x q = (F x a && F x b)) :
    ∃ C : BaseCom dim,
      releaseBody.bind (fun body ↦ body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (superOf dim S α F) = (1 / 2 : ℂ) •
        mix dim [r] (superOf dim S α (fun x ↦ update (F x) q false)) := by
  classical
  refine ⟨relCell dim a b q r lamCZ, ?_, ?_⟩
  · simpa only [hv] using! release_source_lower dim aenv env off
  · let M : DensityMat dim →ₗ[ℂ] DensityMat dim :=
      { toFun := mix dim [r]
        map_add' := mix_add dim [r]
        map_smul' := fun c ρ ↦ by simpa only [RingHom.id_apply] using! mix_smul dim [r] c ρ }
    change c_eval _ (superOf dim S α F) =
      (1 / 2 : ℂ) • M (superOf dim S α (fun x ↦ update (F x) q false))
    simp only [superOf, c_eval_finset_sum, c_eval_smul, map_sum, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨C, hC, hp⟩ := release_source_pair dim aenv env off a b q r hv
      ha hb hq hr hab haq hbq har hbr hqr (F x) (F y)
      (hrec x hx) (hrec y hy) (hval x hx) (hval y hy)
    have he : C = relCell dim a b q r lamCZ := by
      have hl := release_source_lower dim aenv env off
      simp only [hv] at hl
      rw [hC] at hl
      exact Option.some.inj hl
    rw [he] at hp
    rw [hp]
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, mul_comm]

/-- Earlier independent records remain in the state. The newly produced record is
appended to that ledger, while only the released stack cell changes. -/
theorem release_source_old_records {ι : Type} (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off a b q r : Nat) (hv : releaseIndices aenv env off = (a,b,q,r))
    (ha : a < dim) (hb : b < dim) (hq : q < dim) (hr : r < dim)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (har : a ≠ r) (hbr : b ≠ r) (hqr : q ≠ r)
    (old : List Nat)
    (hold : ∀ u ∈ old, u < dim ∧ u ≠ a ∧ u ≠ b ∧ u ≠ q ∧ u ≠ r)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hrec : ∀ x ∈ S, F x r = false)
    (hval : ∀ x ∈ S, F x q = (F x a && F x b)) :
    ∃ C : BaseCom dim,
      releaseBody.bind (fun body ↦ body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (mix dim old (superOf dim S α F)) = (1 / 2 : ℂ) •
        mix dim (old ++ [r]) (superOf dim S α (fun x ↦ update (F x) q false)) := by
  refine ⟨relCell dim a b q r lamCZ, ?_, ?_⟩
  · simpa only [hv] using! release_source_lower dim aenv env off
  · apply family_channel_mix dim (relCell dim a b q r lamCZ)
      (fun (_ : ι) f ↦ f r = false ∧ f q = (f a && f b))
      (fun f ↦ update f q false) (1 / 2 : ℂ) [r] old S α
    · intro G hG
      obtain ⟨C, hC, hstep⟩ := release_source_family dim aenv env off a b q r hv
        ha hb hq hr hab haq hbq har hbr hqr S α G
        (fun x hx ↦ (hG x hx).1) (fun x hx ↦ (hG x hx).2)
      have hl := release_source_lower dim aenv env off
      simp only [hv] at hl
      rw [hC] at hl
      rw [Option.some.inj hl] at hstep
      exact hstep
    · intro u hu
      obtain ⟨hud, hua, hub, huq, hur⟩ := hold u hu
      refine ⟨hud, ?_, ?_⟩
      · intro x hx f hf
        simpa only [update_neq _ _ _ _ hua.symm, update_neq _ _ _ _ hub.symm,
          update_neq _ _ _ _ huq.symm, update_neq _ _ _ _ hur.symm] using! hf
      · intro f
        rw [update_neq _ _ _ _ huq]
        exact update_comm f u q (!(f u)) false huq
    · exact fun x hx ↦ ⟨hrec x hx, hval x hx⟩

/-- A classical history may carry its own complex pending phases. The release keeps
each history's amplitudes and spectators, without assuming those phases have already
been canceled. This includes mixtures whose old records are correlated with data. -/
theorem release_source_history_mixture {ι β : Type} (dim : Nat) (aenv : ArrEnv)
    (env : VarEnv) (off a b q r : Nat)
    (hv : releaseIndices aenv env off = (a,b,q,r))
    (ha : a < dim) (hb : b < dim) (hq : q < dim) (hr : r < dim)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (har : a ≠ r) (hbr : b ≠ r) (hqr : q ≠ r)
    (B : Finset β) (weight : β → ℂ) (S : Finset ι)
    (α : β → ι → ℂ) (F : β → ι → Nat → Bool)
    (hrec : ∀ z ∈ B, ∀ x ∈ S, F z x r = false)
    (hval : ∀ z ∈ B, ∀ x ∈ S, F z x q = (F z x a && F z x b)) :
    ∃ C : BaseCom dim,
      releaseBody.bind (fun body ↦ body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (∑ z ∈ B, weight z • superOf dim S (α z) (F z)) =
        ∑ z ∈ B, weight z • ((1 / 2 : ℂ) •
          mix dim [r] (superOf dim S (α z) (fun x ↦ update (F z x) q false))) := by
  classical
  refine ⟨relCell dim a b q r lamCZ, ?_, ?_⟩
  · simpa only [hv] using! release_source_lower dim aenv env off
  · rw [c_eval_finset_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [c_eval_smul]
    obtain ⟨C, hC, hc⟩ := release_source_family dim aenv env off a b q r hv
      ha hb hq hr hab haq hbq har hbr hqr S (α z) (F z) (hrec z hz) (hval z hz)
    have hl := release_source_lower dim aenv env off
    simp only [hv] at hl
    rw [hC] at hl
    rw [Option.some.inj hl] at hc
    rw [hc]

#verify_clean pinnacle_compact_lookup_is_shared
#verify_clean release_source_shape
#verify_clean release_index_spelling
#verify_clean release_guard_spelling
#verify_clean release_stack_lower_bound
#verify_clean release_completed_mask
#verify_clean release_source_lower
#verify_clean release_source_pair
#verify_clean release_source_family
#verify_clean release_source_old_records
#verify_clean release_source_history_mixture

/-- Both source binders select the identical shared fanout definition. -/
theorem compact_fanout_is_shared :
    compactGadgets.find? (fun d ↦ d.name == "pplWordFanout") =
      FormalRV.QParamSpec.CorpusArithResourceSmall.pplG.find?
        (fun d ↦ d.name == "pplWordFanout") := rfl

#verify_clean compact_fanout_is_shared

/-- Two enabled source cleanup sites that release the same mask are the same site.
This is independent of the temporal order in which their records are written. -/
theorem release_source_site_unique
    (aenv₁ aenv₂ : ArrEnv) (env₁ env₂ : VarEnv)
    (h₁ : releaseGuards.map (fun ps ↦ ps.1.eval env₁ aenv₁ && ps.2.1.eval env₁ aenv₁ &&
      ps.2.2.eval env₁ aenv₁) = some true)
    (h₂ : releaseGuards.map (fun ps ↦ ps.1.eval env₂ aenv₂ && ps.2.1.eval env₂ aenv₂ &&
      ps.2.2.eval env₂ aenv₂) = some true)
    (heq : (GExpr.var "m").eval env₁ aenv₁ - (2 ^ (GExpr.var "k").eval env₁ aenv₁ - 1) =
      (GExpr.var "m").eval env₂ aenv₂ - (2 ^ (GExpr.var "k").eval env₂ aenv₂ - 1)) :
    (GExpr.var "m").eval env₁ aenv₁ = (GExpr.var "m").eval env₂ aenv₂ ∧
      (GExpr.var "k").eval env₁ aenv₁ = (GExpr.var "k").eval env₂ aenv₂ := by
  let m₁ := (GExpr.var "m").eval env₁ aenv₁
  let m₂ := (GExpr.var "m").eval env₂ aenv₂
  let k₁ := (GExpr.var "k").eval env₁ aenv₁
  let k₂ := (GExpr.var "k").eval env₂ aenv₂
  obtain ⟨hz₁, hb₁, _, _⟩ := release_completed_mask aenv₁ env₁ h₁
  obtain ⟨hz₂, hb₂, _, _⟩ := release_completed_mask aenv₂ env₂ h₂
  change (m₁ - (2 ^ k₁ - 1)) % 2 ^ k₁ = 0 at hz₁
  change (m₂ - (2 ^ k₂ - 1)) % 2 ^ k₂ = 0 at hz₂
  change (m₁ - (2 ^ k₁ - 1)).testBit k₁ = true at hb₁
  change (m₂ - (2 ^ k₂ - 1)).testBit k₂ = true at hb₂
  change m₁ - (2 ^ k₁ - 1) = m₂ - (2 ^ k₂ - 1) at heq
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hzero := congrArg (fun n : Nat ↦ n.testBit k₁) hz₂
      simp only [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and,
        Nat.zero_testBit] at hzero
      rw [← heq, hb₁] at hzero
      cases hzero
    · have hzero := congrArg (fun n : Nat ↦ n.testBit k₂) hz₁
      simp only [Nat.testBit_mod_two_pow, decide_eq_true hgt, Bool.true_and,
        Nat.zero_testBit] at hzero
      rw [heq, hb₂] at hzero
      cases hzero
  have hpos : 0 < m₁ - (2 ^ k₁ - 1) := by
    by_contra h
    have hz : m₁ - (2 ^ k₁ - 1) = 0 := by omega
    rw [hz, Nat.zero_testBit] at hb₁
    cases hb₁
  change m₁ = m₂ ∧ k₁ = k₂
  exact ⟨by rw [hk] at heq hpos; omega, hk⟩

#verify_clean release_source_site_unique

/-- All source indices, including the fixed 16-term highest-bit expression, are interpreted. -/
theorem release_record_log2 (aenv : ArrEnv) (env : VarEnv)
    (hm : (GExpr.var "m").eval env aenv < 2 ^ 16) :
    releaseFields.2.1.eval env aenv =
      (GExpr.var "cb").eval env aenv +
        (((GExpr.var "m").eval env aenv - (2 ^ (GExpr.var "k").eval env aenv - 1)) -
          2 - ((GExpr.var "m").eval env aenv).log2) := by
  have one_sub_div_indicator (a b : Nat) (hb : 0 < b) :
      1 - a / b = if a < b then 1 else 0 := by
    split_ifs with h
    · rw [Nat.div_eq_of_lt h]
    · have hd : 1 ≤ a / b := Nat.div_pos (by omega) hb
      omega
  let m := (GExpr.var "m").eval env aenv
  let k := (GExpr.var "k").eval env aenv
  let cb := (GExpr.var "cb").eval env aenv
  have hh :
      ((1 - 1 / (m + 1)) + (1 - 2 / (m + 1)) + (1 - 4 / (m + 1)) +
        (1 - 8 / (m + 1)) + (1 - 16 / (m + 1)) + (1 - 32 / (m + 1)) +
        (1 - 64 / (m + 1)) + (1 - 128 / (m + 1)) + (1 - 256 / (m + 1)) +
        (1 - 512 / (m + 1)) + (1 - 1024 / (m + 1)) + (1 - 2048 / (m + 1)) +
        (1 - 4096 / (m + 1)) + (1 - 8192 / (m + 1)) + (1 - 16384 / (m + 1)) +
        (1 - 32768 / (m + 1))) - 1 = m.log2 := by
    by_cases hm0 : m = 0
    · norm_num [hm0]
    have hl : m.log2 < 16 := (Nat.log2_lt hm0).2 hm
    have hlow := Nat.log2_self_le hm0
    have hhigh := Nat.lt_log2_self (n := m)
    interval_cases hlog : m.log2 <;>
      norm_num [hlog] at hlow hhigh ⊢ <;>
      simp (disch := omega) only [one_sub_div_indicator, ite_eq_left, ite_eq_right]
  change cb + ((m - (2 ^ k - 1) - 2) -
    (((1 - 1 / (m + 1)) + (1 - 2 / (m + 1)) + (1 - 4 / (m + 1)) +
      (1 - 8 / (m + 1)) + (1 - 16 / (m + 1)) + (1 - 32 / (m + 1)) +
      (1 - 64 / (m + 1)) + (1 - 128 / (m + 1)) + (1 - 256 / (m + 1)) +
      (1 - 512 / (m + 1)) + (1 - 1024 / (m + 1)) + (1 - 2048 / (m + 1)) +
      (1 - 4096 / (m + 1)) + (1 - 8192 / (m + 1)) + (1 - 16384 / (m + 1)) +
      (1 - 32768 / (m + 1))) - 1)) = cb + (m - (2 ^ k - 1) - 2 - m.log2)
  rw [hh]

/-- The source's enabled degree guard excludes every power-of-two completed mask. -/
theorem release_completed_mask_nonpower (aenv : ArrEnv) (env : VarEnv)
    (h : releaseGuards.map (fun ps ↦ ps.1.eval env aenv && ps.2.1.eval env aenv &&
      ps.2.2.eval env aenv) = some true)
    (hm : (GExpr.var "m").eval env aenv < 2 ^ 16) :
    let s := (GExpr.var "m").eval env aenv -
      (2 ^ (GExpr.var "k").eval env aenv - 1)
    0 < s ∧ 2 ^ s.log2 ≠ s := by
  let s := (GExpr.var "m").eval env aenv -
    (2 ^ (GExpr.var "k").eval env aenv - 1)
  obtain ⟨_, hbit, hsm, hdegree⟩ := release_completed_mask aenv env h
  have hspos : 0 < s := by
    by_contra hzero
    have hz : s = 0 := by omega
    change s.testBit _ = true at hbit
    rw [hz, Nat.zero_testBit] at hbit
    cases hbit
  refine ⟨hspos, ?_⟩
  intro hp
  have hswidth : s.log2 < 16 := (Nat.log2_lt (by omega)).2 (by
    change s ≤ _ at hsm
    omega)
  change 2 ≤ (s / 1) % 2 + (s / 2) % 2 + (s / 4) % 2 + (s / 8) % 2 +
    (s / 16) % 2 + (s / 32) % 2 + (s / 64) % 2 + (s / 128) % 2 +
    (s / 256) % 2 + (s / 512) % 2 + (s / 1024) % 2 + (s / 2048) % 2 +
    (s / 4096) % 2 + (s / 8192) % 2 + (s / 16384) % 2 + (s / 32768) % 2 at hdegree
  change 2 ^ s.log2 = s at hp
  rw [← hp] at hdegree
  interval_cases hlog : s.log2 <;> norm_num [hlog] at hdegree

#verify_clean release_record_log2
#verify_clean release_completed_mask_nonpower

/-- Clearing a completed low subtree does not change its highest set bit. -/
theorem release_completed_mask_log2 (aenv : ArrEnv) (env : VarEnv)
    (h : releaseGuards.map (fun ps ↦ ps.1.eval env aenv && ps.2.1.eval env aenv &&
      ps.2.2.eval env aenv) = some true) :
    ((GExpr.var "m").eval env aenv -
      (2 ^ (GExpr.var "k").eval env aenv - 1)).log2 =
        ((GExpr.var "m").eval env aenv).log2 := by
  let m := (GExpr.var "m").eval env aenv
  let k := (GExpr.var "k").eval env aenv
  let s := m - (2 ^ k - 1)
  obtain ⟨_, hbit, hsm, _⟩ := release_completed_mask aenv env h
  change s.testBit k = true at hbit
  change s ≤ m at hsm
  have hbound : 2 ^ k ≤ s := by
    by_contra hlt
    have hz := Nat.testBit_lt_two_pow (show s < 2 ^ k by omega)
    rw [hbit] at hz
    cases hz
  have hpos := Nat.two_pow_pos k
  have hmpos : m ≠ 0 := by omega
  rw [release_guard_spelling] at h
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true] at h
  have hrem : (2 ^ k - 1) - m % 2 ^ k = 0 := by
    have hz := h.1.2
    change ((2 ^ k - 1) - m % 2 ^ k == 0) = true at hz
    exact beq_iff_eq.mp hz
  have hmod := Nat.mod_lt m hpos
  have hrem' : m % 2 ^ k = 2 ^ k - 1 := by omega
  have heq := Nat.mod_add_div m (2 ^ k)
  have hs : s = m / 2 ^ k * 2 ^ k := by
    rw [Nat.mul_comm]
    dsimp only [s]
    omega
  have hquot : m / 2 ^ k ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at hs
    omega
  have hmul : ∀ j : Nat, (m / 2 ^ k * 2 ^ j).log2 = (m / 2 ^ k).log2 + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
        Nat.log2_two_mul (Nat.mul_ne_zero hquot (Nat.two_pow_pos j).ne')]
      omega
  change s.log2 = m.log2
  rw [hs, hmul]
  have hlog : (m / 2 ^ k).log2 = m.log2 - k := by
    simp only [Nat.log2_eq_log_two, Nat.log_div_base_pow]
  rw [hlog]
  exact Nat.sub_add_cancel ((Nat.le_log2 hmpos).2 (by omega))

#verify_clean release_completed_mask_log2

/-- Equal source records at enabled cleanup sites imply that the sites themselves agree. -/
theorem release_source_record_injective
    (aenv₁ aenv₂ : ArrEnv) (env₁ env₂ : VarEnv)
    (h₁ : releaseGuards.map (fun ps ↦ ps.1.eval env₁ aenv₁ && ps.2.1.eval env₁ aenv₁ &&
      ps.2.2.eval env₁ aenv₁) = some true)
    (h₂ : releaseGuards.map (fun ps ↦ ps.1.eval env₂ aenv₂ && ps.2.1.eval env₂ aenv₂ &&
      ps.2.2.eval env₂ aenv₂) = some true)
    (hm₁ : (GExpr.var "m").eval env₁ aenv₁ < 2 ^ 16)
    (hm₂ : (GExpr.var "m").eval env₂ aenv₂ < 2 ^ 16)
    (hcb : (GExpr.var "cb").eval env₁ aenv₁ = (GExpr.var "cb").eval env₂ aenv₂)
    (hr : releaseFields.2.1.eval env₁ aenv₁ = releaseFields.2.1.eval env₂ aenv₂) :
    (GExpr.var "m").eval env₁ aenv₁ = (GExpr.var "m").eval env₂ aenv₂ ∧
      (GExpr.var "k").eval env₁ aenv₁ = (GExpr.var "k").eval env₂ aenv₂ := by
  let s₁ := (GExpr.var "m").eval env₁ aenv₁ -
    (2 ^ (GExpr.var "k").eval env₁ aenv₁ - 1)
  let s₂ := (GExpr.var "m").eval env₂ aenv₂ -
    (2 ^ (GExpr.var "k").eval env₂ aenv₂ - 1)
  obtain ⟨hs₁, hnp₁⟩ := release_completed_mask_nonpower aenv₁ env₁ h₁ hm₁
  obtain ⟨hs₂, hnp₂⟩ := release_completed_mask_nonpower aenv₂ env₂ h₂ hm₂
  change 0 < s₁ at hs₁
  change 0 < s₂ at hs₂
  change 2 ^ s₁.log2 ≠ s₁ at hnp₁
  change 2 ^ s₂.log2 ≠ s₂ at hnp₂
  have hr₁ := release_record_log2 aenv₁ env₁ hm₁
  have hr₂ := release_record_log2 aenv₂ env₂ hm₂
  rw [← release_completed_mask_log2 aenv₁ env₁ h₁] at hr₁
  rw [← release_completed_mask_log2 aenv₂ env₂ h₂] at hr₂
  change releaseFields.2.1.eval env₁ aenv₁ =
    (GExpr.var "cb").eval env₁ aenv₁ + (s₁ - 2 - s₁.log2) at hr₁
  change releaseFields.2.1.eval env₂ aenv₂ =
    (GExpr.var "cb").eval env₂ aenv₂ + (s₂ - 2 - s₂.log2) at hr₂
  have hrank : s₁ - 2 - s₁.log2 = s₂ - 2 - s₂.log2 := by omega
  have hs : s₁ = s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := recordRank_strict hs₁ hlt hnp₁ hnp₂
      dsimp only [recordRank] at this
      omega
    · have := recordRank_strict hs₂ hgt hnp₂ hnp₁
      dsimp only [recordRank] at this
      omega
  exact release_source_site_unique aenv₁ aenv₂ env₁ env₂ h₁ h₂ hs

/-- Every record expression stays in the source's declared compact record allocation. -/
theorem release_source_record_bounds (aenv : ArrEnv) (env : VarEnv)
    (hwlo : 2 ≤ (GExpr.var "w").eval env aenv)
    (hwhi : (GExpr.var "w").eval env aenv ≤ 16)
    (hm : (GExpr.var "m").eval env aenv < 2 ^ (GExpr.var "w").eval env aenv) :
    (GExpr.var "cb").eval env aenv ≤ releaseFields.2.1.eval env aenv ∧
      releaseFields.2.1.eval env aenv < (GExpr.var "cb").eval env aenv +
        (2 ^ (GExpr.var "w").eval env aenv - (GExpr.var "w").eval env aenv - 1) := by
  let m := (GExpr.var "m").eval env aenv
  let k := (GExpr.var "k").eval env aenv
  let w := (GExpr.var "w").eval env aenv
  change m < 2 ^ w at hm
  have hm16 : m < 2 ^ 16 := lt_of_lt_of_le hm
    (Nat.pow_le_pow_right (by decide : 0 < 2) hwhi)
  rw [release_record_log2 aenv env hm16]
  have hmono := sub_log2_monotone (show m ≤ 2 ^ w - 1 by omega)
  dsimp only at hmono
  have hmask : m - (2 ^ k - 1) ≤ m := Nat.sub_le ..
  change 2 ≤ w at hwlo
  change w ≤ 16 at hwhi
  have htoplog : (2 ^ w - 1).log2 = w - 1 := by
    interval_cases w <;> decide
  rw [htoplog] at hmono
  change (GExpr.var "cb").eval env aenv ≤
      (GExpr.var "cb").eval env aenv + (m - (2 ^ k - 1) - 2 - m.log2) ∧
    (GExpr.var "cb").eval env aenv + (m - (2 ^ k - 1) - 2 - m.log2) <
      (GExpr.var "cb").eval env aenv + (2 ^ w - w - 1)
  interval_cases w <;> norm_num at hmono ⊢ <;> omega

#verify_clean release_source_record_injective
#verify_clean release_source_record_bounds

/-- The actual fixed-width degree guard is the existing population-count predicate. -/
theorem release_degree_guard_popc (aenv : ArrEnv) (env : VarEnv) :
    releaseGuards.map (fun ps ↦ ps.2.2.eval env aenv) =
      some (decide (2 ≤ popcN ((GExpr.var "m").eval env aenv -
        (2 ^ (GExpr.var "k").eval env aenv - 1)) 16)) := by
  have heq (n : Nat) : (n - 1 != 0) = decide (2 ≤ n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    omega
  let s := (GExpr.var "m").eval env aenv -
    (2 ^ (GExpr.var "k").eval env aenv - 1)
  have hb (x j : Nat) : (if x.testBit j then 1 else 0) = x / 2 ^ j % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm := Nat.mod_lt (x / 2 ^ j) (by decide : 0 < 2)
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  have hp0 (x : Nat) : popcN x 16 =
      x / 1 % 2 + x / 2 % 2 + x / 4 % 2 + x / 8 % 2 +
        x / 16 % 2 + x / 32 % 2 + x / 64 % 2 + x / 128 % 2 +
        x / 256 % 2 + x / 512 % 2 + x / 1024 % 2 + x / 2048 % 2 +
        x / 4096 % 2 + x / 8192 % 2 + x / 16384 % 2 + x / 32768 % 2 := by
    rw [popcN_eq_list_sum]
    change ([
      if x.testBit 0 then 1 else 0, if x.testBit 1 then 1 else 0,
      if x.testBit 2 then 1 else 0, if x.testBit 3 then 1 else 0,
      if x.testBit 4 then 1 else 0, if x.testBit 5 then 1 else 0,
      if x.testBit 6 then 1 else 0, if x.testBit 7 then 1 else 0,
      if x.testBit 8 then 1 else 0, if x.testBit 9 then 1 else 0,
      if x.testBit 10 then 1 else 0, if x.testBit 11 then 1 else 0,
      if x.testBit 12 then 1 else 0, if x.testBit 13 then 1 else 0,
      if x.testBit 14 then 1 else 0, if x.testBit 15 then 1 else 0].sum : Nat) = _
    simp only [List.sum_cons, List.sum_nil, hb]
    norm_num only
    omega
  have hp := hp0 s
  refine (congrArg (fun ps : Option (GPred × GPred × GPred) ↦
    ps.map (fun ps ↦ ps.2.2.eval env aenv)) release_guard_spelling).trans ?_
  apply congrArg some
  change (s / 1 % 2 + s / 2 % 2 + s / 4 % 2 + s / 8 % 2 +
      s / 16 % 2 + s / 32 % 2 + s / 64 % 2 + s / 128 % 2 +
      s / 256 % 2 + s / 512 % 2 + s / 1024 % 2 + s / 2048 % 2 +
      s / 4096 % 2 + s / 8192 % 2 + s / 16384 % 2 + s / 32768 % 2 - 1 != 0) =
    decide (2 ≤ popcN s 16)
  rw [← hp]
  exact heq (popcN s 16)

#verify_clean release_degree_guard_popc

/-- A mask with lowest selected bit `k` reaches the source's enabled cleanup at
`s + 2^k - 1`. This endpoint remains inside the outer loop, and the existing rank
theorems identify its record. The population-count premise says only that the mask
is nontrivial; it is not a channel-correctness or whole-traversal premise. -/
theorem release_source_at_endpoint (aenv : ArrEnv) (env : VarEnv) (s k w : Nat)
    (hw : w ≤ 16) (hk : k < w) (hs : s < 2 ^ w)
    (hzero : s % 2 ^ k = 0) (hbit : s.testBit k = true) (hdeg : 2 ≤ popcN s 16)
    (hem : (GExpr.var "m").eval env aenv = s + (2 ^ k - 1))
    (hek : (GExpr.var "k").eval env aenv = k) :
    1 ≤ (GExpr.var "m").eval env aenv ∧ (GExpr.var "m").eval env aenv < 2 ^ w ∧
      releaseGuards.map (fun ps ↦ ps.1.eval env aenv && ps.2.1.eval env aenv &&
        ps.2.2.eval env aenv) = some true ∧
      (GExpr.var "m").eval env aenv - (2 ^ (GExpr.var "k").eval env aenv - 1) = s ∧
      releaseFields.2.1.eval env aenv = (GExpr.var "cb").eval env aenv + recordRank s := by
  have hp := Nat.two_pow_pos k
  have hsp : 0 < s := by
    by_contra hz
    have he : s = 0 := Nat.eq_zero_of_not_pos hz
    rw [he, Nat.zero_testBit] at hbit
    cases hbit
  have hmul : s / 2 ^ k * 2 ^ k = s := by
    have h := Nat.mod_add_div s (2 ^ k)
    rw [hzero, Nat.zero_add, Nat.mul_comm] at h
    exact h
  have hpows : 2 ^ (w - k) * 2 ^ k = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have hquot : s / 2 ^ k < 2 ^ (w - k) := by
    apply (Nat.mul_lt_mul_right hp).mp
    rw [hmul, hpows]
    exact hs
  have hbound := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hquot)
  rw [Nat.succ_mul, hmul, hpows] at hbound
  have hend : s + (2 ^ k - 1) < 2 ^ w := by
    clear hdeg
    omega
  have hrem : (s + (2 ^ k - 1)) % 2 ^ k = 2 ^ k - 1 := by
    simp only [Nat.add_mod, hzero, Nat.zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt hp (by decide : 0 < 1))]
  have hdiv : (s + (2 ^ k - 1)) / 2 ^ k = s / 2 ^ k := by
    conv_lhs => rw [← hmul]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp,
      Nat.div_eq_of_lt (Nat.sub_lt hp (by decide : 0 < 1)), Nat.zero_add]
  have hbit' : (s + (2 ^ k - 1)).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simpa only [Nat.testBit_eq_decide_div_mod_eq] using! hbit
  have hmask : (GExpr.var "m").eval env aenv -
      (2 ^ (GExpr.var "k").eval env aenv - 1) = s := by
    rw [hem, hek, Nat.add_sub_cancel]
  have hd := release_degree_guard_popc aenv env
  rw [hmask, decide_eq_true hdeg] at hd
  have hguard : releaseGuards.map (fun ps ↦ ps.1.eval env aenv &&
      ps.2.1.eval env aenv && ps.2.2.eval env aenv) = some true := by
    refine (congrArg (fun ps : Option (GPred × GPred × GPred) ↦
      ps.map (fun ps ↦ ps.1.eval env aenv && ps.2.1.eval env aenv &&
        ps.2.2.eval env aenv)) release_guard_spelling).trans ?_
    have hdmap := congrArg (fun ps : Option (GPred × GPred × GPred) ↦
      ps.map (fun ps ↦ ps.2.2.eval env aenv)) release_guard_spelling
    have hdval := Option.some.inj (hdmap.symm.trans hd)
    apply congrArg some
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, hdval⟩
    · change ((GExpr.var "m").eval env aenv).testBit
        ((GExpr.var "k").eval env aenv) = true
      rw [hem, hek]
      exact hbit'
    · change ((2 ^ (GExpr.var "k").eval env aenv - 1) -
        (GExpr.var "m").eval env aenv % 2 ^ (GExpr.var "k").eval env aenv == 0) = true
      rw [hem, hek, hrem]
      simp
  refine ⟨?_, by rw [hem]; exact hend, hguard, hmask, ?_⟩
  · rw [hem]
    exact le_trans hsp (Nat.le_add_right s (2 ^ k - 1))
  · have hm16 : (GExpr.var "m").eval env aenv < 2 ^ 16 := by
      rw [hem]
      exact lt_of_lt_of_le hend (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    rw [release_record_log2 aenv env hm16,
      ← release_completed_mask_log2 aenv env hguard, hmask]
    rfl

#verify_clean release_source_at_endpoint

open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisForget
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Shor.ProgramAdapters.BaseComFold
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_sweep_pair)

/-- Bounds are projected from the same parsed nested loops as the release body. -/
def traversalFrame : Option (GExpr × GExpr × GExpr × GExpr) := do
  let d ← compactGadgets.find? (fun d ↦ d.name == "pplCompactLookup")
  match d.body with
  | .seq _ (.forRange "m" ml mh (.seq _ (.forRange "k" kl kh _))) =>
      some (ml, mh, kl, kh)
  | _ => none

theorem traversal_frame_spelling :
    traversalFrame = some (.lit 1, .pow (.lit 2) (.var "w"), .lit 0, .var "w") := rfl

/-- The source environment at one trip, with the inner binder shadowing the outer one. -/
def traversalEnv (env : VarEnv) (p : Nat × Nat) : VarEnv :=
  ("k", p.2) :: ("m", p.1) :: env

/-- The actual nested-loop order before applying its parsed cleanup guards. -/
def traversalGrid (aenv : ArrEnv) (env : VarEnv) : List (Nat × Nat) :=
  match traversalFrame with
  | none => []
  | some bounds =>
    (List.range (bounds.2.1.eval env aenv - bounds.1.eval env aenv)).flatMap fun i ↦
      let m := bounds.1.eval env aenv + i
      let menv := ("m", m) :: env
      (List.range (bounds.2.2.2.eval menv aenv - bounds.2.2.1.eval menv aenv)).map
        (fun j ↦ (m, bounds.2.2.1.eval menv aenv + j))

/-- Selection uses all three actual source guards, including the degree guard. -/
def cleanupEnabled (aenv : ArrEnv) (env : VarEnv) (k : Nat) : Bool :=
  (releaseGuards.map fun ps ↦ ps.1.eval (("k", k) :: env) aenv &&
    ps.2.1.eval (("k", k) :: env) aenv && ps.2.2.eval (("k", k) :: env) aenv).getD false

def traversalEnabled (aenv : ArrEnv) (env : VarEnv) (p : Nat × Nat) : Bool :=
  cleanupEnabled aenv (("m", p.1) :: env) p.2

def traversalSites (aenv : ArrEnv) (env : VarEnv) : List (Nat × Nat) :=
  (traversalGrid aenv env).filter (traversalEnabled aenv env)

/-- Records are evaluated from the measurement destination itself. -/
def traversalRecord (aenv : ArrEnv) (env : VarEnv) (p : Nat × Nat) : Nat :=
  releaseFields.2.1.eval (traversalEnv env p) aenv

theorem traversal_grid_spelling (aenv : ArrEnv) (env : VarEnv) :
    traversalGrid aenv env =
      (List.range (2 ^ (GExpr.var "w").eval env aenv - 1)).flatMap
        (fun i ↦ (List.range ((GExpr.var "w").eval env aenv)).map (fun k ↦ (1 + i, k))) := by
  rw [traversalGrid, traversal_frame_spelling]
  change (List.range (2 ^ (GExpr.var "w").eval env aenv - 1)).flatMap
    (fun i ↦ (List.range ((GExpr.var "w").eval env aenv - 0)).map
      (fun k ↦ (1 + i, 0 + k))) = _
  simp only [Nat.sub_zero, Nat.zero_add]

theorem traversal_enabled_iff (aenv : ArrEnv) (env : VarEnv) (p : Nat × Nat) :
    traversalEnabled aenv env p = true ↔
      releaseGuards.map (fun ps ↦ ps.1.eval (traversalEnv env p) aenv &&
        ps.2.1.eval (traversalEnv env p) aenv &&
          ps.2.2.eval (traversalEnv env p) aenv) = some true := by
  change (releaseGuards.map (fun ps ↦ ps.1.eval (traversalEnv env p) aenv &&
    ps.2.1.eval (traversalEnv env p) aenv && ps.2.2.eval (traversalEnv env p) aenv)).getD
    false = true ↔ _
  cases h : releaseGuards.map (fun ps ↦ ps.1.eval (traversalEnv env p) aenv &&
    ps.2.1.eval (traversalEnv env p) aenv && ps.2.2.eval (traversalEnv env p) aenv) <;>
    simp

theorem mem_traversal_sites (aenv : ArrEnv) (env : VarEnv) (p : Nat × Nat) :
    p ∈ traversalSites aenv env ↔
      1 ≤ p.1 ∧ p.1 < 2 ^ (GExpr.var "w").eval env aenv ∧
        p.2 < (GExpr.var "w").eval env aenv ∧ traversalEnabled aenv env p = true := by
  rcases p with ⟨m, k⟩
  rw [traversalSites, List.mem_filter, traversal_grid_spelling]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, hi, k, hk, hmk, he⟩, hguard⟩
    exact ⟨by omega, by omega, by omega, hguard⟩
  · rintro ⟨hm, hmb, hk, hguard⟩
    refine ⟨⟨m - 1, by omega, k, hk, by omega, rfl⟩, hguard⟩

/-- The filtered execution order stays lexicographic in the source loop counters. -/
theorem traversal_sites_order (aenv : ArrEnv) (env : VarEnv) :
    (traversalSites aenv env).Pairwise
      (fun p q ↦ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := by
  apply List.Pairwise.filter
  rw [traversal_grid_spelling]
  refine List.pairwise_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun {_ _} h ↦ Or.inr ⟨rfl, h⟩) List.pairwise_lt_range)
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro i j hij p hp q hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hq
    exact Or.inl (by omega)

/-- The complete chronological ledger has no repeated destination. It need not be sorted. -/
theorem traversal_records_nodup (aenv : ArrEnv) (env : VarEnv)
    (hw : (GExpr.var "w").eval env aenv ≤ 16) :
    ((traversalSites aenv env).map (traversalRecord aenv env)).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (traversal_sites_order aenv env)
  intro p q hp hq hord heq
  obtain ⟨_, hpm, _, hpe⟩ := (mem_traversal_sites aenv env p).mp hp
  obtain ⟨_, hqm, _, hqe⟩ := (mem_traversal_sites aenv env q).mp hq
  have hp16 : (GExpr.var "m").eval (traversalEnv env p) aenv < 2 ^ 16 :=
    lt_of_lt_of_le hpm (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have hq16 : (GExpr.var "m").eval (traversalEnv env q) aenv < 2 ^ 16 :=
    lt_of_lt_of_le hqm (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have he := release_source_record_injective aenv aenv
    (traversalEnv env p) (traversalEnv env q)
    ((traversal_enabled_iff aenv env p).mp hpe)
    ((traversal_enabled_iff aenv env q).mp hqe) hp16 hq16 rfl heq
  change p.1 = q.1 ∧ p.2 = q.2 at he
  rcases hord with h | ⟨h, hk⟩ <;> omega

theorem traversal_records_in_band (aenv : ArrEnv) (env : VarEnv)
    (hwlo : 2 ≤ (GExpr.var "w").eval env aenv)
    (hwhi : (GExpr.var "w").eval env aenv ≤ 16)
    (r : Nat) (hr : r ∈ (traversalSites aenv env).map (traversalRecord aenv env)) :
    (GExpr.var "cb").eval env aenv ≤ r ∧
      r < (GExpr.var "cb").eval env aenv +
        (2 ^ (GExpr.var "w").eval env aenv - (GExpr.var "w").eval env aenv - 1) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  have hp' := (mem_traversal_sites aenv env p).mp hp
  exact release_source_record_bounds aenv (traversalEnv env p) hwlo hwhi hp'.2.1

/-- At every chronological prefix, the next destination is absent from all old records. -/
theorem traversal_next_record_fresh (aenv : ArrEnv) (env : VarEnv)
    (hw : (GExpr.var "w").eval env aenv ≤ 16)
    (pre post : List (Nat × Nat)) (p : Nat × Nat)
    (hsplit : traversalSites aenv env = pre ++ p :: post) :
    traversalRecord aenv env p ∉ pre.map (traversalRecord aenv env) := by
  have hn := traversal_records_nodup aenv env hw
  rw [hsplit, List.map_append, List.map_cons] at hn
  intro hp
  exact (List.nodup_append.mp hn).2.2 _ hp _ (List.mem_cons_self ..) rfl

/-- The entire unused tail of the source ledger remains clear through every earlier
record history. The coherent labels may carry arbitrary amplitudes and spectators;
their common record-band condition is independent of any live-stack correctness claim. -/
theorem traversal_future_records_clear {ι : Type} (aenv : ArrEnv) (env : VarEnv)
    (dim : Nat) (hwlo : 2 ≤ (GExpr.var "w").eval env aenv)
    (hwhi : (GExpr.var "w").eval env aenv ≤ 16)
    (hfit : (GExpr.var "cb").eval env aenv +
      (2 ^ (GExpr.var "w").eval env aenv - (GExpr.var "w").eval env aenv - 1) ≤ dim)
    (pre post : List (Nat × Nat))
    (hsplit : traversalSites aenv env = pre ++ post)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hclear : ∀ x ∈ S, ∀ r, (GExpr.var "cb").eval env aenv ≤ r →
      r < (GExpr.var "cb").eval env aenv +
        (2 ^ (GExpr.var "w").eval env aenv - (GExpr.var "w").eval env aenv - 1) →
      F x r = false) :
    satCells dim (post.map (fun p ↦ (traversalRecord aenv env p, false)))
      (mix dim (pre.map (traversalRecord aenv env)) (superOf dim S α F)) := by
  classical
  have hn := traversal_records_nodup aenv env hwhi
  rw [hsplit, List.map_append] at hn
  have hdis := (List.nodup_append.mp hn).2.2
  have htail (p : Nat × Nat) (hp : p ∈ post) :
      (GExpr.var "cb").eval env aenv ≤ traversalRecord aenv env p ∧
        traversalRecord aenv env p < (GExpr.var "cb").eval env aenv +
          (2 ^ (GExpr.var "w").eval env aenv - (GExpr.var "w").eval env aenv - 1) := by
    apply traversal_records_in_band aenv env hwlo hwhi
    apply List.mem_map.mpr
    refine ⟨p, ?_, rfl⟩
    rw [hsplit]
    exact List.mem_append_right _ hp
  apply mix_preserves_cells
  · intro r hr cell hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact hdis r hr _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · unfold superOf
    apply satCells_sum
    intro x hx
    apply satCells_sum
    intro y hy
    apply satCells_smul
    apply satCells_outerOf
    · intro cell hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact lt_of_lt_of_le (htail p hp).2 hfit
    · intro cell hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact hclear x hx _ (htail p hp).1 (htail p hp).2
    · intro cell hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact hclear y hy _ (htail p hp).1 (htail p hp).2

#verify_clean traversal_frame_spelling
#verify_clean traversal_grid_spelling
#verify_clean traversal_enabled_iff
#verify_clean mem_traversal_sites
#verify_clean traversal_sites_order
#verify_clean traversal_records_nodup
#verify_clean traversal_records_in_band
#verify_clean traversal_next_record_fresh
#verify_clean traversal_future_records_clear

/-- The complete cleanup loop is projected from the actual outer-loop body. -/
def cleanupLoop : Option Circ := do
  let d ← compactGadgets.find? (fun d ↦ d.name == "pplCompactLookup")
  match d.body with
  | .seq _ (.forRange _ _ _ (.seq _ body)) => some body
  | _ => none

def cleanupBranch : Option Circ := do
  match ← cleanupLoop with
  | .forRange _ _ _ body => some body
  | _ => none

theorem cleanup_loop_spelling :
    cleanupLoop = some (.forRange "k" (.lit 0) (.var "w")
      (cleanupBranch.getD .skip)) := rfl

theorem cleanup_branch_spelling :
    let ps := releaseGuards.getD (.isZero (.lit 0), .isZero (.lit 0), .isZero (.lit 0))
    cleanupBranch = some (.ite ps.1 (.ite ps.2.1
      (.ite ps.2.2 (releaseBody.getD .skip) .skip) .skip) .skip) := rfl

def cleanupSites (aenv : ArrEnv) (env : VarEnv) : List Nat :=
  (List.range ((GExpr.var "w").eval env aenv)).filter (cleanupEnabled aenv env)

def cleanupIndices (aenv : ArrEnv) (env : VarEnv) (off k : Nat) :
    Nat × Nat × Nat × Nat := releaseIndices aenv (("k", k) :: env) off

/-- All three parsed guards are applied before the already proved release cell. -/
theorem cleanup_branch_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off k : Nat) :
    let v := cleanupIndices aenv env off k
    cleanupBranch.bind (fun body ↦ body.toBaseCom aenv dim (("k", k) :: env) off) =
      some (if cleanupEnabled aenv env k
        then relCell dim v.1 v.2.1 v.2.2.1 v.2.2.2 lamCZ else Com.cskip) := by
  dsimp only
  let ps := releaseGuards.getD (.isZero (.lit 0), .isZero (.lit 0), .isZero (.lit 0))
  have hpresent : releaseGuards = some ps := rfl
  have hr := release_source_lower dim aenv (("k", k) :: env) off
  have hbody : (releaseBody.getD .skip).toBaseCom aenv dim (("k", k) :: env) off =
      some (relCell dim (cleanupIndices aenv env off k).1
        (cleanupIndices aenv env off k).2.1 (cleanupIndices aenv env off k).2.2.1
        (cleanupIndices aenv env off k).2.2.2 lamCZ) := by
    simpa only [release_source_shape, Option.bind_some, Option.getD_some] using! hr
  rw [cleanup_branch_spelling]
  change (if ps.1.eval (("k", k) :: env) aenv then
      (if ps.2.1.eval (("k", k) :: env) aenv then
        (if ps.2.2.eval (("k", k) :: env) aenv then
          (releaseBody.getD .skip).toBaseCom aenv dim (("k", k) :: env) off
          else some Com.cskip) else some Com.cskip) else some Com.cskip) = _
  rw [hbody]
  unfold cleanupEnabled
  rw [hpresent]
  simp only [Option.map_some, Option.getD_some]
  by_cases h1 : ps.1.eval (("k", k) :: env) aenv = true <;>
    by_cases h2 : ps.2.1.eval (("k", k) :: env) aenv = true <;>
    by_cases h3 : ps.2.2.eval (("k", k) :: env) aenv = true <;> simp [h1, h2, h3]

/-- The exact lowered loop still includes skipped source trips; no gate is reordered. -/
theorem cleanup_source_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    cleanupLoop.bind (fun body ↦ body.toBaseCom aenv dim env off) =
      some (blockProd (fun k ↦ let v := cleanupIndices aenv env off k
        if cleanupEnabled aenv env k
          then relCell dim v.1 v.2.1 v.2.2.1 v.2.2.2 lamCZ else Com.cskip)
        (List.range ((GExpr.var "w").eval env aenv))) := by
  rw [cleanup_loop_spelling]
  dsimp only [Option.bind_some]
  rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
    dim aenv env off "k" (.lit 0) (.var "w") (cleanupBranch.getD .skip)
    (fun k ↦ let v := cleanupIndices aenv env off k
      if cleanupEnabled aenv env k
        then relCell dim v.1 v.2.1 v.2.2.1 v.2.2.2 lamCZ else Com.cskip)]
  · rfl
  · intro k
    have h := cleanup_branch_lower dim aenv env off k
    simpa only [cleanup_branch_spelling, Option.bind_some, Option.getD_some,
      nexpr_eval, Nat.zero_add] using! h

/-- Removing only the skipped trips preserves the source loop's channel and order. -/
theorem cleanup_selected_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (ρ : DensityMat dim) :
    c_eval (blockProd (fun k ↦ let v := cleanupIndices aenv env off k
      if cleanupEnabled aenv env k
        then relCell dim v.1 v.2.1 v.2.2.1 v.2.2.2 lamCZ else Com.cskip)
      (List.range ((GExpr.var "w").eval env aenv))) ρ =
    c_eval (blockProd (fun k ↦ let v := cleanupIndices aenv env off k
      relCell dim v.1 v.2.1 v.2.2.1 v.2.2.2 lamCZ) (cleanupSites aenv env)) ρ := by
  simp only [blockProd]
  rw [c_eval_foldl_useq_cskip, c_eval_foldl_useq_cskip]
  rw [cleanupSites, List.foldl_filter]
  apply congrArg (fun step : DensityMat dim → Nat → DensityMat dim ↦
    (List.range ((GExpr.var "w").eval env aenv)).foldl step ρ)
  funext σ k
  by_cases h : cleanupEnabled aenv env k = true <;> simp [h]

/-- Within this actual cleanup, the source-ranked records are pairwise distinct.
This uses the guards and rank injectivity, rather than a layout premise. -/
theorem cleanup_records_distinct (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hm : (GExpr.var "m").eval env aenv < 2 ^ 16) :
    (cleanupSites aenv env).Pairwise (fun k l ↦
      (cleanupIndices aenv env off k).2.2.2 ≠ (cleanupIndices aenv env off l).2.2.2) := by
  have horder : (cleanupSites aenv env).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  refine List.Pairwise.imp_of_mem ?_ horder
  intro k l hk hl hkl heq
  have hkguard := (List.mem_filter.mp hk).2
  have hlguard := (List.mem_filter.mp hl).2
  have guard (i : Nat) (hi : cleanupEnabled aenv env i = true) :
      releaseGuards.map (fun ps ↦ ps.1.eval (("k", i) :: env) aenv &&
        ps.2.1.eval (("k", i) :: env) aenv && ps.2.2.eval (("k", i) :: env) aenv) =
          some true := by
    unfold cleanupEnabled at hi
    cases h : releaseGuards.map (fun ps ↦ ps.1.eval (("k", i) :: env) aenv &&
      ps.2.1.eval (("k", i) :: env) aenv && ps.2.2.eval (("k", i) :: env) aenv) <;>
        simp_all
  have he := release_source_record_injective aenv aenv (("k", k) :: env)
    (("k", l) :: env) (guard k hkguard) (guard l hlguard) hm hm rfl heq
  change _ ∧ k = l at he
  omega

/-- The complete authored inner cleanup is a coherent measured-release sweep.
Bounds, quantum non-aliasing and preservation of later parents are explicit layout
obligations; record uniqueness is derived from the actual guards. The AND equalities
are the precise live-stack input invariant still required from the outer traversal.
No assumed implementation, pair-channel identity, or complete-lookup contract occurs. -/
theorem cleanup_source_sweep (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hm : (GExpr.var "m").eval env aenv < 2 ^ 16)
    (hb : ∀ k ∈ cleanupSites aenv env, let v := cleanupIndices aenv env off k
      v.1 < dim ∧ v.2.1 < dim ∧ v.2.2.1 < dim ∧ v.2.2.2 < dim ∧
        v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2.1 ∧ v.2.1 ≠ v.2.2.1)
    (hr : ∀ k ∈ cleanupSites aenv env, ∀ l ∈ cleanupSites aenv env,
      let v := cleanupIndices aenv env off k
      let u := cleanupIndices aenv env off l
      v.2.2.2 ≠ u.1 ∧ v.2.2.2 ≠ u.2.1 ∧ v.2.2.2 ≠ u.2.2.1)
    (hq : (cleanupSites aenv env).Pairwise (fun k l ↦
      (cleanupIndices aenv env off k).2.2.1 ≠ (cleanupIndices aenv env off l).2.2.1))
    (ho : (cleanupSites aenv env).Pairwise (fun k l ↦
      (cleanupIndices aenv env off l).1 ≠ (cleanupIndices aenv env off k).2.2.1 ∧
        (cleanupIndices aenv env off l).2.1 ≠ (cleanupIndices aenv env off k).2.2.1))
    (f g : Nat → Bool)
    (hf : ∀ k ∈ cleanupSites aenv env, let v := cleanupIndices aenv env off k
      f v.2.2.1 = (f v.1 && f v.2.1))
    (hg : ∀ k ∈ cleanupSites aenv env, let v := cleanupIndices aenv env off k
      g v.2.2.1 = (g v.1 && g v.2.1))
    (hfr : ∀ k ∈ cleanupSites aenv env, f (cleanupIndices aenv env off k).2.2.2 = false)
    (hgr : ∀ k ∈ cleanupSites aenv env, g (cleanupIndices aenv env off k).2.2.2 = false) :
    ∃ C : BaseCom dim, cleanupLoop.bind (fun body ↦ body.toBaseCom aenv dim env off) =
      some C ∧ c_eval C (outerOf dim f g) =
        (1 / 2 : ℂ) ^ (cleanupSites aenv env).length •
          mix dim ((cleanupSites aenv env).map (fun k ↦
            (cleanupIndices aenv env off k).2.2.2))
            (outerOf dim
              (clearOn ((cleanupSites aenv env).map (fun k ↦
                (cleanupIndices aenv env off k).2.2.1)) f)
              (clearOn ((cleanupSites aenv env).map (fun k ↦
                (cleanupIndices aenv env off k).2.2.1)) g)) := by
  refine ⟨_, cleanup_source_lower dim aenv env off, ?_⟩
  rw [cleanup_selected_channel]
  exact release_sweep_pair dim
    (fun k ↦ (cleanupIndices aenv env off k).1)
    (fun k ↦ (cleanupIndices aenv env off k).2.1)
    (fun k ↦ (cleanupIndices aenv env off k).2.2.1)
    (fun k ↦ (cleanupIndices aenv env off k).2.2.2)
    (cleanupSites aenv env) hb hr
    (hq.and (cleanup_records_distinct aenv env off hm)) ho
    f g hf hg hfr hgr

#verify_clean cleanup_loop_spelling
#verify_clean cleanup_branch_spelling
#verify_clean cleanup_branch_lower
#verify_clean cleanup_source_lower
#verify_clean cleanup_selected_channel
#verify_clean cleanup_records_distinct
#verify_clean cleanup_source_sweep

end FormalRV.Audit.Pinnacle.Semantic.CompactLookup
