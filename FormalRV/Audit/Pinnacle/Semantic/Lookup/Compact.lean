import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.Pinnacle.Semantic.Bindings.Source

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
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.QParamSpec.Hoare
open FormalRV.Audit.Gidney2025.PPRelease (relCell lamCZ)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_cell_pair)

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
    simpa only [Nat.testBit_eq_decide_div_mod_eq] using hbit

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
  · simpa only [hv] using release_source_lower dim aenv env off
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
  · simpa only [hv] using release_source_lower dim aenv env off
  · let M : DensityMat dim →ₗ[ℂ] DensityMat dim :=
      { toFun := mix dim [r]
        map_add' := mix_add dim [r]
        map_smul' := fun c ρ ↦ by simpa only [RingHom.id_apply] using mix_smul dim [r] c ρ }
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
  · simpa only [hv] using release_source_lower dim aenv env off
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
          update_neq _ _ _ _ huq.symm, update_neq _ _ _ _ hur.symm] using hf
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
  · simpa only [hv] using release_source_lower dim aenv env off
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

end FormalRV.Audit.Pinnacle.Semantic.CompactLookup
