import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowPair
import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowRecs
import FormalRV.Audit.AliceBob.Semantic.OnePrime.ChainRun
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeStageP

/-!
# The `abOnePrime` row, on its body, on pairs of members and as a stage

This module proves the `abOnePrime` row from the run of the unit's body on its master family. The
`assumes` family is the master family on input (`in_density`, `in_names_all` of `RowCols`), the body
carries it call by call (`ab_one_prime_run` of `ChainRun`), and once this prime's records are forgotten
(`unitRecs_mem` of `RowRecs`) the state is the `ensures` family (`out_density`):

- `ab_op_blockAt`: the row at one context, at the body `abBody`;
- `ab_op_block`: the row under its amplitude binder, and `ab_op_row`: the resulting source row;
- `ab_op_row_R`: the source row at `abBodyR`, the order in which the parsed body lowers;
- `ab_op_pair`: the row on a pair of its members: polarized over its amplitude table, `abBodyR` moves
  the pair of input labels to the pair of output labels once this prime's records `oR` are forgotten;
- `ab_op_stage`: one prime as a stage of the branch invariant: the member labels are spectator-local on
  the prime's region `RegP`, so the pair rows move every admitted label of the caller.

It follows Gidney2025's `OnePrimeRow/OnePrimeRowFinal` (`op_blockAt`, `op_block`, `op_row`),
`OnePrimeRow/OnePrimeLower2` (`op_row_R`), `OnePrimeRow/OnePrimePair` (`op_pair`) and
`OnePrimeRow/OnePrimeStageP` (`op_stage`), with their premises in the same order: the context's bindings
of the unit's names and of the tables `Tanf` and `Tbar`, the tables `TB` at the context and, where the
statement is not the row under its own `requires`, the unit's `requires`. The region `RegP`, its words
`wordsP`, its members `SxP` and the label lemmas `oneLab_spect`, `oneLab_reg` are Gidney2025's: the
labels are those of `gOnePrime`.

Outside the body's run, the proofs read this unit's `requires` through `ABNum`, `op_p` and
`op_trunc_pos`, and neither of the two bounds that `ABNum` weakens (`W3a*w3 ≤ cl + 1`, `ell ≤ W4*w4`)
enters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop3Coherent (BrInv)
open HoareOnePrimeCoherent (family_pair)

/-- the region words read the region only -/
theorem wordsP_reg (v : String → Nat) (G : OPGeo v) (g g' : Nat → Bool)
    (h : ∀ q, q < v "dim" → RegP v q → g q = g' q) : wordsP v g = wordsP v g' := by
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_addr; have := G.addr_top; have := G.top_dim
  unfold wordsP
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inl ⟨by omega, by omega⟩)),
    FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun k hk ↦
      h _ (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]

#verify_clean wordsP_reg

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)

/-- the `abOnePrime` row at one context, from the run of the unit's body -/
theorem ab_op_blockAt (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires) :
    BlockAt abrow gDefs (unitFuel F v) c (v "dim") (abBody TB v aenv tb) := by
  have N := unit_num F c v hv hr
  have g := N.geo
  have := g.rb_top; have := g.recTop_dim
  have hb' := one_prime_band v g; have hrb := rb_ge' v g
  have h2 := unitFuel_two F v
  intro ρ hρ
  have hin : ρ = superOf (v "dim") (OS v) (oamp c v) (L0 TB v (dAf TB v)) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [abrow_assumes_ofam] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (in_names_all F c v hv hr)).mp h'
    rw [e]
    exact in_density F c TB v hv hT hr
  show postHolds gDefs (unitFuel F v) c (v "dim") abrow.ensures abrow.ensures
    (c_eval (abBody TB v aenv tb) ρ)
  rw [abrow_ensures_ofam]
  change satisfiesKetStab gDefs (unitFuel F v) c (v "dim") (ofam oOut)
    (c_eval (abBody TB v aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hmem := unitRecs_mem F c TB v aenv tb hv ht hb hT hr
  have hfit : ∀ w ∈ unitRecs F c TB v, w < v "dim" := fun w hw ↦ by
    rcases hmem w hw with h | h <;> omega
  have hsub : ∀ w ∈ unitRecs F c TB v,
      w ∈ restWires (v "dim") (Ket.wires gDefs (unitFuel F v) c (ofam oOut)) := by
    intro w hw
    simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨hfit w hw, fun hm ↦ ?_⟩
    obtain ⟨x, hq⟩ := ofam_wires_sub _ c oOut w hm
    have hno := ((oOut_mem _ c v hv N x (by omega) w).mp hq).2
    rcases hmem w hw with h | h
    · exact hno.1 h
    · exact hno.2 h
  rw [out_density F c TB v hv hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  exact congrArg _ (ab_one_prime_run F c TB v aenv tb hv ht hb hT hr (OS v) (oamp c v)
    (fun x hx ↦ ((mem_OS v x).mp hx).2))

/-- the `abOnePrime` row at the unit's body, under its amplitude binder -/
theorem ab_op_block (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block abrow gDefs (unitFuel F v) c (v "dim") (abBody TB v aenv tb) := by
  unfold Block
  rw [abrow_binders, oprow_binders]
  intro α hr
  exact ab_op_blockAt F _ TB v aenv tb (fun s ↦ by simpa [Ctx.lookupVar] using! hv s)
    (fun n ↦ by simpa [Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [Ctx.lookupArr] using! hb n)
    hT hr

/-- the `abOnePrime` source row at the unit's body -/
theorem ab_op_row (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow abrow gDefs (unitFuel F v) c (v "dim") (abBody TB v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ (abrow_given.trans oprow_given)).mpr
    (ab_op_block F c TB v aenv tb hv ht hb hT)

/-- the `abOnePrime` source row at the parsed body's lowering -/
theorem ab_op_row_R (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow abrow gDefs (unitFuel F v) c (v "dim") (abBodyR TB v aenv tb) := by
  have h := ab_op_row F c TB v aenv tb hv ht hb hT
  rw [sourceRow_none _ _ _ _ _ _ (abrow_given.trans oprow_given)] at h ⊢
  unfold Block at h ⊢
  rw [abrow_binders, oprow_binders] at h ⊢
  intro α hr ρ hρ
  rw [abBodyR_eval]
  exact h α hr ρ hρ

/-- the `abOnePrime` row on a pair of its members -/
theorem ab_op_pair (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires)
    (p q : Nat × Nat × Nat) (hp : p ∈ OS v) (hq : q ∈ OS v) :
    forgetRest (v "dim") (oR v) (c_eval (abBodyR TB v aenv tb)
        (outerOf (v "dim") (L0 TB v (dAf TB v) p) (L0 TB v (dAf TB v) q))) =
      forgetRest (v "dim") (oR v) (outerOf (v "dim") (outLabel TB v p) (outLabel TB v q)) := by
  refine family_pair abrow gDefs (unitFuel F v) (v "dim") (ampC c) (abBodyR TB v aenv tb)
    { ket := ofam oIn } { ket := ofam oOut } (oR v) abrow_assumes_ofam abrow_ensures_ofam rfl rfl
    (OS v) (oEnc v) (fun p hp q hq ↦ oEnc_inj v p q hp hq) (L0 TB v (dAf TB v)) (outLabel TB v)
    (in_col F c TB v hv hT hr) (out_col F c TB v hv hT hr) (out_rest F c v hv hr) (fun α ↦ ?_)
    p q hp hq
  intro ρ hρ
  rw [abBodyR_eval]
  exact ab_op_blockAt F (ampC c α) TB v aenv tb (fun s ↦ hv s) (fun n ↦ ht n) (fun n ↦ hb n) hT
    (hr_amp F c v hr α) ρ hρ

/-- one prime of `abOnePrime` as a stage of the branch invariant, from its pair rows -/
theorem ab_op_stage (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c abrow.requires)
    (W B : List Nat) (hW : ∀ x ∈ W, x < v "dim") (hB : ∀ x ∈ B, x < v "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegP v x)
    (hWreg : ∀ x ∈ W, ¬ RegP v x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (v "dim")) (I : BrInv W B T amp lb rho)
    (hlab : ∀ m < 2 ^ W.length, ∀ x ∈ T, wordsP v (lb m x) ∈ SxP v ∧
      ∀ q, q < v "dim" →
        L0 TB v (dAf TB v) (bitWord (lb m x) (v "dim"), wordsP v (lb m x)) q = lb m x q) :
    BrInv W (oR v ++ B) T amp
      (fun m x ↦ outLabel TB v (bitWord (lb m x) (v "dim"), wordsP v (lb m x)))
      (c_eval (abBodyR TB v aenv tb) rho) := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  have G := N.geo
  have := G.rb_top; have := G.recTop_dim
  have hband := one_prime_band v G
  have hR : ∀ x ∈ oR v, x < v "dim" := fun x hx ↦ by
    unfold oR at hx; exact List.mem_range.mp (List.mem_filter.mp hx).1
  have hRreg : ∀ x ∈ oR v, RegP v x := fun x hx ↦ by
    unfold oR at hx
    have h := of_decide_eq_true (List.mem_filter.mp hx).2
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))
  have I1 := stage_local W B (oR v) hW hB hR hWB
    (fun x hx q hq he ↦ hWreg q hq (he ▸ hRreg x hx)) (RegP v) hBreg hWreg (SxP v) (wordsP v)
    (wordsP_reg v G)
    (fun z x ↦ L0 TB v (dAf TB v) (z, x)) (fun z x ↦ outLabel TB v (z, x))
    (fun z x q hq ↦ by beta_reduce; rw [L0_eq TB v N hp]; exact oneLab_spect v _ _ _ _ q hq)
    (fun z z' x q hq ↦ by
      beta_reduce; rw [L0_eq TB v N hp, L0_eq TB v N hp]; exact oneLab_reg v _ _ _ _ _ q hq)
    (fun z x q hq ↦ oneLab_spect v _ _ _ _ q hq)
    (fun z z' x q hq ↦ oneLab_reg v _ _ _ _ _ q hq)
    (fun _ ↦ 1) (abBodyR TB v aenv tb)
    (fun z hz x hx z' hz' x' hx' ↦ by
      rw [star_one, mul_one, one_smul]
      have hx1 := Finset.mem_product.mp hx
      have hx2 := Finset.mem_product.mp hx'
      exact ab_op_pair F c TB v aenv tb hv ht hb hT hr (z, x) (z', x')
        ((mem_OS v _).mpr ⟨hz, Finset.mem_range.mp hx1.1, Finset.mem_range.mp hx1.2⟩)
        ((mem_OS v _).mpr ⟨hz', Finset.mem_range.mp hx2.1, Finset.mem_range.mp hx2.2⟩))
    T amp lb rho I hlab
  exact FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _)
    (fun _ _ _ _ _ _ ↦ rfl)

end row

#verify_clean ab_op_blockAt
#verify_clean ab_op_block
#verify_clean ab_op_row
#verify_clean ab_op_row_R
#verify_clean ab_op_pair
#verify_clean ab_op_stage

end FormalRV.Audit.AliceBob.Semantic.OnePrime
