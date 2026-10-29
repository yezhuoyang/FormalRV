import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Top.HoareUnloop3TopRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.OnePrimeLoop3Pair

/-!
# The reverse third loop's row on pairs of members

This module reads the coherent reverse third loop's parsed row on pairs of its members at a bound reading,
polarized over its amplitude table (`u3_pair`). Its `ensures` carries the per-member sign `sgnS`, so the
polarization is weighted (`family_pairK`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareOnePrimeCoherent (famCol famCol_single)
open HoareUnloop3Coherent (draftTop tpInKet tpOutKet tpOutW tpIn tpOut S0R ctxR valsR valsR_ne sgnS tpFuel rs_vals_facts rs_bands tp_bands RWn topW allW slotA recWires0_vals rd_fam_mem CWFN l3Defs)
open HoareUnloop3StepCells (bandWidth relW)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bindValues)
open HoareDlogTables (Tables)

/-- a family row with a weighted `ensures`, on a pair of its members -/
theorem family_pairK (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (ctx : (Nat → ℂ) → Ctx)
    (C : BaseCom dim) (pre post : Assertion) (R : List Nat)
    (hA : b.assumes = some pre) (hE : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    {ι : Type} (S : Finset ι) (enc : ι → Nat) (henc : ∀ p ∈ S, ∀ q ∈ S, enc p = enc q → p = q)
    (Lin Lout : ι → Nat → Bool) (κ : ι → ℂ)
    (hin : ∀ α, Ket.toVec de fuel (ctx α) dim pre.ket = famCol dim S enc Lin α)
    (hout : ∀ α, Ket.toVec de fuel (ctx α) dim post.ket = famColK dim S enc κ Lout α)
    (hrest : ∀ α, restWires dim (Ket.wires de fuel (ctx α) post.ket) = R)
    (hrow : ∀ α, BlockAt b de fuel (ctx α) dim C) (p q : ι) (hp : p ∈ S) (hq : q ∈ S) :
    forgetRest dim R (c_eval C (outerOf dim (Lin p) (Lin q))) =
      forgetRest dim R ((κ p * star (κ q)) • outerOf dim (Lout p) (Lout q)) := by
  have h := BlockAt.pair_of_linear_kets b de fuel dim ctx C pre post R hA hE hpk hqk
    (famCol dim S enc Lin) (famColK dim S enc κ Lout) hin hout hrest hrow
    (fun n ↦ if n = enc p then 1 else 0) (fun n ↦ if n = enc q then 1 else 0)
  rw [famCol_single dim S enc henc Lin p hp, famCol_single dim S enc henc Lin q hq,
    famColK_single dim S enc henc κ Lout p hp, famColK_single dim S enc henc κ Lout q hq,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  exact h

section wires
variable (F : Nat) (v : String → Nat) (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
  (T : Tables) (hp1 : 1 < T.pr (v "i"))
  (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3")) (hF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ F)
include ha htop0 hp1 hcap hF

/-- the `ensures` writer names the same wires at every member of every context -/
theorem tpOutW_wires_eq (c c' : Ctx) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hv' : ∀ s, c'.lookupVar s = (v s : ℂ)) (hT : T.At c) (hT' : T.At c') (p p' : Nat × Nat) :
    Writer.wires l3Defs (F + 1) (ctxR c p) tpOutW =
      Writer.wires l3Defs (F + 1) (ctxR c' p') tpOutW := by
  obtain ⟨hw, ha1, ht1⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨hw', ha2, ht2⟩ := rs_vals_facts F c' v hv' ha htop0 T hT' hp1 hcap hF p'
  obtain ⟨-, bl, -, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha1 ht1
  obtain ⟨-, bl', -, bd', br', ba', bp', b0r', b1r', b2r', bf', -, bs', brec'⟩ :=
    rs_bands F (ctxR c' p') (valsR v p') hw' ha2 ht2
  obtain ⟨-, bhi⟩ := tp_bands F (ctxR c p) (valsR v p) hw ha1 ht1
  obtain ⟨-, bhi'⟩ := tp_bands F (ctxR c' p') (valsR v p') hw' ha2 ht2
  have e (q : Nat × Nat) (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") := valsR_ne v q s h1 h2
  have eRW (q : Nat × Nat) : RWn (valsR v q) = RWn v := by simp [RWn, valsR, bindValues]
  have eTW (q : Nat × Nat) : topW (valsR v q) = topW v := by
    simp [topW, allW, relW, bandWidth, valsR, bindValues]
  have eFl (q : Nat × Nat) : flag (valsR v q) = flag v := by simp [flag, valsR, bindValues]
  have eSl (q : Nat × Nat) : slotA (valsR v q) = slotA v := by simp [slotA, valsR, bindValues]
  simp only [tpOutW, Writer.wires, bl, bhi, bd, br, brec, ba, bp, b0r, b1r, b2r, bf, bs,
    bl', bhi', bd', br', brec', ba', bp', b0r', b1r', b2r', bf', bs', eRW, eTW, eFl, eSl,
    recWires0_vals, e p "cb" (by decide) (by decide), e p' "cb" (by decide) (by decide),
    e p "dim" (by decide) (by decide), e p' "dim" (by decide) (by decide),
    e p "dlogBase" (by decide) (by decide), e p' "dlogBase" (by decide) (by decide),
    e p "W3a" (by decide) (by decide), e p' "W3a" (by decide) (by decide),
    e p "w3" (by decide) (by decide), e p' "w3" (by decide) (by decide),
    e p "resBase" (by decide) (by decide), e p' "resBase" (by decide) (by decide),
    e p "addrBase" (by decide) (by decide), e p' "addrBase" (by decide) (by decide),
    e p "ppBase" (by decide) (by decide), e p' "ppBase" (by decide) (by decide),
    e p "helpBase" (by decide) (by decide), e p' "helpBase" (by decide) (by decide),
    e p "ell" (by decide) (by decide), e p' "ell" (by decide) (by decide)]

end wires

theorem enc_S0R (dim : Nat) (v : String → Nat) (hd : v "dim" = dim) :
    ∀ p ∈ S0R v, ∀ q ∈ S0R v, enc3 dim p = enc3 dim q → p = q := by
  intro p hp q hq e
  subst hd
  exact enc2_inj (v "dim") p q (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    (Finset.mem_range.mp (Finset.mem_product.mp hq).1) e

/-- the reverse third loop's row on a pair of its members at the bound reading -/
theorem u3_pair (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At cc)
    (hr : ∀ α, SProp'.holds l3Defs (tpFuel F w) (ampC cc α) draftTop.requires)
    (p q : Nat × Nat) (hp : p ∈ S0R w) (hq : q ∈ S0R w) :
    forgetRest (w "dim") (restWires (w "dim") (Ket.wires l3Defs (tpFuel F w) cc tpOutKet))
        (c_eval (HoareUnloop3TopLowering.command w aenv tb)
          (outerOf (w "dim") (tpIn T w p.1 p.2) (tpIn T w q.1 q.2))) =
      forgetRest (w "dim") (restWires (w "dim") (Ket.wires l3Defs (tpFuel F w) cc tpOutKet))
        ((sgnS T w p.2 * star (sgnS T w q.2)) •
          outerOf (w "dim") (tpOut T w p.1 p.2) (tpOut T w q.1 q.2)) := by
  have hva (α : ℕ → ℂ) : ∀ s, (ampC cc α).lookupVar s = (w s : ℂ) := fun s ↦ hv s
  have N := HoareUnloop3Coherent.top_num (F + 2 * w "W3a" + 2 * w "W3b" + 31) (ampC cc 0) w
    (arrAt aenv "Tanf") tb (hva 0) (fun n ↦ ht n) (fun n ↦ hb n) T hT (hr 0)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ :=
    HoareUnloop3Coherent.top_all w _ tb N
  have htop0 : CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb" := by have := N.rs.top; omega
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") :=
    le_trans N.rs.p_le (Nat.pow_le_pow_right (by norm_num) N.rs.ell_le)
  have hp1 : 1 < T.pr (w "i") := by have := N.rs.p_two; omega
  set G := tpFuel F w - 1 with hGdef
  have hG : tpFuel F w = G + 1 := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  have hmem (ck : Ctx) (hck : ∀ s, ck.lookupVar s = (w s : ℂ)) (hcT : T.At ck) (x : Nat) :
      x ∈ Ket.wires l3Defs (G + 1) ck tpOutKet ↔
        x ∈ Writer.wires l3Defs (G + 1) (ctxR cc (0, 0)) tpOutW := by
    rw [tpOutKet]
    exact rd_fam_mem (G + 1) ck w hck _ tpOutW x _ (fun p' _ ↦ by
      rw [tpOutW_wires_eq G w a3 htop0 T hp1 hcap hGF ck cc hck hv hcT hT p' (0, 0)])
  rw [hG]
  refine family_pairK draftTop l3Defs (G + 1) (w "dim") (ampC cc)
    (HoareUnloop3TopLowering.command w aenv tb) _ _ _ HoareUnloop3Coherent.tp_assumes
    HoareUnloop3Coherent.tp_ensures rfl rfl (S0R w) (enc3 (w "dim")) (enc_S0R (w "dim") w rfl)
    (fun p ↦ tpIn T w p.1 p.2) (fun p ↦ tpOut T w p.1 p.2) (fun p ↦ sgnS T w p.2)
    (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) (fun α ↦ ?_) p q hp hq
  · rw [HoareUnloop3Coherent.tp_in_vector G (ampC cc α) w (hva α) a3 htop0 T hT hp1 hcap hGF]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampC_lookup]
    rfl
  · rw [HoareUnloop3Coherent.tp_out_vector G (ampC cc α) w (hva α) a3 htop0 T hT hp1 hcap hGF]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampC_lookup]
    rfl
  · unfold restWires
    apply List.filter_congr
    intro x _
    rw [decide_eq_decide, hmem (ampC cc α) (hva α) hT, hmem cc hv hT]
  · rw [← hG]
    exact HoareUnloop3Coherent.tp_blockAt F (ampC cc α) w aenv tb (hva α) (fun n ↦ ht n)
      (fun n ↦ hb n) T hT (fun w' g ↦ HoareUnloop3Coherent.swapRow_of cc w' g) (hr α)

#verify_clean u3_pair

end FormalRV.Audit.Gidney2025.OnePrimeFramed
