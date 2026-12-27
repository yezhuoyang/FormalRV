import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.Gidney2025.Semantic.Contracts.TransplantedLeafSpecs
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.QParam.QParamCtxCongr
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh

/-!
# Numeric support for the coherent release row

This module gives the numeric support of the coherent `powerProductRelease` row: the record width and fresh
records (`recordWidth`, `freshRecords`), the input writer and its word (`inputWriter`, `word_value`), the
cell lists (`addressCells`, `productCells`, `zeroCells`, with `release_cells`, `word_cells`, `zero_cells`,
`source_cells`), the parsed call's lowering `parsed_call_lower`, and the witness context `witnessCtx` with
`witness_tree_value`. The source-row fields are in the row module.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoarePowerProductRelease

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
  (pprPre pprPost pprWordE ppWordN ppUpto testBit_ppWordN)
open FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh (release_pair)
open PPRelease (ppReleaseCom lamCZ relBandWidth wsum relW)
open LookupPP (relAct FixesOn_relAct)
open TransplantedLeafSpecs.Row

def recordWidth : SExpr := ((SExpr.pow (.lit 2) (.var "k")).sub (.var "k")).sub (.lit 1)

def freshRecords : Writer :=
  .ketConst false (.range .q (.var "cb") ((SExpr.var "cb").add recordWidth))

def inputWriter : Writer := pprPre.tensor freshRecords

/-- Source evaluation reuses the other paper's identical ppSpec and bit definitions. -/
theorem word_value (F : Nat) (c : Ctx) (k a : Nat)
    (hk : c.lookupVar "k" = (k : ℂ)) (ha : c.lookupVar "a" = (a : ℂ)) :
    SExpr.evalF gDefsHere (F + 2) c pprWordE = (ppWordN a k : ℂ) := by
  rw [← evalF_defEnv_congr geDefsHere gDefsHere ppNames geDefs_gDefs_agree
    ppDefinitions_closed (F + 2) pprWordE
    (by intro nm h; simp_all [pprWordE, SExpr.appsOf, ppNames]) c]
  exact FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_word_value F c k a hk ha

def addressCells (k ab a : Nat) : List (Nat × Bool) :=
  (List.range k).map (fun j ↦ (ab + j, a.testBit j))

def productCells (k pp a : Nat) : List (Nat × Bool) :=
  (List.range (2 ^ k)).map (fun j ↦ (pp + j, ppUpto a j k))

def zeroCells (base width : Nat) : List (Nat × Bool) :=
  (List.range width).map (fun j ↦ (base + j, false))

private theorem zeroCells_mem (base width : Nat) (p : Nat × Bool) :
    p ∈ zeroCells base width ↔ ∃ j < width, p = (base + j, false) := by
  simp [zeroCells, List.mem_map, List.mem_range, eq_comm]

/-- The numeric support proof preserves off-diagonal entries and arbitrary spectators. -/
theorem release_cells (dim k ab pp cb a : Nat)
    (hsep : ab + k ≤ pp) (hcb : pp + 2 ^ k ≤ cb)
    (hfit : cb + (2 ^ k - k - 1) ≤ dim) :
    Triple
      (satCells dim (addressCells k ab a ++ productCells k pp a ++
        zeroCells cb (2 ^ k - k - 1)))
      (ppReleaseCom dim k ab pp cb lamCZ)
      (satCells dim (addressCells k ab a ++ zeroCells pp (2 ^ k))) := by
  have hpow := Nat.two_pow_pos k
  have hM : ∀ p ∈ addressCells k ab a ++ zeroCells pp (2 ^ k), p.1 < dim := by
    intro p hp
    simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      dsimp
      omega
    · obtain ⟨j, hj, rfl⟩ := (zeroCells_mem ..).mp hp
      dsimp
      omega
  apply triple_of_pair_support
  · intro p hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      dsimp
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      dsimp
      omega
    · obtain ⟨j, hj, rfl⟩ := (zeroCells_mem ..).mp hp
      dsimp
      omega
  · intro f g hf hg
    have read (f : Nat → Bool)
        (hf : ∀ p ∈ addressCells k ab a ++ productCells k pp a ++
          zeroCells cb (2 ^ k - k - 1), f p.1 = p.2) :
        (∀ j < k, f (ab + j) = a.testBit j) ∧
        (∀ j < 2 ^ k, f (pp + j) = ppUpto a j k) ∧
        (∀ j < wsum (relW k) k, f (cb + j) = false) := by
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        apply hf (ab + j, a.testBit j)
        simp only [List.mem_append]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
      · intro j hj
        apply hf (pp + j, ppUpto a j k)
        simp only [List.mem_append]
        exact Or.inl (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
      · intro j hj
        apply hf (cb + j, false)
        apply List.mem_append_right
        exact (zeroCells_mem ..).mpr ⟨j, by simpa [relBandWidth] using! hj, rfl⟩
    obtain ⟨hfa, hfv, hfr⟩ := read f hf
    obtain ⟨hga, hgv, hgr⟩ := read g hg
    rw [release_pair dim k ab pp cb hsep hcb (by simpa [relBandWidth] using! hfit)
      f g a a hfa hga hfv hgv hfr hgr]
    apply satCells_smul
    apply mix_preserves_cells
    · intro w hw p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        have hi := List.mem_range.mp hi
        dsimp
        omega
      · obtain ⟨i, hi, rfl⟩ := (zeroCells_mem ..).mp hp
        dsimp
        omega
    · apply satCells_outerOf _ hM
      all_goals
        intro p hp
        simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          have hj := List.mem_range.mp hj
          dsimp
          rw [FixesOn_relAct k ab pp _ _ (by omega)]
          first | exact hfa j hj | exact hga j hj
        · obtain ⟨j, hj, rfl⟩ := (zeroCells_mem ..).mp hp
          dsimp
          apply FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_clears_pp_at_every_k
            k ab pp a j hsep _ hj
          all_goals first | exact hfv | exact hfa | exact hgv | exact hga

/-- Record width, including k = 0, evaluated without truncated subtraction ambiguity. -/
theorem width_value (F : Nat) (c : Ctx) (k : Nat)
    (hk : c.lookupVar "k" = (k : ℂ)) :
    SExpr.evalF gDefsHere F c recordWidth = ((2 ^ k - k - 1 : Nat) : ℂ) := by
  have hge : k + 1 ≤ 2 ^ k := by
    have h := PPRelease.wsum_relW_full k
    omega
  exact valN_sub _ _ _ _ _ (2 ^ k - k) 1
    (valN_sub _ _ _ _ _ (2 ^ k) k
      (valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hk))
      (valN_var _ _ _ _ _ hk) (by omega)) (evalF_lit_any _ _ _ _) (by omega)

private theorem word_cells (F : Nat) (c : Ctx) (lo hi : SExpr) (e : SExpr)
    (base width word : Nat)
    (hl : SExpr.evalF gDefsHere F c lo = (base : ℂ))
    (hh : SExpr.evalF gDefsHere F c hi = ((base + width : Nat) : ℂ))
    (he : SExpr.evalF gDefsHere F c e = (word : ℂ)) :
    writerCells gDefsHere F c (.ketE e (.range .q lo hi)) =
      (List.range width).map (fun j ↦ (base + j, word.testBit j)) := by
  simp only [writerCells, wires_range_q _ _ _ _ _ base (base + width) hl hh,
    Nat.add_sub_cancel_left, he, toN_natCast]
  apply List.ext_getElem
  · simp [strideWires]
  · intro k hk hk'
    simp [strideWires, List.getElem_zipIdx] at *

private theorem zero_cells (F : Nat) (c : Ctx) (lo hi : SExpr) (base width : Nat)
    (hl : SExpr.evalF gDefsHere F c lo = (base : ℂ))
    (hh : SExpr.evalF gDefsHere F c hi = ((base + width : Nat) : ℂ)) :
    writerCells gDefsHere F c (.ketConst false (.range .q lo hi)) =
      zeroCells base width := by
  simp only [writerCells, wires_range_q _ _ _ _ _ base (base + width) hl hh,
    Nat.add_sub_cancel_left, zeroCells]
  apply List.ext_getElem
  · simp [strideWires]
  · intro k hk hk'
    simp [strideWires, List.getElem_zipIdx] at *

/-- Decode the whole parsed pre/post footprint; no caller frame premise is supplied. -/
theorem source_cells (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    writerCells gDefsHere (F + 2) c inputWriter =
      addressCells (v "k") (v "addrBase") (v "a") ++
        productCells (v "k") (v "ppBase") (v "a") ++
        zeroCells (v "cb") (2 ^ v "k" - v "k" - 1) ∧
    writerCells gDefsHere (F + 2) c pprPost =
      addressCells (v "k") (v "addrBase") (v "a") ++
        zeroCells (v "ppBase") (2 ^ v "k") := by
  have va (n : String) : SExpr.evalF gDefsHere (F + 2) c (.var n) = (v n : ℂ) :=
    valN_var _ _ _ _ _ (hv n)
  have vp := valN_pow gDefsHere (F + 2) c (.lit 2) (.var "k") 2 (v "k")
    (evalF_lit_any _ _ _ _) (va "k")
  have ha := word_cells (F + 2) c (.var "addrBase") ((SExpr.var "addrBase").add (.var "k"))
    (.var "a") (v "addrBase") (v "k") (v "a") (va _)
    (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _)
  have hp := word_cells (F + 2) c (.var "ppBase")
    ((SExpr.var "ppBase").add (.pow (.lit 2) (.var "k"))) pprWordE (v "ppBase")
    (2 ^ v "k") (ppWordN (v "a") (v "k")) (va _)
    (evalF_add_nat _ _ _ _ _ _ _ (va _) vp) (word_value F c _ _ (hv _) (hv _))
  have hp' : (List.range (2 ^ v "k")).map
      (fun j ↦ (v "ppBase" + j, (ppWordN (v "a") (v "k")).testBit j)) =
      productCells (v "k") (v "ppBase") (v "a") := by
    apply List.map_congr_left
    intro j hj
    rw [testBit_ppWordN _ _ j (List.mem_range.mp hj)]
  have hz := zero_cells (F + 2) c (.var "ppBase")
    ((SExpr.var "ppBase").add (.pow (.lit 2) (.var "k"))) (v "ppBase") (2 ^ v "k")
    (va _) (evalF_add_nat _ _ _ _ _ _ _ (va _) vp)
  have hr := zero_cells (F + 2) c (.var "cb") ((SExpr.var "cb").add recordWidth)
    (v "cb") (2 ^ v "k" - v "k" - 1) (va _)
    (evalF_add_nat _ _ _ _ _ _ _ (va _) (width_value (F + 2) c _ (hv _)))
  change (_ ++ _ ++ _ = _) ∧ (_ ++ _ = _)
  simp only [FormalRV.Audit.GidneyEkera2021.SemanticProof.pprAddrW,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pprPPBand, freshRecords]
  rw [ha, hp, hp', hr, hz]
  exact ⟨rfl, rfl⟩

/-- The command certified above is the lowering of the original named .prog gadget. -/
theorem parsed_call_lower (fuel dim k ab pp cb : Nat) (aenv : ArrEnv) (env : VarEnv) :
    (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv (fuel + 10) env
      (.call "powerProductRelease" [.lit k, .lit ab, .lit pp, .lit cb] .idM)).toBaseCom
        aenv dim env 0 = some (ppReleaseCom dim k ab pp cb lamCZ) := by
  change (FormalRV.QParam.elabAt ResourceProof.gGadgets aenv (fuel + 9) env
    (PPRelease.ppRelBody (.lit k) (.lit ab) (.lit pp) (.lit cb))).toBaseCom
      aenv dim env 0 = _
  exact PPRelease.pprel_body_lower dim k ab pp cb fuel _ _ _ _ aenv env env
    rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def witnessCtx (k : Nat) : Ctx :=
  { vars := [("k", (k : ℂ)), ("addrBase", 0), ("ppBase", (k : ℂ)),
      ("cb", ((k + 2 ^ k : Nat) : ℂ)),
      ("dim", ((k + 2 ^ k + (2 ^ k - k - 1) : Nat) : ℂ))] }

/-- The computed tree is not a zero input disguised as an uncomputation contract. -/
theorem witness_tree_value (F : Nat) :
    SExpr.evalF gDefsHere (F + 2) ((witnessCtx 2).withVar "a" 3) pprWordE = 15 := by
  have h := word_value F ((witnessCtx 2).withVar "a" 3) 2 3 rfl rfl
  simpa only [show ppWordN 3 2 = 15 from rfl] using! h


#verify_clean release_cells
#verify_clean word_value
#verify_clean width_value
#verify_clean source_cells
#verify_clean parsed_call_lower
#verify_clean witness_tree_value

end FormalRV.Audit.Gidney2025.HoarePowerProductRelease
