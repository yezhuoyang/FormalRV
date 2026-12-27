import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoarePowerProductReleaseSupport
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.ChainUnlookup
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-!
# Writer algebra for coherent power-product families

This module gives the writer algebra for the coherent power-product rows: finite families over the
maintained assertion meaning and the existing `ppSpec` word (`Index`, `indices`, `encode`, `amplitude`,
`family`, `writer`, `label`), with `family_vector`, `family_density`, `writer_basis` and the label facts
`label_product`, `label_address`, `label_off` and `compute_label`. No source row is migrated here.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductFamily

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open GidneyEkera2021.SemanticProof
  (pprAddrBand pprPPBand pprWordE ppWordN ppUpto testBit_ppWordN ppAct_off ppOut)

abbrev Index := Nat × Nat

def indices (v : String → Nat) (scope : String) : Finset Index :=
  Finset.range (2 ^ v scope) ×ˢ Finset.range (2 ^ v "k")

def encode (v : String → Nat) (scope : String) (p : Index) : Nat :=
  p.1 + 2 ^ v scope * p.2

def context (c : Ctx) (p : Index) : Ctx :=
  (c.withVar "z" (p.1 : ℂ)).withVar "a" (p.2 : ℂ)

def values (v : String → Nat) (p : Index) : String → Nat
  | "z" => p.1
  | "a" => p.2
  | n => v n

noncomputable def amplitude (c : Ctx) (v : String → Nat) (scope : String) (p : Index) : ℂ :=
  c.lookupAmp "α" (encode v scope p)

def ampIndex (scope : String) : SExpr :=
  .add (.var "z") (.mul (.pow (.lit 2) (.var scope)) (.var "a"))

def family (scope : String) (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var scope))
    (.sum "a" (.pow (.lit 2) (.var "k")) (.smul (.amp "α" (ampIndex scope)) (.w w)))

def writer (scope : String) (computed : Bool) : Writer :=
  ((Writer.ketE (.var "z") (.range .q (.lit 0) (.var scope))).tensor
    (.ketE (.var "a") pprAddrBand)).tensor
      (if computed then .ketE pprWordE pprPPBand else .ketConst false pprPPBand)

def label (v : String → Nat) (computed : Bool) (p : Index) : Nat → Bool :=
  writeBits (strideWires (v "ppBase") 1 (2 ^ v "k"))
    (if computed then ppWordN p.2 (v "k") else 0)
    (writeBits (strideWires (v "addrBase") 1 (v "k")) p.2 (fun q ↦ p.1.testBit q))

theorem mem_indices (v : String → Nat) (scope : String) (p : Index) :
    p ∈ indices v scope ↔ p.1 < 2 ^ v scope ∧ p.2 < 2 ^ v "k" := by
  simp [indices]

theorem encode_injective (v : String → Nat) (scope : String) (p q : Index)
    (hp : p ∈ indices v scope) (hq : q ∈ indices v scope)
    (he : encode v scope p = encode v scope q) : p = q := by
  have hp := (mem_indices v scope p).mp hp
  have hq := (mem_indices v scope q).mp hq
  unfold encode at he
  have hz : p.1 = q.1 := by
    have hh := congrArg (· % 2 ^ v scope) he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1,
      Nat.mod_eq_of_lt hq.1] using! hh
  rw [hz] at he
  exact Prod.ext hz (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he))

theorem context_values (c : Ctx) (v : String → Nat) (p : Index)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (context c p).lookupVar n = (values v p n : ℂ) := by
  intro n
  by_cases hz : n = "z"
  · subst n; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases ha : n = "a"
  · subst n; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  simpa [context, values, Ctx.lookupVar, Ctx.withVar, hz, ha, Ne.symm hz, Ne.symm ha] using! hv n

theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefsHere F c (v "dim") (family scope w) =
      ∑ p ∈ indices v scope, amplitude c v scope p • f_to_vec (v "dim")
        (basisOf gDefsHere F (context c p) w (fun _ ↦ false)) := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v scope) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv scope)))]
  simp only [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hk : (c.withVar "z" (z : ℂ)).lookupVar "k" = (v "k" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "k"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hk))]
  apply Finset.sum_congr rfl
  intro a _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hc := context_values c v (z, a) hv
  have hscope : (context c (z, a)).lookupVar scope = (v scope : ℂ) := by
    simpa [values, hsz, hsa] using! hc scope
  have hi : SExpr.evalF gDefsHere F (context c (z, a)) (ampIndex scope) =
      (encode v scope (z, a) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc "z"))
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 (v scope) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hscope))
        (valN_var _ _ _ _ _ (hc "a")))
  change SExpr.evalF gDefsHere F (context c (z, a)) (.amp "α" (ampIndex scope)) = _
  rw [SExpr.evalF, hi, toN_natCast]
  rfl

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (w : Writer) (hw : isBasisWriter w = true) :
    PreparedState gDefsHere F c (v "dim") { ket := family scope w } =
      superOf (v "dim") (indices v scope) (amplitude c v scope)
        (fun p ↦ basisOf gDefsHere F (context c p) w (fun _ ↦ false)) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v hv scope hsz hsa w hw]
  exact (superOf_eq_ket _ _ _ _).symm

/-- Address/product writer algebra shared by full and split spectator assertions. -/
theorem core_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (w : Writer) (background : Nat → Bool)
    (hw : basisOf gDefsHere (F + 2) c w (fun _ ↦ false) = background) (computed : Bool) :
    basisOf gDefsHere (F + 2) c
      ((w.tensor (.ketE (.var "a") pprAddrBand)).tensor
        (if computed then .ketE pprWordE pprPPBand else .ketConst false pprPPBand))
      (fun _ ↦ false) =
      writeBits (strideWires (v "ppBase") 1 (2 ^ v "k"))
        (if computed then ppWordN (v "a") (v "k") else 0)
        (writeBits (strideWires (v "addrBase") 1 (v "k")) (v "a") background) := by
  have va (n : String) := valN_var gDefsHere (F + 2) c n (v n) (hv n)
  have ha : Band.wires gDefsHere (F + 2) c pprAddrBand =
      strideWires (v "addrBase") 1 (v "k") := by
    simpa only [Nat.add_sub_cancel_left] using! wires_range_q _ _ _ _ _
      (v "addrBase") (v "addrBase" + v "k") (va "addrBase")
      (evalF_add_nat _ _ _ _ _ _ _ (va "addrBase") (va "k"))
  have hp : Band.wires gDefsHere (F + 2) c pprPPBand =
      strideWires (v "ppBase") 1 (2 ^ v "k") := by
    simpa only [Nat.add_sub_cancel_left] using! wires_range_q _ _ _ _ _
      (v "ppBase") (v "ppBase" + 2 ^ v "k") (va "ppBase")
      (evalF_add_nat _ _ _ _ _ _ _ (va "ppBase")
        (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va "k")))
  cases computed
  · change (Band.wires gDefsHere (F + 2) c pprPPBand).foldl
      (fun f q ↦ setAt f q false)
      (writeBits _ _ (basisOf _ _ _ _ (fun _ ↦ false))) = _
    rw [hw, ha, hp, valN_toN (va "a")]
    symm
    simpa only [List.foldl_map, writeBits, Nat.zero_testBit, label, ite_false,
      Bool.false_eq_true] using! congrArg
      (fun ws : List Nat ↦ ws.foldl (fun f q ↦ setAt f q false)
        (writeBits (strideWires (v "addrBase") 1 (v "k")) (v "a")
          background))
      (List.zipIdx_map_fst 0 (strideWires (v "ppBase") 1 (2 ^ v "k")))
  · change writeBits _ (toN (SExpr.evalF _ _ _ pprWordE))
      (writeBits _ _ (basisOf _ _ _ _ (fun _ ↦ false))) = _
    rw [hw, ha, hp, valN_toN (va "a"),
      HoarePowerProductRelease.word_value F c (v "k") (v "a") (hv "k") (hv "a"), toN_natCast]
    rfl

#verify_clean core_basis

theorem writer_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String) (computed : Bool)
    (hz : v "z" < 2 ^ v scope) :
    basisOf gDefsHere (F + 2) c (writer scope computed) (fun _ ↦ false) =
      label v computed (v "z", v "a") := by
  have va (n : String) := valN_var gDefsHere (F + 2) c n (v n) (hv n)
  have hs : basisOf gDefsHere (F + 2) c
      (.ketE (.var "z") (.range .q (.lit 0) (.var scope))) (fun _ ↦ false) =
      fun q ↦ (v "z").testBit q := by
    funext q
    rw [basisOf_range_eval _ _ _ _ _ _ _ _ (va scope) (va "z")]
    split_ifs with hq
    · rfl
    · exact (Nat.testBit_eq_false_of_lt
        (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  exact core_basis F c v hv _ _ hs computed

theorem label_product (v : String → Nat) (computed : Bool) (p : Index)
    (j : Nat) (hj : j < 2 ^ v "k") :
    label v computed p (v "ppBase" + j) =
      if computed then ppUpto p.2 j (v "k") else false := by
  unfold label
  rw [show v "ppBase" + j = v "ppBase" + 1 * j by omega,
    writeBits_stride_at _ _ _ (by decide) _ _ j hj]
  cases computed <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_testBit]
  exact testBit_ppWordN _ _ _ hj

theorem label_address (v : String → Nat) (computed : Bool) (p : Index)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase") (j : Nat) (hj : j < v "k") :
    label v computed p (v "addrBase" + j) = p.2.testBit j := by
  unfold label
  rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
  simpa only [Nat.one_mul] using! writeBits_stride_at (v "addrBase") 1 p.2
    (by decide) (v "k") (fun q ↦ p.1.testBit q) j hj

theorem label_off (v : String → Nat) (computed : Bool) (p : Index) (q : Nat)
    (hq : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j) :
    label v computed p q =
      writeBits (strideWires (v "addrBase") 1 (v "k")) p.2 (fun i ↦ p.1.testBit i) q := by
  unfold label
  exact writeBits_stride_off _ _ _ _ _ _ (by simpa only [Nat.one_mul] using! hq)

theorem compute_label (v : String → Nat) (p : Index) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase") :
    GidneyEkera2021.HoarePowerProductCoh.action (v "addrBase") (v "ppBase") (v "k")
      (label v false p) = label v true p := by
  have hh := GidneyEkera2021.HoarePowerProductCoh.action_bands
    (v "addrBase") (v "ppBase") (v "k") p.2 hk hsep (label v false p)
    (fun j hj ↦ label_product v false p j hj) (label_address v false p hsep)
  funext q
  by_cases hp : ∃ j < 2 ^ v "k", q = v "ppBase" + j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [hh.1 j hj, label_product v true p j hj]
    rfl
  · have hq : ∀ j < 2 ^ v "k", q ≠ v "ppBase" + j := by
      intro j hj he
      exact hp ⟨j, hj, he⟩
    change LookupPP.ppAct (v "k") (v "addrBase") (v "ppBase") (label v false p) q = _
    rw [ppAct_off _ _ _ hk hsep _ q (by
      rintro ⟨j, hj, he⟩
      exact hq j hj he), label_off v false p q hq, label_off v true p q hq]

#verify_clean mem_indices
#verify_clean encode_injective
#verify_clean context_values
#verify_clean family_vector
#verify_clean family_density
#verify_clean writer_basis
#verify_clean label_product
#verify_clean label_address
#verify_clean label_off
#verify_clean compute_label

end FormalRV.Audit.Gidney2025.HoareProductFamily
