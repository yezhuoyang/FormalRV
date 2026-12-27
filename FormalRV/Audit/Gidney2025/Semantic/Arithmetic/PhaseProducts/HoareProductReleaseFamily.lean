import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamilyChannels
import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareLookupWriters

/-!
# Release family: fresh records and spectators

This module states the coherent release family: it prepares fresh records explicitly (`recordBand`, `input`,
`input_prepared`, `release_prepared`) and keeps spectators below their base (`spectator`, `spectatorInput`,
`spectatorOutput`, `member`, with `spectator_basis` and `spectator_member_basis`). The source binding and
its `Block`/locality wrapper are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductReleaseFamily

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily
open HoareProductFamilyChannels (prepared_family label_above member_basis records release_marginal)
open HoarePowerProductRelease (freshRecords recordWidth width_value)

def recordBand : Band := .range .q (.var "cb") ((SExpr.var "cb").add recordWidth)

def input : Writer := (writer "cb" true).tensor freshRecords

theorem record_wires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    recordBand.wires gDefsHere F c = strideWires (v "cb") 1 (2 ^ v "k" - v "k" - 1) := by
  have hcb := valN_var gDefsHere F c "cb" (v "cb") (hv "cb")
  simpa only [Nat.add_sub_cancel_left] using! wires_range_q gDefsHere F c
    (.var "cb") ((SExpr.var "cb").add recordWidth)
    (v "cb") (v "cb" + (2 ^ v "k" - v "k" - 1)) hcb
    (evalF_add_nat _ _ _ _ _ _ _ hcb (width_value F c (v "k") (hv "k")))

theorem input_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") (p : Index) (hp : p ∈ indices v "cb") :
    basisOf gDefsHere (F + 2) (context c p) input (fun _ ↦ false) = label v true p := by
  change basisOf gDefsHere (F + 2) (context c p) (.ketConst false recordBand)
    (basisOf gDefsHere (F + 2) (context c p) (writer "cb" true) (fun _ ↦ false)) = _
  rw [member_basis F c v hv "cb" (by decide) (by decide) true p hp]
  apply basisOf_ketConst_of_agrees
  intro q hq
  rw [record_wires (F + 2) (context c p) (values v p) (context_values c v p hv)] at hq
  have hq' : ∃ j < 2 ^ v "k" - v "k" - 1, q = v "cb" + j := by
    simpa [strideWires, values, List.mem_map, List.mem_range, eq_comm] using! hq
  obtain ⟨j, _, rfl⟩ := hq'
  exact label_above v true p hsep hcb ((mem_indices v "cb" p).mp hp).1 _ (by omega)

theorem input_prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") :
    PreparedState gDefsHere (F + 2) c (v "dim") { ket := family "cb" input } =
      superOf (v "dim") (indices v "cb") (amplitude c v "cb") (label v true) := by
  rw [family_density (F + 2) c v hv "cb" (by decide) (by decide) input rfl]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (input_basis F c v hv hsep hcb)

theorem release_prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb")
    (hfit : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim")
    (rs : List Nat) (hrs : ∀ q ∈ records v, q ∈ rs) :
    forgetRest (v "dim") rs
      (c_eval (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
        (v "ppBase") (v "cb") PPRelease.lamCZ)
        (PreparedState gDefsHere (F + 2) c (v "dim") { ket := family "cb" input })) =
      forgetRest (v "dim") rs (PreparedState gDefsHere (F + 2) c (v "dim")
        { ket := family "cb" (writer "cb" false) }) := by
  rw [input_prepared F c v hv hsep hcb,
    prepared_family F c v hv "cb" (by decide) (by decide) false]
  exact release_marginal v hsep hcb hfit rs hrs _

#verify_clean record_wires
#verify_clean input_basis
#verify_clean input_prepared
#verify_clean release_prepared

/-! Preserve all spectator wires except the release's own measurement records. -/

def recordEnd : SExpr := .add (.var "cb") recordWidth

def endRecord (v : String → Nat) : Nat := v "cb" + (2 ^ v "k" - v "k" - 1)

def prefixExpr : SExpr :=
  .add (.add (.var "ppBase") (.pow (.lit 2) (.var "k"))) (.var "keep")

def keepBase (v : String → Nat) : Nat := v "ppBase" + 2 ^ v "k" + v "keep"

def keepValues (v : String → Nat) (keep : Nat) (n : String) : Nat :=
  if n = "keep" then keep else v n

theorem keep_lookup (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (keep : Nat) (n : String) :
    (c.withVar "keep" (keep : ℂ)).lookupVar n = (keepValues v keep n : ℂ) := by
  rw [CtxCongr.lookupVar_withVar]
  by_cases hn : n = "keep"
  · subst n; simp [keepValues]
  · simp [keepValues, hn, Ne.symm hn, hv]

theorem prefix_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefsHere F c prefixExpr = (keepBase v : ℂ) := by
  have va (n : String) := valN_var gDefsHere F c n (v n) (hv n)
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va "ppBase")
    (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va "k"))) (va "keep")

def spectator : Writer :=
  (Writer.ketE (.var "z") (.range .q (.lit 0) prefixExpr)).tensor
    (.ketE (.shr (.var "z") recordEnd) (.range .q recordEnd (.var "dim")))

def spectatorOutput (computed : Bool) : Writer :=
  (spectator.tensor (.ketE (.var "a") GidneyEkera2021.SemanticProof.pprAddrBand)).tensor
    (if computed then .ketE GidneyEkera2021.SemanticProof.pprWordE
      GidneyEkera2021.SemanticProof.pprPPBand
    else .ketConst false GidneyEkera2021.SemanticProof.pprPPBand)

def spectatorInput : Writer := (spectatorOutput true).tensor freshRecords

noncomputable def spect (v : String → Nat) (z : Nat) : Nat → Bool :=
  writeBits (strideWires (endRecord v) 1 (v "dim" - endRecord v)) (z >>> endRecord v)
    (writeBits (strideWires 0 1 (keepBase v)) z (fun _ ↦ false))

noncomputable def member (v : String → Nat) (p : Index) : Index :=
  (bitWord (spect v p.1) (v "dim"), p.2)

theorem end_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefsHere F c recordEnd = (endRecord v : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb")) (width_value F c _ (hv "k"))

theorem spect_outside (v : String → Nat) (z q : Nat) (hq : q < v "dim")
    (hkeep : keepBase v ≤ v "cb") (hout : q < keepBase v ∨ endRecord v ≤ q) :
    spect v z q = z.testBit q := by
  exact HoareLookupWriters.split_spectator_at _ _ _ z q
    (hkeep.trans (Nat.le_add_right _ _)) hq hout

theorem spect_record (v : String → Nat) (z q : Nat)
    (hq : keepBase v ≤ q ∧ q < endRecord v) : spect v z q = false := by
  exact HoareLookupWriters.split_spectator_inside _ _ _ z q hq

theorem member_bits (v : String → Nat) (p : Index)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim") :
    (fun q ↦ (member v p).1.testBit q) = spect v p.1 := by
  funext q
  by_cases hq : q < v "dim"
  · exact testBit_bitWord _ _ _ hq
  · have he : keepBase v ≤ endRecord v := hkeep.trans (Nat.le_add_right _ _)
    rw [show (member v p).1.testBit q = false from Nat.testBit_eq_false_of_lt
      ((bitWord_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    unfold spect
    rw [writeBits_stride_off _ _ _ _ _ _ (by intro i hi; omega),
      writeBits_stride_off _ _ _ _ _ _ (by intro i hi; omega)]

theorem spectator_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    basisOf gDefsHere F c spectator (fun _ ↦ false) = spect v (v "z") := by
  have va (n : String) := valN_var gDefsHere F c n (v n) (hv n)
  have he := end_value F c v hv
  have hLo := wires_range_q gDefsHere F c (.lit 0) prefixExpr 0 (keepBase v)
    (evalF_lit_any _ _ _ _) (prefix_value F c v hv)
  have hHi := wires_range_q gDefsHere F c recordEnd (.var "dim")
    (endRecord v) (v "dim") he (va "dim")
  have hsh := valN_shr gDefsHere F c (.var "z") recordEnd (v "z") (endRecord v) (va "z") he
  simp only [spectator, basisOf, hLo, hHi, Nat.sub_zero, valN_toN (va "z"),
    valN_toN hsh, spect, Nat.shiftRight_eq_div_pow]

theorem spectator_output_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (computed : Bool)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim") :
    basisOf gDefsHere (F + 2) c (spectatorOutput computed) (fun _ ↦ false) =
      label v computed (member v (v "z", v "a")) := by
  rw [HoareProductFamily.label, member_bits v _ hkeep hfit]
  exact core_basis F c v hv spectator _ (spectator_basis (F + 2) c v hv) computed

#verify_clean prefix_value
#verify_clean keep_lookup
#verify_clean end_value
#verify_clean spect_outside
#verify_clean spect_record
#verify_clean member_bits
#verify_clean spectator_basis
#verify_clean spectator_output_basis

theorem spectator_member_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (computed : Bool) (p : Index)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim") :
    basisOf gDefsHere (F + 2) (context c p) (spectatorOutput computed) (fun _ ↦ false) =
      label v computed (member v p) := by
  have hb := spectator_output_basis F (context c p) (values v p) (context_values c v p hv)
    computed (by simpa [keepBase, values] using! hkeep)
    (by simpa only [endRecord, values] using! hfit)
  simpa only [label, member, spect, keepBase, endRecord, values] using! hb

theorem member_record (v : String → Nat) (computed : Bool) (p : Index)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ keepBase v)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim")
    (q : Nat) (hq : keepBase v ≤ q ∧ q < endRecord v) :
    label v computed (member v p) q = false := by
  have hp := Nat.two_pow_pos (v "k")
  rw [label_off _ _ _ q (by intro j hj; omega),
    writeBits_stride_off _ _ _ _ _ _ (by intro j hj; omega)]
  rw [congrFun (member_bits v p hkeep hfit) q]
  exact spect_record v p.1 q hq

theorem spectator_input_basis (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ keepBase v)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim")
    (p : Index) :
    basisOf gDefsHere (F + 2) (context c p) spectatorInput (fun _ ↦ false) =
      label v true (member v p) := by
  change basisOf gDefsHere (F + 2) (context c p) (.ketConst false recordBand)
    (basisOf gDefsHere (F + 2) (context c p) (spectatorOutput true) (fun _ ↦ false)) = _
  rw [spectator_member_basis F c v hv true p hkeep hfit]
  apply basisOf_ketConst_of_agrees
  intro q hq
  rw [record_wires (F + 2) (context c p) (values v p) (context_values c v p hv)] at hq
  have hm : ∃ j < 2 ^ v "k" - v "k" - 1, q = v "cb" + j := by
    simpa [strideWires, values, List.mem_map, List.mem_range, eq_comm] using! hq
  obtain ⟨j, hj, rfl⟩ := hm
  exact member_record v true p hsep hcb hkeep hfit _ ⟨by omega, by unfold endRecord; omega⟩

theorem spectator_output_prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (computed : Bool)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim") :
    PreparedState gDefsHere (F + 2) c (v "dim")
      { ket := family "dim" (spectatorOutput computed) } =
      superOf (v "dim") (indices v "dim") (amplitude c v "dim")
        (fun p ↦ label v computed (member v p)) := by
  rw [family_density (F + 2) c v hv "dim" (by decide) (by decide) _
    (by cases computed <;> rfl)]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun p _ ↦ spectator_member_basis F c v hv computed p hkeep hfit)

theorem spectator_input_prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ keepBase v)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim") :
    PreparedState gDefsHere (F + 2) c (v "dim") { ket := family "dim" spectatorInput } =
      superOf (v "dim") (indices v "dim") (amplitude c v "dim")
        (fun p ↦ label v true (member v p)) := by
  rw [family_density (F + 2) c v hv "dim" (by decide) (by decide) _ rfl]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun p _ ↦ spectator_input_basis F c v hv hsep hcb hkeep hfit p)

/-- The existing release-body proof establishes the enlarged source assertion's prepared row. -/
theorem spectator_release_prepared (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ keepBase v)
    (hkeep : keepBase v ≤ v "cb") (hfit : endRecord v ≤ v "dim")
    (rs : List Nat) (hrs : ∀ q ∈ records v, q ∈ rs) :
    forgetRest (v "dim") rs
      (c_eval (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
        (v "ppBase") (v "cb") PPRelease.lamCZ)
        (PreparedState gDefsHere (F + 2) c (v "dim")
          { ket := family "dim" spectatorInput })) =
      forgetRest (v "dim") rs (PreparedState gDefsHere (F + 2) c (v "dim")
        { ket := family "dim" (spectatorOutput false) }) := by
  rw [spectator_input_prepared F c v hv hsep hcb hkeep hfit,
    spectator_output_prepared F c v hv false hkeep hfit]
  have hw := PPRelease.wsum_relW_full (v "k")
  have step := GidneyEkera2021.HoarePPReleaseCoh.release_superposition
    (v "dim") (v "k") (v "addrBase") (v "ppBase") (v "cb") hsep (hcb.trans hkeep)
    (by unfold endRecord at hfit; omega) (indices v "dim") (amplitude c v "dim")
    (fun p ↦ label v true (member v p)) Prod.snd
    (fun p _ j hj ↦ label_address v true (member v p) hsep j hj)
    (fun p _ j hj ↦ label_product v true (member v p) j hj)
    (fun p _ j hj ↦ member_record v true p hsep hcb hkeep hfit _
      ⟨by omega, by unfold endRecord; omega⟩)
  rw [step, FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _
    (fun p _ ↦ HoareProductFamilyChannels.release_label v (member v p) hsep)]
  simpa only [HoareProductFamilyChannels.records, List.length_map, List.length_range] using!
    FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix
      (v "dim") (records v) rs hrs
      (superOf (v "dim") (indices v "dim") (amplitude c v "dim")
        (fun p ↦ label v false (member v p)))

#verify_clean spectator_member_basis
#verify_clean member_record
#verify_clean spectator_input_basis
#verify_clean spectator_output_prepared
#verify_clean spectator_input_prepared
#verify_clean spectator_release_prepared

end FormalRV.Audit.Gidney2025.HoareProductReleaseFamily
