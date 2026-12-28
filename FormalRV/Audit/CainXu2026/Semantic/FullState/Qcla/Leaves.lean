import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Final
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaBands
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCcx
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCLevelRow
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaPRoundsRow
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarryRows
import FormalRV.Audit.CainXu2026.Semantic.Cleanup.HoareDeferredLowering
import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Runway.HoareRunwayLowering
import FormalRV.QParamSpec.Basis.Arithmetic.CcxLevelBasis
import FormalRV.Examples.Lookup.LookupGeneric
import FormalRV.Arithmetic.Corpus.CorpusArithCuccaroRail

/-!
# Cain–Xu full-state leaves: band leaves and carry-tree level leaves

This module proves the gate-loop leaves of Cain–Xu's carry-lookahead adder under their full-state
rows. It defines one word per gate-loop shape (`xWN`, `cxWN`, `ccxWN`) with their pair actions, and
the general leaf lemma `row_at`. It proves the four band leaves `qclaNotB`, `qclaInitP`, `qclaSumIn`
and `qclaInitG` (`notB_block`, `initP_block`, `sumIn_block`, `initG_block`) against the define table
`cxNewDefs`, and the three carry-tree level leaves (`pLevelWN`, `gLevelWN`, `cLevelWN`;
`pLevel_parsedCall`, `gLevel_parsedCall`, `cLevel_parsedCall`). It ends with what one level's word
does to the carry-tree bands (`pLevelWN_tree`, `gLevelWN_tree`, `cLevelWN_tree`). `Rounds` builds on
it.
-/

set_option autoImplicit false

/-! ## Cain–Xu full-state leaves: one word per gate-loop shape

Every QCLA leaf is one `for` loop of `X`, `CX` or `CCX` gates on affine wires.  Its full-state row
reads `Σ z . α(z)|z⟩ ↦ Σ z . α(z)|W(z)⟩` with `W` one of three source defines:

    xWord(m, z, ta, ts)                   = z ⊕ Σ k < m . 2^(ta + ts*k)
    cxWord(m, z, ca, cs, ta, ts)          = z ⊕ Σ k < m . bit(z, ca + cs*k)*2^(ta + ts*k)
    ccxWord(m, z, ca, cs, da, ds, ta, ts)
      = z ⊕ Σ k < m . bit(z, ca+cs*k)*bit(z, da+ds*k)*2^(ta+ts*k)

The controls are read from the input word `z`, so each row needs its controls off its targets. -/

namespace FormalRV.Audit.CainXu2026.LevelWords

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### The three loop words -/

def xWN (m z ta ts : Nat) : Nat := Nat.xor z (maskN m ta ts (fun _ ↦ 1))

def cxWN (m z ca cs ta ts : Nat) : Nat :=
  Nat.xor z (maskN m ta ts (fun k ↦ bitN z (ca + cs * k)))

def ccxWN (m z ca cs da ds ta ts : Nat) : Nat :=
  Nat.xor z (maskN m ta ts (fun k ↦ bitN z (ca + cs * k) * bitN z (da + ds * k)))

theorem xWN_bits (m z ta ts : Nat) (hts : 0 < ts) (q : Nat) :
    (xWN m z ta ts).testBit q = Gate.applyNat (xLevel ta ts m) (Nat.testBit z) q := by
  have hb : ∀ k, (fun _ : Nat ↦ 1) k < 2 := fun _ ↦ Nat.one_lt_two
  rw [xWN, nat_xor_eq, Nat.testBit_xor]
  by_cases hq : ∃ i, i < m ∧ q = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [xLevel_at ta ts hts _ m i hi, testBit_maskN_at m ta ts _ hts hb i hi]
    simp
  · simp only [not_exists, not_and] at hq
    rw [xLevel_off ta ts _ q m (fun k hk ↦ hq k hk),
      testBit_maskN_off m ta ts _ hts hb q (fun k hk ↦ hq k hk), Bool.xor_false]

theorem cxWN_bits (m z ca cs ta ts : Nat) (hts : 0 < ts)
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j) (q : Nat) :
    (cxWN m z ca cs ta ts).testBit q = Gate.applyNat (cxLevel ca cs ta ts m) (Nat.testBit z) q := by
  have hb : ∀ k, bitN z (ca + cs * k) < 2 := fun k ↦ by unfold bitN; split <;> decide
  rw [cxWN, nat_xor_eq, Nat.testBit_xor]
  by_cases hq : ∃ i, i < m ∧ q = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [cxLevel_at ca cs ta ts hts _ m hct i hi, testBit_maskN_at m ta ts _ hts hb i hi,
      bitN_eq_one]
  · simp only [not_exists, not_and] at hq
    rw [cxLevel_off ca cs ta ts _ q m (fun k hk ↦ hq k hk),
      testBit_maskN_off m ta ts _ hts hb q (fun k hk ↦ hq k hk), Bool.xor_false]

theorem ccxWN_bits (m z ca cs da ds ta ts : Nat) (hts : 0 < ts)
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j)
    (hdt : ∀ i, i < m → ∀ j, j < m → da + ds * i ≠ ta + ts * j) (q : Nat) :
    (ccxWN m z ca cs da ds ta ts).testBit q
      = Gate.applyNat (ccxLevel ca cs da ds ta ts m) (Nat.testBit z) q := by
  have hb : ∀ k, bitN z (ca + cs * k) * bitN z (da + ds * k) < 2 := fun k ↦ bitN_mul_lt _ _ _
  rw [ccxWN, nat_xor_eq, Nat.testBit_xor]
  by_cases hq : ∃ i, i < m ∧ q = ta + ts * i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [ccxLevel_at ca cs da ds ta ts hts _ m hct hdt i hi,
      testBit_maskN_at m ta ts _ hts hb i hi, bitN_mul_eq_one]
  · simp only [not_exists, not_and] at hq
    rw [ccxLevel_off ca cs da ds ta ts _ q m (fun k hk ↦ hq k hk),
      testBit_maskN_off m ta ts _ hts hb q (fun k hk ↦ hq k hk), Bool.xor_false]

theorem x_pairAction (dim m ta ts : Nat) (hts : 0 < ts)
    (hwt : Gate.WellTyped dim (xLevel ta ts m)) :
    PairAction (gateCom dim (xLevel ta ts m)) id (fun z ↦ word dim (xWN m z ta ts)) :=
  gate_pairAction dim _ hwt _ (fun z q _ ↦ (xWN_bits m z ta ts hts q).symm)

theorem cx_pairAction (dim m ca cs ta ts : Nat) (hts : 0 < ts)
    (hwt : Gate.WellTyped dim (cxLevel ca cs ta ts m))
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j) :
    PairAction (gateCom dim (cxLevel ca cs ta ts m)) id
      (fun z ↦ word dim (cxWN m z ca cs ta ts)) :=
  gate_pairAction dim _ hwt _ (fun z q _ ↦ (cxWN_bits m z ca cs ta ts hts hct q).symm)

theorem ccx_pairAction (dim m ca cs da ds ta ts : Nat) (hts : 0 < ts)
    (hwt : Gate.WellTyped dim (ccxLevel ca cs da ds ta ts m))
    (hct : ∀ i, i < m → ∀ j, j < m → ca + cs * i ≠ ta + ts * j)
    (hdt : ∀ i, i < m → ∀ j, j < m → da + ds * i ≠ ta + ts * j) :
    PairAction (gateCom dim (ccxLevel ca cs da ds ta ts m)) id
      (fun z ↦ word dim (ccxWN m z ca cs da ds ta ts)) :=
  gate_pairAction dim _ hwt _
    (fun z q _ ↦ (ccxWN_bits m z ca cs da ds ta ts hts hct hdt q).symm)

#verify_clean ccx_pairAction

end FormalRV.Audit.CainXu2026.LevelWords

/-! ## The four band leaves under their full-state rows (proposed source) -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-- the define table: production's, parsed once in `ProgramProof` -/
abbrev cxNewDefs : DefEnv := FormalRV.Audit.CainXu2026.ProgramProof.cxDefs

qparmspec_def sNotB from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaNotB"
qparmspec_def sInitP from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaInitP"
qparmspec_def sSumIn from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaSumIn"
qparmspec_def sInitG from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaInitG"

/-! ### Context lookups -/

/-- a parsed `∀ i < N . ∀ j < M . A ≠ B` clause, read as a Lean fact -/
theorem disj_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (N M A B : SExpr) (n m : Nat)
    (a b : Nat → Nat)
    (hN : SExpr.evalF de fuel c N = (n : ℂ))
    (hM : ∀ i : Nat, SExpr.evalF de fuel (c.withVar "i" (i : ℂ)) M = (m : ℂ))
    (hA : ∀ i j : Nat,
      SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)) A = (a i : ℂ))
    (hB : ∀ i j : Nat,
      SExpr.evalF de fuel ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)) B = (b j : ℂ))
    (h : SProp'.holds de fuel c (.allLt "i" N (.allLt "j" M (.cmp .ne A B)))) :
    ∀ i, i < n → ∀ j, j < m → a i ≠ b j := by
  intro i hi j hj
  have h' : ∀ k : ℕ, k < toN (SExpr.evalF de fuel c N) →
      ∀ k' : ℕ, k' < toN (SExpr.evalF de fuel (c.withVar "i" (k : ℂ)) M) →
        SProp'.holds de fuel ((c.withVar "i" (k : ℂ)).withVar "j" (k' : ℂ)) (.cmp .ne A B) := h
  exact ne_of_holds _ _ _ _ _ _ _ (hA i j) (hB i j)
    (h' i (by rw [hN, toN_natCast]; exact hi) j (by rw [hM i, toN_natCast]; exact hj))

/-! ### The loop-word defines, as values -/

theorem new_bit_lookup : cxNewDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

def tgtE : SExpr := (SExpr.var "ta").add ((SExpr.var "ts").mul (SExpr.var "k"))

def xBody : SExpr := (SExpr.var "z").xor (.sum "k" (.var "m") ((SExpr.lit 2).pow tgtE))

def cxBody : SExpr :=
  (SExpr.var "z").xor (.sum "k" (.var "m")
    ((SExpr.app "bit" [.var "z", (SExpr.var "ca").add ((SExpr.var "cs").mul (.var "k"))]).mul
      ((SExpr.lit 2).pow tgtE)))

def ccxBody : SExpr :=
  (SExpr.var "z").xor (.sum "k" (.var "m")
    (((SExpr.app "bit" [.var "z", (SExpr.var "ca").add ((SExpr.var "cs").mul (.var "k"))]).mul
        (SExpr.app "bit" [.var "z", (SExpr.var "da").add ((SExpr.var "ds").mul (.var "k"))])).mul
      ((SExpr.lit 2).pow tgtE)))

theorem new_xWord_lookup : cxNewDefs.find? (fun p => p.1 == "xWord")
    = some ("xWord", { params := ["m", "z", "ta", "ts"], body := xBody }) := rfl

theorem new_cxWord_lookup : cxNewDefs.find? (fun p => p.1 == "cxWord")
    = some ("cxWord", { params := ["m", "z", "ca", "cs", "ta", "ts"], body := cxBody }) := rfl

theorem new_ccxWord_lookup : cxNewDefs.find? (fun p => p.1 == "ccxWord")
    = some ("ccxWord",
        { params := ["m", "z", "ca", "cs", "da", "ds", "ta", "ts"], body := ccxBody }) := rfl

theorem tgt_value (F : Nat) (c : Ctx) (ta ts k : Nat) (hta : c.lookupVar "ta" = (ta : ℂ))
    (hts : c.lookupVar "ts" = (ts : ℂ)) :
    SExpr.evalF cxNewDefs F (c.withVar "k" (k : ℂ)) ((SExpr.lit 2).pow tgtE)
      = ((2 ^ (ta + ts * k) : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    (aff_value _ _ _ _ _ _ ta ts k (lk_ne _ (by decide) hta) (lk_ne _ (by decide) hts)
      (lookupVar_withVar_shadows _ _ _))

theorem bitAt_value (F : Nat) (c : Ctx) (x y : String) (z X Y k : Nat)
    (hx : "k" ≠ x) (hy : "k" ≠ y)
    (hz : c.lookupVar "z" = (z : ℂ)) (hX : c.lookupVar x = (X : ℂ))
    (hY : c.lookupVar y = (Y : ℂ)) :
    SExpr.evalF cxNewDefs (F + 1) (c.withVar "k" (k : ℂ))
      (SExpr.app "bit" [.var "z", (SExpr.var x).add ((SExpr.var y).mul (.var "k"))])
      = ((bitN z (X + Y * k) : Nat) : ℂ) :=
  bit_value_gen cxNewDefs new_bit_lookup F _ _ _ z (X + Y * k)
    (valN_var _ _ _ _ _ (lk_ne _ (by decide) hz))
    (aff_value _ _ _ _ _ _ X Y k (lk_ne _ hx hX) (lk_ne _ hy hY) (lookupVar_withVar_shadows _ _ _))

theorem xBody_value (F : Nat) (c : Ctx) (m z ta ts : Nat)
    (hm : toN (c.lookupVar "m") = m) (hz : c.lookupVar "z" = (z : ℂ))
    (hta : c.lookupVar "ta" = (ta : ℂ)) (hts : c.lookupVar "ts" = (ts : ℂ)) :
    SExpr.evalF cxNewDefs (F + 1) c xBody = (xWN m z ta ts : ℂ) := by
  refine valN_xor _ _ _ _ _ z _ (valN_var _ _ _ _ _ hz) ?_
  refine (evalF_sum_nat cxNewDefs (F + 1) c "k" (.var "m") _ m (fun k ↦ 1 * 2 ^ (ta + ts * k))
    (by rw [evalF_var_any]; exact hm) (fun k _ ↦ ?_)).trans rfl
  show _ = ((1 * 2 ^ (ta + ts * k) : Nat) : ℂ)
  rw [one_mul]
  exact tgt_value _ c ta ts k hta hts

theorem cxBody_value (F : Nat) (c : Ctx) (m z ca cs ta ts : Nat)
    (hm : toN (c.lookupVar "m") = m) (hz : c.lookupVar "z" = (z : ℂ))
    (hca : c.lookupVar "ca" = (ca : ℂ)) (hcs : c.lookupVar "cs" = (cs : ℂ))
    (hta : c.lookupVar "ta" = (ta : ℂ)) (hts : c.lookupVar "ts" = (ts : ℂ)) :
    SExpr.evalF cxNewDefs (F + 1) c cxBody = (cxWN m z ca cs ta ts : ℂ) := by
  refine valN_xor _ _ _ _ _ z _ (valN_var _ _ _ _ _ hz) ?_
  refine (evalF_sum_nat cxNewDefs (F + 1) c "k" (.var "m") _ m
    (fun k ↦ bitN z (ca + cs * k) * 2 ^ (ta + ts * k))
    (by rw [evalF_var_any]; exact hm) (fun k _ ↦ ?_)).trans rfl
  exact evalF_mul_nat _ _ _ _ _ _ _
    (bitAt_value F c "ca" "cs" z ca cs k (by decide) (by decide) hz hca hcs)
    (tgt_value _ c ta ts k hta hts)

theorem ccxBody_value (F : Nat) (c : Ctx) (m z ca cs da ds ta ts : Nat)
    (hm : toN (c.lookupVar "m") = m) (hz : c.lookupVar "z" = (z : ℂ))
    (hca : c.lookupVar "ca" = (ca : ℂ)) (hcs : c.lookupVar "cs" = (cs : ℂ))
    (hda : c.lookupVar "da" = (da : ℂ)) (hds : c.lookupVar "ds" = (ds : ℂ))
    (hta : c.lookupVar "ta" = (ta : ℂ)) (hts : c.lookupVar "ts" = (ts : ℂ)) :
    SExpr.evalF cxNewDefs (F + 1) c ccxBody = (ccxWN m z ca cs da ds ta ts : ℂ) := by
  refine valN_xor _ _ _ _ _ z _ (valN_var _ _ _ _ _ hz) ?_
  refine (evalF_sum_nat cxNewDefs (F + 1) c "k" (.var "m") _ m
    (fun k ↦ bitN z (ca + cs * k) * bitN z (da + ds * k) * 2 ^ (ta + ts * k))
    (by rw [evalF_var_any]; exact hm) (fun k _ ↦ ?_)).trans rfl
  exact evalF_mul_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _
      (bitAt_value F c "ca" "cs" z ca cs k (by decide) (by decide) hz hca hcs)
      (bitAt_value F c "da" "ds" z da ds k (by decide) (by decide) hz hda hds))
    (tgt_value _ c ta ts k hta hts)

theorem xWord_value (F : Nat) (c : Ctx) (Me Ze TAe TSe : SExpr) (m z ta ts : Nat)
    (hM : toN (SExpr.evalF cxNewDefs (F + 1) c Me) = m)
    (hZ : SExpr.evalF cxNewDefs (F + 1) c Ze = (z : ℂ))
    (hTA : SExpr.evalF cxNewDefs (F + 1) c TAe = (ta : ℂ))
    (hTS : SExpr.evalF cxNewDefs (F + 1) c TSe = (ts : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c (.app "xWord" [Me, Ze, TAe, TSe]) = (xWN m z ta ts : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + 1) c "xWord" "xWord" _ _ new_xWord_lookup]
  apply xBody_value <;> simp [Ctx.lookupVar, hM, hZ, hTA, hTS]

theorem cxWord_value (F : Nat) (c : Ctx) (Me Ze CAe CSe TAe TSe : SExpr) (m z ca cs ta ts : Nat)
    (hM : toN (SExpr.evalF cxNewDefs (F + 1) c Me) = m)
    (hZ : SExpr.evalF cxNewDefs (F + 1) c Ze = (z : ℂ))
    (hCA : SExpr.evalF cxNewDefs (F + 1) c CAe = (ca : ℂ))
    (hCS : SExpr.evalF cxNewDefs (F + 1) c CSe = (cs : ℂ))
    (hTA : SExpr.evalF cxNewDefs (F + 1) c TAe = (ta : ℂ))
    (hTS : SExpr.evalF cxNewDefs (F + 1) c TSe = (ts : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c (.app "cxWord" [Me, Ze, CAe, CSe, TAe, TSe])
      = (cxWN m z ca cs ta ts : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + 1) c "cxWord" "cxWord" _ _ new_cxWord_lookup]
  apply cxBody_value <;> simp [Ctx.lookupVar, hM, hZ, hCA, hCS, hTA, hTS]

theorem ccxWord_value (F : Nat) (c : Ctx) (Me Ze CAe CSe DAe DSe TAe TSe : SExpr)
    (m z ca cs da ds ta ts : Nat)
    (hM : toN (SExpr.evalF cxNewDefs (F + 1) c Me) = m)
    (hZ : SExpr.evalF cxNewDefs (F + 1) c Ze = (z : ℂ))
    (hCA : SExpr.evalF cxNewDefs (F + 1) c CAe = (ca : ℂ))
    (hCS : SExpr.evalF cxNewDefs (F + 1) c CSe = (cs : ℂ))
    (hDA : SExpr.evalF cxNewDefs (F + 1) c DAe = (da : ℂ))
    (hDS : SExpr.evalF cxNewDefs (F + 1) c DSe = (ds : ℂ))
    (hTA : SExpr.evalF cxNewDefs (F + 1) c TAe = (ta : ℂ))
    (hTS : SExpr.evalF cxNewDefs (F + 1) c TSe = (ts : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c (.app "ccxWord" [Me, Ze, CAe, CSe, DAe, DSe, TAe, TSe])
      = (ccxWN m z ca cs da ds ta ts : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + 1) c "ccxWord" "ccxWord" _ _ new_ccxWord_lookup]
  apply ccxBody_value <;> simp [Ctx.lookupVar, hM, hZ, hCA, hCS, hDA, hDS, hTA, hTS]

#verify_clean xWord_value
#verify_clean ccxWord_value

end FormalRV.Audit.CainXu2026.CxFullLeaves

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Arithmetic.Corpus (val_var)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-- A gate-loop leaf meets a full-state row `|z⟩ ↦ |E⟩` when `E` reads as its word map and the
row's `requires` gives the loop's pair action. -/
theorem row_at (b : SpecBlock) (fu dim : Nat) (c : Ctx) (G : Gate) (E : SExpr)
    (w : Nat → Nat) (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet (.var "z") })
    (hE : b.ensures = some { ket := fullKet E }) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hQ : ∀ (a : Nat → ℂ) (z : Nat),
      SExpr.evalF cxNewDefs fu ((ampCtx c a).withVar "z" (z : ℂ)) E = (w z : ℂ))
    (hact : ∀ a, SProp'.holds cxNewDefs fu (ampCtx c a) b.requires →
      PairAction (gateCom dim G) id (fun z ↦ word dim (w z))) :
    Block b cxNewDefs fu c dim (gateCom dim G) :=
  block_of_pairAction b cxNewDefs fu dim c _ (.var "z") E id w hbind hA hE hd
    (fun _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) hQ hact

theorem lk_amp {c : Ctx} {s : String} {y : ℂ} (a : Nat → ℂ) (h : c.lookupVar s = y) :
    (ampCtx c a).lookupVar s = y := h

theorem stride_fit {qb st n dim : Nat} (hst : 0 < st) (hfit : qb + st * n ≤ dim) :
    ∀ k, k < n → qb + st * k < dim := fun k hk ↦ by
  have := Nat.mul_lt_mul_of_pos_left hk hst; omega

/-! ### `qclaNotB` -/

def notBE : SExpr := .app "xWord" [.var "n", .var "z", .var "qb", .var "st"]

theorem notB_block (F dim n qb st : Nat) (c : Ctx) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) :
    Block sNotB cxNewDefs (F + 2) c dim (gateCom dim (xLevel qb st n)) := by
  refine row_at sNotB (F + 2) dim c _ notBE (fun z ↦ xWN n z qb st) rfl rfl rfl hd ?_ ?_
  · intro a z
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    exact xWord_value F _ _ _ _ _ n z qb st
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    obtain ⟨h1, h2, h3⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h2
    have hfit : qb + st * n ≤ dim :=
      le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
        (valN_var _ _ _ _ _ hd) h3
    have hk := stride_fit hst0 hfit
    exact x_pairAction dim n qb st hst0
      (xLevel_wellTyped dim qb st (by have := hk 0 hn0; omega) n hk)

/-! ### `qclaInitP` -/

def initPE : SExpr := .app "cxWord" [.var "n", .var "z", .var "qa", .var "st", .var "qb", .var "st"]

theorem initP_block (F dim n qa qb st : Nat) (c : Ctx) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ)) (hqa : c.lookupVar "qa" = (qa : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ)) :
    Block sInitP cxNewDefs (F + 2) c dim (gateCom dim (cxLevel qa st qb st n)) := by
  refine row_at sInitP (F + 2) dim c _ initPE (fun z ↦ cxWN n z qa st qb st) rfl rfl rfl hd ?_ ?_
  · intro a z
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    exact cxWord_value F _ _ _ _ _ _ _ n z qa st qb st
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqa)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    obtain ⟨h1, h2, h3, h4, h5⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h2
    have hdisj := disj_of_holds _ _ (ampCtx c a) (.var "n") (.var "n")
      ((SExpr.var "qa").add ((SExpr.var "st").mul (.var "i")))
      ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "j"))) n n
      (fun i ↦ qa + st * i) (fun j ↦ qb + st * j) (valN_var _ _ _ _ _ hn)
      (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (fun i j ↦ aff_value _ _ _ _ _ _ qa st i
        (lk_ne _ (by decide) (lk_ne _ (by decide) hqa))
        (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
          (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)))
      (fun i j ↦ aff_value _ _ _ _ _ _ qb st j
        (lk_ne _ (by decide) (lk_ne _ (by decide) hqb))
        (lk_ne _ (by decide) (lk_ne _ (by decide) hst)) (lookupVar_withVar_shadows _ _ _)) h3
    have fa := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qa st n hqa hst hn)
      (valN_var _ _ _ _ _ hd) h4)
    have fb := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) h5)
    exact cx_pairAction dim n qa st qb st hst0
      (cxLevel_wellTyped dim qa st qb st (by have := fa 0 hn0; omega) n
        (fun k hk ↦ ⟨fa k hk, fb k hk, hdisj k hk k hk⟩)) hdisj

/-! ### `qclaSumIn` -/

def sumInE : SExpr := .app "cxWord" [.var "n", .var "z", .var "qz", .lit 1, .var "qb", .var "st"]

theorem sumIn_block (F dim n qb st qz : Nat) (c : Ctx) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqz : c.lookupVar "qz" = (qz : ℂ)) :
    Block sSumIn cxNewDefs (F + 2) c dim (gateCom dim (cxLevel qz 1 qb st n)) := by
  refine row_at sSumIn (F + 2) dim c _ sumInE (fun z ↦ cxWN n z qz 1 qb st) rfl rfl rfl hd ?_ ?_
  · intro a z
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    exact cxWord_value F _ _ _ _ _ _ _ n z qz 1 qb st
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqz)) (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    obtain ⟨h1, h2, h3, h4, h5⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h2
    have hdisj := disj_of_holds _ _ (ampCtx c a) (.var "n") (.var "n")
      ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "i")))
      ((SExpr.var "qz").add (.var "j")) n n
      (fun i ↦ qb + st * i) (fun j ↦ qz + j) (valN_var _ _ _ _ _ hn)
      (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (fun i j ↦ aff_value _ _ _ _ _ _ qb st i
        (lk_ne _ (by decide) (lk_ne _ (by decide) hqb))
        (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
          (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)))
      (fun i j ↦ evalF_add_nat _ _ _ _ _ qz j
        (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lk_ne _ (by decide) hqz)))
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) h3
    have fb := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) h4)
    have fz : qz + n ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
      (valN_var _ _ _ _ _ hd) h5
    have hct : ∀ i, i < n → ∀ j, j < n → qz + 1 * i ≠ qb + st * j :=
      fun i hi j hj ↦ by rw [Nat.one_mul]; exact (hdisj j hj i hi).symm
    exact cx_pairAction dim n qz 1 qb st hst0
      (cxLevel_wellTyped dim qz 1 qb st (by omega) n
        (fun k hk ↦ ⟨by omega, fb k hk, hct k hk k hk⟩)) hct

/-! ### `qclaInitG` -/

def initGE : SExpr := .app "ccxWord" [.var "n", .var "z", .var "qa", .var "st", .var "qb",
  .var "st", (SExpr.var "qz").add (.lit 1), .lit 1]

theorem initG_block (F dim n qa qb st qz : Nat) (c : Ctx) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hn : c.lookupVar "n" = (n : ℂ)) (hqa : c.lookupVar "qa" = (qa : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) :
    Block sInitG cxNewDefs (F + 2) c dim (gateCom dim (ccxLevel qa st qb st (qz + 1) 1 n)) := by
  refine row_at sInitG (F + 2) dim c _ initGE (fun z ↦ ccxWN n z qa st qb st (qz + 1) 1)
    rfl rfl rfl hd ?_ ?_
  · intro a z
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    exact ccxWord_value F _ _ _ _ _ _ _ _ _ n z qa st qb st (qz + 1) 1
      (val_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqa)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst))
      (evalF_add_nat _ _ _ _ _ qz 1 (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqz))
        (evalF_lit_any _ _ _ _))
      (evalF_lit_any _ _ _ _)
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqa := lk_amp a hqa
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h1
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h2
    have lkij : ∀ (s : String) (v : Nat) (i j : Nat), "i" ≠ s → "j" ≠ s →
        (ampCtx c a).lookupVar s = (v : ℂ) →
        (((ampCtx c a).withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar s = (v : ℂ) :=
      fun s v i j hi hj h ↦ lk_ne _ hj (lk_ne _ hi h)
    have zj : ∀ i j : Nat, SExpr.evalF cxNewDefs (F + 2)
        (((ampCtx c a).withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
        (((SExpr.var "qz").add (.var "j")).add (.lit 1)) = ((qz + j + 1 : Nat) : ℂ) :=
      fun i j ↦ evalF_add_nat _ _ _ _ _ (qz + j) 1
        (evalF_add_nat _ _ _ _ _ qz j
        (valN_var _ _ _ _ _ (lkij "qz" qz i j (by decide) (by decide) hqz))
          (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) (evalF_lit_any _ _ _ _)
    have ai : ∀ (s : String) (v : Nat), "i" ≠ s → "j" ≠ s →
        (ampCtx c a).lookupVar s = (v : ℂ) →
        ∀ i j : Nat, SExpr.evalF cxNewDefs (F + 2)
          (((ampCtx c a).withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
          ((SExpr.var s).add ((SExpr.var "st").mul (.var "i"))) = ((v + st * i : Nat) : ℂ) :=
      fun s v hsi hsj h i j ↦ aff_value _ _ _ _ _ _ v st i (lkij s v i j hsi hsj h)
        (lkij "st" st i j (by decide) (by decide) hst)
        (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
    have hN := valN_var cxNewDefs (F + 2) (ampCtx c a) "n" n hn
    have hM : ∀ i : Nat, SExpr.evalF cxNewDefs (F + 2) ((ampCtx c a).withVar "i" (i : ℂ))
        (.var "n") = (n : ℂ) := fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
    have dab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j :=
      disj_of_holds _ _ (ampCtx c a) (.var "n") (.var "n")
      ((SExpr.var "qa").add ((SExpr.var "st").mul (.var "i")))
      ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "j"))) n n
      (fun i ↦ qa + st * i) (fun j ↦ qb + st * j) hN hM
      (ai "qa" qa (by decide) (by decide) hqa)
      (fun i j ↦ aff_value _ _ _ _ _ _ qb st j (lkij "qb" qb i j (by decide) (by decide) hqb)
        (lkij "st" st i j (by decide) (by decide) hst) (lookupVar_withVar_shadows _ _ _)) h3
    have daz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1 :=
      disj_of_holds _ _ (ampCtx c a) (.var "n") (.var "n")
      ((SExpr.var "qa").add ((SExpr.var "st").mul (.var "i")))
      (((SExpr.var "qz").add (.var "j")).add (.lit 1)) n n
      (fun i ↦ qa + st * i) (fun j ↦ qz + j + 1) hN hM
      (ai "qa" qa (by decide) (by decide) hqa) zj h4
    have dbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1 :=
      disj_of_holds _ _ (ampCtx c a) (.var "n") (.var "n")
      ((SExpr.var "qb").add ((SExpr.var "st").mul (.var "i")))
      (((SExpr.var "qz").add (.var "j")).add (.lit 1)) n n
      (fun i ↦ qb + st * i) (fun j ↦ qz + j + 1) hN hM
      (ai "qb" qb (by decide) (by decide) hqb) zj h5
    have fa := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qa st n hqa hst hn)
      (valN_var _ _ _ _ _ hd) h6)
    have fb := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) h7)
    have fz : qz + n + 1 ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ (qz + n) 1
        (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) h8
    have hct : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + 1 + 1 * j :=
      fun i hi j hj he ↦ daz i hi j hj (by omega)
    have hdt : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + 1 + 1 * j :=
      fun i hi j hj he ↦ dbz i hi j hj (by omega)
    exact ccx_pairAction dim n qa st qb st (qz + 1) 1 (by decide)
      (ccxLevel_wellTyped dim qa st qb st (qz + 1) 1 (by omega) n
        (fun k hk ↦ ⟨fa k hk, fb k hk, by omega, dab k hk k hk, hct k hk k hk,
          hdt k hk k hk⟩))
      hct hdt

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## The three carry-tree level leaves under their full-state rows (proposed source) -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets pBase pBase_zero pBlock_lt pBlock_lt_n
  qz_target_fits pLevelGate gLevelGate cLevelGate pLevelGate_wellTyped gLevelGate_wellTyped
  cLevelGate_wellTyped qcCallPLevel qcCallGLevel qcCallCLevel qclaPLevel_lower_one
  qclaPLevel_lower_up qclaGLevel_lower_one qclaGLevel_lower_up qclaCLevel_lower_zero
  qclaCLevel_lower_up)
open FormalRV.Audit.SharedGadgets.WordContract FormalRV.Audit.CainXu2026.LevelWords
open Matrix

qparmspec_def sPLevel from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaPLevel"
qparmspec_def sGLevel from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaGLevel"
qparmspec_def sCLevel from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCLevel"

/-! ### The level words, argument for argument with the level gates -/

def pLevelWN (n qb st qx : Nat) : Nat → Nat → Nat
  | 0, z => ccxWN (n / 2 ^ 1 - 1) z (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
      (qx + pBase n 0 + 1) 1
  | t + 1, z => ccxWN (n / 2 ^ (t + 2) - 1) z (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
      (qx + pBase n (t + 1) + 1) 1

def gLevelWN (n qb st qz qx : Nat) : Nat → Nat → Nat
  | 0, z => ccxWN (n / 2) z (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2
  | t + 1, z => ccxWN (n / 2 ^ (t + 2)) z (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
      (qz + 2 ^ (t + 2)) (2 ^ (t + 2))

def cLevelWN (n qb st qz qx : Nat) : Nat → Nat → Nat
  | 0, z => ccxWN ((n + 1) / 2 - 1) z (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2
  | t + 1, z => ccxWN ((n / 2 ^ (t + 1) + 1) / 2 - 1) z (qz + 2 ^ (t + 2)) (2 ^ (t + 2))
      (qx + pBase n t + 2) 2 (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2))

/-- each P level's word reads, bit by bit, as that level's gates -/
theorem pLevelWN_bits (n qb st qx m z : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) (q : Nat) :
    (pLevelWN n qb st qx m z).testBit q
      = Gate.applyNat (pLevelGate n qb st qx m) (Nat.testBit z) q := by
  cases m with
  | zero =>
    have hmul : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    have h21 : n / 2 ^ 1 = n / 2 := by norm_num
    refine ccxWN_bits (n / 2 ^ 1 - 1) z (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
      (qx + pBase n 0 + 1) 1 (by omega) (fun i hi j hj => ?_) (fun i hi j hj => ?_) q
    · rw [h21] at hi hj
      rw [pBase_zero, show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
        show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
      exact hqbx (2 * (1 + i)) (by omega) (1 + j) (by omega)
    · rw [h21] at hi hj
      rw [pBase_zero, show qb + 3 * st + 2 * st * i = qb + st * (2 * (1 + i) + 1) from by ring,
        show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
      exact hqbx (2 * (1 + i) + 1) (by omega) (1 + j) (by omega)
  | succ t =>
    have hhalf : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
      rw [show t + 2 = (t + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
    have hcell : ∀ i, i < n / 2 ^ (t + 2) - 1 → 2 * (1 + i) + 1 < n / 2 ^ (t + 1) := by
      intro i hi
      generalize hA : n / 2 ^ (t + 1) = A at hhalf ⊢
      omega
    refine ccxWN_bits (n / 2 ^ (t + 2) - 1) z (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
      (qx + pBase n (t + 1) + 1) 1 (by omega) (fun i hi j hj => ?_) (fun i hi j hj => ?_) q
    · have h1 : pBase n t + (2 * (1 + i)) < pBase n (t + 1) + 1 :=
        pBlock_lt n t (t + 1) (2 * (1 + i)) (by omega) (by have := hcell i hi; omega)
      omega
    · have h1 : pBase n t + (2 * (1 + i) + 1) < pBase n (t + 1) + 1 :=
        pBlock_lt n t (t + 1) (2 * (1 + i) + 1) (by omega) (hcell i hi)
      omega

theorem gLevelWN_bits (n qb st qz qx m z : Nat) (hst : 0 < st)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) (q : Nat) :
    (gLevelWN n qb st qz qx m z).testBit q
      = Gate.applyNat (gLevelGate n qb st qz qx m) (Nat.testBit z) q := by
  cases m with
  | zero =>
    have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    refine ccxWN_bits (n / 2) z (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (by omega)
      (fun i _ j _ => by omega) (fun i hi j hj => ?_) q
    rw [show qb + st + 2 * st * i = qb + st * (2 * i + 1) from by ring,
      show qz + 2 + 2 * j = qz + (2 * j + 2) from by ring]
    exact hqbz _ (by omega) _ (by omega)
  | succ t =>
    have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
    have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
    have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
      rw [hpow, Nat.div_div_eq_div_mul]
    refine ccxWN_bits (n / 2 ^ (t + 2)) z (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
      (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (by omega) (fun i _ j _ => ?_) (fun i hi j hj => ?_) q
    · intro he
      have e1 : qz + 2 ^ (t + 1) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * i + 1) := by
        rw [hpow]; ring
      have e2 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) := by
        rw [hpow]; ring
      rw [e1, e2] at he
      have := Nat.eq_of_mul_eq_mul_left hpos
        (by omega : 2 ^ (t + 1) * (2 * i + 1) = 2 ^ (t + 1) * (2 * (j + 1)))
      omega
    · have hxfit : pBase n t + (2 * i + 1) < n := by
        refine pBlock_lt_n n t _ ?_
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      have hzfit : 2 ^ (t + 2) * (j + 1) ≤ n := qz_target_fits n (t + 1) j hj
      rw [show qx + pBase n t + 1 + 2 * i = qx + (pBase n t + (2 * i + 1)) from by ring,
        show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 2) * (j + 1) from by ring]
      exact hqxz _ hxfit _ hzfit

theorem cLevelWN_bits (n qb st qz qx m z : Nat) (hst : 0 < st)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) (q : Nat) :
    (cLevelWN n qb st qz qx m z).testBit q
      = Gate.applyNat (cLevelGate n qb st qz qx m) (Nat.testBit z) q := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases m with
  | zero =>
    refine ccxWN_bits ((n + 1) / 2 - 1) z (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 (by omega)
      (fun i _ j _ => by omega) (fun i hi j hj => ?_) q
    rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
      show qz + 3 + 2 * j = qz + (2 * (1 + j) + 1) from by ring]
    exact hqbz _ (by omega) _ (by omega)
  | succ t =>
    have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
    have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
    have hcell : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
        2 * (1 + i) + 1 ≤ n / 2 ^ (t + 1) := by
      intro i hi
      generalize hA : n / 2 ^ (t + 1) = A at hi ⊢
      omega
    refine ccxWN_bits ((n / 2 ^ (t + 1) + 1) / 2 - 1) z (qz + 2 ^ (t + 2)) (2 ^ (t + 2))
      (qx + pBase n t + 2) 2 (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) (by omega)
      (fun i _ j _ => ?_) (fun i hi j hj => ?_) q
    · intro he
      have e1 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * (1 + i)) := by
        rw [hpow]; ring
      have e2 : qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
          = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) := by rw [hpow]; ring
      rw [e1, e2] at he
      have := Nat.eq_of_mul_eq_mul_left hpos
        (by omega : 2 ^ (t + 1) * (2 * (1 + i)) = 2 ^ (t + 1) * (2 * (1 + j) + 1))
      omega
    · have hxfit : pBase n t + (2 * (1 + i)) < n :=
        pBlock_lt_n n t _ (by have := hcell i hi; omega)
      have hzfit : 2 ^ (t + 1) * (2 * (1 + j) + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + j) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
          Nat.mul_le_mul_left _ (hcell j hj)
        have h2 := hdml (t + 1)
        omega
      rw [show qx + pBase n t + 2 + 2 * i = qx + (pBase n t + 2 * (1 + i)) from by ring,
        show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
          = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) from by rw [hpow]; ring]
      exact hqxz _ hxfit _ hzfit

/-! ### The level defines, as values -/

theorem toN_natSub (x y : Nat) : toN (((x : ℕ) : ℂ) - ((y : ℕ) : ℂ)) = x - y := by
  have h : (((x : ℕ) : ℂ) - ((y : ℕ) : ℂ)) = ((((x : ℤ) - (y : ℤ) : ℤ)) : ℂ) := by
    push_cast; ring
  rw [toN, h, toI_intCast, Int.toNat_sub]

theorem cast_eq {z : ℂ} {a b : Nat} (h : z = (a : ℂ)) (e : a = b) : z = (b : ℂ) := e ▸ h

abbrev V (s : String) : SExpr := .var s
abbrev L (n : Nat) : SExpr := .lit n

/-- `qx + n - n//2^k` -/
def offE (k : SExpr) : SExpr := ((V "qx").add (V "n")).sub ((V "n").fdiv ((L 2).pow k))
def sm1 : SExpr := (V "s").sub (L 1)
def sm2 : SExpr := (V "s").sub (L 2)
def nDiv (k : SExpr) : SExpr := (V "n").fdiv ((L 2).pow k)

def pLevelBody : SExpr :=
  .iteCmp .eq sm1 (L 0)
    (.app "ccxWord" [(nDiv (V "s")).sub (L 1), V "z", (V "qb").add ((L 2).mul (V "st")),
      (L 2).mul (V "st"), (V "qb").add ((L 3).mul (V "st")), (L 2).mul (V "st"),
      (offE sm1).add (L 1), L 1])
    (.app "ccxWord" [(nDiv (V "s")).sub (L 1), V "z", (offE sm2).add (L 2), L 2,
      (offE sm2).add (L 3), L 2, (offE sm1).add (L 1), L 1])

def gLevelBody : SExpr :=
  .iteCmp .eq sm1 (L 0)
    (.app "ccxWord" [nDiv (V "s"), V "z", (V "qz").add (L 1), L 2, (V "qb").add (V "st"),
      (L 2).mul (V "st"), (V "qz").add (L 2), L 2])
    (.app "ccxWord" [nDiv (V "s"), V "z", (V "qz").add ((L 2).pow sm1), (L 2).pow (V "s"),
      (offE sm2).add (L 1), L 2, (V "qz").add ((L 2).pow (V "s")), (L 2).pow (V "s")])

def cM : SExpr := (((nDiv (V "s")).add (L 1)).fdiv (L 2)).sub (L 1)

def cLevelBody : SExpr :=
  .iteCmp .eq (V "s") (L 0)
    (.app "ccxWord" [cM, V "z", (V "qz").add (L 2), L 2, (V "qb").add ((L 2).mul (V "st")),
      (L 2).mul (V "st"), (V "qz").add (L 3), L 2])
    (.app "ccxWord" [cM, V "z", (V "qz").add ((L 2).pow ((V "s").add (L 1))),
      (L 2).pow ((V "s").add (L 1)), (offE sm1).add (L 2), L 2,
      (V "qz").add ((L 3).mul ((L 2).pow (V "s"))), (L 2).pow ((V "s").add (L 1))])

theorem new_pLevelWord_lookup : cxNewDefs.find? (fun p => p.1 == "pLevelWord")
    = some ("pLevelWord", { params := ["n", "qb", "st", "qx", "s", "z"], body := pLevelBody }) :=
  rfl

theorem new_gLevelWord_lookup : cxNewDefs.find? (fun p => p.1 == "gLevelWord")
    = some ("gLevelWord",
        { params := ["n", "qb", "st", "qz", "qx", "s", "z"], body := gLevelBody }) := rfl

theorem new_cLevelWord_lookup : cxNewDefs.find? (fun p => p.1 == "cLevelWord")
    = some ("cLevelWord",
        { params := ["n", "qb", "st", "qz", "qx", "s", "z"], body := cLevelBody }) := rfl

section Eval

variable {fu : Nat} {c : Ctx} {n qb st qz qx s z : Nat}

theorem ev_v {x : String} {X : Nat} (h : c.lookupVar x = (X : ℂ)) :
    SExpr.evalF cxNewDefs fu c (V x) = (X : ℂ) := valN_var _ _ _ _ _ h

theorem ev_pow2 {e : SExpr} {k : Nat} (he : SExpr.evalF cxNewDefs fu c e = (k : ℂ)) :
    SExpr.evalF cxNewDefs fu c ((L 2).pow e) = ((2 ^ k : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) he

theorem ev_nDiv {e : SExpr} {k : Nat} (hn : c.lookupVar "n" = (n : ℂ))
    (he : SExpr.evalF cxNewDefs fu c e = (k : ℂ)) :
    SExpr.evalF cxNewDefs fu c (nDiv e) = ((n / 2 ^ k : Nat) : ℂ) :=
  valN_fdiv _ _ _ _ _ n (2 ^ k) (ev_v hn) (ev_pow2 he) (Nat.two_pow_pos k)

theorem ev_off {e : SExpr} {k : Nat} (hn : c.lookupVar "n" = (n : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ)) (he : SExpr.evalF cxNewDefs fu c e = (k : ℂ)) :
    SExpr.evalF cxNewDefs fu c (offE e) = ((qx + n - n / 2 ^ k : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (qx + n) (n / 2 ^ k) (evalF_add_nat _ _ _ _ _ qx n (ev_v hqx) (ev_v hn))
    (ev_nDiv hn he) (by have := Nat.div_le_self n (2 ^ k); omega)

theorem ev_sm {j : Nat} (hs : c.lookupVar "s" = (s : ℂ)) (hj : j ≤ s) :
    SExpr.evalF cxNewDefs fu c ((V "s").sub (L j)) = ((s - j : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ s j (ev_v hs) (evalF_lit_any _ _ _ _) hj

theorem ev_mSub {e : SExpr} {k : Nat} (he : SExpr.evalF cxNewDefs fu c e = (k : ℂ)) :
    toN (SExpr.evalF cxNewDefs fu c (e.sub (L 1))) = k - 1 := by
  rw [evalF_sub_any, he, evalF_lit_any, toN_natSub]

theorem ev_lin (x y : String) (X a Y : Nat) (hx : c.lookupVar x = (X : ℂ))
    (hy : c.lookupVar y = (Y : ℂ)) :
    SExpr.evalF cxNewDefs fu c ((V x).add ((L a).mul (V y))) = ((X + a * Y : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ X (a * Y) (ev_v hx)
    (evalF_mul_nat _ _ _ _ _ a Y (evalF_lit_any _ _ _ _) (ev_v hy))

theorem ev_addL {e : SExpr} {X : Nat} (a : Nat) (he : SExpr.evalF cxNewDefs fu c e = (X : ℂ)) :
    SExpr.evalF cxNewDefs fu c (e.add (L a)) = ((X + a : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ X a he (evalF_lit_any _ _ _ _)

end Eval

theorem pLevelBody_value (F : Nat) (c : Ctx) (n qb st qx s z : Nat) (h1 : 1 ≤ s)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c pLevelBody = (pLevelWN n qb st qx (s - 1) z : ℂ) := by
  have hm := ev_mSub (fu := F + 1) (ev_nDiv hn (ev_v (c := c) hs))
  refine valN_iteCmp_eq _ _ _ _ _ _ _ (s - 1) 0 _ (ev_sm hs h1) (evalF_lit_any _ _ _ _)
    (fun he ↦ ?_) (fun hne ↦ ?_)
  · obtain rfl : s = 1 := by omega
    exact ccxWord_value F c _ _ _ _ _ _ _ _ (n / 2 ^ 1 - 1) z (qb + 2 * st) (2 * st)
      (qb + 3 * st) (2 * st) (qx + pBase n 0 + 1) 1 hm (ev_v hz) (ev_lin _ _ _ _ _ hqb hst)
      (evalF_mul_nat _ _ _ _ _ 2 st (evalF_lit_any _ _ _ _) (ev_v hst)) (ev_lin _ _ _ _ _ hqb hst)
      (evalF_mul_nat _ _ _ _ _ 2 st (evalF_lit_any _ _ _ _) (ev_v hst))
      (cast_eq (ev_addL 1 (ev_off hn hqx (ev_sm hs h1))) (by simp [pBase]))
      (evalF_lit_any _ _ _ _)
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    have hdt := Nat.div_le_self n (2 ^ t)
    have hdt1 := Nat.div_le_self n (2 ^ (t + 1))
    exact ccxWord_value F c _ _ _ _ _ _ _ _ (n / 2 ^ (t + 2) - 1) z (qx + pBase n t + 2) 2
      (qx + pBase n t + 3) 2 (qx + pBase n (t + 1) + 1) 1 hm (ev_v hz)
      (cast_eq (ev_addL 2 (ev_off hn hqx (ev_sm hs (by omega))))
        (by simp only [pBase, show t + 2 - 2 = t from by omega]; omega))
      (evalF_lit_any _ _ _ _)
      (cast_eq (ev_addL 3 (ev_off hn hqx (ev_sm hs (by omega))))
        (by simp only [pBase, show t + 2 - 2 = t from by omega]; omega))
      (evalF_lit_any _ _ _ _)
      (cast_eq (ev_addL 1 (ev_off hn hqx (ev_sm hs h1)))
        (by simp only [pBase, show t + 2 - 1 = t + 1 from by omega]; omega))
      (evalF_lit_any _ _ _ _)

theorem gLevelBody_value (F : Nat) (c : Ctx) (n qb st qz qx s z : Nat) (h1 : 1 ≤ s)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqz : c.lookupVar "qz" = (qz : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ)) (hs : c.lookupVar "s" = (s : ℂ))
    (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c gLevelBody = (gLevelWN n qb st qz qx (s - 1) z : ℂ) := by
  have hm : toN (SExpr.evalF cxNewDefs (F + 1) c (nDiv (V "s"))) = n / 2 ^ s := by
    rw [ev_nDiv hn (ev_v hs), toN_natCast]
  refine valN_iteCmp_eq _ _ _ _ _ _ _ (s - 1) 0 _ (ev_sm hs h1) (evalF_lit_any _ _ _ _)
    (fun he ↦ ?_) (fun hne ↦ ?_)
  · obtain rfl : s = 1 := by omega
    exact ccxWord_value F c _ _ _ _ _ _ _ _ (n / 2) z (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2
      (by rw [hm]; norm_num) (ev_v hz) (ev_addL 1 (ev_v hqz)) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ qb st (ev_v hqb) (ev_v hst))
      (evalF_mul_nat _ _ _ _ _ 2 st (evalF_lit_any _ _ _ _) (ev_v hst)) (ev_addL 2 (ev_v hqz))
      (evalF_lit_any _ _ _ _)
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    have hdt := Nat.div_le_self n (2 ^ t)
    exact ccxWord_value F c _ _ _ _ _ _ _ _ (n / 2 ^ (t + 2)) z (qz + 2 ^ (t + 1)) (2 ^ (t + 2))
      (qx + pBase n t + 1) 2 (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) hm (ev_v hz)
      (cast_eq (evalF_add_nat _ _ _ _ _ qz _ (ev_v hqz) (ev_pow2 (ev_sm hs h1)))
        (by rw [show t + 2 - 1 = t + 1 from by omega]))
      (ev_pow2 (ev_v hs))
      (cast_eq (ev_addL 1 (ev_off hn hqx (ev_sm hs (by omega))))
        (by simp only [pBase, show t + 2 - 2 = t from by omega]; omega))
      (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ qz _ (ev_v hqz) (ev_pow2 (ev_v hs))) (ev_pow2 (ev_v hs))

theorem cLevelBody_value (F : Nat) (c : Ctx) (n qb st qz qx s z : Nat)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqz : c.lookupVar "qz" = (qz : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ)) (hs : c.lookupVar "s" = (s : ℂ))
    (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 2) c cLevelBody = (cLevelWN n qb st qz qx s z : ℂ) := by
  have hm : toN (SExpr.evalF cxNewDefs (F + 1) c cM) = (n / 2 ^ s + 1) / 2 - 1 :=
    ev_mSub (valN_fdiv _ _ _ _ _ (n / 2 ^ s + 1) 2 (ev_addL 1 (ev_nDiv hn (ev_v hs)))
      (evalF_lit_any _ _ _ _) (by decide))
  refine valN_iteCmp_eq _ _ _ _ _ _ _ s 0 _ (ev_v hs) (evalF_lit_any _ _ _ _)
    (fun he ↦ ?_) (fun hne ↦ ?_)
  · subst he
    exact ccxWord_value F c _ _ _ _ _ _ _ _ ((n + 1) / 2 - 1) z (qz + 2) 2 (qb + 2 * st) (2 * st)
      (qz + 3) 2 (by rw [hm]; norm_num) (ev_v hz) (ev_addL 2 (ev_v hqz)) (evalF_lit_any _ _ _ _)
      (ev_lin _ _ _ _ _ hqb hst) (evalF_mul_nat _ _ _ _ _ 2 st (evalF_lit_any _ _ _ _) (ev_v hst))
      (ev_addL 3 (ev_v hqz)) (evalF_lit_any _ _ _ _)
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hdt := Nat.div_le_self n (2 ^ t)
    have hs1 : SExpr.evalF cxNewDefs (F + 1) c ((V "s").add (L 1)) = ((t + 2 : Nat) : ℂ) :=
      ev_addL 1 (ev_v hs)
    exact ccxWord_value F c _ _ _ _ _ _ _ _ ((n / 2 ^ (t + 1) + 1) / 2 - 1) z (qz + 2 ^ (t + 2))
      (2 ^ (t + 2)) (qx + pBase n t + 2) 2 (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) hm (ev_v hz)
      (evalF_add_nat _ _ _ _ _ qz _ (ev_v hqz) (ev_pow2 hs1)) (ev_pow2 hs1)
      (cast_eq (ev_addL 2 (ev_off hn hqx (ev_sm hs (by omega))))
        (by simp only [pBase, show t + 1 - 1 = t from by omega]; omega))
      (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ qz _ (ev_v hqz)
        (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _) (ev_pow2 (ev_v hs))))
      (ev_pow2 hs1)

#verify_clean pLevelWN_bits
#verify_clean gLevelWN_bits
#verify_clean cLevelWN_bits
#verify_clean pLevelBody_value
#verify_clean gLevelBody_value
#verify_clean cLevelBody_value

end FormalRV.Audit.CainXu2026.CxFullLeaves

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets pBase pBase_zero pLevelGate gLevelGate
  cLevelGate pLevelGate_wellTyped gLevelGate_wellTyped cLevelGate_wellTyped qcCallPLevel
  qcCallGLevel qcCallCLevel qclaPLevel_lower_one qclaPLevel_lower_up qclaGLevel_lower_one
  qclaGLevel_lower_up qclaCLevel_lower_zero qclaCLevel_lower_up)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
  FormalRV.Audit.CainXu2026.LevelWords
open Matrix

/-! ### The level defines at the call -/

theorem pLevelWord_value (F : Nat) (c : Ctx) (Ne QBe STe QXe Se Ze : SExpr)
    (n qb st qx s z : Nat) (h1 : 1 ≤ s)
    (hN : SExpr.evalF cxNewDefs (F + 2) c Ne = (n : ℂ))
    (hQB : SExpr.evalF cxNewDefs (F + 2) c QBe = (qb : ℂ))
    (hST : SExpr.evalF cxNewDefs (F + 2) c STe = (st : ℂ))
    (hQX : SExpr.evalF cxNewDefs (F + 2) c QXe = (qx : ℂ))
    (hS : SExpr.evalF cxNewDefs (F + 2) c Se = (s : ℂ))
    (hZ : SExpr.evalF cxNewDefs (F + 2) c Ze = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 3) c (.app "pLevelWord" [Ne, QBe, STe, QXe, Se, Ze])
      = (pLevelWN n qb st qx (s - 1) z : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + 2) c "pLevelWord" "pLevelWord" _ _ new_pLevelWord_lookup]
  refine pLevelBody_value F _ n qb st qx s z h1 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Ctx.lookupVar, hN, hQB, hST, hQX, hS, hZ]

theorem gLevelWord_value (F : Nat) (c : Ctx) (Ne QBe STe QZe QXe Se Ze : SExpr)
    (n qb st qz qx s z : Nat) (h1 : 1 ≤ s)
    (hN : SExpr.evalF cxNewDefs (F + 2) c Ne = (n : ℂ))
    (hQB : SExpr.evalF cxNewDefs (F + 2) c QBe = (qb : ℂ))
    (hST : SExpr.evalF cxNewDefs (F + 2) c STe = (st : ℂ))
    (hQZ : SExpr.evalF cxNewDefs (F + 2) c QZe = (qz : ℂ))
    (hQX : SExpr.evalF cxNewDefs (F + 2) c QXe = (qx : ℂ))
    (hS : SExpr.evalF cxNewDefs (F + 2) c Se = (s : ℂ))
    (hZ : SExpr.evalF cxNewDefs (F + 2) c Ze = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 3) c (.app "gLevelWord" [Ne, QBe, STe, QZe, QXe, Se, Ze])
      = (gLevelWN n qb st qz qx (s - 1) z : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + 2) c "gLevelWord" "gLevelWord" _ _ new_gLevelWord_lookup]
  refine gLevelBody_value F _ n qb st qz qx s z h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Ctx.lookupVar, hN, hQB, hST, hQZ, hQX, hS, hZ]

theorem cLevelWord_value (F : Nat) (c : Ctx) (Ne QBe STe QZe QXe Se Ze : SExpr)
    (n qb st qz qx s z : Nat)
    (hN : SExpr.evalF cxNewDefs (F + 2) c Ne = (n : ℂ))
    (hQB : SExpr.evalF cxNewDefs (F + 2) c QBe = (qb : ℂ))
    (hST : SExpr.evalF cxNewDefs (F + 2) c STe = (st : ℂ))
    (hQZ : SExpr.evalF cxNewDefs (F + 2) c QZe = (qz : ℂ))
    (hQX : SExpr.evalF cxNewDefs (F + 2) c QXe = (qx : ℂ))
    (hS : SExpr.evalF cxNewDefs (F + 2) c Se = (s : ℂ))
    (hZ : SExpr.evalF cxNewDefs (F + 2) c Ze = (z : ℂ)) :
    SExpr.evalF cxNewDefs (F + 3) c (.app "cLevelWord" [Ne, QBe, STe, QZe, QXe, Se, Ze])
      = (cLevelWN n qb st qz qx s z : ℂ) := by
  rw [evalF_app_any cxNewDefs (F + 2) c "cLevelWord" "cLevelWord" _ _ new_cLevelWord_lookup]
  refine cLevelBody_value F _ n qb st qz qx s z ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [Ctx.lookupVar, hN, hQB, hST, hQZ, hQX, hS, hZ]

/-! ### The lowered level calls -/

theorem pLevel_lowerG (dim n qb st qx s F : Nat) (env venv : VarEnv) (h1 : 1 ≤ s) :
    (elabAt cxGadgets [] (F + 4) env (qcCallPLevel n qb st qx s)).toBaseCom [] dim venv 0
      = some (gateCom dim (pLevelGate n qb st qx (s - 1))) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  cases t with
  | zero =>
    rw [show (0 : Nat) + 1 = 1 from rfl, qclaPLevel_lower_one]
    show _ = some (gateCom dim (ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
      (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1)))
    rw [pBase_zero, Nat.add_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
  | succ t =>
    rw [show t + 1 + 1 = t + 2 from rfl, qclaPLevel_lower_up]
    rfl

theorem gLevel_lowerG (dim n qb st qz qx s F : Nat) (env venv : VarEnv) (h1 : 1 ≤ s) :
    (elabAt cxGadgets [] (F + 4) env (qcCallGLevel n qb st qz qx s)).toBaseCom [] dim venv 0
      = some (gateCom dim (gLevelGate n qb st qz qx (s - 1))) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  cases t with
  | zero => rw [show (0 : Nat) + 1 = 1 from rfl, qclaGLevel_lower_one]; rfl
  | succ t => rw [show t + 1 + 1 = t + 2 from rfl, qclaGLevel_lower_up]; rfl

theorem cLevel_lowerG (dim n qb st qz qx s F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 4) env (qcCallCLevel n qb st qz qx s)).toBaseCom [] dim venv 0
      = some (gateCom dim (cLevelGate n qb st qz qx s)) := by
  cases s with
  | zero => rw [qclaCLevel_lower_zero]; rfl
  | succ t => rw [qclaCLevel_lower_up]; rfl

/-! ### The rows -/

def pLevelE : SExpr := .app "pLevelWord" [V "n", V "qb", V "st", V "qx", V "s", V "z"]
def gLevelE : SExpr := .app "gLevelWord" [V "n", V "qb", V "st", V "qz", V "qx", V "s", V "z"]
def cLevelE : SExpr := .app "cLevelWord" [V "n", V "qb", V "st", V "qz", V "qx", V "s", V "z"]

/-- the three band-pair clauses of a tree level's `requires`, as Lean facts -/
theorem tree_disj (F : Nat) (c : Ctx) (n qb st qz qx : Nat)
    (hn : c.lookupVar "n" = (n : ℂ)) (hqb : c.lookupVar "qb" = (qb : ℂ))
    (hst : c.lookupVar "st" = (st : ℂ)) (hqz : c.lookupVar "qz" = (qz : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ))
    (d1 : SProp'.holds cxNewDefs F c (.allLt "i" (V "n") (.allLt "j" ((V "n").add (L 1))
      (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qz").add (V "j"))))))
    (d2 : SProp'.holds cxNewDefs F c (.allLt "i" (V "n") (.allLt "j" (V "n")
      (.cmp .ne ((V "qb").add ((V "st").mul (V "i"))) ((V "qx").add (V "j"))))))
    (d3 : SProp'.holds cxNewDefs F c (.allLt "i" ((V "n").add (L 1)) (.allLt "j" (V "n")
      (.cmp .ne ((V "qz").add (V "i")) ((V "qx").add (V "j")))))) :
    (∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
      ∧ (∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
      ∧ (∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) := by
  have lkij : ∀ (s : String) (v : Nat) (i j : Nat), "i" ≠ s → "j" ≠ s →
      c.lookupVar s = (v : ℂ) →
      ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar s = (v : ℂ) :=
    fun s v i j hi hj h ↦ lk_ne _ hj (lk_ne _ hi h)
  have li : ∀ i j : Nat, ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ)).lookupVar "i" = (i : ℂ) :=
    fun i j ↦ lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
  have bi : ∀ (s : String) (v : Nat), "i" ≠ s → "j" ≠ s → c.lookupVar s = (v : ℂ) →
      ∀ i j : Nat, SExpr.evalF cxNewDefs F ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
        ((V s).add ((V "st").mul (V "i"))) = ((v + st * i : Nat) : ℂ) :=
    fun s v hsi hsj h i j ↦ aff_value _ _ _ _ _ _ v st i (lkij s v i j hsi hsj h)
      (lkij "st" st i j (by decide) (by decide) hst) (li i j)
  have pj : ∀ (s : String) (v : Nat), "i" ≠ s → "j" ≠ s → c.lookupVar s = (v : ℂ) →
      ∀ i j : Nat, SExpr.evalF cxNewDefs F ((c.withVar "i" (i : ℂ)).withVar "j" (j : ℂ))
        ((V s).add (V "j")) = ((v + j : Nat) : ℂ) :=
    fun s v hsi hsj h i j ↦ evalF_add_nat _ _ _ _ _ v j
      (valN_var _ _ _ _ _ (lkij s v i j hsi hsj h))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  have hN : SExpr.evalF cxNewDefs F c (V "n") = (n : ℂ) := valN_var _ _ _ _ _ hn
  have hN1 : SExpr.evalF cxNewDefs F c ((V "n").add (L 1)) = ((n + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ n 1 hN (evalF_lit_any _ _ _ _)
  have hMi : ∀ i : Nat, SExpr.evalF cxNewDefs F (c.withVar "i" (i : ℂ)) (V "n") = (n : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)
  have hMi1 : ∀ i : Nat, SExpr.evalF cxNewDefs F (c.withVar "i" (i : ℂ)) ((V "n").add (L 1))
      = ((n + 1 : Nat) : ℂ) :=
    fun _ ↦ evalF_add_nat _ _ _ _ _ n 1 (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
      (evalF_lit_any _ _ _ _)
  have e1 : ∀ i, i < n → ∀ j, j < n + 1 → qb + st * i ≠ qz + j :=
    disj_of_holds _ _ c _ _ _ _ n (n + 1) (fun i ↦ qb + st * i) (fun j ↦ qz + j) hN hMi1
      (bi "qb" qb (by decide) (by decide) hqb) (pj "qz" qz (by decide) (by decide) hqz) d1
  have e2 : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qx + j :=
    disj_of_holds _ _ c _ _ _ _ n n (fun i ↦ qb + st * i) (fun j ↦ qx + j) hN hMi
      (bi "qb" qb (by decide) (by decide) hqb) (pj "qx" qx (by decide) (by decide) hqx) d2
  have e3 : ∀ i, i < n + 1 → ∀ j, j < n → qz + i ≠ qx + j :=
    disj_of_holds _ _ c _ _ _ _ (n + 1) n (fun i ↦ qz + i) (fun j ↦ qx + j) hN1 hMi
      (fun i j ↦ evalF_add_nat _ _ _ _ _ qz i
        (valN_var _ _ _ _ _ (lkij "qz" qz i j (by decide) (by decide) hqz))
        (valN_var _ _ _ _ _ (li i j)))
      (pj "qx" qx (by decide) (by decide) hqx) d3
  exact ⟨fun i hi j hj ↦ e1 i hi j (by omega), e2,
    fun w hw j hj he ↦ e3 j (by omega) w hw he.symm⟩

theorem pLevel_block (F dim n qb st qx s : Nat) (c : Ctx) (h1 : 1 ≤ s)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ)) (hs : c.lookupVar "s" = (s : ℂ)) :
    Block sPLevel cxNewDefs (F + 3) c dim (gateCom dim (pLevelGate n qb st qx (s - 1))) := by
  refine row_at sPLevel (F + 3) dim c _ pLevelE (fun z ↦ pLevelWN n qb st qx (s - 1) z)
    rfl rfl rfl hd ?_ ?_
  · intro a z
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqx := lk_amp a hqx
    have hs := lk_amp a hs
    exact pLevelWord_value F _ _ _ _ _ _ _ n qb st qx s z h1
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqx))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hs))
        (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqx := lk_amp a hqx
    obtain ⟨_, h2, h3, h4, h5, h6⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h2
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h3
    have hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w :=
      disj_of_holds _ _ (ampCtx c a) _ _ _ _ n n (fun i ↦ qb + st * i) (fun j ↦ qx + j)
        (valN_var _ _ _ _ _ hn) (fun _ ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) hn))
        (fun i j ↦ aff_value _ _ _ _ _ _ qb st i (lk_ne _ (by decide) (lk_ne _ (by decide) hqb))
          (lk_ne _ (by decide) (lk_ne _ (by decide) hst))
          (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)))
        (fun i j ↦ evalF_add_nat _ _ _ _ _ qx j
          (valN_var _ _ _ _ _ (lk_ne _ (by decide) (lk_ne _ (by decide) hqx)))
          (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))) h4
    have fb := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) h5)
    have fx : qx + n ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx) (valN_var _ _ _ _ _ hn))
      (valN_var _ _ _ _ _ hd) h6
    exact gate_pairAction dim _
      (pLevelGate_wellTyped dim n qb st qx (s - 1) hst0 (by omega) fb (fun w hw ↦ by omega) hqbx)
      _ (fun z q _ ↦ (pLevelWN_bits n qb st qx (s - 1) z hst0 hqbx q).symm)

theorem gLevel_block (F dim n qb st qz qx s : Nat) (c : Ctx) (h1 : 1 ≤ s)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) :
    Block sGLevel cxNewDefs (F + 3) c dim (gateCom dim (gLevelGate n qb st qz qx (s - 1))) := by
  refine row_at sGLevel (F + 3) dim c _ gLevelE (fun z ↦ gLevelWN n qb st qz qx (s - 1) z)
    rfl rfl rfl hd ?_ ?_
  · intro a z
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    have hqx := lk_amp a hqx
    have hs := lk_amp a hs
    exact gLevelWord_value F _ _ _ _ _ _ _ _ n qb st qz qx s z h1
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqz))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqx)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hs))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    have hqx := lk_amp a hqx
    obtain ⟨_, h2, h3, d1, d2, d3, b1, b2, b3⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h2
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h3
    obtain ⟨hqbz, _, hqxz⟩ := tree_disj _ _ n qb st qz qx hn hqb hst hqz hqx d1 d2 d3
    have fb := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) b1)
    have fz : qz + n + 1 ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ (qz + n) 1
        (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) b2
    have fx : qx + n ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx) (valN_var _ _ _ _ _ hn))
      (valN_var _ _ _ _ _ hd) b3
    exact gate_pairAction dim _
      (gLevelGate_wellTyped dim n qb st qz qx (s - 1) hst0 (by omega) fb (fun j hj ↦ by omega)
        (fun w hw ↦ by omega) hqbz hqxz)
      _ (fun z q _ ↦ (gLevelWN_bits n qb st qz qx (s - 1) z hst0 hqbz hqxz q).symm)

theorem cLevel_block (F dim n qb st qz qx s : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) :
    Block sCLevel cxNewDefs (F + 3) c dim (gateCom dim (cLevelGate n qb st qz qx s)) := by
  refine row_at sCLevel (F + 3) dim c _ cLevelE (fun z ↦ cLevelWN n qb st qz qx s z)
    rfl rfl rfl hd ?_ ?_
  · intro a z
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    have hqx := lk_amp a hqx
    have hs := lk_amp a hs
    exact cLevelWord_value F _ _ _ _ _ _ _ _ n qb st qz qx s z
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hn)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqb))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hst)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqz))
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) hqx)) (valN_var _ _ _ _ _ (lk_ne _ (by decide) hs))
      (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  · intro a hreq
    have hd := lk_amp a hd
    have hn := lk_amp a hn
    have hqb := lk_amp a hqb
    have hst := lk_amp a hst
    have hqz := lk_amp a hqz
    have hqx := lk_amp a hqx
    obtain ⟨h2, h3, d1, d2, d3, b1, b2, b3⟩ := hreq
    have hn0 : 0 < n := lt_of_holds _ _ _ _ _ 0 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn) h2
    have hst0 : 0 < st :=
      lt_of_holds _ _ _ _ _ 0 st (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hst) h3
    obtain ⟨hqbz, _, hqxz⟩ := tree_disj _ _ n qb st qz qx hn hqb hst hqz hqx d1 d2 d3
    have fb := stride_fit hst0 (le_of_holds _ _ _ _ _ _ _ (aff_value _ _ _ _ _ _ qb st n hqb hst hn)
      (valN_var _ _ _ _ _ hd) b1)
    have fz : qz + n + 1 ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ (qz + n) 1
        (evalF_add_nat _ _ _ _ _ qz n (valN_var _ _ _ _ _ hqz) (valN_var _ _ _ _ _ hn))
        (evalF_lit_any _ _ _ _)) (valN_var _ _ _ _ _ hd) b2
    have fx : qx + n ≤ dim := le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ qx n (valN_var _ _ _ _ _ hqx) (valN_var _ _ _ _ _ hn))
      (valN_var _ _ _ _ _ hd) b3
    exact gate_pairAction dim _
      (cLevelGate_wellTyped dim n qb st qz qx s hst0 (by omega) fb (fun j hj ↦ by omega)
        (fun w hw ↦ by omega) hqbz hqxz)
      _ (fun z q _ ↦ (cLevelWN_bits n qb st qz qx s z hst0 hqbz hqxz q).symm)

/-! ### The parsed level calls -/

theorem pLevel_parsedCall (F G dim n qb st qx s : Nat) (c : Ctx) (h1 : 1 ≤ s)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqx : c.lookupVar "qx" = (qx : ℂ)) (hs : c.lookupVar "s" = (s : ℂ))
    (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 4) env (qcCallPLevel n qb st qx s)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sPLevel cxNewDefs (F + 3) c dim C :=
  ⟨_, pLevel_lowerG dim n qb st qx s G env venv h1,
    pLevel_block F dim n qb st qx s c h1 hd hn hqb hst hqx hs⟩

theorem gLevel_parsedCall (F G dim n qb st qz qx s : Nat) (c : Ctx) (h1 : 1 ≤ s)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 4) env (qcCallGLevel n qb st qz qx s)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sGLevel cxNewDefs (F + 3) c dim C :=
  ⟨_, gLevel_lowerG dim n qb st qz qx s G env venv h1,
    gLevel_block F dim n qb st qz qx s c h1 hd hn hqb hst hqz hqx hs⟩

theorem cLevel_parsedCall (F G dim n qb st qz qx s : Nat) (c : Ctx)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hn : c.lookupVar "n" = (n : ℂ))
    (hqb : c.lookupVar "qb" = (qb : ℂ)) (hst : c.lookupVar "st" = (st : ℂ))
    (hqz : c.lookupVar "qz" = (qz : ℂ)) (hqx : c.lookupVar "qx" = (qx : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 4) env (qcCallCLevel n qb st qz qx s)).toBaseCom [] dim venv 0
        = some C
      ∧ Block sCLevel cxNewDefs (F + 3) c dim C :=
  ⟨_, cLevel_lowerG dim n qb st qz qx s G env venv,
    cLevel_block F dim n qb st qz qx s c hd hn hqb hst hqz hqx hs⟩

#verify_clean pLevel_parsedCall
#verify_clean gLevel_parsedCall
#verify_clean cLevel_parsedCall

end FormalRV.Audit.CainXu2026.CxFullLeaves

/-! ## What one level's word does to the carry-tree bands

These are facts about the level rows' own words (`pLevelWN`, `gLevelWN`, `cLevelWN`), stated
bit by bit with no gate in the statement.  A parent that consumes a level row sees only its word,
and these lemmas are all it needs to read that word on a tree-shaped input. -/

namespace FormalRV.Audit.CainXu2026.CxFullLeaves

open FormalRV.Audit.Shared
open FormalRV.Core FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.CainXu2026.QclaPLevelRow (level_action pLevelGate_local pxWin sel)
open FormalRV.Audit.CainXu2026.QclaGLevelRow (glevel_action gLevelGate_local pzxWin)
open FormalRV.Audit.CainXu2026.QclaCLevelRow (clevel_action cLevelGate_local)
open FormalRV.Audit.CainXu2026.QclaTreeWords (pTreeWordN gTreeWordN cTreeWordN)

/-- A P level's word moves the `qx` tree band one level (forward at `b ≠ 1`, back at `b = 1`),
keeps the propagate band, and keeps every wire outside the level's window. -/
theorem pLevelWN_tree (n qb st qx s pv b w : Nat) (hst : 0 < st) (hs1 : 1 ≤ s)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
    (hb : ∀ i, i < n → w.testBit (qb + st * i) = pv.testBit i)
    (hx : ∀ v, v < n → w.testBit (qx + v)
      = (sel b (pTreeWordN s n pv) (pTreeWordN (s - 1) n pv)).testBit v) :
    (∀ i, i < n → (pLevelWN n qb st qx (s - 1) w).testBit (qb + st * i) = pv.testBit i)
    ∧ (∀ v, v < n → (pLevelWN n qb st qx (s - 1) w).testBit (qx + v)
        = (sel b (pTreeWordN (s - 1) n pv) (pTreeWordN s n pv)).testBit v)
    ∧ (∀ q, ¬ pxWin n qb st qx q → (pLevelWN n qb st qx (s - 1) w).testBit q = w.testBit q) := by
  have hbits := fun q ↦ pLevelWN_bits n qb st qx (s - 1) w hst hbx q
  obtain ⟨h1, h2⟩ := level_action n qb st qx s pv b hst hs1 hbx (Nat.testBit w) hb hx
  exact ⟨fun i hi ↦ (hbits _).trans (h1 i hi), fun v hv ↦ (hbits _).trans (h2 v hv),
    fun q hq ↦ (hbits q).trans ((pLevelGate_local n qb st qx (s - 1)).2 _ q hq)⟩

/-- A G level's word moves the `qz` generate band one level, reading the P tree `Lv`. -/
theorem gLevelWN_tree (n qb st qz qx s pv gv Lv b w : Nat) (hst : 0 < st) (hs1 : 1 ≤ s)
    (hsL : s ≤ Lv + 1)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j)
    (hb : ∀ i, i < n → w.testBit (qb + st * i) = pv.testBit i)
    (hz : ∀ j, j ≤ n → w.testBit (qz + j)
      = (sel b (gTreeWordN s n pv gv) (gTreeWordN (s - 1) n pv gv)).testBit j)
    (hx : ∀ v, v < n → w.testBit (qx + v) = (pTreeWordN Lv n pv).testBit v) :
    (∀ i, i < n → (gLevelWN n qb st qz qx (s - 1) w).testBit (qb + st * i) = pv.testBit i)
    ∧ (∀ j, j ≤ n → (gLevelWN n qb st qz qx (s - 1) w).testBit (qz + j)
        = (sel b (gTreeWordN (s - 1) n pv gv) (gTreeWordN s n pv gv)).testBit j)
    ∧ (∀ v, v < n → (gLevelWN n qb st qz qx (s - 1) w).testBit (qx + v)
        = (pTreeWordN Lv n pv).testBit v)
    ∧ (∀ q, ¬ pzxWin n qb st qz qx q →
        (gLevelWN n qb st qz qx (s - 1) w).testBit q = w.testBit q) := by
  have hbits := fun q ↦ gLevelWN_bits n qb st qz qx (s - 1) w hst hbz hxz q
  obtain ⟨h1, h2, h3⟩ := glevel_action n qb st qz qx s pv gv Lv b hst hs1 hsL hbz
    (fun j hj v hv he ↦ hxz v hv j hj he.symm) (Nat.testBit w) hb hz hx
  exact ⟨fun i hi ↦ (hbits _).trans (h1 i hi), fun j hj ↦ (hbits _).trans (h2 j hj),
    fun v hv ↦ (hbits _).trans (h3 v hv),
    fun q hq ↦ (hbits q).trans ((gLevelGate_local n qb st qz qx (s - 1)).2 _ q hq)⟩

/-- A C level's word moves the `qz` carry band one level, reading the P tree `Lv`. -/
theorem cLevelWN_tree (n qb st qz qx s pv gv Lv b w : Nat) (hst : 0 < st) (hsL : s ≤ Lv)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j)
    (hb : ∀ i, i < n → w.testBit (qb + st * i) = pv.testBit i)
    (hz : ∀ j, j ≤ n → w.testBit (qz + j)
      = (sel b (cTreeWordN s n pv gv) (cTreeWordN (s + 1) n pv gv)).testBit j)
    (hx : ∀ v, v < n → w.testBit (qx + v) = (pTreeWordN Lv n pv).testBit v) :
    (∀ i, i < n → (cLevelWN n qb st qz qx s w).testBit (qb + st * i) = pv.testBit i)
    ∧ (∀ j, j ≤ n → (cLevelWN n qb st qz qx s w).testBit (qz + j)
        = (sel b (cTreeWordN (s + 1) n pv gv) (cTreeWordN s n pv gv)).testBit j)
    ∧ (∀ v, v < n → (cLevelWN n qb st qz qx s w).testBit (qx + v)
        = (pTreeWordN Lv n pv).testBit v)
    ∧ (∀ q, ¬ pzxWin n qb st qz qx q →
        (cLevelWN n qb st qz qx s w).testBit q = w.testBit q) := by
  have hbits := fun q ↦ cLevelWN_bits n qb st qz qx s w hst hbz hxz q
  obtain ⟨h1, h2, h3⟩ := clevel_action n qb st qz qx s pv gv Lv b hst hsL hbz
    (fun j hj v hv he ↦ hxz v hv j hj he.symm) (Nat.testBit w) hb hz hx
  exact ⟨fun i hi ↦ (hbits _).trans (h1 i hi), fun j hj ↦ (hbits _).trans (h2 j hj),
    fun v hv ↦ (hbits _).trans (h3 v hv),
    fun q hq ↦ (hbits q).trans ((cLevelGate_local n qb st qz qx s).2 _ q hq)⟩

/-- a P level's word keeps a machine word inside the machine -/
theorem pLevelWN_lt {dim : Nat} (n qb st qx m z : Nat) (hst : 0 < st)
    (hbx : ∀ i, i < n → ∀ v, v < n → qb + st * i ≠ qx + v)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hxf : ∀ v, v < n → qx + v < dim)
    (hz : z < 2 ^ dim) : pLevelWN n qb st qx m z < 2 ^ dim := by
  apply FormalRV.Audit.Shared.WordContract.lt_of_bits
  intro q hq
  have hw : ¬ pxWin n qb st qx q := by
    rintro (⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩)
    · have := hbf i hi; omega
    · have := hxf v hv; omega
  rw [pLevelWN_bits n qb st qx m z hst hbx q, (pLevelGate_local n qb st qx m).2 _ q hw]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hq))

theorem pzxWin_lt {dim n qb st qz qx q : Nat}
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ v, v < n → qx + v < dim) (hq : dim ≤ q) : ¬ pzxWin n qb st qz qx q := by
  rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨v, hv, rfl⟩)
  · have := hbf i hi; omega
  · have := hzf j hj; omega
  · have := hxf v hv; omega

theorem gLevelWN_lt {dim : Nat} (n qb st qz qx m z : Nat) (hst : 0 < st)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ v, v < n → qx + v < dim) (hz : z < 2 ^ dim) :
    gLevelWN n qb st qz qx m z < 2 ^ dim := by
  apply FormalRV.Audit.Shared.WordContract.lt_of_bits
  intro q hq
  rw [gLevelWN_bits n qb st qz qx m z hst hbz hxz q,
    (gLevelGate_local n qb st qz qx m).2 _ q (pzxWin_lt hbf hzf hxf hq)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hq))

theorem cLevelWN_lt {dim : Nat} (n qb st qz qx m z : Nat) (hst : 0 < st)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hxz : ∀ v, v < n → ∀ j, j ≤ n → qx + v ≠ qz + j)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ v, v < n → qx + v < dim) (hz : z < 2 ^ dim) :
    cLevelWN n qb st qz qx m z < 2 ^ dim := by
  apply FormalRV.Audit.Shared.WordContract.lt_of_bits
  intro q hq
  rw [cLevelWN_bits n qb st qz qx m z hst hbz hxz q,
    (cLevelGate_local n qb st qz qx m).2 _ q (pzxWin_lt hbf hzf hxf hq)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hq))

#verify_clean pLevelWN_lt
#verify_clean cLevelWN_lt

#verify_clean pLevelWN_tree
#verify_clean gLevelWN_tree
#verify_clean cLevelWN_tree

end FormalRV.Audit.CainXu2026.CxFullLeaves
