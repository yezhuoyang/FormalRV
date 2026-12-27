import FormalRV.Audit.Gidney2025.Semantic.Lookup.LookupPPRow
import FormalRV.QParamSpec.Basis.StridedBand
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPValue

/-!
# Lookup value arithmetic and source bindings

This module proves the lookup's value arithmetic: the address band, the XOR output and the cleaned
product band of `lookupPPAct` (`ppAct_bands`, `relAct_clears_pp`, `lookupPPAct_bands`), from the
read-back of constant writes, the measured phase (`relPhase_clears`, `relPhase_keeps`), the undo loop and
the bands each stage leaves alone (`FixesOn`). It reads the `lookupPP` spec block from the file
(`gLookupPPReq`, `lp_assumes`, `lp_ensures`, `lp_requires`) and decodes its numeric guard
(`lookupPP_bounds_of_requires`). The arithmetic is shared by the coherent channel in
`HoareLookupCoherent` and the parsed contract in `HoareLookupContract`; the source row quantifies over
arbitrary address and output amplitudes and requires fresh physical release records.

Its declarations that read no program are in `FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPValue`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.LookupPP

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.Framework (update)
open FormalRV.Audit.Gidney2025.PPRelease (actFold relInnerAct relUndoAct relUndoAll)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppUpto_zero)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (writerCells strideWires valN_var valN_pow valN_toN writer_proj_support)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture bandMix_support
  bandMix_conjT)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.AnfFold (anfFuel anfFoldN)
open FormalRV.Examples.MeasAdder.Spec (bandMix)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.GateLang (GExpr ArrEnv VarEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ### §6b.  the table loop touches nothing at or above `addrBase`. -/

theorem FixesOn_tblInner (addrBase : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride S j : Nat) (hlt : posBase + posStride * j < addrBase) :
    FixesOn (fun q => addrBase ≤ q)
      (FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride S j) := by
  by_cases hb : FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j
  · have hunf : FormalRV.Audit.Gidney2025.TableLoop.tblInner tanf tOff ppBase posBase posStride S j
        = fun g => update g (posBase + posStride * j)
            (xor (g (posBase + posStride * j)) (g (ppBase + S))) := by
      funext g
      show (if FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j then _ else g) = _
      rw [ite_eq_left hb]
    rw [hunf]
    exact FixesOn_write _ _ _ (by omega)
  · intro g q _
    show (if FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff S j then _ else g) q = g q
    rw [ite_eq_right hb]

theorem FixesOn_tblAll (addrBase : Nat) (tanf : Nat → Nat)
    (tOff ppBase posBase posStride W A : Nat) (hstride : 0 < posStride)
    (hsep : posBase + posStride * W ≤ addrBase) :
    FixesOn (fun q => addrBase ≤ q)
      (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W A) := by
  refine FixesOn_foldl _ _ _ (fun S _ => FixesOn_foldl _ _ _ (fun j hj => ?_))
  have hmul : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
  exact FixesOn_tblInner addrBase tanf tOff ppBase posBase posStride S j (by omega)

/-! ## §7.  The three bands of `lookupPPAct`. -/

/-- `powerProduct`'s act on the two bands the row reads — `ppPrefix_bands` then `ppFold_bands`,
both from GE2021's lane, at `m := a - 1`. -/
theorem ppAct_bands (a addrBase ppBase addr : Nat) (ha : 0 < a) (hsep : addrBase + a ≤ ppBase)
    (g : BasisFn)
    (hz : ∀ S, S < 2 ^ a → g (ppBase + S) = false)
    (haddr : ∀ j, j < a → g (addrBase + j) = Nat.testBit addr j) :
    (∀ S, S < 2 ^ a → ppAct a addrBase ppBase g (ppBase + S) = ppUpto addr S a)
    ∧ (∀ j, j < a → ppAct a addrBase ppBase g (addrBase + j) = Nat.testBit addr j) := by
  obtain ⟨plow, phigh, paddr⟩ :=
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefix_bands addrBase ppBase a addr ha hsep g
      hz haddr
  obtain ⟨flow, _, faddr⟩ :=
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold_bands addrBase ppBase a addr hsep
      (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase g)
      plow phigh paddr (a - 1) (by omega)
  have he : a - 1 + 1 = a := by omega
  rw [he] at flow
  exact ⟨flow, faddr⟩

/-- the accumulator only reads the power-product cells the loop actually visits. -/
theorem tblAcc_congr (tanf : Nat → Nat) (tOff j : Nat) (sel sel' : Nat → Bool) : ∀ A : Nat,
    (∀ S, S < A → sel S = sel' S) →
      FormalRV.Audit.Gidney2025.TableLoop.tblAcc tanf tOff sel j A
        = FormalRV.Audit.Gidney2025.TableLoop.tblAcc tanf tOff sel' j A := by
  intro A
  induction A with
  | zero => intro _; rfl
  | succ A ih =>
      intro h
      show xor (FormalRV.Audit.Gidney2025.TableLoop.tblAcc tanf tOff sel j A)
          (FormalRV.Audit.Gidney2025.TableLoop.tblBit tanf tOff A j && sel A) = _
      rw [ih (fun S hS => h S (by omega)), h A (by omega)]
      rfl

/-- **The three bands of the whole gadget.**

Address unchanged; power products back to `|0⟩`; output band XORed with the ANF fold — which is
`lookupVal`'s model.  Every hypothesis is a conjunct of `lookupPP`'s own `requires` plus the
`assumes`' own two bands. -/
theorem lookupPPAct_bands (a W addrBase ppBase posBase posStride tOff addr : Nat)
    (tanf : Nat → Nat) (g : BasisFn)
    (ha : 0 < a) (hstride : 0 < posStride)
    (hsep1 : posBase + posStride * W ≤ addrBase) (hsep2 : addrBase + a ≤ ppBase)
    (hz : ∀ S, S < 2 ^ a → g (ppBase + S) = false)
    (haddr : ∀ j, j < a → g (addrBase + j) = Nat.testBit addr j) :
    (∀ j, j < a →
        lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (addrBase + j)
          = Nat.testBit addr j)
    ∧ (∀ S, S < 2 ^ a →
        lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (ppBase + S) = false)
    ∧ (∀ j, j < W →
        lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (posBase + posStride * j)
          = xor (g (posBase + posStride * j))
              (Nat.testBit
                (FormalRV.Audit.Gidney2025.AnfFold.anfFoldN tanf a W tOff addr (2 ^ a)) j)) := by
  have hsep : posBase + posStride * W ≤ ppBase := by omega
  obtain ⟨hppS, hppA⟩ := ppAct_bands a addrBase ppBase addr ha hsep2 g hz haddr
  -- the table loop leaves everything at or above `addrBase` alone
  have htblFix := FixesOn_tblAll addrBase tanf tOff ppBase posBase posStride W (2 ^ a) hstride
    hsep1 (ppAct a addrBase ppBase g)
  -- …so the state the release sees still carries the product tree and the address
  have htS : ∀ S, S < 2 ^ a →
      FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a)
        (ppAct a addrBase ppBase g) (ppBase + S) = ppUpto addr S a := by
    intro S hS
    rw [htblFix (ppBase + S) (by omega)]
    exact hppS S hS
  have htA : ∀ j, j < a →
      FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W (2 ^ a)
        (ppAct a addrBase ppBase g) (addrBase + j) = Nat.testBit addr j := by
    intro j hj
    rw [htblFix (addrBase + j) (by omega)]
    exact hppA j hj
  obtain ⟨_, hout⟩ := FormalRV.Audit.Gidney2025.TableLoop.tbl_outer_fold tanf tOff ppBase posBase
    posStride W hstride hsep (ppAct a addrBase ppBase g) (2 ^ a)
  refine ⟨fun j hj => ?_, fun S hS => ?_, fun j hj => ?_⟩
  · -- Address: the release fixes everything below `ppBase`
    rw [show lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g (addrBase + j)
        = relAct a addrBase ppBase
            (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W
              (2 ^ a) (ppAct a addrBase ppBase g)) (addrBase + j) from rfl,
      FixesOn_relAct a addrBase ppBase _ (addrBase + j) (by omega)]
    exact htA j hj
  · -- Power products: back to |0>
    exact relAct_clears_pp a addrBase ppBase addr S ha hsep2 _ hS htS htA
  · -- Output: the XOR of the selected table rows
    have hmul : posStride * j < posStride * W := Nat.mul_lt_mul_of_pos_left hj hstride
    rw [show lookupPPAct a W addrBase ppBase posBase posStride tOff tanf g
          (posBase + posStride * j)
        = relAct a addrBase ppBase
            (FormalRV.Audit.Gidney2025.TableLoop.tblAll tanf tOff ppBase posBase posStride W
              (2 ^ a) (ppAct a addrBase ppBase g)) (posBase + posStride * j) from rfl,
      FixesOn_relAct a addrBase ppBase _ (posBase + posStride * j) (by omega),
      hout j hj, FixesOn_ppAct a addrBase ppBase g (posBase + posStride * j) (by omega)]
    congr 1
    rw [tblAcc_congr tanf tOff j _ (fun S => ppUpto addr S a) (2 ^ a) (fun S hS => hppS S hS)]
    refine FormalRV.Audit.Gidney2025.TableLoop.tblAcc_eq_anfFold_bit tanf a W tOff addr
      (fun S => ppUpto addr S a) (fun S => ?_) j hj (2 ^ a)
    rw [FormalRV.Audit.Gidney2025.SubmaskPP.subProd_eq_ppProd addr S a,
      FormalRV.Audit.GidneyEkera2021.SemanticProof.ppProd_eq addr S a]

/-! ## §8.  The spec block, read from the file. -/

qparmspec_def gLookupPPReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "lookupPP"

/-! ### §8a.  One cell of a contiguous band whose base is not `0`.

`BasisRail.writerCells_range_mem` is stated at `Band.range Space.q (lit 0) E` — `lookupPP`'s two
contiguous bands both start at a variable (`addrBase`, `ppBase`), so it does not apply.  These are
its two general-base analogues, proved exactly as `BasisStridedBand.writerCells_strided_mem` is. -/

theorem writerCells_rangeAt_mem (de : DefEnv) (F : Nat) (c : Ctx) (LO HI e : SExpr)
    (lo hi v : Nat)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ)) (hhi : SExpr.evalF de F c HI = (hi : ℂ))
    (he : SExpr.evalF de F c e = (v : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketE e (Band.range Space.q LO HI)),
      ∃ j, j < hi - lo ∧ p.1 = lo + j ∧ p.2 = Nat.testBit v j := by
  intro p hp
  simp only [writerCells,
    FormalRV.QParamSpec.BasisRail.wires_range_q de F c LO HI lo hi hlo hhi,
    FormalRV.QParamSpec.BasisRail.strideWires,
    FormalRV.QParamSpec.BasisRail.valN_toN he, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, by simp⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  simp [hget]

theorem writerCells_rangeConst_mem (de : DefEnv) (F : Nat) (c : Ctx) (LO HI : SExpr)
    (lo hi : Nat) (bit : Bool)
    (hlo : SExpr.evalF de F c LO = (lo : ℂ)) (hhi : SExpr.evalF de F c HI = (hi : ℂ)) :
    ∀ p ∈ writerCells de F c (Writer.ketConst bit (Band.range Space.q LO HI)),
      ∃ j, j < hi - lo ∧ p.1 = lo + j ∧ p.2 = bit := by
  intro p hp
  simp only [writerCells,
    FormalRV.QParamSpec.BasisRail.wires_range_q de F c LO HI lo hi hlo hhi,
    FormalRV.QParamSpec.BasisRail.strideWires, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, rfl⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  simp [hget]

theorem notMem_strideWires (base st n w : Nat) (h : ∀ i, i < n → w ≠ base + st * i) :
    w ∉ strideWires base st n := by
  intro hw
  rw [FormalRV.QParamSpec.BasisRail.strideWires, List.mem_map] at hw
  obtain ⟨i, hi, he⟩ := hw
  exact h i (List.mem_range.mp hi) he.symm

/-! ## §9.  The row.

`specTriple_of_basis_mixture` is the driver a measuring row needs: what a mixture owes is a
support fact, not an equality, and §5 of `LookupPPRow` produces exactly that.  Everything else is
§7's three bands, read through the `ensures`' three writer cells. -/

/-- the `assumes`' writer, transcribed from the parse — checked by `lp_assumes`. -/
def lpAddrW : Writer :=
  Writer.ketE (SExpr.var "addr")
    (Band.range Space.q (SExpr.var "addrBase") ((SExpr.var "addrBase").add (SExpr.var "a")))

def lpPPW : Writer :=
  Writer.ketConst false
    (Band.range Space.q (SExpr.var "ppBase")
      ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))

/-- the end of the record band, `cb + (2^a - a - 1)`. -/
def lpRecEnd : SExpr :=
  SExpr.add (.var "cb") (.sub (.sub (.pow (.lit 2) (.var "a")) (.var "a")) (.lit 1))

/-- Spectator scope: the register word `z` on the two slices around the record
band, written first so that the three bands overwrite it (`writeBits` folds left to right). -/
def lpSpectLo : Writer := .ketE (.var "z") (.range .q (.lit 0) (.var "cb"))
def lpSpectHi : Writer := .ketE ((SExpr.var "z").shr lpRecEnd) (.range .q lpRecEnd (.var "dim"))
def lpSpect : Writer := lpSpectLo.tensor lpSpectHi

def lpPre : Writer :=
  ((lpSpect.tensor lpAddrW).tensor (Writer.ketE (SExpr.var "y") FormalRV.Examples.Lookup.posBand)).tensor lpPPW

/-- the `ensures`' value expression: `bitXor(W, y, lookupVal(a, W, tOff, addr))`. -/
def lpOutE : SExpr :=
  SExpr.app "bitXor"
    [SExpr.var "W", SExpr.var "y",
      SExpr.app "lookupVal"
        [SExpr.var "a", SExpr.var "W", SExpr.var "tOff", SExpr.var "addr"]]

def lpPost : Writer :=
  ((lpSpect.tensor lpAddrW).tensor (Writer.ketE lpOutE FormalRV.Examples.Lookup.posBand)).tensor lpPPW

def lpRecordBand : Band := .range .q (.var "cb") lpRecEnd

def lpInput : Writer := lpPre.tensor (.ketConst false lpRecordBand)

/-- the amplitude index `z + 2^dim*(addr + 2^a*y)`. -/
def lpAmpIdx : SExpr :=
  .add (.var "z") (.mul (.pow (.lit 2) (.var "dim"))
    (.add (.var "addr") (.mul (.pow (.lit 2) (.var "a")) (.var "y"))))

def lpFamily (w : Writer) : Ket := .sum "z" (.pow (.lit 2) (.var "dim"))
  (.sum "addr" (.pow (.lit 2) (.var "a"))
    (.sum "y" (.pow (.lit 2) (.var "W")) (.smul (.amp "α" lpAmpIdx) (.w w))))

theorem lp_binders : gLookupPPReq.binders = [("α", none)] := rfl

theorem lp_assumes : gLookupPPReq.assumes = some { ket := lpFamily lpInput } := rfl

theorem lp_ensures : gLookupPPReq.ensures = some { ket := lpFamily lpPost } := rfl

/-- The maintained arithmetic model responds to a nonzero table. -/
theorem anfFold_is_one_at_the_witness_table :
    anfFoldN (fun j => if j = 1 then 1 else 0) 1 1 0 1 (2 ^ 1) = 1 := by decide

/-- **…and the gadget's act really flips output wire `0`.**  Every hypothesis here is an
instance of `lookupPP`'s own `requires` and `assumes`. -/
theorem lookupPP_flips_the_output_bit (g : BasisFn)
    (hz : ∀ S, S < 2 ^ 1 → g (2 + S) = false)
    (haddr : ∀ j, j < 1 → g (1 + j) = Nat.testBit 1 j) :
    lookupPPAct 1 1 1 2 0 1 0 (fun j => if j = 1 then 1 else 0) g 0 = !(g 0) := by
  have h := (lookupPPAct_bands 1 1 1 2 0 1 0 1 (fun j => if j = 1 then 1 else 0) g
    (by omega) (by omega) (by omega) (by omega) hz haddr).2.2 0 (by omega)
  rw [show (0 : Nat) + 1 * 0 = 0 from by omega] at h
  rw [h, anfFold_is_one_at_the_witness_table]
  cases g 0 <;> rfl

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.update_read_eq
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.actFold_clear_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.actFold_clear_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relInnerAct_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relInnerAct_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relFold_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relFold_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.between_powers
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relPhase_clears
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relPhase_keeps
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.ppUpto_two_pow
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relUndoFold_miss
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relUndoFold_hit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.FixesOn_ppAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.FixesOn_relAct
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.FixesOn_tblAll
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.ppAct_bands
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.relAct_clears_pp
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.tblAcc_congr
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPPAct_bands
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.writerCells_rangeAt_mem
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.writerCells_rangeConst_mem
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.anfFold_is_one_at_the_witness_table
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_flips_the_output_bit

/-! Decode the actual numeric guard without extra layout assumptions. -/

theorem valN_toI {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr} {n : Nat}
    (h : SExpr.evalF de fuel c e = (n : ℂ)) : toI (SExpr.evalF de fuel c e) = (n : ℤ) := by
  rw [h]; exact toI_natCast n

/-- the corpus has `evalF_add_nat`/`evalF_mul_nat`/`valN_pow` but no `sub` — because a `.sub` need not be
a ℕ.  This is its ℂ-valued analogue, proved exactly as `evalF_add_nat` is (`SExpr.evalF` is compiled by
well-founded recursion on the fuel, so it does not reduce by `show`; the equation lemma plus the
two sub-values in one `simp only` pass is what works). -/
theorem evalF_sub (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : ℂ)
    (ha : SExpr.evalF de fuel c a = x) (hb : SExpr.evalF de fuel c b = y) :
    SExpr.evalF de fuel c (SExpr.sub a b) = x - y := by
  simp only [SExpr.evalF, ha, hb]

/-- Every implementation bound is a conjunct of the parsed `requires`.

The hypotheses are only the eight parameter bindings and `dim`'s — i.e. what it means for the
context to describe this call.  Nothing about wire layout is assumed: it is all read out of
`gLookupPPReq.requires`, so if the artifact's `requires` is edited this theorem is what breaks. -/
theorem lookupPP_bounds_of_requires (fuel : Nat) (cc : Ctx)
    (dim a W addrBase ppBase posBase posStride cb : Nat)
    (vA : SExpr.evalF gDefs fuel cc (SExpr.var "a") = ((a : Nat) : ℂ))
    (vW : SExpr.evalF gDefs fuel cc (SExpr.var "W") = ((W : Nat) : ℂ))
    (vAB : SExpr.evalF gDefs fuel cc (SExpr.var "addrBase") = ((addrBase : Nat) : ℂ))
    (vPB : SExpr.evalF gDefs fuel cc (SExpr.var "ppBase") = ((ppBase : Nat) : ℂ))
    (vPO : SExpr.evalF gDefs fuel cc (SExpr.var "posBase") = ((posBase : Nat) : ℂ))
    (vPS : SExpr.evalF gDefs fuel cc (SExpr.var "posStride") = ((posStride : Nat) : ℂ))
    (vCB : SExpr.evalF gDefs fuel cc (SExpr.var "cb") = ((cb : Nat) : ℂ))
    (vD : SExpr.evalF gDefs fuel cc (SExpr.var "dim") = ((dim : Nat) : ℂ))
    (hReq : SProp'.holds gDefs fuel cc gLookupPPReq.requires) :
    0 < a ∧ 0 < W ∧ 0 < posStride ∧ posBase + posStride * W ≤ addrBase ∧ addrBase + a ≤ ppBase
      ∧ ppBase + 2 ^ a ≤ dim ∧ cb + (2 ^ a - a - 1) ≤ dim ∧ ppBase + 2 ^ a ≤ cb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hReq
  have vP2 : SExpr.evalF gDefs fuel cc ((SExpr.lit 2).pow (SExpr.var "a"))
      = ((2 ^ a : Nat) : ℂ) := valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vA
  have hone : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hz := valN_toI (evalF_lit_any gDefs fuel cc 0)
  -- (1) `0 < a`
  have g1 : toI (SExpr.evalF gDefs fuel cc (SExpr.lit 0))
      < toI (SExpr.evalF gDefs fuel cc (SExpr.var "a")) := h1
  rw [hz, valN_toI vA] at g1
  -- (2) `0 < W`
  have g2 : toI (SExpr.evalF gDefs fuel cc (SExpr.lit 0))
      < toI (SExpr.evalF gDefs fuel cc (SExpr.var "W")) := h2
  rw [hz, valN_toI vW] at g2
  -- (3) `0 < posStride`
  have g3 : toI (SExpr.evalF gDefs fuel cc (SExpr.lit 0))
      < toI (SExpr.evalF gDefs fuel cc (SExpr.var "posStride")) := h3
  rw [hz, valN_toI vPS] at g3
  -- (4) `posBase + posStride*W ≤ addrBase`
  have g4 : toI (SExpr.evalF gDefs fuel cc
        ((SExpr.var "posBase").add ((SExpr.var "posStride").mul (SExpr.var "W"))))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "addrBase")) := h4
  rw [valN_toI (evalF_add_nat _ _ _ _ _ posBase (posStride * W) vPO
      (evalF_mul_nat _ _ _ _ _ posStride W vPS vW)), valN_toI vAB] at g4
  -- (5) `addrBase + a ≤ ppBase`
  have g5 : toI (SExpr.evalF gDefs fuel cc ((SExpr.var "addrBase").add (SExpr.var "a")))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "ppBase")) := h5
  rw [valN_toI (evalF_add_nat _ _ _ _ _ addrBase a vAB vA), valN_toI vPB] at g5
  -- (6) `ppBase + 2^a ≤ dim`
  have g6 : toI (SExpr.evalF gDefs fuel cc
        ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "dim")) := h6
  rw [valN_toI (evalF_add_nat _ _ _ _ _ ppBase (2 ^ a) vPB vP2), valN_toI vD] at g6
  -- (7) the exact-subtraction conjunct: `(cb + 2^a) - a - 1 ≤ dim`, over ℤ
  have hs1 : SExpr.evalF gDefs fuel cc
      (((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub (SExpr.var "a"))
      = ((cb + 2 ^ a : Nat) : ℂ) - ((a : Nat) : ℂ) :=
    evalF_sub gDefs fuel cc _ _ _ _ (evalF_add_nat _ _ _ _ _ cb (2 ^ a) vCB vP2) vA
  have hs2 : SExpr.evalF gDefs fuel cc
      ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub (SExpr.var "a")).sub
        (SExpr.lit 1))
      = ((((cb + 2 ^ a : Nat) : ℤ) - (a : ℤ) - 1 : ℤ) : ℂ) := by
    rw [evalF_sub gDefs fuel cc _ _ _ _ hs1 (evalF_lit_any gDefs fuel cc 1)]
    push_cast
    ring
  have g7 : toI (SExpr.evalF gDefs fuel cc
        ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub (SExpr.var "a")).sub
          (SExpr.lit 1)))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "dim")) := h7
  rw [hs2, toI_intCast, valN_toI vD] at g7
  -- (8) `ppBase + 2^a ≤ cb` — the separation clause added for `MxLC_pure_seq`
  have g8 : toI (SExpr.evalF gDefs fuel cc
        ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))))
      ≤ toI (SExpr.evalF gDefs fuel cc (SExpr.var "cb")) := h8
  rw [valN_toI (evalF_add_nat _ _ _ _ _ ppBase (2 ^ a) vPB vP2), valN_toI vCB] at g8
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.valN_toI
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.evalF_sub
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lookupPP_bounds_of_requires

/-! ## §13.  The `requires` column, pinned — and the clause I added, justified. -/

/-- the eight conjuncts of `spec lookupPP`'s `requires`, transcribed. -/
def lpRequires : SProp' :=
  (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "a")).and
    ((SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "W")).and
      ((SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "posStride")).and
        ((SProp'.cmp CmpOp.le
            ((SExpr.var "posBase").add ((SExpr.var "posStride").mul (SExpr.var "W")))
            (SExpr.var "addrBase")).and
          ((SProp'.cmp CmpOp.le ((SExpr.var "addrBase").add (SExpr.var "a"))
              (SExpr.var "ppBase")).and
            ((SProp'.cmp CmpOp.le
                ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a")))
                (SExpr.var "dim")).and
              ((SProp'.cmp CmpOp.le
                  ((((SExpr.var "cb").add ((SExpr.lit 2).pow (SExpr.var "a"))).sub
                      (SExpr.var "a")).sub (SExpr.lit 1))
                  (SExpr.var "dim")).and
                (SProp'.cmp CmpOp.le
                  ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a")))
                  (SExpr.var "cb"))))))))

/-- **The transcription is the file.**  Edit `Gidney2025.prog`'s `requires` and this line
goes red before anything downstream does. -/
theorem lp_requires : gLookupPPReq.requires = lpRequires := rfl

/-- The separation clause is independent of the other seven.

`Gidney2025.prog`'s `requires` states `ppBase + 2^a ≤ cb` because `MxLC_pure_seq` needs it.  This
exhibits values satisfying every other conjunct and violating it, so the clause adds to the
obligation rather than restating something already there:
`a = W = posStride = 1`, `posBase = 0`, `addrBase = 1`, `ppBase = 2`, `cb = 0`, `dim = 10`.

Without the clause the row is false, not merely unproved: the record band would sit inside the
power-product register, and the release would be measuring wires the table loop still reads. -/
theorem the_separation_clause_is_not_implied :
    ∃ a W addrBase ppBase posBase posStride cb dim : Nat,
      (0 < a ∧ 0 < W ∧ 0 < posStride ∧ posBase + posStride * W ≤ addrBase
        ∧ addrBase + a ≤ ppBase ∧ ppBase + 2 ^ a ≤ dim ∧ cb + (2 ^ a - a - 1) ≤ dim)
      ∧ ¬ (ppBase + 2 ^ a ≤ cb) :=
  ⟨1, 1, 1, 2, 0, 1, 0, 10, by norm_num, by norm_num⟩

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_requires
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.the_separation_clause_is_not_implied

/-! Source identity and non-quantum columns. The coherent contract is in HoareLookupContract. -/

theorem lp_unit : gLookupPPReq.unit = "lookupPP" := rfl

theorem lp_outcomes : gLookupPPReq.outcomes = Outcomes.none := rfl

theorem lp_qWidth : gLookupPPReq.qWidth
    = some ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "a"))) := rfl

#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_unit
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_outcomes
#verify_clean FormalRV.Audit.Gidney2025.LookupPP.lp_qWidth

end FormalRV.Audit.Gidney2025.LookupPP
