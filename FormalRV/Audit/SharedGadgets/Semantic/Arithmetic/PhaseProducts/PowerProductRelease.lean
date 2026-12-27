import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PPReleaseLowering
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPRow
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.LookupPPValue
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.QParamSpec.Basis.CZBasis

/-!
# The power-product word and the `powerProductRelease` bands

This module defines the power-product word `ppWordN` of an address, whose bit `S` is `ppSpec(k, a, S)`, from
the LSB-first bit fold `bitsFold` (`bitsFold_lt`, `testBit_bitsFold`, `testBit_ppWordN`), and the writers of
the `powerProductRelease` row as its block spells them (`pprAddrW`, `pprAddrBand`, `pprPPBand`, `pprWordE`,
`pprPre`, `pprPost`). GidneyEkera2021's `Arithmetic/PhaseProducts/PowerProductRelease` lowers the parsed
body and evaluates the parsed `assumes` to `ppWordN`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

open FormalRV.QParamSpec
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.Framework
open FormalRV.Framework.BaseCom

/-! ## §R2 The power-product word — the value the `assumes` band carries

The `.prog` names the bit (`ppSpec(k, a, S)`, a define of `GE2021.shared.prog`).  A band writer needs the word,
and the block spells it inline as `Σ S < 2^k . ppSpec(k, a, S)*2^S`.  This section says what that
expression evaluates to and what its bits are. -/

/-- a bit-vector folded LSB-first into a natural, in exactly the shape `valN_sum` produces. -/
def bitsFold (cf : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc S => acc + cf S * 2 ^ S) 0

theorem bitsFold_succ (cf : Nat → Nat) (n : Nat) :
    bitsFold cf (n + 1) = bitsFold cf n + cf n * 2 ^ n := by
  simp only [bitsFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bitsFold_lt (cf : Nat → Nat) (hc : ∀ S, cf S ≤ 1) : ∀ n, bitsFold cf n < 2 ^ n := by
  intro n
  induction n with
  | zero => simp [bitsFold]
  | succ m ih =>
      rw [bitsFold_succ]
      have h1 := hc m
      have h2 : cf m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ h1
      have h3 : (1 : Nat) * 2 ^ m = 2 ^ m := Nat.one_mul _
      have h4 : (2 : Nat) ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

theorem testBit_bitsFold (cf : Nat → Nat) (hc : ∀ S, cf S ≤ 1) :
    ∀ (n w : Nat), w < n → Nat.testBit (bitsFold cf n) w = decide (cf w = 1) := by
  intro n
  induction n with
  | zero => intro w hw; omega
  | succ m ih =>
      intro w hw
      rw [bitsFold_succ]
      rcases Nat.lt_or_ge w m with hlt | hge
      · rcases Nat.eq_zero_or_pos (cf m) with h0 | hpos
        · rw [h0, Nat.zero_mul, Nat.add_zero]
          exact ih w hlt
        · have h1 : cf m = 1 := by have := hc m; omega
          rw [h1, Nat.one_mul, Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
          exact ih w hlt
      · have hwm : w = m := by omega
        rw [hwm]
        have hlow : bitsFold cf m < 2 ^ m := bitsFold_lt cf hc m
        rcases Nat.eq_zero_or_pos (cf m) with h0 | hpos
        · rw [h0, Nat.zero_mul, Nat.add_zero, Nat.testBit_lt_two_pow hlow]
          simp
        · have h1 : cf m = 1 := by have := hc m; omega
          rw [h1, Nat.one_mul, Nat.add_comm, Nat.testBit_two_pow_add_eq,
            Nat.testBit_lt_two_pow hlow]
          simp

/-- the power-product word of address `a` at width `k`: bit `S` is `ppSpec(k, a, S)`. -/
def ppWordN (a k : Nat) : Nat := bitsFold (fun S => ppProd a S k) (2 ^ k)

theorem testBit_ppWordN (a k w : Nat) (hw : w < 2 ^ k) :
    Nat.testBit (ppWordN a k) w = ppUpto a w k := by
  have hc : ∀ S, ppProd a S k ≤ 1 := by
    intro S; rw [ppProd_eq]; cases ppUpto a S k <;> simp
  rw [ppWordN, testBit_bitsFold _ hc (2 ^ k) w hw, ppProd_eq]
  cases ppUpto a w k <;> simp

/-! ## §R3 The parse, pinned -/

def pprAddrW : Writer :=
  Writer.ketE (SExpr.var "a")
    (Band.range Space.q (SExpr.var "addrBase") ((SExpr.var "addrBase").add (SExpr.var "k")))

def pprAddrBand : Band :=
  Band.range Space.q (SExpr.var "addrBase") ((SExpr.var "addrBase").add (SExpr.var "k"))

def pprPPBand : Band :=
  Band.range Space.q (SExpr.var "ppBase")
    ((SExpr.var "ppBase").add ((SExpr.lit 2).pow (SExpr.var "k")))

/-- the `assumes` band value, exactly as the block spells it. -/
def pprWordE : SExpr :=
  SExpr.sum "S" ((SExpr.lit 2).pow (SExpr.var "k"))
    ((SExpr.app "ppSpec" [SExpr.var "k", SExpr.var "a", SExpr.var "S"]).mul
      ((SExpr.lit 2).pow (SExpr.var "S")))

def pprPre : Writer := pprAddrW.tensor (Writer.ketE pprWordE pprPPBand)
def pprPost : Writer := pprAddrW.tensor (Writer.ketConst false pprPPBand)

end FormalRV.Audit.GidneyEkera2021.SemanticProof

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.bitsFold_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.bitsFold_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_bitsFold
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.testBit_ppWordN

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

open FormalRV.QParamSpec
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.PPRelease (relInnerCell relInnerBlk relMeasPhase relUndo ppReleaseCom
  wsum relW lamCZ actFold relInnerAct relUndoAll relUndoAct)
open FormalRV.Examples.Lookup.SegCohLowering
  (toBaseCom_seq_some toBaseCom_CX toBaseCom_H toBaseCom_X toBaseCom_measure toBaseCom_cif)
open FormalRV.QParamSpec.BasisCZ (toBaseCom_cz)
open FormalRV.QParamSpec.BasisRail (toBaseCom_unrollAsc)

/-! ## §R3 The parse, pinned -/

open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.QParamSpec.BasisRail (valN_var valN_pow valN_sub valN_toN valN_sum writer_proj_support writerCells strideWires wires_range_q writeBits_stride_at writeBits_stride_off)
open FormalRV.Audit.Gidney2025.LookupPP (relAct FixesOn_relAct relAct_clears_pp update_read_eq)
open FormalRV.Examples.MeasAdder (specTriple_of_basis_mixture bandMix_support bandMix_conjT)
open FormalRV.Examples.MeasAdder.Spec (bandMix)

/-- `relAct_clears_pp` without its `0 < a` hypothesis.  At `a = 0` the pp band is the single wire
`ppBase`, which holds the empty product `ppUpto addr 0 0 = true`, and the trailing `X` clears it —
both loops are empty.  (This is why the block must not carry `0 < k`: the circuit is correct at
`k = 0`, and the caller cannot discharge `0 < halfLo(w)` at `w = 1`.) -/
theorem relAct_clears_pp_at_every_k (a addrBase ppBase addr w : Nat)
    (hsep : addrBase + a ≤ ppBase) (p : BasisFn) (hw : w < 2 ^ a)
    (hpp : ∀ S, S < 2 ^ a → p (ppBase + S) = ppUpto addr S a)
    (haddrp : ∀ j, j < a → p (addrBase + j) = Nat.testBit addr j) :
    relAct a addrBase ppBase p (ppBase + w) = false := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    have hone : (2 : Nat) ^ 0 = 1 := pow_zero 2
    have hw0 : w = 0 := by omega
    subst hw0
    have hptrue : p ppBase = true := by
      have h := hpp 0 (by omega)
      rw [Nat.add_zero] at h
      rw [h]
      rfl
    have hunf : relAct 0 addrBase ppBase p = update p ppBase (!(p ppBase)) := rfl
    rw [Nat.add_zero, hunf, update_read_eq, hptrue]
    rfl
  · exact relAct_clears_pp a addrBase ppBase addr w hpos hsep p hw hpp haddrp

end FormalRV.Audit.GidneyEkera2021.SemanticProof
