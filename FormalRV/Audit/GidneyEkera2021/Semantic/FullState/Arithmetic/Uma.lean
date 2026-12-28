import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.MajChain

/-!
# Full-state row of the `cuccaroUMA` leaf

This module parses the `cuccaroUMA` gadget of `GE2021.prog` and proves its full-state row from its
own gates: the word map `umaN`, the bit action `uma_bits`, the pair action `uma_pairAction` and the
parsed call `uma_parsedCall`.
-/

set_option autoImplicit false

/-! ## The `cuccaroUMA` leaf under its full-state row (proposed source) -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (xorBitAtN testBit_xorBitAtN_off
  testBit_xorBitAtN_at)
open FormalRV.Audit.SharedGadgets.SharedArithLeaves (MCtx)
open FormalRV.Audit.GidneyEkera2021.SharedArithLeaves (MGeom mReq cuccaroUMA_lower)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (umaSpec uma_gate_spec)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

qparmspec_def newUma from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cuccaroUMA"

/-- the row's output word `umaWord(z, a, b, cin)` -/
def umaE : SExpr := .app "umaWord" [.var "z", .var "a", .var "b", .var "cin"]

theorem uma_binders : newUma.binders = [("α", none)] := rfl
theorem uma_assumes : newUma.assumes = some { ket := fullKet (.var "z") } := rfl
theorem uma_ensures : newUma.ensures = some { ket := fullKet umaE } := rfl
theorem uma_requires : newUma.requires = mReq := rfl

def umaBody : SExpr :=
  SExpr.app "xorBitAt"
    [SExpr.app "xorBitAt"
      [SExpr.app "xorBitAt"
        [.var "z", .var "a",
          SExpr.xor (SExpr.app "bit" [.var "z", .var "cin"])
            (SExpr.mul (SExpr.app "bit" [.var "z", .var "a"])
              (SExpr.app "bit" [.var "z", .var "b"]))],
        .var "b",
        SExpr.xor (SExpr.app "bit" [.var "z", .var "a"])
          (SExpr.xor (SExpr.app "bit" [.var "z", .var "cin"])
            (SExpr.mul (SExpr.app "bit" [.var "z", .var "a"])
              (SExpr.app "bit" [.var "z", .var "b"])))],
      .var "cin",
      SExpr.mul (SExpr.app "bit" [.var "z", .var "a"]) (SExpr.app "bit" [.var "z", .var "b"])]

theorem new_umaWord_lookup : newDefs.find? (fun p => p.1 == "umaWord") =
    some ("umaWord", { params := ["z", "a", "b", "cin"], body := umaBody }) := rfl

/-- the source `umaWord`, operator for operator -/
def umaN (z a b cin : Nat) : Nat :=
  xorBitAtN (xorBitAtN (xorBitAtN z a (Nat.xor (bitN z cin) (bitN z a * bitN z b))) b
      (Nat.xor (bitN z a) (Nat.xor (bitN z cin) (bitN z a * bitN z b))))
    cin (bitN z a * bitN z b)

theorem umaE_value (F : Nat) (c : Ctx) (z a b cin : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) (hc : c.lookupVar "cin" = (cin : ℂ)) :
    SExpr.evalF newDefs (F + 6) c umaE = (umaN z a b cin : ℂ) := by
  have hu : SExpr.evalF newDefs (F + 6) c umaE
      = SExpr.evalF newDefs (F + 5)
          { c with vars := [("z", SExpr.evalF newDefs (F + 5) c (.var "z")),
                            ("a", SExpr.evalF newDefs (F + 5) c (.var "a")),
                            ("b", SExpr.evalF newDefs (F + 5) c (.var "b")),
                            ("cin", SExpr.evalF newDefs (F + 5) c (.var "cin"))] ++ c.vars }
          umaBody := by
    conv_lhs => rw [umaE, SExpr.evalF]
    rw [new_umaWord_lookup]
    rfl
  rw [hu, valN_var _ _ _ _ _ hz, valN_var _ _ _ _ _ ha, valN_var _ _ _ _ _ hb,
    valN_var _ _ _ _ _ hc]
  set c' : Ctx := { c with vars := [("z", ((z : ℕ) : ℂ)), ("a", ((a : ℕ) : ℂ)),
    ("b", ((b : ℕ) : ℂ)), ("cin", ((cin : ℕ) : ℂ))] ++ c.vars } with hc'
  have vz : ∀ fu, SExpr.evalF newDefs fu c' (.var "z") = (z : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have va : ∀ fu, SExpr.evalF newDefs fu c' (.var "a") = (a : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vb : ∀ fu, SExpr.evalF newDefs fu c' (.var "b") = (b : ℂ) := fun _ ↦ valN_var _ _ _ _ _ rfl
  have vc : ∀ fu, SExpr.evalF newDefs fu c' (.var "cin") = (cin : ℂ) :=
    fun _ ↦ valN_var _ _ _ _ _ rfl
  have bit (fu : Nat) (x : String) (k : Nat)
      (hk : ∀ fu, SExpr.evalF newDefs fu c' (.var x) = k) :=
    bit_value_gen newDefs new_bit_lookup fu c' (.var "z") (.var x) z k (vz fu) (hk fu)
  have prod := fun fu ↦ evalF_mul_nat newDefs (fu + 1) c' _ _ _ _ (bit fu "a" a va)
    (bit fu "b" b vb)
  have vA := fun fu ↦ valN_xor newDefs (fu + 1) c' _ _ _ _ (bit fu "cin" cin vc) (prod fu)
  have h1 := xorBitAt_value (F + 1) c' _ _ _ z a _ (vz _) (va _) (vA (F + 1))
  have h2 := xorBitAt_value (F + 2) c' _ _ _ _ b _ h1 (vb _)
    (valN_xor _ _ _ _ _ _ _ (bit (F + 2) "a" a va) (vA (F + 2)))
  unfold umaBody
  exact xorBitAt_value (F + 3) c' _ _ _ _ cin _ h2 (vc _) (prod (F + 3))

/-- the spec's word map reads, bit by bit, as the spec's bit map -/
theorem uma_bits (z a b cin : Nat) (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin) (q : Nat) :
    umaSpec a b cin (Nat.testBit z) q = (umaN z a b cin).testBit q := by
  have hp : bitN z a * bitN z b < 2 := by unfold bitN; split_ifs <;> decide
  have hA : Nat.xor (bitN z cin) (bitN z a * bitN z b) < 2 := by
    unfold bitN; split_ifs <;> decide
  have hB : Nat.xor (bitN z a) (Nat.xor (bitN z cin) (bitN z a * bitN z b)) < 2 := by
    unfold bitN; split_ifs <;> decide
  unfold umaN umaSpec
  by_cases hqc : q = cin
  · subst hqc
    rw [FormalRV.Core.update_eq, testBit_xorBitAtN_at _ _ _ hp,
      testBit_xorBitAtN_off _ _ _ _ hB (Ne.symm hbc),
      testBit_xorBitAtN_off _ _ _ _ hA (Ne.symm hac)]
    cases hA' : z.testBit a <;> cases hB' : z.testBit b <;> cases hC : z.testBit q <;>
      simp only [bitN, hA', hB'] <;> decide
  · rw [FormalRV.Core.update_neq _ _ _ _ hqc, testBit_xorBitAtN_off _ _ _ _ hp hqc]
    by_cases hqb : q = b
    · subst hqb
      rw [FormalRV.Core.update_eq, testBit_xorBitAtN_at _ _ _ hB,
        testBit_xorBitAtN_off _ _ _ _ hA (Ne.symm hab)]
      cases hA' : z.testBit a <;> cases hB' : z.testBit q <;> cases hC : z.testBit cin <;>
        simp only [bitN, hA', hB', hC] <;> decide
    · rw [FormalRV.Core.update_neq _ _ _ _ hqb, testBit_xorBitAtN_off _ _ _ _ hB hqb]
      by_cases hqa : q = a
      · subst hqa
        rw [FormalRV.Core.update_eq, testBit_xorBitAtN_at _ _ _ hA]
        cases hA' : z.testBit q <;> cases hB' : z.testBit b <;> cases hC : z.testBit cin <;>
          simp only [bitN, hA', hB', hC] <;> decide
      · rw [FormalRV.Core.update_neq _ _ _ _ hqa, testBit_xorBitAtN_off _ _ _ _ hA hqa]

/-- The leaf's own gates carry every word pair to its `umaWord` pair. -/
theorem uma_pairAction (dim a b cin : Nat) (G : MGeom dim a b cin) :
    PairAction (gateCom dim (cuccaro_UMA a b cin)) id (fun z ↦ word dim (umaN z a b cin)) :=
  gate_pairAction dim _ (cuccaro_UMA_wellTyped dim a b cin G.ha G.hb G.hc G.ab G.ac G.bc) _
    (fun z q _ ↦ by
      rw [uma_gate_spec _ _ _ G.ab G.ac G.bc]; exact uma_bits z a b cin G.ab G.ac G.bc q)

/-- The new full-state UMA row, from the leaf's own gates. -/
theorem uma_block (F dim a b cin : Nat) (c : Ctx) (hc : MCtx c dim a b cin) :
    Block newUma newDefs (F + 6) c dim (gateCom dim (cuccaro_UMA a b cin)) := by
  apply block_of_pairAction newUma newDefs (F + 6) dim c _ (.var "z") umaE id
    (fun z ↦ umaN z a b cin) uma_binders uma_assumes uma_ensures hc.dim
  · intro g z
    exact valN_var _ _ _ _ _ (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
  · intro g z
    have h := mctx_word c hc g z
    exact umaE_value F _ z a b cin (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar]) h.a h.b h.cin
  · intro g hreq
    rw [uma_requires] at hreq
    exact uma_pairAction dim a b cin (mgeom_new _ _ (hc.amps g) hreq)

/-- The parsed `cuccaroUMA` call meets its full-state row. -/
theorem uma_parsedCall (F G dim a b cin : Nat) (c : Ctx) (hc : MCtx c dim a b cin)
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cuccaroUMA" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newUma newDefs (F + 6) c dim C :=
  ⟨_, cuccaroUMA_lower dim a b cin G env venv, uma_block F dim a b cin c hc⟩

#verify_clean uma_pairAction
#verify_clean uma_block
#verify_clean uma_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
