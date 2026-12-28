import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.HoareSharedRelocChains
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareLookupAddWriters
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoarePhaseTableSource
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedStateValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows

/-!
# Full-state row of the `cuccaroMAJ` leaf

This module parses the `cuccaroMAJ` gadget of `GE2021.prog` and proves its full-state row from its
own gates. It pins the source defines the row uses (`new_majWord_lookup`, `xorBitAt_value`), defines
the word map `majN`, and proves the bit action `maj_bits`, the pair action `maj_pairAction` and the
parsed call `maj_parsedCall`.
-/

set_option autoImplicit false

/-! ## The `cuccaroMAJ` leaf under its full-state row (proposed source) -/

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
open FormalRV.Audit.GidneyEkera2021.SharedArithLeaves (MGeom mReq cuccaroMAJ_lower)
open FormalRV.Audit.GidneyEkera2021.SharedRelocChains (majSpec maj_gate_spec)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

qparmspec_defs newDefs from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

qparmspec_def newMaj from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "cuccaroMAJ"

/-- the row's output word `majWord(z, a, b, cin)` -/
def majE : SExpr := .app "majWord" [.var "z", .var "a", .var "b", .var "cin"]

theorem maj_binders : newMaj.binders = [("α", none)] := rfl
theorem maj_assumes : newMaj.assumes = some { ket := fullKet (.var "z") } := rfl
theorem maj_ensures : newMaj.ensures = some { ket := fullKet majE } := rfl
theorem maj_requires : newMaj.requires = mReq := rfl

theorem new_bit_lookup : newDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem new_xorBitAt_lookup : newDefs.find? (fun p => p.1 == "xorBitAt")
    = some ("xorBitAt",
            { params := ["x","p","v"],
              body := SExpr.add
                        (SExpr.add (SExpr.mod (.var "x") (SExpr.pow (.lit 2) (.var "p")))
                          (SExpr.mul (SExpr.pow (.lit 2) (.var "p"))
                            (SExpr.xor (SExpr.app "bit" [.var "x", .var "p"]) (.var "v"))))
                        (SExpr.mul (SExpr.pow (.lit 2) (SExpr.add (.var "p") (.lit 1)))
                          (SExpr.shr (.var "x") (SExpr.add (.var "p") (.lit 1)))) }) := rfl

theorem new_majWord_lookup : newDefs.find? (fun p => p.1 == "majWord")
    = some ("majWord",
            { params := ["z", "a", "b", "cin"],
              body := SExpr.app "xorBitAt"
                [SExpr.app "xorBitAt"
                  [SExpr.app "xorBitAt"
                      [.var "z", .var "b", SExpr.app "bit" [.var "z", .var "cin"]],
                    .var "a", SExpr.app "bit" [.var "z", .var "cin"]],
                  .var "cin",
                  SExpr.mul
                    (SExpr.xor (SExpr.app "bit" [.var "z", .var "a"])
                      (SExpr.app "bit" [.var "z", .var "cin"]))
                    (SExpr.xor (SExpr.app "bit" [.var "z", .var "b"])
                      (SExpr.app "bit" [.var "z", .var "cin"]))] }) := rfl

/-- `xorBitAt` as a value in the proposed table (same text as the canonical one) -/
theorem xorBitAt_value (F : Nat) (c : Ctx) (Xe Pe Ve : SExpr) (x p v : Nat)
    (hX : SExpr.evalF newDefs (F+1) c Xe = ((x : ℕ) : ℂ))
    (hP : SExpr.evalF newDefs (F+1) c Pe = ((p : ℕ) : ℂ))
    (hV : SExpr.evalF newDefs (F+1) c Ve = ((v : ℕ) : ℂ)) :
    SExpr.evalF newDefs (F+2) c (SExpr.app "xorBitAt" [Xe, Pe, Ve])
      = ((xorBitAtN x p v : Nat) : ℂ) := by
  have hu : SExpr.evalF newDefs (F+2) c (SExpr.app "xorBitAt" [Xe, Pe, Ve])
      = SExpr.evalF newDefs (F+1)
          { c with vars := [("x", SExpr.evalF newDefs (F+1) c Xe),
                            ("p", SExpr.evalF newDefs (F+1) c Pe),
                            ("v", SExpr.evalF newDefs (F+1) c Ve)] ++ c.vars }
          (SExpr.add
            (SExpr.add (SExpr.mod (.var "x") (SExpr.pow (.lit 2) (.var "p")))
              (SExpr.mul (SExpr.pow (.lit 2) (.var "p"))
                (SExpr.xor (SExpr.app "bit" [.var "x", .var "p"]) (.var "v"))))
            (SExpr.mul (SExpr.pow (.lit 2) (SExpr.add (.var "p") (.lit 1)))
              (SExpr.shr (.var "x") (SExpr.add (.var "p") (.lit 1))))) := by
    conv_lhs => rw [SExpr.evalF]
    rw [new_xorBitAt_lookup]
    rfl
  rw [hu, hX, hP, hV]
  set c' : Ctx := { c with vars := [("x", ((x : ℕ) : ℂ)), ("p", ((p : ℕ) : ℂ)),
                                    ("v", ((v : ℕ) : ℂ))] ++ c.vars } with hc'
  have hx : ∀ fu, SExpr.evalF newDefs fu c' (SExpr.var "x") = ((x : ℕ) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ rfl
  have hp : ∀ fu, SExpr.evalF newDefs fu c' (SExpr.var "p") = ((p : ℕ) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ rfl
  have hv : ∀ fu, SExpr.evalF newDefs fu c' (SExpr.var "v") = ((v : ℕ) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ rfl
  have hbit : SExpr.evalF newDefs (F+1) c' (SExpr.app "bit" [.var "x", .var "p"])
      = ((bitN x p : Nat) : ℂ) :=
    bit_value_gen newDefs new_bit_lookup F c' _ _ x p (hx _) (hp _)
  have hshr : SExpr.evalF newDefs (F+1) c'
      (SExpr.shr (.var "x") (SExpr.add (.var "p") (.lit 1))) = ((x >>> (p+1) : Nat) : ℂ) := by
    rw [valN_shr _ _ _ _ _ x (p+1) (hx _)
      (evalF_add_nat _ _ _ _ _ p 1 (hp _) (evalF_lit_any _ _ _ _)),
        Nat.shiftRight_eq_div_pow]
  show SExpr.evalF newDefs (F+1) c' _ = _
  exact evalF_add_nat _ _ _ _ _ (x % 2^p + 2^p * (Nat.xor (bitN x p) v))
      (2^(p+1) * (x >>> (p+1)))
    (evalF_add_nat _ _ _ _ _ (x % 2^p) (2^p * (Nat.xor (bitN x p) v))
      (valN_mod _ _ _ _ _ x (2^p) (hx _)
        (valN_pow _ _ _ _ _ 2 p (evalF_lit_any _ _ _ _) (hp _)) (Nat.two_pow_pos p))
      (evalF_mul_nat _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 p (evalF_lit_any _ _ _ _) (hp _))
        (valN_xor _ _ _ _ _ _ _ hbit (hv _))))
    (evalF_mul_nat _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 (p+1) (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ p 1 (hp _) (evalF_lit_any _ _ _ _)))
      hshr)

/-- the source `majWord`, operator for operator -/
def majN (z a b cin : Nat) : Nat :=
  xorBitAtN (xorBitAtN (xorBitAtN z b (bitN z cin)) a (bitN z cin)) cin
    (Nat.xor (bitN z a) (bitN z cin) * Nat.xor (bitN z b) (bitN z cin))

theorem majE_value (F : Nat) (c : Ctx) (z a b cin : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (ha : c.lookupVar "a" = (a : ℂ))
    (hb : c.lookupVar "b" = (b : ℂ)) (hc : c.lookupVar "cin" = (cin : ℂ)) :
    SExpr.evalF newDefs (F + 6) c majE = (majN z a b cin : ℂ) := by
  have hu : SExpr.evalF newDefs (F + 6) c majE
      = SExpr.evalF newDefs (F + 5)
          { c with vars := [("z", SExpr.evalF newDefs (F + 5) c (.var "z")),
                            ("a", SExpr.evalF newDefs (F + 5) c (.var "a")),
                            ("b", SExpr.evalF newDefs (F + 5) c (.var "b")),
                            ("cin", SExpr.evalF newDefs (F + 5) c (.var "cin"))] ++ c.vars }
          (SExpr.app "xorBitAt"
            [SExpr.app "xorBitAt"
              [SExpr.app "xorBitAt" [.var "z", .var "b", SExpr.app "bit" [.var "z", .var "cin"]],
                .var "a", SExpr.app "bit" [.var "z", .var "cin"]],
              .var "cin",
              SExpr.mul
                (SExpr.xor (SExpr.app "bit" [.var "z", .var "a"])
                  (SExpr.app "bit" [.var "z", .var "cin"]))
                (SExpr.xor (SExpr.app "bit" [.var "z", .var "b"])
                  (SExpr.app "bit" [.var "z", .var "cin"]))]) := by
    conv_lhs => rw [majE, SExpr.evalF]
    rw [new_majWord_lookup]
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
  have h1 := xorBitAt_value (F + 1) c' _ _ _ z b (bitN z cin) (vz _) (vb _) (bit _ "cin" cin vc)
  have h2 := xorBitAt_value (F + 2) c' _ _ _ _ a (bitN z cin) h1 (va _) (bit _ "cin" cin vc)
  exact xorBitAt_value (F + 3) c' _ _ _ _ cin _ h2 (vc _)
    (evalF_mul_nat _ _ _ _ _ _ _
      (valN_xor _ _ _ _ _ _ _ (bit _ "a" a va) (bit _ "cin" cin vc))
      (valN_xor _ _ _ _ _ _ _ (bit _ "b" b vb) (bit _ "cin" cin vc)))

theorem testBit_bitN (z k : Nat) : bitN z k = 1 ↔ z.testBit k = true := by
  unfold bitN; split <;> simp_all

/-- the spec's word map reads, bit by bit, as the spec's bit map -/
theorem maj_bits (z a b cin : Nat) (hab : a ≠ b) (hac : a ≠ cin) (hbc : b ≠ cin) (q : Nat) :
    majSpec a b cin (Nat.testBit z) q = (majN z a b cin).testBit q := by
  have hx2 : ∀ p r, Nat.xor (bitN z p) (bitN z r) < 2 := by
    intro p r; unfold bitN; split <;> split <;> decide
  have hm : Nat.xor (bitN z a) (bitN z cin) * Nat.xor (bitN z b) (bitN z cin) < 2 := by
    have := hx2 a cin; have := hx2 b cin
    interval_cases (Nat.xor (bitN z a) (bitN z cin)) <;>
      interval_cases (Nat.xor (bitN z b) (bitN z cin)) <;> decide
  unfold majN majSpec
  by_cases hqc : q = cin
  · subst hqc
    rw [FormalRV.Core.update_eq, testBit_xorBitAtN_at _ _ _ hm,
      testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two _ _) (Ne.symm hac),
      testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two _ _) (Ne.symm hbc)]
    cases hA : z.testBit a <;> cases hB : z.testBit b <;> cases hC : z.testBit q <;>
      simp only [bitN, hA, hB, hC] <;> decide
  · rw [FormalRV.Core.update_neq _ _ _ _ hqc, testBit_xorBitAtN_off _ _ _ _ hm hqc]
    by_cases hqa : q = a
    · subst hqa
      rw [FormalRV.Core.update_neq _ _ _ _ hab, FormalRV.Core.update_eq,
        testBit_xorBitAtN_at _ _ _ (bitN_lt_two _ _),
        testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two _ _) hab]
      cases hA : z.testBit q <;> cases hC : z.testBit cin <;> simp only [bitN, hC] <;> decide
    · rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two _ _) hqa]
      by_cases hqb : q = b
      · subst hqb
        rw [FormalRV.Core.update_eq, testBit_xorBitAtN_at _ _ _ (bitN_lt_two _ _)]
        cases hB : z.testBit q <;> cases hC : z.testBit cin <;> simp only [bitN, hC] <;>
          decide
      · rw [FormalRV.Core.update_neq _ _ _ _ hqb, FormalRV.Core.update_neq _ _ _ _ hqa,
          testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two _ _) hqb]

/-- The leaf's own gates carry every word pair to its `majWord` pair. -/
theorem maj_pairAction (dim a b cin : Nat) (G : MGeom dim a b cin) :
    PairAction (gateCom dim (cuccaro_MAJ a b cin)) id (fun z ↦ word dim (majN z a b cin)) :=
  gate_pairAction dim _ (cuccaro_MAJ_wellTyped dim a b cin G.ha G.hb G.hc G.ab G.ac G.bc) _
    (fun z q _ ↦ by
      rw [maj_gate_spec _ _ _ G.ab G.ac G.bc]; exact maj_bits z a b cin G.ab G.ac G.bc q)

theorem mgeom_new (F : Nat) (cc : Ctx) {dim a b cin : Nat} (hc : MCtx cc dim a b cin)
    (hr : SProp'.holds newDefs F cc mReq) : MGeom dim a b cin := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  exact ⟨ne_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc.a) (valN_var _ _ _ _ _ hc.b) h1,
    ne_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc.a) (valN_var _ _ _ _ _ hc.cin) h2,
    ne_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc.b) (valN_var _ _ _ _ _ hc.cin) h3,
    lt_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc.a) (valN_var _ _ _ _ _ hc.dim) h4,
    lt_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc.b) (valN_var _ _ _ _ _ hc.dim) h5,
    lt_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hc.cin) (valN_var _ _ _ _ _ hc.dim) h6⟩

theorem mctx_word (c : Ctx) {dim a b cin : Nat} (hc : MCtx c dim a b cin) (g : Nat → ℂ)
    (z : Nat) : MCtx ((ampCtx c g).withVar "z" (z : ℂ)) dim a b cin :=
  (hc.amps g).bind "z" (by decide) _

/-- The new full-state MAJ row, from the leaf's own gates. -/
theorem maj_block (F dim a b cin : Nat) (c : Ctx) (hc : MCtx c dim a b cin) :
    Block newMaj newDefs (F + 6) c dim (gateCom dim (cuccaro_MAJ a b cin)) := by
  apply block_of_pairAction newMaj newDefs (F + 6) dim c _ (.var "z") majE id
    (fun z ↦ majN z a b cin) maj_binders maj_assumes maj_ensures hc.dim
  · intro g z
    exact valN_var _ _ _ _ _ (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar])
  · intro g z
    have h := mctx_word c hc g z
    exact majE_value F _ z a b cin (by simp [ampCtx, Ctx.withVar, Ctx.lookupVar]) h.a h.b h.cin
  · intro g hreq
    rw [maj_requires] at hreq
    exact maj_pairAction dim a b cin (mgeom_new _ _ (hc.amps g) hreq)

/-- The parsed `cuccaroMAJ` call meets its full-state row. -/
theorem maj_parsedCall (F G dim a b cin : Nat) (c : Ctx) (hc : MCtx c dim a b cin)
    (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 4) env
        (Circ.call "cuccaroMAJ" [GExpr.lit a, GExpr.lit b, GExpr.lit cin]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newMaj newDefs (F + 6) c dim C :=
  ⟨_, cuccaroMAJ_lower dim a b cin G env venv, maj_block F dim a b cin c hc⟩

#verify_clean maj_pairAction
#verify_clean maj_block
#verify_clean maj_parsedCall

end FormalRV.Audit.GidneyEkera2021.FullState
