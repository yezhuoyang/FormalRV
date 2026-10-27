import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Adders.RelocWords
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Adders.RelocAdder
import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.GateLocality

/-!
# Setup for the parsed `relocMajChain` row

This module prepares the parsed `relocMajChain` row, the MAJ half of the relocated Cuccaro adder, whose
accumulator band reads `x ⊕ y`, addend band the carries-xor-addend middle word and carry wire `y`'s low bit.
It defines the bands and writers (`accBand`, `addBand`, `carryBand`, `inWriter`, `midWriter`,
`majRequires`), the `Layout` and the context `RCtx`, the cells `relocCells` and the window `mWin`, and
proves that the MAJ fold is local (`majGate_gIn`) and well typed (`majGate_wellTyped`). The row itself on
the lowered fold (§4) is not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.RelocMajRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxDefs cxGadgets boolN bitN_eq_boolN
  relocMajChain_lower)
open FormalRV.Audit.CainXu2026.RelocWords

/-! ## §0 The binding and the parse pins -/

def accBand : Band := .range .q (.var "accBase") ((SExpr.var "accBase").add (.var "n"))
def addBand : Band := .range .q (.var "addBase") ((SExpr.var "addBase").add (.var "n"))
def carryBand : Band := .one .q ((SExpr.var "addBase").add (.var "n"))
def middleE : SExpr := SExpr.app "geAdderMiddle" [.var "n", .var "x", .var "y"]
def lowBitE : SExpr := SExpr.app "bit" [.var "y", .lit 0]
/-- `|x⟩_acc ⊗ |y⟩_add ⊗ |0⟩_carry` -/
def inWriter : Writer :=
  .tensor (.tensor (.ketE (.var "x") accBand) (.ketE (.var "y") addBand))
    (.ketConst false carryBand)
/-- `|x ⊕ y⟩_acc ⊗ |geAdderMiddle(n,x,y)⟩_add ⊗ |bit(y,0)⟩_carry` -/
def midWriter : Writer :=
  .tensor (.tensor (.ketE (SExpr.xor (.var "x") (.var "y")) accBand) (.ketE middleE addBand))
    (.ketE lowBitE carryBand)
def majRequires : SProp' :=
  .and (.cmp .lt (.lit 0) (.var "n"))
    (.and (.cmp .le ((SExpr.var "accBase").add (.var "n")) (.var "addBase"))
      (.cmp .le (((SExpr.var "addBase").add (.var "n")).add (.lit 1)) (.var "dim")))
/-! ## §1 Layout and context -/

structure Layout (dim n accBase addBase : Nat) : Prop where
  positive : 0 < n
  sep : accBase + n ≤ addBase
  fits : addBase + n + 1 ≤ dim

structure RCtx (c : Ctx) (dim n accBase addBase : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  acc : c.lookupVar "accBase" = (accBase : ℂ)
  add : c.lookupVar "addBase" = (addBase : ℂ)

theorem RCtx.bind {c : Ctx} {dim n accBase addBase : Nat} (h : RCtx c dim n accBase addBase)
    (name : String) (hn : name ∉ ["dim", "n", "accBase", "addBase"]) (z : ℂ) :
    RCtx (c.withVar name z) dim n accBase addBase := by
  have hne : ∀ x ∈ ["dim", "n", "accBase", "addBase"], name ≠ x := fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "n" (by simp))]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "accBase" (by simp))]; exact h.acc,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "addBase" (by simp))]; exact h.add⟩

/-! ## §2 The three-band cells, window, locality -/

def relocCells (n accBase addBase av aw : Nat) (cb : Bool) : List (Nat × Bool) :=
  ((List.range n).map (fun i => (accBase + 1 * i, Nat.testBit av i))
      ++ (List.range n).map (fun i => (addBase + 1 * i, Nat.testBit aw i)))
    ++ [(addBase + n, cb)]

theorem mem_relocCells (n accBase addBase av aw : Nat) (cb : Bool) (p : Nat × Bool) :
    p ∈ relocCells n accBase addBase av aw cb ↔
      (∃ i, i < n ∧ (accBase + 1 * i, Nat.testBit av i) = p)
      ∨ (∃ i, i < n ∧ (addBase + 1 * i, Nat.testBit aw i) = p)
      ∨ p = (addBase + n, cb) := by
  simp only [relocCells, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    or_assoc]

def mWin (n accBase addBase : Nat) (q : Nat) : Prop :=
  (∃ i, i < n ∧ q = accBase + i) ∨ (∃ i, i < n ∧ q = addBase + i) ∨ q = addBase + n

theorem relocCells_dim (n accBase addBase av aw dim : Nat) (cb : Bool)
    (L : Layout dim n accBase addBase) :
    ∀ p ∈ relocCells n accBase addBase av aw cb, p.1 < dim := by
  intro p hp
  rw [mem_relocCells] at hp
  have := L.sep; have := L.fits
  rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
  · change accBase + 1 * i < dim; omega
  · change addBase + 1 * i < dim; omega
  · change addBase + n < dim; omega

theorem relocCells_wire (n accBase addBase av aw : Nat) (cb : Bool) (q : Nat) :
    (∃ p ∈ relocCells n accBase addBase av aw cb, p.1 = q) ↔ mWin n accBase addBase q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_relocCells] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    · exact Or.inl ⟨i, hi, by show accBase + 1 * i = accBase + i; omega⟩
    · exact Or.inr (Or.inl ⟨i, hi, by show addBase + 1 * i = addBase + i; omega⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl)
    · exact ⟨_, (mem_relocCells n accBase addBase av aw cb _).2 (Or.inl ⟨i, hi, rfl⟩),
        by show accBase + 1 * i = accBase + i; omega⟩
    · exact ⟨_, (mem_relocCells n accBase addBase av aw cb _).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)),
        by show addBase + 1 * i = addBase + i; omega⟩
    · exact ⟨_, (mem_relocCells n accBase addBase av aw cb _).2 (Or.inr (Or.inr rfl)), rfl⟩

theorem gIn_cuccaro_MAJ (P : Nat → Prop) (a b c : Nat) (ha : P a) (hb : P b) (hc : P c) :
    gIn P (cuccaro_MAJ a b c) :=
  ⟨⟨hc, hb⟩, ⟨hc, ha⟩, ha, hb, hc⟩

theorem majGate_gIn (n accBase addBase : Nat) :
    gIn (mWin n accBase addBase) (ascGate (relocMajGt n accBase addBase) n) := by
  refine gIn_ascGate _ _ _ (fun k hk => ?_)
  rw [relocMajGt_eq]
  refine gIn_cuccaro_MAJ _ _ _ _ ?_ (Or.inl ⟨k, hk, rfl⟩) (Or.inr (Or.inl ⟨k, hk, rfl⟩))
  by_cases h0 : k = 0
  · rw [if_pos h0]; exact Or.inr (Or.inr rfl)
  · rw [if_neg h0]; exact Or.inr (Or.inl ⟨k - 1, by omega, rfl⟩)

theorem majGate_wellTyped (dim n accBase addBase : Nat) (L : Layout dim n accBase addBase) :
    Gate.WellTyped dim (ascGate (relocMajGt n accBase addBase) n) := by
  have := L.sep; have := L.fits; have := L.positive
  refine ascGate_wellTyped _ (by omega) _ (fun k hk => ?_)
  rw [relocMajGt_eq]
  by_cases h0 : k = 0
  · rw [if_pos h0]
    exact cuccaro_MAJ_wellTyped dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · rw [if_neg h0]
    exact cuccaro_MAJ_wellTyped dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)

/-! ## §3 The writers evaluate to cells; the input basis state is the relocated encoding -/

theorem testBit_bitN_zero (y : Nat) : Nat.testBit (bitN y 0) 0 = Nat.testBit y 0 := by
  unfold bitN
  cases h : Nat.testBit y 0 <;> simp

/-! ## §4 The row on the lowered fold, then bound to the parsed call -/

end FormalRV.Audit.CainXu2026.RelocMajRow
