import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.PowerProductRelease

/-!
# Position-register defines of the GE2021 table

This module pins the source defines of the position registers to their Lean bodies: `posWire`,
`posXor` (recursive, one wire per level), `posGet` and `posSet` (`new_posWire_lookup`,
`new_posXor_lookup`, `new_posGet_lookup`, `new_posSet_lookup`). It proves their values on machine
words: `posWire_valueN`, `posXor_value`, `posGet_value` and `posSet_value`.
-/

set_option autoImplicit false

/-! ## Position-register defines at the proposed table

`posWire`, `xorBitAt`, `posXor` (recursive, one wire per level), `posGet` and `posSet`. -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.SemanticProof (xorBitAtN)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

def posWireParams : List String := ["posBase", "posStride", "segLen", "segStride", "i"]

def posWireBodyN : SExpr :=
  ((SExpr.var "posBase").add ((SExpr.var "segStride").mul ((SExpr.var "i").fdiv (.var
      "segLen")))).add
    ((SExpr.var "posStride").mul ((SExpr.var "i").mod (.var "segLen")))

def posXorParams : List String :=
  ["n", "z", "posBase", "posStride", "segLen", "segStride", "v"]

def posGetParams : List String := ["n", "z", "posBase", "posStride", "segLen", "segStride"]

def nPred : SExpr := SExpr.sub (.var "n") (.lit 1)

def posXorBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "n") (.lit 0) (.var "z")
    (SExpr.app "xorBitAt"
      [SExpr.app "posXor" [nPred, .var "z", .var "posBase", .var "posStride", .var "segLen",
          .var "segStride", .var "v"],
       SExpr.app "posWire" [.var "posBase", .var "posStride", .var "segLen", .var "segStride",
          nPred],
       SExpr.app "bit" [.var "v", nPred]])

def posGetBody : SExpr :=
  .sum "i" (.var "n")
    ((SExpr.app "bit" [.var "z", SExpr.app "posWire" [.var "posBase", .var "posStride",
        .var "segLen", .var "segStride", .var "i"]]).mul ((SExpr.lit 2).pow (.var "i")))

def posSetBody : SExpr :=
  .app "posXor" [.var "n", .var "z", .var "posBase", .var "posStride", .var "segLen",
    .var "segStride", SExpr.xor (.app "posGet" [.var "n", .var "z", .var "posBase",
      .var "posStride", .var "segLen", .var "segStride"]) (.var "v")]

theorem new_posWire_lookup : newDefs.find? (fun p => p.1 == "posWire") =
    some ("posWire", { params := posWireParams, body := posWireBodyN }) := rfl

theorem new_posXor_lookup : newDefs.find? (fun p => p.1 == "posXor") =
    some ("posXor", { params := posXorParams, body := posXorBody }) := rfl

theorem new_posGet_lookup : newDefs.find? (fun p => p.1 == "posGet") =
    some ("posGet", { params := posGetParams, body := posGetBody }) := rfl

theorem new_posSet_lookup : newDefs.find? (fun p => p.1 == "posSet") =
    some ("posSet", { params := posXorParams, body := posSetBody }) := rfl

theorem posWire_valueN (F : Nat) (c : Ctx) (a1 a2 a3 a4 a5 : SExpr) (pb ps sl ss i : Nat)
    (hsl : 0 < sl)
    (h1 : SExpr.evalF newDefs F c a1 = (pb : ℂ)) (h2 : SExpr.evalF newDefs F c a2 = (ps : ℂ))
    (h3 : SExpr.evalF newDefs F c a3 = (sl : ℂ)) (h4 : SExpr.evalF newDefs F c a4 = (ss : ℂ))
    (h5 : SExpr.evalF newDefs F c a5 = (i : ℂ)) :
    SExpr.evalF newDefs (F + 1) c (.app "posWire" [a1, a2, a3, a4, a5]) =
      (posWireN pb ps sl ss i : ℂ) := by
  rw [evalF_app_any newDefs F c "posWire" "posWire" _ _ new_posWire_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append, h1, h2, h3, h4, h5, posWireParams]
  let c' : Ctx := { c with vars := [("posBase", (pb : ℂ)), ("posStride", (ps : ℂ)),
    ("segLen", (sl : ℂ)), ("segStride", (ss : ℂ)), ("i", (i : ℂ))] ++ c.vars }
  show SExpr.evalF newDefs F c' posWireBodyN = ((pb + ss * (i / sl) + ps * (i % sl) : Nat) : ℂ)
  exact evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl)
      (evalF_mul_nat _ _ _ _ _ ss _ (valN_var _ _ _ _ _ rfl)
        (valN_fdiv _ _ _ _ _ i sl (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hsl)))
    (evalF_mul_nat _ _ _ _ _ ps _ (valN_var _ _ _ _ _ rfl)
      (valN_mod _ _ _ _ _ i sl (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) hsl))

/-- the recursive `posXor`: `F + 2n + 2` fuel -/
theorem posXor_value (pb ps sl ss z v : Nat) (hsl : 0 < sl) : ∀ (n F : Nat) (c : Ctx)
    (Ne Ze Be Se Le Te Ve : SExpr),
    SExpr.evalF newDefs (F + 2 * n + 1) c Ne = (n : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 1) c Ze = (z : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 1) c Be = (pb : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 1) c Se = (ps : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 1) c Le = (sl : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 1) c Te = (ss : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 1) c Ve = (v : ℂ) →
    SExpr.evalF newDefs (F + 2 * n + 2) c (.app "posXor" [Ne, Ze, Be, Se, Le, Te, Ve]) =
      (posXorN pb ps sl ss z v n : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro F c Ne Ze Be Se Le Te Ve hN hZ hB hS hL hT hV
    rw [evalF_app_any newDefs (F + 2 * 0 + 1) c "posXor" "posXor" _ _ new_posXor_lookup]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.cons_append, List.nil_append, hN, hZ, hB, hS, hL, hT, hV, posXorParams]
    refine valN_iteCmp_eq newDefs _ _ _ _ _ _ 0 0 (posXorN pb ps sl ss z v 0)
      (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
    · intro _; exact valN_var _ _ _ _ _ rfl
    · intro hne; exact absurd rfl hne
  | succ N ih =>
    intro F c Ne Ze Be Se Le Te Ve hN hZ hB hS hL hT hV
    have hfu : F + 2 * (N + 1) + 2 = (F + 2 * N + 3) + 1 := by omega
    have hfu' : F + 2 * (N + 1) + 1 = F + 2 * N + 3 := by omega
    rw [hfu'] at hN hZ hB hS hL hT hV
    rw [hfu, evalF_app_any newDefs (F + 2 * N + 3) c "posXor" "posXor" _ _ new_posXor_lookup]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.cons_append, List.nil_append, hN, hZ, hB, hS, hL, hT, hV, posXorParams]
    set c' : Ctx := { c with vars := [("n", ((N + 1 : Nat) : ℂ)), ("z", (z : ℂ)),
      ("posBase", (pb : ℂ)), ("posStride", (ps : ℂ)), ("segLen", (sl : ℂ)),
      ("segStride", (ss : ℂ)), ("v", (v : ℂ))] ++ c.vars }
    have vr : ∀ (s : String) (x : Nat), c'.lookupVar s = (x : ℂ) → ∀ fu,
        SExpr.evalF newDefs fu c' (.var s) = (x : ℂ) := fun s x h fu ↦ valN_var _ _ _ _ _ h
    have vpred : ∀ fu, SExpr.evalF newDefs fu c' nPred = (N : ℂ) := by
      intro fu
      have h := valN_sub newDefs fu c' (.var "n") (.lit 1) (N + 1) 1 (vr _ _ rfl fu)
        (evalF_lit_any _ _ _ _) (by omega)
      simpa using! h
    refine valN_iteCmp_eq newDefs (F + 2 * N + 3) c' _ _ _ _ (N + 1) 0
      (posXorN pb ps sl ss z v (N + 1)) (vr _ _ rfl _) (evalF_lit_any _ _ _ _) ?_ ?_
    · intro hc0; exact absurd hc0 (by omega)
    · intro _
      have hA1 : SExpr.evalF newDefs (F + 2 * N + 2) c'
          (SExpr.app "posXor" [nPred, .var "z", .var "posBase", .var "posStride", .var "segLen",
            .var "segStride", .var "v"]) = (posXorN pb ps sl ss z v N : ℂ) :=
        ih F c' _ _ _ _ _ _ _ (vpred _) (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _)
          (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _)
      have hA2 : SExpr.evalF newDefs (F + 2 * N + 2) c'
          (SExpr.app "posWire" [.var "posBase", .var "posStride", .var "segLen", .var "segStride",
            nPred]) = (posWireN pb ps sl ss N : ℂ) :=
        posWire_valueN (F + 2 * N + 1) c' _ _ _ _ _ pb ps sl ss N hsl (vr _ _ rfl _)
          (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _) (vpred _)
      have hA3 : SExpr.evalF newDefs (F + 2 * N + 2) c' (SExpr.app "bit" [.var "v", nPred]) =
          (bitN v N : ℂ) :=
        bit_value_gen newDefs new_bit_lookup (F + 2 * N + 1) c' _ _ v N (vr _ _ rfl _) (vpred _)
      show SExpr.evalF newDefs (F + 2 * N + 3) c' _ = _
      rw [show F + 2 * N + 3 = (F + 2 * N + 1) + 2 by omega]
      exact xorBitAt_value (F + 2 * N + 1) c' _ _ _ _ _ _ hA1 hA2 hA3

theorem posGet_value (F : Nat) (c : Ctx) (Ne Ze Be Se Le Te : SExpr) (n z pb ps sl ss : Nat)
    (hsl : 0 < sl)
    (hN : SExpr.evalF newDefs (F + 2) c Ne = (n : ℂ))
    (hZ : SExpr.evalF newDefs (F + 2) c Ze = (z : ℂ))
    (hB : SExpr.evalF newDefs (F + 2) c Be = (pb : ℂ))
    (hS : SExpr.evalF newDefs (F + 2) c Se = (ps : ℂ))
    (hL : SExpr.evalF newDefs (F + 2) c Le = (sl : ℂ))
    (hT : SExpr.evalF newDefs (F + 2) c Te = (ss : ℂ)) :
    SExpr.evalF newDefs (F + 3) c (.app "posGet" [Ne, Ze, Be, Se, Le, Te]) =
      (posGetN pb ps sl ss z n : ℂ) := by
  rw [evalF_app_any newDefs (F + 2) c "posGet" "posGet" _ _ new_posGet_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append, hN, hZ, hB, hS, hL, hT, posGetParams]
  set c' : Ctx := { c with vars := [("n", (n : ℂ)), ("z", (z : ℂ)), ("posBase", (pb : ℂ)),
    ("posStride", (ps : ℂ)), ("segLen", (sl : ℂ)), ("segStride", (ss : ℂ))] ++ c.vars }
  refine (evalF_sum_nat newDefs (F + 2) c' "i" (.var "n") _ n
    (fun i ↦ bitN z (posWireN pb ps sl ss i) * 2 ^ i)
    (by rw [evalF_var_any]; exact toN_natCast n) (fun i _ ↦ ?_)).trans ?_
  · have vr : ∀ (s : String) (x : Nat), (c'.withVar "i" (i : ℂ)).lookupVar s = (x : ℂ) → ∀ fu,
        SExpr.evalF newDefs fu (c'.withVar "i" (i : ℂ)) (.var s) = (x : ℂ) :=
      fun s x h fu ↦ valN_var _ _ _ _ _ h
    exact evalF_mul_nat _ _ _ _ _ _ _
      (bit_value_gen newDefs new_bit_lookup (F + 1) _ _ _ z (posWireN pb ps sl ss i)
        (vr _ _ (lk_ne _ (by decide) rfl) _)
        (posWire_valueN F _ _ _ _ _ _ pb ps sl ss i hsl (vr _ _ (lk_ne _ (by decide) rfl) _)
          (vr _ _ (lk_ne _ (by decide) rfl) _) (vr _ _ (lk_ne _ (by decide) rfl) _)
          (vr _ _ (lk_ne _ (by decide) rfl) _) (vr _ _ (lookupVar_withVar_shadows _ _ _) _)))
      (valN_pow _ _ _ _ _ 2 i (evalF_lit_any _ _ _ _) (vr _ _ (lookupVar_withVar_shadows _ _ _) _))
  · unfold posGetN maskN
    congr 2
    apply List.map_congr_left
    intro i _
    simp

/-- `posSet`: `F + 2n + 5` fuel -/
theorem posSet_value (F : Nat) (c : Ctx) (Ne Ze Be Se Le Te Ve : SExpr)
    (n z pb ps sl ss v : Nat)
    (hsl : 0 < sl)
    (hN : SExpr.evalF newDefs (F + 2 * n + 4) c Ne = (n : ℂ))
    (hZ : SExpr.evalF newDefs (F + 2 * n + 4) c Ze = (z : ℂ))
    (hB : SExpr.evalF newDefs (F + 2 * n + 4) c Be = (pb : ℂ))
    (hS : SExpr.evalF newDefs (F + 2 * n + 4) c Se = (ps : ℂ))
    (hL : SExpr.evalF newDefs (F + 2 * n + 4) c Le = (sl : ℂ))
    (hT : SExpr.evalF newDefs (F + 2 * n + 4) c Te = (ss : ℂ))
    (hV : SExpr.evalF newDefs (F + 2 * n + 4) c Ve = (v : ℂ)) :
    SExpr.evalF newDefs (F + 2 * n + 5) c (.app "posSet" [Ne, Ze, Be, Se, Le, Te, Ve]) =
      (posSetN pb ps sl ss z n v : ℂ) := by
  rw [evalF_app_any newDefs (F + 2 * n + 4) c "posSet" "posSet" _ _ new_posSet_lookup]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.cons_append, List.nil_append, hN, hZ, hB, hS, hL, hT, hV, posXorParams]
  set c' : Ctx := { c with vars := [("n", (n : ℂ)), ("z", (z : ℂ)), ("posBase", (pb : ℂ)),
    ("posStride", (ps : ℂ)), ("segLen", (sl : ℂ)), ("segStride", (ss : ℂ)),
    ("v", (v : ℂ))] ++ c.vars }
  have vr : ∀ (s : String) (x : Nat), c'.lookupVar s = (x : ℂ) → ∀ fu,
      SExpr.evalF newDefs fu c' (.var s) = (x : ℂ) := fun s x h fu ↦ valN_var _ _ _ _ _ h
  rw [show F + 2 * n + 4 = (F + 2) + 2 * n + 2 by omega]
  show SExpr.evalF newDefs ((F + 2) + 2 * n + 2) c' posSetBody = _
  unfold posSetBody posSetN
  refine posXor_value pb ps sl ss z _ hsl n (F + 2) c' _ _ _ _ _ _ _ (vr _ _ rfl _) (vr _ _ rfl _)
    (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _) ?_
  rw [show F + 2 + 2 * n + 1 = (F + 2 * n) + 3 by omega]
  exact valN_xor _ _ _ _ _ _ _ (posGet_value (F + 2 * n) c' _ _ _ _ _ _ n z pb ps sl ss hsl
    (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _) (vr _ _ rfl _))
    (vr _ _ rfl _)

#verify_clean posSet_value
#verify_clean posXor_value

end FormalRV.Audit.GidneyEkera2021.FullState
