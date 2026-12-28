import FormalRV.Audit.Beverland2022.Semantic.ModExp.LoadedMultiplication
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow

/-!
# Readout allocation in the authored Beverland source

The parsed top-level requirements put the five recycled quantum wires below `ctrl`
and the readout records after every arithmetic record band. These are address facts;
zero initialization and preservation by the intervening arithmetic remain channel
invariants, not consequences of an address inequality. `dim` includes both quantum
and record wires. The canonical main call uses `cb = ctrl + 1` at zero quantum
offset; a nonzero offset still requires the stated physical-origin separation.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.SharedGadgets.FullState
  FormalRV.Audit.SharedGadgets.WordContract FormalRV.Audit.Shared.Runway
  FormalRV.Audit.SharedGadgets.Runway

private def readoutFields : SProp' :=
  ([.cmp .eq (.var "wExp") (.lit 5),
    .cmp .le (.add (.var "expWire") (.var "wExp")) (.var "ctrl"),
    .cmp .eq (.var "readBase") (.mul (.var "numMults") (.var "windowRecords")),
    .cmp .le (.add (.add (.var "readBase") (.var "nA")) (.var "ehL"))
      (.var "recSlots")] : List SProp').foldr .and .tt

/-- The allocation inequalities are extracted from the actual parsed source guard. -/
theorem beverland_readout_layout (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires) :
    v "expWire" + 5 ≤ v "ctrl" ∧
      v "readBase" = v "numMults" * v "windowRecords" ∧
      v "readBase" + v "nA" + v "ehL" ≤ v "recSlots" := by
  have hf : SProp'.holds bvDefs F c readoutFields := by
    unfold bvTopArithmetic at hreq
    simp only [readoutFields, List.foldr, SProp'.holds] at hreq ⊢
    tauto
  simp only [readoutFields, List.foldr, SProp'.holds, CmpOp.rel,
    evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any, hv,
    ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hf
  norm_cast at hf
  omega

/-- Every visited source cell fits its declared quantum and record allocation.
`cb` is the rebased physical record origin, above the quantum allocation. -/
theorem beverland_readout_cell_bounds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires)
    (off cb dim m i : Nat)
    (hi : i < min 5 (v "nA" + v "ehL" - m * 5))
    (hsep : off + v "ctrl" + 1 ≤ cb)
    (hdim : cb + v "recSlots" ≤ dim) :
    off + v "expWire" + i < dim ∧
      cb + v "readBase" + m * 5 + i < dim ∧
      (∀ t, off + v "expWire" + i ≠ cb + v "readBase" + t) := by
  obtain ⟨hq, _, hr⟩ := beverland_readout_layout F c v hv hreq
  have hi5 := lt_of_lt_of_le hi (min_le_left _ _)
  have hil := lt_of_lt_of_le hi (min_le_right _ _)
  constructor
  · omega
  constructor
  · omega
  · intro t
    omega

/-- Arithmetic outcomes from every multiplication lie before all readout outcomes. -/
theorem beverland_arithmetic_record_before_readout (F : Nat) (c : Ctx)
    (v : String → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires)
    (cb m t j : Nat) (hm : m < v "numMults") (ht : t < v "windowRecords") :
    cb + m * v "windowRecords" + t < cb + v "readBase" + j := by
  obtain ⟨_, hb, _⟩ := beverland_readout_layout F c v hv hreq
  have h := Nat.mul_le_mul_right (v "windowRecords") (show m + 1 ≤ v "numMults" by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-- The source never writes two visited cells to the same readout record. -/
theorem beverland_readout_record_injective (R m₁ i₁ m₂ i₂ : Nat)
    (hi₁ : i₁ < 5) (hi₂ : i₂ < 5)
    (he : R + m₁ * 5 + i₁ = R + m₂ * 5 + i₂) :
    m₁ = m₂ ∧ i₁ = i₂ := by
  omega

#verify_clean beverland_readout_layout
#verify_clean beverland_readout_cell_bounds
#verify_clean beverland_arithmetic_record_before_readout
#verify_clean beverland_readout_record_injective

private def windowRecordExpr : SExpr :=
  let w := SExpr.add (.var "wExp") (.var "wMul")
  let lo := SExpr.app "halfLo" [w]
  let hi := SExpr.app "halfHi" [w]
  .mul (.mul (.lit 2) (.var "numWinMul"))
    (.add (.add (.add (.sub (.pow (.lit 2) w) (.lit 1)) (.var "W"))
      (.sub (.sub (.pow (.lit 2) lo) lo) (.lit 1)))
      (.sub (.sub (.pow (.lit 2) hi) hi) (.lit 1)))

/-- The authored per-multiplication allocation is exactly the record span consumed by
the reused coherent arithmetic contract. -/
theorem beverland_window_record_span (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs (F + 2) c bvTopArithmetic.requires) :
    v "windowRecords" = 2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W") := by
  have hw : SProp'.holds bvDefs (F + 2) c
      (.and (.cmp .eq (.var "wExp") (.lit 5)) (.cmp .eq (.var "wMul") (.lit 5))) := by
    unfold bvTopArithmetic at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any, hv, toI_natCast] at hw
  norm_cast at hw
  obtain ⟨hwe, hwm⟩ := hw
  have hs (f : Nat) : SExpr.evalF bvDefs f c (.add (.var "wExp") (.var "wMul")) =
      ((10 : Nat) : ℂ) := by
    simp only [evalF_add_any, evalF_var_any, hv, hwe, hwm]
    norm_num
  have hlo := FormalRV.Audit.GidneyEkera2021.ResourceProof.halfLo_value (F + 1) c
    (.add (.var "wExp") (.var "wMul")) 10 (hs (F + 1))
  have hhi := FormalRV.Audit.GidneyEkera2021.ResourceProof.halfHi_value (F + 1) c
    (.add (.var "wExp") (.var "wMul")) 10 (hs (F + 1))
  change SExpr.evalF bvDefs (F + 2) c
    (.app "halfLo" [.add (.var "wExp") (.var "wMul")]) = ((5 : Nat) : ℂ) at hlo
  change SExpr.evalF bvDefs (F + 2) c
    (.app "halfHi" [.add (.var "wExp") (.var "wMul")]) = ((5 : Nat) : ℂ) at hhi
  have hvR : SExpr.evalF bvDefs (F + 2) c windowRecordExpr =
      ((2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W") : Nat) : ℂ) := by
    simp only [windowRecordExpr, evalF_mul_any, evalF_add_any, evalF_sub_any,
      evalF_pow_any, evalF_lit_any]
    rw [hlo, hhi]
    norm_num [evalF_var_any, hv, hwe, hwm, toI, laM, pprM,
      Nat.cast_add, Nat.cast_mul]; ring_nf; simp
  have hr : SProp'.holds bvDefs (F + 2) c
      (.cmp .eq (.var "windowRecords") windowRecordExpr) := by
    unfold bvTopArithmetic at hreq
    simp only [windowRecordExpr, SProp'.holds] at hreq ⊢
    tauto
  exact eq_of_holds bvDefs (F + 2) c _ _ _ _
    (valN_var _ _ _ _ _ (hv "windowRecords")) hvR hr

/-- The source places the actual arithmetic contract's full record span before readout. -/
theorem beverland_multiplication_readout_separation (F : Nat) (c : Ctx)
    (v : String → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs (F + 2) c bvTopArithmetic.requires)
    (cb m : Nat) (hm : m < v "numMults") :
    cb + m * v "windowRecords" +
      2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W") ≤
        cb + v "readBase" := by
  have hs := beverland_window_record_span F c v hv hreq
  obtain ⟨_, hr, _⟩ := beverland_readout_layout (F + 2) c v hv hreq
  have hmul := Nat.mul_le_mul_right (v "windowRecords")
    (show m + 1 ≤ v "numMults" by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega


#verify_clean beverland_window_record_span
#verify_clean beverland_multiplication_readout_separation

private def multiplicationFields : SProp' :=
  ([.cmp .eq (.var "bits") (.lit 2048),
    .cmp .eq (.var "wExp") (.lit 5),
    .cmp .eq (.var "wMul") (.lit 5),
    .cmp .lt (.lit 0) (.var "cm"),
    .cmp .lt (.var "cm") (.var "bits"),
    .cmp .eq (.var "W") (.var "bits"),
    .cmp .eq (.var "gSep") (.var "bits"),
    .cmp .eq (.var "pieceLen") (.add (.var "bits") (.var "cm")),
    .cmp .le (.add (.add (.add (.var "pBase") (.var "bits")) (.var "cm")) (.lit 1))
      (.var "wBase"),
    .cmp .le (.add (.add (.add (.var "wBase") (.var "bits")) (.var "cm")) (.lit 1))
      (.var "outBase"),
    .cmp .le (.add (.add (.var "outBase") (.var "bits")) (.var "cm"))
      (.var "addBase"),
    .cmp .le (.add (.add (.add (.var "addBase") (.var "bits")) (.var "cm")) (.lit 1))
      (.var "addrZone")] : List SProp').foldr .and .tt

/-- Every multiplication in the actual recycled source meets the shared arithmetic
geometry, including the record span derived from the actual source expression. -/
theorem beverland_multiplication_geometry (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires)
    (m : Nat) (hm : m < v "numMults") :
    RMGeom (v "ctrl" + 1 + v "recSlots") (v "W") (v "bits") (v "gSep")
      (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
      (v "expWire") 0 (v "numWinMul") (v "wExp") (v "wMul") (v "ctrl")
      (v "ctrl" + 1 + m * v "windowRecords") := by
  have hspan := beverland_window_record_span (F + 6) c v hv hreq
  have hf : SProp'.holds bvDefs (F + 8) c multiplicationFields := by
    unfold bvTopArithmetic at hreq
    simp only [multiplicationFields, List.foldr, SProp'.holds] at hreq ⊢
    tauto
  simp only [multiplicationFields, List.foldr, SProp'.holds, CmpOp.rel,
    evalF_add_any, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_add, toI_natCast] at hf
  norm_cast at hf
  obtain ⟨hb, hwe, hwm, hcm, hcmb, hW, hg, hL, hpw, hwo, hoa, haz, _⟩ := hf
  obtain ⟨hec, hr, hrec⟩ := beverland_readout_layout (F + 8) c v hv hreq
  have hmul := Nat.mul_le_mul_right (v "windowRecords")
    (show m + 1 ≤ v "numMults" by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hP : (v "bits" + v "gSep" - 1) / v "gSep" = 1 := by
    rw [hg, hb]
  have hz : SProp'.holds bvDefs (F + 8) c
      (.cmp .le (.add (.var "addrZone")
        (.app "zoneStride" [.var "wExp", .var "wMul"])) (.var "expWire")) := by
    unfold bvTopArithmetic at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  have hn : SProp'.holds bvDefs (F + 8) c
      (.cmp .eq (.var "numWinMul")
        (.app "ceilDiv" [.add (.var "bits") (.var "cm"), .var "wMul"])) := by
    unfold bvTopArithmetic at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  rw [beverland_arithmetic_definitions] at hz hn
  have vz := zs_value (F + 5) c (.var "wExp") (.var "wMul") (v "wExp") (v "wMul")
    (valN_var _ _ _ _ _ (hv "wExp")) (valN_var _ _ _ _ _ (hv "wMul"))
  have hze := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "addrZone")) vz)
    (valN_var _ _ _ _ _ (hv "expWire")) hz
  have vn := ceilDiv_value newDefs new_ceilDiv_lookup (F + 7) c
    (.add (.var "bits") (.var "cm")) (.var "wMul")
    (v "bits" + v "cm") (v "wMul")
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "bits"))
      (valN_var _ _ _ _ _ (hv "cm")))
    (valN_var _ _ _ _ _ (hv "wMul")) (by omega)
  have hnW := eq_of_holds _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "numWinMul")) vn hn
  constructor
  · rw [hnW, hb, hwm]
    omega
  · omega
  · omega
  · simpa only [hP, vwWidthN, Nat.sub_self, Nat.zero_mul, Nat.zero_add, hL] using hnW
  · simpa only [hP, Nat.one_mul, hL, Nat.add_assoc] using hpw
  · simpa only [hP, Nat.one_mul, hL, Nat.add_assoc] using hwo
  · simp only [hP, Nat.one_mul, hL]
    omega
  · exact hze
  · simpa only [Nat.zero_add, Nat.one_mul, hwe] using hec
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [hP, Nat.mul_one]
    omega

#verify_clean beverland_multiplication_geometry

/-- **The multiplication's layout clauses of the parsed requirements, as numbers**: the point's
fixed widths and window sizes, the coset padding's range, the derived widths, and the register
bases' separations. -/
theorem beverland_multiplication_fields (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires) :
    v "bits" = 2048 ∧ v "wExp" = 5 ∧ v "wMul" = 5 ∧ 0 < v "cm" ∧ v "cm" < v "bits" ∧
      v "W" = v "bits" ∧ v "gSep" = v "bits" ∧ v "pieceLen" = v "bits" + v "cm" ∧
      v "pBase" + v "bits" + v "cm" + 1 ≤ v "wBase" ∧
      v "wBase" + v "bits" + v "cm" + 1 ≤ v "outBase" ∧
      v "outBase" + v "bits" + v "cm" ≤ v "addBase" ∧
      v "addBase" + v "bits" + v "cm" + 1 ≤ v "addrZone" := by
  have hf : SProp'.holds bvDefs F c multiplicationFields := by
    unfold bvTopArithmetic at hreq
    simp only [multiplicationFields, List.foldr, SProp'.holds] at hreq ⊢
    tauto
  simp only [multiplicationFields, List.foldr, SProp'.holds, CmpOp.rel,
    evalF_add_any, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_add, toI_natCast] at hf
  norm_cast at hf
  obtain ⟨hb, hwe, hwm, hcm, hcmb, hW, hg, hL, hpw, hwo, hoa, haz, _⟩ := hf
  exact ⟨hb, hwe, hwm, hcm, hcmb, hW, hg, hL, hpw, hwo, hoa, haz⟩

#verify_clean beverland_multiplication_fields

open FormalRV.QParam.GateLang

/-- Bounds of the actual outer window loop after the three preparation statements. -/
def bvWindowLoopBounds : Option (GExpr × GExpr) := do
  let d ← bvGadgets.find? (fun d ↦ d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange "m" lo hi _))) => some (lo, hi)
  | _ => none

theorem beverland_window_loop_bounds :
    bvWindowLoopBounds = some (.lit 0, .var "numMults") := rfl

/-- The outer source loop uses precisely the number of five-bit windows required by
the two exponent registers, including a possible final partial window. -/
theorem beverland_window_count (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires) :
    v "numMults" = (v "nA" + v "ehL" + 4) / 5 := by
  have hw : SProp'.holds bvDefs (F + 8) c
      (.cmp .eq (.var "wExp") (.lit 5)) := by
    unfold bvTopArithmetic at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  have hn : SProp'.holds bvDefs (F + 8) c
      (.cmp .eq (.var "numMults")
        (.app "ceilDiv" [.add (.var "nA") (.var "ehL"), .var "wExp"])) := by
    unfold bvTopArithmetic at hreq
    simp only [SProp'.holds] at hreq ⊢
    tauto
  have hwe : v "wExp" = 5 := eq_of_holds _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hv "wExp")) (evalF_lit_any _ _ _ _) hw
  rw [beverland_arithmetic_definitions] at hn
  have vn := ceilDiv_value newDefs new_ceilDiv_lookup (F + 7) c
    (.add (.var "nA") (.var "ehL")) (.var "wExp")
    (v "nA" + v "ehL") (v "wExp")
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "nA"))
      (valN_var _ _ _ _ _ (hv "ehL")))
    (valN_var _ _ _ _ _ (hv "wExp")) (by omega)
  have hm := eq_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "numMults")) vn hn
  have hcalc : v "nA" + v "ehL" + 5 - 1 = v "nA" + v "ehL" + 4 := by omega
  simpa only [hwe, hcalc] using hm

/-- Flattening any prefix of the source's nested readout loops gives exactly the
corresponding chronological prefix of global bit indices. -/
theorem beverland_readout_prefix (total windows : Nat) :
    (List.range windows).flatMap (fun m ↦
      (List.range (min 5 (total - m * 5))).map (fun i ↦ m * 5 + i)) =
      List.range (min total (windows * 5)) := by
  induction windows with
  | zero => simp
  | succ windows ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    by_cases h : total ≤ windows * 5
    · have hz : total - windows * 5 = 0 := by omega
      have hnext : total ≤ (windows + 1) * 5 := by omega
      simp only [Nat.min_eq_left h, hz, Nat.min_zero, List.range_zero,
        List.map_nil, List.append_nil, Nat.min_eq_left hnext]
    · have hprefix : min total (windows * 5) = windows * 5 := by omega
      have hnext : min total ((windows + 1) * 5) =
          windows * 5 + min 5 (total - windows * 5) := by omega
      rw [hprefix, hnext, List.range_add]

/-- The actual source guard makes the readout visit every exponent bit once, in
ascending global order; no padding cell is measured in the last window. -/
theorem beverland_readout_schedule (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires) :
    (List.range (v "numMults")).flatMap (fun m ↦
      (List.range (min 5 (v "nA" + v "ehL" - m * 5))).map (fun i ↦ m * 5 + i)) =
      List.range (v "nA" + v "ehL") := by
  rw [beverland_readout_prefix, beverland_window_count F c v hv hreq]
  congr 1
  omega

/-- Every global bit has exactly one visited window/local-index pair in the
source loop. The witness is quotient and remainder by the physical width five. -/
theorem beverland_readout_visit (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires)
    (j : Nat) (hj : j < v "nA" + v "ehL") :
    j / 5 < v "numMults" ∧
      j % 5 < min 5 (v "nA" + v "ehL" - (j / 5) * 5) ∧
      (j / 5) * 5 + j % 5 = j ∧
      ∀ m i, i < min 5 (v "nA" + v "ehL" - m * 5) →
        m * 5 + i = j → m = j / 5 ∧ i = j % 5 := by
  rw [beverland_window_count F c v hv hreq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro m i hi he
  have hi5 := lt_of_lt_of_le hi (min_le_left _ _)
  omega

#verify_clean beverland_window_loop_bounds
#verify_clean beverland_window_count
#verify_clean beverland_readout_prefix
#verify_clean beverland_readout_schedule
#verify_clean beverland_readout_visit

end FormalRV.Audit.Beverland2022.Semantic
