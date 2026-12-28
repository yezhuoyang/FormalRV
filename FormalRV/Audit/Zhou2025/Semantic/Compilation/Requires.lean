import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwReqExact

/-!
# Zhou's top `requires`, the clauses the compilation reads

The parameter point (Table II and the Ekerå–Håstad lengths), the record layout of the windows and
the readout, and the register layout, read off the parsed `requires` of `zhou2025` clause by
clause with GE2021's define values (`pieceCount`, `regWidth`, `outWidth`, `zoneStride`,
`measLookupAdd`, `ceilDiv`): the table must match the shared one (`zhou_resource_definitions`).
`zh_src_req_of_requires` reads the rest for the source proof: the arithmetic and inverse
clauses, the coset floor `J0` of the padding guard (`zhJ0`), the Ekerå–Håstad parameters, the
period guard, the factorisation, and the two table clauses, with GE2021's clause decoders.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs measLookupAdd_value)
open FormalRV.Audit.SharedGadgets.ResourceProof (measLookupAddN)
open FormalRV.Audit.SharedGadgets.WordContract (ceilDiv_value pieceCount_value slotWidth_value)
open FormalRV.Audit.GidneyEkera2021.FullState (new_ceilDiv_lookup new_pieceCount_lookup
  new_regWidth_lookup new_outWidth_lookup)
open FormalRV.Audit.Zhou2025.Semantic (zhDefs zhTop zhou_resource_definitions)

/-- The number of runway pieces at the point, `⌈bits / gSep⌉`. -/
abbrev zhP (v : String → Nat) : Nat := (v "bits" + v "gSep" - 1) / v "gSep"

/-- **The clauses of Zhou's top `requires` the compilation reads.** -/
structure ZhReq (v : String → Nat) : Prop where
  bits : v "bits" = 2048
  wExp : v "wExp" = 3
  wMul : v "wMul" = 4
  gSep : v "gSep" = 96
  cm : v "cm" = 43
  piece : v "pieceLen" = v "gSep" + v "cm"
  W : v "W" = v "bits"
  ehM : v "ehM" = 1023
  ehL : v "ehL" = 1003
  nA : v "nA" = v "ehL" + v "ehM"
  nM : v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp"
  wr : v "windowRecords" = 2 * v "numWinMul" * measLookupAddN (v "wExp" + v "wMul") (v "W")
  rb : v "readBase" = v "numMults" * v "windowRecords"
  recS : v "recSlots" = v "readBase" + v "nA" + v "ehL"
  pw : v "pBase" + zhP v * (v "pieceLen" + 1) ≤ v "wBase"
  wo : v "wBase" + zhP v * (v "pieceLen" + 1) ≤ v "outBase"
  oz : v "outBase" + zhP v * (v "pieceLen" + 1) ≤ v "addrZone"
  zx : v "addrZone" + (2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
    2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)) ≤ v "expWire"
  xc : v "expWire" + v "wExp" ≤ v "ctrl"
  oa : v "outBase" + v "bits" + v "cm" ≤ v "addBase"
  ac : v "addBase" + v "bits" + v "cm" + 1 ≤ v "ctrl"
  fitR : v "ctrl" + 1 + v "recSlots" ≤ v "dim"

/-- **The compilation's clauses, read from Zhou's parsed `requires`.** -/
theorem zh_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires) : ZhReq v := by
  have h := hreq
  rw [zhou_resource_definitions] at h
  unfold zhTop at h
  simp only [SProp'.holds] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := h
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have bits := eq_of_holds _ _ _ _ _ _ _ (x _ "bits") (evalF_lit_any _ _ _ _) h1
  have wE := eq_of_holds _ _ _ _ _ _ _ (x _ "wExp") (evalF_lit_any _ _ _ _) h2
  have wM := eq_of_holds _ _ _ _ _ _ _ (x _ "wMul") (evalF_lit_any _ _ _ _) h3
  have gS := eq_of_holds _ _ _ _ _ _ _ (x _ "gSep") (evalF_lit_any _ _ _ _) h4
  have cm := eq_of_holds _ _ _ _ _ _ _ (x _ "cm") (evalF_lit_any _ _ _ _) h5
  have hG : 0 < v "gSep" := by omega
  have piece := eq_of_holds _ _ _ _ _ _ _ (x _ "pieceLen")
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "gSep") (x _ "cm")) h6
  have W := eq_of_holds _ _ _ _ _ _ _ (x _ "W") (x _ "bits") h7
  have ehM := eq_of_holds _ _ _ _ _ _ _ (x _ "ehM") (evalF_lit_any _ _ _ _) h9
  have ehL := eq_of_holds _ _ _ _ _ _ _ (x _ "ehL") (evalF_lit_any _ _ _ _) h10
  have nA := eq_of_holds _ _ _ _ _ _ _ (x _ "nA")
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) h11
  have nM := eq_of_holds _ _ _ _ _ _ _ (x _ "numMults")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") (by omega)) h12
  have hmla : SExpr.evalF geDefs (F + 6) c
      (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"]) =
      ((measLookupAddN (v "wExp" + v "wMul") (v "W") : Nat) : ℂ) :=
    measLookupAdd_value (F + 2) c _ _ _ _
      (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (x f "wExp") (x f "wMul")) (fun f ↦ x f "W")
  have wr := eq_of_holds _ _ _ _ _ _ _ (x _ "windowRecords")
    (evalF_mul_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "numWinMul")) hmla) h16
  have rb := eq_of_holds _ _ _ _ _ _ _ (x _ "readBase")
    (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "windowRecords")) h17
  have recS := eq_of_holds _ _ _ _ _ _ _ (x _ "recSlots")
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "readBase") (x _ "nA"))
    (x _ "ehL")) h18
  have hrw := slotWidth_value geDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have how := slotWidth_value geDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have hzs : SExpr.evalF geDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
        2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) : Nat) : ℂ) :=
    HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _ (x _ "wExp") (x _ "wMul")
  have pw := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "pBase") hrw)
    (x _ "wBase") l1
  have wo := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "wBase") hrw)
    (x _ "outBase") l2
  have oz := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") how)
    (x _ "addrZone") l3
  have zx := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "addrZone") hzs)
    (x _ "expWire") l4
  have xc := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp"))
    (x _ "ctrl") l5
  have oa := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") (x _ "bits")) (x _ "cm")) (x _ "addBase") l6
  have ac := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "addBase") (x _ "bits")) (x _ "cm")) (evalF_lit_any _ _ _ _))
    (x _ "ctrl") l7
  have fitR := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "ctrl") (evalF_lit_any _ _ _ _)) (x _ "recSlots"))
    (x _ "dim") l8
  exact ⟨bits, wE, wM, gS, cm, piece, W, ehM, ehL, nA, nM, wr, rb, recS, pw, wo, oz, zx, xc, oa, ac,
    fitR⟩

#verify_clean zh_req_of_requires
/-! ## The source proof's clauses -/

/-- The coset floor of the padding guard, `⌈2^((P − 1)·gSep + cm + 1) / N⌉`. -/
abbrev zhJ0 (v : String → Nat) : Nat :=
  (2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1) + v "N" - 1) / v "N"

/-- **Zhou's top `requires`, decoded for the source proof.** -/
structure ZhSrcReq (v : String → Nat) (T tb : Nat → Nat) : Prop extends ZhReq v where
  ts : v "tSize" = 2 ^ (v "wExp" + v "wMul")
  numWin : v "numWin" = v "numMults"
  nWc : v "numWinMul" = (Shared.Runway.vwWidthN (zhP v) (v "gSep") (v "pieceLen") + v "wMul" - 1) /
    v "wMul"
  budget : 4 ^ (v "ehB" + 1) * (2 * v "numMults" * (zhP v * v "numWinMul" + zhJ0 v + 1)) ≤
    2 ^ v "cm"
  odd : v "N" % 2 = 1
  Nbits : v "N" < 2 ^ v "bits"
  inv : v "N" * v "Ninv" % 2 ^ (v "bits" + v "cm") = 1
  Ninv : v "Ninv" < 2 ^ (v "bits" + v "cm")
  g1 : 1 < v "g"
  gN : v "g" < v "N"
  ginv : v "g" * v "gInv" % v "N" = 1 % v "N"
  ehL1 : 1 ≤ v "ehL"
  ehM2 : 2 ≤ v "ehM"
  ehD : v "ehD" < 2 ^ v "ehM"
  nA5 : 5 ≤ v "nA"
  ehA : 0 < v "ehA"
  ehR0 : 0 < v "ehR0"
  ehR0M : v "ehR0" ≤ 2 ^ v "ehM"
  guard : ∀ t, t < 2 ^ v "nA" + v "ehD" * (2 ^ v "ehL" - 1) → t = 0 ∨ v "g" ^ t % v "N" ≠ 1
  factors : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ v "N" = p * q ∧
    2 * (v "ehD" + 2 ^ v "ehM" + 1) = p + q
  table : ∀ m, m < v "numMults" → ∀ pass, pass < 2 → ∀ k, k < v "numWinMul" →
    ∀ a, a < v "tSize" → T (((2 * m + pass) * v "numWinMul" + k) * v "tSize" + a) =
      Runway.tableRwN (zhP v) (v "N") (v "g") (v "gInv") (v "wExp") (v "wMul") (v "gSep")
        (v "pieceLen") (v "nA") (v "nA" + v "ehL") m pass k a
  phase : ∀ b, b < 2 * v "numMults" * v "numWinMul" → ∀ i, i < v "W" →
    ∀ lo, lo < 2 ^ ((v "wExp" + v "wMul") / 2) →
      tb ((b * v "tSize") * (v "W" * 2 ^ ((v "wExp" + v "wMul") / 2)) +
        i * 2 ^ ((v "wExp" + v "wMul") / 2) + lo) =
        HoarePhaseTablePacking.phaseWordN ((v "wExp" + v "wMul") / 2)
          ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)
          (fun a ↦ bitN (T (b * v "tSize" + a)) i) lo

/-- **Every clause of Zhou's top `requires` the source proof reads.** -/
theorem zh_src_req_of_requires (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires) : ZhSrcReq v T tb := by
  have R := zh_req_of_requires F c v hv hreq
  have h := hreq
  rw [zhou_resource_definitions] at h
  unfold zhTop at h
  simp only [SProp'.holds] at h
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, h13, h14, h15, -, -, -, -, -, -, -, -, -, -, -,
    r1, r2, r3, r4, r5, r6, -, -, r9, r10, r11, r12, r13, r14, r15, r16, r17,
    f1, f2, f3, f4, f5, f6, f7, t1, t2⟩ := h
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have hG : 0 < v "gSep" := by rw [R.gSep]; norm_num
  have hb : 0 < v "bits" := by rw [R.bits]; norm_num
  have wE : 0 < v "wExp" := by rw [R.wExp]; norm_num
  have wM : 0 < v "wMul" := by rw [R.wMul]; norm_num
  have ts := eq_of_holds _ _ _ _ _ _ _ (x _ "tSize")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) h8
  have numWin := eq_of_holds _ _ _ _ _ _ _ (x _ "numWin") (x _ "numMults") h13
  have nWc := eq_of_holds _ _ _ _ _ _ _ (x _ "numWinMul")
    (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ _ (v "wMul")
      (Runway.vwWidth_value (F + 1) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") hb hG
        (x _ "bits") (x _ "gSep") (x _ "pieceLen")) (x _ "wMul") wM) h14
  have odd := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide))
    (evalF_lit_any _ _ _ _) r1
  have Nbits := lt_of_holds _ _ _ _ _ _ _ (x _ "N")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits")) r2
  have hpow2 := valN_pow geDefs (F + 6) c _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm"))
  have inv := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (x _ "Ninv")) hpow2
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) r3
  have Ninv := lt_of_holds _ _ _ _ _ _ _ (x _ "Ninv") hpow2 r4
  have g1 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") r5
  have gN := lt_of_holds _ _ _ _ _ _ _ (x _ "g") (x _ "N") r6
  have ginv' := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N")
      (by omega)) (evalF_lit_any _ _ _ _) r9
  have ginv : v "g" * v "gInv" % v "N" = 1 % v "N" := by
    rw [ginv', Nat.mod_eq_of_lt (by omega)]
  have ehL1 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") r10
  have ehM2 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehM") r11
  have ehD := lt_of_holds _ _ _ _ _ _ _ (x _ "ehD")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM")) r12
  have nA5 := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") r13
  have ehA := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehA") r14
  have ehR0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehR0") r15
  have ehR0M := le_of_holds _ _ _ _ _ _ _ (x _ "ehR0")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM")) r16
  have guard := HoareSuccessRequires.period_guard_of_clause geDefs (F + 6) c (v "nA") (v "ehD")
    (v "ehL") (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) r17
  have hfields : SProp'.holds FullState.newDefs (F + 4 + 2) c Runway.factorFieldsO :=
    ⟨f1, f2, f3, f4, f5, f6, f7, trivial⟩
  have factors := Runway.factorization_of_fieldsO (F + 4) (v "ehD") (v "ehM") (v "N") c
    (hv _) (hv _) (hv _) hfields
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      _ _ (v "ehD") (v "ehM") (v "N") factors.1
    factors.2.1 factors.2.2.2.1 odd factors.2.2.2.2
  have hnA := R.nA
  have hL := R.ehL
  have hM := R.ehM
  have table := Runway.table_of_clause F c v hv T hT (by omega) hb hG (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN) t1
  have phase := Runway.phase_of_clause (F + 1) (v "wExp") (v "wMul") (v "W") (v "numMults")
    (v "numWinMul") (v "tSize") c T tb (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) hT hB t2
  -- the padding guard, its coset floor read through `ceilDiv`
  have hpc := pieceCount_value geDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 4) c _ _
    (v "bits") (v "gSep") (x _ "bits") (x _ "gSep") hG
  have hpc4 := pieceCount_value geDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 3) c _ _
    (v "bits") (v "gSep") (x _ "bits") (x _ "gSep") hG
  have hp1 : 1 ≤ zhP v := Nat.div_pos (by omega) hG
  have hN0 : 0 < v "N" := by omega
  have hJ := ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _
    (2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1)) (v "N")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpc4 (evalF_lit_any _ _ _ _) hp1)
      (x _ "gSep")) (x _ "cm")) (evalF_lit_any _ _ _ _))) (x _ "N") hN0
  have budget := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (evalF_lit_any _ _ _ _)))
      (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults"))
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hpc
        (x _ "numWinMul")) hJ) (evalF_lit_any _ _ _ _))))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "cm")) h15
  exact { R with
    ts := ts, numWin := numWin, nWc := nWc, budget := budget, odd := odd
    Nbits := Nbits, inv := inv, Ninv := Ninv, g1 := g1, gN := gN, ginv := ginv, ehL1 := ehL1
    ehM2 := ehM2, ehD := ehD, nA5 := nA5, ehA := ehA, ehR0 := ehR0, ehR0M := ehR0M
    guard := guard, factors := ⟨_, _, factors⟩
    table := fun m hm pass hp k hk a ha ↦ table m pass k a hm hp hk ha, phase := phase }

#verify_clean zh_src_req_of_requires

/-- **The decoded clauses are the parsed `requires`**: the converse of
`zh_src_req_of_requires`, with the two inverse bounds the decoding does not read back. -/
theorem zh_requires_of_req (F : Nat) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (R : ZhSrcReq v T tb) (gi0 : 0 < v "gInv") (giN : v "gInv" < v "N") :
    SProp'.holds zhDefs (F + 6) c zhTop.requires := by
  have R0 := R.toZhReq
  have x (fu : Nat) (s : String) := valN_var geDefs fu c s (v s) (hv s)
  have hG : 0 < v "gSep" := by rw [R0.gSep]; norm_num
  have hb : 0 < v "bits" := by rw [R0.bits]; norm_num
  have wE : 0 < v "wExp" := by rw [R0.wExp]; norm_num
  have wM : 0 < v "wMul" := by rw [R0.wMul]; norm_num
  have hN1 : 1 < v "N" := by have := R.g1; have := R.gN; omega
  have hpc := pieceCount_value geDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 4) c _ _
    (v "bits") (v "gSep") (x _ "bits") (x _ "gSep") hG
  have hpc4 := pieceCount_value geDefs new_pieceCount_lookup new_ceilDiv_lookup (F + 3) c _ _
    (v "bits") (v "gSep") (x _ "bits") (x _ "gSep") hG
  have hp1 : 1 ≤ zhP v := Nat.div_pos (by omega) hG
  have hJ := ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _
    (2 ^ ((zhP v - 1) * v "gSep" + v "cm" + 1)) (v "N")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpc4 (evalF_lit_any _ _ _ _) hp1)
      (x _ "gSep")) (x _ "cm")) (evalF_lit_any _ _ _ _))) (x _ "N") (by omega)
  have hpow2 := valN_pow geDefs (F + 6) c _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm"))
  have hmla : SExpr.evalF geDefs (F + 6) c
      (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"]) =
      ((measLookupAddN (v "wExp" + v "wMul") (v "W") : Nat) : ℂ) :=
    measLookupAdd_value (F + 2) c _ _ _ _
      (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (x f "wExp") (x f "wMul")) (fun f ↦ x f "W")
  have hrw := slotWidth_value geDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have how := slotWidth_value geDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 3) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") (x _ "bits")
    (x _ "gSep") (x _ "pieceLen") hG
  have hzs : SExpr.evalF geDefs (F + 6) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      ((2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2) +
        2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2) : Nat) : ℂ) :=
    HoareSourceLayoutValue.zone_stride_value (F + 3) _ _ c _ _ (x _ "wExp") (x _ "wMul")
  obtain ⟨fp, fq, fpp, fqq, -, fN, fs⟩ := R.factors
  obtain ⟨-, -, -, -, hoffN⟩ := FormalRV.Shor.EkeraHastad.OffsetReduction.offset_of_factor_sum
      fp fq (v "ehD") (v "ehM") (v "N") fpp fqq fN
    R.odd fs
  have hnA := R0.nA
  have hL := R0.ehL
  have hM := R0.ehM
  have table := Runway.clause_of_table F c v hv T hT (by omega) hb hG (by omega)
    (by rw [show 2 * v "nA" - (v "nA" + v "ehL") = v "ehM" by omega]; exact hoffN) R.table
  have phase := Runway.clause_of_phase (F + 1) (v "wExp") (v "wMul") (v "W") (v "numMults")
    (v "numWinMul") (v "tSize") c T tb (hv _) (hv _) (hv _) (hv _) (hv _) (hv _) hT hB R.phase
  have guard := Runway.clause_of_period_guard geDefs (F + 6) c (v "nA") (v "ehD") (v "ehL")
    (v "g") (v "N") (hv _) (hv _) (hv _) (hv _) (hv _) (by omega) R.guard
  have hfields := Runway.fields_of_factorizationO (F + 4) (v "ehD") (v "ehM") (v "N") c (hv _)
    (hv _) (hv _) R.factors
  simp only [FormalRV.Audit.SharedGadgets.Runway.factorFieldsO, List.foldr, SProp'.holds] at hfields
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := hfields
  rw [zhou_resource_definitions]
  unfold zhTop
  simp only [SProp'.holds]
  exact ⟨holds_eq _ _ _ _ _ _ _ (x _ "bits") (evalF_lit_any _ _ _ _) R0.bits,
    holds_eq _ _ _ _ _ _ _ (x _ "wExp") (evalF_lit_any _ _ _ _) R0.wExp,
    holds_eq _ _ _ _ _ _ _ (x _ "wMul") (evalF_lit_any _ _ _ _) R0.wMul,
    holds_eq _ _ _ _ _ _ _ (x _ "gSep") (evalF_lit_any _ _ _ _) R0.gSep,
    holds_eq _ _ _ _ _ _ _ (x _ "cm") (evalF_lit_any _ _ _ _) R0.cm,
    holds_eq _ _ _ _ _ _ _ (x _ "pieceLen") (evalF_add_nat _ _ _ _ _ _ _ (x _ "gSep") (x _ "cm"))
      R0.piece,
    holds_eq _ _ _ _ _ _ _ (x _ "W") (x _ "bits") R0.W,
    holds_eq _ _ _ _ _ _ _ (x _ "tSize") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) R.ts,
    holds_eq _ _ _ _ _ _ _ (x _ "ehM") (evalF_lit_any _ _ _ _) R0.ehM,
    holds_eq _ _ _ _ _ _ _ (x _ "ehL") (evalF_lit_any _ _ _ _) R0.ehL,
    holds_eq _ _ _ _ _ _ _ (x _ "nA") (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehL") (x _ "ehM")) R0.nA,
    holds_eq _ _ _ _ _ _ _ (x _ "numMults")
      (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ (v "nA" + v "ehL") (v "wExp")
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "nA") (x _ "ehL")) (x _ "wExp") wE) R0.nM,
    holds_eq _ _ _ _ _ _ _ (x _ "numWin") (x _ "numMults") R.numWin,
    holds_eq _ _ _ _ _ _ _ (x _ "numWinMul")
      (ceilDiv_value geDefs new_ceilDiv_lookup (F + 5) c _ _ _ (v "wMul")
        (Runway.vwWidth_value (F + 1) c _ _ _ (v "bits") (v "gSep") (v "pieceLen") hb hG
          (x _ "bits") (x _ "gSep") (x _ "pieceLen")) (x _ "wMul") wM) R.nWc,
    holds_le _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 4 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ _ _ (x _ "ehB") (evalF_lit_any _ _ _ _)))
        (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "numMults"))
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hpc
          (x _ "numWinMul")) hJ) (evalF_lit_any _ _ _ _))))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "cm")) R.budget,
    holds_eq _ _ _ _ _ _ _ (x _ "windowRecords")
      (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x _ "numWinMul")) hmla)
      R0.wr,
    holds_eq _ _ _ _ _ _ _ (x _ "readBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "numMults") (x _ "windowRecords")) R0.rb,
    holds_eq _ _ _ _ _ _ _ (x _ "recSlots")
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "readBase") (x _ "nA"))
      (x _ "ehL")) R0.recS,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "pBase") hrw) (x _ "wBase") R0.pw,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "wBase") hrw) (x _ "outBase") R0.wo,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") how) (x _ "addrZone") R0.oz,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "addrZone") hzs) (x _ "expWire") R0.zx,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (x _ "expWire") (x _ "wExp")) (x _ "ctrl")
      R0.xc,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "outBase") (x _ "bits")) (x _ "cm")) (x _ "addBase") R0.oa,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "addBase") (x _ "bits")) (x _ "cm"))
      (evalF_lit_any _ _ _ _)) (x _ "ctrl") R0.ac,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "ctrl") (evalF_lit_any _ _ _ _)) (x _ "recSlots"))
      (x _ "dim") R0.fitR,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide))
      (evalF_lit_any _ _ _ _) R.odd,
    holds_lt _ _ _ _ _ _ _ (x _ "N") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits"))
      R.Nbits,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (x _ "Ninv")) hpow2 (Nat.two_pow_pos _))
      (evalF_lit_any _ _ _ _) R.inv,
    holds_lt _ _ _ _ _ _ _ (x _ "Ninv") hpow2 R.Ninv,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") R.g1,
    holds_lt _ _ _ _ _ _ _ (x _ "g") (x _ "N") R.gN,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "gInv") gi0,
    holds_lt _ _ _ _ _ _ _ (x _ "gInv") (x _ "N") giN,
    holds_eq _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N") (by omega))
      (evalF_lit_any _ _ _ _) (by rw [R.ginv, Nat.mod_eq_of_lt hN1]),
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") R.ehL1,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehM") R.ehM2,
    holds_lt _ _ _ _ _ _ _ (x _ "ehD") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM"))
      R.ehD,
    holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") R.nA5,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehA") R.ehA,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehR0") R.ehR0,
    holds_le _ _ _ _ _ _ _ (x _ "ehR0") (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "ehM"))
      R.ehR0M,
    guard, f1, f2, f3, f4, f5, f6, f7, table, phase⟩

#verify_clean zh_requires_of_req

end FormalRV.Audit.Zhou2025.Compilation
