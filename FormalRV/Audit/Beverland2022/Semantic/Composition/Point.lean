import FormalRV.Audit.Beverland2022.Semantic.Composition.Program
import FormalRV.Audit.Beverland2022.Semantic.Readout.Geometry

/-!
# Beverland 2022's source success, from its parsed `requires` and at the assumed point

`bv_source_success` leaves the point as hypotheses. Here they are read off the parsed `requires` of
`beverlandRecycled`, clause by clause, with the shared clause decoders (`BasisRail.eq_of_holds`,
`lt_of_holds`, `le_of_holds`, `valN_mod`, `valN_pow`) and the Beverland decoders already proved: the
register layout (`beverland_multiplication_fields`, `beverland_readout_layout`), the
multiplication's geometry (`beverland_multiplication_geometry`), the window count and record span,
the table identity and its word bounds (`beverland_table_entry`, `beverland_table_word_bound`) and
the phase tables (`beverland_unlookup_table`). `bv_point_fields` reads the arithmetic clauses: the
exponent lengths, the table size, `N` odd and below `2^bits`, the inverse `Ninv` and the generator's
inverse.

`bv_source_success_of_requires`: from the parsed `requires`, the parsed program's channel reads a
recoverable outcome with probability at least `1 − (√ehTail + √(2K/2^cm))²`. Its premises are what
the `requires` do not carry, all of them the paper instance's: the factorisation `N = p·q` with the
logarithm `d` (`2(d + 2^m + 1) = p + q`, `d < 2^m`), the period guard, the cutoffs `A`, `r₀`, and
`5 ≤ nA`; and the program's declared register, `dim = ctrl + 1 + recSlots`.

`bv_source_success_at_assumed`: at the assumed point (`Resource/Inputs/Assumed/Assumed.inputs`:
`cm = 44`, `nA = 2048`, `ehL = 1024`, cutoffs `2^1031`, `2^1017`), at least `0.9958`
(`bound_at_assumed`), the premises the factorisation of RSA-2048, its logarithm and the period
guard.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract (word)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open Matrix

/-- The arithmetic clauses of the parsed requirements the source proof reads. -/
def bvPointFields : SProp' :=
  ([.cmp .lt (.lit 0) (.var "nA"),
    .cmp .lt (.lit 0) (.var "ehL"),
    .cmp .le (.var "ehL") (.var "nA"),
    .cmp .eq (.var "tSize") (.pow (.lit 2) (.add (.var "wExp") (.var "wMul"))),
    .cmp .eq (.mod (.var "N") (.lit 2)) (.lit 1),
    .cmp .lt (.var "N") (.pow (.lit 2) (.var "bits")),
    .cmp .eq (.mod (.mul (.var "N") (.var "Ninv")) (.pow (.lit 2) (.add (.var "bits") (.var "cm"))))
      (.lit 1),
    .cmp .lt (.var "Ninv") (.pow (.lit 2) (.add (.var "bits") (.var "cm"))),
    .cmp .lt (.lit 1) (.var "g"),
    .cmp .lt (.var "g") (.var "N"),
    .cmp .eq (.mod (.mul (.var "g") (.var "gInv")) (.var "N")) (.lit 1)] : List SProp').foldr
    .and .tt

/-- **The arithmetic clauses of the parsed requirements, as numbers.** -/
theorem bv_point_fields (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds bvDefs F c bvTopArithmetic.requires) :
    0 < v "nA" ∧ 0 < v "ehL" ∧ v "ehL" ≤ v "nA" ∧ v "tSize" = 2 ^ (v "wExp" + v "wMul") ∧
      v "N" % 2 = 1 ∧ v "N" < 2 ^ v "bits" ∧ v "N" * v "Ninv" % 2 ^ (v "bits" + v "cm") = 1 ∧
      v "Ninv" < 2 ^ (v "bits" + v "cm") ∧ 1 < v "g" ∧ v "g" < v "N" ∧
      v "g" * v "gInv" % v "N" = 1 := by
  have hf : SProp'.holds bvDefs F c bvPointFields := by
    unfold bvTopArithmetic at hreq
    simp only [bvPointFields, List.foldr, SProp'.holds] at hreq ⊢
    tauto
  simp only [bvPointFields, List.foldr, SProp'.holds] at hf
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -⟩ := hf
  have x (fu : Nat) (s : String) := valN_var bvDefs fu c s (v s) (hv s)
  have nA0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "nA") r1
  have ehL0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "ehL") r2
  have ehLnA := le_of_holds _ _ _ _ _ _ _ (x _ "ehL") (x _ "nA") r3
  have ts := eq_of_holds _ _ _ _ _ _ _ (x _ "tSize")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (x _ "wExp") (x _ "wMul"))) r4
  have odd := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (x _ "N") (evalF_lit_any _ _ _ 2) (by decide))
    (evalF_lit_any _ _ _ _) r5
  have Nbits := lt_of_holds _ _ _ _ _ _ _ (x _ "N")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (x _ "bits")) r6
  have hpow2 := valN_pow bvDefs F c _ _ 2 _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (x _ "bits") (x _ "cm"))
  have inv := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "N") (x _ "Ninv")) hpow2
      (Nat.two_pow_pos _)) (evalF_lit_any _ _ _ _) r7
  have Ninv := lt_of_holds _ _ _ _ _ _ _ (x _ "Ninv") hpow2 r8
  have g1 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (x _ "g") r9
  have gN := lt_of_holds _ _ _ _ _ _ _ (x _ "g") (x _ "N") r10
  have ginv := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (x _ "g") (x _ "gInv")) (x _ "N")
      (by omega)) (evalF_lit_any _ _ _ _) r11
  exact ⟨nA0, ehL0, ehLnA, ts, odd, Nbits, inv, Ninv, g1, gN, ginv⟩

/-- **The parsed program's source success, from its parsed requirements.** For a context meeting the
`requires` of `beverlandRecycled`, the parsed program lowers to a channel whose state, from all
wires clear, reads an outcome recoverable by Ekerå's lattice step with probability at least
`1 − (√ehTail + √(2K/2^cm))²`. The premises are the paper instance's: the factorisation with the
logarithm `d`, the period guard, the cutoffs, `5 ≤ nA`; and the program's declared register. -/
theorem bv_source_success_of_requires (F f : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires)
    (hdim : v "dim" = v "ctrl" + 1 + v "recSlots")
    {p q d A r₀ : Nat} (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : v "N" = p * q)
    (hD : 2 * (d + 2 ^ (v "nA" - v "ehL") + 1) = p + q) (hsum : d < 2 ^ (v "nA" - v "ehL"))
    (hguard : ∀ t : Nat, t < 2 ^ (v "ehL" + (v "nA" - v "ehL")) + d * (2 ^ v "ehL" - 1) →
      t = 0 ∨ v "g" ^ t % v "N" ≠ 1)
    (hnA5 : 5 ≤ v "nA") (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ (v "nA" - v "ehL")) :
    ∃ B : BaseCom (v "dim"),
      (elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env bvProgram).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      FormalRV.Audit.GidneyEkera2021.Runway.rwComplBound (ehTail (v "ehL") (v "nA" - v "ehL") A r₀)
          (2 * v "numMults" * (1 * v "numWinMul" + 1 + 1)) (v "cm") ≤
        ∑ w ∈ Finset.range (2 ^ (v "ehL" + (v "nA" - v "ehL") + v "ehL")),
          if Recoverable (v "ehL") (v "nA" - v "ehL") d A r₀
              (bitWord (Nat.testBit w) (v "ehL" + (v "nA" - v "ehL")))
              (bitWord (fun j ↦ Nat.testBit w ((v "ehL" + (v "nA" - v "ehL")) + j)) (v "ehL"))
          then (bandReadsProb (v "dim")
            ((List.range (v "ehL" + (v "nA" - v "ehL") + v "ehL")).map
              (fun j ↦ v "ctrl" + 1 + v "readBase" + j)) w
            (c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re
          else 0 := by
  -- the point, read off the parsed requirements
  obtain ⟨hb2048, hwE, hwM5, hcm0, hcmb, hW, hG, hL, hpw, hwo, hoa, haz⟩ :=
    beverland_multiplication_fields (F + 8) c v hv hreq
  obtain ⟨hnA0, hehL0, hehL, hts, hodd, hN, hinv, hNi, hg1, hgN, hginv⟩ :=
    bv_point_fields (F + 8) c v hv hreq
  obtain ⟨hxc, hrb, hrec⟩ := beverland_readout_layout (F + 8) c v hv hreq
  have hnM := beverland_window_count F c v hv hreq
  have hspan := beverland_window_record_span (F + 6) c v hv hreq
  have hb : 0 < v "bits" := by omega
  have hN1 : 1 < v "N" := by omega
  have hnE : v "nA" + v "ehL" ≤ 2 * v "nA" := by omega
  have hnM0 : 0 < v "numMults" := by
    rw [hnM]
    exact Nat.div_pos (by omega) (by norm_num)
  have GM0 := beverland_multiplication_geometry F c v hv hreq 0 hnM0
  have hP : (v "bits" + v "gSep" - 1) / v "gSep" = 1 := by rw [hG]; exact bv_one_piece hb
  have hnWc : v "numWinMul" =
      (Runway.vwWidthN 1 (v "bits") (v "bits" + v "cm") + v "wMul" - 1) / v "wMul" := by
    have h := GM0.hnWc
    rw [hP, hG, hL] at h
    exact h
  have hcover : FormalRV.Audit.Shared.Runway.vwWidthN 1 (v "bits") (v "bits" + v "cm") ≤
      v "numWinMul" * v "wMul" := by
    have hwM : 0 < v "wMul" := by omega
    have h := Nat.lt_div_mul_add (a := Runway.vwWidthN 1 (v "bits") (v "bits" + v "cm") +
      v "wMul" - 1) hwM
    rw [← hnWc] at h
    omega
  have hzx : v "addrZone" + FullState.lwS 5 (v "wMul") ≤ v "expWire" := by
    have h := GM0.hze
    rw [hwE] at h
    exact h
  have hX : 2 * v "numWinMul" * FormalRV.Audit.SharedGadgets.FullState.laM (5 + v "wMul") (v "W") =
    v "windowRecords" := by
    rw [hspan, hwE]
  have hcov : ∀ k < v "numMults", k * 5 < v "nA" + v "ehL" := by
    intro k hk
    rw [hnM] at hk
    have h1 : (k + 1) * 5 ≤ (v "nA" + v "ehL" + 4) / 5 * 5 := Nat.mul_le_mul_right 5 hk
    have h2 := Nat.div_mul_le_self (v "nA" + v "ehL" + 4) 5
    omega
  have hexp : v "nA" + v "ehL" ≤ v "numMults" * 5 := by
    rw [hnM]
    have h := Nat.lt_div_mul_add (a := v "nA" + v "ehL" + 4) (b := 5) (by norm_num)
    omega
  have htsz : ∀ a, a < 2 ^ (v "wExp" + v "wMul") → a < v "tSize" := fun a ha ↦ by rw [hts]; exact ha
  have hTW : ∀ k < v "numMults", ∀ p, p < 2 → ∀ j, j < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * k + p) * v "numWinMul" + j) * v "tSize" + a) < 2 ^ v "W" :=
    fun k hk p hp j hj a ha ↦ beverland_table_word_bound (F + 2) c v T hv hT (by omega) hb
      (by rw [hW]; exact hN) hG hL hnE hreq k p j a hk hp hj (htsz a ha)
  have hTab : ∀ k < v "numMults", ∀ p, p < 2 → ∀ j, j < v "numWinMul" →
      FormalRV.Audit.SharedGadgets.FullState.UNLTable (v "W") ((v "wExp" + v "wMul") / 2)
        (v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
        (((2 * k + p) * v "numWinMul" + j) * v "tSize") T tb :=
    fun k hk p hp j hj ↦ beverland_unlookup_table (F + 2) c v T tb hv hT hB hreq k p j hk hp hj
  have hsplit : v "ehL" + (v "nA" - v "ehL") = v "nA" := by omega
  have hTab2 : ∀ k < v "numMults", ∀ pass < 2, ∀ j < v "numWinMul", ∀ a < 2 ^ (5 + v "wMul"),
      T (((2 * k + pass) * v "numWinMul" + j) * v "tSize" + a) =
        Runway.tableRwN 1 (v "N") (v "g") (v "gInv") 5 (v "wMul") (v "bits") (v "bits" + v "cm")
          (v "ehL" + (v "nA" - v "ehL")) ((v "ehL" + (v "nA" - v "ehL")) + v "ehL") k pass j a := by
    intro k hk pass hp j hj a ha
    rw [hsplit, ← hwE]
    exact beverland_table_entry (F + 2) c v T hv hT (by omega) hb hG hL hnE hreq k pass j a hk hp hj
      (htsz a (by rw [hwE]; exact ha))
  have hcop : (v "g").Coprime (v "N") :=
    Nat.coprime_of_mul_modEq_one (v "gInv") (by
      show v "g" * v "gInv" % v "N" = 1 % v "N"
      rw [hginv, Nat.mod_eq_of_lt hN1])
  have hInv : v "g" * v "gInv" % v "N" = 1 % v "N" := by rw [hginv, Nat.mod_eq_of_lt hN1]
  exact bv_source_success F f env venv aenv c v T tb hargs hTT hTB hT hB hwE hW hb hcm0 hcmb
    (by omega) GM0.hnW hnWc (by omega) (by omega) hoa (by omega) hzx (by omega) hX hrb hcov hN1 hN
    hodd hinv hNi hcover hTW hTab (ℓ := v "ehL") (m := v "nA" - v "ehL") rfl hsplit.symm
    (by rw [hdim, hsplit]; omega) (by rw [hsplit]; omega) hpp hqq hpq hNpq hD hcop hInv
    (by rw [Nat.one_mul]; exact hN.le) hTab2 hehL0 hsum
    hguard (by rw [hsplit]; exact hnA5) hA hr0 hr

/-- **At the assumed point the parsed program's source success is at least `0.9958`.** The assumed
point (`Resource/Inputs/Assumed/Assumed.inputs`) chooses `cm = 44`, `nA = 2048`, `ehL = 1024`, and
the cutoffs `A = 2^1031`, `r₀ = 2^1017` are those of `bound_at_assumed`. For a context meeting the
parsed `requires` at those values, the parsed program lowers to a channel whose state reads an
outcome recoverable by Ekerå's lattice step with probability at least `0.9958`. The premises are
the paper instance's: RSA-2048's factorisation `N = p·q` with its logarithm `d`
(`2(d + 2^1024 + 1) = p + q`, `d < 2^1024`) and the period guard. -/
theorem bv_source_success_at_assumed (F f : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires)
    (hdim : v "dim" = v "ctrl" + 1 + v "recSlots")
    (hcm : v "cm" = 44) (hnA : v "nA" = 2048) (hehL : v "ehL" = 1024)
    {p q d : Nat} (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : v "N" = p * q)
    (hD : 2 * (d + 2 ^ 1024 + 1) = p + q) (hsum : d < 2 ^ 1024)
    (hguard : ∀ t : Nat, t < 2 ^ (1024 + 1024) + d * (2 ^ 1024 - 1) →
      t = 0 ∨ v "g" ^ t % v "N" ≠ 1) :
    ∃ B : BaseCom (v "dim"),
      (elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env bvProgram).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      (9958 / 10000 : ℝ) ≤
        ∑ w ∈ Finset.range (2 ^ (1024 + 1024 + 1024)),
          if Recoverable 1024 1024 d (2 ^ 1031) (2 ^ 1017) (bitWord (Nat.testBit w) (1024 + 1024))
              (bitWord (fun j ↦ Nat.testBit w ((1024 + 1024) + j)) 1024)
          then (bandReadsProb (v "dim")
            ((List.range (1024 + 1024 + 1024)).map (fun j ↦ v "ctrl" + 1 + v "readBase" + j)) w
            (c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re
          else 0 := by
  have hm : v "nA" - v "ehL" = 1024 := by rw [hnA, hehL]
  obtain ⟨B, hBl, hbound⟩ := bv_source_success_of_requires F f env venv aenv c v T tb hv hargs hTT
    hTB hT hB hreq hdim (A := 2 ^ 1031) (r₀ := 2 ^ 1017) hpp hqq hpq hNpq
    (by rw [hm]; exact hD) (by rw [hm]; exact hsum) (by rw [hm, hehL]; exact hguard)
    (by omega) (by positivity) (by positivity)
    (by rw [hm]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num))
  refine ⟨B, hBl, ?_⟩
  -- the point's window counts
  obtain ⟨hb2048, -, hwM5, -, -, -, hG, hL, -⟩ :=
    beverland_multiplication_fields (F + 8) c v hv hreq
  have hnM := beverland_window_count F c v hv hreq
  rw [hnA, hehL] at hnM
  norm_num at hnM
  have hnW : v "numWinMul" = 419 := by
    have GM0 := beverland_multiplication_geometry F c v hv hreq 0 (by rw [hnM]; norm_num)
    have h := GM0.hnWc
    rw [hG, hL, hcm, hwM5, hb2048] at h
    norm_num [FormalRV.Audit.Shared.Runway.vwWidthN] at h
    exact h
  rw [hm, hehL, hnM, hnW, hcm] at hbound
  exact le_trans bound_at_assumed hbound

#verify_clean bv_point_fields
#verify_clean bv_source_success_of_requires
#verify_clean bv_source_success_at_assumed

end FormalRV.Audit.Beverland2022.Semantic
