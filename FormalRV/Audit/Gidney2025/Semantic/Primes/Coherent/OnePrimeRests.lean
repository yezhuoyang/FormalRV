import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeStage5b

/-!
# Where the third loop and its reversal forget wires

This module locates the third loop's and its reversal's forgotten wires: the third loop forgets wires of its
record span only (`l3_rest_span`), and the reverse loop forgets wires of its record band only, never a
forward record it reads (`u3_rest`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open HoareLoop3Coherent (outWires endN)
open HoareUnloop3Coherent (tpOutKet tpOutW ctxR valsR valsR_ne tpFuel rs_vals_facts rs_bands tp_bands topW recWires recWires0_vals rd_fam_mem CWFN l3Defs S0R)
open HoareUnloop3RoundsCells (withU2)
open HoareDlogTables (Tables)
open HoareLoop1Contract (mem_stride1)

/-- the third loop forgets wires of its record span only -/
theorem l3_rest_span (w : String → Nat) (q : Nat) (hq : q ∈ restWires (w "dim") (outWires w)) :
    w "cb" ≤ q ∧ q < endN w := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  by_contra hc
  apply hno
  unfold outWires
  simp only [List.mem_append]
  rcases not_and_or.mp hc with h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl ((mem_stride1 _ _ _).mpr ⟨Nat.zero_le _, by omega⟩)))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ((mem_stride1 _ _ _).mpr ⟨by omega, by omega⟩)))))))))))

section u3
variable (F : Nat) (v : String → Nat) (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
  (T : Tables) (hp1 : 1 < T.pr (v "i"))
  (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3")) (hF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ F)
include ha htop0 hp1 hcap hF

/-- the reverse loop's `ensures` names its spectator ranges and the forward records -/
theorem tpOutW_names (c : Ctx) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : T.At c) (p : Nat × Nat) (q : Nat)
    (hq : q < v "cb" ∨ (v "cb" + topW v ≤ q ∧ q < v "dim") ∨ q ∈ recWires (withU2 v 0)) :
    q ∈ Writer.wires l3Defs (F + 1) (ctxR c p) tpOutW := by
  obtain ⟨hw, ha1, ht1⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨-, bl, -, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha1 ht1
  obtain ⟨-, bhi⟩ := tp_bands F (ctxR c p) (valsR v p) hw ha1 ht1
  have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") := valsR_ne v p s h1 h2
  have eTW : topW (valsR v p) = topW v := by
    simp [topW, HoareUnloop3Coherent.allW, HoareUnloop3StepCells.relW,
      HoareUnloop3StepCells.bandWidth, valsR, HoareLoop4LawNumeric.bindValues]
  simp only [tpOutW, Writer.wires, bl, bhi, brec, recWires0_vals, eTW,
    e "cb" (by decide) (by decide), e "dim" (by decide) (by decide), List.mem_append]
  rcases hq with h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl ((mem_stride1 _ _ _).mpr ⟨Nat.zero_le _, by omega⟩)))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ((mem_stride1 _ _ _).mpr ⟨h.1, by omega⟩)))))))))))
  · exact Or.inr h

omit hF in
/-- the reverse loop forgets wires of its record band only, never a forward record -/
theorem u3_rest (cc : Ctx) (hv : ∀ s, cc.lookupVar s = (v s : ℂ)) (hT : T.At cc) (G : Nat)
    (hG : tpFuel F v = G + 1) (hGF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ G) (q : Nat)
    (hq : q ∈ restWires (v "dim") (Ket.wires l3Defs (tpFuel F v) cc tpOutKet)) :
    (v "cb" ≤ q ∧ q < v "cb" + topW v) ∧ q ∉ recWires (withU2 v 0) := by
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  have hmem : q ∈ Ket.wires l3Defs (tpFuel F v) cc tpOutKet ↔
      q ∈ Writer.wires l3Defs (G + 1) (ctxR cc (0, 0)) tpOutW := by
    rw [hG, tpOutKet]
    exact rd_fam_mem (G + 1) cc v hv _ tpOutW q _ (fun p' _ ↦ by
      rw [tpOutW_wires_eq G v ha htop0 T hp1 hcap hGF cc cc hv hv hT hT p' (0, 0)])
  rw [hmem] at hno
  refine ⟨?_, fun hr ↦ hno (tpOutW_names G v ha htop0 T hp1 hcap hGF cc hv hT (0, 0) q
    (Or.inr (Or.inr hr)))⟩
  by_contra hc
  apply hno
  exact tpOutW_names G v ha htop0 T hp1 hcap hGF cc hv hT (0, 0) q (by omega)

end u3

#verify_clean l3_rest_span
#verify_clean u3_rest

end FormalRV.Audit.Gidney2025.OnePrimeFramed
