import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Contexts
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PostFamily

/-!
# Single-label specializations of the A2 source family

This module specializes the exact five-index source family to single labels. The index encoding
`encode` is injective (`encode_injective`), the Dirac table `delta` at one index gives the amplitude
context `deltaCtx` (`delta_amplitude`, `sum_delta`), and there the input family is one basis vector and
the output family is `√(1/2)` times the phased basis vector of the output label (`input_vector`,
`output_vector`). These are the basis instances needed when a parent consumes the coherent conditional
row.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Delta

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareLoop3A2Family (Index indices context ampIdx family)
open HoareLoop3A2Contexts (mem_indices context_values)
open ResourceProof (gDefs)

def encode (v : String → Nat) (p : Index) : Nat :=
  p.1 + 2 ^ v "dim" * (p.2.1 + 2 ^ (2 * v "w3") *
    (p.2.2.1 + 2 ^ v "w3" * (p.2.2.2.1 + 2 ^ v "w3" * p.2.2.2.2)))

private theorem pair_injective (B x y z t : Nat) (hB : 0 < B) (hx : x < B) (hz : z < B)
    (he : x + B * y = z + B * t) : x = z ∧ y = t := by
  have hh := congrArg (· % B) he
  have h1 : x = z := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] using! hh
  rw [h1] at he
  exact ⟨h1, Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he)⟩

theorem encode_injective (v : String → Nat) (p q : Index)
    (hp : p ∈ indices v) (hq : q ∈ indices v) (he : encode v p = encode v q) : p = q := by
  have hp := (mem_indices v p).mp hp
  have hq := (mem_indices v q).mp hq
  obtain ⟨hz, he⟩ := pair_injective _ _ _ _ _ (Nat.two_pow_pos _) hp.1 hq.1 he
  obtain ⟨ha, he⟩ := pair_injective _ _ _ _ _ (Nat.two_pow_pos _) hp.2.1 hq.2.1 he
  obtain ⟨hx, he⟩ := pair_injective _ _ _ _ _ (Nat.two_pow_pos _) hp.2.2.1 hq.2.2.1 he
  obtain ⟨hy, hb⟩ := pair_injective _ _ _ _ _ (Nat.two_pow_pos _) hp.2.2.2.1 hq.2.2.2.1 he
  exact Prod.ext hz (Prod.ext ha (Prod.ext hx (Prod.ext hy hb)))

theorem index_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (p : Index) :
    SExpr.evalF gDefs F (context c p) ampIdx = (encode v p : ℂ) := by
  have hc := context_values c v p hv
  have vv (n : String) := valN_var gDefs F (context c p) n _ (hc n)
  have pd := valN_pow gDefs F (context c p) (.lit 2) (.var "dim") 2 (v "dim")
    (evalF_lit_any _ _ _ _) (vv "dim")
  have pw := valN_pow gDefs F (context c p) (.lit 2) (.var "w3") 2 (v "w3")
    (evalF_lit_any _ _ _ _) (vv "w3")
  have pa := valN_pow gDefs F (context c p) (.lit 2) (.mul (.lit 2) (.var "w3"))
    2 (2 * v "w3") (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv "w3"))
  exact evalF_add_nat _ _ _ _ _ _ _ (vv "z") (evalF_mul_nat _ _ _ _ _ _ _ pd
    (evalF_add_nat _ _ _ _ _ _ _ (vv "addr") (evalF_mul_nat _ _ _ _ _ _ _ pa
      (evalF_add_nat _ _ _ _ _ _ _ (vv "x") (evalF_mul_nat _ _ _ _ _ _ _ pw
        (evalF_add_nat _ _ _ _ _ _ _ (vv "y") (evalF_mul_nat _ _ _ _ _ _ _ pw (vv "b"))))))))

theorem amplitude_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (p : Index) :
    SExpr.evalF gDefs F (context c p) (.amp "α" ampIdx) = c.lookupAmp "α" (encode v p) := by
  rw [SExpr.evalF, index_value F c v hv, toN_natCast]
  rfl

def delta (v : String → Nat) (k : Index) (n : Nat) : ℂ := if n = encode v k then 1 else 0

def deltaCtx (c : Ctx) (v : String → Nat) (k : Index) : Ctx :=
  { c with amps := ("α", delta v k) :: c.amps }

theorem delta_amplitude (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (k p : Index)
    (hk : k ∈ indices v) (hp : p ∈ indices v) :
    SExpr.evalF gDefs F (context (deltaCtx c v k) p) (.amp "α" ampIdx) =
      if p = k then 1 else 0 := by
  rw [amplitude_value F (deltaCtx c v k) v hv]
  have hh : (deltaCtx c v k).lookupAmp "α" (encode v p) = delta v k (encode v p) := by
    simp [deltaCtx, Ctx.lookupAmp]
  rw [hh, delta]
  by_cases he : p = k
  · subst p; simp
  · rw [ite_eq_right he, ite_eq_right (fun h ↦ he (encode_injective v p k hp hk h))]

theorem sum_delta (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (k : Index) (hk : k ∈ indices v)
    (b : Index → ℂ) (L : Index → Nat → Bool) :
    (∑ p ∈ indices v, (SExpr.evalF gDefs F (context (deltaCtx c v k) p)
      (.amp "α" ampIdx) * b p) • f_to_vec (v "dim") (L p)) =
        b k • f_to_vec (v "dim") (L k) := by
  rw [Finset.sum_eq_single k]
  · rw [delta_amplitude F c v hv k k hk hk]
    simp
  · intro p hp hpk
    rw [delta_amplitude F c v hv k p hk hp, ite_eq_right hpk]
    simp
  · exact fun hn ↦ False.elim (hn hk)

theorem input_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (k : Index) (hk : k ∈ indices v)
    (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs F (deltaCtx c v k) (v "dim") (family (.amp "α" ampIdx) w) =
      f_to_vec (v "dim") (basisOf gDefs F (context (deltaCtx c v k) k) w (fun _ ↦ false)) := by
  rw [HoareLoop3A2Family.family_vector gDefs F (deltaCtx c v k) v hv _ w hw]
  simpa using! sum_delta F c v hv k hk (fun _ ↦ 1)
    (fun p ↦ basisOf gDefs F (context (deltaCtx c v k) p) w (fun _ ↦ false))

theorem output_vector (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (k : Index) (hk : k ∈ indices v) :
    Ket.toVec gDefs F (deltaCtx c v k) (v "dim") HoareLoop3A2PostFamily.target =
      (Real.sqrt (1 / 2) : ℂ) •
        (SExpr.evalF gDefs F (context (deltaCtx c v k) k) HoareLoop3A2PostFamily.phase •
          f_to_vec (v "dim") (basisOf gDefs F (context (deltaCtx c v k) k)
            HoareLoop3A2PostFamily.output (fun _ ↦ false))) := by
  rw [HoareLoop3A2PostFamily.target_vector,
    HoareLoop3A2PostFamily.family_vector gDefs F (deltaCtx c v k) v hv _ _ _
      HoareLoop3A2PostFamily.output_basis, sum_delta F c v hv k hk]

#verify_clean encode_injective
#verify_clean index_value
#verify_clean amplitude_value
#verify_clean delta_amplitude
#verify_clean sum_delta
#verify_clean input_vector
#verify_clean output_vector

end FormalRV.Audit.Gidney2025.HoareLoop3A2Delta
