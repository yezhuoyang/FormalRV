import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3TableMeaning
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2ValueBridge

/-!
# Saved third-loop phase from the parent's table law

The saved third-loop phase follows from the actual parent's authored table law. `encoded_wrap` shows that the
recorded high bit is precisely the borrow bit, including a zero table entry, and `source_phase` that the
actual child phase is determined by the parent's table clause at the call.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3ParentPhase

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop3TableAgreement (fuel contribution table_agreement)
open HoareLoop3Layout (values tableOffset)
open HoareLoop3RecordGuard (loopRow)
open HoareModAddBackChain (wrap)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-- The recorded high bit is precisely the borrow bit, including a zero table entry. -/
theorem encoded_wrap (bits p t b : Nat) (hp : p ≤ 2 ^ bits)
    (ht : t < p) (hb : b < p) :
    wrap bits (((2 ^ (bits + 1) - t) % 2 ^ (bits + 1) + b) % 2 ^ (bits + 1)) =
      if b < t then 1 else 0 := by
  have hpow : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [pow_succ, Nat.mul_comm]
  have hpos := Nat.two_pow_pos bits
  have hbM : b < 2 ^ bits := by omega
  by_cases hz : t = 0
  · subst t
    simp [wrap, Nat.mod_eq_of_lt (by omega : b < 2 ^ (bits + 1)),
      Nat.testBit_eq_false_of_lt hbM]
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ (bits + 1) - t < 2 ^ (bits + 1))]
  by_cases hsmall : b < t
  · rw [ite_eq_left hsmall, Nat.mod_eq_of_lt (by omega :
      2 ^ (bits + 1) - t + b < 2 ^ (bits + 1))]
    have hdiv : (2 ^ (bits + 1) - t + b) / 2 ^ bits = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hbit : (2 ^ (bits + 1) - t + b).testBit bits = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    simp only [wrap, hbit, ↓reduceIte]
  · have he : (2 ^ (bits + 1) - t + b) % 2 ^ (bits + 1) = b - t := by
      rw [show 2 ^ (bits + 1) - t + b = 2 ^ (bits + 1) + (b - t) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : b - t < 2 ^ (bits + 1))]
    rw [ite_eq_right hsmall, he]
    simp [wrap, Nat.testBit_eq_false_of_lt (by omega : b - t < 2 ^ bits)]

def encoded (T : Tables) (v : String → Nat) (j k addr : Nat) : Nat :=
  (2 ^ (v "ell" + 1) - ((v "modulus" -
    contribution T (v "w3") (v "i") j k addr) % v "modulus")) % 2 ^ (v "ell" + 1)

theorem source_word (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k addr b : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (ha : addr < 2 ^ (2 * v "w3")) :
    HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values (values v (u + 2) k))
      0 aenv addr b = (encoded T v (u + 2) k addr + b) % 2 ^ (v "ell" + 1) := by
  change (AnfFold.anfFoldN (arrAt aenv "Tanf") (2 * v "w3") (v "ell" + 1)
    (tableOffset v (u + 2) k + 0 * 2 ^ (2 * v "w3")) addr (2 ^ (2 * v "w3")) + b) %
      2 ^ (v "ell" + 1) = _
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [table_agreement F c v hv hr (arrAt aenv "Tanf") ht T hT
    u k addr hu hk ha]
  rfl

theorem source_wrap (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (u k addr b : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (ha : addr < 2 ^ (2 * v "w3")) (hb : b < v "modulus") :
    wrap (v "ell") (HoareAnfMiddleConsume.word
      (HoareLoop3A2Lowering.values (values v (u + 2) k)) 0 aenv addr b) =
        if b < (v "modulus" - contribution T (v "w3") (v "i") (u + 2) k addr) %
          v "modulus" then 1 else 0 := by
  have hf : fuel F v = (fuel F v - 2) + 2 := by unfold fuel; omega
  have hm := HoareLoop3TableAgreement.modulus_facts (fuel F v - 2) c v hv T hT (by rwa [← hf])
  rw [source_word F c v hv hr aenv ht T hT u k addr b hu hk ha]
  exact encoded_wrap _ _ _ _ hm.2 (Nat.mod_lt _ (by omega)) hb

/-- The actual child phase is determined by the parent's table clause at this call. -/
theorem source_phase (F Q : Nat) (c cs : Ctx) (v : String → Nat)
    (u k : Nat) (hu : u < v "W3a" - 2) (hk : k < v "W3b")
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hvs : ∀ s, cs.lookupVar s = (values v (u + 2) k s : ℂ))
    (hr : SProp'.holds gDefs (fuel F v) c loopRow.requires)
    (aenv : ArrEnv) (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (T : Tables) (hT : T.At c)
    (hts : ∀ n, cs.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : v "b" < v "modulus") :
    SExpr.evalF gDefs (HoareLoop3StepValue.fuel Q (values v (u + 2) k)) cs
      HoareLoop3A2PostFamily.phase =
        (-1 : ℂ) ^ (v "m" * (if v "b" < (v "modulus" -
          contribution T (v "w3") (v "i") (u + 2) k
            (HoareLoop3Address.copied v (v "x") (v "y") (v "addr"))) % v "modulus"
              then 1 else 0)) := by
  rw [HoareLoop3A2ValueBridge.phase_value Q cs (values v (u + 2) k) hvs aenv hts]
  change (-1 : ℂ) ^ (v "m" * wrap (v "ell") (HoareAnfMiddleConsume.word
    (HoareLoop3A2Lowering.values (values v (u + 2) k)) 0 aenv
      (HoareLoop3Address.copied v (v "x") (v "y") (v "addr")) (v "b"))) = _
  rw [source_wrap F c v hv hr aenv ht T hT u k
    (HoareLoop3Address.copied v (v "x") (v "y") (v "addr")) (v "b") hu hk
    (FormalRV.QParamSpec.BasisRail.xorNN_lt _ _ _) hb]

#verify_clean encoded_wrap
#verify_clean source_word
#verify_clean source_wrap
#verify_clean source_phase

end FormalRV.Audit.Gidney2025.HoareLoop3ParentPhase
