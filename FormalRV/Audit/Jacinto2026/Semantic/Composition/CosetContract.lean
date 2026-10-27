import FormalRV.Audit.Jacinto2026.Semantic.Composition.CosetLower
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Contracts

/-!
# The coset initialisers' contracts, discharged

At the point's values (`JcReq`) with the coset tables `KC[r] = 2^r·N mod 2^jL` and
`KCbar[r] = 2^jL − KC[r]` below `cm`, a parsed call `jcCosetInit(jL, cm, N, zB, tBase, cBase, cb)`
lowers to the shared preparation's `cm` steps (`CosetLower.coset_lower`; the tables are `2^r·N`
there, `kc_eq`), and on every admitted pair of words the preparation, its record band forgotten,
is the pair of coset superpositions (`SemiCoset.coset_word`): `CosetAction` (`jc_coset_action`).
The second initialiser never touches the first one's records (`SemiCoset.cosetCom_avoids`).  So
the coset initialisers' contracts hold at fuel `40` (`jc_coset_contracts`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec.Meaning (restWires)
open FormalRV.QParamSpec.Hoare (ComAvoids)
open GEWordContract (Cells gapWires mem_gapRest)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open FormalRV.Audit.Shared.SemiCoset (cosetCom CosetLay coset_word cosetCom_avoids)

section

variable {v : String → Nat} {T : Nat → Nat}

/-- the point's coset constants fit the register: `2^cm·N < 2^jL` -/
theorem jc_coset_fit (R : JcReq v T) : 2 ^ v "cm" * v "N" < 2 ^ v "jL" := by
  calc 2 ^ v "cm" * v "N" < 2 ^ v "cm" * 2 ^ v "bits" :=
        Nat.mul_lt_mul_of_pos_left R.Nbits (Nat.two_pow_pos _)
    _ = 2 ^ v "jL" := by rw [R.jL, pow_add, mul_comm]

/-- below `cm` the tables are the constants themselves -/
theorem kc_eq (R : JcReq v T) {aenv : ArrEnv}
    (hKC : ∀ r, r < v "cm" → kcT aenv r = 2 ^ r * v "N" % 2 ^ v "jL") {r : Nat}
    (hr : r < v "cm") : kcT aenv r = 2 ^ r * v "N" := by
  rw [hKC r hr, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (jc_coset_fit R)

/-- an initialiser's wires: its register below the scratch, its records from `cb` -/
theorem jc_coset_lay (R : JcReq v T) {zB cb : Nat} (hz : zB + v "jL" ≤ v "cBase")
    (hcb : jcRb v ≤ cb) (hcbd : cb + v "initRec" ≤ v "dim") :
    CosetLay (v "dim") zB (v "cBase") (v "jL") (v "tBase") cb (v "cm") := by
  have := R.jL; have := R.bits; have := R.tc; have := R.fit; have := R.initRec
  simp only [jcRb] at hcb
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- ★★ **The coset initialiser's contract**, at a register `zB` below the scratch and a record base
`cb` after the quantum register -/
theorem jc_coset_action (R : JcReq v T) {zB cb : Nat} (hz : zB + v "jL" ≤ v "cBase")
    (hcb : jcRb v ≤ cb) (hcbd : cb + v "initRec" ≤ v "dim") :
    CosetAction (cosetCom (dim := v "dim") zB (v "cBase") (v "jL") (v "tBase") (v "N") cb (v "cm"))
      (jcClearCells (v "cBase") (jcNS v) cb (v "initRec")) (recBand (v "dim") cb (v "initRec"))
      zB (v "jL") (v "cm") (v "N") := by
  intro z z' hz1 hz1' hc hc' hu hu'
  have Ly := jc_coset_lay R hz hcb hcbd
  have := R.jL; have := R.bits; have := R.tc; have := R.fit; have := R.initRec; have := R.odd
  simp only [jcRb] at hcb
  rw [jcClearCells_iff] at hc hc'
  have hmem := mem_gapRest (dim := v "dim") (lo := cb) (hi := cb + v "initRec") hcbd
  have hctl : ∀ x : Nat, (∀ i < jcNS v, x.testBit (v "cBase" + i) = false) →
      x.testBit (v "tBase") = false := fun x hx ↦ by
    have := hx (v "jL" - 1) (by simp only [jcNS]; omega)
    rwa [show v "cBase" + (v "jL" - 1) = v "tBase" by omega] at this
  have hrec : ∀ x : Nat, (∀ i < v "initRec", x.testBit (cb + i) = false) →
      ∀ w ∈ recBand (v "dim") cb (v "initRec"), x.testBit w = false := fun x hx w hw ↦ by
    have := (hmem w).mp hw
    have h := hx (w - cb) (by omega)
    rwa [show cb + (w - cb) = w by omega] at h
  exact coset_word Ly (by omega)
    (le_of_lt (jc_coset_fit R)) _ (fun w hw ↦ by have := (hmem w).mp hw; omega)
    (fun w hw ↦ by have := (hmem w).mp hw; omega)
    (fun i hi ↦ (hmem _).mpr ⟨by omega, by omega⟩) hz1 hz1' (hctl z hc.1) (hctl z' hc'.1)
    (fun i hi ↦ hc.1 i (by simp only [jcNS]; omega)) (fun i hi ↦ hc'.1 i (by simp only [jcNS]; omega))
    (hrec z hc.2) (hrec z' hc'.2) hu hu'

/-- ★★★ **The coset initialisers' contracts, discharged**: at the point's values and coset tables,
both parsed calls of `jcRecycled` lower, at fuel `40` and above, to commands meeting
`CosetAction`, the second blind to the first one's records. -/
theorem jc_coset_contracts (R : JcReq v T) (aenv : ArrEnv)
    (hKC : ∀ r, r < v "cm" → kcT aenv r = 2 ^ r * v "N" % 2 ^ v "jL")
    (hKCb : ∀ r, r < v "cm" → kcbT aenv r = 2 ^ v "jL" - kcT aenv r) :
    JcCosetContracts (v "dim") aenv v 40 := by
  have := R.jL; have := R.bits; have := R.tc; have := R.fit; have := R.initRec
  have := R.ab; have := R.bc; have := R.recS; have := R.rb
  have hlow : ∀ (f : Nat) (env venv : VarEnv) (zB cb : Nat),
      (elabAt jcGadgets aenv (f + 40) env (ciCall v zB cb)).toBaseCom aenv (v "dim") venv 0 =
        some (cosetCom (dim := v "dim") zB (v "cBase") (v "jL") (v "tBase") (v "N") cb (v "cm")) :=
    fun f env venv zB cb ↦ coset_lower aenv env venv (v "dim") (v "jL") (v "cm") (v "N") zB
      (v "tBase") (v "cBase") cb f (by omega) (fun k hk ↦ kc_eq R hKC hk)
      (fun k hk ↦ by rw [hKCb k hk, kc_eq R hKC hk])
  refine ⟨fun f env venv _ ↦ ⟨_, hlow f env venv _ _, jc_coset_action R (by omega) le_rfl
    (by simp only [jcRb]; omega)⟩, fun f env venv _ ↦ ⟨_, hlow f env venv _ _,
      jc_coset_action R (by omega) (by simp only [jcRb]; omega) (by simp only [jcRb]; omega),
      fun w hw ↦ ?_⟩⟩
  have hw' := (mem_gapRest (dim := v "dim") (lo := jcRb v) (hi := jcRb v + v "initRec")
    (by simp only [jcRb]; omega) w).mp hw
  simp only [jcRb] at hw'
  exact cosetCom_avoids (jc_coset_lay R (by omega) (by simp only [jcRb]; omega)
    (by simp only [jcRb]; omega)) (by omega) (by omega) (by omega) (by simp only [jcRb]; omega)

end

#verify_clean jc_coset_action
#verify_clean jc_coset_contracts

end FormalRV.Audit.Jacinto2026.Driver
