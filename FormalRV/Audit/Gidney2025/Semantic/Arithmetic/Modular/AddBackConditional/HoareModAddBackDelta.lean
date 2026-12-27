import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackConditional

/-!
# Single-label instances of the add-back conditional family

This module gives single-label instances of the proposed add-back conditional family: the selected
`reading`, its `values`, and the one-label amplitude `delta` (`delta_amplitude`, `sum_delta`,
`family_delta`, `input_delta`). The input does not depend on the selected reading, and the selected output
keeps its source scale and phase explicitly.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackDelta

open scoped BigOperators
open FormalRV.Framework Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open HoareModAddBackFamily (Index indices encode label mem_indices)
open HoareModAddBackEnvelope (family target amplitude coeff)
open HoareModAddBackPlacement (Layout)
open HoareModAddBackChain (wrap result)
open ResourceProof (gDefs)

def reading (c : Ctx) (a : Nat → ℂ) (m : Nat) : Ctx :=
  { c.withVar "m" (m : ℂ) with amps := ("α", a) :: c.amps }

def values (v : String → Nat) (m : Nat) (n : String) : Nat :=
  if n = "m" then m else v n

def delta (dim : Nat) (k : Index) (n : Nat) : ℂ :=
  if n = encode dim k then 1 else 0

theorem reading_values (c : Ctx) (v : String → Nat) (a : Nat → ℂ) (m : Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (reading c a m).lookupVar n = (values v m n : ℂ) := by
  intro n
  by_cases hn : n = "m"
  · subst n; simp [reading, values, Ctx.withVar, Ctx.lookupVar]
  · simpa [reading, values, Ctx.withVar, Ctx.lookupVar, hn, Ne.symm hn] using! hv n

theorem encode_injective (dim bits : Nat) (i k : Index)
    (hi : i ∈ indices dim bits) (hk : k ∈ indices dim bits)
    (he : encode dim i = encode dim k) : i = k := by
  have hi := (mem_indices _ _ _).mp hi
  have hk := (mem_indices _ _ _).mp hk
  change i.1 + 2 ^ dim * i.2 = k.1 + 2 ^ dim * k.2 at he
  have hz : i.1 = k.1 := by
    have hh := congrArg (· % 2 ^ dim) he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi.1,
      Nat.mod_eq_of_lt hk.1] using! hh
  rw [hz] at he
  exact Prod.ext hz (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
    (Nat.add_left_cancel he))

theorem delta_amplitude (c : Ctx) (dim bits m : Nat) (k i : Index)
    (hk : k ∈ indices dim bits) (hi : i ∈ indices dim bits) :
    amplitude (reading c (delta dim k) m) dim i = if i = k then 1 else 0 := by
  have ha : amplitude (reading c (delta dim k) m) dim i = delta dim k (encode dim i) := by
    simp [amplitude, reading, Ctx.lookupAmp]
  rw [ha, delta]
  by_cases he : i = k
  · subst i; simp
  · rw [ite_eq_right he, ite_eq_right (fun hh ↦ he (encode_injective dim bits i k hi hk hh))]

theorem sum_delta (post : Bool) (c : Ctx) (v : String → Nat) (m : Nat) (k : Index)
    (hk : k ∈ indices (v "dim") (v "bits")) (L : Index → Nat → Bool) :
    (∑ i ∈ indices (v "dim") (v "bits"),
      coeff post (reading c (delta (v "dim") k) m) (values v m) i •
        f_to_vec (v "dim") (L i)) =
      (if post then (-1 : ℂ) ^ (m * wrap (v "bits") k.2) else 1) •
        f_to_vec (v "dim") (L k) := by
  rw [Finset.sum_eq_single k]
  · rw [coeff]
    change (amplitude (reading c (delta (v "dim") k) m) (v "dim") k *
      (if post then (-1 : ℂ) ^ (m * wrap (v "bits") k.2) else 1)) • _ = _
    rw [delta_amplitude c (v "dim") (v "bits") m k k hk hk]
    simp
  · intro i hi hik
    rw [coeff]
    change (amplitude (reading c (delta (v "dim") k) m) (v "dim") i * _) • _ = _
    rw [delta_amplitude c (v "dim") (v "bits") m k i hk hi, ite_eq_right hik]
    simp
  · exact fun hnot ↦ False.elim (hnot hk)

theorem family_delta (post : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (m : Nat) (k : Index) (hk : k ∈ indices (v "dim") (v "bits")) :
    let a := if post then (-1 : ℂ) ^ (m * wrap (v "bits") k.2) else 1
    let L := label (v "base") (v "bits") (v "cb") (v "rOff") k.1
      (if post then result (v "bits") (v "p") k.2 else k.2) (if post then m else 0)
    PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m) (v "dim")
      { ket := family post } = (a * star a) • outerOf (v "dim") L L := by
  dsimp only
  have he := HoareModAddBackEnvelope.family_density post F
    (reading c (delta (v "dim") k) m) (values v m) (reading_values c v _ m hv) h
  change PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m) (v "dim")
    { ket := family post } = superOf (v "dim") (indices (v "dim") (v "bits"))
      (coeff post (reading c (delta (v "dim") k) m) (values v m))
        (fun i ↦ label (v "base") (v "bits") (v "cb") (v "rOff") i.1
          (if post then result (v "bits") (v "p") i.2 else i.2)
          (if post then m else 0)) at he
  rw [he, superOf_eq_ket, sum_delta post c v m k hk]
  simp only [Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm]
  rfl

theorem input_delta (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (m : Nat) (k : Index) (hk : k ∈ indices (v "dim") (v "bits")) :
    PreparedState gDefs (F + 1) (reading c (delta (v "dim") k) m) (v "dim")
      { ket := family false } =
        outerOf (v "dim") (label (v "base") (v "bits") (v "cb") (v "rOff") k.1 k.2 0)
          (label (v "base") (v "bits") (v "cb") (v "rOff") k.1 k.2 0) := by
  rw [family_delta false F c v hv h m k hk]
  simp

#verify_clean reading_values
#verify_clean encode_injective
#verify_clean delta_amplitude
#verify_clean sum_delta
#verify_clean family_delta
#verify_clean input_delta

end FormalRV.Audit.Gidney2025.HoareModAddBackDelta
