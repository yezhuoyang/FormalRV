import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProduct
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookPhaseup
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookupWords

/-!
# The five rows of `ge2021Unlookup` in sequence: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupChain` that
read no program: `unlU1`, `unlU2`, `unlU3`, `unlU4`, `unl_regions`, `unlP_pos`, `unlP_band`,
`unlP_other` and 3 more. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupChain` keeps the rest.
-/

set_option autoImplicit false

/-! ### `ge2021Unlookup`: the five rows in sequence -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.SemanticProof (posOf tripOff ppUpto)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix
open scoped ComplexOrder

section UnlChain

variable {dim W pb ps sl ss w kL kH ab pl ph tOff cb : Nat} {T : Nat → Nat}

/-- after the low product -/
def unlU1 (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  ppPostN ab pl kL (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z)

/-- after the high product -/
def unlU2 (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  ppPostN (ab + kL) ph kH (unlU1 W pb ps sl ss w kL kH ab pl ph tOff cb T z)

/-- after the phase-up, its records forgotten -/
def unlU3 (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (uppQN W pb ps sl ss (unlU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z)) cb
    (cb + W - cb) 0

/-- after the low release -/
def unlU4 (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (pprQ pl kL (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T z)) (cb + W)
    (cb + W + pprM kL - (cb + W)) 0

/-- after the high release -/
def unlU5 (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (pprQ ph kH (unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T z)) (cb + W + pprM kL)
    (cb + W + pprM kL + pprM kH - (cb + W + pprM kL)) 0

theorem unl_regions (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (q : Nat) :
    (pl ≤ q ∧ q < pl + 2 ^ kL) ∨ (ph ≤ q ∧ q < ph + 2 ^ kH) ∨ (cb ≤ q ∧ q < cb + W) ∨
      (cb + W ≤ q ∧ q < cb + W + pprM kL) ∨
      (cb + W + pprM kL ≤ q ∧ q < cb + W + pprM kL + pprM kH) ∨
      (q < pl ∨ (pl + 2 ^ kL ≤ q ∧ q < ph) ∨ (ph + 2 ^ kH ≤ q ∧ q < cb) ∨
        cb + W + pprM kL + pprM kH ≤ q) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlh, _, hhc, _, _⟩ := G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  omega

theorem unlP_pos (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) {j : Nat}
    (hj : j < W) :
    (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit (posWireN pb ps sl ss j) =
      (T (tOff + getRegN z ab w)).testBit j :=
  testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hj

theorem unlP_band (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) {q : Nat}
    (h : (pl ≤ q ∧ q < pl + 2 ^ kL) ∨ (ph ≤ q ∧ q < ph + 2 ^ kH) ∨
      (cb ≤ q ∧ q < cb + W + pprM kL + pprM kH)) :
    (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit q = false := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  have hq : ∀ i, i < W → q ≠ posWireN pb ps sl ss i := by
    intro i hi he
    rcases h with h | h | h
    · exact hlo i hi (q - pl) (by omega) (by omega)
    · exact hhi i hi (q - ph) (by omega) (by omega)
    · have := hcb i hi; omega
  unfold unlPreN
  rw [testBit_posSetN_off _ _ _ _ _ _ _ q hq]
  rcases h with h | h | h <;>
    simp (disch := omega) only [testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit]

theorem unlP_other (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) {q : Nat}
    (hq : ∀ i, i < W → q ≠ posWireN pb ps sl ss i)
    (h : q < pl ∨ (pl + 2 ^ kL ≤ q ∧ q < ph) ∨ (ph + 2 ^ kH ≤ q ∧ q < cb) ∨
      cb + W + pprM kL + pprM kH ≤ q) :
    (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z).testBit q = z.testBit q := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  unfold unlPreN
  rw [testBit_posSetN_off _ _ _ _ _ _ _ q hq]
  simp (disch := omega) only [testBit_setRegN_out]

theorem unlP_getRegN (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) {b k : Nat}
    (hb : ab ≤ b) (hbk : b + k ≤ ab + w) :
    getRegN (unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z) b k = getRegN z b k := by
  have hal := G.hal
  exact getRegN_congr (fun j hj ↦ unlP_other G z
    (fun i hi he ↦ G.hadr i hi (b - ab + j) (by omega) (by rw [← he]; omega)) (Or.inl (by omega)))

theorem getRegN_posSetN_addr (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) {x v b k : Nat}
    (hb : ab ≤ b) (hbk : b + k ≤ ab + w) :
    getRegN (posSetN pb ps sl ss x W v) b k = getRegN x b k :=
  getRegN_congr (fun j hj ↦ testBit_posSetN_off _ _ _ _ _ _ _ _
    (fun i hi he ↦ G.hadr i hi (b - ab + j) (by omega) (by rw [← he]; omega)))

/-- the low release admits the word after the phase-up -/
theorem unl_adm4 (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    pprPreN ab pl kL (cb + W) (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T z) =
      unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T z := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    have o1 := out_of_ne (fun S hS ↦ hlo j hj S hS)
    have o3 := hcb j hj
    simp (disch := omega) only [pprPreN, testBit_setRegN_out]
  · push Not at hq
    rcases unl_regions G q with h | h | h | h | h | h <;>
      simp (disch := omega) only [pprPreN, unlU3, uppQN, unlU2, unlU1, ppPostN,
        testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
        testBit_posSetN_off _ _ _ _ _ _ _ q hq, unlP_band G z, unlP_other G z hq,
        getRegN_setRegN_off, getRegN_posSetN_addr G, unlP_getRegN G z, testBit_ppWordN]

/-- the high release admits the word after the low release -/
theorem unl_adm5 (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    pprPreN (ab + kL) ph kH (cb + W + pprM kL) (unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T z)
      = unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T z := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    have o2 := out_of_ne (fun S hS ↦ hhi j hj S hS)
    have o3 := hcb j hj
    simp (disch := omega) only [pprPreN, testBit_setRegN_out]
  · push Not at hq
    rcases unl_regions G q with h | h | h | h | h | h <;>
      simp (disch := omega) only [pprPreN, unlU4, pprQ, unlU3, uppQN, unlU2, unlU1, ppPostN,
        testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
        testBit_posSetN_off _ _ _ _ _ _ _ q hq, unlP_band G z, unlP_other G z hq,
        getRegN_setRegN_off, getRegN_posSetN_addr G, unlP_getRegN G z, testBit_ppWordN]

/-- after the five rows: both bands, every position wire and every record clear -/
theorem unl_final (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) (z : Nat) :
    unlU5 W pb ps sl ss w kL kH ab pl ph tOff cb T z =
      setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb (cb + W + pprM kL + pprM kH - cb) 0 := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    have o1 := out_of_ne (fun S hS ↦ hlo j hj S hS)
    have o2 := out_of_ne (fun S hS ↦ hhi j hj S hS)
    have o3 := hcb j hj
    simp (disch := omega) only [unlU5, unlU4, pprQ, unlU3, uppQN, unlQN, testBit_setRegN_out,
      testBit_posSetN_at _ _ _ _ _ _ _ _ hinj hj, Nat.zero_testBit]
  · push Not at hq
    rcases unl_regions G q with h | h | h | h | h | h <;>
      simp (disch := omega) only [unlU5, unlU4, pprQ, unlU3, uppQN, unlU2, unlU1, ppPostN, unlQN,
        testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
        testBit_posSetN_off _ _ _ _ _ _ _ q hq, unlP_other G z hq]

theorem unl_lt (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb) {z : Nat} (hz : z < 2 ^ dim) :
    unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim ∧
    unlU1 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim ∧
    unlU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim ∧
    unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim ∧
    unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  have h0 : unlPreN W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim :=
    posSetN_lt (setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega)) hdim
  have h1 : unlU1 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim :=
    setRegN_lt h0 (by omega)
  have h2 : unlU2 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim :=
    setRegN_lt h1 (by omega)
  have h3 : unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T z < 2 ^ dim :=
    setRegN_lt (posSetN_lt h2 hdim) (by omega)
  exact ⟨h0, h1, h2, h3, setRegN_lt (setRegN_lt h3 (by omega)) (by omega)⟩

/-- the low release row, from the retained state after the phase-up (its records forgotten) -/
theorem unl_release_low (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb)
    (C4 : BaseCom dim)
    (h4 : MargAction C4 (pprPreN ab pl kL (cb + W))
      (restWires dim (gapWires dim (cb + W) (cb + W + pprM kL)))
      (fun z ↦ setRegN (pprQ pl kL z) (cb + W) (cb + W + pprM kL - (cb + W)) 0))
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (α : Nat → ℂ)
    (hret : forgetRest dim (restWires dim (gapWires dim cb (cb + W))) ρ =
      wordKet dim (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T) α *
        (wordKet dim (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T) α)ᴴ) :
    forgetRest dim (restWires dim (gapWires dim (cb + W) (cb + W + pprM kL)) ++
      restWires dim (gapWires dim cb (cb + W))) (c_eval C4 ρ) =
      wordKet dim (unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T) α *
        (wordKet dim (unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T) α)ᴴ := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  have hR3 : ∀ w' ∈ restWires dim (gapWires dim cb (cb + W)), cb ≤ w' ∧ w' < cb + W :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have hR4 : ∀ w' ∈ restWires dim (gapWires dim (cb + W) (cb + W + pprM kL)),
      cb + W ≤ w' ∧ w' < cb + W + pprM kL :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  exact h4.afterS (fun x ↦ pprPreN ab pl kL (cb + W) x = x) (gapRest_lt (by omega))
    (gapRest_lt (by omega))
    (fun w' hw' ↦ by
      have := hR3 w' hw'
      exact pprPre_frame (fun j hj ↦ by omega) (by omega) (by omega))
    (fun _ _ hx ↦ hx)
    (fun x _ _ w' hw' ↦ by
      have := hR3 w' hw'
      simp (disch := omega) only [pprQ, testBit_setRegN_out])
    (fun x _ _ ↦ by simp only [pprQ, clrN_setRegN_zero])
    (fun x _ _ w' hw' ↦ by
      have := hR4 w' hw'
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
    ρ hρ α (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T)
    (fun z hz ↦ ⟨(unl_lt G hz).2.2.2.1, unl_adm4 G z⟩) hret

/-- **The two release rows**, from the retained state after the phase-up (its records
forgotten) to the row's output. -/
theorem unl_release_tail (G : UNLGeom dim W pb ps sl ss w kL kH ab pl ph cb)
    (C4 C5 : BaseCom dim)
    (h4 : MargAction C4 (pprPreN ab pl kL (cb + W))
      (restWires dim (gapWires dim (cb + W) (cb + W + pprM kL)))
      (fun z ↦ setRegN (pprQ pl kL z) (cb + W) (cb + W + pprM kL - (cb + W)) 0))
    (h5 : MargAction C5 (pprPreN (ab + kL) ph kH (cb + W + pprM kL))
      (restWires dim (gapWires dim (cb + W + pprM kL) (cb + W + pprM kL + pprM kH)))
      (fun z ↦ setRegN (pprQ ph kH z) (cb + W + pprM kL)
        (cb + W + pprM kL + pprM kH - (cb + W + pprM kL)) 0))
    (ρ : DensityMat dim) (hρ : ρ.PosSemidef) (α : Nat → ℂ)
    (hret : forgetRest dim (restWires dim (gapWires dim cb (cb + W))) ρ =
      wordKet dim (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T) α *
        (wordKet dim (unlU3 W pb ps sl ss w kL kH ab pl ph tOff cb T) α)ᴴ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + W + pprM kL + pprM kH)))
      (c_eval C5 (c_eval C4 ρ)) =
      wordKet dim (fun z ↦ setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
          (cb + W + pprM kL + pprM kH - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
          (cb + W + pprM kL + pprM kH - cb) 0) α)ᴴ := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ :=
    G
  have := Nat.two_pow_pos kL
  have := Nat.two_pow_pos kH
  have hR3 : ∀ w' ∈ restWires dim (gapWires dim cb (cb + W)), cb ≤ w' ∧ w' < cb + W :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have hR4 : ∀ w' ∈ restWires dim (gapWires dim (cb + W) (cb + W + pprM kL)),
      cb + W ≤ w' ∧ w' < cb + W + pprM kL :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have hR5 : ∀ w' ∈ restWires dim (gapWires dim (cb + W + pprM kL) (cb + W + pprM kL + pprM kH)),
      cb + W + pprM kL ≤ w' ∧ w' < cb + W + pprM kL + pprM kH :=
    fun w' hw' ↦ (mem_gapRest (by omega) w').mp hw'
  have s4 := unl_release_low G C4 h4 ρ hρ α hret
  have hρ4 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving C4 _ hρ
  have s5 := h5.afterS (fun x ↦ pprPreN (ab + kL) ph kH (cb + W + pprM kL) x = x)
    (gapRest_lt (by omega))
    (fun w' hw' ↦ by
      rcases List.mem_append.mp hw' with h | h
      · have := hR4 w' h; omega
      · have := hR3 w' h; omega)
    (fun w' hw' ↦ by
      have hw : cb ≤ w' ∧ w' < cb + W + pprM kL := by
        rcases List.mem_append.mp hw' with h | h
        · have := hR4 w' h; omega
        · have := hR3 w' h; omega
      exact pprPre_frame (fun j hj ↦ by omega) (by omega) (by omega))
    (fun _ _ hx ↦ hx)
    (fun x _ _ w' hw' ↦ by
      have hw : cb ≤ w' ∧ w' < cb + W + pprM kL := by
        rcases List.mem_append.mp hw' with h | h
        · have := hR4 w' h; omega
        · have := hR3 w' h; omega
      simp (disch := omega) only [pprQ, testBit_setRegN_out])
    (fun x _ _ ↦ by simp only [pprQ, clrN_setRegN_zero])
    (fun x _ _ w' hw' ↦ by
      have := hR5 w' hw'
      simp (disch := omega) only [testBit_setRegN_in, Nat.zero_testBit])
    _ hρ4 α (unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T)
    (fun z hz ↦ ⟨(unl_lt G hz).2.2.2.2, unl_adm5 G z⟩) s4
  have hfun : (fun z ↦ setRegN (pprQ ph kH (unlU4 W pb ps sl ss w kL kH ab pl ph tOff cb T z))
      (cb + W + pprM kL) (cb + W + pprM kL + pprM kH - (cb + W + pprM kL)) 0) =
      (fun z ↦ setRegN (unlQN W pb ps sl ss kL kH pl ph z) cb
        (cb + W + pprM kL + pprM kH - cb) 0) :=
    funext (fun z ↦ unl_final (T := T) (tOff := tOff) (ab := ab) (w := w) G z)
  rw [forgetRest_perm dim (gapRest_split3 (a := cb) (b := cb + W) (c := cb + W + pprM kL)
      (by omega) (by omega) (by omega) hcbd), s5, hfun]

end UnlChain

end FormalRV.Audit.SharedGadgets.FullState
