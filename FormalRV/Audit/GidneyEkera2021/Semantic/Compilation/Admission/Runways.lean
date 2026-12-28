import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Contracts

/-!
# GE2021 admission: the runway gadgets

A work register holds `P = ⌈bits / gSep⌉` pieces of `pieceLen = gSep + cm` wires, then `P` carry
wires (`regW`); the lookup output area, which the fold and the runway adder share as scratch, has
`P` blocks of `pieceLen + 1` wires.  This module admits the
gadgets that build, fold, unfold and read that layout: the runway insertion of the coset
preparation (`geShiftUp`, `geSubRunway`, `geInsertRunway(s)`, `gePrepareRunways`), the folds
around each multiply-add (`geFoldOne`, `geUnfoldOne`, `geFoldRunways`, `geUnfoldRunways`), and the
window copy from the folded register (`geCopyFoldedWindow`).

The obligations are linear in the formals and the loop index, with products `p · pieceLen`,
`gSep · p`, `cm · p` and `P · pieceLen` as atoms; the `piece_*` facts relate them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission FormalRV.Audit.SharedGadgets.Admission
open FormalRV.Audit.GidneyEkera2021.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-! ## Piece arithmetic -/

/-- A piece below the last is followed by a whole piece. -/
theorem piece_step {p P : Nat} (L : Nat) (h : p < P) : p * L + L ≤ L * P := by
  have := Nat.mul_le_mul_right L (show p + 1 ≤ P by omega)
  rw [Nat.succ_mul, Nat.mul_comm P L] at this
  exact this

theorem piece_step' {p P : Nat} (L : Nat) (h : p < P) : L * p + L ≤ L * P := by
  rw [Nat.mul_comm L p]; exact piece_step L h

/-- The register width, split into its data pieces and carry wires. -/
theorem reg_split (P L : Nat) : P * (L + 1) = L * P + P := by ring

/-- `P` pieces cover the `bits` data wires. -/
theorem pieces_cover {b g : Nat} (hg : 0 < g) : b ≤ g * ((b + g - 1) / g) := by
  have h1 := Nat.div_add_mod (b + g - 1) g
  have h2 := Nat.mod_lt (b + g - 1) hg
  omega

/-- …and not by a whole piece more. -/
theorem pieces_tight {b g : Nat} (_hg : 0 < g) : g * ((b + g - 1) / g) ≤ b + g - 1 := by
  have h1 := Nat.div_add_mod (b + g - 1) g
  omega

/-- There is a piece when there are data wires. -/
theorem pieces_pos {b g : Nat} (hb : 0 < b) (hg : 0 < g) : 1 ≤ (b + g - 1) / g :=
  Nat.div_pos (by omega) hg

/-- The offsets of the `p`-th runway insertion, `p + 1 < P`. -/
theorem insert_facts {p P g c b : Nat} (hp : p + 1 < P) (hg : 0 < g) (hP : g * P ≤ b + g - 1) :
    (p + 1) * (g + c) = p * (g + c) + g + c ∧
      P * (g + c) = (p + 1) * (g + c) + (P - p - 1) * g + (P - p - 1) * c ∧
      c ≤ (P - p - 1) * c ∧ (P - p - 1) * g + 1 ≤ b := by
  obtain ⟨q, rfl⟩ : ∃ q, P = p + 1 + q := ⟨P - p - 1, by omega⟩
  have e : p + 1 + q - p - 1 = q := by omega
  have hq : 1 ≤ q := by omega
  simp only [e]
  have h1 : g * (p + 1 + q) = q * g + g * (p + 1) := by ring
  have h2 : g ≤ g * (p + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by ring, by ring, by nlinarith, by omega⟩

/-- The offsets of the `k`-th fold, `k + 1 < P`. -/
theorem fold_facts {k P L : Nat} (hk : k + 1 < P) :
    (k + 1) * L = k * L + L ∧ P * (L + 1) = P * L + P ∧
      k * (L + 1) = k * L + k ∧ k * L + 2 * L ≤ P * L := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  have := Nat.mul_le_mul_right L (show k + 2 ≤ P by omega)
  nlinarith

/-- A block below the last is followed by a whole block. -/
theorem mul_succ_le {X P M : Nat} (h : X < P - 1) : X * M + M ≤ (P - 1) * M := by
  have := Nat.mul_le_mul_right M (show X + 1 ≤ P - 1 by omega)
  rw [Nat.succ_mul] at this
  exact this

/-- A data wire of the folded register below the last piece: piece `x / g`, offset `x % g`. -/
theorem folded_data {x g L P : Nat} (hg : 0 < g) (hgL : g ≤ L) (hx : x < (P - 1) * g) :
    x / g * L + x % g < (P - 1) * L := by
  have h1 : x / g < P - 1 := (Nat.div_lt_iff_lt_mul hg).mpr hx
  have h2 := mul_succ_le (M := L) h1
  have h3 := Nat.mod_lt x hg
  omega

/-- The register width, as the pieces below the last, the last, and the carry wires. -/
theorem reg_blocks {P L : Nat} (hP : 1 ≤ P) :
    P * (L + 1) = (P - 1) * L + L + P ∧ P * L = (P - 1) * L + L := by
  obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor <;> ring

/-- An output-area position of a word `j < g·P`: block `j / g` of `L + 1` wires, offset `j % g`. -/
theorem runway_pos_lt {g L P j : Nat} (hg : 0 < g) (hgL : g ≤ L) (hj : j < g * P) :
    (L + 1) * (j / g) + j % g < P * (L + 1) := by
  have h1 : j / g < P := (Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.mul_comm]; exact hj)
  have h2 := Nat.mul_le_mul_left (L + 1) (show j / g + 1 ≤ P by omega)
  have h3 := Nat.mod_lt j hg
  have h4 : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
  rw [Nat.mul_succ] at h2
  omega

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

theorem ok_shiftUp : GadgetOK Q D ae "geShiftUp" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_subRunway : GadgetOK Q D ae "geSubRunway" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_foldOne : GadgetOK Q D ae "geFoldOne" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_unfoldOne : GadgetOK Q D ae "geUnfoldOne" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_insertRunway : GadgetOK Q D ae "geInsertRunway" := by
  gadget_intro
  obtain ⟨rfl, hp, hc, hg, hr, ha, hd⟩ := hpre
  have hP : lk "gSep" * ((lk "bits" + lk "gSep" - 1) / lk "gSep") ≤ lk "bits" + lk "gSep" - 1 :=
    pieces_tight hg
  obtain ⟨f1, f2, f3, f4⟩ := insert_facts (p := lk "p")
    (P := (lk "bits" + lk "gSep" - 1) / lk "gSep") (g := lk "gSep") (c := lk "cm") (b := lk "bits")
    hp hg hP
  simp [AdmitL, AdmitI, nexpr_eval]
  rcases hd with hd | hd <;> auto_adm

theorem ok_insertRunways : GadgetOK Q D ae "geInsertRunways" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_prepareRunways : GadgetOK Q D ae "gePrepareRunways" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_foldRunways : GadgetOK Q D ae "geFoldRunways" := by
  gadget_intro
  obtain ⟨rfl, hg, hgL, hR, hO⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro k hk
  obtain ⟨f1, f2, f3, f4⟩ :=
    fold_facts (L := lk "pieceLen") (show k + 1 < (lk "bits" + lk "gSep" - 1) / lk "gSep" by omega)
  auto_adm

theorem ok_unfoldRunways : GadgetOK Q D ae "geUnfoldRunways" := by
  gadget_intro
  obtain ⟨rfl, hg, hgL, hR, hO⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro k hk
  obtain ⟨f1, f2, f3, f4⟩ :=
    fold_facts (L := lk "pieceLen") (show k + 1 < (lk "bits" + lk "gSep" - 1) / lk "gSep" by omega)
  auto_adm

include hQD in
theorem ok_copyFolded : GadgetOK Q D ae "geCopyFoldedWindow" := by
  gadget_intro
  obtain ⟨rfl, hb, hg, hgL, hR, ha, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  have hP1 := pieces_pos hb hg
  -- the piece count is named by `simp`: `generalize … at *` reports an ill-typed result on it
  obtain ⟨P, hP⟩ : ∃ P, (lk "bits" + lk "gSep" - 1) / lk "gSep" = P := ⟨_, rfl⟩
  simp only [hP] at *
  clear hP
  generalize lk "gSep" = g at *
  generalize lk "pieceLen" = L at *
  generalize lk "wMul" = w at *
  generalize lk "k" = k at *
  obtain ⟨hreg, hPL⟩ := reg_blocks (L := L) hP1
  have hk : (k + 1) * w = k * w + w := by ring
  have hg1 : (P - 1) * (g + 1) = (P - 1) * g + (P - 1) := by ring
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hx : k * w + j < (P - 1) * g ∧ j < w := by split_ifs at hj <;> omega
    have := folded_data hg hgL hx.1
    obl
  · have hx : (P - 1) * g ≤ (if k * w < (P - 1) * g then (P - 1) * g else k * w) + j ∧
        (if k * w < (P - 1) * g then (P - 1) * g else k * w) + j < (P - 1) * g + L ∧
        k * w ≤ (if k * w < (P - 1) * g then (P - 1) * g else k * w) + j ∧
        (if k * w < (P - 1) * g then (P - 1) * g else k * w) + j < k * w + w := by
      split_ifs at hj ⊢ <;> omega
    generalize (if k * w < (P - 1) * g then (P - 1) * g else k * w) = lo at *
    obl
  · generalize hlo : (if k * w < (P - 1) * g + L then (P - 1) * g + L else k * w) = lo at *
    have hx : (P - 1) * g + L ≤ lo + j ∧ lo + j < (P - 1) * g + L + (P - 1) ∧ k * w ≤ lo + j ∧
        lo + j < k * w + w := by
      split_ifs at hj hlo <;> omega
    obl

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
