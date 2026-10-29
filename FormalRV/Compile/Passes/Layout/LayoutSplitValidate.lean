import FormalRV.Compile.Passes.Layout.LayoutSplit
import FormalRV.Compile.Passes.Validate.Validate

/-!
# Translation validation through S6 and S7: summaries

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.4.

A gadget's summary through the two stages is resolution's and allocation's (`SEntry`: `RSum`,
`ASum`), and `Lays` sees their combination (`toG`, `combine`). `agreeB` checks that the two halves
agree (`sumAgree_of`, `sumsAgree_of`). `LayoutSplitValidateM` validates whole programs through the
two stages over a family table (`validateProgramSplit`, `compile_sound_program_split`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.SplitValidate

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.QecSemantics (Model Env run State)
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.Passes.Resolve (Def DEntry RSum RRec RState)
open FormalRV.Compile.Passes.Allocate (Interp ASum AState)
open FormalRV.Compile.Passes.Bridge (combine SumAgree SumsAgree)

/-! ## §1. One unit through both stages -/

variable (fam : String) (π : Protocol) (nchecks : Nat)

/-- A gadget summarised by both stages. -/
abbrev SEntry := String × RSum × ASum

def toG (e : SEntry) : String × GSum := (e.1, combine e.2.1 e.2.2)

def rsumsOf (entries : List SEntry) (g : String) : Option RSum :=
  (entries.find? (·.1 == g)).map (·.2.1)

def asumsOf (entries : List SEntry) (g : String) : Option ASum :=
  (entries.find? (·.1 == g)).map (·.2.2)

/-- The binders of the families among a gadget's final bindings. -/
def famsOf (recs : List DEntry) : List String :=
  recs.filterMap fun e ↦ match e with
    | .family _ x _ _ _ => some x
    | _ => none

/-- The two halves of an entry agree (`SumAgree`), decided. -/
def agreeB (e : SEntry) : Bool :=
  decide (e.2.2.params = e.2.1.params) && (famsOf e.2.1.recs).all e.2.2.famBinders.contains &&
    decide (e.2.1.recur.map (fun rr ↦ (rr.rank, rr.children, rr.pbar)) =
      e.2.2.recur.map (fun ri ↦ (ri.rank, ri.children, ri.pbar)))

theorem sumAgree_of {e : SEntry} (h : agreeB e = true) : SumAgree e.2.1 e.2.2 := by
  simp only [agreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨hp, hf⟩, hr⟩ := h
  refine ⟨hp, ?_, hr⟩
  intro d hd s x lo hi dd hdd
  apply hf
  simp only [famsOf, List.mem_filterMap]
  exact ⟨d, hd, by rw [hdd]⟩

theorem find_toG (entries : List SEntry) (g : String) :
    sumsOf (entries.map toG) g = (entries.find? (·.1 == g)).map (fun e ↦ combine e.2.1 e.2.2) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
      simp only [sumsOf, List.map_cons, List.find?_cons, toG] at ih ⊢
      by_cases he : (e.1 == g) = true
      · simp [he]
      · simp only [he] at ih ⊢
        exact ih

theorem sumsAgree_of {entries : List SEntry} (h : entries.all agreeB = true) :
    SumsAgree (sumsOf (entries.map toG)) (rsumsOf entries) (asumsOf entries) := by
  intro g
  rw [find_toG]
  cases hf : entries.find? (·.1 == g) with
  | none => exact Or.inl ⟨by simp, by simp [rsumsOf, hf], by simp [asumsOf, hf]⟩
  | some e =>
      exact Or.inr ⟨e.2.1, e.2.2, by simp [rsumsOf, hf], by simp [asumsOf, hf],
        sumAgree_of (List.all_eq_true.mp h e (List.mem_of_find?_eq_some hf)), rfl⟩

end FormalRV.Compile.Passes.SplitValidate
