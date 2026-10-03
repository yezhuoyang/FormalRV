import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareMaskedPhaseConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4StepChannel

/-! Each fourth-loop vent call and its conditional fold consume the actual masked-phase row. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4PhaseConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCZ
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepLowering HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout)
open HoareLoop4StepChannel (ventSign cif_deterministic)
open HoareLoop1Coherent (superOf_congr_amp)
open TransplantedLeafSpecs TransplantedLeafSpecs.Row
open GidneyEkera2021.HoareMaskedPhaseFlips (Values names)

def values (v : String → Nat) (base b : Nat) : String → Nat
  | "dim" => v "dim"
  | "kL" => half v
  | "kH" => rest v
  | "ppLow" => v "ppBase"
  | "ppHigh" => v "ppBase" + 2 ^ half v
  | "tOff" => base + b * 2 ^ half v
  | _ => 0

noncomputable def context (c : Ctx) (v : String → Nat) (base b : Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("kL", (half v : ℂ)), ("kH", (rest v : ℂ)),
      ("ppLow", (v "ppBase" : ℂ)), ("ppHigh", (v "ppBase" + 2 ^ half v : Nat)),
      ("tOff", (base + b * 2 ^ half v : Nat))] ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) (base b : Nat) :
    Values (context c v base b) (values v base b) := by
  intro n hn
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [context, values, Ctx.lookupVar]

theorem requires_of_layout (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (base b : Nat) :
    SProp'.holds gDefsHere (F + 1) (context c v base b) g25MaskedPhaseFlipsReq.requires := by
  have hv := context_values c v base b
  have va (n : String) (hn : n ∈ names) :=
    valN_var gDefsHere (F + 1) (context c v base b) n (values v base b n) (hv n hn)
  have vpL := valN_pow gDefsHere (F + 1) (context c v base b) (.lit 2) (.var "kL")
    2 (half v) (valN_lit _ _ _ _) (va _ (by simp [names]))
  have vpH := valN_pow gDefsHere (F + 1) (context c v base b) (.lit 2) (.var "kH")
    2 (rest v) (valN_lit _ _ _ _) (va _ (by simp [names]))
  have hg := split_geo v h
  have hd := h.band_dim
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨holds_lt _ _ _ _ _ 0 (half v) (valN_lit _ _ _ _)
    (va _ (by simp [names])) h.half_pos,
    holds_lt _ _ _ _ _ 0 (rest v) (valN_lit _ _ _ _)
      (va _ (by simp [names])) h.rest_pos, ?_, ?_⟩
  · exact holds_le _ _ _ _ _ (v "ppBase" + 2 ^ half v) (v "ppBase" + 2 ^ half v)
      (valN_add _ _ _ _ _ _ _ (va _ (by simp [names])) vpL)
      (va _ (by simp [names])) le_rfl
  · exact holds_le _ _ _ _ _ (v "ppBase" + 2 ^ half v + 2 ^ rest v) (v "dim")
      (valN_add _ _ _ _ _ _ _ (va _ (by simp [names])) vpH)
      (va _ (by simp [names])) (by omega)

noncomputable def command (v : String → Nat) (tb : Nat → Nat) (base b : Nat) :
    BaseCom (v "dim") :=
  GidneyEkera2021.SemanticProof.mpfCom (v "dim")
    (fun lo hi ↦ (tb (base + b * 2 ^ half v + lo)).testBit hi)
    (v "ppBase") (v "ppBase" + 2 ^ half v) (2 ^ half v) (2 ^ rest v)

theorem sign_value (v : String → Nat) (tb : Nat → Nat) (base b : Nat) (f : Nat → Bool) :
    GidneyEkera2021.HoareMaskedPhaseFamily.sign (values v base b) tb
      (GidneyEkera2021.HoareMaskedPhaseConsume.canonical (values v base b) f) =
        ventSign v tb base b f := by
  exact HoareMaskedPhaseConsume.sign_value (values v base b) tb f

theorem vent_step (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ)) (base b : Nat)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (Fl : ι → Nat → Bool)
    (callee : Block g25MaskedPhaseFlipsReq gDefsHere (F + 1)
      (context c v base b) (v "dim") (command v tb base b)) :
    c_eval (command v tb base b) (superOf (v "dim") S α Fl) =
      superOf (v "dim") S (fun x ↦ α x * ventSign v tb base b (Fl x)) Fl := by
  have he := HoareMaskedPhaseConsume.row_on_superposition F (context c v base b)
    (values v base b) (context_values c v base b) tb ht
    (requires_of_layout F c v h base b) S α Fl (command v tb base b) callee
  simpa only [sign_value] using he

theorem vent_fold (Fu : Nat) (c : Ctx) (v : String → Nat) (h : Layout v) (tb : Nat → Nat)
    (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
    (rec base : Nat) (hr : rec + (v "f" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (Fl : ι → Nat → Bool) (record : Nat → Bool)
    (hF : ∀ x ∈ S, ∀ b < v "f" + 1, Fl x (rec + b) = record b)
    (callees : ∀ b < v "f" + 1, Block g25MaskedPhaseFlipsReq gDefsHere (Fu + 1)
      (context c v base b) (v "dim") (command v tb base b)) :
    ∀ n, n ≤ v "f" + 1 →
      c_eval ((List.range n).foldl (fun acc b ↦ Com.useq acc (phaseCell v tb rec base b))
        Com.cskip) (superOf (v "dim") S α Fl) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range n,
        if record b then ventSign v tb base b (Fl x) else 1) Fl := by
  intro n hn
  apply range_phase_family
  intro b hb β
  rw [phaseCell,
    cif_deterministic (v "dim") S β Fl (rec + b) (by omega) _ _ (record b)
      (fun x hx ↦ hF x hx b (by omega))]
  cases he : record b with
  | false => simp [c_eval_skip]
  | true =>
    simp only [if_true]
    exact vent_step Fu c v h tb ht base b S β Fl (callees b (by omega))

#verify_clean context_values
#verify_clean requires_of_layout
#verify_clean sign_value
#verify_clean vent_step
#verify_clean vent_fold

end FormalRV.Audit.Gidney2025.HoareLoop4PhaseConsume
