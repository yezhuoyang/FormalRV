import FormalRV.Audit.AliceBob.Semantic.Bindings.Source
import FormalRV.Audit.Gidney2025.Semantic.Bindings.Elaboration
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapFullRow
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohBranch
import FormalRV.Verifier.ProofGate

/-!
# The one-bit swap of `abOnePrime`

`abOnePrime` calls `accYSwapG(1, a, 3, b, 3)`: Gidney2025's swap gadget at one bit, which exchanges
the two wires `a` and `b`. This module gives that call as a stage of the branch invariant.

- `swapCom dim a b` is Gidney2025's lowered swap command at `bits = 1`, `aBase = a`, `yBase = b`
  and both strides `3`. The call lowers to it in the program's own gadget table `abGadgets`, at any
  argument expressions with these values (`swap_call_lower`) and at the literal arguments
  (`swap_lower`): `accYSwapG` and its callee `cxCascade` are Gidney2025's gadgets, so the call
  elaborates as in Gidney2025's table (`ab_g25_elab`) and lowers by `gidney_lower`.
- `swapLab a b f` is the label `f` with its values at `a` and `b` exchanged. On every pair of basis
  labels the command exchanges the two wires of both labels (`swap_pair`); this is Gidney2025's
  `swap_pairAction`, the composition of the three parsed `cxCascade` rows, read on labels. No
  record is written and no phase is gained.
- `swap_stage`: for two distinct wires below `dim` that are neither records `W` nor forgotten
  wires `B`, the command carries the branch invariant `BrInv W B S amp lab` to the invariant with
  the same records, the same forgotten wires and the same amplitudes, at the labels
  `swapLab a b (lab m x)`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.Audit.Shared
open Matrix FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.GenvCongr (callNames)
open FormalRV.Audit.Gidney2025.ResourceProof (elab_call_lit_args)
open FormalRV.Audit.Gidney2025.HoareLoop3Coherent (BrInv brInv_congr stage_plain)

/-! ### The command and its lowering -/

/-- the formals of `accYSwapG` at the call that exchanges the wires `a` and `b` -/
def swapVals (dim a b : Nat) : String → Nat
  | "dim" => dim
  | "bits" => 1
  | "aBase" => a
  | "aStride" => 3
  | "yBase" => b
  | "yStride" => 3
  | _ => 0

/-- the lowered swap of the wires `a` and `b`: Gidney2025's swap command at one bit -/
noncomputable def swapCom (dim a b : Nat) : BaseCom dim :=
  HoareSwapContracts.command (swapVals dim a b)

/-- The call of `accYSwapG` at arguments with the values `1, a, 3, b, 3` lowers, in the program's
gadget table, to the swap command of the wires `a` and `b`. -/
theorem swap_call_lower (G : Nat) (aenv : ArrEnv) (env : VarEnv) (dim a b : Nat)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = [1, a, 3, b, 3]) :
    (elabAt abGadgets aenv (G + 6) env (.call "accYSwapG" args .idM)).toBaseCom aenv dim env 0 =
      some (swapCom dim a b) := by
  rw [ab_g25_elab aenv (G + 6) env _ (by
    intro x hx
    simp [callNames, FormalRV.QParamSpec.GenvCongr.resolved, isRev, dropRev] at hx
    subst hx
    decide)]
  rw [elab_call_lit_args (n := "accYSwapG") (aenv := aenv) (f := G + 5) (env := env) rfl args rfl,
    show args.map (fun e ↦ GExpr.lit (e.eval env aenv)) = [1, a, 3, b, 3].map GExpr.lit by
      rw [← he, List.map_map]; rfl]
  exact HoareSwapContracts.gidney_lower G (swapVals dim a b) aenv env

/-- The literal call `accYSwapG(1, a, 3, b, 3)` lowers, in the program's gadget table, to the swap
command of the wires `a` and `b`. -/
theorem swap_lower (G : Nat) (aenv : ArrEnv) (env : VarEnv) (dim a b : Nat) :
    (elabAt abGadgets aenv (G + 6) env
      (.call "accYSwapG" [.lit 1, .lit a, .lit 3, .lit b, .lit 3] .idM)).toBaseCom
        aenv dim env 0 = some (swapCom dim a b) :=
  swap_call_lower G aenv env dim a b _ rfl

/-! ### The exchanged label -/

/-- the label `f` with its values at the wires `a` and `b` exchanged -/
def swapLab (a b : Nat) (f : Nat → Bool) (q : Nat) : Bool :=
  if q = a then f b else if q = b then f a else f q

/-- the exchanged label at `a` is the label at `b` -/
theorem swapLab_left (a b : Nat) (f : Nat → Bool) : swapLab a b f a = f b := ite_eq_left rfl

/-- the exchanged label at `b` is the label at `a` -/
theorem swapLab_right (a b : Nat) (f : Nat → Bool) : swapLab a b f b = f a := by
  unfold swapLab
  by_cases h : b = a
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_left rfl]

/-- the exchanged label at any other wire is the label -/
theorem swapLab_off {a b q : Nat} (f : Nat → Bool) (ha : q ≠ a) (hb : q ≠ b) :
    swapLab a b f q = f q := by
  rw [swapLab, ite_eq_right ha, ite_eq_right hb]

/-- exchanging the two wires twice gives the label back -/
theorem swapLab_swapLab (a b : Nat) (f : Nat → Bool) : swapLab a b (swapLab a b f) = f := by
  funext q
  by_cases h1 : q = a
  · rw [h1, swapLab_left, swapLab_right]
  · by_cases h2 : q = b
    · rw [h2, swapLab_right, swapLab_left]
    · rw [swapLab_off _ h1 h2, swapLab_off _ h1 h2]

/-! ### The pair action -/

/-- the cascade geometry of the one-bit swap of two distinct wires below `dim` -/
theorem swap_geometry {dim a b : Nat} (hab : a ≠ b) (ha : a < dim) (hb : b < dim) :
    Gidney2025.HoareCascadeContract.Geometry (HoareSwapContracts.forward (swapVals dim a b)) := by
  refine ⟨by show 0 < 3; omega, by show 0 < 3; omega, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i j hi hj ↦ ?_⟩
  · change i < 1 at hi
    change a + 3 * i < dim
    omega
  · change i < 1 at hi
    change b + 3 * i < dim
    omega
  · change i < 1 at hi
    change j < 1 at hj
    change a + 3 * i ≠ b + 3 * j
    omega

/-- the one-bit swap word exchanges the bits `a` and `b` of a word and keeps every other bit -/
theorem swapWord_testBit {dim a b : Nat} (hab : a ≠ b) (ha : a < dim) (hb : b < dim) (w : Nat) :
    (FormalRV.Audit.Shared.FullState.swapRegSN w a 3 b 3 1).testBit a = w.testBit b ∧
    (FormalRV.Audit.Shared.FullState.swapRegSN w a 3 b 3 1).testBit b = w.testBit a ∧
    ∀ q, q ≠ a → q ≠ b → (FullState.swapRegSN w a 3 b 3 1).testBit q = w.testBit q := by
  have t := HoareSwapFullRow.swap_testBit (swapVals dim a b) (swap_geometry hab ha hb) w
  refine ⟨t.1 0 Nat.one_pos, t.2.1 0 Nat.one_pos, fun q h1 h2 ↦ t.2.2 q ⟨fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩⟩
  · change i < 1 at hi
    change q ≠ a + 3 * i
    omega
  · change i < 1 at hi
    change q ≠ b + 3 * i
    omega

/-- the swap word of a label's word is the word of the exchanged label -/
theorem swapWord_label {dim a b : Nat} (hab : a ≠ b) (ha : a < dim) (hb : b < dim)
    (f : Nat → Bool) :
    WordContract.word dim (FormalRV.Audit.Shared.FullState.swapRegSN (bitWord f dim) a 3 b 3 1) =
      f_to_vec dim (swapLab a b f) := by
  unfold FormalRV.Audit.Shared.WordContract.word
  apply f_to_vec_congr
  intro q hq
  obtain ⟨t1, t2, t3⟩ := swapWord_testBit hab ha hb (bitWord f dim)
  by_cases h1 : q = a
  · rw [h1, t1, swapLab_left, testBit_bitWord f dim b hb]
  · by_cases h2 : q = b
    · rw [h2, t2, swapLab_right, testBit_bitWord f dim a ha]
    · rw [t3 q h1 h2, swapLab_off f h1 h2, testBit_bitWord f dim q hq]

/-- The swap command, on every pair of basis labels, exchanges the wires `a` and `b` of both
labels. -/
theorem swap_pair (dim a b : Nat) (hab : a ≠ b) (ha : a < dim) (hb : b < dim)
    (f g : Nat → Bool) :
    c_eval (swapCom dim a b) (outerOf dim f g) =
      outerOf dim (swapLab a b f) (swapLab a b g) := by
  have hw (f : Nat → Bool) : f_to_vec dim f = WordContract.word dim (bitWord f dim) := by
    unfold FormalRV.Audit.Shared.WordContract.word
    exact f_to_vec_congr dim _ _ (fun q hq ↦ (testBit_bitWord f dim q hq).symm)
  have hp := HoareSwapFullRow.swap_pairAction 0 {} (swapVals dim a b)
    (swap_geometry hab ha hb) (bitWord f dim) (bitWord g dim) (bitWord_lt f dim)
    (bitWord_lt g dim)
  unfold outerOf
  rw [hw f, hw g, ← swapWord_label hab ha hb f, ← swapWord_label hab ha hb g]
  exact hp

/-! ### The swap as a stage of the branch invariant -/

/-- The swap of two distinct wires below `dim`, neither a record of `W` nor a forgotten wire of
`B`, as a stage of the branch invariant: the records, the forgotten wires and the amplitudes are
kept, and every label has its values at the two wires exchanged. -/
theorem swap_stage {dim : Nat} {ι : Type} (a b : Nat) (hab : a ≠ b) (ha : a < dim) (hb : b < dim)
    (W B : List Nat) (hW : ∀ w ∈ W, w < dim) (hB : ∀ w ∈ B, w < dim)
    (hWB : ∀ w ∈ B, ∀ q ∈ W, q ≠ w)
    (haW : a ∉ W) (hbW : b ∉ W) (haB : a ∉ B) (hbB : b ∉ B)
    (S : Finset ι) (amp : Nat → ι → ℂ) (lab : Nat → ι → Nat → Bool) (rho : DensityMat dim)
    (I : BrInv W B S amp lab rho) :
    BrInv W B S amp (fun m x ↦ swapLab a b (lab m x)) (c_eval (swapCom dim a b) rho) := by
  have hoff (L : List Nat) (haL : a ∉ L) (hbL : b ∉ L) (f : Nat → Bool) (w : Nat)
      (hw : w ∈ L) : swapLab a b f w = f w :=
    swapLab_off f (fun e ↦ haL (e ▸ hw)) (fun e ↦ hbL (e ▸ hw))
  have I1 := stage_plain W B [] hW hB (fun w hw ↦ absurd hw List.not_mem_nil) hWB
    (fun w hw ↦ absurd hw List.not_mem_nil) S amp lab rho I (fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) (swapCom dim a b) (fun _ ↦ 1) (swapLab a b)
    (fun f _ w hw ↦ hoff B haB hbB f w hw) (fun f _ w hw ↦ hoff W haW hbW f w hw)
    (fun f f' _ _ hag w hw hwB ↦ by
      by_cases h1 : w = a
      · rw [h1, swapLab_left, swapLab_left]
        exact hag b hb hbB
      · by_cases h2 : w = b
        · rw [h2, swapLab_right, swapLab_right]
          exact hag a ha haB
        · rw [swapLab_off f h1 h2, swapLab_off f' h1 h2]
          exact hag w hw hwB)
    (fun _ _ _ _ _ ↦ rfl)
    (fun f g _ _ ↦ by
      show forgetRest dim ([] ++ B) (c_eval (swapCom dim a b) (outerOf dim f g)) =
        forgetRest dim ([] ++ B) (((1 : ℂ) * star (1 : ℂ)) •
          outerOf dim (swapLab a b f) (swapLab a b g))
      rw [swap_pair dim a b hab ha hb f g, star_one, mul_one, one_smul])
  exact brInv_congr I1 hW (fun _ _ _ _ ↦ mul_one _) (fun _ _ _ _ _ _ ↦ rfl)

#verify_clean swap_call_lower
#verify_clean swap_lower
#verify_clean swapLab_swapLab
#verify_clean swapWord_testBit
#verify_clean swap_pair
#verify_clean swap_stage

end FormalRV.Audit.AliceBob.Semantic.OnePrime
