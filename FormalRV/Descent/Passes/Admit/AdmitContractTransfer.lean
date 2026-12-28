import FormalRV.Descent.Passes.Admit.AdmitContractIntro
import FormalRV.QParamSpec.GenvCongr

/-!
# Admission contracts carried to a library that shares the gadgets

A program often reuses another program's gadgets unchanged and adds its own.  Admission against
contracts reads a gadget's body and the contracts of the gadgets it calls, and nothing else: an
admitted body stays admitted when only the rule for the calls it makes changes
(`AdmitL.mono_on`), and the calls of the dictionary's output are calls of the source
(`Dict.calls_sub`, `dict_calls`).

So when a new library agrees with a proved one on a set of names closed under calls
(`GenvCongr.GenvAgree`) and the two contract tables agree on those names, every shared gadget
meets its contract in the new library by the old proof, and only the new gadgets need a proof
(`libKP_transfer`, from an identity-placed `LibK` to the placed `LibKP`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.GenvCongr (callNames resolved GenvAgree)

/-! ## The calls of a rotation IR -/

mutual
/-- The gadgets an item calls, at any depth. -/
def Item.calls {L : Type} : Item L → List String
  | .leaf _ => []
  | .meas _ _ => []
  | .cond _ b => Item.callsL b
  | .embed _ b => Item.callsL b
  | .loop _ _ _ _ b => Item.callsL b
  | .ite _ x y => Item.callsL x ++ Item.callsL y
  | .call g _ _ => [g]
  | .condPar _ _ _ _ b => Item.callsL b

/-- The gadgets a list of items calls, at any depth. -/
def Item.callsL {L : Type} : List (Item L) → List String
  | [] => []
  | i :: is => i.calls ++ Item.callsL is
end

theorem Item.callsL_append {L : Type} (A B : List (Item L)) :
    Item.callsL (A ++ B) = Item.callsL A ++ Item.callsL B := by
  induction A with
  | nil => simp [Item.callsL]
  | cons i A ih => simp [Item.callsL, ih]

/-- Fusing two runs does not change the calls. -/
theorem Item.callsL_fuse (A B : RotIR) :
    Item.callsL (fuse A B) = Item.callsL A ++ Item.callsL B := by
  unfold fuse
  split
  · rename_i r₁ ra r₂ rb hA
    have e : A = ra.reverse ++ [.leaf r₁] := by
      rw [← List.reverse_reverse A, hA, List.reverse_cons]
    rw [e]
    simp [Item.callsL_append, Item.callsL, Item.calls]
  · exact Item.callsL_append _ _

/-- **The dictionary's calls are the source's**: a call of the output names, after resolving a
reverse, a gadget the source calls. -/
theorem Dict.calls_sub {c : Circ} {R : RotIR} (h : Dict c R) :
    ∀ g ∈ Item.callsL R, resolved g ∈ callNames c := by
  induction h with
  | x | cx | ccx | h | rz | ctrlRz | skip | measure => simp [Item.callsL, Item.calls]
  | seq _ _ iha ihb =>
      intro g hg
      rw [Item.callsL_fuse, List.mem_append] at hg
      simp only [callNames, List.mem_append]
      exact hg.imp (iha g) (ihb g)
  | cif _ ih | forRange _ ih | forRangeH _ ih | forRangeDown _ ih | cifPar _ ih =>
      simpa [Item.callsL, Item.calls, callNames] using ih
  | embed _ _ ih => simpa [Item.callsL, Item.calls, callNames] using ih
  | placedCall o g as => simp [Item.callsL, Item.calls, callNames]
  | ite _ _ ihx ihy =>
      intro g hg
      simp only [Item.callsL, Item.calls, List.append_nil, List.mem_append] at hg
      simp only [callNames, List.mem_append]
      exact hg.imp (ihx g) (ihy g)
  | call g as m => simp [Item.callsL, Item.calls, callNames]

/-- `Dict.calls_sub`, for the dictionary as a function. -/
theorem dict_calls {c : Circ} {R : RotIR} (h : dict c = some R) :
    ∀ g ∈ Item.callsL R, resolved g ∈ callNames c :=
  Dict.calls_sub (Dict_of_dict h)

/-! ## Admission reads only the calls it makes -/

variable {admS : Circ → VarEnv → Nat → Prop} {D : Nat} {ae : ArrEnv}

mutual
/-- Admission is monotone in the call rule on the calls an item makes. -/
theorem AdmitI.mono_on {admC admC' : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
    (S : String → Prop) (h : ∀ g as m env off, S g → admC g as m env off → admC' g as m env off) :
    ∀ (env : VarEnv) (off : Nat) (i : Item Run), (∀ g ∈ i.calls, S g) →
      AdmitI admC admS D ae env off i → AdmitI admC' admS D ae env off i
  | _, _, .leaf _, _, hi => hi
  | _, _, .meas _ _, _, hi => hi
  | env, off, .embed o b, hS, hi =>
      AdmitL.mono_on S h env _ b (by simpa [Item.calls] using hS) hi
  | _, off, .loop .asc _ _ _ b, hS, hi =>
      fun k hk ↦ AdmitL.mono_on S h _ off b (by simpa [Item.calls] using hS) (hi k hk)
  | _, off, .loop .head _ _ _ b, hS, hi =>
      fun k hk ↦ AdmitL.mono_on S h _ off b (by simpa [Item.calls] using hS) (hi k hk)
  | _, off, .loop .desc _ _ _ b, hS, hi =>
      fun k hk ↦ AdmitL.mono_on S h _ off b (by simpa [Item.calls] using hS) (hi k hk)
  | env, off, .ite p x y, hS, hi =>
      ⟨fun hp ↦ AdmitL.mono_on S h env off x
          (fun g hg ↦ hS g (by simp [Item.calls, hg])) (hi.1 hp),
        fun hp ↦ AdmitL.mono_on S h env off y
          (fun g hg ↦ hS g (by simp [Item.calls, hg])) (hi.2 hp)⟩
  | env, off, .cond s b, hS, hi =>
      ⟨hi.1, hi.2.1, AdmitL.mono_on S h env off b (by simpa [Item.calls] using hS) hi.2.2⟩
  | env, off, .condPar _ _ _ _ b, hS, hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1,
        AdmitL.mono_on S h env off b (by simpa [Item.calls] using hS) hi.2.2.2⟩
  | env, off, .call g as m, hS, hi => h g as m env off (hS g (by simp [Item.calls])) hi

/-- Admission of a list is monotone in the call rule on the calls it makes. -/
theorem AdmitL.mono_on {admC admC' : String → List GExpr → MapExpr → VarEnv → Nat → Prop}
    (S : String → Prop) (h : ∀ g as m env off, S g → admC g as m env off → admC' g as m env off) :
    ∀ (env : VarEnv) (off : Nat) (is : List (Item Run)), (∀ g ∈ Item.callsL is, S g) →
      AdmitL admC admS D ae env off is → AdmitL admC' admS D ae env off is
  | _, _, [], _, _ => trivial
  | env, off, i :: is, hS, hi =>
      ⟨AdmitI.mono_on S h env off i (fun g hg ↦ hS g (by simp [Item.callsL, hg])) hi.1,
        AdmitL.mono_on S h env off is (fun g hg ↦ hS g (by simp [Item.callsL, hg])) hi.2⟩
end

/-! ## Contracts carried to a library that shares the gadgets -/

/-- **Contracts carry to a library that shares the gadgets.**  If `gs₂` agrees with `gs₁` on
`names`, a set closed under calls, and the contract tables agree there, every gadget of `names`
meets its contract in `gs₂` by `gs₁`'s proof; the gadgets outside `names` are proved directly. -/
theorem libKP_transfer {gs₁ gs₂ : GadgetEnv} {K₁ K₂ : String → Contract} {names : List String}
    (hlib : LibK gs₁ admS D ae K₁) (hag : GenvAgree gs₂ gs₁ names)
    (hK : ∀ g ∈ names, K₂ g = K₁ g)
    (hnew : ∀ g, g ∉ names → GadgetKP gs₂ admS D ae K₂ g) :
    LibKP gs₂ admS D ae K₂ := by
  intro g d hd R hR env off hpre
  by_cases hg : g ∈ names
  · have hd₁ : gs₁.find g = some d := (hag.find g hg) ▸ hd
    rw [hK g hg] at hpre ⊢
    refine AdmitL.mono_on (fun g' ↦ resolved g' ∈ names) (fun g' as m env' off' hS hc ↦ ?_)
      env off R (fun g' hg' ↦ hag.closed g hg d hd _ (dict_calls hR g' hg'))
      (hlib g d hd₁ R hR env off hpre)
    obtain ⟨d', hd', hrev, har, hm, hpre', hrank⟩ := hc
    have hg' : g' ∈ names := by simpa [resolved, hrev] using hS
    refine ⟨d', (hag.find g' hg').trans hd', hrev, har, ?_, Or.inl ⟨hm, ?_⟩⟩
    · rw [hK g' hg']; exact hrank
    · rw [hK g' hg']; exact hpre'
  · exact hnew g hg d hd R hR env off hpre

#verify_clean Dict.calls_sub
#verify_clean AdmitL.mono_on
#verify_clean libKP_transfer

end FormalRV.Descent.Passes
